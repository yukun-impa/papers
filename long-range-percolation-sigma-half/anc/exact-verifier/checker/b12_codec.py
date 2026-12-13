"""Bounded, sequential reweighted-selection receipt for the b=12 preview.

One xz stream (CRC32, CRC64 or SHA-256), with no stream padding or extra
bytes. Its decoded data starts with the big-endian fixed header below. Then
come 2**size - 1 vector entries (numerator, denominator) and Bell(size)
rows (arity, multiplier, numerators in increasing component-mask order).
Version 2 inserts an integer predictor before the rows and codes signed
offsets from its integer predictions with ZigZag. All payload integers use
shortest unsigned LEB128. The same arity, range and sum checks apply to the
reconstructed rows in either version.
"""

import argparse
from contextlib import contextmanager
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from io import BytesIO
import lzma
from math import gcd
from struct import Struct
from tempfile import TemporaryFile

from check import MAX_CUTOFF
from check_v6 import Reject, reduced_rational
from check_v7 import MAX_DENOMINATOR, MAX_MULTIPLIER


MAGIC = b"LRP-INT\0"
VERSION = 1
PREDICTED_VERSION = 2
# Magic, version, block size, target decimal places, tilt spelling, target
# digits, cutoff, row count, selection denominator, alpha p/q, decoded size.
FIXED_HEADER = Struct(">8sBBBBIIIQIIQ")
BELL = (1, 1, 2, 5, 15, 52, 203, 877, 4140, 21147, 115975, 678570, 4213597)
MAX_VECTOR_PART = 10**12 - 1
MAX_ALPHA_PART = 10**6 - 1
MAX_COMPRESSED_BYTES = 24 * 1024 * 1024
MAX_PREDICTED_BYTES = 8 * 1024 * 1024
MAX_DECODED_BYTES = 64 * 1024 * 1024
DECODER_MEMORY_LIMIT = 32 * 1024 * 1024
CHUNK_BYTES = 64 * 1024
CHECKS = (lzma.CHECK_CRC32, lzma.CHECK_CRC64, lzma.CHECK_SHA256)
WEIGHT_SCALE = 1000
POLE_SCALE = 10**18
MAX_PREDICTOR_WEIGHT = 10**12


@dataclass(frozen=True)
class Header:
    block_size: int
    cutoff: int
    target: str
    alpha: Fraction
    denominator: int
    vector: tuple[Fraction, ...]
    tilt_text: str
    row_count: int
    decoded_bytes: int = 0


@dataclass(frozen=True)
class Predictor:
    """Compression metadata: pole on the 1e18 grid, then weights by mask from 1."""

    pole: int
    weights: tuple[int, ...]

    def multiplier(self, total):
        denominator = WEIGHT_SCALE * POLE_SCALE + self.pole * total
        estimate = (total * POLE_SCALE + denominator // 2) // denominator
        return min(MAX_MULTIPLIER, max(1, estimate))


def _validate_scalars(size, cutoff, places, tilt, digits, count, denominator, p, q):
    if not 2 <= size <= 12 or count != BELL[size]:
        raise Reject("invalid block size or canonical row count")
    if not 4 <= cutoff <= MAX_CUTOFF:
        raise Reject("cutoff outside v8 bounds")
    if not 1 <= places <= 8 or not 1 <= digits < 10**places:
        raise Reject("invalid target decimal")
    if tilt not in (0, 1):
        raise Reject("expected zero tilt")
    if not 1 <= denominator <= MAX_DENOMINATOR:
        raise Reject("invalid selection denominator")
    if not 1 <= p <= MAX_ALPHA_PART or not 1 <= q <= MAX_ALPHA_PART:
        raise Reject("alpha parts outside v8 bounds")
    if not 2 * p < q < 4 * p or gcd(p, q) != 1:
        raise Reject("alpha must be reduced and strictly between 1/4 and 1/2")


def header_from_json_fields(size, cutoff, target_text, alpha_text, denominator, vector, tilt_text):
    """Build a header from scalar and vector fields of a v8-style source."""
    if any(type(value) is not int for value in (size, cutoff, denominator)):
        raise Reject("block size, cutoff and denominator must be integers")
    if not isinstance(target_text, str) or not target_text.startswith("0."):
        raise Reject("expected a target decimal")
    fractional = target_text[2:]
    if not 1 <= len(fractional) <= 8 or any(c not in "0123456789" for c in fractional):
        raise Reject("expected a target decimal with one to eight places")
    if tilt_text not in ("0", "0/1"):
        raise Reject("expected zero tilt")
    alpha = reduced_rational(alpha_text, 6, "alpha", False)
    if not 2 <= size <= 12:
        raise Reject("invalid block size")
    _validate_scalars(size, cutoff, len(fractional), int(tilt_text == "0/1"),
                      int(fractional), BELL[size], denominator, alpha.numerator, alpha.denominator)
    if not isinstance(vector, (list, tuple)) or len(vector) != (1 << size) - 1:
        raise Reject("invalid vector length")
    values = tuple(reduced_rational(value, 12, "vector entry", False) for value in vector)
    if min(values) <= 0:
        raise Reject("vector entries must be positive")
    return Header(size, cutoff, target_text, alpha, denominator, values, tilt_text, BELL[size])


_INCREASE_ARITY = bytes(min(255, i + 1) for i in range(256))


def _arity_chunks(size):
    # Descending submasks containing the least site, then recurse on the
    # complement. Order-preserving relabeling of the complement preserves
    # submask order, so its arity sequence depends only on its cardinality.
    full = (1 << size) - 1
    for first in range(full, 0, -2):
        yield _small_arities((full ^ first).bit_count()).translate(_INCREASE_ARITY)


@cache
def _small_arities(size):
    # Called for sizes at most 11. The total cache is under 1 MiB, and the
    # 4.2 million arities at size 12 are never simultaneously allocated.
    return b"".join(_arity_chunks(size)) if size else b"\0"


def _arities(size):
    for chunk in _arity_chunks(size):
        yield from chunk


def _partitions(mask):
    if not mask:
        yield ()
        return
    low = mask & -mask
    free = mask ^ low
    subset = free
    while True:
        for rest in _partitions(free ^ subset):
            yield (low | subset, *rest)
        if not subset:
            return
        subset = (subset - 1) & free


def _row_layouts(size, predictor):
    if predictor is None:
        for arity in _arities(size):
            yield arity, ()
    else:
        weights = (0, *predictor.weights)
        for key in _partitions((1 << size) - 1):
            yield len(key), tuple(weights[mask] for mask in sorted(key))


class _XZReader:
    def __init__(self, source):
        self.source = source
        self.decoder = lzma.LZMADecompressor(format=lzma.FORMAT_XZ, memlimit=DECODER_MEMORY_LIMIT)
        self.buffer = b""
        self.pos = 0
        self.compressed = 0
        self.compressed_limit = MAX_COMPRESSED_BYTES
        self.decoded = 0
        self.limit = MAX_DECODED_BYTES

    def _refill(self):
        while not self.decoder.eof:
            raw = b""
            if self.decoder.needs_input:
                raw = self.source.read(min(CHUNK_BYTES, self.compressed_limit - self.compressed + 1))
                if not raw:
                    raise Reject("truncated xz stream")
                self.compressed += len(raw)
                if self.compressed > self.compressed_limit:
                    raise Reject("compressed byte limit exceeded")
            try:
                out = self.decoder.decompress(raw, max_length=min(CHUNK_BYTES, self.limit - self.decoded + 1))
            except lzma.LZMAError as error:
                raise Reject(f"xz stream rejected ({error})") from None
            check = self.decoder.check
            if check != lzma.CHECK_UNKNOWN and (check not in CHECKS or not lzma.is_check_supported(check)):
                raise Reject("xz stream must carry a supported integrity check")
            self.decoded += len(out)
            if self.decoded > self.limit:
                raise Reject("decoded byte limit or declared length exceeded")
            if self.decoder.eof and (self.decoder.unused_data or self.source.read(1)):
                raise Reject("trailing bytes after the single xz stream")
            if out:
                self.buffer, self.pos = out, 0
                return True
        return False

    def byte(self):
        if self.pos == len(self.buffer) and not self._refill():
            raise Reject("receipt ended before all declared fields and rows")
        value = self.buffer[self.pos]
        self.pos += 1
        return value

    def uint(self, maximum):
        byte = self.byte()
        if byte < 128:
            if byte > maximum:
                raise Reject("integer out of range")
            return byte
        value = byte & 127
        for shift in range(7, maximum.bit_length(), 7):
            byte = self.byte()
            value |= (byte & 127) << shift
            if byte < 128:
                if byte == 0:
                    raise Reject("overlong integer encoding")
                if value > maximum:
                    raise Reject("integer out of range")
                return value
        raise Reject("integer encoding exceeds field width")

    def offset_uint(self, prediction, maximum):
        code = self.uint(2 * maximum)
        value = prediction + (code // 2 if code % 2 == 0 else -(code // 2) - 1)
        if not 0 <= value <= maximum:
            raise Reject("reconstructed integer out of range")
        return value

    def declare_length(self, decoded_bytes, size, count, predicted):
        # Every vector entry has two integers, each row at least three and
        # the optional predictor one integer per mask plus the pole.
        states = (1 << size) - 1
        minimum = FIXED_HEADER.size + 2 * states + 3 * count + (states + 1 if predicted else 0)
        if not minimum <= decoded_bytes <= MAX_DECODED_BYTES or self.decoded > decoded_bytes:
            raise Reject("invalid declared decoded length")
        self.limit = decoded_bytes
        if predicted:
            self.compressed_limit = min(self.compressed_limit, MAX_PREDICTED_BYTES)
            if self.compressed > self.compressed_limit:
                raise Reject("compressed byte limit exceeded")

    def finish(self):
        if self.pos != len(self.buffer) or self._refill():
            raise Reject("extra decoded bytes after the final row")
        if self.decoded != self.limit:
            raise Reject("decoded size differs from declared length")


def read_artifact(source):
    """Return (Header, one-shot row iterator) for an open binary input.

    Keep source open while consuming the iterator. Each row is a multiplier
    and tuple of numerators. The last row is available only after exact
    decoded length, xz integrity and physical EOF have been checked.
    """
    reader = _XZReader(source)
    fields = FIXED_HEADER.unpack(bytes(reader.byte() for _ in range(FIXED_HEADER.size)))
    magic, version, size, places, tilt, digits, cutoff, count, denominator, p, q, decoded_bytes = fields
    if magic != MAGIC or version not in (VERSION, PREDICTED_VERSION):
        raise Reject("unrecognized receipt magic or codec version")
    _validate_scalars(size, cutoff, places, tilt, digits, count, denominator, p, q)
    predicted = version == PREDICTED_VERSION
    reader.declare_length(decoded_bytes, size, count, predicted)
    state_count = (1 << size) - 1
    vector = []
    for _ in range(state_count):
        vp, vq = reader.uint(MAX_VECTOR_PART), reader.uint(MAX_VECTOR_PART)
        if not vp or not vq or gcd(vp, vq) != 1:
            raise Reject("vector entries must be positive reduced rationals")
        vector.append(Fraction(vp, vq))
    header = Header(size, cutoff, f"0.{digits:0{places}d}", Fraction(p, q), denominator,
                    tuple(vector), ("0", "0/1")[tilt], count, decoded_bytes)
    predictor = None
    if predicted:
        pole = reader.uint(POLE_SCALE)
        weights = tuple(reader.uint(MAX_PREDICTOR_WEIGHT) for _ in range(state_count))
        if not min(weights):
            raise Reject("predictor weights must be positive")
        predictor = Predictor(pole, weights)
    return header, _read_rows(reader, header, predictor)


@contextmanager
def open_certificate(path):
    with open(path, "rb") as source:
        yield read_artifact(source)


def _read_rows(reader, header, predictor):
    denominator = header.denominator
    for index, (arity, weights) in enumerate(_row_layouts(header.block_size, predictor), 1):
        if reader.byte() != arity:
            raise Reject(f"wrong arity at canonical row {index}")
        if predictor is None:
            multiplier = reader.uint(MAX_MULTIPLIER)
            numerators = tuple(reader.uint(denominator) for _ in range(arity))
        else:
            total = sum(weights)
            multiplier = reader.offset_uint(predictor.multiplier(total), MAX_MULTIPLIER)
            numerators = tuple(reader.offset_uint((denominator * w + total // 2) // total, denominator)
                               for w in weights)
        if not multiplier:
            raise Reject(f"zero multiplier at row {index}")
        if sum(numerators) != denominator:
            raise Reject(f"numerators do not sum to the denominator at row {index}")
        if index == header.row_count:
            reader.finish()
        yield multiplier, numerators


def _put_uint(buffer, value):
    while value >= 128:
        buffer.append((value & 127) | 128)
        value >>= 7
    buffer.append(value)


def _put_offset(buffer, value, prediction):
    offset = value - prediction
    _put_uint(buffer, 2 * offset if offset >= 0 else -2 * offset - 1)


def write_artifact(destination, header, rows, *, predictor=None, preset=6, scratch_dir=None):
    """Encode validated rows into one xz stream and return decoded size.

    The seekable private spool supplies the exact early length without
    retaining the rows. The source need only yield each row once. Callers
    should publish the output only after successful completion.
    """
    if type(preset) is not int or not 0 <= preset <= 6:
        raise Reject("encoder preset must be between 0 and 6")
    checked = header_from_json_fields(header.block_size, header.cutoff, header.target,
                                      str(header.alpha), header.denominator,
                                      tuple(map(str, header.vector)), header.tilt_text)
    if header.row_count != checked.row_count:
        raise Reject("invalid canonical row count")
    header = checked
    compressed_limit = MAX_COMPRESSED_BYTES
    version = VERSION
    if predictor is not None:
        if (type(predictor.pole) is not int or not 0 <= predictor.pole <= POLE_SCALE
                or len(predictor.weights) != len(header.vector)
                or any(type(w) is not int or not 1 <= w <= MAX_PREDICTOR_WEIGHT for w in predictor.weights)):
            raise Reject("predictor pole or weights out of range")
        compressed_limit = min(compressed_limit, MAX_PREDICTED_BYTES)
        version = PREDICTED_VERSION
    with TemporaryFile(dir=scratch_dir) as payload:
        buffer = bytearray()
        for value in header.vector:
            _put_uint(buffer, value.numerator)
            _put_uint(buffer, value.denominator)
        if predictor is not None:
            _put_uint(buffer, predictor.pole)
            for weight in predictor.weights:
                _put_uint(buffer, weight)
        layouts = _row_layouts(header.block_size, predictor)
        try:
            for (arity, weights), (multiplier, numerators) in zip(layouts, rows, strict=True):
                if type(multiplier) is not int or not 1 <= multiplier <= MAX_MULTIPLIER:
                    raise Reject("invalid multiplier")
                if (len(numerators) != arity or sum(numerators) != header.denominator
                        or any(type(n) is not int or not 0 <= n <= header.denominator for n in numerators)):
                    raise Reject("invalid numerator row")
                buffer.append(arity)
                if predictor is None:
                    _put_uint(buffer, multiplier)
                    for value in numerators:
                        _put_uint(buffer, value)
                else:
                    total = sum(weights)
                    _put_offset(buffer, multiplier, predictor.multiplier(total))
                    for value, weight in zip(numerators, weights, strict=True):
                        _put_offset(buffer, value, (header.denominator * weight + total // 2) // total)
                if len(buffer) >= CHUNK_BYTES:
                    payload.write(buffer)
                    buffer.clear()
                    if FIXED_HEADER.size + payload.tell() > MAX_DECODED_BYTES:
                        raise Reject("decoded byte limit exceeded")
        except ValueError as error:
            if isinstance(error, Reject):
                raise
            raise Reject(f"invalid row stream ({error})") from None
        payload.write(buffer)
        decoded_bytes = FIXED_HEADER.size + payload.tell()
        if decoded_bytes > MAX_DECODED_BYTES:
            raise Reject("decoded byte limit exceeded")
        fractional = header.target[2:]
        fixed = FIXED_HEADER.pack(MAGIC, version, header.block_size, len(fractional),
                                  header.tilt_text == "0/1", int(fractional), header.cutoff,
                                  header.row_count, header.denominator, header.alpha.numerator,
                                  header.alpha.denominator, decoded_bytes)
        payload.seek(0)
        compressor = lzma.LZMACompressor(format=lzma.FORMAT_XZ, check=lzma.CHECK_CRC64, preset=preset)
        compressed = 0
        out = compressor.compress(fixed)
        while data := payload.read(CHUNK_BYTES):
            if compressed + len(out) > compressed_limit:
                raise Reject("compressed byte limit exceeded")
            compressed += destination.write(out)
            out = compressor.compress(data)
        out += compressor.flush()
        if compressed + len(out) > compressed_limit:
            raise Reject("compressed byte limit exceeded")
        destination.write(out)
    return decoded_bytes


def _self_test():
    header = header_from_json_fields(2, 4, "0.4000", "1/3", 9, ("1", "2/3", "2"), "0/1")
    rows = [(1, (9,)), (10**12, (0, 9))]
    for predictor in (None, Predictor(1, (1, 2, 3))):
        output = BytesIO()
        size = write_artifact(output, header, rows, predictor=predictor, preset=0)
        encoded = output.getvalue()
        result, decoded = read_artifact(BytesIO(encoded))
        if result.decoded_bytes != size or result.target != header.target or list(decoded) != rows:
            raise RuntimeError("codec round trip failed")
        for damaged in (encoded[:-1], encoded + encoded):
            try:
                _, decoded = read_artifact(BytesIO(damaged))
                list(decoded)
            except Reject:
                continue
            raise RuntimeError("codec accepted a damaged stream")
    print("b12 codec self-test passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true", required=True)
    parser.parse_args()
    _self_test()
