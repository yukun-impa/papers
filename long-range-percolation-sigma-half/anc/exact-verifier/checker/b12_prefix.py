"""Exact ordered bridge classes and prefix costs for the twelve-site preview.

The public functions keep the check_v8 signatures. One kernel call sees all
classes, so file buffering does not break its sorted prefix sharing.
"""

from array import array
from collections.abc import Sequence
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

import check_v5 as v5
import check_v6 as v6
import check_v8 as v8
from check_v6 import Reject


MAX_BLOCK = 12
MAX_CLASSES = 10_000_000
MAX_UINT64 = (1 << 64) - 1
MAX_COST_BYTES = 32
TEXT_BATCH = 8192
HEX_COST = re.compile(rb"[0-9a-f]{1,64}\n")
COUNT_PAIRS = tuple(f"{i & 15} {i >> 4} ".encode("ascii") for i in range(256))
LAST_COUNTS = tuple(f"{i}\n".encode("ascii") for i in range(16))


class PackedClasses(Sequence):
    """Class keys in first-seen order, using 8 or 12 fixed bytes per key."""

    def __init__(self, width):
        self.width = width
        self.low = array("Q")
        self.high = array("I") if width > 16 else None
        self.extrema = None

    def __len__(self):
        return len(self.low)

    def __getitem__(self, index):
        key = self.key(index)
        return tuple((key >> shift) & 15 for shift in range(0, 4 * self.width, 4))

    def key(self, index):
        low = self.low[index]
        return low if self.high is None else low | (self.high[index] << 64)

    def text_row(self, index):
        packed = self.key(index).to_bytes((self.width + 1) // 2, "little")
        return b"".join(COUNT_PAIRS[value] for value in packed[:-1]) + LAST_COUNTS[packed[-1]]


class PrefixCosts(Sequence):
    """Random access to the original-index costs with 32 bytes per class."""

    def __init__(self, count):
        self._values = bytearray(count * MAX_COST_BYTES)

    def __len__(self):
        return len(self._values) // MAX_COST_BYTES

    def __getitem__(self, index):
        if not -len(self) <= index < len(self):
            raise IndexError(index)
        start = (index % len(self)) * MAX_COST_BYTES
        return int.from_bytes(self._values[start:start + MAX_COST_BYTES], "little")


def bridge_classes(size, states):
    """Return (classes, class rows, class groups, group keys) in v8 order."""
    states = tuple(map(tuple, states))
    if not 1 <= size <= MAX_BLOCK or not states:
        raise Reject("bridge block size or state count out of range")
    positions = {state: index for index, state in enumerate(states)}
    if len(positions) != len(states) or any(
        not state or tuple(sorted(set(state))) != state or state[0] < 0 or state[-1] >= size
        for state in states
    ):
        raise Reject("invalid bridge state")

    # Reversing both states and swapping their roles preserves every signed
    # offset. If the image has an earlier source row, that row has the ID.
    images = [positions.get(tuple(size - 1 - i for i in reversed(state)), -1) for state in states]
    count = len(states)
    pair_bound = count * count
    if -1 not in images:
        pair_bound = count * (count + 1) // 2
    # At most 75% load and one uint32 per slot. Zero denotes an empty slot.
    bits = (4 * pair_bound // 3).bit_length()
    table = array("I", [0]) * (1 << bits)
    mask = len(table) - 1
    shift = 64 - bits

    left = [sum(1 << (4 * (size - 1 - i)) for i in state) for state in states]
    right = [sum(1 << (4 * i) for i in state) for state in states]
    lengths = list(map(len, states))
    sums = list(map(sum, states))
    classes = PackedClasses(2 * size - 1)
    low, high = classes.low, classes.high
    # For fixed sizes a,d, the displacement spans at most a*d*(2b-a-d)
    # and is a multiple of gcd(a,d). Summing over a,d gives <=32972 at b=12.
    groups = array("H")
    group_index, group_keys = {}, []
    rows = []
    fewest, most = size * size + 1, 0
    smallest = largest = 0
    for s, left_key in enumerate(left):
        row = array("I", [0]) * count
        for u, right_key in enumerate(right):
            image = images[u]
            if 0 <= image < s and images[s] >= 0:
                row[u] = rows[image][images[s]]
                continue
            # Each base-16 digit counts pairs with one signed offset and is
            # at most b. Integer multiplication therefore has no carries.
            key = left_key * right_key
            bottom, top = key & MAX_UINT64, key >> 64
            slot = ((hash(key) * 11400714819323198485) & MAX_UINT64) >> shift
            while entry := table[slot]:
                number = entry - 1
                if low[number] == bottom and (high is None or high[number] == top):
                    break
                slot = (slot + 1) & mask
            else:
                number = len(low)
                table[slot] = number + 1
                low.append(bottom)
                if high is not None:
                    high.append(top)
                group = (lengths[s] * lengths[u], lengths[s] * sums[u] - lengths[u] * sums[s])
                if group[0] < fewest:
                    fewest, smallest = group[0], number
                if group[0] > most:
                    most, largest = group[0], number
                group_id = group_index.get(group)
                if group_id is None:
                    group_id = group_index[group] = len(group_keys)
                    group_keys.append(group)
                groups.append(group_id)
            row[u] = number
        rows.append(row)
    classes.extrema = smallest, largest
    return classes, rows, groups, group_keys


def compile_pinned(work):
    """Compile the reviewed source in a private directory."""
    source = v8.KERNEL_SOURCE.read_bytes()
    if hashlib.sha256(source).hexdigest() != v8.KERNEL_SHA256:
        raise Reject("prefix kernel source hash mismatch")
    copy = work / "prefix_kernel.c"
    binary = work / "prefix_kernel"
    copy.write_bytes(source)
    try:
        subprocess.run([*v8.KERNEL_BUILD, "-o", str(binary), str(copy)], check=True,
                       capture_output=True, timeout=300)
    except subprocess.SubprocessError as error:
        raise Reject("could not build the pinned prefix kernel") from error
    return binary


def write_kernel_input(handle, size, opened, jumps, classes, batch_rows):
    """Write the pinned text protocol in bounded batches, in original order."""
    if not (1 <= size <= MAX_BLOCK and 1 <= len(classes) <= MAX_CLASSES
            and 1 <= len(jumps) <= v6.EXACT_JUMPS and 1 <= batch_rows <= 65536):
        raise Reject("invalid prefix sizes or transport batch")
    if not 0 <= opened <= MAX_UINT64:
        raise Reject("opened bond numerator exceeds 64 bits")
    width = 2 * size - 1
    handle.write(f"LRP6PREFIX 1\n{size} {len(jumps)} {len(classes)} {opened:x}\n".encode("ascii"))
    for square, dens in jumps:
        if len(dens) != width or any(not opened < den <= MAX_UINT64 for den in dens):
            raise Reject("invalid prefix bond denominator")
        if not 0 <= square < 1 << (8 * MAX_COST_BYTES):
            raise Reject("squared step bound exceeds 256 bits")
        handle.write((" ".join(f"{value:x}" for value in (square, *dens)) + "\n").encode("ascii"))

    if isinstance(classes, PackedClasses):
        if classes.width != width:
            raise Reject("invalid prefix count width")
        row_bytes = classes.text_row
    else:
        def row_bytes(index):
            counts = classes[index]
            if (len(counts) != width or any(type(c) is not int or not 0 <= c <= MAX_BLOCK for c in counts)
                    or not 1 <= sum(counts) <= size * size):
                raise Reject("invalid prefix counts")
            return (" ".join(map(str, counts)) + "\n").encode("ascii")

    for first in range(0, len(classes), batch_rows):
        last = min(first + batch_rows, len(classes))
        handle.write(b"".join(row_bytes(index) for index in range(first, last)))


def read_kernel_output(handle, count):
    """Read exactly count unsigned costs and one footer, with bounded tokens."""
    costs = PrefixCosts(count)
    for index in range(count):
        line = handle.readline(66)
        if HEX_COST.fullmatch(line) is None:
            raise Reject(f"invalid or missing kernel cost at class {index}")
        start = index * MAX_COST_BYTES
        costs._values[start:start + MAX_COST_BYTES] = int(line, 16).to_bytes(MAX_COST_BYTES, "little")
    footer = f"OK {count}\n".encode("ascii")
    if handle.read(len(footer)) != footer or handle.read(1):
        raise Reject("invalid or trailing prefix kernel footer")
    return costs


def kernel_costs(target, size, squares, classes, *, batch_rows=TEXT_BATCH, binary=None):
    """Run one exact text-protocol kernel in private scratch.

    The optional binary is a caller-supplied benchmark dependency. Ordinary
    calls rebuild the pinned kernel from the reviewed source.
    """
    opened, jumps = v6.prefix_inputs(target, size, squares)
    with tempfile.TemporaryDirectory(prefix="lrp-b12-prefix-") as directory:
        work = Path(directory)
        if binary is None:
            binary = compile_pinned(work)
        env = dict(os.environ)
        env.setdefault("OMP_NUM_THREADS", str(max(1, min(os.cpu_count() or 1, v8.KERNEL_THREADS))))
        with tempfile.TemporaryFile(dir=work) as source, tempfile.TemporaryFile(dir=work) as sink:
            write_kernel_input(source, size, opened, jumps, classes, batch_rows)
            source.seek(0)
            done = subprocess.run([str(binary)], stdin=source, stdout=sink, stderr=subprocess.PIPE,
                                  env=env, check=False)
            if done.returncode:
                detail = done.stderr.decode(errors="replace").strip()[:200]
                raise Reject(f"prefix kernel failed (exit {done.returncode}): {detail}")
            sink.seek(0)
            return read_kernel_output(sink, len(classes))


def spot_indices(classes):
    if not isinstance(classes, PackedClasses) or classes.extrema is None:
        return v6.spot_indices(classes)
    count = len(classes)
    step = max(1, count // v6.SPOT_SAMPLE)
    return sorted({0, count - 1, *classes.extrema, *range(step // 2, count, step)})


def prefix_costs(target, size, squares, classes, engine=None, *, batch_rows=TEXT_BATCH, binary=None):
    """Return exact accumulated prefix costs and the engine name."""
    engine = engine or os.environ.get("LRP_V6_ENGINE", "kernel")
    if engine == "python":
        return v5.exact_bridge_costs(target, size, squares, classes), engine
    if engine != "kernel":
        raise Reject("LRP_V6_ENGINE must be kernel or python")
    costs = kernel_costs(target, size, squares, classes, batch_rows=batch_rows, binary=binary)
    for index in spot_indices(classes):
        if v6.exact_cost(target, size, squares, classes[index]) != costs[index]:
            raise Reject(f"prefix kernel disagrees with exact Python on class {index}")
    return costs, engine
