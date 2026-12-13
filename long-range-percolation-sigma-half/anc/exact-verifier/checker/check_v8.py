"""Streaming checker for reweighted-selection certificates at block sizes 2..11.

The ``check.py`` script entry point dispatches here.  ``check_v3`` delegates
legacy inputs to the imported ``check.main``.  Run replays serially with a
fresh private ``TMPDIR`` for each invocation, as in the activation review
``research/notes/a1d5dff4d5bf.md``.

What is new against check_v7.  Nothing mathematical.  This is check_v7's
proof (steps P1-P9 of check_v7.py, theorem in research/notes/3e736a101028.md,
audited in research/notes/d71b085d0634.md) with three engineering changes:

  (E1) block_size 2..11 (check_v7: 2..10), with the exact prefix kernel
       ``prefix_kernel_b12.c``.  That file differs from the pinned
       ``prefix_kernel.c`` in two places only: the header comment, and
       ``#define MAXB 12`` for ``#define MAXB 10``.  Every buffer of the
       kernel is sized from MAXB (MAXW = 2 MAXB - 1, MAXL = MAXB^2 + 8 limbs,
       count <= MAXB, pairs <= b^2); classes <= 10^7 (b = 12 has 6,218,160);
       every overflow aborts with a nonzero exit.  New SHA-256 pin below.
  (E2) container.  An artifact is either plain JSON (at most 4 MiB, as in
       check_v7) or one xz stream (``.json.xz``) holding that JSON, with a cap
       on the compressed size and on the decompressed size, one stream only,
       an integrity check present and no trailing bytes.  When the
       decompressed JSON exceeds 4 MiB, the full literal schema marker
       ``"schema" : "reweighted-selection"`` (with optional JSON whitespace
       around the colon) must fit within the first 4096 decompressed bytes.
       The decompressed bytes then use the same strict parser as check_v7.
  (E3) streaming evaluation (same integers as check_v7):
       - bridge classes keyed by the packed count vector A_S * B_U with
         A_S = sum_{i in S} 16^(b-1-i), B_U = sum_{j in U} 16^j.  The product
         is sum over pairs (i, j) of 16^(b-1+j-i); the count at an offset is
         at most min(|S|, |U|) <= 11 < 16, so there are no carries and the hex
         digits of the key are exactly the count vector of
         ``check_v5.bridge_classes``.  Classes are numbered in first-seen
         order over (S, U) in state order, which is check_v5's order, so the
         class list and the per-row index lists equal check_v5's
         (test_check_v8 compares them for b <= 7).  Rows are stored as
         ``array('I')`` instead of Python lists.
       - ``check_v6.distant_costs`` depends on a class only through the pair
         count p and the displacement sum d = sum over pairs of (j - i) (it
         reads ``sum(counts)`` and ``sum((offset - (b-1)) count)``), and the
         renewal-tail term only through p.  It is called once per distinct
         (p, d) on a representative class and rounded up once per (p, d).  The
         rounded value is the one check_v6.class_costs computes for every
         class with that (p, d), so the costs are identical integers.
         For a pair of states, p = |S| |U| and d = |S| sum(U) - |U| sum(S).
       - the root law h0_S = P(S is the component of site 0) is read from
         the partition law directly (the loop of ``check_v5.match_masses``);
         the selection rows are validated without building Fraction dicts.
         check_v5.match_masses' lcm guard (<= 10^12) cannot fire here: every
         weight is n / D with D <= 10^12, so the lcm divides D.
       - mu F_up < 1 is tested before the kernel runs (W_up comes from
         ``check_v3.renewal_bounds`` alone), so a divergent certificate fails
         fast.  The order of the tests does not change what is accepted.
       - the contraction is the audited ``check_v5.contraction`` itself,
         evaluated on the compact rows.

b-independent steps.  The proof (P1-P9), the thinning grid G = 10^6, the 256
exact jumps, the Taylor constant 1/isqrt(256 b + 1) (``check_v6.taylor_root``,
derived on every run from b), the v4 renewal tail and the v3 W enclosure are
the same code for every b.  Only the sizes change: Bell(b) partitions,
2^b - 1 states, the number of classes.

Theorem certified (unchanged from check_v7).  Bonds {x, y} of Z are open
independently with probability C |x-y|^(-3/2).  If this program prints
``RESULT valid=true score=C`` for a reweighted-selection input, the cluster of
the origin is infinite with positive probability at that C, so
C_c(1/2) <= C; the detail line gives a rational lower bound for theta(C).

Routing.  An input is a v8 input when it starts with the xz magic bytes, or
when its first 4 KiB contain ``"schema"`` ``:`` ``"reweighted-selection"``, or
when it parses (at most 4 MiB) as a JSON object whose schema is
``reweighted-selection``.  Every other input, a missing file and a wrong
argument count go to ``check_v7.main()`` untouched (and from there to v6, v5,
...).  No earlier checker accepts an xz file (each fails on the JSON parse),
so taking every xz file here changes only the wording of a rejection.  This
checker decides the reweighted-selection inputs identified by this routing
rule (test_check_v8 shows equal scores on the committed b = 4, 8, 9, 10
certificates).

Input hygiene: that of check_v7 (exact field set, unique keys, no floats, NaN
or constants, nothing after the object, UTF-8, multipliers integers in
[1, 10^12], numerators JSON integers, denominator in [1, 10^12], tilt 0, alpha
in (1/4, 1/2) reduced with <= 6 digits, cutoff in [4, 200000], target with <= 8
places, vector of 2^b - 1 positive canonical rationals), with block_size in
[2, 11], plain JSON <= 4 MiB, xz container <= 8 MiB compressed and <= 64 MiB
decompressed.
"""

from array import array
import hashlib
import json
import lzma
import os
from pathlib import Path
import re
import subprocess
import sys
from collections.abc import Sequence
from fractions import Fraction

import check_v3 as v3
import check_v4 as v4
import check_v5 as v5
import check_v6 as v6
import check_v7 as v7
from check import MAX_CUTOFF, SCALE, ceil_div
from check_v6 import Reject, is_int, parse_strict, reduced_rational


SCHEMA = v7.SCHEMA
FIELDS = v7.FIELDS
MIN_BLOCK, MAX_BLOCK = 2, 11
MAX_MULTIPLIER = v7.MAX_MULTIPLIER
MAX_DENOMINATOR = v7.MAX_DENOMINATOR
MAX_JSON_BYTES = 4 * 1024 * 1024            # plain JSON, as check_v7
MAX_CONTAINER_BYTES = 8 * 1024 * 1024       # compressed xz file
MAX_DECOMPRESSED_BYTES = 64 * 1024 * 1024   # JSON inside the xz stream
XZ_MAGIC = b"\xfd7zXZ\x00"
SNIFF_BYTES = v7.SNIFF_BYTES
SNIFF = v7.SNIFF

HERE = Path(__file__).resolve().parent
KERNEL_SOURCE = HERE / "prefix_kernel_b12.c"
KERNEL_SHA256 = "dc38edb7f73fb5a7edee7bb91519a3bde124a05a99d204223372704809851418"
KERNEL_BUILD = v6.KERNEL_BUILD
KERNEL_THREADS = v6.KERNEL_THREADS


# ---------------------------------------------------------------- container (E2)

def open_container(raw):
    """Return (JSON bytes, container name).  ``raw`` holds at most MAX_CONTAINER_BYTES + 1 bytes."""
    if not raw.startswith(XZ_MAGIC):
        if len(raw) > MAX_JSON_BYTES:
            raise Reject(f"artifact is too large (more than {MAX_JSON_BYTES} bytes of plain JSON for "
                         f"schema {SCHEMA}; store it as one xz stream)")
        return raw, "json"
    if len(raw) > MAX_CONTAINER_BYTES:
        raise Reject(f"xz container is too large (more than {MAX_CONTAINER_BYTES} bytes)")
    decoder = lzma.LZMADecompressor(format=lzma.FORMAT_XZ)
    try:
        text = decoder.decompress(raw, max_length=MAX_DECOMPRESSED_BYTES + 1)
    except lzma.LZMAError as error:
        raise Reject(f"xz container is corrupt ({error})") from None
    if len(text) > MAX_DECOMPRESSED_BYTES:
        raise Reject(f"xz container decompresses to more than {MAX_DECOMPRESSED_BYTES} bytes")
    if not decoder.eof:
        raise Reject("xz container is truncated")
    if decoder.unused_data:
        raise Reject("trailing bytes after the xz stream (one stream only)")
    if decoder.check == lzma.CHECK_NONE:
        raise Reject("xz stream carries no integrity check")
    if not is_reweighted_json(text):
        raise Reject(f"an xz container must hold a {SCHEMA} JSON certificate")
    return text, "xz"


def is_reweighted_json(raw):
    if SNIFF.search(raw[:SNIFF_BYTES]):
        return True
    if len(raw) > MAX_JSON_BYTES:
        return False
    try:
        data = json.loads(raw.decode("utf-8"))
    except (ValueError, RecursionError):
        return False
    return isinstance(data, dict) and data.get("schema") == SCHEMA


def is_v8_input(raw):
    return raw.startswith(XZ_MAGIC) or is_reweighted_json(raw)


# ---------------------------------------------------------------- reading

def read_artifact(data):
    """check_v7.read_artifact with block_size in [2, 11]."""
    if data.keys() != FIELDS:
        unknown, missing = sorted(data.keys() - FIELDS), sorted(FIELDS - data.keys())
        raise Reject(f"schema {SCHEMA} expects exactly the fields {', '.join(sorted(FIELDS))}"
                     + (f"; unknown {unknown}" if unknown else "")
                     + (f"; missing {missing}" if missing else ""))
    if data["schema"] != SCHEMA:
        raise Reject(f"expected schema {SCHEMA}")
    size = data["block_size"]
    if not is_int(size) or not MIN_BLOCK <= size <= MAX_BLOCK:
        raise Reject(f"schema {SCHEMA} accepts block_size {MIN_BLOCK}..{MAX_BLOCK}, got {json.dumps(size)}")
    cutoff = data["cutoff"]
    if not is_int(cutoff) or not 4 <= cutoff <= MAX_CUTOFF:
        raise Reject(f"cutoff must be an integer in [4,{MAX_CUTOFF}]")
    target_text = data["target"]
    if (not isinstance(target_text, str) or not re.fullmatch(r"0\.[0-9]{1,8}", target_text)
            or Fraction(target_text) == 0):
        raise Reject("target must be a decimal in (0,1) with at most eight decimal places")
    alpha = reduced_rational(data["alpha"], 6, "alpha", False)
    if not Fraction(1, 4) < alpha < Fraction(1, 2):
        raise Reject("alpha must be strictly between 1/4 and 1/2")
    if reduced_rational(data["tilt"], 6, "tilt", True) != 0:
        raise Reject(f"schema {SCHEMA} requires zero tilt")
    denominator = data["denominator"]
    if not is_int(denominator) or not 1 <= denominator <= MAX_DENOMINATOR:
        raise Reject("denominator must be an integer in [1,10^12]")
    multipliers = data["multipliers"]
    if type(multipliers) is not list:
        raise Reject("multipliers must be a list of JSON integers")
    for index, value in enumerate(multipliers):
        if not is_int(value) or not 1 <= value <= MAX_MULTIPLIER:
            raise Reject(f"multiplier {index} must be a JSON integer in [1,10^12], got {json.dumps(value)}")
    rows = data["numerators"]
    if type(rows) is not list:
        raise Reject("numerators must be a list of rows")
    for index, row in enumerate(rows):
        if type(row) is not list or not all(is_int(value) for value in row):
            raise Reject(f"numerator row {index} must be a list of JSON integers")
    states = v3.states_for(size)
    vector = data["vector"]
    if type(vector) is not list or len(vector) != len(states):
        raise Reject(f"vector must have {len(states)} entries, one per state")
    vector = [reduced_rational(value, 12, f"vector entry {index}", False)
              for index, value in enumerate(vector)]
    if min(vector) <= 0:
        raise Reject("vector entries must be positive")
    return (size, cutoff, target_text, Fraction(target_text), alpha, denominator,
            multipliers, rows, states, vector)


# ------------------------------------------------- selection rows and root (P3, P4, P6)

def check_rows(law, size, rows, denominator):
    """check_v6.selection_rows without the Fraction table: order, lengths, signs, sums."""
    order = list(law)
    if order != v6.regenerated_order(size):
        raise Reject("partition_law order differs from the regenerated canonical order")
    if len(rows) != len(order):
        raise Reject(f"numerators must list {len(order)} rows (Bell({size})), got {len(rows)}")
    for index, (key, row) in enumerate(zip(order, rows, strict=True)):
        if len(row) != len(key):
            raise Reject(f"numerator row {index} has {len(row)} entries but partition {index} "
                         f"of the canonical order has {len(key)} components")
        if min(row) < 0:
            raise Reject(f"numerator row {index} has a negative entry")
        if sum(row) != denominator:
            raise Reject(f"numerator row {index} sums to {sum(row)}, not to the denominator {denominator}")


def root_law(law, law_denominator, state_masks):
    """h0_S numerators over law_denominator: the root loop of check_v5.match_masses."""
    root = dict.fromkeys(state_masks, 0)
    for key, mass in law.items():
        for block in key:
            if block & 1:
                root[block] += mass
    if sum(root.values()) != law_denominator:
        raise Reject("pinned root law does not sum to one")
    return [root[mask] for mask in state_masks]


# ------------------------------------------------------------ bridge classes (E3)

def class_counts(key, width):
    """Count vector (offset 0 first) from a packed key: its base-16 digits."""
    counts = []
    for _ in range(width):
        key, count = divmod(key, 16)
        counts.append(count)
    if key:
        raise Reject("internal error: bridge key overflow")
    return tuple(counts)


class PackedClasses(Sequence):
    """Read-only sequence of count tuples, stored as packed integer keys."""

    def __init__(self, keys, width):
        self.keys, self.width = keys, width

    def __len__(self):
        return len(self.keys)

    def __getitem__(self, index):
        return class_counts(self.keys[index], self.width)


def bridge_classes(size, states):
    """(classes, rows, groups, group keys): check_v5.bridge_classes in packed form.

    ``classes[c]`` is check_v5's c-th count vector, ``rows[s][u]`` its class
    index (array('I') per row), ``groups[c]`` indexes ``group_keys``, the
    distinct (pairs, displacement sum) values.
    """
    a_key = [sum(16 ** (size - 1 - i) for i in state) for state in states]
    b_key = [sum(16 ** j for j in state) for state in states]
    lengths = [len(state) for state in states]
    sums = [sum(state) for state in states]
    index, keys, groups = {}, [], array("I")
    group_index, group_keys = {}, []
    rows = []
    for s, ak in enumerate(a_key):
        row = array("I", bytes(4 * len(states)))
        for u, bk in enumerate(b_key):
            key = ak * bk
            number = index.get(key)
            if number is None:
                number = index[key] = len(keys)
                keys.append(key)
                group = (lengths[s] * lengths[u], lengths[s] * sums[u] - lengths[u] * sums[s])
                if group not in group_index:
                    group_index[group] = len(group_keys)
                    group_keys.append(group)
                groups.append(group_index[group])
            row[u] = number
        rows.append(row)
    return PackedClasses(keys, 2 * size - 1), rows, groups, group_keys


# ------------------------------------------------------------ kernel (E1, P7)

def kernel_binary():
    source = KERNEL_SOURCE.read_bytes()
    digest = hashlib.sha256(source).hexdigest()
    if digest != KERNEL_SHA256:
        raise OSError(f"prefix_kernel_b12.c has SHA-256 {digest}, expected {KERNEL_SHA256}")
    work = Path(os.environ.get("TMPDIR") or "/tmp") / f"lrp-v8-kernel-{digest[:16]}"
    binary, copy = work / "prefix_kernel", work / "prefix_kernel.c"
    if binary.is_file() and copy.is_file() and hashlib.sha256(copy.read_bytes()).hexdigest() == digest:
        return binary
    work.mkdir(parents=True, exist_ok=True)
    copy.write_bytes(source)
    subprocess.run([*KERNEL_BUILD, "-o", str(binary), str(copy)], check=True, capture_output=True,
                   timeout=300)
    return binary


def kernel_costs(target, size, squares, classes):
    """check_v6.kernel_costs with the MAXB-12 kernel; input and output go through files."""
    binary = kernel_binary()
    opened, jumps = v6.prefix_inputs(target, size, squares)
    if opened >= 2**64 or any(den >= 2**64 for _, dens in jumps for den in dens):
        raise OSError("bond denominators exceed 64 bits")
    if any(square >= 2**256 for square, _ in jumps):
        raise OSError("squared step bound exceeds 256 bits")
    work = Path(os.environ.get("TMPDIR") or "/tmp")
    stdin_path = work / f"lrp-v8-in-{os.getpid()}.txt"
    stdout_path = work / f"lrp-v8-out-{os.getpid()}.txt"
    try:
        with stdin_path.open("w") as handle:
            handle.write(f"LRP6PREFIX 1\n{size} {len(jumps)} {len(classes)} {opened:x}\n")
            for square, dens in jumps:
                handle.write(" ".join(f"{value:x}" for value in (square, *dens)) + "\n")
            for counts in classes:
                handle.write(" ".join(map(str, counts)) + "\n")
        env = dict(os.environ)
        env.setdefault("OMP_NUM_THREADS", str(max(1, min(os.cpu_count() or 1, KERNEL_THREADS))))
        with stdin_path.open("rb") as source, stdout_path.open("wb") as sink:
            done = subprocess.run([str(binary)], stdin=source, stdout=sink, stderr=subprocess.PIPE,
                                  env=env, check=False)
        output = stdout_path.read_text().split("\n")
    finally:
        for path in (stdin_path, stdout_path):
            path.unlink(missing_ok=True)
    if done.returncode != 0 or len(output) != len(classes) + 2 or output[-2] != f"OK {len(classes)}":
        raise Reject(f"prefix kernel failed (exit {done.returncode}): "
                     f"{done.stderr.decode(errors='replace').strip()[:200]}")
    return [int(value, 16) for value in output[:len(classes)]]


def prefix_costs(target, size, squares, classes, engine=None):
    """check_v6.prefix_costs with the MAXB-12 kernel (spot-checked) or pure Python."""
    engine = engine or os.environ.get("LRP_V6_ENGINE", "kernel")
    if engine == "kernel":
        try:
            costs = kernel_costs(target, size, squares, classes)
        except (OSError, subprocess.SubprocessError):
            engine = "python"
        else:
            v6.spot_check(target, size, squares, classes, costs)
            return costs, "kernel"
    if engine != "python":
        raise Reject("LRP_V6_ENGINE must be kernel or python")
    return v5.exact_bridge_costs(target, size, squares, list(classes)), "python"


def class_costs(target, size, squares, a_tail, cutoff, classes, groups, group_keys, engine=None):
    """check_v6.class_costs, with the distant part evaluated once per (pairs, displacement)."""
    split = min(cutoff, v6.EXACT_JUMPS)
    near, used = prefix_costs(target, size, squares[:split], classes, engine)
    representatives = [None] * len(group_keys)
    for number, group in enumerate(groups):
        if representatives[group] is None:
            representatives[group] = classes[number]
    for counts, (pairs, displacement) in zip(representatives, group_keys, strict=True):
        if (sum(counts), sum((offset - (size - 1)) * c for offset, c in enumerate(counts))) != (pairs, displacement):
            raise Reject("internal error: class group key differs from its count vector")
    far = v6.distant_costs(target, size, squares, split, representatives)
    tail = a_tail * v4.bridge_tail_constant(target, size, cutoff)
    rest_up = []
    for distant, (pairs, _) in zip(far, group_keys, strict=True):
        rest = distant + tail / pairs
        rest_up.append(ceil_div(rest.numerator * SCALE, rest.denominator))
    return [exact + rest_up[group] for exact, group in zip(near, groups, strict=True)], split, used


# ------------------------------------------------------------------ result

def streaming_result(data, engine=None, container="json"):
    (size, cutoff, target_text, target, alpha, denominator,
     multipliers, rows, states, vector) = read_artifact(data)
    law, law_denominator = v5.partition_law(target, size)                       # P2
    check_rows(law, size, rows, denominator)                                     # P3, P4
    state_masks = [sum(1 << site for site in state) for state in states]
    root = root_law(law, law_denominator, state_masks)                           # P6 root
    mu, match, match_denominator = v7.reweighted_masses(law, law_denominator, rows, denominator,
                                                        multipliers, state_masks)  # P5, P6
    partitions = len(law)
    del law, rows, multipliers
    one = [Fraction(1)]
    squares, a_tail, w_upper = v3.renewal_bounds(alpha, one, one, cutoff)       # W_up for P8
    f_upper, c_upper, tau_upper = v7.renewal_constants(w_upper, mu)             # P8, fails fast
    w_eff = 1 + c_upper
    classes, classes_of, groups, group_keys = bridge_classes(size, states)
    costs, split, used = class_costs(target, size, squares, a_tail, cutoff, classes, groups,
                                     group_keys, engine)                         # P7
    count = len(classes)
    del classes, groups
    ratios = v5.contraction(costs, classes_of, w_eff, match, match_denominator, vector)   # P9
    eta = max(ratios)
    constants = (f"mu={v5.decimal_up(mu)}, W_upper={v5.decimal_up(w_upper)}, "
                 f"W_eff={v5.decimal_up(w_eff)}")
    bound = f"contraction ratio <= {v5.decimal_up(eta)}"
    failing = [index for index, ratio in enumerate(ratios) if ratio >= 1]
    if failing:
        raise Reject(f"no strict contraction ({constants}, {bound}, {len(failing)} of {len(ratios)} rows "
                     f"fail, first failing state {list(states[failing[0]])})")
    worst = ratios.index(eta)
    start = sum(Fraction(mass, law_denominator) * value for mass, value in zip(root, vector, strict=True))
    theta = (1 - eta) * min(vector) / (tau_upper * start)
    whole, fraction = divmod(theta.numerator * v5.DISPLAY_GRID // theta.denominator, v5.DISPLAY_GRID)
    taylor = f"1/{v6.taylor_root(size, split)}" if split < cutoff else "none"
    return target_text, (f"exact v8, schema={SCHEMA}, container={container}, "
                         f"block_size={size}, cutoff={cutoff}, partitions={partitions}, "
                         f"states={len(states)}, classes={count}, distant_groups={len(group_keys)}, "
                         f"exact_prefix={split}, taylor_constant={taylor}, prefix_engine={used}, "
                         f"{constants}, {bound}, worst state {list(states[worst])}, "
                         f"theta >= {whole}.{fraction:012d}")


def main():
    try:
        if len(sys.argv) != 2:
            raise OSError
        with Path(sys.argv[1]).open("rb") as artifact:
            raw = artifact.read(MAX_CONTAINER_BYTES + 1)
    except OSError:
        return v7.main()
    if not is_v8_input(raw):
        return v7.main()
    try:
        text, container = open_container(raw)
        del raw
        target, detail = streaming_result(parse_strict(text), container=container)
    except (ValueError, RecursionError, MemoryError) as error:
        print(f"RESULT valid=false score=0 detail={json.dumps(str(error))}")
        return 1
    print(f"RESULT valid=true score={target} detail={json.dumps(detail)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
