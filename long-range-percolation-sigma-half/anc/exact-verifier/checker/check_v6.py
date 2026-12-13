"""Pending review: compact selection-numerator certificates at block sizes 9 and 10.

Status.  Pending.  ``check.py`` and ``version.py`` are not changed by this file;
activation (routing ``check.py`` here) is a later reviewed step, see
``v6-review.md``.

Routing.  An input is a v6 input when its first 4 KiB contain the bytes
``"schema"`` ``:`` ``"selection-numerators"`` (any JSON whitespace around the
colon), or when it parses as a JSON object whose ``schema`` is
``selection-numerators``.  Every other input, including every input of the
v1-v5 schemas, a missing file and a wrong argument count, is handed to
``check_v5.main()`` untouched, so its output and exit status are those of v5
byte for byte (test_check_v6.py replays every committed fixture).

Theorem certified
-----------------
Bonds {x, y} of Z are open independently with probability C |x-y|^(-3/2).
If this program prints ``RESULT valid=true score=C`` for a v6 input, the
cluster of the origin is infinite with positive probability at that C, so
C_c(1/2) <= C.  The detail line also gives a rational lower bound for theta(C).

Proof steps; [R] = recomputed by this program on every run from the stored
numerators, alpha, tilt, cutoff and target alone; [A] = mathematical step
taken from the audits named, not re-proved by code.
-------------------------------------------------------------------------
P1  [R] Thinning.  p'_d = C G / (d ceil(G sqrt d)), G = 10^6, so
    C d^(-3/2) / (1 + 1/G) <= p'_d <= C d^(-3/2); every p'_d used must be < 1
    (``check_v5.thinned_bonds`` for d < b, the prefix for the jumps).  [A] the
    thinned graph is a subgraph of the model (a160eab51379).

P2  [R] Partition law.  ``check_v5.partition_law``: the law of the partition
    of one block of b sites into components, as exact integers over the
    common denominator prod_{i<j} den(j - i), by the connected-component
    recursion anchored at the lowest site; Bell(b) partitions (21,147 at
    b = 9, 115,975 at b = 10), every mass positive, exact sum.

P3  [R] Partition order, by regeneration.  The numerator rows are read in
    the following order, which is the insertion order of ``partition_law``.
    Let R be the unassigned sites (initially all) and s = min R.  For every
    subset X of R \\ {s}, in decreasing order of its bit mask (from R \\ {s}
    down to the empty set), take {s} u X as the next block and recurse on
    R \\ ({s} u X).  Equivalently: sort all set partitions by the tuple of
    negated block masks, blocks taken in increasing order of their least
    site.  ``regenerated_order`` builds every set partition from restricted
    growth strings (a second, independent enumeration), sorts by that key and
    requires the result to equal the order of ``partition_law`` exactly.
    Inside a row the components are in increasing bit-mask order
    (mask = sum of 2^site).  No partition, order or row length is read from
    the artifact; a row is accepted only if it has exactly one entry per
    component of the regenerated partition.  Soundness does not depend on
    the order (any probability law on the components of each partition is a
    valid selection law); the order fixes which law is scored.

P4  [R] Selection law.  Row k gives q_pi(S) = n_S / D for the components S
    of the k-th partition, n_S nonnegative integers with sum exactly D, D the
    stored denominator (1 <= D <= 10^12).  [A] Validity of the selection
    replica and the second-moment bound E Z_n^2 <= sum_k h0 T^k 1 with
        T_SU = h_U (K_SU + (W - 1) sum_A h_A K_AU)
    (a160eab51379, ce62233ce4a5; the argument is block-size free).

P5  [R] Match masses.  ``check_v5.match_masses``: h_S = sum_pi P(pi) q_pi(S)^2
    and h0_S = sum_{pi contains S, 0 in S} P(pi) as exact integers;
    sum h0 = 1 exactly.

P6  [R] Kernel enclosure K_SU = sum_r pi_r^2 kappa_SU(r), per bridge class
    (count vector of the pairs of S x U by offset t - s,
    ``check_v5.bridge_classes``; 95,379 classes at b = 9, 383,944 at b = 10).
    Write E = min(cutoff, EXACT_JUMPS), EXACT_JUMPS = 256.
    (a) 1 <= r <= E, exact jumps: miss = prod (1 - p'_d) and
        kappa = miss / (1 - miss) as exact integers; each summand
        pi_r^2 kappa with the upper endpoint of pi_r^2 is rounded up on the
        10^-36 grid.  This is the integer of ``check_v5.exact_bridge_costs``.
        It is computed by the pinned C kernel ``prefix_kernel.c`` (exact
        multi-limb integers, Knuth division) or, if the kernel cannot be
        built, by ``check_v5.exact_bridge_costs`` itself.  On every kernel run
        a deterministic sample of classes is recomputed in pure Python and
        must agree exactly (``spot_check``); test_check_v6.py compares all
        classes at b = 2..9.
    (b) E < r <= N, Jensen-Taylor: kappa <= 1 / sum p' and, by convexity of
        x^(-3/2), sum p' >= n C (b r + m)^(-3/2) / (1 + 1/G) for n pairs of
        mean offset m, |m| <= b - 1.  Taylor with Lagrange remainder:
            (x + m)^(3/2) = x^(3/2) + (3/2) m sqrt(x) + (3/8) m^2 xi^(-1/2)
        with xi between x = b r and b r + m.
        Lemma (distance bound, any b).  For a distant jump r >= E + 1 the
        block distance is b r >= b (E + 1) = 257 b when E = 256, every site
        distance is b r + (t - s) >= b r - (b - 1), and therefore
            xi >= b r - (b - 1) >= b (E + 1) - (b - 1) = b E + 1.
        Hence xi^(-1/2) <= 1 / sqrt(b E + 1) <= 1 / isqrt(b E + 1).
        ``taylor_root`` derives isqrt(b E + 1) from b and E (48 at b = 9,
        50 at b = 10) and checks root^2 <= b E + 1.  Nothing else in the
        argument depends on b.  The linear term uses an upper endpoint of
        sqrt(b r) when m >= 0 and a lower one when m < 0
        (``distant_costs``; equal to ``check_v4.distant_bridge_costs`` with
        split = E, which the tests check exactly).
    (c) r > N, renewal tail: every distance is at most (b + (b - 1)/N) r, so
        kappa <= (1 + 1/G) (b + (b-1)/N)^(3/2) r^(3/2) / (C n); the tail of
        sum pi_r^2 r^(3/2) and W = sum u_d^2 are ``check_v3.renewal_bounds``
        with tilt 0 (``check_v4.bridge_tail_constant``).
    Every rounding raises K; the per-class distant plus tail cost is rounded
    up once more on the 10^-36 grid.

P7  [R] Contraction.  ``check_v5.contraction`` evaluates (T v)_S / v_S in
    exact rationals for all 2^b - 1 canonical states (``check_v3.states_for``)
    and the artifact is accepted only if every ratio is strictly below one.
    [A] T v <= eta v with eta < 1 and v > 0 gives
    E Z_n^2 <= (h0 . v) / ((1 - eta) min v), so theta(C) >= (1 - eta) min v /
    (h0 . v) > 0 by Cauchy-Schwarz.  No ratio, theta, row sum, order or state
    list is read from the artifact.

The score is the ``target`` string, and the same string is the C used above.

Input hygiene
-------------
Exactly the fields schema, block_size, target, alpha, tilt, cutoff,
denominator, numerators, vector; unique keys; no floats, NaN or Infinity
anywhere; nothing but whitespace after the object; UTF-8.  block_size is 9
or 10.  alpha in (1/4, 1/2) and tilt = 0 as reduced p/q strings with at most
six digits per part ("0/1" or "0" for the tilt).  cutoff an integer in
[4, 200000].  target a decimal in (0, 1) with at most eight places.
Numerators are JSON integers (not booleans).  vector has 2^b - 1 entries,
each a positive canonical rational string ("p" or reduced "p/q" with q > 1,
at most 12 digits per part).

Resource bounds (measured, see research/notes/769acde824e5.md)
--------------------------------------------------------------
Byte cap 4 MiB = 4,194,304 bytes.  The retained b = 10 certificate has
2,287,676 bytes; a compact b = 10 file with denominator 1000 and every
numerator four digits long would have about 3.1 MB, so the cap admits every
denominator-1000 table at b = 10 and every b = 9 table up to denominators of
10^6.  A file over the cap that is a v6 input is rejected with "artifact is
too large".
"""

from fractions import Fraction
import hashlib
from math import gcd, isqrt
import json
import os
from pathlib import Path
import re
import subprocess
import sys

import check_v3 as v3
import check_v4 as v4
import check_v5 as v5
from check import MAX_CUTOFF, SCALE, ceil_div
from check_v3 import BOND_GRID, bond_denominator


SCHEMA = "selection-numerators"
FIELDS = {"schema", "block_size", "target", "alpha", "tilt", "cutoff",
          "denominator", "numerators", "vector"}
BLOCK_SIZES = (9, 10)
EXACT_JUMPS = 256
MAX_ARTIFACT_BYTES = 4 * 1024 * 1024
MAX_DENOMINATOR = 10**12
SNIFF_BYTES = 4096
SNIFF = re.compile(rb'"schema"[ \t\r\n]*:[ \t\r\n]*"selection-numerators"')
THINNING_FACTOR = 1 + Fraction(1, BOND_GRID)

HERE = Path(__file__).resolve().parent
KERNEL_SOURCE = HERE / "prefix_kernel.c"
KERNEL_SHA256 = "233601750a633cecbb82a79b7b772e1d372a5a00c2509d883403c2321b47e97a"
KERNEL_BUILD = ["cc", "-std=c11", "-O2", "-fopenmp"]
KERNEL_THREADS = 6
SPOT_SAMPLE = 48


class Reject(ValueError):
    pass


# ---------------------------------------------------------------- reading

def reject_float(text):
    raise Reject(f"floating-point number {text} is not accepted; use integers or p/q strings")


def reject_constant(text):
    raise Reject(f"JSON constant {text} is not accepted")


def unique_object(pairs):
    keys = [key for key, _ in pairs]
    if len(set(keys)) != len(keys):
        repeated = sorted({key for key in keys if keys.count(key) > 1})
        raise Reject(f"duplicate JSON key {repeated[0]!r}")
    return dict(pairs)


def parse_strict(raw):
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError:
        raise Reject("artifact is not UTF-8") from None
    decoder = json.JSONDecoder(object_pairs_hook=unique_object, parse_float=reject_float,
                               parse_constant=reject_constant)
    start = len(text) - len(text.lstrip(" \t\r\n"))
    try:
        data, end = decoder.raw_decode(text, start)
    except json.JSONDecodeError as error:
        raise Reject(f"artifact is not valid JSON ({error.msg} at character {error.pos})") from None
    if text[end:].strip(" \t\r\n"):
        raise Reject(f"trailing bytes after the JSON object (character {end})")
    if type(data) is not dict:
        raise Reject("artifact must be a JSON object")
    return data


def reduced_rational(value, digits, label, allow_unit_denominator):
    part = rf"[1-9][0-9]{{0,{digits - 1}}}"
    if not isinstance(value, str) or not re.fullmatch(rf"(?:0|{part})(?:/{part})?", value):
        raise Reject(f"{label} must be a string p or p/q with at most {digits} digits per part")
    if "/" in value:
        numerator, denominator = map(int, value.split("/"))
        if gcd(numerator, denominator) != 1 or (denominator == 1 and not allow_unit_denominator):
            raise Reject(f"{label} must be a reduced rational, got {value}")
    return Fraction(value)


def is_int(value):
    return type(value) is int


def read_artifact(data):
    if data.keys() != FIELDS:
        unknown, missing = sorted(data.keys() - FIELDS), sorted(FIELDS - data.keys())
        raise Reject(f"schema {SCHEMA} expects exactly the fields {', '.join(sorted(FIELDS))}"
                     + (f"; unknown {unknown}" if unknown else "")
                     + (f"; missing {missing}" if missing else ""))
    if data["schema"] != SCHEMA:
        raise Reject(f"expected schema {SCHEMA}")
    size = data["block_size"]
    if not is_int(size) or size not in BLOCK_SIZES:
        raise Reject(f"schema {SCHEMA} accepts only block_size 9 or 10, got {json.dumps(size)}")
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
    return size, cutoff, target_text, Fraction(target_text), alpha, denominator, rows, states, vector


# ------------------------------------------------------- partitions (P2-P4)

def restricted_growth_partitions(size):
    """Every set partition of range(size), from restricted growth strings."""
    labels = [0] * size
    while True:
        blocks = [0] * (max(labels) + 1)
        for site, label in enumerate(labels):
            blocks[label] |= 1 << site
        yield blocks          # blocks are in increasing order of least site
        site = size - 1
        while site > 0 and labels[site] > max(labels[:site]):
            site -= 1
        if site == 0:
            return
        labels[site] += 1
        for later in range(site + 1, size):
            labels[later] = 0


def regenerated_order(size):
    """The documented row order (P3), from an enumeration independent of partition_law."""
    partitions = sorted(restricted_growth_partitions(size), key=lambda blocks: [-mask for mask in blocks])
    return [tuple(sorted(blocks)) for blocks in partitions]


def selection_rows(law, size, rows, denominator):
    order = list(law)
    if order != regenerated_order(size):
        raise Reject("partition_law order differs from the regenerated canonical order")
    if len(rows) != len(order):
        raise Reject(f"numerators must list {len(order)} rows (Bell({size})), got {len(rows)}")
    table = {}
    for index, (key, row) in enumerate(zip(order, rows, strict=True)):
        if len(row) != len(key):
            raise Reject(f"numerator row {index} has {len(row)} entries but partition {index} "
                         f"of the canonical order has {len(key)} components")
        if min(row) < 0:
            raise Reject(f"numerator row {index} has a negative entry")
        if sum(row) != denominator:
            raise Reject(f"numerator row {index} sums to {sum(row)}, not to the denominator {denominator}")
        table[key] = {mask: Fraction(value, denominator) for mask, value in zip(key, row, strict=True) if value}
    return table


# ------------------------------------------------------- kernel enclosure (P6)

def taylor_root(size, split):
    """isqrt(b E + 1): lower bound for sqrt(xi) on every distant jump (P6(b) lemma)."""
    bound = size * split + 1
    root = isqrt(bound)
    if root < 1 or root * root > bound:
        raise Reject("Taylor constant derivation failed")
    return root


def distant_costs(target, size, squares, split, classes):
    """P6(b): Fractions, per class, bounding sum_{E<r<=N} pi_r^2 kappa(r)."""
    if split >= len(squares):
        return [Fraction(0)] * len(classes)
    mass = low = high = cube = 0
    grid = SCALE**2
    for r in range(split + 1, len(squares) + 1):
        square = squares[r - 1]
        distance = size * r                       # block distance, >= b (E + 1)
        root = isqrt(distance * grid)             # floor(SCALE sqrt(b r))
        mass += square
        low += square * root
        high += square * (root + 1)
        cube += square * distance * (root + 1)    # >= SCALE^3 sum pi^2 (b r)^(3/2)
    leading = Fraction(cube, SCALE**3)
    linear_hi = Fraction(3 * high, 2 * SCALE**3)
    linear_lo = Fraction(3 * low, 2 * SCALE**3)
    quadratic = Fraction(3 * mass, 8 * SCALE**2 * taylor_root(size, split))
    factor = THINNING_FACTOR / target
    costs = []
    for counts in classes:
        pairs = sum(counts)
        mean = Fraction(sum((offset - (size - 1)) * count for offset, count in enumerate(counts)), pairs)
        linear = linear_hi if mean >= 0 else linear_lo
        costs.append(factor * (leading + mean * linear + mean * mean * quadratic) / pairs)
    return costs


def prefix_inputs(target, size, squares):
    opened = target.numerator * BOND_GRID
    jumps = []
    for r, square in enumerate(squares, 1):
        first = size * r - size + 1
        dens = [bond_denominator(target.denominator, d) for d in range(first, first + 2 * size - 1)]
        if min(dens) <= opened:
            raise Reject("thinned bond probability is not below one")
        jumps.append((square, dens))
    return opened, jumps


def exact_cost(target, size, squares, counts):
    """Pure-Python exact prefix cost of one class, written out jump by jump."""
    opened, jumps = prefix_inputs(target, size, squares)
    total_cost = 0
    for square, dens in jumps:
        miss = whole = 1
        for den, count in zip(dens, counts, strict=True):
            miss *= (den - opened)**count
            whole *= den**count
        total_cost += ceil_div(square * miss, SCALE * (whole - miss))
    return total_cost


def kernel_binary():
    source = KERNEL_SOURCE.read_bytes()
    digest = hashlib.sha256(source).hexdigest()
    if digest != KERNEL_SHA256:
        raise OSError(f"prefix_kernel.c has SHA-256 {digest}, expected {KERNEL_SHA256}")
    work = Path(os.environ.get("TMPDIR") or "/tmp") / f"lrp-v6-kernel-{digest[:16]}"
    binary, copy = work / "prefix_kernel", work / "prefix_kernel.c"
    if binary.is_file() and copy.is_file() and hashlib.sha256(copy.read_bytes()).hexdigest() == digest:
        return binary
    work.mkdir(parents=True, exist_ok=True)
    copy.write_bytes(source)
    subprocess.run([*KERNEL_BUILD, "-o", str(binary), str(copy)], check=True, capture_output=True,
                   timeout=300)
    return binary


def kernel_costs(target, size, squares, classes):
    binary = kernel_binary()
    opened, jumps = prefix_inputs(target, size, squares)
    if opened >= 2**64 or any(den >= 2**64 for _, dens in jumps for den in dens):
        raise OSError("bond denominators exceed 64 bits")
    if any(square >= 2**256 for square, _ in jumps):
        raise OSError("squared step bound exceeds 256 bits")
    lines = ["LRP6PREFIX 1", f"{size} {len(jumps)} {len(classes)} {opened:x}"]
    lines += [" ".join(f"{value:x}" for value in (square, *dens)) for square, dens in jumps]
    lines += [" ".join(map(str, counts)) for counts in classes]
    env = dict(os.environ)
    env.setdefault("OMP_NUM_THREADS", str(max(1, min(os.cpu_count() or 1, KERNEL_THREADS))))
    done = subprocess.run([str(binary)], input="\n".join(lines) + "\n", capture_output=True, text=True,
                          env=env, check=False)
    output = done.stdout.split("\n")
    if done.returncode != 0 or len(output) != len(classes) + 2 or output[-2] != f"OK {len(classes)}":
        raise Reject(f"prefix kernel failed (exit {done.returncode}): {done.stderr.strip()[:200]}")
    return [int(value, 16) for value in output[:len(classes)]]


def spot_indices(classes):
    count = len(classes)
    chosen = {0, count - 1,
              max(range(count), key=lambda index: sum(classes[index])),
              min(range(count), key=lambda index: (sum(classes[index]), index))}
    step = max(1, count // SPOT_SAMPLE)
    chosen.update(range(step // 2, count, step))
    return sorted(chosen)


def spot_check(target, size, squares, classes, costs):
    for index in spot_indices(classes):
        if exact_cost(target, size, squares, classes[index]) != costs[index]:
            raise Reject(f"prefix kernel disagrees with exact Python on class {index}")


def prefix_costs(target, size, squares, classes, engine=None):
    """P6(a).  Returns (integer costs in units of 1/SCALE, engine name)."""
    engine = engine or os.environ.get("LRP_V6_ENGINE", "kernel")
    if engine == "kernel":
        try:
            costs = kernel_costs(target, size, squares, classes)
        except (OSError, subprocess.SubprocessError):
            engine = "python"
        else:
            spot_check(target, size, squares, classes, costs)
            return costs, "kernel"
    if engine != "python":
        raise Reject("LRP_V6_ENGINE must be kernel or python")
    return v5.exact_bridge_costs(target, size, squares, classes), "python"


def class_costs(target, size, alpha, cutoff, classes, engine=None):
    one = [Fraction(1)]
    squares, a_tail, w_upper = v3.renewal_bounds(alpha, one, one, cutoff)
    split = min(cutoff, EXACT_JUMPS)
    near, used = prefix_costs(target, size, squares[:split], classes, engine)
    far = distant_costs(target, size, squares, split, classes)
    tail = a_tail * v4.bridge_tail_constant(target, size, cutoff)
    costs = []
    for exact, distant, counts in zip(near, far, classes, strict=True):
        rest = distant + tail / sum(counts)
        costs.append(exact + ceil_div(rest.numerator * SCALE, rest.denominator))
    return costs, w_upper, split, used


# ------------------------------------------------------------------ result

def compact_result(data, engine=None):
    size, cutoff, target_text, target, alpha, denominator, rows, states, vector = read_artifact(data)
    law, law_denominator = v5.partition_law(target, size)
    table = selection_rows(law, size, rows, denominator)
    state_masks = [sum(1 << site for site in state) for state in states]
    match, match_denominator, root = v5.match_masses(law, law_denominator, table, state_masks)
    classes, classes_of = v5.bridge_classes(size, states)
    costs, w_upper, split, used = class_costs(target, size, alpha, cutoff, classes, engine)
    ratios = v5.contraction(costs, classes_of, w_upper, match, match_denominator, vector)
    eta = max(ratios)
    bound = f"contraction ratio <= {v5.decimal_up(eta)}"
    failing = [index for index, ratio in enumerate(ratios) if ratio >= 1]
    if failing:
        raise Reject(f"no strict contraction ({bound}, {len(failing)} of {len(ratios)} rows fail, "
                     f"first failing state {list(states[failing[0]])})")
    worst = ratios.index(eta)
    start = sum(Fraction(mass, law_denominator) * value for mass, value in zip(root, vector, strict=True))
    theta = (1 - eta) * min(vector) / start
    whole, fraction = divmod(theta.numerator * v5.DISPLAY_GRID // theta.denominator, v5.DISPLAY_GRID)
    taylor = f"1/{taylor_root(size, split)}" if split < cutoff else "none"
    return target_text, (f"exact v6 pending review, schema={SCHEMA}, block_size={size}, cutoff={cutoff}, "
                         f"partitions={len(law)}, states={len(states)}, classes={len(classes)}, "
                         f"exact_prefix={split}, taylor_constant={taylor}, prefix_engine={used}, "
                         f"{bound}, worst state {list(states[worst])}, theta >= {whole}.{fraction:012d}")


def is_v6_input(raw):
    if SNIFF.search(raw[:SNIFF_BYTES]):
        return True
    if len(raw) > MAX_ARTIFACT_BYTES:
        return False
    try:
        data = json.loads(raw.decode("utf-8"))
    except (ValueError, RecursionError):
        return False
    return isinstance(data, dict) and data.get("schema") == SCHEMA


def main():
    try:
        if len(sys.argv) != 2:
            raise OSError
        with Path(sys.argv[1]).open("rb") as artifact:
            raw = artifact.read(MAX_ARTIFACT_BYTES + 1)
    except OSError:
        return v5.main()
    if not is_v6_input(raw):
        return v5.main()
    try:
        if len(raw) > MAX_ARTIFACT_BYTES:
            raise Reject(f"artifact is too large (more than {MAX_ARTIFACT_BYTES} bytes for schema {SCHEMA})")
        target, detail = compact_result(parse_strict(raw))
    except (ValueError, RecursionError, MemoryError) as error:
        print(f"RESULT valid=false score=0 detail={json.dumps(str(error))}")
        return 1
    print(f"RESULT valid=true score={target} detail={json.dumps(detail)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
