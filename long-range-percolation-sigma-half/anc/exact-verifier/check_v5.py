"""Pending review: verify selection-table block excursions for blocks of up to eight sites.

Theorem certified
-----------------
Bonds {x, y} of Z are open independently with probability C |x-y|^(-3/2).
If this program prints ``RESULT valid=true score=C`` for an artifact of schema
``selection-table`` or ``adaptive-block-excursion``, then the cluster of the
origin is infinite with positive probability at that C, so C_c(1/2) <= C.  The
detail line also gives a rational lower bound for theta(C).

Every other input is passed unchanged to check_v4.main(), so v1-v4 artifacts
get the v4 verdict and output.

Proof steps and the check for each
----------------------------------
P1  Thinning.  Each bond is replaced by an independent bond of probability
    p'_d = C G / (d ceil(G sqrt d)), G = 10^6, which satisfies
    C d^(-3/2) / (1 + 1/G) <= p'_d <= C d^(-3/2).  The thinned graph is a
    subgraph of the model under the uniform coupling.
    Check: all bond probabilities come from check_v3.bond_denominator and the
    target; ``thinned_bonds`` also requires p'_d < 1.

P2  Blocks and the partition law.  Z_{>=0} is cut into blocks of b sites with
    i.i.d. internal graphs.  The law P(pi) of the partition of a block into
    connected components is computed exactly as integers over the common
    denominator prod_{i<j} den(j-i) by the connected-component recursion
        conn(M) = D(M) - sum_{min M in A, A a proper subset of M}
                         conn(A) D(M \\ A) closed(A, M \\ A),
        num(pi) = prod_a conn(S_a) prod_{a<a'} closed(S_a, S_a').
    Check: ``partition_law``.  Nothing is read from the artifact.  The number
    of partitions must equal the Bell number, every numerator must be
    positive and the numerators must sum to the denominator exactly.
    test_check_v5.py compares the law with a direct enumeration of all graphs
    for b <= 5 and with an independent vertex-exposure recursion for b <= 8.

P3  Selection law.  A replica is an increasing renewal skeleton of blocks
    with step law pi_r.  In block 0 it takes the component of site 0.  In each
    later visited block it draws one component S of the internal graph g with
    probability q_g(S), where q_g depends on g only through its partition.
    Consecutive sets must be joined by an open thinned bond.  A replica of
    positive weight is then an open path from 0 to the last block, and this
    needs every drawn set to be a component of g.
    Check: ``read_selection_table``.  The table has one row for every set
    partition of the block, none missing and none repeated.  Each row gives
    nonnegative rational weights on distinct blocks of its own partition
    only, with exact sum one.  Blocks without an entry have weight zero.  For
    ``adaptive-block-excursion`` the checker builds the table itself as
    q_pi(S) = |S|^2 / sum_{A in pi} |A|^2.

P4  Moments.  The normalized weight Z_n of n-jump replicas has mean one.  Two
    replicas on a shared block pair hold components of the same two graphs,
    so their bundles coincide (factor 1/p = 1 + kappa) or are bond disjoint
    (factor 1).  Both draw S at a fresh block with probability
    h_S = sum_pi P(pi) q_pi(S)^2.  The root law is
    h0_S = sum_{pi contains S, 0 in S} P(pi), of total mass one.  Hence
        E Z_n^2 <= sum_{k>=0} h0 T^k 1,
        T_SU = h_U (K_SU + (W - 1) sum_A h_A K_AU),
        K_SU = sum_r pi_r^2 kappa_SU(r),  W = sum_{d>=0} u_d^2.
    Check: ``match_masses`` computes h and h0 as exact integers over
    denominator * D^2, D the least common denominator of the table, and
    requires sum_S h0_S = 1 exactly.

P5  Kernel enclosure.  kappa_SU(r) depends only on the number of pairs at
    each offset t - s (``bridge_classes``).
    r <= 1024: exact rational odds miss / (1 - miss), times the upper
      endpoint of pi_r^2, each summand rounded up on the 10^-36 grid
      (``exact_bridge_costs``).
    1024 < r <= N: kappa <= 1 / sum p' <= (1 + 1/G) (b r + m)^(3/2) / (C n)
      by Jensen, m the mean offset and n the number of bonds, then
      (x + m)^(3/2) <= x^(3/2) + (3/2) m sqrt x + (3/8) m^2 / sqrt(xi),
      xi >= 1024 b + 1 (check_v4.distant_bridge_costs, reused unchanged).
      The audit a160eab51379 bounds 1/sqrt(xi) by a 2^-160 enclosure of
      1/sqrt(1024 b + 1).  The producer and check_v4 use
      1/floor(sqrt(1024 b + 1)), which is larger.  This checker uses the
      larger, more conservative constant, so its ratios exceed the audit's
      by about 1.2e-11 at b = 8.
    r > N: every distance is at most (b + (b-1)/N) r, and the renewal tail
      sum_{r>N} pi_r^2 r^(3/2) and W come from check_v3.renewal_bounds
      (check_v4.bridge_tail_constant, reused unchanged).
    Every rounding raises K, and the class cost is rounded up once more on
    the 10^-36 grid.  The tilt must be zero.

P6  Contraction.  If v > 0 and T v <= eta v with eta < 1, then
    E Z_n^2 <= (h0 . v) / ((1 - eta) min v) for all n.  By Cauchy-Schwarz
    theta(C) >= (1 - eta) min v / (h0 . v) > 0.
    Check: ``contraction`` evaluates (T v)_S with the upper costs in exact
    integer arithmetic for all 2^b - 1 states and requires every ratio
    (T v)_S / v_S to be strictly below one.  The states must be the canonical
    list and the vector strictly positive.  Neither h nor v is rounded.

The score is the ``target`` string, and the same string is the C used in
every computation above.

Resource bounds
---------------
b <= 8 (4,140 partitions, 255 states, 23,619 bridge classes), cutoff <= 200,000
with at most 1,024 exact jumps, vector parts of at most 12 digits, selection
weights of at most 12 digits per part with least common denominator at most
10^12.  The size cap is 1 MiB: the retained b = 8 table with denominator 1000
has 519,824 bytes, above the v4 cap of 512 KiB.  Artifacts of the legacy
schemas keep the v4 cap because check_v4 reads them again.
"""

from fractions import Fraction
import json
from math import lcm
from pathlib import Path
import re
import sys

import check_v3 as v3
import check_v4 as v4
from check import MAX_CUTOFF, SCALE, ceil_div, read_rational
from check_v3 import BOND_GRID, bond_denominator, unsigned_fraction


MAX_ARTIFACT_BYTES = 1024 * 1024
MAX_BLOCK = 8
MAX_SELECTION_DENOMINATOR = 10**12
EXACT_JUMPS = v4.EXACT_JUMPS
DISPLAY_GRID = 10**12
COMMON_FIELDS = {"schema", "block_size", "target", "alpha", "tilt", "cutoff", "states", "vector"}
SCHEMA_FIELDS = {"selection-table": COMMON_FIELDS | {"selection_table"},
                 "adaptive-block-excursion": COMMON_FIELDS}


def sites_of(mask):
    return [site for site in range(mask.bit_length()) if mask >> site & 1]


def bell_number(size):
    row = [1]
    for _ in range(size):
        following = [row[-1]]
        for value in row:
            following.append(following[-1] + value)
        row = following
    return row[0]


def thinned_bonds(target, size):
    """Common numerator, and per-distance denominators and closed numerators."""
    opened = target.numerator * BOND_GRID
    denominators = [0] + [bond_denominator(target.denominator, d) for d in range(1, size)]
    closed = [0] + [denominator - opened for denominator in denominators[1:]]
    if any(value <= 0 for value in closed[1:]):
        raise ValueError("thinned bond probability is not below one")
    return denominators, closed


def partition_law(target, size):
    """Exact law of the component partition of the thinned graph on one block.

    Returns {sorted tuple of block masks: integer numerator} and the common
    denominator.  See P2 in the module docstring.
    """
    denominators, closed = thinned_bonds(target, size)
    full = (1 << size) - 1
    members = [sites_of(mask) for mask in range(full + 1)]

    inside = [1] * (full + 1)
    for mask in range(1, full + 1):
        top = members[mask][-1]
        rest = mask ^ (1 << top)
        value = inside[rest]
        for site in members[rest]:
            value *= denominators[top - site]
        inside[mask] = value

    cache = {}

    def all_closed(left, right):
        key = (left, right)
        if key not in cache:
            value = 1
            for i in members[left]:
                for j in members[right]:
                    value *= closed[abs(i - j)]
            cache[key] = value
        return cache[key]

    connected = [0] * (full + 1)
    for mask in range(1, full + 1):
        low = mask & -mask
        others = mask ^ low
        value = inside[mask]
        sub = (others - 1) & others if others else -1
        while sub >= 0:
            part = low | sub
            rest = mask ^ part
            value -= connected[part] * inside[rest] * all_closed(part, rest)
            sub = (sub - 1) & others if sub else -1
        connected[mask] = value

    law = {}

    def split(remaining, blocks, numerator):
        if not remaining:
            law[tuple(sorted(blocks))] = numerator
            return
        low = remaining & -remaining
        others = remaining ^ low
        sub = others
        while True:
            part = low | sub
            rest = remaining ^ part
            split(rest, blocks + [part], numerator * connected[part] * all_closed(part, rest))
            if not sub:
                break
            sub = (sub - 1) & others

    split(full, [], 1)
    denominator = inside[full]
    if len(law) != bell_number(size):
        raise ValueError("partition recursion did not produce every set partition")
    if min(law.values()) <= 0:
        raise ValueError("partition recursion produced a nonpositive mass")
    if sum(law.values()) != denominator:
        raise ValueError("partition law does not sum to one")
    return law, denominator


def read_block(raw, size, label):
    if (type(raw) is not list or not raw or any(type(site) is not int for site in raw)
            or any(not 0 <= site < size for site in raw)
            or any(left >= right for left, right in zip(raw, raw[1:]))):
        raise ValueError(f"{label}: a set must be a nonempty increasing list of sites")
    return sum(1 << site for site in raw)


def read_selection_table(table, size, expected):
    """Parse and validate the table.  Returns {partition key: {block mask: weight}}."""
    if type(table) is not list:
        raise ValueError("selection_table must be a list")
    if len(table) > len(expected):
        raise ValueError(f"selection_table has {len(table)} rows for {len(expected)} set partitions")
    full = (1 << size) - 1
    rows = {}
    for number, entry in enumerate(table):
        label = f"selection row {number}"
        if type(entry) is not dict or entry.keys() != {"partition", "weights"}:
            raise ValueError(f"{label}: expected partition and weights")
        if type(entry["partition"]) is not list or type(entry["weights"]) is not list:
            raise ValueError(f"{label}: partition and weights must be lists")
        blocks = []
        union = 0
        for raw in entry["partition"]:
            block = read_block(raw, size, label)
            if union & block:
                raise ValueError(f"{label}: partition blocks overlap")
            union |= block
            blocks.append(block)
        if union != full:
            raise ValueError(f"{label}: partition does not cover the block")
        key = tuple(sorted(blocks))
        if key in rows:
            raise ValueError(f"{label}: partition is listed twice")
        if key not in expected:
            raise ValueError(f"{label}: partition is not a set partition of the block")
        weights = {}
        for item in entry["weights"]:
            if type(item) is not list or len(item) != 2:
                raise ValueError(f"{label}: a weight must be [set, rational]")
            block = read_block(item[0], size, label)
            if block not in blocks:
                raise ValueError(f"{label}: weight on a set that is not a component of its partition")
            if block in weights:
                raise ValueError(f"{label}: component is weighted twice")
            try:
                weights[block] = unsigned_fraction(item[1], 12)
            except ValueError:
                raise ValueError(f"{label}: weight must be a nonnegative integer or p/q string "
                                 "with at most 12 digits per part") from None
        if sum(weights.values()) != 1:
            raise ValueError(f"{label}: selection weights do not sum to one")
        rows[key] = weights
    if len(rows) != len(expected):
        raise ValueError("selection_table must list every set partition exactly once "
                         f"({len(rows)} of {len(expected)} present)")
    return rows


def squared_size_table(law):
    """The |S|^2 selection law of the adaptive-block-excursion schema."""
    rows = {}
    for key in law:
        squares = [mask.bit_count()**2 for mask in key]
        total = sum(squares)
        rows[key] = {mask: Fraction(square, total) for mask, square in zip(key, squares)}
    return rows


def match_masses(law, denominator, rows, state_masks):
    """Exact h_S and pinned root law h0_S.  Returns (h numerators, h denominator, h0 numerators)."""
    grid = 1
    for weights in rows.values():
        for weight in weights.values():
            grid = lcm(grid, weight.denominator)
            if grid > MAX_SELECTION_DENOMINATOR:
                raise ValueError("selection weights need a common denominator above 10^12")
    match = dict.fromkeys(state_masks, 0)
    root = dict.fromkeys(state_masks, 0)
    for key, mass in law.items():
        for block, weight in rows[key].items():
            scaled = weight.numerator * (grid // weight.denominator)
            match[block] += mass * scaled * scaled
        for block in key:
            if block & 1:
                root[block] += mass
    if sum(root.values()) != denominator:
        raise ValueError("pinned root law does not sum to one")
    return ([match[mask] for mask in state_masks], denominator * grid * grid,
            [root[mask] for mask in state_masks])


def bridge_classes(size, states):
    """Count vector over the offsets t - s + size - 1 of every ordered pair of states."""
    width = 2 * size - 1
    indices = {}
    classes = []
    rows = []
    for start in states:
        row = []
        for end in states:
            counts = [0] * width
            for left in start:
                for right in end:
                    counts[size - 1 + right - left] += 1
            counts = tuple(counts)
            if counts not in indices:
                indices[counts] = len(classes)
                classes.append(counts)
            row.append(indices[counts])
        rows.append(row)
    return classes, rows


def power_plan(classes):
    """Parent-first plan (parent, offset, count) for the products of each class."""
    indices = {(): 0}
    plan = []
    terminals = []
    for counts in classes:
        prefix = ()
        parent = 0
        for offset, count in enumerate(counts):
            if count:
                prefix += ((offset, count),)
                if prefix not in indices:
                    plan.append((parent, offset, count))
                    indices[prefix] = len(plan)
                parent = indices[prefix]
        terminals.append(parent)
    return plan, terminals


def exact_bridge_costs(target, size, squares, classes):
    """Units of 1/SCALE: sum over the exact jumps of pi_r^2 miss / (1 - miss), rounded up."""
    plan, terminals = power_plan(classes)
    highest = max(max(counts) for counts in classes)
    misses = [1] * (len(plan) + 1)
    totals = misses.copy()
    costs = [0] * len(classes)
    opened = target.numerator * BOND_GRID
    for jump, square in enumerate(squares, 1):
        first = size * jump - size + 1
        closed_powers = []
        total_powers = []
        for distance in range(first, first + 2 * size - 1):
            denominator = bond_denominator(target.denominator, distance)
            closed = denominator - opened
            if closed <= 0:
                raise ValueError("thinned bond probability is not below one")
            closed_row, total_row = [1], [1]
            for _ in range(highest):
                closed_row.append(closed_row[-1] * closed)
                total_row.append(total_row[-1] * denominator)
            closed_powers.append(closed_row)
            total_powers.append(total_row)
        for index, (parent, offset, count) in enumerate(plan, 1):
            misses[index] = misses[parent] * closed_powers[offset][count]
            totals[index] = totals[parent] * total_powers[offset][count]
        for index, terminal in enumerate(terminals):
            miss = misses[terminal]
            costs[index] += ceil_div(square * miss, SCALE * (totals[terminal] - miss))
    return costs


def class_costs(target, size, alpha, cutoff, classes):
    """Upper endpoints of K per class in units of 1/SCALE, and an upper endpoint of W."""
    one = [Fraction(1)]
    squares, a_tail, w_upper = v3.renewal_bounds(alpha, one, one, cutoff)
    split = min(cutoff, EXACT_JUMPS)
    near = exact_bridge_costs(target, size, squares[:split], classes)
    # check_v4 describes a class by its sorted list of shifted offsets.
    signatures = [tuple(offset for offset, count in enumerate(counts) for _ in range(count))
                  for counts in classes]
    distant = v4.distant_bridge_costs(target, size, squares, split, signatures)
    tail = a_tail * v4.bridge_tail_constant(target, size, cutoff)
    costs = []
    for exact, far, counts in zip(near, distant, classes, strict=True):
        rest = far + tail / sum(counts)
        costs.append(exact + ceil_div(rest.numerator * SCALE, rest.denominator))
    return costs, w_upper


def contraction(costs, classes_of, w_upper, match, match_denominator, vector):
    """Upper endpoints of (T v)_S / v_S for every state, in exact arithmetic."""
    grid = lcm(*(value.denominator for value in vector))
    scaled = [value.numerator * (grid // value.denominator) for value in vector]
    weighted = [h * v for h, v in zip(match, scaled, strict=True)]
    immediate = [sum(costs[index] * weight for index, weight in zip(row, weighted, strict=True))
                 for row in classes_of]
    # immediate[S] is (E v)_S in units of 1 / (SCALE * match_denominator * grid).
    after_gap = (w_upper - 1) * Fraction(
        sum(h * value for h, value in zip(match, immediate, strict=True)), match_denominator)
    unit = SCALE * match_denominator * grid
    return [(value + after_gap) / (unit * v) for value, v in zip(immediate, vector, strict=True)]


def decimal_up(value):
    whole, fraction = divmod(ceil_div(value.numerator * DISPLAY_GRID, value.denominator), DISPLAY_GRID)
    return f"{whole}.{fraction:012d}"


def selection_result(data):
    schema = data["schema"]
    if data.keys() != SCHEMA_FIELDS[schema]:
        raise ValueError(f"schema {schema} expects exactly the fields "
                         + ", ".join(sorted(SCHEMA_FIELDS[schema])))
    size, cutoff, target_text = data["block_size"], data["cutoff"], data["target"]
    if type(size) is not int or not 1 <= size <= MAX_BLOCK:
        raise ValueError(f"block_size must be an integer in [1,{MAX_BLOCK}]")
    if type(cutoff) is not int or not 4 <= cutoff <= MAX_CUTOFF:
        raise ValueError(f"cutoff must be an integer in [4,{MAX_CUTOFF}]")
    if (not isinstance(target_text, str) or not re.fullmatch(r"0\.[0-9]{1,8}", target_text)
            or (target := Fraction(target_text)) == 0):
        raise ValueError("target must be a decimal in (0,1) with at most eight decimal places")
    alpha = read_rational(data["alpha"])
    if not Fraction(1, 4) < alpha < Fraction(1, 2):
        raise ValueError("alpha must be strictly between 1/4 and 1/2")
    if read_rational(data["tilt"]) != 0:
        raise ValueError(f"schema {schema} requires zero tilt")

    states = v3.states_for(size)
    v4.check_integer_rows(data["states"], [list(state) for state in states],
                          "states must list every nonempty component in canonical order")
    vector = data["vector"]
    if not isinstance(vector, list) or len(vector) != len(states):
        raise ValueError("vector must have one positive entry per state")
    vector = [unsigned_fraction(value, 12) for value in vector]
    if min(vector) <= 0:
        raise ValueError("vector must have one positive entry per state")

    law, denominator = partition_law(target, size)
    if schema == "selection-table":
        rows = read_selection_table(data["selection_table"], size, law)
    else:
        rows = squared_size_table(law)
    state_masks = [sum(1 << site for site in state) for state in states]
    match, match_denominator, root = match_masses(law, denominator, rows, state_masks)

    classes, classes_of = bridge_classes(size, states)
    costs, w_upper = class_costs(target, size, alpha, cutoff, classes)
    ratios = contraction(costs, classes_of, w_upper, match, match_denominator, vector)
    eta = max(ratios)
    bound = f"contraction ratio <= {decimal_up(eta)}"
    failing = [index for index, ratio in enumerate(ratios) if ratio >= 1]
    if failing:
        raise ValueError(f"no strict contraction ({bound}, {len(failing)} of {len(ratios)} rows fail, "
                         f"first failing state {list(states[failing[0]])})")
    start = sum(Fraction(h, denominator) * v for h, v in zip(root, vector, strict=True))
    theta = (1 - eta) * min(vector) / start
    whole, fraction = divmod(theta.numerator * DISPLAY_GRID // theta.denominator, DISPLAY_GRID)
    return target_text, (f"exact v5 pending review, schema={schema}, block_size={size}, cutoff={cutoff}, "
                         f"partitions={len(law)}, {bound}, theta >= {whole}.{fraction:012d}")


def main():
    try:
        if len(sys.argv) != 2:
            raise ValueError("expected one artifact path")
        with Path(sys.argv[1]).open("rb") as artifact:
            raw = artifact.read(MAX_ARTIFACT_BYTES + 1)
    except (OSError, ValueError):
        return v4.main()
    schema = None
    if len(raw) <= MAX_ARTIFACT_BYTES:
        try:
            data = json.loads(raw.decode("utf-8"))
            if isinstance(data, dict) and isinstance(data.get("schema"), str):
                schema = data["schema"]
        except (ValueError, RecursionError):
            pass
    if schema not in SCHEMA_FIELDS:
        return v4.main()
    try:
        target, detail = selection_result(json.loads(raw.decode("utf-8"), object_pairs_hook=v3.unique_object))
    except (ValueError, RecursionError) as error:
        print(f"RESULT valid=false score=0 detail={json.dumps(str(error))}")
        return 1
    print(f"RESULT valid=true score={target} detail={json.dumps(detail)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
