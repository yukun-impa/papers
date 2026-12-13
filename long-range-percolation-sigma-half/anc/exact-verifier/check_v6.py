"""Pending review: compact selection numerators for nine-site block excursions.

This file is the v6 checker. An experiment task cannot commit it under
``checker/``: ``orchestrator/project_merge.py`` rejects any ``checker/`` edit
from a task that is not kind ``checker``. A checker task can move this file
to ``checker/check_v6.py`` unchanged. It imports ``check_v5`` from that
directory either way.

Theorem certified
-----------------
Bonds {x, y} of Z are open independently with probability C |x-y|^(-3/2).
If this program prints ``RESULT valid=true score=C`` for an artifact of schema
``selection-numerators`` at block size 9, then the cluster of the origin is
infinite with positive probability at that C, so C_c(1/2) <= C.

Every other input is passed unchanged to ``check_v5.main()``. In particular
the selection-table and adaptive-block-excursion schemas, and every v1-v4
artifact, get the v5 verdict and output.

Proof steps
-----------
P1-P4 and P6 are the checks in ``check_v5``: thinned bonds, the integer
partition law, the selection weights, the match masses, and the exact integer
row contraction. The artifact stores one denominator and, in ``partition_law``
order, the numerator of each component. Components of one partition are in
increasing mask order. The checker rebuilds the law and does not read a
partition list.

P5 is the v5 kernel enclosure with a shorter exact prefix. Jumps
``1 <= r <= EXACT_JUMPS`` use the same integer products and upward rounding
as ``check_v5.exact_bridge_costs``. Later jumps use ``check_v4``'s Jensen
bound and Taylor remainder, whose ``1/sqrt(xi)`` constant is
``1/floor(sqrt(b * EXACT_JUMPS + 1))``. For every distant jump the block
distance is at least ``b * (EXACT_JUMPS + 1)``, so this constant is still a
lower bound on that distance and the remainder stays an upper bound. The
renewal tail is ``check_v4.bridge_tail_constant`` times the v3 tail of A.
Both pieces are directed: they can only raise a class cost. The row test
rejects the artifact unless every ratio is strictly below one.
"""

from fractions import Fraction
import json
from pathlib import Path
import re
import sys


_DIRECTORY = Path(__file__).resolve().parent
_CHECKER = _DIRECTORY if (_DIRECTORY / "check_v5.py").is_file() else _DIRECTORY.parent / "checker"
if str(_CHECKER) not in sys.path:
    sys.path.insert(0, str(_CHECKER))

import check_v4 as v4
import check_v5 as v5
import check_v3 as v3
from check import MAX_CUTOFF, SCALE, ceil_div, read_rational
from check_v3 import BOND_GRID, bond_denominator, unsigned_fraction


MAX_BYTES = 1024 * 1024
BLOCK_SIZE = 9
EXACT_JUMPS = 256
SCHEMA = "selection-numerators"
FIELDS = {"schema", "block_size", "target", "alpha", "tilt", "cutoff",
          "denominator", "numerators", "vector"}


def exact_bridge_costs(target, size, squares, classes):
    """Units of 1/SCALE for the exact jumps. Same products as check_v5."""
    plan, terminals = v5.power_plan(classes)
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
    """Upper endpoints of K per class in units of 1/SCALE, and an upper W."""
    one = [Fraction(1)]
    squares, a_tail, w_upper = v3.renewal_bounds(alpha, one, one, cutoff)
    split = min(cutoff, EXACT_JUMPS)
    near = exact_bridge_costs(target, size, squares[:split], classes)
    signatures = [tuple(offset for offset, count in enumerate(counts) for _ in range(count))
                  for counts in classes]
    distant = v4.distant_bridge_costs(target, size, squares, split, signatures)
    tail = a_tail * v4.bridge_tail_constant(target, size, cutoff)
    costs = []
    for exact, far, counts in zip(near, distant, classes, strict=True):
        rest = far + tail / sum(counts)
        costs.append(exact + ceil_div(rest.numerator * SCALE, rest.denominator))
    return costs, w_upper, split


def read_numerators(raw_rows, law, denominator):
    """Zip numerator rows with ``partition_law`` order. Returns the weight map."""
    if type(raw_rows) is not list or len(raw_rows) != len(law):
        raise ValueError(f"numerators must list {len(law)} partitions in partition_law order")
    if type(denominator) is not int or not 1 <= denominator <= v5.MAX_SELECTION_DENOMINATOR:
        raise ValueError("denominator must be an integer in [1,10^12]")
    rows = {}
    for key, raw in zip(law, raw_rows, strict=True):
        if (type(raw) is not list or len(raw) != len(key)
                or any(type(value) is not int or value < 0 for value in raw)
                or sum(raw) != denominator):
            raise ValueError("each numerator row must be nonnegative integers, one per "
                             "component in increasing mask order, summing to the denominator")
        rows[key] = {mask: Fraction(value, denominator) for mask, value in zip(key, raw, strict=True)
                     if value}
    return rows


def compact_result(data):
    if data.keys() != FIELDS:
        raise ValueError("schema selection-numerators expects exactly the fields "
                         + ", ".join(sorted(FIELDS)))
    if data["schema"] != SCHEMA:
        raise ValueError("expected schema selection-numerators")
    size, cutoff, target_text = data["block_size"], data["cutoff"], data["target"]
    if type(size) is not int or size != BLOCK_SIZE:
        raise ValueError(f"selection-numerators accepts only block_size {BLOCK_SIZE}")
    if type(cutoff) is not int or not 4 <= cutoff <= MAX_CUTOFF:
        raise ValueError(f"cutoff must be an integer in [4,{MAX_CUTOFF}]")
    if (not isinstance(target_text, str) or not re.fullmatch(r"0\.[0-9]{1,8}", target_text)
            or (target := Fraction(target_text)) == 0):
        raise ValueError("target must be a decimal in (0,1) with at most eight decimal places")
    alpha = read_rational(data["alpha"])
    if not Fraction(1, 4) < alpha < Fraction(1, 2):
        raise ValueError("alpha must be strictly between 1/4 and 1/2")
    if read_rational(data["tilt"]) != 0:
        raise ValueError("selection-numerators requires zero tilt")

    states = v3.states_for(size)
    vector = data["vector"]
    if not isinstance(vector, list) or len(vector) != len(states):
        raise ValueError("vector must have one positive entry per state")
    vector = [unsigned_fraction(value, 12) for value in vector]
    if min(vector) <= 0:
        raise ValueError("vector must have one positive entry per state")

    law, denominator = v5.partition_law(target, size)
    rows = read_numerators(data["numerators"], law, data["denominator"])
    state_masks = [sum(1 << site for site in state) for state in states]
    match, match_denominator, root = v5.match_masses(law, denominator, rows, state_masks)
    classes, classes_of = v5.bridge_classes(size, states)
    costs, w_upper, split = class_costs(target, size, alpha, cutoff, classes)
    ratios = v5.contraction(costs, classes_of, w_upper, match, match_denominator, vector)
    eta = max(ratios)
    bound = f"contraction ratio <= {v5.decimal_up(eta)}"
    failing = [index for index, ratio in enumerate(ratios) if ratio >= 1]
    if failing:
        shown = ",".join(str(index) for index in failing[:24])
        if len(failing) > 24:
            shown += f",... ({len(failing)} total)"
        raise ValueError(f"no strict contraction ({bound}, {len(failing)} of {len(ratios)} rows fail, "
                         f"first failing state {list(states[failing[0]])}, failing_rows=[{shown}])")
    start = sum(Fraction(mass, denominator) * value for mass, value in zip(root, vector, strict=True))
    theta = (1 - eta) * min(vector) / start
    whole, fraction = divmod(theta.numerator * v5.DISPLAY_GRID // theta.denominator, v5.DISPLAY_GRID)
    return target_text, (f"exact v6 pending review, schema={SCHEMA}, block_size={size}, cutoff={cutoff}, "
                         f"partitions={len(law)}, exact_prefix={split}, {bound}, "
                         f"theta >= {whole}.{fraction:012d}")


def main():
    if len(sys.argv) != 2:
        return v5.main()
    path = Path(sys.argv[1])
    try:
        file_size = path.stat().st_size
    except OSError:
        return v5.main()
    if file_size > MAX_BYTES:
        try:
            with path.open("rb") as handle:
                head = handle.read(8192)
        except OSError:
            return v5.main()
        if b"selection-numerators" in head:
            print('RESULT valid=false score=0 detail="artifact is too large"')
            return 1
        return v5.main()
    try:
        raw = path.read_bytes()
        probed = json.loads(raw.decode("utf-8"))
    except (OSError, ValueError, UnicodeError, RecursionError):
        return v5.main()
    if not isinstance(probed, dict) or probed.get("schema") != SCHEMA:
        return v5.main()
    try:
        target, detail = compact_result(json.loads(raw.decode("utf-8"), object_pairs_hook=v3.unique_object))
    except (ValueError, RecursionError) as error:
        print(f"RESULT valid=false score=0 detail={json.dumps(str(error))}")
        return 1
    print(f"RESULT valid=true score={target} detail={json.dumps(detail)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
