"""Pending review: verify undirected block excursions and legacy renewals."""

from collections import deque
from fractions import Fraction
from itertools import combinations, product
import json
from math import isqrt
from pathlib import Path
import re
import sys

import check as v1
import check_v2 as v2
from check import MAX_CUTOFF, SCALE, ceil_div, read_rational


BOND_GRID = 10**6
DIMER_FIELDS = {"alpha", "cutoff", "target", "vector"}
BLOCK_FIELDS = DIMER_FIELDS | {"schema", "block_size", "states"}


def states_for(size):
    return [state for length in range(size, 0, -1)
            for state in combinations(range(size), length)]


def unsigned_fraction(value, digits):
    part = rf"[1-9][0-9]{{0,{digits - 1}}}"
    if not isinstance(value, str) or not re.fullmatch(rf"(?:0|{part})(?:/{part})?", value):
        raise ValueError("expected a nonnegative integer or p/q string")
    return Fraction(value)


def increment_multiplier(data):
    if "P" not in data:
        tilt = read_rational(data["tilt"])
        if not 0 <= tilt <= Fraction(1, 10):
            raise ValueError("tilt must be between 0 and 1/10")
        return [Fraction(1)], [Fraction(1), tilt] if tilt else [Fraction(1)]

    if "tilt" in data and read_rational(data["tilt"]) != 0:
        raise ValueError("P and Q already specify the multiplier; tilt must be zero")
    p, q = v2.read_polynomial(data["P"]), v2.read_polynomial(data["Q"])
    if p[0] != q[0] or q[0] == 0:
        raise ValueError("P(0) and Q(0) must be equal and nonzero")
    constant = q[0]
    p, q = [value / constant for value in p], [value / constant for value in q]
    legacy_tilt = len(p) == 1 and len(q) == 2 and 0 <= q[1] <= Fraction(1, 10)
    if sum(p) != sum(q) and not legacy_tilt:
        raise ValueError("P(1) and Q(1) must be equal for general v2 inputs")
    return p, q


def ceil_sqrt(n):
    return 1 + isqrt(n - 1)


def bond_denominator(target_denominator, distance):
    # The numerator of every thinned bond is C.numerator * BOND_GRID.
    return target_denominator * distance * ceil_sqrt(distance * BOND_GRID**2)


def internal_probabilities(target, size, states):
    """Probability that each state is a component of the thinned internal graph."""
    edges = list(combinations(range(size), 2))
    probabilities = [Fraction(target.numerator * BOND_GRID,
                              bond_denominator(target.denominator, j - i)) for i, j in edges]
    masses = dict.fromkeys(states, Fraction(0))
    for opened in product((False, True), repeat=len(edges)):
        components = [(site,) for site in range(size)]
        mass = Fraction(1)
        for (i, j), probability, is_open in zip(edges, probabilities, opened, strict=True):
            if is_open:
                mass *= probability
                if components[i] != components[j]:
                    joined = tuple(sorted(components[i] + components[j]))
                    for site in joined:
                        components[site] = joined
            else:
                mass *= 1 - probability
        for component in set(components):
            masses[component] += mass
    return list(masses.values())


def renewal_bounds(alpha, p, q, cutoff):
    """Squared step upper endpoints in units of SCALE**-2, upper A_tail and W."""
    b_ratios, g_ratios = v2.lag_ratios(cutoff, -alpha), v2.lag_ratios(cutoff, alpha)
    q_contraction = v2.tail_contraction(q, b_ratios, "Q")
    p_contraction = v2.tail_contraction(p, g_ratios, "P")
    anchors = deque(maxlen=3)
    step_squares = []
    w_sum = SCALE**2
    for n, (b, g, pi, u) in enumerate(v2.coefficient_enclosures(alpha, p, q, cutoff), 1):
        if pi[0] <= 0:
            raise ValueError(f"step positivity failed at n={n}")
        step_squares.append(pi[1]**2)
        w_sum += max(-u[0], u[1])**2
        anchors.appendleft((b, g, pi, u))

    b_anchors = [(b, pi) for b, _, pi, _ in list(anchors)[:len(q) - 1]]
    g_anchors = [(g, u) for _, g, _, u in list(anchors)[:len(p) - 1]]
    b_center, b_radius = v2.tail_envelope(p, q, b_ratios, q_contraction, b_anchors)
    if b_center <= b_radius:
        raise ValueError("step tail positivity failed")
    g_center, g_radius = v2.tail_envelope(q, p, g_ratios, p_contraction, g_anchors)

    last_b, last_g, _, _ = anchors[0]
    sqrt_hi = ceil_sqrt(cutoff * SCALE**2)
    a_tail = ((b_center + b_radius)**2 * Fraction(last_b[1]**2 * cutoff**2 * sqrt_hi, SCALE**3)
              / (2 * alpha - Fraction(1, 2)))
    w_tail = ((g_center + g_radius)**2 * Fraction(last_g[1]**2 * (cutoff + 1), SCALE**2)
              / (1 - 2 * alpha))
    return step_squares, a_tail, Fraction(w_sum, SCALE**2) + w_tail


def finite_bridge_costs(target, size, states, step_squares):
    """Upper endpoints of sum_r pi_r^2 times the closed-to-open bundle odds."""
    # Bridges with the same multiset of distances have the same probability.
    # Shift each offset into the index range of the per-jump bond table.
    shapes = [[tuple(sorted(size - 1 + j - i for i in left for j in right))
               for right in states] for left in states]
    totals = {shape: 0 for row in shapes for shape in row}
    numerator = target.numerator * BOND_GRID
    for jump, step_squared in enumerate(step_squares, 1):
        first = size * jump - (size - 1)
        bonds = []
        for distance in range(first, first + 2 * size - 1):
            denominator = bond_denominator(target.denominator, distance)
            bonds.append((denominator - numerator, denominator))
        for shape in totals:
            closed, total = 1, 1
            for index in shape:
                bond_closed, bond_total = bonds[index]
                closed *= bond_closed
                total *= bond_total
            totals[shape] += ceil_div(step_squared * closed, SCALE * (total - closed))
    return [[Fraction(totals[shape], SCALE) for shape in row] for row in shapes]


def excursion_ratio(target, size, states, masses, vector, alpha, p, q, cutoff):
    step_squares, a_tail, w_upper = renewal_bounds(alpha, p, q, cutoff)
    finite = finite_bridge_costs(target, size, states, step_squares)
    stretch = Fraction(size * cutoff + size - 1, cutoff)
    sqrt_hi = Fraction(ceil_sqrt(ceil_div(stretch.numerator * SCALE**2, stretch.denominator)), SCALE)
    tail = a_tail * stretch * sqrt_hi * (1 + Fraction(1, BOND_GRID)) / target

    sizes = list(map(len, states))
    match = [mass * Fraction(length, size)**2 for mass, length in zip(masses, sizes, strict=True)]
    weighted = [h * v for h, v in zip(match, vector, strict=True)]
    # E v keeps the already matched departure component for adjacent marks.
    immediate = [sum((cost + tail / (left * right)) * weight
                     for cost, right, weight in zip(row, sizes, weighted, strict=True))
                 for row, left in zip(finite, sizes, strict=True)]
    after_gap = (w_upper - 1) * sum(h * value for h, value in zip(match, immediate, strict=True))
    return max((value + after_gap) / v for value, v in zip(immediate, vector, strict=True))


def block_result(data):
    if data.keys() == DIMER_FIELDS:
        data = dict(data, schema="block-excursion", block_size=2, tilt="0/1",
                    states=[list(state) for state in states_for(2)])
    fields = data.keys() - {"internal_probabilities"}
    if fields not in (BLOCK_FIELDS | {"tilt"}, BLOCK_FIELDS | {"P", "Q"},
                      BLOCK_FIELDS | {"P", "Q", "tilt"}):
        raise ValueError("expected block parameters, tilt or P/Q, states and vector")
    if data["schema"] != "block-excursion":
        raise ValueError("expected schema block-excursion")
    size, cutoff, target_text = data["block_size"], data["cutoff"], data["target"]
    if type(size) is not int or not 1 <= size <= 4:
        raise ValueError("block_size must be an integer in [1,4]")
    if type(cutoff) is not int or not 4 <= cutoff <= MAX_CUTOFF:
        raise ValueError(f"cutoff must be an integer in [4,{MAX_CUTOFF}]")
    if (not isinstance(target_text, str) or not re.fullmatch(r"0\.[0-9]{1,8}", target_text)
            or (target := Fraction(target_text)) == 0):
        raise ValueError("target must be a decimal in (0,1) with at most eight decimal places")
    alpha = read_rational(data["alpha"])
    if not Fraction(1, 4) < alpha < Fraction(1, 2):
        raise ValueError("alpha must be strictly between 1/4 and 1/2")
    p, q = increment_multiplier(data)

    states = states_for(size)
    supplied = data["states"]
    if (not isinstance(supplied, list) or len(supplied) != len(states)
            or any(not isinstance(state, list) or any(type(site) is not int for site in state)
                   for state in supplied)
            or supplied != [list(state) for state in states]):
        raise ValueError("states must list every nonempty component in canonical order")
    vector = data["vector"]
    if not isinstance(vector, list) or len(vector) != len(states):
        raise ValueError("vector must have one positive entry per state")
    vector = [unsigned_fraction(value, 12) for value in vector]
    if min(vector) <= 0:
        raise ValueError("vector must have one positive entry per state")

    masses = internal_probabilities(target, size, states)
    if "internal_probabilities" in data:
        assertions = data["internal_probabilities"]
        if (not isinstance(assertions, list) or len(assertions) != len(states)
                or [unsigned_fraction(value, 128) for value in assertions] != masses):
            raise ValueError("internal probabilities differ from exact bond enumeration")

    ratio = excursion_ratio(target, size, states, masses, vector, alpha, p, q, cutoff)
    display_grid = 10**12
    whole, fraction = divmod(ceil_div(ratio.numerator * display_grid, ratio.denominator), display_grid)
    bound = f"contraction ratio <= {whole}.{fraction:012d}"
    if ratio >= 1:
        raise ValueError(f"no strict contraction ({bound})")
    return target_text, f"exact v3 pending review, block_size={size}, cutoff={cutoff}, {bound}"


def unique_object(pairs):
    data = dict(pairs)
    if len(data) != len(pairs):
        raise ValueError("duplicate JSON key")
    return data


def main():
    try:
        if len(sys.argv) != 2:
            raise ValueError("expected one artifact path")
        path = Path(sys.argv[1])
        if path.stat().st_size > 8192:
            raise ValueError("artifact is too large")
        raw = path.read_text(encoding="utf-8")
        data = json.loads(raw)
        if isinstance(data, dict) and ("schema" in data or data.keys() == DIMER_FIELDS):
            target, detail = block_result(json.loads(raw, object_pairs_hook=unique_object))
        elif isinstance(data, dict) and {"P", "Q"} & data.keys():
            return v2.main()
        else:
            return v1.main()
    except (OSError, ValueError, RecursionError) as error:
        print(f"RESULT valid=false score=0 detail={json.dumps(str(error))}")
        return 1
    print(f"RESULT valid=true score={target} detail={json.dumps(detail)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
