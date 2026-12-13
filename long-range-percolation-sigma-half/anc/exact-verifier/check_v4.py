"""Pending review: extend the block-excursion verifier to six sites."""

from fractions import Fraction
from itertools import combinations
import json
from math import isqrt, prod
from pathlib import Path
import re
import sys

import check_v3 as v3
from check import MAX_CUTOFF, SCALE, ceil_div, read_rational
from check_v3 import BOND_GRID, bond_denominator, ceil_sqrt, unsigned_fraction


MAX_ARTIFACT_BYTES = 512 * 1024
EXACT_JUMPS = 1024
ASSERTIONS = {"reflection_orbits", "bridge_signatures", "tail_constant"}
THINNING_FACTOR = 1 + Fraction(1, BOND_GRID)


def reflection_orbits(size):
    """Yield the canonical mask and its reflection for each graph orbit."""
    edges = list(combinations(range(size), 2))
    reflected = [edges.index((size - 1 - right, size - 1 - left)) for left, right in edges]
    for mask in range(1 << len(edges)):
        reverse = sum(1 << j for i, j in enumerate(reflected) if mask & (1 << i))
        if mask <= reverse:
            yield mask, reverse


def internal_masses(target, size, states, orbits):
    """Enumerate Bernoulli weights with a common denominator for all graphs."""
    edges = list(combinations(range(size), 2))
    opened = target.numerator * BOND_GRID
    denominators = [bond_denominator(target.denominator, right - left) for left, right in edges]
    closed = [denominator - opened for denominator in denominators]
    denominator = prod(denominators)
    state_masks = [sum(1 << site for site in state) for state in states]
    reflected = {mask: sum(1 << (size - 1 - site) for site in state)
                 for mask, state in zip(state_masks, states, strict=True)}
    masses = [0] * (1 << size)
    for mask, reverse in orbits:
        components = [1 << site for site in range(size)]
        mass = 1
        for index, (left, right) in enumerate(edges):
            if mask & (1 << index):
                mass *= opened
                joined = components[left] | components[right]
                for site in range(size):
                    if joined & (1 << site):
                        components[site] = joined
            else:
                mass *= closed[index]
        for component in set(components):
            masses[component] += mass
            if mask != reverse:
                masses[reflected[component]] += mass
    return [Fraction(masses[mask], denominator) for mask in state_masks]


def bridge_classes(size, states):
    """Compute the distance multiset of every ordered pair, with repetitions."""
    pairs = [[tuple(sorted(size - 1 + right - left for left in start for right in end))
              for end in states] for start in states]
    signatures = sorted({signature for row in pairs for signature in row})
    indices = {signature: index for index, signature in enumerate(signatures)}
    return signatures, [[indices[signature] for signature in row] for row in pairs]


def prefix_products(signatures):
    """Build a parent-first plan for the two integer products per signature."""
    indices = {(): 0}
    plan = []
    terminals = []
    for signature in signatures:
        parent = 0
        for length, offset in enumerate(signature, 1):
            prefix = signature[:length]
            if prefix not in indices:
                plan.append((len(plan) + 1, parent, offset))
                indices[prefix] = len(plan)
            parent = indices[prefix]
        terminals.append(parent)
    return plan, terminals


def exact_bridge_costs(target, size, squares, signatures):
    """Compute finite bridge odds with exact products and upward summand rounding."""
    plan, terminals = prefix_products(signatures)
    misses = [1] * (len(plan) + 1)
    denominators = misses.copy()
    totals = [0] * len(signatures)
    numerator = target.numerator * BOND_GRID
    for jump, square in enumerate(squares, 1):
        first = size * jump - size + 1
        bonds = [bond_denominator(target.denominator, d) for d in range(first, first + 2 * size - 1)]
        closed = [denominator - numerator for denominator in bonds]
        for index, parent, offset in plan:
            misses[index] = misses[parent] * closed[offset]
            denominators[index] = denominators[parent] * bonds[offset]
        for index, terminal in enumerate(terminals):
            miss = misses[terminal]
            totals[index] += ceil_div(square * miss, SCALE * (denominators[terminal] - miss))
    return [Fraction(total, SCALE) for total in totals]


def distant_bridge_costs(target, size, squares, split, signatures):
    """Upper bounds for split < r <= N using Jensen and a Taylor remainder."""
    if split == len(squares):
        return [Fraction(0)] * len(signatures)

    square_sum = root_sum = power_sum = 0
    root_scale = SCALE**2
    for index in range(split, len(squares)):
        square = squares[index]
        distance = size * (index + 1)
        root = isqrt(distance * root_scale)
        square_sum += square
        root_sum += square * root
        power_sum += square * distance * (root + 1)
    constant = Fraction(power_sum, SCALE**3)
    linear_lo = Fraction(3 * root_sum, 2 * SCALE**3)
    linear_hi = Fraction(3 * (root_sum + square_sum), 2 * SCALE**3)
    quadratic = Fraction(3 * square_sum, 8 * SCALE**2 * isqrt(size * split + 1))
    factor = THINNING_FACTOR / target

    costs = []
    for signature in signatures:
        count = len(signature)
        mean = Fraction(sum(signature), count) - (size - 1)
        linear = linear_hi if mean >= 0 else linear_lo
        costs.append(factor * (constant + mean * linear + mean**2 * quadratic) / count)
    return costs


def bridge_tail_constant(target, size, cutoff):
    stretch = Fraction(size * cutoff + size - 1, cutoff)
    sqrt_hi = Fraction(ceil_sqrt(ceil_div(stretch.numerator * SCALE**2, stretch.denominator)), SCALE)
    return THINNING_FACTOR * stretch * sqrt_hi / target


def excursion_ratio(target, size, states, masses, vector, alpha, p, q, cutoff,
                    signatures, classes, tail_constant):
    squares, a_tail, w_upper = v3.renewal_bounds(alpha, p, q, cutoff)
    split = min(cutoff, EXACT_JUMPS)
    exact = exact_bridge_costs(target, size, squares[:split], signatures)
    distant = distant_bridge_costs(target, size, squares, split, signatures)
    tail = a_tail * tail_constant
    costs = [near + far + tail / len(signature)
             for near, far, signature in zip(exact, distant, signatures, strict=True)]

    match = [mass * Fraction(len(state), size)**2 for mass, state in zip(masses, states, strict=True)]
    weighted = [h * v for h, v in zip(match, vector, strict=True)]
    immediate = [sum(costs[index] * weight for index, weight in zip(row, weighted, strict=True))
                 for row in classes]
    after_gap = (w_upper - 1) * sum(h * value for h, value in zip(match, immediate, strict=True))
    return max((value + after_gap) / v for value, v in zip(immediate, vector, strict=True))


def check_integer_rows(supplied, expected, message):
    if (not isinstance(supplied, list) or supplied != expected
            or any(any(type(entry) is not int for entry in row) for row in supplied)):
        raise ValueError(message)


def block_result(data):
    fields = data.keys() - ASSERTIONS - {"internal_probabilities"}
    if fields not in (v3.BLOCK_FIELDS | {"tilt"}, v3.BLOCK_FIELDS | {"P", "Q"},
                      v3.BLOCK_FIELDS | {"P", "Q", "tilt"}):
        raise ValueError("expected block parameters, tilt or P/Q, states and vector")
    if data["schema"] != "block-excursion":
        raise ValueError("expected schema block-excursion")
    size, cutoff, target_text = data["block_size"], data["cutoff"], data["target"]
    if type(size) is not int or not 1 <= size <= 6:
        raise ValueError("block_size must be an integer in [1,6]")
    if type(cutoff) is not int or not 4 <= cutoff <= MAX_CUTOFF:
        raise ValueError(f"cutoff must be an integer in [4,{MAX_CUTOFF}]")
    if (not isinstance(target_text, str) or not re.fullmatch(r"0\.[0-9]{1,8}", target_text)
            or (target := Fraction(target_text)) == 0):
        raise ValueError("target must be a decimal in (0,1) with at most eight decimal places")
    alpha = read_rational(data["alpha"])
    if not Fraction(1, 4) < alpha < Fraction(1, 2):
        raise ValueError("alpha must be strictly between 1/4 and 1/2")
    p, q = v3.increment_multiplier(data)

    states = v3.states_for(size)
    check_integer_rows(data["states"], [list(state) for state in states],
                       "states must list every nonempty component in canonical order")
    vector = data["vector"]
    if not isinstance(vector, list) or len(vector) != len(states):
        raise ValueError("vector must have one positive entry per state")
    vector = [unsigned_fraction(value, 12) for value in vector]
    if min(vector) <= 0:
        raise ValueError("vector must have one positive entry per state")

    orbits = list(reflection_orbits(size))
    if "reflection_orbits" in data:
        check_integer_rows(data["reflection_orbits"], [[mask, 1 + (mask != reverse)] for mask, reverse in orbits],
                           "reflection orbits differ from exact graph enumeration")
    signatures, classes = bridge_classes(size, states)
    if "bridge_signatures" in data:
        check_integer_rows(data["bridge_signatures"], [list(signature) for signature in signatures],
                           "bridge signatures differ from complete ordered-pair enumeration")
    tail_constant = bridge_tail_constant(target, size, cutoff)
    if "tail_constant" in data and unsigned_fraction(data["tail_constant"], 128) != tail_constant:
        raise ValueError("tail constant differs from recomputed upper multiplier")
    masses = internal_masses(target, size, states, orbits)
    if "internal_probabilities" in data:
        assertions = data["internal_probabilities"]
        if (not isinstance(assertions, list) or len(assertions) != len(states)
                or [unsigned_fraction(value, 240) for value in assertions] != masses):
            raise ValueError("internal probabilities differ from exact bond enumeration")

    ratio = excursion_ratio(target, size, states, masses, vector, alpha, p, q, cutoff,
                            signatures, classes, tail_constant)
    display_grid = 10**12
    whole, fraction = divmod(ceil_div(ratio.numerator * display_grid, ratio.denominator), display_grid)
    bound = f"contraction ratio <= {whole}.{fraction:012d}"
    if ratio >= 1:
        raise ValueError(f"no strict contraction ({bound})")
    return target_text, f"exact v4 pending review, block_size={size}, cutoff={cutoff}, {bound}"


def main():
    try:
        if len(sys.argv) != 2:
            raise ValueError("expected one artifact path")
        with Path(sys.argv[1]).open("rb") as artifact:
            raw = artifact.read(MAX_ARTIFACT_BYTES + 1)
        if len(raw) > MAX_ARTIFACT_BYTES:
            raise ValueError("artifact is too large")
        raw = raw.decode("utf-8")
        data = json.loads(raw)
        if isinstance(data, dict) and "schema" in data:
            size = data.get("block_size")
            if ASSERTIONS & data.keys() or (type(size) is int and size > 4):
                target, detail = block_result(json.loads(raw, object_pairs_hook=v3.unique_object))
                print(f"RESULT valid=true score={target} detail={json.dumps(detail)}")
                return 0
        return v3.main()
    except (OSError, ValueError, RecursionError) as error:
        print(f"RESULT valid=false score=0 detail={json.dumps(str(error))}")
        return 1


if __name__ == "__main__":
    sys.exit(main())
