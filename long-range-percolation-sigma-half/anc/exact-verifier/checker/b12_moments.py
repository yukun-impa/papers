"""One-pass exact partition moments for the twelve-site checker preview."""

import argparse
from fractions import Fraction
from time import perf_counter
from typing import NamedTuple

from check_v3 import states_for
from check_v5 import bell_number, thinned_bonds
from check_v6 import Reject
from check_v7 import MAX_DENOMINATOR, MAX_MULTIPLIER, MIN_BLOCK


MAX_BLOCK = 12


class Moments(NamedTuple):
    mu: Fraction
    match: list[int]
    match_denominator: int
    root: list[int]
    law_denominator: int
    partitions: int


def _partition_masses(target, size):
    """Return the v5 denominator and an iterator of (masks, mass, pinned mask)."""
    edge_denominators, closed = thinned_bonds(target, size)
    limit = 1 << size
    full = limit - 1
    inside = [1] * limit
    closed_inside = [1] * limit
    connected = [0] * limit
    for mask in range(1, limit):
        low = mask & -mask
        others = mask ^ low
        total, all_closed = inside[others], closed_inside[others]
        remaining = others
        while remaining:
            bit = remaining & -remaining
            distance = bit.bit_length() - low.bit_length()
            total *= edge_denominators[distance]
            all_closed *= closed[distance]
            remaining ^= bit
        inside[mask], closed_inside[mask] = total, all_closed

        # Subtract every proper choice for the component of the least site.
        # The complement is unrestricted and the edges across the cut are closed.
        value = total
        sub = others
        while sub:
            sub = (sub - 1) & others
            part = low | sub
            rest = others ^ sub
            cross = all_closed // (closed_inside[part] * closed_inside[rest])
            value -= connected[part] * inside[rest] * cross
        connected[mask] = value

    blocks = []

    def visit(remaining, mass):
        if not remaining:
            yield tuple(sorted(blocks)), mass, blocks[0]
            return

        # Descending masks for the block containing the least remaining site
        # give descending lexicographic order on tuples in least-site order.
        low = remaining & -remaining
        others = remaining ^ low
        sub = others
        while True:
            part = low | sub
            # In mass, all edges inside remaining are currently closed. Swap
            # the all-closed factor for part with its connected-graph sum.
            # The quotient is exact since every edge of part is still closed.
            part_mass = mass // closed_inside[part] * connected[part] if sub else mass
            blocks.append(part)
            yield from visit(others ^ sub, part_mass)
            blocks.pop()
            if not sub:
                break
            sub = (sub - 1) & others

    return inside[full], visit(full, closed_inside[full])


def stream_moments(target, size, denominator, rows):
    """Validate canonical (multiplier, numerators) rows and return v7/v8 moments.

    ``target`` is a Fraction with 0 < target < 1. Row numerators are in
    increasing block-mask order. The output vectors are in v3 state order.
    The source must stay open through the final exhaustion check.
    """
    if type(size) is not int or not MIN_BLOCK <= size <= MAX_BLOCK:
        raise Reject(f"block size must be an integer in [{MIN_BLOCK},{MAX_BLOCK}]")
    if type(denominator) is not int or not 1 <= denominator <= MAX_DENOMINATOR:
        raise Reject("selection denominator must be an integer in [1,10^12]")
    if not isinstance(target, Fraction) or not 0 < target < 1:
        raise Reject("target must be a Fraction in (0,1)")

    law_denominator, law = _partition_masses(target, size)
    match = [0] * (1 << size)
    root = [0] * (1 << size)
    partitions = 0
    total_mass = first = second = 0
    row_iter = iter(rows)
    end = object()
    for index, (masks, mass, pinned) in enumerate(law):
        row = next(row_iter, end)
        if row is end:
            raise Reject(f"unexpected end of row stream at row {index}")
        if type(row) not in (tuple, list) or len(row) != 2:
            raise Reject(f"row {index} must contain one multiplier and a numerator sequence")
        multiplier, numerators = row
        if type(multiplier) is not int or not 1 <= multiplier <= MAX_MULTIPLIER:
            raise Reject(f"multiplier {index} must be an integer in [1,10^12]")
        if type(numerators) not in (tuple, list) or len(numerators) != len(masks):
            raise Reject(f"numerator row {index} must have {len(masks)} entries")
        if mass <= 0:
            raise Reject(f"nonpositive partition mass at row {index}")

        weighted = mass * multiplier
        squared = weighted * multiplier
        row_sum = 0
        for mask, value in zip(masks, numerators, strict=True):
            if type(value) is not int or not 0 <= value <= denominator:
                raise Reject(f"numerator row {index} entries must be integers in [0,{denominator}]")
            row_sum += value
            if value:
                match[mask] += squared * value * value
        if row_sum != denominator:
            raise Reject(f"numerator row {index} sums to {row_sum}, expected {denominator}")

        partitions += 1
        total_mass += mass
        root[pinned] += mass
        first += weighted
        second += squared

    if next(row_iter, end) is not end:
        raise Reject(f"trailing row after {partitions} canonical partitions")
    if partitions != bell_number(size):
        raise Reject("partition recursion did not produce every set partition")
    if total_mass != law_denominator:
        raise Reject("partition law does not sum to one")
    if sum(root[1::2]) != law_denominator:
        raise Reject("pinned root law does not sum to one")

    first_squared = first * first
    mu = Fraction(law_denominator * second, first_squared)
    if mu < 1:
        raise Reject("internal error: E[M^2] < 1")
    state_masks = [sum(1 << site for site in state) for state in states_for(size)]
    return Moments(mu, [law_denominator * match[mask] for mask in state_masks],
                   denominator * denominator * first_squared,
                   [root[mask] for mask in state_masks], law_denominator, partitions)


def _synthetic_rows(size, denominator):
    """Bounded-storage benchmark input, using only the cardinality of each split."""
    def arities(remaining, blocks):
        if not remaining:
            yield blocks
            return
        for sub in range((1 << (remaining - 1)) - 1, -1, -1):
            yield from arities(remaining - 1 - sub.bit_count(), blocks + 1)

    templates = [()]
    for arity in range(1, size + 1):
        base, extra = divmod(denominator, arity)
        templates.append(tuple(base + (index < extra) for index in range(arity)))
    for index, arity in enumerate(arities(size, 0)):
        yield 1 + index % 101, templates[arity]


def main():
    import resource

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--benchmark", type=int, choices=range(MIN_BLOCK, 11), required=True,
                        metavar="SIZE", help="time a synthetic stream at block size 2 through 10")
    size = parser.parse_args().benchmark
    denominator = 1000
    start = perf_counter()
    result = stream_moments(Fraction("0.4101"), size, denominator,
                            _synthetic_rows(size, denominator))
    elapsed = perf_counter() - start
    print(f"b={size} partitions={result.partitions} states={len(result.match)} "
          f"pinned_states={sum(mass > 0 for mass in result.root)} "
          f"law_den_bits={result.law_denominator.bit_length()} "
          f"mu_bits={result.mu.numerator.bit_length()}/{result.mu.denominator.bit_length()} "
          f"match_bits={max(result.match).bit_length()}/{result.match_denominator.bit_length()} "
          f"root_max_bits={max(result.root).bit_length()} seconds={elapsed:.3f} "
          f"peak_rss_kib={resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}")


if __name__ == "__main__":
    main()
