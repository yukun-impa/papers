"""Regenerate the row domains and index hints in LatinSquareMPFFourCheck.lean.

Use the cyclic order-four addition table in row-major order. Each domain
contains all complete rectangles of the given side sizes, in mask order.
A pair (j,k) suggests testing rows 0,j,k. Lean checks every suggestion,
including the full domains, without trusting this script. No randomness.
"""

from itertools import combinations

VERTICES = range(16)


def neighbours(i):
    row, col = divmod(i, 4)
    return {
        j for j in VERTICES
        if i != j and (row == j // 4 or col == j % 4
                       or (row + col - j // 4 - j % 4) % 4 == 0)
    }


GRAPH = [neighbours(i) for i in VERTICES]


def mask(points):
    return sum(1 << i for i in points)


def rectangles(a, b):
    for left in sorted(combinations(VERTICES, a), key=mask):
        common = set.intersection(*(GRAPH[i] for i in left))
        for right in sorted(combinations(common, b), key=mask):
            yield set(left), set(right)


def compatible(i, first, j, second):
    h, k = first
    p, q = second
    return (
        (j in h) == (i in p)
        and (j in k) == (i in q)
        and len(h & q) == len(k & p) == (j in GRAPH[i])
        and len(h & GRAPH[j]) == len(p & GRAPH[i])
        and len(k & GRAPH[j]) == len(q & GRAPH[i])
    )


def hint(domain, row):
    if 0 in row[0] | row[1]:
        return 0, 0
    possible = {
        i: [s for s in domain if i not in s[0] | s[1] and compatible(0, row, i, s)]
        for i in VERTICES[1:]
    }
    order = sorted(possible, key=lambda i: len(possible[i]))
    if not possible[order[0]]:
        return order[0], 0
    for j, k in combinations(order, 2):
        if not any(compatible(j, s, k, t) for s in possible[j] for t in possible[k]):
            return j, k
    raise ValueError(f"no three-row obstruction at {row}")


def literal(name, pairs, width):
    lines = [", ".join(map(str, pairs[i:i + width])) for i in range(0, len(pairs), width)]
    print(f"def {name} : List Row := [\n  " + ",\n  ".join(lines) + "]")


if __name__ == "__main__":
    for a, b in [(1, 9), (3, 3)]:
        domain = list(rectangles(a, b))
        literal(f"D{a}", [(mask(h), mask(k)) for h, k in domain], 6)
        literal(f"J{a}", [hint(domain, row) for row in domain], 10)
