#!/usr/bin/env python3
"""Exact, standard-library-only verification of the two finite certificates.

The triples and prime witness are extracted from the pinned Lean proof.
No SAT package, randomized search, external file, or network is required.
"""
from collections import Counter
from itertools import product
from math import isqrt

TRIPLES = (
    (1, 5, 7), (7, 13, 17), (7, 17, 23), (17, 25, 31),
    (1, 29, 41), (23, 37, 47), (31, 41, 49), (49, 61, 71),
    (47, 65, 79), (71, 85, 97), (7, 73, 103), (41, 85, 113),
    (41, 89, 119), (79, 101, 119), (7, 97, 137), (73, 125, 161),
    (119, 145, 167), (17, 137, 193), (47, 157, 217), (119, 185, 233),
    (1, 169, 239), (73, 193, 263), (241, 265, 287), (23, 205, 289),
    (287, 313, 337), (71, 281, 391), (337, 365, 391), (281, 365, 433),
    (193, 377, 497), (263, 433, 553), (343, 493, 607), (313, 493, 623),
    (41, 481, 679), (41, 505, 713), (217, 565, 769), (7, 565, 799),
    (607, 793, 943), (713, 845, 959), (161, 689, 961), (119, 769, 1081),
    (833, 965, 1081), (697, 937, 1127), (497, 965, 1271), (943, 1165, 1351),
    (1351, 1405, 1457), (103, 1157, 1633), (329, 1189, 1649), (1343, 1517, 1673),
    (1513, 1685, 1841), (241, 1369, 1921), (529, 1469, 2009), (679, 1525, 2047),
    (937, 1685, 2191), (137, 1565, 2209), (1169, 1781, 2231), (1649, 2041, 2369),
)

NEGATIVE_PRIMES = {
    7, 13, 31, 37, 41, 53, 61, 71, 79, 113,
    127, 149, 157, 193, 197, 199, 223, 239, 269, 277,
    281, 293, 313, 317, 337, 353, 359, 373, 389, 397,
    401, 421, 433, 479, 569, 593, 601, 613, 617, 631,
    641, 653, 661, 673, 701, 719, 751, 797, 821, 863,
    881, 929, 977, 991, 997, 1009, 1031, 1069, 1097, 1103,
    1117, 1153, 1201, 1217, 1223, 1229, 1249, 1277, 1279, 1381,
    1471, 1481, 1543, 1559, 1609, 1657, 1709, 1721, 1913, 2017,
    2087, 2239, 2273,
}

def require(condition, explanation):
    if not condition:
        raise ValueError(explanation)


def is_prime(n):
    return n >= 2 and all(n % d != 0 for d in range(2, isqrt(n) + 1))


def odd_factors(n):
    """Prime factors with odd multiplicity, via trial division."""
    require(n >= 1, "positive input required")
    factors = set()
    for d in range(2, isqrt(n) + 1):
        while n % d == 0:
            factors.symmetric_difference_update({d})
            n //= d
    if n > 1:
        factors.symmetric_difference_update({n})
    return factors


def triples_through(N):
    """Exhaustive enumeration; outer roots of a solution have equal parity."""
    for y in range(2, N + 1):
        for x in range(y - 2, 0, -2):
            q = (x*x + y*y) // 2
            z = isqrt(q)
            if z*z == q:
                require(x < z < y, "nontrivial ordering")
                yield (x, z, y)


def clauses_for(triples):
    """Ban every local assignment making the three signs equal.

    A positive literal p demands bit 1 at prime p; -p demands bit 0.
    A local forbidden assignment contributes the disjunction of its negated
    bit assignments. These clauses are exactly equivalent to avoidance.
    """
    factors = {n: odd_factors(n) for t in triples for n in t}
    clauses = []
    for t in triples:
        scope = sorted(set.union(*(factors[n] for n in t)))
        for bits in product((0, 1), repeat=len(scope)):
            a = dict(zip(scope, bits))
            signs = [sum(a[p] for p in factors[n]) % 2 for n in t]
            if signs[0] == signs[1] == signs[2]:
                clauses.append(tuple(p if a[p] == 0 else -p for p in scope))
    return clauses, factors


def satisfiable(clauses, counts):
    """Exact DPLL: restrict clauses by one literal and recurse."""
    counts["nodes"] += 1
    if not clauses:
        return True
    if () in clauses:
        return False
    # A deterministic policy permits reproducible operation counts.
    chosen = min(clauses, key=lambda c: (len(c), c))
    lit = chosen[0]

    def restrict(l):
        return [tuple(a for a in c if a != -l)
                for c in clauses if l not in c]

    if len(chosen) == 1:
        counts["unit"] += 1
        return satisfiable(restrict(lit), counts)
    counts["split"] += 1
    return (satisfiable(restrict(lit), counts)
            or satisfiable(restrict(-lit), counts))


def main():
    require(len(TRIPLES) == len(set(TRIPLES)) == 56, "forcing core size")
    require(all(1 <= x < z < y <= 2369 and x*x + y*y == 2*z*z
                for x, z, y in TRIPLES), "invalid forcing triple")
    clauses, factors = clauses_for(TRIPLES)
    variables = set.union(*factors.values())
    require(len(factors) == 106 and len(variables) == 35, "forcing core dimensions")
    require(len(clauses) == len(set(clauses)) == 348, "clause count")
    counts = Counter()
    require(not satisfiable(clauses, counts), "upper certificate is satisfiable")
    require(counts == {"nodes": 755, "unit": 612, "split": 71},
            "DPLL counts changed")
    print("upper: UNSAT; 56 triples, 35 variables, 348 clauses;",
          f"{counts['nodes']} nodes, {counts['unit']} unit steps, {counts['split']} splits")

    require(len(NEGATIVE_PRIMES) == 83 and all(p <= 2368 and is_prime(p)
                for p in NEGATIVE_PRIMES), "invalid negative-prime set")
    bits = [None] + [len(odd_factors(n) & NEGATIVE_PRIMES) % 2
                     for n in range(1, 2370)]
    require(bits[1] == 0, "unit")
    require(sum(bits[1:2369]) == 876, "negative-sign count")
    ordered_products = 0
    for a in range(1, 2369):
        for b in range(1, 2368 // a + 1):
            require(bits[a*b] == bits[a] ^ bits[b], "bounded product law")
            ordered_products += 1
    require(ordered_products == 18770, "product count")

    triples = list(triples_through(2368))
    require(len(triples) == 1778, "lower triple count")
    require(all(not (bits[x] == bits[z] == bits[y]) for x,z,y in triples),
            "lower certificate contains a hit")
    # The parameter test used in Lean gives a second exhaustive reduction.
    params = []
    scaled = set()
    for m in range(2, 49):
        for n in range(1, m):
            u, v = m*m - n*n, 2*m*n
            x, z, y = abs(u-v), m*m+n*n, u+v
            if y <= 2368:
                require(1 <= x < z < y and x*x+y*y == 2*z*z,
                        "invalid parameter row")
                params.append((x,z,y))
                scaled.update((d*x,d*z,d*y) for d in range(1,2368//y+1))
    require(len(params) == 696 and scaled == set(triples), "parameter coverage")
    print("lower: no hit in 1778 triples through 2368;",
          "83 negative primes, 876 negative values, 696 parameter pairs;",
          f"{ordered_products} ordered products verified")

    endpoint = [t for t in triples_through(2369) if t[2] == 2369]
    hits = sorted((x,z,y) for x,z,y in endpoint if bits[x] == bits[z] == bits[y])
    require(len(endpoint) == 4 and hits == [(1271,1901,2369), (1649,2041,2369)],
            "unexpected endpoint hits")
    print("endpoint hits:", hits)
    print("PASS")


if __name__ == "__main__":
    main()
