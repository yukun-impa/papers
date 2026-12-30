#!/usr/bin/env python3
"""Check the finite table conditions and the necessary weight inequalities."""
from itertools import combinations

SHORT = (63, 1985, 0, 2047, 206, 1840)
# Hareesh-Rajan, arXiv:2612.37558v1, Example 7.
PERIOD = (0xFDD, 0x802, 0x527, 0x0D8, 0xDF2, 0x26D)

def distance(p, q, gap):
    return max((p & ~q).bit_count(), gap + (q & ~p).bit_count())

def all_messages(k, rows):
    result = []
    for x, y in combinations(range(1 << k), 2):
        i, j = x.bit_count(), y.bit_count()
        if i == j:
            continue
        p, q = rows[i % len(rows)], rows[j % len(rows)]
        result.append(max((x & ~y).bit_count() + (p & ~q).bit_count(),
                          (y & ~x).bit_count() + (q & ~p).bit_count()))
    assert min(result) >= 6
    return len(result), min(result)

def survivors(R, k):
    def extend(w):
        j = len(w)
        if j > k:
            yield w
            return
        for v in range(R + 1):
            m = [max(a, v + j - i) for i, a in enumerate(w)]
            if any(a < 6 or 6 + w[i] + v > R + a
                   for i, a in enumerate(m)):
                continue
            if any(18 + w[i] + w[l] + v >
                   R + max(w[i], w[l] + l - i) + m[i] + m[l]
                   for i, l in combinations(range(j), 2)):
                continue
            yield from extend(w + (v,))
    return list(extend(()))

def main():
    assert all(0 <= u < 1 << 11 for u in SHORT)
    assert all(0 <= u < 1 << 12 for u in PERIOD)
    short_checks = [distance(SHORT[i], SHORT[j], j-i)
                    for i, j in combinations(range(6), 2)]
    periodic_checks = [distance(PERIOD[i], PERIOD[j], (j-i) % 6)
                       for i in range(6) for j in range(6) if i != j]
    assert len(short_checks) == 15 and min(short_checks) == 6
    assert len(periodic_checks) == 30 and min(periodic_checks) == 6
    print("Short table row minima:",
          [min(distance(SHORT[i], SHORT[j], j-i)
               for j in range(i+1, 6)) for i in range(5)])
    print("Periodic table:", len(periodic_checks), "ordered pairs; minimum",
          min(periodic_checks))
    for k in range(4, 9):
        print("Exhaustive encoder, k =", k, "pairs and minimum:",
              all_messages(k, SHORT if k <= 5 else PERIOD))
    for R, k, expected in ((10, 4, 0), (11, 4, 38), (11, 5, 2), (11, 6, 0)):
        a = survivors(R, k)
        assert len(a) == expected, (R, k, len(a))
        print("Necessary weight tests:", R, k, len(a), "surviving tuples")
    print("All checks passed.")

if __name__ == "__main__":
    main()
