"""Independent exact certificate for the geodesic lower bound (paper, Section 5).

Builds the radius-R transfer of recheck_geodesic.py, takes a floating Perron
vector, rounds it to positive integers, and then checks with exact integer
arithmetic that A v <= eta v row by row, where A is an entrywise UPPER bound on
the transfer at amplitude C (scale S = 2^62, all roundings directed upward).
If every row ratio is < 1, the expected number of shortest open paths of length
n from 0 decays geometrically, so C_c(1/2) >= C.

usage: python3 certify_geodesic.py C [radius]
"""
import sys, math
from fractions import Fraction
import numpy as np
import scipy.sparse as sp

sys.path.insert(0, __import__("os").path.dirname(__file__))
from recheck_geodesic import canon, CAPS  # own code (same folder)

S = 1 << 62

def bounds(C, r):
    """Integers L <= S*C*r^(-3/2) <= U."""
    N = (S * C.numerator) ** 2
    D = C.denominator ** 2 * r ** 3
    L = math.isqrt(N // D)
    U = math.isqrt(-(-N // D)) + 1
    return L, U

def transitions(st, R):
    incs, ex = st
    base, s = [], 0
    for h in incs:
        s += h; base.append(-s)
    rem = base + ([ex] if ex is not None else [])
    out = []
    for j in list(range(-32, 0)) + list(range(1, 33)):
        if j in rem:
            continue
        chords = [abs(j - x) for x in rem]
        seq = (j,) + incs
        n = 0
        while n < len(seq) and n < len(CAPS) and abs(seq[n]) <= CAPS[n]:
            n += 1
        cands = [b - j for b in base[n - 1:]] + ([ex - j] if ex is not None else [])
        best = None
        for c in cands:
            if abs(c) <= R and (best is None or abs(c) < abs(best)):
                best = c
        out.append((canon((seq[:n], best)), abs(j), chords))
    return out

def main(C, R):
    Cf = float(C)
    empty = ((), None)
    index, order = {empty: 0}, [empty]
    rows, cols, vals = [], [], []
    trans = []
    i = 0
    while i < len(order):
        tr = transitions(order[i], R)
        trans.append(tr)
        for dst, j, chords in tr:
            if dst not in index:
                index[dst] = len(order); order.append(dst)
            w = Cf * j ** -1.5
            for e in chords:
                w *= 1 - Cf * e ** -1.5
            rows.append(i); cols.append(index[dst]); vals.append(w)
        i += 1
    n = len(order)
    # long-step reset mass (upper bound): 2C * (sum_{r=33}^{4096} r^-1.5 + 2/sqrt(4096))
    tail_up = 0
    for r in range(33, 4097):
        tail_up += bounds(C, r)[1]
    tail_up = 2 * tail_up + 2 * (-(-(2 * S * C.numerator) // (64 * C.denominator)))
    tailf = tail_up / S
    for k in range(n):
        rows.append(k); cols.append(0); vals.append(tailf)
    T = sp.csr_matrix((vals, (rows, cols)), shape=(n, n))
    v = np.ones(n)
    for _ in range(4000):
        u = T @ v; u /= u.max()
        if np.max(np.abs(u - v)) < 1e-14:
            v = u; break
        v = u
    vi = [max(1, int(round(x * 2 ** 40))) for x in v]
    # exact upper rows
    LU = {r: bounds(C, r) for r in range(1, 200)}
    worst = Fraction(0)
    for k in range(n):
        acc = {}
        for dst, j, chords in trans[k]:
            num = LU[j][1]
            den = 1
            for e in chords:
                num *= S - LU[e][0]
                den *= S
            w = -(-num // den)                      # ceil, scale S
            d = index[dst]
            acc[d] = acc.get(d, 0) + w
        acc[0] = acc.get(0, 0) + tail_up
        lhs = sum(w * vi[d] for d, w in acc.items())
        ratio = Fraction(lhs, S * vi[k])
        if ratio > worst:
            worst = ratio
    q = math.ceil(worst * 10**12)
    print(f"C={C} radius={R} states={n} max row ratio <= {q // 10**12}.{q % 10**12:012d} "
          f"({'PASS' if worst < 1 else 'FAIL'})")
    if worst >= 1:
        raise SystemExit(1)

if __name__ == "__main__":
    main(Fraction(sys.argv[1]), int(sys.argv[2]) if len(sys.argv) > 2 else 16)
