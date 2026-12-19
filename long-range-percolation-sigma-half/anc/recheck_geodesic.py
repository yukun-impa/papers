"""Independent floating-point check of the shortest-path (geodesic) lower bound
for 1D long-range percolation, p_r = C r^(-3/2).  Written from the rule as stated
in the paper (Section 5); imports none of the original checker code.

State: (incs, extra).  incs = signed increments of the remembered suffix, newest
first (positions of base vertices relative to the tip are -h1, -(h1+h2), ...);
extra = position of the one extra remembered vertex relative to the tip, or None.
A step j (1 <= |j| <= 32) is rejected if it lands on a remembered vertex.  Its
weight is C|j|^-1.5 * prod over remembered vertices x (old base and old extra) of
(1 - C|j - x|^-1.5).  The new suffix is the longest prefix of (j, h1, h2, h3)
with magnitudes <= (32, 10, 5, 2).  The new extra is the nearest (distance <= R)
old remembered vertex outside the new suffix, ties to the more recent.  Steps
with |j| > 32 go to the empty state with total weight 2 C zeta(3/2, 33).
States are identified with their reflections.

usage: python3 recheck_geodesic.py C [radius]
prints the number of reflection classes and the spectral radius of the transfer.
"""
import sys
from fractions import Fraction
import numpy as np
import scipy.sparse as sp
import mpmath as mp

CAPS = (32, 10, 5, 2)

def canon(st):
    incs, ex = st
    neg = (tuple(-h for h in incs), None if ex is None else -ex)
    key = lambda s: (s[0], (0, 0) if s[1] is None else (1, s[1]))
    return min(st, neg, key=key)

def step(st, j, C, R):
    incs, ex = st
    base = []
    s = 0
    for h in incs:
        s += h
        base.append(-s)            # positions rel. old tip, newest first
    rem = base + ([ex] if ex is not None else [])
    if j in rem:
        return None
    w = C * abs(j) ** -1.5
    for x in rem:
        w *= 1 - C * abs(j - x) ** -1.5
    seq = (j,) + incs
    n = 0
    while n < len(seq) and n < len(CAPS) and abs(seq[n]) <= CAPS[n]:
        n += 1
    new_incs = seq[:n]
    # new base holds old tip and old base[0 .. n-2]; dropped: base[n-1:], then ex
    cands = [b - j for b in base[n - 1:]] + ([ex - j] if ex is not None else [])
    best = None
    for c in cands:                 # recency order: newest first
        if abs(c) <= R and (best is None or abs(c) < abs(best)):
            best = c
    return canon((new_incs, best)), w

def main(C, R=16):
    empty = ((), None)
    index = {empty: 0}
    order = [empty]
    rows, cols, vals = [], [], []
    tail = 2 * C * float(mp.zeta(1.5, 33))
    i = 0
    while i < len(order):
        st = order[i]
        acc = {}
        for j in list(range(-32, 0)) + list(range(1, 33)):
            r = step(st, j, C, R)
            if r is None:
                continue
            dst, w = r
            if dst not in index:
                index[dst] = len(order)
                order.append(dst)
            acc[index[dst]] = acc.get(index[dst], 0.0) + w
        acc[0] = acc.get(0, 0.0) + tail
        for k, w in acc.items():
            rows.append(i); cols.append(k); vals.append(w)
        i += 1
    n = len(order)
    T = sp.csr_matrix((vals, (rows, cols)), shape=(n, n))
    v = np.ones(n)
    for _ in range(3000):
        u = T @ v
        lam = u.max() / v.max()
        u /= u.max()
        if np.max(np.abs(u - v)) < 1e-15:
            v = u
            break
        v = u
    u = T @ v
    ratio = u / v
    print(f"C={C} radius={R} states={n} entries={T.nnz} "
          f"row ratio range [{ratio.min():.12f}, {ratio.max():.12f}]")

if __name__ == "__main__":
    C = float(Fraction(sys.argv[1]))
    R = int(sys.argv[2]) if len(sys.argv) > 2 else 16
    main(C, R)
