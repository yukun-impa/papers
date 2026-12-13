"""Independent floating-point recomputation of a reweighted block-selection
certificate for 1D long-range percolation, p(d) = C d^(-3/2).

Written from the mathematical statement only (paper, Section 3); it does not
import or reuse any of the original checker code. It reads the artifact's
multipliers, selection numerators and vector, and recomputes:
  * the exact-in-float thinned partition law of one block,
  * mu = E[M^2], h_S = E[M^2 q(S)^2],
  * W = sum_d u_d^2 for the Sibuya(alpha) renewal, F = 1 - 1/W,
  * K_SU = sum_{r>=1} pi_r^2 kappa_SU(r)  (direct sum + asymptotic tail),
  * T_SU = h_U (K_SU + c sum_A h_A K_AU), c = F/(1 - mu F),
  * eta = max_S (T v)_S / v_S.
This is a non-rigorous cross-check (double precision, asymptotic tail with
relative error far below 1e-6); the rigorous certificate is the exact checker.

usage: python3 recheck_reweighted.py ARTIFACT.json[.xz] [R1]
"""
import json, lzma, math, sys
from fractions import Fraction
from itertools import combinations
import numpy as np
import mpmath as mp

G = 10**6

def load(path):
    op = lzma.open if path.endswith(".xz") else open
    with op(path, "rt") as f:
        return json.load(f)

def thinned(Cf, d):
    # C*G / (d * ceil(G*sqrt(d)))
    s = math.isqrt(d * G * G - 1) + 1
    return Cf * G / (d * s)

def main(path, R1):
    A = load(path)
    b = A["block_size"]; C = Fraction(A["target"]); Cf = float(C)
    alpha = float(Fraction(A["alpha"]))
    assert Fraction(A.get("tilt", "0")) == 0
    full = (1 << b) - 1
    sites = [[i for i in range(b) if m >> i & 1] for m in range(full + 1)]
    p = [0.0] + [thinned(Cf, d) for d in range(1, b)]
    q = [1.0] + [1 - x for x in p[1:]]
    # closed(X,Y): all bonds between X and Y closed
    def closed(X, Y):
        v = 1.0
        for i in sites[X]:
            for j in sites[Y]:
                v *= q[abs(i - j)]
        return v
    # conn[X]: probability that X's internal bonds connect X
    conn = [0.0] * (full + 1)
    for X in range(1, full + 1):
        low = X & -X; rest = X ^ low
        v = 1.0  # P(anything) = 1, subtract disconnected: component of low is a proper subset
        sub = rest
        while True:
            part = low | sub
            if part != X:
                v -= conn[part] * closed(part, X ^ part)
            if sub == 0: break
            sub = (sub - 1) & rest
        conn[X] = v
    # partitions in the artifact's order (lowest site's block, sub descending)
    parts = []
    def split(rem, blocks, pr):
        if not rem:
            parts.append((tuple(sorted(blocks)), pr)); return
        low = rem & -rem; others = rem ^ low; sub = others
        while True:
            part = low | sub; r2 = rem ^ part
            split(r2, blocks + [part], pr * conn[part] * closed(part, r2))
            if not sub: break
            sub = (sub - 1) & others
    split(full, [], 1.0)
    P = np.array([pr for _, pr in parts])
    print(f"b={b} C={C} alpha={alpha} partitions={len(parts)} sum P={P.sum():.15f}")
    a = np.array(A["multipliers"], dtype=float) if "multipliers" in A else np.ones(len(parts))
    nums = A["numerators"]; den = A["denominator"]
    assert len(nums) == len(parts) == len(a)
    Ea = float(P @ a); M = a / Ea
    mu = float(P @ (M * M))
    states = [sum(1 << i for i in st) for k in range(b, 0, -1) for st in combinations(range(b), k)]
    idx = {m: i for i, m in enumerate(states)}
    n = len(states)
    h = np.zeros(n)
    for (blocks, _), pr, Mi, row in zip(parts, P, M, nums):
        assert len(row) == len(blocks) and sum(row) == den
        for B, num in zip(blocks, row):
            if num:
                h[idx[B]] += pr * (Mi * num / den) ** 2
    v = np.array([float(Fraction(x)) for x in A["vector"]])
    assert v.min() >= 1
    # Sibuya renewal: U(z) = (1-z)^(-alpha), W = sum u_d^2 = Gamma(1-2a)/Gamma(1-a)^2
    W = float(mp.gamma(1 - 2 * alpha) / mp.gamma(1 - alpha) ** 2)
    F = 1 - 1 / W
    assert mu * F < 1
    c = F / (1 - mu * F)
    print(f"mu={mu:.12f} W={W:.12f} W_eff=1+c={1 + c:.12f} sum h={h.sum():.12f}")
    # step law pi_r up to R2, moments of the tail
    R2 = 4_000_000
    pi = np.empty(R2 + 1); pi[0] = 0.0; pi[1] = alpha
    r = np.arange(1, R2, dtype=float)
    pi[2:] = alpha * np.exp(np.cumsum(np.log((r - alpha) / (r + 1))))
    pi2 = pi * pi
    Kc = alpha / float(mp.gamma(1 - alpha))
    c1 = alpha * (1 + alpha) / 2
    def tail_moment(j):  # sum_{r>R1} pi_r^2 r^j
        rr = np.arange(R1 + 1, R2 + 1, dtype=float)
        s = float(np.sum(pi2[R1 + 1:] * rr ** j))
        sexp = 2 + 2 * alpha - j
        s += Kc ** 2 * float(mp.zeta(sexp, R2 + 1) + 2 * c1 * mp.zeta(sexp + 1, R2 + 1))
        return s
    mom = {j: tail_moment(j) for j in (1.5, 0.5, -0.5, -1.5, 0.0)}
    # offset counts N[pair, delta], delta = u - s in [-(b-1), b-1]
    D = 2 * b - 1
    # N_SU(delta) = sum_s sum_u [u - s = delta] = correlation of indicator vectors
    ind = np.array([[1.0 if m >> i & 1 else 0.0 for i in range(b)] for m in states])
    N = np.zeros((n, n, D), dtype=np.float32)
    for dl in range(-(b - 1), b):
        # pairs (s,u) with u = s + dl
        lo, hi = max(0, -dl), min(b, b - dl)
        N[:, :, dl + b - 1] = (ind[:, lo:hi] @ ind[:, lo + dl:hi + dl].T)
    N = N.reshape(n * n, D).astype(np.float64)
    nS = ind.sum(1)
    K = np.zeros(n * n)
    deltas = np.arange(-(b - 1), b)
    batch = 64
    for r0 in range(1, R1 + 1, batch):
        rs = np.arange(r0, min(R1, r0 + batch - 1) + 1)
        L = np.empty((D, len(rs)))
        for j, rr in enumerate(rs):
            L[:, j] = [-math.log1p(-thinned(Cf, int(b * rr + dl))) for dl in deltas]
        lam = N @ L
        K += (1.0 / np.expm1(lam)) @ pi2[rs]
    # tail r > R1: 1/lambda = (br)^{3/2}/(C n) * (e0 + e1 x + e2 x^2 + e3 x^3), x = 1/(br)
    nn = N.sum(1)
    m1 = (N @ deltas) / nn; m2 = (N @ deltas ** 2) / nn; m3 = (N @ deltas ** 3) / nn
    # (1+dx)^{-3/2} = 1 - 1.5 d x + 1.875 d^2 x^2 - 2.1875 d^3 x^3
    a1, a2, a3 = -1.5 * m1, 1.875 * m2, -2.1875 * m3
    e1 = -a1; e2 = a1 * a1 - a2; e3 = -a1 ** 3 + 2 * a1 * a2 - a3
    pref = 1.0 / (Cf * nn)
    K += pref * (b ** 1.5 * mom[1.5] + e1 * b ** 0.5 * mom[0.5]
                 + e2 * b ** -0.5 * mom[-0.5] + e3 * b ** -1.5 * mom[-1.5]) - 0.5 * mom[0.0]
    K = K.reshape(n, n)
    Kp = K + c * (h @ K)[None, :]          # K_SU + c sum_A h_A K_AU
    Tv = Kp @ (h * v)
    ratio = Tv / v
    w = int(np.argmax(ratio))
    print(f"eta = max_S (Tv)_S/v_S = {ratio[w]:.12f}  worst row {sites[states[w]]}")
    return ratio[w]

if __name__ == "__main__":
    main(sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 2048)
