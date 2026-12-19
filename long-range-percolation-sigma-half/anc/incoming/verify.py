"""13-site upper bound for undirected long-range percolation on Z.

Run: python3 -I verify.py
Requires Python 3.10+ and a C++17 compiler with unsigned __int128.
No numerical libraries, floating-point arithmetic or external data downloads.
"""
from fractions import Fraction as F
import hashlib
import json
from math import isqrt, prod
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PIN = "a858691f3d968217a328838cf2c717d42b293c6727c25341bd61b82b64bcc188"
B = 13
FULL = (1 << B) - 1
MASKS = range(1, FULL + 1)
C, ALPHA = F(3932, 10000), F(363, 1000)
N, HEAD = 65536, 48
Q, STEP, BIG = 1 << 62, 1 << 48, 1 << 192


def check(ok, message):
    if not ok:
        raise ValueError(message)


def up(n, d):
    return -(-n // d)


def ceiling(x, grid):
    return up(x.numerator * grid, x.denominator)


def show(x):
    n = ceiling(x, 10**12)
    return f"{n // 10**12}.{n % 10**12:012d}"


def read_witness():
    raw = (HERE / "b13.json").read_bytes()
    check(hashlib.sha256(raw).hexdigest() == PIN, "certificate hash")
    data = json.loads(raw)
    check(data["schema"] == "incoming-length-v1" and data["damping"] == 304338115, "policy")
    check(data["block_size"] == B and F(data["alpha"]) == ALPHA
          and F(data["target"]) == C and data["cutoff"] == N, "model")
    for name in ("base", "short_weights", "long_weights", "vector"):
        v = data[name]
        check(len(v) == FULL and all(type(x) == int and 0 < x <= 10**8 for x in v), name)
    return data


def closed(d):
    """Numerator and denominator of one thinned closed bond."""
    den = C.denominator * d * (1 + isqrt(10**12 * d - 1))
    num = den - C.numerator * 10**6
    check(0 < num < den, "bond")
    return num, den


def partition_input(file, data):
    # D[m] is the product of all internal edge denominators on m.
    # conn[m] / D[m] is its connectivity probability. cross[i][m] is
    # the product of closed numerators from site i to the sites of m.
    sites = [[i for i in range(B) if (s >> i) & 1] for s in range(FULL+1)]
    cross = [[1] * (FULL+1) for _ in range(B)]
    for i in range(B):
        for s in MASKS:
            if not s & (1 << i):
                bit = s & -s
                d = abs(i - (bit.bit_length()-1))
                cross[i][s] = cross[i][s ^ bit] * closed(d)[0]
    D = [1] * (FULL+1)
    conn = [0] * (FULL+1)
    print(data["damping"], file=file)
    for m in MASKS:
        bit = m & -m
        i = bit.bit_length() - 1
        D[m] = D[m ^ bit] * prod(closed(j-i)[1] for j in sites[m ^ bit])
        print(*(data[k][m-1] for k in ("base", "short_weights", "long_weights")), file=file)
        # Condition on the component s of the first remaining site.
        # The conditional law on the complement t is the original law on t.
        branches = []
        s = (m - 1) & m
        total = 0
        while s:
            if s & bit:
                t = m ^ s
                a = conn[s] * D[t] * prod(cross[j][t] for j in sites[s])
                total += a
                branches.append((s, a))
            s = (s - 1) & m
        conn[m] = D[m] - total
        check(0 < conn[m] <= D[m], "connectivity")
        for s, a in [(m, conn[m]), *branches]:
            print(s, Q*a // D[m], up(Q*a, D[m]), file=file)


def kernel(binary, mode, write):
    with tempfile.TemporaryFile("w+") as stream:
        write(stream)
        stream.seek(0)
        text = subprocess.check_output([binary, mode], stdin=stream, text=True)
    return [list(map(int, line.split())) for line in text.splitlines()]


def moments(binary, data):
    lines = kernel(binary, "moments", lambda f: partition_input(f, data))
    check(len(lines) == 6 + FULL, "moment count")
    count, lo, hi = lines[0]
    check(count == 27644437 and lo <= Q <= hi, "partition mass")
    print("partitions", count, "mass error at most", show(F(hi-lo, Q)), flush=True)
    mean = lines[1:3]
    pairs = [(0, 0), (0, 1), (1, 1)]
    # Means, unnormalized second moments and matches are returned scaled by Q.
    m, h = [], []
    for k, (i, j) in enumerate(pairs):
        a, b = lines[3+k]
        check(0 < mean[i][0] <= mean[i][1] and mean[j][0] > 0, "mean")
        lower = F(Q*a, mean[i][1]*mean[j][1])
        check(lower >= 1, "common visit weight below one")
        if i != j:
            check(lower >= F(1099892814598, 10**12), "reported mixed moment lower bound")
            print("m12 >= 1.099892814598")
        den = mean[i][0]*mean[j][0]
        m.append(F(Q*b, den))
        h.append([F(Q*row[k], den) for row in lines[6:]])
    print("m11, m12, m22 upper bounds", *(show(x) for x in m), flush=True)
    return m, h


def renewal():
    # Ceiling recurrences on the 2^-192 grid, including pi[1].
    a, z = ALPHA.numerator, ALPHA.denominator
    u = BIG
    w = BIG**2
    pi = [0, up(BIG*a, z)]
    for r in range(1, N+1):
        u = up(u * ((r-1)*z + a), r*z)
        w += u*u
        if r < N:
            pi.append(up(pi[-1] * (r*z-a), (r+1)*z))
    W = (w + F(u*u*(N+1), 1-2*ALPHA)) / BIG**2
    # Pair order is 11, (12 and 21 combined), 22. Only f22 needs an upper bound.
    f = [ALPHA**2, 2*ALPHA**3/(1-ALPHA)]
    f.append(1 - 1/W - sum(f))
    check(min(f) > 0 and sum(f) < 1, "return weights")
    return f, pi


def tail(pi):
    # For delta = mean(U) - mean(S), bound the tail by
    # (a + b*delta) / (|S| |U|). For HEAD < r <= N use
    # (br+delta)^1.5 <= (br)^1.5 + (1.5*delta + 12^2/(2br))*sqrt(br).
    # Write the linear term using delta+12 >= 0 to round safely.
    a = b = 0
    for r in range(HEAD+1, N+1):
        x = B*r
        root = isqrt(x * BIG**2) + 1
        w = root * pi[r]**2
        a += w*(x-18) + up(w*72, x)
        b += 3*w
    linear = F(b, 2*BIG**3)
    constant = F(a, BIG**3) + 12*linear
    # For r > N use br+delta <= (b+12/N)r and the Sibuya power tail.
    x = B*N + 12
    constant += F(pi[N]**2 * x * (isqrt(x*BIG**2)+1) * N, BIG**3) / (2*ALPHA-F(1, 2))
    factor = F(1000001, 1000000) / C
    return factor*constant, factor*linear


def verify(binary, data):
    m, h = moments(binary, data)
    f, pi = renewal()
    d = sum(x*y for x, y in zip(f, m))
    check(d < 1, "weighted return")
    print("weighted return upper bound", show(d), flush=True)
    maxval = max(data["vector"])
    v = [F(x, maxval) for x in data["vector"]]
    g = [sum(f[k]*h[k][i] for k in range(3))/(1-d) for i in range(FULL)]
    weights = [[ceiling(hi*vi, Q) for hi, vi in zip(h[k], v)] for k in (0, 2)]

    def bridge_input(file):
        print(HEAD, file=file)
        for x, y in zip(*weights):
            print(x, y, file=file)
        for r in range(1, HEAD+1):
            print(up(pi[r]**2 * STEP, BIG**2), file=file)
            for delta in range(1-B, B):
                num, den = closed(B*r+delta)
                print(up(num*Q, den), file=file)

    rows = kernel(binary, "bridges", bridge_input)
    check(len(rows) == FULL and all(len(row) == 1 for row in rows), "bridge count")
    a, b = tail(pi)
    center = [F(sum(j for j in range(B) if (s >> j) & 1), s.bit_count()) for s in MASKS]
    coeff = [F(w, Q*u.bit_count()) for w, u in zip(weights[1], MASKS)]
    mass = sum(coeff)
    shift = sum(x*y for x, y in zip(coeff, center))
    # Round upward before summing the reset, to keep denominators small.
    action = []
    for s, row, x in zip(MASKS, rows, center):
        rest = ((a-b*x)*mass + b*shift) / s.bit_count()
        check(rest > 0, "tail")
        action.append(F(ceiling(F(row[0], STEP*Q) + rest, BIG), BIG))
    reset = sum(x*y for x, y in zip(action, g))
    ratios = [(t+reset)/vi for t, vi in zip(action, v)]
    eta = max(ratios)
    print("reset upper bound", show(reset))
    print("rows", len(rows), "worst mask", 1+ratios.index(eta), "eta <=", show(eta))
    check(eta < 1, "contraction failed")
    check(eta <= F(999878496843, 10**12), "reported upper bound exceeded")
    print("PASS C_c <= 0.3932")


if __name__ == "__main__":
    data = read_witness()
    with tempfile.TemporaryDirectory() as tmp:
        binary = Path(tmp) / "kernel"
        subprocess.run(["g++", "-std=c++17", "-O3", str(HERE/"kernel.cpp"), "-o", binary], check=True)
        verify(binary, data)
