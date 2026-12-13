"""Preview verifier for rational step laws at bond exponent 3/2."""

from collections import deque
from fractions import Fraction
from itertools import zip_longest
import json
from math import isqrt
from pathlib import Path
import re
import sys

from check import MAX_CUTOFF, SCALE, ceil_div, read_rational


def read_polynomial(values):
    if not isinstance(values, list) or not 1 <= len(values) <= 4:
        raise ValueError("P and Q must be coefficient arrays of degree at most 3")
    result = []
    for value in values:
        if not isinstance(value, str) or not re.fullmatch(
            r"-?(0|[1-9][0-9]{0,11})/[1-9][0-9]{0,11}", value
        ):
            raise ValueError("polynomial coefficients must be signed p/q strings")
        result.append(Fraction(value))
    while len(result) > 1 and result[-1] == 0:
        result.pop()
    return result


def read_artifact(path):
    if path.stat().st_size > 2048:
        raise ValueError("artifact is too large")
    data = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(data, dict) or data.keys() != {"alpha", "P", "Q", "cutoff", "target"}:
        raise ValueError("expected alpha, P, Q, cutoff and target")
    alpha = read_rational(data["alpha"])
    if not Fraction(1, 4) < alpha < Fraction(1, 2):
        raise ValueError("alpha must be strictly between 1/4 and 1/2")
    p, q = read_polynomial(data["P"]), read_polynomial(data["Q"])
    if p[0] != q[0] or q[0] == 0:
        raise ValueError("P(0) and Q(0) must be equal and nonzero")
    constant = q[0]
    p, q = [value / constant for value in p], [value / constant for value in q]
    legacy_tilt = len(p) == 1 and len(q) == 2 and 0 <= q[1] <= Fraction(1, 10)
    if sum(p) != sum(q) and not legacy_tilt:
        raise ValueError("P(1) and Q(1) must be equal for general v2 inputs")
    cutoff, target = data["cutoff"], data["target"]
    if type(cutoff) is not int or not 4 <= cutoff <= MAX_CUTOFF:
        raise ValueError(f"cutoff must be an integer in [4,{MAX_CUTOFF}]")
    if not isinstance(target, str) or not re.fullmatch(r"0\.[0-9]{1,8}", target) or Fraction(target) == 0:
        raise ValueError("target must be a decimal in (0,1) with at most eight decimal places")
    return alpha, p, q, cutoff, target


def weighted_sum(coefficients, intervals):
    """Enclose a signed linear combination in integer units of 1/SCALE."""
    low = high = 0
    for (num, den), (left, right) in zip(coefficients, intervals):
        if num < 0:
            left, right = right, left
        low += num * left // den
        high += ceil_div(num * right, den)
    return low, high


def coefficient_enclosures(alpha, p, q, cutoff):
    """Yield enclosures of b, g, pi and u at each positive index."""
    a, d = alpha.as_integer_ratio()
    p_terms = [value.as_integer_ratio() for value in p]
    q_terms = [value.as_integer_ratio() for value in q]
    p_feedback = [(-num, den) for num, den in p_terms[1:]]
    q_feedback = [(-num, den) for num, den in q_terms[1:]]
    forcing = []
    for qj, pj in zip_longest(q, p, fillvalue=Fraction(0)):
        forcing.append(weighted_sum([(qj - pj).as_integer_ratio()], [(SCALE, SCALE)]))

    zero, one = (0, 0), (SCALE, SCALE)
    b = deque([zero] * 4, maxlen=4)
    g = deque([one, zero, zero, zero], maxlen=4)
    pi = deque([zero] * 3, maxlen=3)
    u = deque([one, zero, zero], maxlen=3)
    for n in range(1, cutoff + 1):
        if n == 1:
            b.appendleft(weighted_sum([(a, d)], [one]))
        else:
            b.appendleft(weighted_sum([(d * (n - 1) - a, d * n)], b))
        g.appendleft(weighted_sum([(d * (n - 1) + a, d * n)], g))

        pb_lo, pb_hi = weighted_sum(p_terms, b)
        pq_lo, pq_hi = weighted_sum(q_feedback, pi)
        f_lo, f_hi = forcing[n] if n < len(forcing) else zero
        pi.appendleft((pb_lo + pq_lo + f_lo, pb_hi + pq_hi + f_hi))

        qg_lo, qg_hi = weighted_sum(q_terms, g)
        up_lo, up_hi = weighted_sum(p_feedback, u)
        u.appendleft((qg_lo + up_lo, qg_hi + up_hi))
        yield b[0], g[0], pi[0], u[0]


def lag_ratios(cutoff, shift):
    """Bound f[n-j]/f[n] for n > cutoff and j <= 3."""
    ratios = [Fraction(1)]
    for n in range(cutoff + 1, cutoff - 2, -1):
        ratios.append(ratios[-1] * n / (n - 1 + shift))
    return ratios


def tail_contraction(denominator, ratios, name):
    contraction = sum(
        (abs(value) * ratio for value, ratio in zip(denominator[1:], ratios[1:])),
        Fraction(0),
    )
    if contraction >= 1:
        raise ValueError(f"{name} tail contraction failed")
    return contraction


def tail_envelope(numerator, denominator, ratios, contraction, anchors):
    """Return the center and radius of a uniform relative tail enclosure."""
    center = sum(numerator) / sum(denominator)
    differences = [aj - center * dj for aj, dj in
                   zip_longest(numerator, denominator, fillvalue=Fraction(0))]
    forcing = sum(abs(value) * (ratio - 1) for value, ratio in zip(differences[1:], ratios[1:]))
    radius = forcing / (1 - contraction)
    for (f_lo, f_hi), (x_lo, x_hi) in anchors:
        if f_lo <= 0:
            raise ValueError("tail anchor must have a positive lower enclosure")
        radius = max(radius, (center * f_hi - x_lo) / f_lo, (x_hi - center * f_lo) / f_lo)
    return center, radius


def enclosures(alpha, p, q, cutoff):
    """Return rational bounds (upper A, lower B, upper W)."""
    b_ratios, g_ratios = lag_ratios(cutoff, -alpha), lag_ratios(cutoff, alpha)
    q_contraction = tail_contraction(q, b_ratios, "Q")
    p_contraction = tail_contraction(p, g_ratios, "P")
    a_sum, b_sum, w_sum = 0, 0, SCALE**2
    anchors = deque(maxlen=3)
    for n, (b, g, pi, u) in enumerate(coefficient_enclosures(alpha, p, q, cutoff), 1):
        pi_lo, pi_hi = pi
        if pi_lo <= 0:
            raise ValueError(f"step positivity failed at n={n}")
        sqrt_hi = isqrt(n * SCALE**2) + 1
        a_sum += pi_hi**2 * n * sqrt_hi
        b_sum += pi_lo**2
        w_sum += max(-u[0], u[1])**2
        anchors.appendleft((b, g, pi, u))

    b_anchors = [(b, pi) for b, _, pi, _ in list(anchors)[:len(q) - 1]]
    g_anchors = [(g, u) for _, g, _, u in list(anchors)[:len(p) - 1]]
    b_center, b_radius = tail_envelope(p, q, b_ratios, q_contraction, b_anchors)
    if b_center <= b_radius:
        raise ValueError("step tail positivity failed")
    g_center, g_radius = tail_envelope(q, p, g_ratios, p_contraction, g_anchors)

    a_tail = (
        (b_center + b_radius)**2 * Fraction(b[1]**2 * cutoff**2 * sqrt_hi, SCALE**3)
        / (2 * alpha - Fraction(1, 2))
    )
    w_tail = (
        (g_center + g_radius)**2 * Fraction(g[1]**2 * (cutoff + 1), SCALE**2)
        / (1 - 2 * alpha)
    )
    return (
        Fraction(a_sum, SCALE**3) + a_tail,
        Fraction(b_sum, SCALE**2),
        Fraction(w_sum, SCALE**2) + w_tail,
    )


def main():
    try:
        if len(sys.argv) != 2:
            raise ValueError("expected one artifact path")
        alpha, p, q, cutoff, target = read_artifact(Path(sys.argv[1]))
        a_hi, b_lo, w_hi = enclosures(alpha, p, q, cutoff)
        if a_hi >= Fraction(target) * (1 / w_hi + b_lo):
            raise ValueError("renewal inequality failed")
    except (OSError, ValueError, RecursionError) as error:
        print(f"RESULT valid=false score=0 detail={json.dumps(str(error))}")
        return 1
    detail = f"exact v2 rational renewal bound at sigma=1/2, alpha={alpha}, cutoff={cutoff}"
    print(f"RESULT valid=true score={target} detail={json.dumps(detail)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
