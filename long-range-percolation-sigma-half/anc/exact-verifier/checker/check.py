"""Verify a renewal upper bound at bond exponent 3/2."""

from fractions import Fraction
import json
from math import isqrt
from pathlib import Path
import re
import sys

SCALE = 10**36
MAX_CUTOFF = 200_000


def ceil_div(numerator, denominator):
    return -(-numerator // denominator)


def ceil_scale(value):
    return ceil_div(SCALE * value.numerator, value.denominator)


def enclosures(alpha, tilt, cutoff):
    """Return (A upper, B lower, W upper) with rational tail bounds."""
    a, d = alpha.numerator, alpha.denominator
    k, e = tilt.numerator, tilt.denominator
    b_lo = a * SCALE // d
    b_hi = ceil_div(a * SCALE, d)
    first_step = alpha + tilt
    p_lo = first_step.numerator * SCALE // first_step.denominator
    p_hi = ceil_scale(first_step)
    g_hi = SCALE
    a_sum, b_sum, w_sum = 0, 0, SCALE**2

    for n in range(1, cutoff + 1):
        g_prev_hi = g_hi
        g_hi = ceil_div(g_hi * (d * (n - 1) + a), d * n)
        u_hi = g_hi + ceil_div(k * g_prev_hi, e)
        if n > 1:
            factor = d * (n - 1) - a
            b_lo = b_lo * factor // (d * n)
            b_hi = ceil_div(b_hi * factor, d * n)
            p_lo, p_hi = (
                max(0, b_lo - ceil_div(k * p_hi, e)),
                b_hi - k * p_lo // e,
            )
        sqrt_hi = isqrt(n * SCALE**2) + 1
        a_sum += p_hi**2 * n * sqrt_hi
        b_sum += p_lo**2
        w_sum += u_hi**2

    tail_factor = 1 - tilt + 3 * tilt**2
    a_tail = (
        tail_factor**2 * Fraction(b_hi**2 * cutoff**2 * sqrt_hi, SCALE**3)
        / (2 * alpha - Fraction(1, 2))
    )
    w_tail = Fraction(u_hi**2 * (cutoff + 1)**2, SCALE**2 * cutoff) / (1 - 2 * alpha)
    return (
        Fraction(a_sum, SCALE**3) + a_tail,
        Fraction(b_sum, SCALE**2),
        Fraction(w_sum, SCALE**2) + w_tail,
    )


def read_rational(value):
    if not isinstance(value, str) or not re.fullmatch(r"(0|[1-9][0-9]{0,5})/[1-9][0-9]{0,5}", value):
        raise ValueError("alpha and tilt must be unsigned p/q strings")
    return Fraction(value)


def read_artifact(path):
    if path.stat().st_size > 2048:
        raise ValueError("artifact is too large")
    data = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(data, dict) or data.keys() != {"alpha", "tilt", "cutoff", "target"}:
        raise ValueError("expected alpha, tilt, cutoff and target")
    alpha, tilt = read_rational(data["alpha"]), read_rational(data["tilt"])
    cutoff, target = data["cutoff"], data["target"]
    if not Fraction(1, 4) < alpha < Fraction(1, 2):
        raise ValueError("alpha must be strictly between 1/4 and 1/2")
    if not 0 <= tilt <= Fraction(1, 10):
        raise ValueError("tilt must be between 0 and 1/10")
    if type(cutoff) is not int or not 4 <= cutoff <= MAX_CUTOFF:
        raise ValueError(f"cutoff must be an integer in [4,{MAX_CUTOFF}]")
    if not isinstance(target, str) or not re.fullmatch(r"0\.[0-9]{1,8}", target) or Fraction(target) == 0:
        raise ValueError("target must be a decimal in (0,1) with at most eight decimal places")
    return alpha, tilt, cutoff, target


def main():
    try:
        if len(sys.argv) != 2:
            raise ValueError("expected one artifact path")
        alpha, tilt, cutoff, target = read_artifact(Path(sys.argv[1]))
        a_hi, b_lo, w_hi = enclosures(alpha, tilt, cutoff)
        if a_hi >= Fraction(target) * (1 / w_hi + b_lo):
            raise ValueError("renewal inequality failed")
    except (OSError, ValueError, RecursionError) as error:
        print(f"RESULT valid=false score=0 detail={json.dumps(str(error))}")
        return 1
    detail = f"exact renewal bound at sigma=1/2, alpha={alpha}, tilt={tilt}, cutoff={cutoff}"
    print(f"RESULT valid=true score={target} detail={json.dumps(detail)}")
    return 0


if __name__ == "__main__":
    import check_v8

    sys.exit(check_v8.main())
