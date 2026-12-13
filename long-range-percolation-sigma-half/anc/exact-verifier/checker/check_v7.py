"""Pending review: reweighted (defective) component-selection certificates.

Status.  Pending.  ``check.py`` and ``version.py`` are not changed by this
file.  Activation means routing ``check.py`` here (``import check_v7;
sys.exit(check_v7.main())``); that is a later reviewed step.

Routing.  An input is a v7 input when its first 4 KiB contain the bytes
``"schema"`` ``:`` ``"reweighted-selection"`` (any JSON whitespace around the
colon), or when it parses as a JSON object whose ``schema`` is
``reweighted-selection``.  Every other input, including every v1-v6 input, a
missing file and a wrong argument count, is handed to ``check_v6.main()``
untouched.  Its output and exit status are those of v6 byte for byte
(test_check_v7.py replays every committed fixture).

Theorem certified
-----------------
Bonds {x, y} of Z are open independently with probability C |x-y|^(-3/2).
If this program prints ``RESULT valid=true score=C`` for a v7 input, the
cluster of the origin is infinite with positive probability at that C, so
C_c(1/2) <= C.  The detail line also gives a rational lower bound for theta(C).

Proof steps.  [R] = recomputed by this program on every run from the stored
multipliers, numerators, vector, alpha, tilt, cutoff and target alone;
[A] = mathematical step taken from the audits named, not re-proved by code.
The reweighted second-moment theorem is in research/notes/3e736a101028.md
and was audited (PASS) in research/notes/d71b085d0634.md.
---------------------------------------------------------------------------
P1  [R] Thinning, p'_d = C G / (d ceil(G sqrt d)), every p'_d used < 1
    (``check_v5.thinned_bonds``, ``check_v6.prefix_inputs``).  [A] coupling
    (a160eab51379).

P2  [R] Exact partition law of one block of b sites, connected-component
    recursion (``check_v5.partition_law``): Bell(b) partitions, every mass
    positive, exact sum.

P3  [R] Row order, by regeneration (``check_v6.selection_rows`` requires
    ``partition_law`` order to equal ``check_v6.regenerated_order``).  The
    multiplier list and the numerator rows are both read in that order.

P4  [R] Selection law q_pi(S) = n_S / D: one nonnegative integer per
    component, each row summing exactly to D (``check_v6.selection_rows``).

P5  [R] Multipliers.  a_pi is a JSON integer with 1 <= a_pi <= 10^12, one per
    partition.  M_pi = a_pi / E[a] with E[a] = sum_pi P(pi) a_pi, so E[M] = 1
    exactly; the program never reads M, E[a], mu or h.
    [A] the route weight with block factor M_pi q_pi(S) has E Z_n = 1 and
    {Z_n > 0} is contained in {0 <-> [bn, oo)} (d71b085d0634 step 2-3).

P6  [R] Moments.  mu = E[M^2] = law_den * sum law a^2 / (sum law a)^2, and
        h_S = E[M^2 q(S)^2] = law_den * sum_pi law(pi) a_pi^2 n_S^2 / (D^2 (sum law a)^2),
    as exact integers over one denominator (``reweighted_masses``); mu >= 1
    is asserted (Cauchy-Schwarz).  The root block is pinned to the
    component of site 0 with weight 1 and no multiplier, so the root law
    h0_S = P(S is the component of 0) is unchanged (``check_v5.match_masses``
    on the same rows; sum h0 = 1 exactly).
    [A] Second moment: mark endpoints cost h_S, unmarked non-root common
    visits cost mu, single-replica blocks cost E M = 1 (d71b085d0634 step 4).

P7  [R] Kernel enclosure K_SU per bridge class: 256 exact jumps (C kernel
    pinned by SHA-256 with a pure-Python spot check, or pure Python), the
    v4 Jensen-Taylor bound for 256 < r <= N with Taylor constant
    1/isqrt(256 b + 1) derived here, the v4 renewal tail for r > N, and an
    upper W = sum u_d^2 (``check_v6.class_costs``, unchanged).

P8  [R] Renewal constant.  F_up = 1 - 1/W_up; the program requires
    mu F_up < 1 and uses c_up = F_up / (1 - mu F_up), W_eff = 1 + c_up.
    [A] gaps between marks with m - 1 unmarked common visits sum to
    sum_m mu^(m-1) F^m = F / (1 - mu F) = c; c increases in F and in mu,
    F increases in W, so W <= W_up gives c <= c_up (d71b085d0634 steps 5-6).

P9  [R] Contraction.  T_SU = h_U (K_SU + c_up sum_A h_A K_AU);
    ``check_v5.contraction`` with W_eff evaluates (T v)_S / v_S exactly for
    all 2^b - 1 states, and every ratio must be strictly below one.
    [A] T v <= eta v, eta < 1, v > 0 give
    E Z_n^2 <= tau (h0 . v) / ((1 - eta) min v), tau = (1 - F)/(1 - mu F),
    and theta(C) >= (1 - eta) min v / (tau_up (h0 . v)) by Cauchy-Schwarz;
    tau increases in F, so tau_up uses F_up.

The score is the ``target`` string, and the same string is the C used above.

Input hygiene
-------------
Exactly the fields schema, block_size, target, alpha, tilt, cutoff,
denominator, multipliers, numerators, vector (so a stored mu, h, ratio or any
other extra field is rejected); unique keys; no floats, NaN or Infinity
anywhere; nothing but whitespace after the object; UTF-8.  block_size an
integer in [2, 10].  alpha in (1/4, 1/2) and tilt = 0 as reduced p/q strings
with at most six digits per part.  cutoff an integer in [4, 200000].  target
a decimal in (0, 1) with at most eight places.  denominator an integer in
[1, 10^12].  Multipliers and numerators are JSON integers, not booleans.
vector has 2^b - 1 entries, each a positive canonical rational string ("p" or
reduced "p/q" with q > 1, at most 12 digits per part).  Byte cap 4 MiB.
"""

from fractions import Fraction
import json
from pathlib import Path
import re
import sys

import check_v3 as v3
import check_v5 as v5
import check_v6 as v6
from check import MAX_CUTOFF
from check_v6 import Reject, is_int, parse_strict, reduced_rational


SCHEMA = "reweighted-selection"
FIELDS = {"schema", "block_size", "target", "alpha", "tilt", "cutoff",
          "denominator", "multipliers", "numerators", "vector"}
MIN_BLOCK, MAX_BLOCK = 2, 10
MAX_MULTIPLIER = 10**12
MAX_DENOMINATOR = 10**12
MAX_ARTIFACT_BYTES = 4 * 1024 * 1024
SNIFF_BYTES = 4096
SNIFF = re.compile(rb'"schema"[ \t\r\n]*:[ \t\r\n]*"reweighted-selection"')


# ---------------------------------------------------------------- reading

def read_artifact(data):
    if data.keys() != FIELDS:
        unknown, missing = sorted(data.keys() - FIELDS), sorted(FIELDS - data.keys())
        raise Reject(f"schema {SCHEMA} expects exactly the fields {', '.join(sorted(FIELDS))}"
                     + (f"; unknown {unknown}" if unknown else "")
                     + (f"; missing {missing}" if missing else ""))
    if data["schema"] != SCHEMA:
        raise Reject(f"expected schema {SCHEMA}")
    size = data["block_size"]
    if not is_int(size) or not MIN_BLOCK <= size <= MAX_BLOCK:
        raise Reject(f"schema {SCHEMA} accepts block_size {MIN_BLOCK}..{MAX_BLOCK}, got {json.dumps(size)}")
    cutoff = data["cutoff"]
    if not is_int(cutoff) or not 4 <= cutoff <= MAX_CUTOFF:
        raise Reject(f"cutoff must be an integer in [4,{MAX_CUTOFF}]")
    target_text = data["target"]
    if (not isinstance(target_text, str) or not re.fullmatch(r"0\.[0-9]{1,8}", target_text)
            or Fraction(target_text) == 0):
        raise Reject("target must be a decimal in (0,1) with at most eight decimal places")
    alpha = reduced_rational(data["alpha"], 6, "alpha", False)
    if not Fraction(1, 4) < alpha < Fraction(1, 2):
        raise Reject("alpha must be strictly between 1/4 and 1/2")
    if reduced_rational(data["tilt"], 6, "tilt", True) != 0:
        raise Reject(f"schema {SCHEMA} requires zero tilt")
    denominator = data["denominator"]
    if not is_int(denominator) or not 1 <= denominator <= MAX_DENOMINATOR:
        raise Reject("denominator must be an integer in [1,10^12]")
    multipliers = data["multipliers"]
    if type(multipliers) is not list:
        raise Reject("multipliers must be a list of JSON integers")
    for index, value in enumerate(multipliers):
        if not is_int(value) or not 1 <= value <= MAX_MULTIPLIER:
            raise Reject(f"multiplier {index} must be a JSON integer in [1,10^12], got {json.dumps(value)}")
    rows = data["numerators"]
    if type(rows) is not list:
        raise Reject("numerators must be a list of rows")
    for index, row in enumerate(rows):
        if type(row) is not list or not all(is_int(value) for value in row):
            raise Reject(f"numerator row {index} must be a list of JSON integers")
    states = v3.states_for(size)
    vector = data["vector"]
    if type(vector) is not list or len(vector) != len(states):
        raise Reject(f"vector must have {len(states)} entries, one per state")
    vector = [reduced_rational(value, 12, f"vector entry {index}", False)
              for index, value in enumerate(vector)]
    if min(vector) <= 0:
        raise Reject("vector entries must be positive")
    return (size, cutoff, target_text, Fraction(target_text), alpha, denominator,
            multipliers, rows, states, vector)


# ------------------------------------------------------------ moments (P5-P6)

def reweighted_masses(law, law_denominator, rows, denominator, multipliers, state_masks):
    """Exact mu = E[M^2] and h_S = E[M^2 q(S)^2] for M_pi = a_pi / E[a].

    ``rows`` are the raw numerator rows in ``law`` order (components in
    increasing mask order, as checked by ``check_v6.selection_rows``).
    Returns (mu, h numerators, h denominator).
    """
    keys = list(law)
    if len(multipliers) != len(keys):
        raise Reject(f"multipliers must list {len(keys)} integers (Bell), got {len(multipliers)}")
    first = sum(law[key] * a for key, a in zip(keys, multipliers, strict=True))      # law_den E[a]
    second = sum(law[key] * a * a for key, a in zip(keys, multipliers, strict=True))  # law_den E[a^2]
    mu = Fraction(second * law_denominator, first * first)
    if mu < 1:
        raise Reject("internal error: E[M^2] < 1")
    match = dict.fromkeys(state_masks, 0)
    for key, a, row in zip(keys, multipliers, rows, strict=True):
        weight = law[key] * a * a
        for mask, n in zip(key, row, strict=True):
            if n:
                match[mask] += weight * n * n
    scale = law_denominator
    h_denominator = denominator * denominator * first * first
    return mu, [match[mask] * scale for mask in state_masks], h_denominator


def renewal_constants(w_upper, mu):
    """(F_up, c_up, tau_up) from an upper W; requires mu F_up < 1 (P8)."""
    f_upper = 1 - 1 / w_upper
    if not 0 <= f_upper < 1:
        raise Reject("renewal enclosure gave F outside [0,1)")
    if mu * f_upper >= 1:
        raise Reject(f"mu * F_up >= 1 (mu <= {v5.decimal_up(mu)}, F_up <= {v5.decimal_up(f_upper)}), "
                     "the unmarked-visit series diverges")
    denominator = 1 - mu * f_upper
    return f_upper, f_upper / denominator, (1 - f_upper) / denominator


# ------------------------------------------------------------------ result

def reweighted_result(data, engine=None):
    (size, cutoff, target_text, target, alpha, denominator,
     multipliers, rows, states, vector) = read_artifact(data)
    law, law_denominator = v5.partition_law(target, size)
    table = v6.selection_rows(law, size, rows, denominator)
    state_masks = [sum(1 << site for site in state) for state in states]
    # Root law (no multiplier at the pinned root) and the lcm guard of check_v5.
    _, _, root = v5.match_masses(law, law_denominator, table, state_masks)
    mu, match, match_denominator = reweighted_masses(law, law_denominator, rows, denominator,
                                                     multipliers, state_masks)
    classes, classes_of = v5.bridge_classes(size, states)
    costs, w_upper, split, used = v6.class_costs(target, size, alpha, cutoff, classes, engine)
    f_upper, c_upper, tau_upper = renewal_constants(w_upper, mu)
    w_eff = 1 + c_upper
    ratios = v5.contraction(costs, classes_of, w_eff, match, match_denominator, vector)
    eta = max(ratios)
    constants = (f"mu={v5.decimal_up(mu)}, W_upper={v5.decimal_up(w_upper)}, "
                 f"W_eff={v5.decimal_up(w_eff)}")
    bound = f"contraction ratio <= {v5.decimal_up(eta)}"
    failing = [index for index, ratio in enumerate(ratios) if ratio >= 1]
    if failing:
        raise Reject(f"no strict contraction ({constants}, {bound}, {len(failing)} of {len(ratios)} rows "
                     f"fail, first failing state {list(states[failing[0]])})")
    worst = ratios.index(eta)
    start = sum(Fraction(mass, law_denominator) * value for mass, value in zip(root, vector, strict=True))
    theta = (1 - eta) * min(vector) / (tau_upper * start)
    whole, fraction = divmod(theta.numerator * v5.DISPLAY_GRID // theta.denominator, v5.DISPLAY_GRID)
    taylor = f"1/{v6.taylor_root(size, split)}" if split < cutoff else "none"
    return target_text, (f"exact v7 pending review, schema={SCHEMA}, block_size={size}, cutoff={cutoff}, "
                         f"partitions={len(law)}, states={len(states)}, classes={len(classes)}, "
                         f"exact_prefix={split}, taylor_constant={taylor}, prefix_engine={used}, "
                         f"{constants}, {bound}, worst state {list(states[worst])}, "
                         f"theta >= {whole}.{fraction:012d}")


def is_v7_input(raw):
    if SNIFF.search(raw[:SNIFF_BYTES]):
        return True
    if len(raw) > MAX_ARTIFACT_BYTES:
        return False
    try:
        data = json.loads(raw.decode("utf-8"))
    except (ValueError, RecursionError):
        return False
    return isinstance(data, dict) and data.get("schema") == SCHEMA


def main():
    try:
        if len(sys.argv) != 2:
            raise OSError
        with Path(sys.argv[1]).open("rb") as artifact:
            raw = artifact.read(MAX_ARTIFACT_BYTES + 1)
    except OSError:
        return v6.main()
    if not is_v7_input(raw):
        return v6.main()
    try:
        if len(raw) > MAX_ARTIFACT_BYTES:
            raise Reject(f"artifact is too large (more than {MAX_ARTIFACT_BYTES} bytes for schema {SCHEMA})")
        target, detail = reweighted_result(parse_strict(raw))
    except (ValueError, RecursionError, MemoryError) as error:
        print(f"RESULT valid=false score=0 detail={json.dumps(str(error))}")
        return 1
    print(f"RESULT valid=true score={target} detail={json.dumps(detail)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
