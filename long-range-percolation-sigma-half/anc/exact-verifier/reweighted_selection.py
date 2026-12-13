"""Reweighted (defective) selection certificates: emitter and standalone exact verifier.

Task 3e736a101028, experiment, project long-range-percolation-upper.  Pending
review; not an installed checker and checker/ is unchanged.

Scheme.  As in the selection-numerators family (check_v6), every visited block
with internal graph g chooses one component S of g, but with an unnormalised
weight M_pi * q_pi(S), where pi is the component partition of g, q_pi is the
rational selection row (numerators over `denominator`) and

    M_pi = a_pi / sum_pi' P(pi') a_pi'          (a_pi positive integers),

so E M = 1 under the exact thinned partition law P.  Then (proof in
research/notes/3e736a101028.md)

    h_S = E[M^2 q(S)^2],   mu = E[M^2] >= 1,   F = 1 - 1/W,
    T_SU = h_U (K_SU + c sum_A h_A K_AU),   c = F/(1 - mu F),

and T v < v with v > 0 and mu F < 1 gives percolation.  c is increasing in F
and mu, F is increasing in W, so an upper W gives an upper c.  The verifier
computes the exact partition law, exact h and mu, the check_v6 upper bridge
costs K (256 exact jumps, v4 Jensen-Taylor remainder, v4 tails) and upper W,
and calls check_v5.contraction with the effective renewal constant 1 + c.

Block sizes 2..10 (task 513043a54a7b opened 10; the proof steps and the Taylor
constant 1/floor(sqrt(256 b + 1)) do not depend on b being at most 9).

Usage:
  python3 reweighted_selection.py emit RAW OUT --target T
  python3 reweighted_selection.py verify CERT [--mu-one]    (--mu-one is a negative control
                                                              that drops the mu penalty)
"""

import argparse
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path
import re
import sys

_HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE))
import check_v6 as v6  # noqa: E402  (puts checker/ on sys.path)

v5, v3 = v6.v5, v6.v3
SCHEMA = "reweighted-selection"
MAX_MULT = 10**12


def emit(args):
    lines = args.raw.read_text().split("\n")
    tag, size, alpha, _t, denominator, cutoff = lines[0].split()
    if tag != "raw-reweighted":
        raise ValueError("not a raw reweighted table")
    size, denominator, cutoff = int(size), int(denominator), int(cutoff)
    split = lines.index("vector")
    rows = [[int(x) for x in line.split()] for line in lines[1:split]]
    multipliers = [row[0] for row in rows]
    numerators = [row[1:] for row in rows]
    if any(sum(row) != denominator for row in numerators) or min(multipliers) < 1:
        raise ValueError("bad raw row")
    by_mask = {}
    for line in lines[split + 1:]:
        if line:
            mask, value = line.split()
            by_mask[int(mask)] = Fraction(int(value), 10**6)
    states = [st for count in range(size, 0, -1) for st in combinations(range(size), count)]
    vector = [str(by_mask[sum(1 << site for site in st)]) for st in states]
    data = {"schema": SCHEMA, "block_size": size, "target": args.target, "alpha": alpha,
            "tilt": "0/1", "cutoff": cutoff, "denominator": denominator,
            "multipliers": multipliers, "numerators": numerators, "vector": vector}
    args.output.write_text(json.dumps(data, separators=(",", ":")) + "\n", encoding="utf-8")
    print(f"wrote {args.output} bytes={args.output.stat().st_size} partitions={len(rows)}")


def verify(data, mu_one=False):
    fields = {"schema", "block_size", "target", "alpha", "tilt", "cutoff", "denominator",
              "multipliers", "numerators", "vector"}
    if data.keys() != fields or data["schema"] != SCHEMA:
        raise ValueError("expected schema reweighted-selection with exactly " + ", ".join(sorted(fields)))
    size, cutoff, target_text = data["block_size"], data["cutoff"], data["target"]
    if type(size) is not int or not 2 <= size <= 10:
        raise ValueError("block_size must be an integer in [2,10]")
    if type(cutoff) is not int or not 4 <= cutoff <= v6.MAX_CUTOFF:
        raise ValueError("bad cutoff")
    if not isinstance(target_text, str) or not re.fullmatch(r"0\.[0-9]{1,8}", target_text):
        raise ValueError("target must be a decimal in (0,1)")
    target = Fraction(target_text)
    if target == 0:
        raise ValueError("target must be positive")
    alpha = v6.read_rational(data["alpha"])
    if not Fraction(1, 4) < alpha < Fraction(1, 2) or v6.read_rational(data["tilt"]) != 0:
        raise ValueError("alpha must be in (1/4,1/2) and tilt zero")
    states = v3.states_for(size)
    vector = data["vector"]
    if not isinstance(vector, list) or len(vector) != len(states):
        raise ValueError("vector must have one positive entry per state")
    vector = [v6.unsigned_fraction(value, 12) for value in vector]
    if min(vector) <= 0:
        raise ValueError("vector must be positive")

    law, law_den = v5.partition_law(target, size)
    rows = v6.read_numerators(data["numerators"], law, data["denominator"])
    mults = data["multipliers"]
    if (type(mults) is not list or len(mults) != len(law)
            or any(type(a) is not int or not 1 <= a <= MAX_MULT for a in mults)):
        raise ValueError(f"multipliers must be {len(law)} integers in [1,10^12] in partition_law order")

    # Exact E M = 1 normalisation, mu = E M^2, h_S = E[M^2 q(S)^2].
    keys = list(law)
    z_num = sum(law[k] * a for k, a in zip(keys, mults))          # E a = z_num / law_den
    m2_num = sum(law[k] * a * a for k, a in zip(keys, mults))
    mu = Fraction(m2_num * law_den, z_num * z_num)
    if mu_one:
        mu = Fraction(1)
    grid = data["denominator"]
    state_masks = [sum(1 << site for site in st) for st in states]
    match = dict.fromkeys(state_masks, 0)
    for k, a in zip(keys, mults):
        for block, weight in rows[k].items():
            scaled = weight.numerator * (grid // weight.denominator)
            match[block] += law[k] * a * a * scaled * scaled * law_den
    match_list = [match[m] for m in state_masks]
    match_den = grid * grid * z_num * z_num
    # h_S = match_list / match_den.  Sanity: for all-equal multipliers this is check_v6's h.

    classes, classes_of = v5.bridge_classes(size, states)
    costs, w_upper, split = v6.class_costs(target, size, alpha, cutoff, classes)
    f_upper = 1 - 1 / w_upper
    if mu * f_upper >= 1:
        raise ValueError(f"mu*F >= 1 (mu={float(mu)}, F<={float(f_upper)})")
    w_eff = 1 + f_upper / (1 - mu * f_upper)
    ratios = v5.contraction(costs, classes_of, w_eff, match_list, match_den, vector)
    eta = max(ratios)
    failing = [i for i, r in enumerate(ratios) if r >= 1]
    info = (f"block_size={size}, cutoff={cutoff}, partitions={len(law)}, exact_prefix={split}, "
            f"mu={v5.decimal_up(mu)}, W_upper={v5.decimal_up(w_upper)}, W_eff={v5.decimal_up(w_eff)}, "
            f"contraction ratio <= {v5.decimal_up(eta)}, worst_row={list(states[ratios.index(eta)])}")
    if failing:
        raise ValueError(f"no strict contraction ({info}, {len(failing)} of {len(ratios)} rows fail)")
    return target_text, info


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest="cmd", required=True)
    e = sub.add_parser("emit")
    e.add_argument("raw", type=Path)
    e.add_argument("output", type=Path)
    e.add_argument("--target", required=True)
    v = sub.add_parser("verify")
    v.add_argument("cert", type=Path)
    v.add_argument("--mu-one", action="store_true")
    args = parser.parse_args()
    if args.cmd == "emit":
        emit(args)
        return 0
    try:
        data = json.loads(args.cert.read_text(encoding="utf-8"), object_pairs_hook=v3.unique_object)
        target, info = verify(data, args.mu_one)
    except (ValueError, RecursionError) as error:
        print(f"RESULT valid=false score=0 detail={json.dumps(str(error))}")
        return 1
    print(f"RESULT valid=true score={target} detail={json.dumps('reweighted selection, pending review, ' + info)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
