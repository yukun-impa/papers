"""Review entry point for compact, reweighted-selection certificates through b=12.

The codec supplies an early checked header and one sequential row per
partition. The moments pass derives the partition order and consumes the
entire row stream, including its final integrity and EOF checks. Bridge
classes, prefix units and transfer rows are computed afresh for each replay.

Proof correspondence: research/notes/a475cb9f03c9.md, sections 1–7, and
research/notes/a1d5dff4d5bf.md, conditions P2–P9. This is a preview entry
point. It does not replace the installed checker.
"""

from fractions import Fraction
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from check import SCALE, ceil_div
import check_v3 as v3
import check_v4 as v4
import check_v5 as v5
import check_v6 as v6
import check_v7 as v7


GRID_SOURCE = Path(__file__).resolve().parents[1] / "search/checker-proposal/prefix_kernel_b12_candidate.c"
GRID_SHA256 = "8fe7a2b710ef1d9e649f242f6cbd07bcd6f8efc1313cc4d32c449e84c53f5873"


class BridgeCosts:
    """Index the exact prefix plus the once-rounded middle and tail units."""

    def __init__(self, near, groups, rest):
        self.near = near
        self.groups = groups
        self.rest = rest

    def __getitem__(self, index):
        return self.near[index] + self.rest[self.groups[index]]


def distant_units(target, size, squares, a_tail, split, group_keys):
    """Apply v6's signed Taylor bound and v4's tail once per (pair count, offset sum).

    v6 uses only the sum and signed first moment of its input counts. A
    histogram placing all pairs at the two integers bracketing their mean
    has those same statistics. These histograms are used only for the
    middle range. The exact prefix uses the original ordered-pair counts.
    """
    representatives = []
    for pairs, displacement in group_keys:
        offset, remainder = divmod(displacement + (size - 1) * pairs, pairs)
        counts = [0] * (2 * size - 1)
        counts[offset] = pairs - remainder
        if remainder:
            counts[offset + 1] = remainder
        representatives.append(counts)
    middle = v6.distant_costs(target, size, squares, split, representatives)
    tail = a_tail * v4.bridge_tail_constant(target, size, len(squares))
    rest = [bound + tail / pairs for bound, (pairs, _) in zip(middle, group_keys, strict=True)]
    return [ceil_div(value.numerator * SCALE, value.denominator) for value in rest]


def prefix_units(prefix, target, size, squares, classes, engine):
    if engine == "kernel":
        return prefix.prefix_costs(target, size, squares, classes, engine="kernel")
    if engine != "directed-grid":
        raise v6.Reject("LRP_B12_PREFIX must be kernel or directed-grid")
    source = GRID_SOURCE.read_bytes()
    if sha256(source).hexdigest() != GRID_SHA256:
        raise v6.Reject("directed-grid prefix source hash mismatch")
    # The proposed kernel certifies the same exact integer ceiling for each
    # jump, falling back to full integer products when the grid is inconclusive.
    with TemporaryDirectory(prefix="lrp-b12-grid-") as directory:
        copy, binary = Path(directory) / "prefix.c", Path(directory) / "prefix"
        copy.write_bytes(source)
        try:
            subprocess.run([*v6.KERNEL_BUILD, "-o", str(binary), str(copy)], check=True,
                           capture_output=True, timeout=300)
        except subprocess.SubprocessError as error:
            raise v6.Reject("could not build the directed-grid prefix kernel") from error
        costs, _ = prefix.prefix_costs(target, size, squares, classes, engine="kernel", binary=binary)
    return costs, engine


def contraction_result(target_text, alpha, size, cutoff, states, vector, moments, prefix, *, prefix_engine="kernel"):
    """Recompute renewal, bridges, all exact row ratios and the root bound.

    moments is (mu, match, match_denominator, root, law_denominator, partitions),
    with root and match in v3 state order. The prefix module provides
    bridge_classes(size, states) and prefix_costs(target, size, squares, classes).
    """
    mu, match, match_denominator, root, law_denominator, partitions = moments
    target = Fraction(target_text)
    one = [Fraction(1)]
    squares, a_tail, w_upper = v3.renewal_bounds(alpha, one, one, cutoff)
    _, c_upper, tau_upper = v7.renewal_constants(w_upper, mu)

    classes, class_rows, groups, group_keys = prefix.bridge_classes(size, states)
    count = len(classes)
    split = min(cutoff, v6.EXACT_JUMPS)
    near, engine = prefix_units(prefix, target, size, squares[:split], classes, prefix_engine)
    del classes
    if len(near) != count or len(groups) != count:
        raise v6.Reject("prefix cost or group count differs from bridge class count")
    rest = distant_units(target, size, squares, a_tail, split, group_keys)
    costs = BridgeCosts(near, groups, rest)
    w_eff = 1 + c_upper
    ratios = v5.contraction(costs, class_rows, w_eff, match, match_denominator, vector)
    failing = [index for index, ratio in enumerate(ratios) if ratio >= 1]
    eta = max(ratios)
    constants = (f"mu={v5.decimal_up(mu)}, W_upper={v5.decimal_up(w_upper)}, "
                 f"W_eff={v5.decimal_up(w_eff)}")
    bound = f"contraction ratio <= {v5.decimal_up(eta)}"
    if failing:
        raise v6.Reject(f"no strict contraction ({constants}, {bound}, {len(failing)} of {len(ratios)} rows "
                        f"fail, first failing state {list(states[failing[0]])})")

    start = sum(Fraction(mass, law_denominator) * value for mass, value in zip(root, vector, strict=True))
    theta = (1 - eta) * min(vector) / (tau_upper * start)
    whole, fraction = divmod(theta.numerator * v5.DISPLAY_GRID // theta.denominator, v5.DISPLAY_GRID)
    taylor = f"1/{v6.taylor_root(size, split)}" if split < cutoff else "none"
    return (f"exact v9 b12 preview, schema={v7.SCHEMA}, block_size={size}, cutoff={cutoff}, "
            f"partitions={partitions}, states={len(states)}, strict_rows={len(ratios)}/{len(states)}, "
            f"classes={count}, distant_groups={len(group_keys)}, exact_prefix={split}, "
            f"taylor_constant={taylor}, prefix_engine={engine}, {constants}, {bound}, "
            f"worst state {list(states[ratios.index(eta)])}, theta >= {whole}.{fraction:012d}")


def check_certificate(path, *, prefix_engine="kernel"):
    import b12_codec
    import b12_moments
    import b12_prefix

    with b12_codec.open_certificate(path) as (header, rows):
        moments = b12_moments.stream_moments(Fraction(header.target), header.block_size, header.denominator, rows)
    states = v3.states_for(header.block_size)
    detail = contraction_result(header.target, header.alpha, header.block_size, header.cutoff, states, header.vector,
                                moments, b12_prefix, prefix_engine=prefix_engine)
    return header.target, detail


def main():
    try:
        if len(sys.argv) != 2:
            raise v6.Reject("usage: check_v9_b12.py CANDIDATE")
        score, detail = check_certificate(Path(sys.argv[1]), prefix_engine=os.getenv("LRP_B12_PREFIX", "kernel"))
    except ModuleNotFoundError as error:
        print(f"checker preview dependency unavailable: {error.name}", file=sys.stderr)
        return 2
    except (OSError, ValueError, RecursionError, MemoryError) as error:
        print(f"RESULT valid=false score=0 detail={json.dumps(str(error))}")
        return 1
    print(f"RESULT valid=true score={score} detail={json.dumps(detail)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
