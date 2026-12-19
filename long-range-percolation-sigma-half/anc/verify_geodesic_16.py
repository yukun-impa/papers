"""Recheck the Section 5 geodesic bound at radius 16, using Python 3.10+.

Run without arguments. The shortest-path proof and the scaling
from H to TARGET are given in Section 5 of the accompanying paper.

The state stores the earlier base vertices relative to the tip, newest
first, and an older extra vertex (0 denotes absence). Destinations are
reflected so the most recent predecessor has negative offset.
All verification and all weight calculations use integer arithmetic.
"""
from array import array
from fractions import Fraction
from math import isqrt

D = 10**12
H = Fraction(229, 1000)
TARGET = Fraction(229026, 10**6)
RADIUS = 16
JUMPS = (*range(-32, 0), *range(1, 33))


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def enclose():
    scaled = D * H
    require(scaled.denominator == 1, scaled)
    square = scaled.numerator**2
    floors = [0]
    for k in range(1, 4097):
        cube = k**3
        f = isqrt(square // cube)
        require(f*f*cube <= square < (f+1)**2*cube, ("bond", k, f))
        floors.append(f)
    # Two signs. Beyond 4096 use twice the integral from 4096 to infinity.
    integral = 4 * scaled / 64
    reset = 2 * sum(f + 1 for f in floors[33:]) + int(integral) + 1
    require(0 < reset - 2 * (sum(floors[33:]) + 4064) - integral <= 1, "reset")
    return floors, reset


def bases(suffix, radius, floors):
    """Transitions before the old extra vertex is considered. Share across slots."""
    vertices = (0,) + suffix
    keep = 1  # old tip, since the new jump has length at most 32
    for cap, a, b in zip((10, 5, 2), vertices, suffix):
        if abs(a - b) > cap:
            break
        keep += 1
    live, dropped = vertices[:keep], vertices[keep:]
    for jump in JUMPS:
        if jump in suffix:
            continue
        w = floors[abs(jump)] + 1
        for x in suffix:
            # ceil(w * (1 - f/D)) = w - floor(w*f/D).
            w -= w * floors[abs(x - jump)] // D
        best = 0
        for x in dropped:
            d = x - jump
            if abs(d) <= radius and (not best or abs(d) < abs(best)):
                best = d
        sign = 1 if jump > 0 else -1
        target = tuple(sign * (x - jump) for x in live)
        yield jump, target, best, w


def edges(shared, extra, radius, floors):
    for jump, target, best, w in shared:
        if extra:
            d = extra - jump
            if not d:
                continue
            w -= w * floors[abs(d)] // D
            # The old extra is always older than every newly dropped vertex.
            if abs(d) <= radius and (not best or abs(d) < abs(best)):
                best = d
        yield jump, target, best if jump > 0 else -best, w


def matrix(floors):
    """BFS by layers, grouped by suffix. Row order may differ from state ID."""
    # Each accepted signed jump has its own entry. Store the reset separately.
    weights = array("Q")
    columns = array("I")
    order, ends = array("I"), array("I")
    ids = {(): {0: 0}}
    pending = {(): [0]}
    size, pos = 1, 0
    while pending:
        layer, pending = pending, {}
        for suffix, extras in layer.items():
            shared = list(bases(suffix, RADIUS, floors))
            for extra in extras:
                old = suffix + ((extra,) if extra else ())
                require(len(old) == len(set(old)) <= 5 and 0 not in old, old)
                require(abs(extra) <= RADIUS and (not suffix or suffix[0] < 0), old)
                order.append(ids[suffix][extra])
                for _, dest, slot, w in edges(shared, extra, RADIUS, floors):
                    group = ids.get(dest)
                    if group is None:
                        group = ids[dest] = {}
                    col = group.get(slot)
                    if col is None:
                        require(size < 299549, ("excess state", dest, slot))
                        col = group[slot] = size
                        size += 1
                        pending.setdefault(dest, []).append(slot)
                    weights.append(w)
                    columns.append(col)
                    pos += 1
                ends.append(pos)
    require(size == len(order) and pos == len(weights) == len(columns), (size, len(order), pos))
    require(sorted(order) == list(range(size)), "row permutation")
    print("matrix", size, "rows", pos + size, "terms", len(ids), "suffixes")
    return weights, columns, order, ends


def main():
    floors, reset = enclose()
    weights, columns, order, ends = matrix(floors)
    require(len(order) == 299549 and len(weights) == 17806760, "state or term count")
    v = [D] * len(order)
    # The integer matrix A satisfies T(H) <= A / D entrywise.
    # Compute a positive vector via ceiling iteration, then check every
    # entry of Av <= q v. No convergence assumption is needed.
    for step in range(1, 31):
        require(min(v) > 0, "nonpositive vector")
        tail = reset * v[0]
        newv = [0] * len(v)
        left, q = 0, 0
        for i, right in zip(order, ends, strict=True):
            av = tail
            for w, j in zip(weights[left:right], columns[left:right], strict=True):
                av += w * v[j]
            newv[i] = (av + D - 1) // D
            q = max(q, (av + v[i] - 1) // v[i])
            left = right
        if step == 10:
            require(q == 999925608657, ("step 10 control", q))
        if q < D:
            print("step", step, "at C =", H, "ratio at most", q, "/", D, flush=True)
        # Each short weight is one linear opening factor multiplied by
        # decreasing closure factors. The long-step reset is linear in C.
        # Thus T(C') <= (C'/H) T(H) for H <= C' <= 1 before rounding.
        require(0 < H <= TARGET <= 1, "amplitude range")
        upper = (TARGET / H) * Fraction(q, D)
        if upper < 1:
            require(step == 12 and q == 999884231742, ("final step", step, q))
            print("PASS C_c >= 0.229026, exact ratio upper bound", upper)
            return
        v = newv
    raise ValueError("target did not pass")


if __name__ == "__main__":
    main()
