# SPDX-License-Identifier: MIT
"""Exact sanity checks for Uniform contraction and the depth limit of affine Behrend towers.

Run with Python 3.9 or newer. The rational mesh tests the formulas, not global
optimality. All row integrations use the original coordinate w. Endpoints
represent the separate continuous traces of the low and high rows.
"""

from fractions import Fraction as Q


ZERO, ONE = Q(0), Q(1)
LOW, END = Q(1, 4), Q(3, 4)
C = Q(5, 4)


def require(condition, diagnostic):
    if not condition:
        raise ArithmeticError(diagnostic)


def overlap(a, b, left, right):
    return max(ZERO, min(b, right) - max(a, left))


def row_stats(left, right, offset, slope, row):
    """Supremum and normalized integral of a nonnegative clipped affine row."""
    knots = {left, right}
    if slope:
        # U or V hits a branch endpoint, or U-1/4 hits 0 or 1/4.
        for level in (ZERO, LOW, 2 * LOW, END):
            w = (level - offset) / slope
            if left < w < right:
                knots.add(w)
    points = [(w, row(offset + slope * w)) for w in sorted(knots)]
    area = sum((y + z) * (v - u) / 2
               for (u, y), (v, z) in zip(points, points[1:]))
    return max(y for _, y in points), area / (right - left)


def images(delta, t):
    """Images under 2B of the low and high indicator functions, respectively."""
    beta, slope = LOW - delta, 4 * t
    require(ZERO <= beta <= LOW and ZERO <= t <= 2 * LOW - beta,
            ("invalid cut", delta, t))
    # The low output reads only the low input because the free scalar is zero.
    peak, a = row_stats(ZERO, LOW, beta, slope,
                        lambda u: 4 * overlap(max(ZERO, u - LOW), u, ZERO, LOW))
    _, g = row_stats(LOW, END, beta - slope / 2, slope,
                     lambda v: 2 * overlap(max(ZERO, v), END, ZERO, LOW))
    high_peak, high_avg = row_stats(
        LOW, END, beta - slope / 2, slope,
        lambda v: 2 * overlap(max(ZERO, v), END, LOW, END))
    return (peak, a, g), (high_peak, high_avg)


def predicted_areas(delta, t):
    """The manuscript's integral I and twice its J, before clipping at zero."""
    if delta >= t:
        return delta - t / 2, 2 * delta
    return ((delta**2 + (t - delta)**2) / (2 * t),
            (delta + t)**2 / (2 * t))


def grid():
    denom = 192
    count = clipped = 0
    for i in range(denom // 4 + 1):
        for j in range(i + denom // 4 + 1):
            delta, t = Q(i, denom), Q(j, denom)
            (peak, a, g), (high_peak, high_avg) = images(delta, t)
            loss, gain = predicted_areas(delta, t)
            cut = (delta, t)
            require(ZERO <= a <= peak <= ONE, ("low bounds", cut))
            require(a == ONE - 4 * loss, ("low average", cut))
            require(ZERO <= g <= gain <= 5 * loss, ("gain bounds", cut))
            require((g < gain) == (delta + t > LOW), ("clipping", cut))
            require(g + C * (peak + a) <= 2 * C, ("low contraction", cut))
            require(ZERO <= high_avg <= high_peak <= ONE, ("high contraction", cut))
            count += 1
            clipped += int(g < gain)
    require(count == 3577 and 0 < clipped < count, ("mesh coverage", count, clipped))
    print(f"PASS {count} rational cuts, {clipped} with strict high-row clipping")


def witnesses():
    (peak, a, g), _ = images(Q(1, 12), Q(1, 8))
    require((peak, a, g) == (ONE, Q(31, 36), Q(25, 144)), (peak, a, g))
    # Output minus input in P_c is g - c*gap, hence positive for every c < C.
    gap = 2 - peak - a
    require(gap > 0 and g / gap == C, ("sharp weight", gap, g))
    require(g - (C - Q(1, 10**30)) * gap > 0, "weakened weight accepted")
    _, high = images(Q(1, 8), Q(1, 8))
    # Equal mean and maximum of this continuous row imply it is constant.
    require(high == (ONE, ONE), ("high indicator", high))
    print(f"PASS low witness excess = {gap} * (5/4 - c), high indicator fixed")


def horizons():
    q = Q(25, 28)
    h = q**2 / (2 * (1 - q))
    require(h == Q(625, 168) and h / 2 + C * q == Q(125, 42), "prefix constant")
    expected = {6: (132, 126), 8: (173, 167), 12: (254, 248),
                15: (315, 309), 30: (620, 614)}
    for p, targets in expected.items():
        first = []
        for factor in (1, 2):
            k = 1
            while 125 * 25**k * 10**p >= factor * 42 * 28**k:
                k += 1
            e = Q(125, factor * 42) * q**k
            require(e < Q(1, 10**p) <= e / q, ("first horizon", p, factor, k))
            first.append(k)
        require(tuple(first) == targets, ("horizon mismatch", p, first))
        print(f"PASS 10^-{p} first K for E_K = {first[0]}, E_K/2 = {first[1]}")


if __name__ == "__main__":
    witnesses()
    grid()
    horizons()
