"""Independent rational checks for the affine volume ceiling.

Run with Python 3.8 or newer, using only the standard library. Every sample
is exact. The grid is finite, and the two profile tests do not replace the
universal inequalities in the paper or the Lean development.
"""

from fractions import Fraction as F


RATE = F(1151, 2000)
Q = F(1, 2) / RATE
MU = F(557, 1000)
LIMIT = F(387, 500)
AREA = F(47, 3840)
DEN = 24


def check(ok, context):
    if not ok:
        raise AssertionError(context)


def cuts(n):
    for b in range(2 * n + 1):
        for s in range(2 * n - b + 1):
            yield b, s


def pos(y):
    return max(y, 0)


def breakpoints(b, s, a):
    """Scaled coordinates B,S,A with t replaced by x=S*t.

    The function is linear on every piece between the five possible
    changes of sign. Its value times DEN*K is an integer there at both
    endpoints. The trapezoid formula on each piece is exact.
    """
    k = 500000 * DEN
    h = 259893 * DEN - 250000 * a
    one_minus_r = 108893 * DEN - 250000 * a
    c, p = b - a, b - DEN

    def value(x):
        return (k * (pos(c + x) - pos(c - x) - 2 * pos(p + x - a))
                + h * pos(p + x) + one_minus_r * pos(p - x))

    if s == 0:
        return F(value(0), k * DEN)
    knots = sorted({0, s} | {x for x in (-c, c, -p, p, a - p) if 0 < x < s})
    twice = sum((value(left) + value(right)) * (right - left)
                for left, right in zip(knots, knots[1:]))
    return F(twice, 2 * s * k * DEN)


def coefficients(a):
    high_mass = MU - Q * (1 - a) / 4
    return 2 * (1 - high_mass) / Q - 1, 2 * high_mass / Q


def closed_form(b, s, a):
    """Evaluate the independent square-primitive formula on unscaled inputs."""
    h, r = coefficients(a)
    c, p = b - a, b - 1
    if not s:
        return (1 + h - r) * pos(p) - 2 * pos(p - a)

    def square(x):
        return pos(x) ** 2

    j = square(c + s) - 2 * square(c) + square(c - s)
    return (j + h * (square(p + s) - square(p))
            + (1 - r) * (square(p) - square(p - s))
            - 2 * (square(p + s - a) - square(p - a))) / (2 * s)


def scalar_grid():
    count = flat = 0
    best, where = None, None
    for b, s in cuts(DEN):
        for a in range(DEN + 1):
            args = F(b, DEN), F(s, DEN), F(a, DEN)
            g = breakpoints(b, s, a)
            check(g == closed_form(*args), ("primitive", args))
            check(g <= LIMIT, ("scalar ceiling", args))
            count += 1
            flat += int(s == 0)
            if best is None or g > best:
                best, where = g, args
    check(count == (2 * DEN + 1) * (DEN + 1) ** 2, "grid cardinality")
    print(f"Grid denominator {DEN}, triples {count}, zero slopes {flat}")
    print("Largest sampled G =", best, "at (b,s,a) = (" + ",".join(map(str, where)) + ")")
    print("Gap to 387/500 on this grid =", LIMIT - best)


# A four-atom threshold law. Both endpoints have positive mass.
LAW = ((F(0), F(1, 8)), (F(1, 3), F(1, 4)),
       (F(2, 3), F(1, 2)), (F(1), F(1, 8)))


def overlap(l, h, u, v):
    return pos(min(h, v) - max(l, u))


def profile_grid():
    """Integrate actual step profiles by interval intersections.

    The second high input is strictly less efficient than its flat
    replacement. Both inputs have total mass MU. The union of their
    breakpoints and the scalar breakpoints suffices for every integral.
    """
    check(sum(w for _, w in LAW) == 1, "probability law")
    low = [(l, u, Q * sum(w for a, w in LAW if a <= l))
           for (l, _), (u, _) in zip(LAW, LAW[1:])]
    low_area = sum((u - l) * height for l, u, height in low)
    high_mean = (4 * MU - low_area) / 2
    for name, heights in (("constant", (2, 2, 2, 2)), ("decreasing", (3, 2, 2, 1))):
        high = [(F(i - 2, 2), F(i - 1, 2), high_mean * h / 2)
                for i, h in enumerate(heights)]
        check(low_area + sum((u - l) * h for l, u, h in high) == 4 * MU, "mass")

        def rows(u):
            lo = (sum(h * overlap(l, v, u - 1, u) for l, v, h in low)
                  + overlap(1, 2, u - 1, u)) / 2
            hi = (sum(h * overlap(l, v, u, 1) for l, v, h in low)
                  + sum(h * overlap(l, v, u - 2, 1) for l, v, h in high)) / 4
            return lo, hi

        def expected(u, v):
            total = F(0)
            for a, w in LAW:
                h, r = coefficients(a)
                value = (pos(u - a) - pos(v - a) + h * pos(u - 1)
                         + (1 - r) * pos(v - 1) - 2 * pos(u - 1 - a))
                total += w * value
            return 2 * MU + Q * total / 4

        count = strict = nodes = 0
        largest = F(0)
        edges = {a for a, _ in LAW} | {1 + a for a, _ in LAW}
        edges.update(l + 2 for l, _, _ in high)
        for bi, si in cuts(8):
            b, s = F(bi, 8), F(si, 8)
            knots = {F(0), F(1)}
            if s:
                knots.update(abs(z - b) / s for z in edges if abs(z - b) < s)
            values, bound = [], []
            for t in sorted(knots):
                u, v = b + s * t, b - s * t
                lo, right = rows(u)
                _, left = rows(v)
                check(0 <= lo <= F(1, 2) and 0 <= right <= left, ("shape", name, b, s, t))
                actual, cap = lo + right + left, expected(u, v)
                check(actual <= cap, ("pair", name, b, s, t))
                if name == "constant":
                    check(actual == cap, ("pair equality", b, s, t))
                strict += int(actual < cap)
                nodes += 1
                values.append((t, actual))
                bound.append((t, cap))

            def mass(table):
                return sum((y - x) * (p + q) / 8
                           for (x, p), (y, q) in zip(table, table[1:]))

            raw = mass(values)
            averaged = sum(w * closed_form(b, s, a) for a, w in LAW)
            check(mass(bound) == MU / 2 + Q * averaged / 16, ("average", b, s))
            check(raw <= mass(bound) <= RATE * MU, ("output mass", b, s))
            check(raw + Q * AREA < RATE ** 2, ("terminal", b, s))
            largest = max(largest, raw)
            count += 1
        check((strict > 0) == (name == "decreasing"), "high profile distinction")
        print(f"High profile {name}, cuts {count}, paired knots {nodes}, strict {strict}")
        print("Largest sampled ordinary output mass =", largest)


def terminal_grid():
    # Coefficients in ascending degree. Multiplying through by 1+8w
    # leaves 64*w^3*(1-8*w)^2 after subtracting the width numerator.
    poly = [F(1, 4), -4, 32, -192, 512]
    product = [a + 8 * b for a, b in zip(poly + [0], [0] + poly)]
    product[0] -= F(1, 4)
    product[1] += 2
    check(product == [0, 0, 0, 64, -1024, 4096], "width majorant")
    integral = sum(F(c, (i + 1) * 8 ** (i + 1)) for i, c in enumerate(poly))
    check(integral == AREA, "notch integral")
    pairs = samples = 0
    for bi, si in cuts(DEN):
        beta, t = F(bi, 4 * DEN), F(si, 4 * DEN)
        if beta > F(1, 4) or beta < t / 2 or beta + t / 2 < F(1, 4):
            continue
        pairs += 1
        a = beta + t / 2 - F(1, 4)
        for i in range(DEN + 1):
            w = F(i, 8 * DEN)
            bottom = pos(beta + 4 * t * w - F(1, 4))
            top = a + (1 - 8 * w) * (beta - a - 4 * t * w) / (1 + 8 * w)
            width = (F(1, 4) - 2 * w) / (1 + 8 * w)
            check(0 <= bottom <= top <= F(1, 4) and top - bottom <= width,
                  ("notch", bi, si, i))
            samples += 1
    ordinary = RATE * MU - (MU / 2 + Q * LIMIT / 16)
    terminal = RATE ** 2 - (RATE * MU + Q * AREA)
    check(ordinary > 0 and terminal > 0, "positive margins")
    check(RATE * MU + 2 * Q * AREA > RATE ** 2, "doubled allowance must fail")
    print(f"Terminal cuts {pairs}, width samples {samples}, polynomial integral {integral}")
    print("Ordinary slack =", ordinary, "terminal slack =", terminal)
    print("Negative control passed. Doubling the area allowance breaks the scalar budget.")


if __name__ == "__main__":
    scalar_grid()
    profile_grid()
    terminal_grid()
    print("PASS exact finite checks. No inference of a grid optimum over real cuts.")
