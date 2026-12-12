"""Exhaustive checks of Cuts.triangle and the k-AP application through N=16.

Run with Python 3.10+ and no dependencies. The checks use integer arithmetic
and Fraction. The finite ratios do not establish any limiting assertion.
"""

from fractions import Fraction
from itertools import accumulate, product


N = 16
SCALES = (1, 2, 4, 8, 16)


def require(condition, *context):
    if not condition:
        raise AssertionError(context)


def admissible(f):
    return f[0] == 0 and f[1] == 1 and all(
        f[n - 1] <= f[n] and all(f[n] <= f[x] + f[n - x] for x in range(n + 1))
        for n in range(1, N + 1)
    )


def functions():
    # Monotonicity and subadditivity with 1 force every increment to be 0 or 1.
    for bits in product((0, 1), repeat=N - 1):
        f = tuple(accumulate((1, *bits), initial=0))
        if admissible(f):
            yield f


def rows(f):
    error = 0
    for j, half in enumerate(SCALES[:-1]):
        loss = 2 * f[half] - f[2 * half]
        require(loss >= 0, "negative loss", f, j)
        yield j, half, error, loss, 2 * error + loss
        error += loss


def triangle(f):
    checked = 0
    for j, half, error, loss, cap in rows(f):
        for total in range(2 * half + 1):
            for x in range(total + 1):
                y = total - x
                gap = f[x] + f[y] - f[total]
                require(0 <= gap <= cap, "triangle", f, j, x, y, gap, error, loss)
                checked += 1
    return checked


def check_functions():
    witness = tuple(n - n // 6 - (n + 2) // 6 for n in range(N + 1))
    count = checks = 0
    seen = False
    for f in functions():
        count += 1
        checks += triangle(f)
        seen |= f == witness
    require(seen, "Sharp.witness missing")
    require(checks == count * sum((n + 1) * (n + 2) // 2 for n in SCALES[1:]),
            "incomplete pair enumeration", checks)
    for j, x, expected in ((2, 3, (1, 0, 2)), (1, 2, (0, 1, 1))):
        _, half, error, loss, cap = list(rows(witness))[j]
        gap = 2 * witness[x] - witness[2 * x]
        require(x <= half and (error, loss, gap) == expected and gap == cap,
                "sharpness", j, x, error, loss, gap)
    print(f"N={N}, j=0..3 | {count} admissible functions | {checks} ordered triangle checks")
    print("Sharp.witness (j,x,y,E,D,gap) = (2,3,3,1,0,2), (1,2,2,0,1)")


def optimum(k, n):
    # Test every subset of [0,n) against every admissible positive step.
    forbidden = [
        sum(1 << (a + i * d) for i in range(k))
        for d in range(1, (n - 1) // (k - 1) + 1)
        for a in range(n - (k - 1) * d)
    ]
    best = 0
    for mask in range(1 << n):
        if all(mask & ap != ap for ap in forbidden) and mask.bit_count() > best.bit_count():
            best = mask
    # Recheck the winner by reconstructing progressions from pairs of elements.
    points = {i for i in range(n) if best & (1 << i)}
    for a in points:
        for b in points:
            if a < b:
                require(any(a + i * (b - a) not in points for i in range(2, k)),
                        "witness contains AP", k, n, points)
    return len(points)


def greedy(k, n):
    chosen = set()
    for b in range(n):
        if all(any(b - i * d not in chosen for i in range(1, k))
               for d in range(1, b // (k - 1) + 1)):
            chosen.add(b)
    return len(chosen)


def show(values):
    return ",".join(map(str, values))


def check_extremal(k):
    f = tuple(optimum(k, n) for n in range(N + 1))
    require(admissible(f), "extremal hypotheses", k, f)
    triangle(f)
    for m in range(1, N + 1):
        for n in range(1, N // (2 * m - 1) + 1):
            require(f[m] * f[n] <= f[(2 * m - 1) * n], "tight product", k, m, n)
    print(f"k={k} | r(0..{N})={show(f)}")
    for j, half, error, loss, cap in rows(f):
        # Closed shells as in Energy.lean. Consecutive shells share an endpoint.
        splits = (
            (Fraction(f[x] + f[n - x], f[n]), x, n - x)
            for n in range(half, 2 * half + 1)
            for x in range(n + 1)
        )
        worst, x, y = max(splits, key=lambda t: t[0])
        envelope = 1 + Fraction(cap, f[half])
        growth = Fraction(f[2 * half], f[half])
        require(1 <= worst <= envelope and 1 <= growth <= 2, "shell", k, j, worst)
        print(f"  j={j} growth={growth} E={error} D={loss} gap<={cap}"
              f" worst={worst} at {x}+{y} ratio<={envelope}")

    # A constructive lower envelope and a proper-cut upper envelope.
    F = [f[n] for n in SCALES]
    w = [greedy(k, n) for n in SCALES]
    U = [min((f[x] + f[n - x] for x in range(1, n)), default=n) for n in SCALES]
    require(all(0 < a <= b <= c for a, b, c in zip(w, F, U)), "sandwich", k)
    curvature = [Fraction(F[i] * F[i + 2], F[i + 1] ** 2) for i in range(3)]
    mixed = [Fraction(U[i] * U[i + 2], w[i + 1] ** 2) for i in range(3)]
    require(all(a <= b for a, b in zip(curvature, mixed)), "mixed dominance", k)
    print(f"  w={show(w)} F={show(F)} U={show(U)}"
          f" curvature={show(curvature)} mixed={show(mixed)}")
    return f


def main():
    check_functions()
    values = [check_extremal(k) for k in (3, 4, 5)]
    require(all(a <= b <= c for a, b, c in zip(*values)), "monotonicity in k")
    print(f"PASS | {len(values) * (2 ** (N + 1) - 1)} subsets | finite checks only")


if __name__ == "__main__":
    main()
