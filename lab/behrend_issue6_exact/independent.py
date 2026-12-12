# SPDX-License-Identifier: MIT
"""Independent exact arithmetic audit of the two-state displacement witness.

Based on the formulas in PROOF.md at 555tery/quandle-orbit-series,
commit 091d255a21a654eb91e83e3b72af43c7ea3cafca, behrend-constant-2505367.
Input is the published generator's new_witness.bin. No rows file is read.
The check uses exact unrounded endpoints and an exact combined integral.
Only the finite numerical claims are tested. Python 3.9+, standard library.
"""
import hashlib
import sys
from array import array
from fractions import Fraction as F
from math import ceil, lcm
from pathlib import Path

N, M = 32768, 128
WIDTH = N + 1
A = F(336557, 500000)
K = F(4679, 16384)
R = K + F(1, 256)
G = A / (2 * K) - 2 * A
E, H, C, D0 = (F(i, 10**6) for i in (-1711, 1723, 916, -26))
S0, S1, T0, T1 = F(-3, 8), F(5, 8), F(-5, 4), F(3, 4)
KNOTS = (S0, F(0), F(1, 4), K, R, S1)
RATE = F(58050963, 10**8)
WITNESS = "e71f02c4b5ca851cae7b874908db8380e8381edb8b72bf0f473b2bff0af0d6b2"


def check(test, message):
    if not test:
        raise ValueError(message)


def log_minus(x):
    """Enclose -log(x) by the ordinary Taylor series in 1-x."""
    z = 1 - x
    check(0 < z < 1, "log domain")
    s = sum(z**i / i for i in range(1, 81))
    return s, s + z**81 / (81 * (1 - z))


def decimal():
    x, y = log_minus(RATE)
    u, v = log_minus(F(1, 2))
    for desc, lo, hi, bottom, top in (
        ("base two", 8 * x / v, 8 * y / u, "2.5053671905", "2.5053671906"),
        ("natural", 8 * x, 8 * y, "2.085854", "2.085856"),
    ):
        check(F(bottom)**2 < lo <= hi < F(top)**2, desc)
        print(f"{desc}: {bottom} < coefficient < {top}")


def row(s, t):
    # Linear interpolation in s on the transition strip, exactly at the knots.
    if s <= K:
        v = G * s + E * t + 2 * A * max(0, s - F(1, 4))
    elif s < R:
        v = E * t + (s - K) * (H * t + C * R + D0) / (R - K)
    else:
        v = (E + H) * t + C * s + D0
    p = (v - G * s - E * t) / (2 * A)
    check(0 <= p <= max(0, s - F(1, 4)) and p < F(1, 4), "displacement")
    a = v - A / 3
    b = a + A * (1 + 2 * min(s, 0))
    d = -2 * a
    e = d - A * min(1, max(0, 4 * s))
    check(S0 <= a <= b <= S1 and S0 <= e <= d <= S1, "interval")
    check(T0 <= s <= T1 and T0 <= -2 * s <= T1, "child state")
    return a, b, e, d


def endpoints():
    """Build exact endpoint recurrences from the four corners of each strip."""
    check((G + 2 * A) * K == A / 2 and (R - K) * 256 == 1, "continuity")
    cs = ct = ctt = 0
    for left, right in zip(KNOTS, KNOTS[1:]):
        i0, i1 = (int((s - S0) * N) for s in (left, right))
        check(S0 + F(i0, N) == left and S0 + F(i1, N) == right, "grid")
        corners = [[row(x, t) for x in (left, right)] for t in (T0, T1)]
        for lower, upper in corners:
            u, v, w, z = [(b - a) / (right - left) for a, b in zip(lower, upper)]
            cs = max(cs, (2 * (u*u + v*v) + w*w + z*z) / (4 * A))
            ct = max(ct, sum(map(abs, (u, v, w, z))) / A)
        for j in (0, 1):
            u, v, w, z = [(b - a) / 2 for a, b in zip(corners[0][j], corners[1][j])]
            ctt = max(ctt, (2 * (u*u + v*v) + w*w + z*z) / (4 * A))
        # Each endpoint in node coordinates has the form a+b*i+c*j+d*i*j,
        # using local i from zero through i1-i0 on this strip.
        coeff = []
        for z in range(4):
            p, q, r, s = [(u[z] - S0) * N for pair in corners for u in pair]
            coeff.append((p, (q - p)/(i1 - i0), (r - p)/M, (s - r - q + p)/(M * (i1 - i0))))
        den = lcm(*(x.denominator for part in coeff for x in part))
        affine = [tuple(int(x * den) for x in part) for part in coeff]
        for i in range(i0, i1 + int(i1 == N)):
            yield i, den, [(a + b*(i - i0), c + d*(i - i0)) for a,b,c,d in affine]
    check(cs <= 7 and ct <= 11 and ctt <= F(14, 10**6), "curvature constants")
    print("Exact corner coefficients", cs, ct, ctt)


def verify(path):
    raw = path.read_bytes()
    check(hashlib.sha256(raw).hexdigest() == WITNESS, "witness hash")
    f = array("q", raw)
    del raw
    check(f.itemsize == 8 and len(f) == WIDTH * (M + 1), "witness shape")
    if sys.byteorder == "big":
        f.byteswap()
    check(0 < min(f) <= max(f) <= 10**10, "witness range")
    # Prefix sums of nodal samples. Prefix[j,i] excludes the current node.
    prefix = array("q", [0]) * len(f)
    ds = dt = 0
    for k, val in enumerate(f):
        if k % WIDTH:
            prefix[k] = prefix[k - 1] + f[k - 1]
            ds = max(ds, abs(val - f[k - 1]))
        if k >= WIDTH:
            dt = max(dt, abs(val - f[k - WIDTH]))
    ls, lt = N * ds, (M // 2) * dt
    error = ceil(F(7*ls + 11*lt, 8*N*N)) + ceil(F(14*ls, 2*10**6*M*M))
    print("L_s", ls, "L_t", lt, "allowance", error)

    def primitive(x, row_index):
        # Units 1/(2*N*den^2). The fractional cell is evaluated by its
        # trapezoid with the endpoint interpolated in the same denominator.
        i, rem = divmod(x, den)
        k = row_index * WIDTH + i
        total = (2 * prefix[k] + f[k] - f[row_index * WIDTH]) * den * den
        if rem:
            total += rem * ((2 * den - rem) * f[k] + rem * f[k + 1])
        return total

    def area(x, y, child):
        if x == y:
            return 0
        k, w = child
        total = (512 - w) * (primitive(y, k) - primitive(x, k))
        if w:
            total += w * (primitive(y, k + 1) - primitive(x, k + 1))
        return total

    count = 0
    worst = None
    for i, den, coeff in endpoints():
        s = S0 + F(i, N)
        offsets = [(sj - T0) * M * 256 for sj in (s, -2 * s)]
        check(all(z.denominator == 1 for z in offsets), "child interpolation")
        alpha, beta = [divmod(int(z), 512) for z in offsets]
        bottom = 4 * A.numerator * 512 * 2 * N * den * den * RATE.denominator
        for j in range(M + 1):
            a, b, e, d = (value + step*j for value, step in coeff)
            if not (0 <= a <= b <= N*den and 0 <= e <= d <= N*den):
                raise ValueError((i, j, "endpoint range"))
            mass = 2 * area(a, b, alpha) + area(e, d, beta)
            gap = (mass * A.denominator * RATE.denominator -
                   (RATE.numerator * f[j * WIDTH + i] + error * RATE.denominator)
                   * (bottom // RATE.denominator))
            if gap < 0:
                raise ValueError((i, j, "subeigenfunction failed"))
            if worst is None or gap * worst[1] < worst[0] * bottom:
                worst = gap, bottom, i, j
            count += 1
    check(count == 4227201, "node count")
    gap, bottom, i, j = worst
    print("Minimum exact slack after allowance", F(gap, bottom), "at", (i,j))
    print("PASS exact unrounded node inequalities", count, "failures 0")


if __name__ == "__main__":
    decimal()
    verify(Path(sys.argv[1] if len(sys.argv) > 1 else "new_witness.bin"))
