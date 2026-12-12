# SPDX-License-Identifier: Apache-2.0
"""Exact coefficient enclosures and geometric checks for Atlas issue 6.
Run with Python 3.10+.
"""
import sys
from fractions import Fraction as F
from math import isqrt, lcm
N, M, Q = 32768, 128, 2**22
SCALE = 10**12
CASES = [
    ("MS23B1", "0.559472", "2.58900"),
    ("cone Lean input", "0.58002", "2.50735"),
    ("cone Python input", "0.580036", "2.50725"),
    ("Deldor14 lower", "0.580509532383", "2.50536759"),
    ("555tery step 57", "0.58050957", "2.50536743"),
    ("555tery step 61", "0.58050963", "2.5053671906"),
]


def check(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


def ln_bounds(x):
    # Expand log((1+z)/(1-z)). Dominate the tail with a geometric series.
    z = (x - 1) / (x + 1)
    check(0 < z < 1, "log domain")
    y = z
    lower = F(0)
    for i in range(1, 81, 2):
        lower += 2 * y / i
        y *= z*z
    return lower, lower + 2*y/(81*(1-z*z))


def sqrt_interval(x, y):
    def floor_root(t):
        return isqrt((t.numerator*SCALE**2)//t.denominator)
    low, high = floor_root(x), floor_root(y) + 1
    check(low**2 < x*SCALE**2 <= y*SCALE**2 < high**2, "sqrt bracket")
    check(high == low + 1, "not enough precision")
    def fmt(n):
        return f"{n//SCALE}.{n%SCALE:012}"
    return f"({fmt(low)}, {fmt(high)})"


def coefficients():
    a, b = ln_bounds(F(2))
    for label, growth, target in CASES:
        lo, hi = ln_bounds(1/F(growth))
        check(8*hi < a*F(target)**2, label)
        print(f"{label}: {growth}, C2 in {sqrt_interval(8*lo/b, 8*hi/a)}, "
              f"Ce in {sqrt_interval(8*lo, 8*hi)}")
    u = F("0.580509588166")
    check(F("0.580509532383") < F("0.58050957") < u, "old overlap")
    check(F("0.58050963") - u == F("0.000000041834"), "fixed operator gap")
    print("Latest lower endpoint exceeds the cited fixed-model upper by 0.000000041834.")


def strips():
    # Reconstruct from the physical row windows rather than the checker data file.
    a, k = F(336557, 500000), F(4679, 16384)
    r = k + F(1, 256)
    g, e, h = a*(1/(2*k)-2), F(-1711, 10**6), F(1723, 10**6)
    c, d = F(916, 10**6), F(-26, 10**6)
    s0, s1, t0, t1 = F(-3, 8), F(5, 8), F(-5, 4), F(3, 4)
    breaks = [s0, F(0), F(1, 4), k, r, s1]
    v0 = lambda s,t: g*s + e*t
    shifts = [v0, v0, lambda s,t: v0(s,t) + 2*a*(s-F(1,4)),
              lambda s,t: e*t + (s-k)/(r-k)*(h*t+c*r+d),
              lambda s,t: (e+h)*t+c*s+d]

    def corners(index, s, t):
        v = shifts[index](s, t)
        p = (v-v0(s,t))/(2*a)
        check(0 <= p <= max(0, s-F(1,4)) and p < F(1,4), "displacement")
        seam, top = p+F(1,2), min(p+F(3,4), F(1,2)+s)
        low = lambda y: v0(s,t) + a*(2*y-F(1,3))
        high = lambda y: -2*v0(s,t) + a*(F(8,3)-4*y)
        A, B = low(p), low(min(seam, top))
        E, D = high(max(top, seam)), high(seam)
        check(s0 <= A <= B <= s1 and s0 <= E <= D <= s1, "range")
        check(t0 <= s <= t1 and t0 <= -2*s <= t1, "child")
        return A, B, E, D

    lines = []
    for i, (l, u) in enumerate(zip(breaks, breaks[1:])):
        if i:
            for t in [t0, t1]:
                check(shifts[i-1](l,t) == shifts[i](l,t), "continuity")
        x0, x1 = (l-s0)*N, (u-s0)*N
        check(x0.denominator == x1.denominator == 1, "strip alignment")
        for t in [t0, t1]:
            z = [(y-x)/(u-l) for x,y in zip(corners(i,l,t), corners(i,u,t))]
            check((2*sum(q*q for q in z[:2])+sum(q*q for q in z[2:])) <= 28*a,
                  "pure s coefficient")
            check(sum(map(abs,z)) <= 11*a, "mixed coefficient")
        for s in [l,u]:
            z = [(y-x)/(t1-t0) for x,y in zip(corners(i,s,t0), corners(i,s,t1))]
            check(2*sum(q*q for q in z[:2])+sum(q*q for q in z[2:]) <= 4*a*F(14,10**6),
                  "pure t coefficient")
        # Bilinear coefficients in local mesh index i - x0 and row j.
        lines.append(f"{x0} {x1}")
        for col in zip(corners(i,l,t0), corners(i,u,t0), corners(i,l,t1), corners(i,u,t1)):
            A,B,C,D = [(v-s0)*N*Q for v in col]
            terms = [A, (B-A)/(x1-x0), (C-A)/M, (D-B-C+A)/(M*(x1-x0))]
            den = lcm(*(v.denominator for v in terms))
            row = [int(v*den) for v in terms] + [den]
            check(max(map(abs,row))*N*M*8 < 2**126, "coefficient arithmetic")
            lines.append(" ".join(map(str,row)))
    check((t1-t0)*N/M == 512 and (s0-t0)*N == 56*512 and (-2*s0-t0)*N == 128*512,
          "child grid alignment")
    print("PASS 5 strips, physical endpoints, shift continuity, child alignment, curvature bounds.")
    return "\n".join(lines)+"\n"


if __name__ == "__main__":
    if sys.argv[1:]:
        raise SystemExit("expected no arguments")
    coefficients()
    strips()
