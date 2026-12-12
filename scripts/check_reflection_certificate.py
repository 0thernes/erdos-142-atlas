#!/usr/bin/env python3
"""Check Pokulevskii's 091d255a witness at exact rational endpoints.

Uses no external checker, endpoint table, microgrid or floating point.
See docs/research/REFLECTION_DOUBLING.md for provenance and scope.
"""
import argparse
from array import array
from fractions import Fraction as F
from hashlib import sha256
from math import lcm
from pathlib import Path
import sys

N, M = 32768, 128
WIDTH = N + 1
SIZE = WIDTH * (M + 1)
HASH = "e71f02c4b5ca851cae7b874908db8380e8381edb8b72bf0f473b2bff0af0d6b2"
RATE = 58050963
DEN = 10**8
A = F(336557, 500000)
K = F(4679, 16384)
R = K + F(1, 256)
G = A * (1 / (2 * K) - 2)
E, H, C, D = (F(k, 10**6) for k in (-1711, 1723, 916, -26))
LEFT, RIGHT = F(-3, 8), F(5, 8)
BOTTOM, TOP = F(-5, 4), F(3, 4)
BREAKS = (LEFT, F(0), F(1, 4), K, R, RIGHT)


def require(p, message):
    if not p:
        raise ValueError(message)


def check_decimal():
    # ln(x) = 2 atanh((x-1)/(x+1)). Bound the positive tail by a
    # geometric series after holding the remaining denominators fixed.
    def log_bounds(x):
        z = (x-1)/(x+1)
        require(0 < z < 1, "log argument")
        partial = sum(2*z**k/k for k in range(1, 81, 2))
        return partial, partial + 2*z**81/(81*(1-z*z))

    _, upper = log_bounds(F(DEN, RATE))
    lower, _ = log_bounds(F(2))
    require(8*upper < F("2.5053671906")**2 * lower, "decimal bound")


def limits(s, t):
    # The third strip interpolates the correction from zero at K to its
    # affine tail at R. Form each interval by its physical branch length.
    v = E * t
    if s <= K:
        v += G * s + 2 * A * max(0, s - F(1, 4))
    else:
        v += min(1, (s - K) / (R - K)) * (H * t + C * max(s, R) + D)
    shift = (v - G*s - E*t) / (2*A)
    require(0 <= shift <= max(0, s - F(1, 4)) and shift < F(1, 4), "shift")
    direct = v - A/3
    reflected = -2 * direct
    return (direct, direct + 2*A*(F(1, 2) + min(0, s)),
            reflected - 4*A*min(F(1, 4), max(0, s)), reflected)


def geometry():
    require((G + 2*A)*K == A/2, "pieces do not meet")
    for s in BREAKS:
        require(((s - LEFT)*N).denominator == 1, "strip crosses cell")
        require(BOTTOM <= s <= TOP and BOTTOM <= -2*s <= TOP, "child")
        for t in (BOTTOM, TOP):
            a, b, c, d = limits(s, t)
            require(LEFT <= a <= b <= RIGHT and LEFT <= c <= d <= RIGHT, "range")
    for l, r in zip(BREAKS, BREAKS[1:]):
        for t in (BOTTOM, TOP):
            da, db, dc, dd = [(v-u)/(r-l) for u, v in zip(limits(l,t), limits(r,t))]
            require(2*(da*da + db*db) + dc*dc + dd*dd <= 28*A, "s curvature")
            require(sum(map(abs, (da, db, dc, dd))) <= 11*A, "child curvature")
        for s in (l, r):
            da, db, dc, dd = [(v-u)/2 for u, v in zip(limits(s,BOTTOM), limits(s,TOP))]
            require(2*(da*da + db*db) + dc*dc + dd*dd <= 4*A*F(14, 10**6),
                    "t curvature")


def read_witness(path):
    require(path.stat().st_size == SIZE * 8, "witness length")
    data = path.read_bytes()
    require(sha256(data).hexdigest() == HASH, "witness digest")
    f = array("Q")
    f.frombytes(data)
    if sys.byteorder == "big":
        f.byteswap()
    require(len(f) == SIZE and 0 < min(f) <= max(f) <= 10**10, "witness range")
    return f


def prefixes(f):
    # Entries are <= 2*N*10**10. All further products use Python integers.
    p = array("Q", [0])*SIZE
    ds = dt = 0
    for start in range(0, SIZE, WIDTH):
        for k in range(start+1, start+WIDTH):
            p[k] = p[k-1] + f[k-1] + f[k]
            ds = max(ds, abs(f[k]-f[k-1]))
        if start:
            for k in range(start, start+WIDTH):
                dt = max(dt, abs(f[k]-f[k-WIDTH]))
    return p, ds*N, dt*(M//2)


def verify(path):
    check_decimal()
    geometry()
    f = read_witness(path)
    p, ls, lt = prefixes(f)
    allowance = -(-(7*ls + 11*lt)//(8*N*N)) - (-(56*ls)//(10**6 * 8*M*M))
    worst, failures, stronger_failures = 10**11, 0, 0
    for i in range(WIDTH):
        s = LEFT + F(i, N)
        # Common per-column denominator. Each endpoint varies linearly in j.
        ends = [[(v-LEFT)*N for v in limits(s,t)] for t in (BOTTOM, TOP)]
        q = M*lcm(*(v.denominator for row in ends for v in row))
        u = [int(q*v) for v in ends[0]]
        du = [int((y-x)*(q//M)) for x, y in zip(*ends)]
        direct, reflected = [(z-BOTTOM)*M/2 for z in (s, -2*s)]
        h = lcm(direct.denominator, reflected.denominator)

        def primitive(x, row):
            # 2*N*q^2 times the antiderivative from LEFT along this t-row.
            idx, rem = divmod(x, q)
            k = row*WIDTH + idx
            value = p[k]*q*q
            if rem:
                value += rem*((2*q-rem)*f[k] + rem*f[k+1])
            return value

        def integral(x, y, pos):
            row, w = divmod(pos, h)
            total = (h-w)*(primitive(y,row)-primitive(x,row))
            if w:
                total += w*(primitive(y,row+1)-primitive(x,row+1))
            return total

        lo, hi, rl, rh = u
        dl, dh, drl, drh = du
        tx, ty = int(h*direct), int(h*reflected)
        div = 2*N*q*q*h*4*A.numerator
        for j in range(M+1):
            raw = (2*integral(lo,hi,tx) + integral(rl,rh,ty))*A.denominator
            # Floor the complete sum only once, after the common denominator.
            safe = raw//div - allowance
            height = f[j*WIDTH + i]
            margin = safe + ((-RATE*height)//DEN)
            worst = min(worst, margin)
            failures += margin < 0
            stronger_failures += safe*DEN < (RATE+1)*height
            lo, hi, rl, rh = lo+dl, hi+dh, rl+drl, rh+drh
    print(f"nodes={SIZE} Ls={ls} Lt={lt} allowance={allowance} "
          f"minimum_margin={worst} failures={failures} "
          f"stronger_test_failures={stronger_failures}")
    require(failures == 0, "claimed rate fails")
    require(stronger_failures > 0, "negative control did not fail")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witness", type=Path)
    verify(parser.parse_args().witness)
