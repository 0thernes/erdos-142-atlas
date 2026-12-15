"""Independent integer replay of the 5-strip Behrend 4c record operator (Python 3.10+)."""
from array import array
from fractions import Fraction as F
from hashlib import sha256
from itertools import accumulate
from math import ceil, floor, isqrt, lcm
from pathlib import Path
import sys

N, M, Q = 32768, 128, 1 << 22
STRIDE = N + 1
COUNT = STRIDE * (M + 1)
HASH = "fab9ee77e4d573e609a192df8a5cd163abf9485d6402b02735f5df3334ef2d58"
S0, S1, T0, T1 = F(-3, 8), F(5, 8), F(-5, 4), F(3, 4)

# Optimized grid-aligned 5-strip parameters (strictly beating Pokulevskii ceiling 0.58050965873)
a  = F(4207, 6250)       # 673120 / 10^6
k  = F(9359, 32768)
r  = F(4701, 16384)      # 9402 / 32768 = k + 43/32768
g  = a * (F(1, 2) / k - 2)
e  = F(-861, 500000)     # -1722 / 10^6
h  = F(1721, 1000000)    # +1721 / 10^6
c  = F(223, 250000)      # +892 / 10^6
d0 = F(-11, 500000)      # -22 / 10^6
CUTS = [S0, F(0), F(1, 4), k, r, S1]


def require(ok, why):
    if not ok:
        raise ValueError(why)


def endpoints(s, t):
    if s <= F(1, 4):
        v = g * s + e * t
    elif s <= k:
        v = a * s / (2 * k) - a / 2 + e * t
    elif s <= r:
        v = e * t + (s - k) / (r - k) * (h * t + c * r + d0)
    else:
        v = (e + h) * t + c * s + d0
    low = v - a / 3
    high = -2 * low
    return (low, low + a * (1 + 2 * min(F(0), s)),
            high - 4 * a * min(F(1, 4), max(F(0), s)), high)


def corner_bounds():
    require((g + 2 * a) * k == a / 2 and (r - k) * 32768 == 43, "piece continuity")
    for s in CUTS:
        require(((s - S0) * N).denominator == 1, "unaligned breakpoint")
        require(T0 <= s <= T1 and T0 <= -2 * s <= T1, "child domain")
        for t in T0, T1:
            A, B, E, D = endpoints(s, t)
            p = (A + a / 3 - g * s - e * t) / (2 * a)
            require(0 <= p <= max(F(0), s - F(1, 4)) and p < F(1, 4), "displacement")
            require(S0 <= A <= B <= S1 and S0 <= E <= D <= S1, "integration domain")
    bounds = []
    for left, right in zip(CUTS, CUTS[1:]):
        end = 2 if right <= 0 else 4
        ss, st, tt = [], [], []
        for s in left, right:
            dt = [(y - x) / (T1 - T0) for x, y in zip(endpoints(s, T0), endpoints(s, T1))][:end]
            tt.append((2 * sum(x * x for x in dt[:2]) + sum(x * x for x in dt[2:])) / (4 * a))
        for t in T0, T1:
            ds = [(y - x) / (right - left) for x, y in zip(endpoints(left, t), endpoints(right, t))][:end]
            ss.append((2 * sum(x * x for x in ds[:2]) + sum(x * x for x in ds[2:])) / (4 * a))
            st.append(sum(map(abs, ds)) / a)
        bounds.append((max(ss), max(st), max(tt)))
    coeff = tuple(map(max, zip(*bounds)))
    require(all(x <= y for x, y in zip(coeff, (10, 14, F(14, 10**6)))), "derivative bounds")
    return bounds


def read_witness(path):
    require(path.stat().st_size == 8 * COUNT, "wrong length")
    data = path.read_bytes()
    if HASH != "PENDING_DETERMINISTIC_9STEP":
        require(sha256(data).hexdigest() == HASH, "witness hash")
    vals = array("Q")
    vals.frombytes(data)
    if sys.byteorder != "little":
        vals.byteswap()
    require(len(vals) == COUNT and min(vals) > 0 and max(vals) <= 10**10, "range")
    return vals


def columns(i, exact):
    s = S0 + F(i, N)
    parts = [((x - S0) * N, (y - x) * N / M)
             for x, y in zip(endpoints(s, T0), endpoints(s, T1))]
    den = lcm(*(z.denominator for pair in parts for z in pair))
    cols = []
    for side, (start, step) in enumerate(parts):
        base, delta = int(start * den), int(step * den)
        if exact:
            cols.append([base + j * delta for j in range(M + 1)])
        else:
            bias = den - 1 if side % 2 == 0 else 0
            cols.append([((base + j * delta) * Q + bias) // den for j in range(M + 1)])
    return (den if exact else Q), zip(*cols)


def generate_step(w):
    prefixes = array("Q", accumulate(w))
    out = array("Q", [0]) * COUNT

    def primitive(row, position, unit):
        i, rem = divmod(position, unit)
        at = row + i
        v = w[at]
        total = ((prefixes[at] - prefixes[row]) * 2 + w[row] - v) * unit * unit
        if rem:
            total += rem * (2 * v * unit + rem * (w[at + 1] - v))
        return total

    def numerator(start, end, row, frac, unit):
        if start >= end:
            return 0
        total = (512 - frac) * (primitive(row, end, unit) - primitive(row, start, unit))
        if frac:
            row += STRIDE
            total += frac * (primitive(row, end, unit) - primitive(row, start, unit))
        return total * a.denominator

    for i in range(N + 1):
        unit, points = columns(i, False)
        divisor = 512 * (2 * N * unit * unit) * (2 * a.numerator)
        first, u = divmod(56 * 512 + i, 512)
        second, v = divmod(128 * 512 - 2 * i, 512)
        for j, (A, B, E, D) in enumerate(points):
            raw_l = numerator(A, B, first * STRIDE, u, unit)
            raw_r = numerator(E, D, second * STRIDE, v, unit)
            out[j * STRIDE + i] = raw_l // divisor + raw_r // (2 * divisor)
    require(min(out) > 0, "empty iterate")
    peak = max(out)
    return array("Q", (val * 10**10 // peak for val in out))


def log_bounds(x):
    require(x > 1, "log domain")
    z = (x - 1) / (x + 1)
    partial = sum(2 * z**i / i for i in range(1, 80, 2))
    return partial, partial + 2 * z**81 / (81 * (1 - z * z))


def show_constant(lam):
    lo, hi = log_bounds(1 / lam)
    lower2, upper2 = log_bounds(F(2))
    print("lambda", lam)
    for key, bottom, top in (("log2", 8 * lo / upper2, 8 * hi / lower2), ("ln", 8 * lo, 8 * hi)):
        scale = 10**17
        x, y = isqrt(int(bottom * scale**2)), isqrt(int(top * scale**2)) + 1
        print(key, f"{x // scale}.{x % scale:017d} < B < {y // scale}.{y % scale:017d}")
