"""Exact, independent recheck of the 514-band record table. Python standard library only."""
import hashlib
import re
import sys
from array import array
from fractions import Fraction as Fr
from itertools import accumulate
from math import lcm, floor, ceil
from pathlib import Path


def check(z, why):
    if not z:
        raise ValueError(why)


N, M = 2**15, 128
a = Fr(4207, 6250)
k = Fr(9359, 32768)
r = Fr(4701, 16384)
g = a * (1 / (2 * k) - 2)
e = Fr(-861, 500000)
h = Fr(1721, 1000000)
c = Fr(223, 250000)
d0 = Fr(-11, 500000)
HASH = "fab9ee77e4d573e609a192df8a5cd163abf9485d6402b02735f5df3334ef2d58"
LO = 58050965917
HI = 58050965990
LO_DIFF = 917000
HI_DIFF = 990000


def read_files():
    path, source = map(Path, sys.argv[1:])
    data = path.read_bytes()
    check(hashlib.sha256(data).hexdigest() == HASH, "witness digest")
    w = array("Q", data)
    if sys.byteorder != "little":
        w.byteswap()
    check(len(w) == (N + 1) * (M + 1) and min(w) > 0 and max(w) <= 10**10, "data")
    rows = [tuple(map(int, p.split(","))) for p in re.findall(r"⟨([0-9, -]+)⟩", source.read_text(encoding="utf8"))]
    check(len(rows) == 514 and all(len(row) == 11 for row in rows), "table parse")
    check(rows[0][0] == 0 and rows[-1][1] == N and all(x[1] == y[0] for x, y in zip(rows, rows[1:])), "partition")
    check(all(rw[0] < rw[1] for rw in rows), "empty band")
    return w, rows


def S(i): return Fr(i, N) - Fr(3, 8)
def J(j): return Fr(j, 64) - Fr(5, 4)


def ends(i, j):
    s, t = S(i), J(j)
    if s <= Fr(1, 4):
        v = g * s + e * t
    elif s <= k:
        v = (g + 2 * a) * s - a / 2 + e * t
    elif s <= r:
        v = e * t + (s - k) / (r - k) * (h * t + c * r + d0)
    else:
        v = (e + h) * t + c * s + d0
    A = v - a / 3
    B = A + 2 * a * (Fr(1, 2) + min(0, s))
    D = 2 * a / 3 - 2 * v
    E = D - 4 * a * max(0, min(Fr(1, 4), s))
    p = (v - g * s - e * t) / (2 * a)
    check(0 <= p <= max(0, s - Fr(1, 4)) and p < Fr(1, 4), "displacement")
    check(S(0) <= A <= B <= S(N) and S(0) <= E <= D <= S(N), "domain")
    return tuple((x - S(0)) * N for x in (A, B, E, D))


def trapezoids(w):
    rows = [w[i * (N + 1):(i + 1) * (N + 1)] for i in range(M + 1)]
    P = [array("Q", accumulate((x + y for x, y in zip(row, row[1:])), initial=0)) for row in rows]
    checks = [max(abs(x - y) for x, y in zip(rw, t)) for rw, t in zip(rows, rows[1:])]
    slopes = []
    for i in range(N):
        diff = [rw[i + 1] - rw[i] for rw in rows]
        slopes.append((min(diff), max(diff)))
    return rows, P, slopes, max(checks)


def integral(q, H, f, P, y):
    row, alpha = divmod(y.numerator, y.denominator)
    beta = y.denominator - alpha
    u, v = f[row], f[row + 1 if alpha else row]
    p, t = P[row], P[row + 1 if alpha else row]

    def prim(z):
        i, d = divmod(z, q)
        whole = (beta * p[i] + alpha * t[i]) * H
        if not d:
            return whole
        left = beta * u[i] + alpha * v[i]
        right = beta * u[i + 1] + alpha * v[i + 1]
        return whole + d * ((2 * q - d) * left + d * right)

    return prim, y.denominator


def nodal(i, f, P):
    p = ends(i, 0)
    delta = [b - x for x, b in zip(p, ends(i, 1))]
    q = lcm(*(x.denominator for x in (*p, *delta)))
    A, B, E, D = [int(q * x) for x in p]
    da, db, de, dd = [int(q * x) for x in delta]
    l, ld = integral(q, q * q, f, P, (S(i) - J(0)) * 64)
    hh, hd = integral(q, q * q, f, P, (-2 * S(i) - J(0)) * 64)
    den = 8 * N * q * q * ld * hd * a.numerator
    numerator = a.denominator * 10**8
    offset = 58050965 * den
    z = den * 10**8
    upper = lower = None
    for j, row in enumerate(f):
        value = (2 * hd * (l(B) - l(A)) + ld * (hh(D) - hh(E))) * numerator - row[i] * offset
        if lower is None or value < lower:
            lower = value
        if upper is None or value > upper:
            upper = value
        A += da; B += db; E += de; D += dd
    return lower * 10**5 // z, -((-upper * 10**5) // z)


def step_image(rows):
    results = []
    for col in [6, 7]:
        vals = [v[col] for v in rows for _ in range(v[0], v[1])]
        prefix = list(accumulate(vals, initial=0))

        def bounds(left, right, vals=vals, prefix=prefix):
            def at(x):
                i = floor(x)
                return prefix[i] + (x - i) * vals[i] if i < N else prefix[-1]
            candidates = [at(left), at(right)]
            candidates.extend(prefix[ceil(left):floor(right) + 1])
            return min(candidates), max(candidates)

        results.append(bounds)
    return results


def band(row, slopes, dt, images, exact):
    start, stop, m, Mx, rlo, rhi, u, v, tlo, thi = row[:10]
    check(all(not S(start) < z < S(stop) for z in [0, Fr(1, 4), k, r]), "crossing a strip")
    corners = list(zip(ends(start, 0), ends(start, M), ends(stop, 0), ends(stop, M)))

    def Rint(i, j):
        x, y = i / N + S(0), j / N + S(0)
        t = min(y, max(x, Fr(1, 4)))
        return (t - x) * (1 + x + t) / 2 + (y - t) * Fr(3, 4)

    AA, BB, EE, DD = corners
    V = (2 * Rint(min(AA), max(BB)) + Rint(min(EE), max(DD))) / (12 * a)
    check(ceil(V * 10**9) == row[-1], ("V3", start))
    check(60000 * row[-1] <= 1000 * m + v and 1000 * Mx + v <= 11 * 10**12, "seed check")
    lowErr = upErr = 0
    lowShift = upShift = 0
    for (x, y, z, t), factor in zip(corners, [-2, 2, -1, 1]):
        if abs(factor) == 1 and S(stop) <= 0:
            continue
        q0, q1 = min(x, y, z, t), max(x, y, z, t)
        seg = slopes[floor(q0):ceil(q1)]
        L = min(x0 for x0, _ in seg)
        U = max(x1 for _, x1 in seg)
        ds = max(abs(x - z), abs(y - t)) / (stop - start)
        dtau = max(abs(x - y), abs(z - t)) / M
        child = Fr(1, 256 * abs(factor))
        offset = 2 * abs(factor) * child * dt * ds
        lowErr += max(0, L * factor, U * factor) * (ds * ds + dtau * dtau) + offset
        upErr += max(0, -L * factor, -U * factor) * (ds * ds + dtau * dtau) + offset
        lowShift += factor * images[0](q0, q1)[factor < 0]
        upShift += factor * images[1](q0, q1)[factor > 0]
    div = 4 * a * N
    r0 = min(lo for lo, _ in exact[start:stop + 1])
    r1 = max(hi for _, hi in exact[start:stop + 1])
    actual = (floor(r0 * 10 - 10**6 * lowErr / (8 * div)), ceil(r1 * 10 + 10**6 * upErr / (8 * div)),
              floor(lowShift * 1000 / div), ceil(upShift * 1000 / div))
    check(actual == (rlo, rhi, tlo, thi), (start, actual, (rlo, rhi, tlo, thi)))
    check(1000 * m + u > 0 and 1000 * m + v > 0, "not positive")
    return ((rlo + tlo) * 10**8 - LO * u - LO_DIFF * Mx,
            HI * v + HI_DIFF * m - (rhi + thi) * 10**8)


def main():
    w, rows = read_files()
    f, P, slopes, dt = trapezoids(w)
    print("Grid", N + 1, M + 1, "max neighbor difference", dt, flush=True)
    images = step_image(rows)
    data = []
    for i in range(N + 1):
        data.append(nodal(i, f, P))
        if not i % 8192:
            print("column", i, flush=True)
    margins = []
    for row in rows:
        i, j, m, Mx = row[:4]
        check(m == min(min(x[i:j + 1]) for x in f) and Mx == max(max(x[i:j + 1]) for x in f), "values")
        margins.append(band(row, slopes, dt, images, data))
    for i in [0, 1]:
        val, idx = min((v[i], j) for j, v in enumerate(margins))
        check(val > 0, "nonpositive slack")
        print("lower" if not i else "upper", "minimum scaled slack", val, "in band", idx)
    print("V3 minimum slack in thousandths", min(1000 * v[2] + v[7] - 60000 * v[-1] for v in rows))
    print("PASS", len(rows), "bands", (N + 1) * (M + 1), "nodes")


if __name__ == "__main__":
    main()
