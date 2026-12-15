"""Rational two-sided comparison by discontinuous perturbations of a continuous test."""
from bisect import bisect_right
from fractions import Fraction as F
from itertools import accumulate
from math import ceil, floor

from check import N, M, STRIDE, S0, T0, T1, a, CUTS, endpoints, require
from mass import REF, UNIT


def gradient(w):
    low, high = [10**12] * N, [-10**12] * N
    tmax = 0
    for j in range(M + 1):
        k = j * STRIDE
        for i in range(N):
            diff = w[k + i + 1] - w[k + i]
            if diff < low[i]:
                low[i] = diff
            if diff > high[i]:
                high[i] = diff
        if j:
            tmax = max(tmax, max(abs(x - y) for x, y in zip(w[k:k + STRIDE], w[k - STRIDE:k])))
    return low, high, tmax * M // 2


def partition(step):
    return sorted(set(range(0, N + 1, step)) | {int(N * (x - S0)) for x in CUTS})


def describe(i, j, cols, slopes):
    lo, hi, lt = slopes
    c = cols[i:j + 1]
    low = F(min(row[0] for row in c), UNIT)
    high = F(max(row[1] for row in c), UNIT)
    fmin = min(row[2] for row in c)
    fmax = max(row[3] for row in c)
    left, right = S0 + F(i, N), S0 + F(j, N)
    terms = []
    loss, gain = F(0), F(0)
    values = [endpoints(s, t) for s in (left, right) for t in (T0, T1)]
    for idx, (weight, speed) in enumerate([(-2, 1), (2, 1), (-1, 2), (1, 2)]):
        if idx >= 2 and right <= 0:
            continue
        v = [x[idx] for x in values]
        bounds = (min(v), max(v))
        start = floor((bounds[0] - S0) * N)
        end = ceil((bounds[1] - S0) * N)
        require(0 <= start < end <= N, "slope range")
        dmax = max(abs(v[2] - v[0]), abs(v[3] - v[1])) / (right - left)
        tmax = max(abs(v[1] - v[0]), abs(v[3] - v[2])) / (T1 - T0)
        cross = 2 * lt * speed * dmax / (8 * N * N)
        sq = dmax**2 / (8 * N * N) + tmax**2 / (2 * M * M)
        m1, m2 = N * min(lo[start:end]), N * max(hi[start:end])
        loss += (max(0, weight * m1, weight * m2) * sq + abs(weight) * cross) / (4 * a)
        gain += (max(0, -weight * m1, -weight * m2) * sq + abs(weight) * cross) / (4 * a)
        terms.append((weight, *[(x - S0) * N for x in bounds]))
    return low - loss, high + gain, fmin, fmax, terms


def image(domain, boxes, u, sign):
    prefix = list(accumulate((x * (j - i) for i, j, x in zip(domain, domain[1:], u)), initial=0))

    def level(x):
        i = bisect_right(domain, x) - 1
        return prefix[i] + (x - domain[i]) * u[i] if i < len(u) else F(prefix[i])

    out = []
    for _, _, _, _, terms in boxes:
        value = F(0)
        for weight, x, y in terms:
            l, r = bisect_right(domain, x), bisect_right(domain, y)
            extrema = [level(x), level(y), *prefix[l:r]]
            value += weight * (min(extrema) if weight * sign > 0 else max(extrema))
        out.append(value / (4 * a * N))
    return out


def residual(box, sign, lam):
    low, high, fmin, fmax, _ = box
    return (low if sign == 1 else high) + (REF - lam) * (fmax if (REF - lam) * sign < 0 else fmin)


def improve(dom, boxes, sign, rounds=15):
    u = [F(0)] * len(boxes)
    for _ in range(rounds):
        im = image(dom, boxes, u, sign)
        lam = REF + (residual(boxes[-1], sign, REF) + im[-1]) / boxes[-1][3]
        u = [F(round(1000 * (residual(b, sign, lam) + v) / lam), 1000) for b, v in zip(boxes, im)]
    im = image(dom, boxes, u, sign)
    vals = []
    for b, v, x in zip(boxes, im, u):
        require(b[2] + x > 0, "positivity")
        r = residual(b, sign, REF) + v - REF * x
        vals.append(REF + r / ((b[3] if r * sign >= 0 else b[2]) + x))
    lam = min(vals) if sign == 1 else max(vals)
    return lam, u, vals.index(lam)


def depth_three(left, right):
    def prim(z):
        return (z + z * z - max(F(0), z - F(1, 4))**2) / 2
    A, B, E, D = zip(*(endpoints(S0 + F(i, N), t) for i in (left, right) for t in (T0, T1)))
    return (2 * (prim(max(B)) - prim(min(A))) + prim(max(D)) - prim(min(E))) / (12 * a)


def build(w, cols):
    require(len(cols) == N + 1, "incomplete mass table")
    slopes = gradient(w)
    dom = partition(64)
    boxes = [describe(i, j, cols, slopes) for i, j in zip(dom, dom[1:])]
    lam, u, k = improve(dom, boxes, 1)
    mu, v, h = improve(dom, boxes, -1)
    print("lower", lam, float(lam), "limiting band", k)
    print("upper", mu, float(mu), "limiting band", h)
    lu = image(dom, boxes, u, 1)
    hv = image(dom, boxes, v, -1)
    rows = []
    for z, (l, r) in enumerate(zip(dom, dom[1:])):
        low, high, fmin, fmax, _ = boxes[z]
        rows.append((l, r, fmin, fmax, floor(low * 10**6), ceil(high * 10**6),
                     int(1000 * u[z]), int(1000 * v[z]), floor(lu[z] * 10**6), ceil(hv[z] * 10**6),
                     ceil(10**9 * depth_three(l, r))))
    return lam, mu, rows
