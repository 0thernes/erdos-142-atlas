# SPDX-License-Identifier: MIT
"""Shifted exact unrounded one-sided ratio scan of the two-state displacement witness.

The endpoint recurrence and primitive adapt the independent MIT-licensed
Atlas audit in the neighboring independent.py. The one-sided errors and ratios
are separate checks. See SHIFT.md for the mathematical justification.

Based on the formulas in PROOF.md at 555tery/quandle-orbit-series,
commit 091d255a21a654eb91e83e3b72af43c7ea3cafca, behrend-constant-2505367.
Input is the published generator's new_witness.bin. No rows file is read.
The check uses exact unrounded endpoints and an exact combined integral.
Only the finite numerical claims are tested. Python 3.10+, standard library.
"""
import hashlib
import sys
from array import array
from fractions import Fraction as F
from math import lcm
from rate import report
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

    neg = right = lt = 0
    for i, x in enumerate(f):
        col = i % WIDTH
        if col:
            prefix[i] = prefix[i-1] + f[i-1]
            neg = max(neg, f[i-1]-x)
            if 4*col > 3*N:
                right = max(right, x-f[i-1])
        if i >= WIDTH:
            lt = max(lt, abs(x-f[i-WIDTH]))
    neg *= N
    lt *= M//2
    check(right == 0, "positive slope at a right endpoint")
    print("SHA-256", WITNESS)
    print("min f", min(f), "max f", max(f), "Q", neg, "L", lt, "right", right)
    for s in KNOTS[1:]:
        for t in (T0,T1):
            _, high, _, end = row(s,t)
            check(min(high,end) > F(3,8), "endpoint below monotonicity threshold")
    velocities = [G, G+2*A, *(256*(H*t+C*R+D0) for t in (T0,T1)), C]
    bound = []
    for j, v in enumerate(velocities):
        w = -2*v - 4*A*(j == 0)
        bound.append(neg*(2*v*v + w*w)/(4*A) + lt*(4*abs(v)+abs(w))/A)
    right_loss = max(bound)/(8*N*N) + 3*max(E*E,(E+H)**2)*neg/(4*A*M*M)
    # A common denominator gives exact traversal of the left rectangles.
    g2 = G+2*A
    coeff = (g2*g2/(16*A*N*N), -G*G/(16*A*N*N),
             2*lt*(g2-G)/(16*A*N*N), E*E/(4*A*M*M), right_loss)
    scale = lcm(*(q.denominator for q in coeff))
    up, low, mix, step, rloss = [int(q*scale) for q in coeff]
    print("right loss", right_loss, flush=True)

    def left_cells(i, den, coeffs):
        # Given column i, return M losses for the adjacent rectangles on its right.
        # s lies in one child strip. Simultaneously bound both child rows.
        child = 56 + i//512
        start = child * WIDTH
        (a0, da), (b0, db) = coeffs[:2]
        check(da == db < 0, "unexpected t variation")
        alpha, beta = int(G*den), int(g2*den)
        check(alpha == G*den and beta == g2*den and alpha < 0 < beta, "s variation")

        def slope_min(x):
            return N * min(f[r+k+1]-f[r+k] for r in (start,start+WIDTH)
                           for k in range((a0 + alpha + da*(x+1))//den,
                                          -(-(a0+da*x)//den)))

        def slope_max(x):
            return N * max(f[r+k+1]-f[r+k] for r in (start,start+WIDTH)
                           for k in range((b0+db*(x+1))//den,
                                          -(-(b0+beta+db*x)//den)))

        def loss(p,q):
            return max(0, up*p+low*q+mix)+max(0, step*(p-q))
        if i < 256:
            return [loss(slope_max(x), slope_min(x)) for x in range(M)]
        # A broader enclosure over the entire t range for later columns.
        q = N * min(f[r+k+1]-f[r+k] for r in (start,start+WIDTH)
                    for k in range((a0+alpha+da*M)//den, -(-a0//den)))
        p = N * max(f[r+k+1]-f[r+k] for r in (start,start+WIDTH)
                    for k in range((b0+db*M)//den, -(-(b0+beta)//den)))
        return [loss(p,q)]*M

    count = 0
    # The search cap is much smaller than the minimum nodal value.
    cap = 256
    check(cap < min(f), "shift too large")
    candidates = []
    previous = [0]*M
    cuts = [int((x-S0)*N) for x in KNOTS]
    maxleft = 0
    for i, den, coeff in endpoints():
        if i % 4096 == 0:
            print("column", i, flush=True)
        offset = 56*512 + i
        alpha, beta = divmod(offset,512), divmod(128*512-2*i,512)
        if i < cuts[1]:
            cells = left_cells(i,den,coeff)
            maxleft = max(maxleft, max(cells))
        else:
            cells = [rloss]*M
        shared = [max(u,v) for u,v in zip(previous,cells)]
        previous = cells
        losses = [max(u,v) for u,v in zip([0]+shared,shared+[0])]
        mass_units = N//8 + min(i,5*N//8)
        column = []
        first = last = None
        divisor = 4 * A.numerator * 512 * 2 * N * den * den
        total = divisor*scale
        for j in range(M+1):
            a, b, e, d = (value + delta*j for value,delta in coeff)
            if not (0 <= a <= b <= N*den and 0 <= e <= d <= N*den):
                raise ValueError((i,j,"endpoint range"))
            mass = (2*area(a,b,alpha)+area(e,d,beta))*A.denominator
            value = f[j*WIDTH+i]
            if (mass - 24*divisor)*RATE.denominator < RATE.numerator * value * divisor:
                raise ValueError((i,j,"unrounded nodal slack below 24"))
            num = mass*scale-losses[j]*divisor
            # T1 = mass_units / N. Clear N and the common integration denominator.
            lhs = num * N
            correction = mass_units * total
            rowdata = (i, j, value, lhs, correction, total*N)
            column.append(rowdata)
            if first is None or lhs*first[2] < first[3]*value:
                first = rowdata
            if last is None or (lhs-cap*correction)*(last[2]-cap) < (last[3]-cap*correction)*(value-cap):
                last = rowdata
            count += 1
        # Within a column, comparing two shifted ratios by cross multiplication
        # cancels the quadratic term. Dominance at both endpoints suffices.
        if first == last:
            candidates.append(first)
        else:
            cut = first[3]-cap*first[4]
            candidates.append(first)
            candidates.extend(x for x in column if
                              (x[3]-cap*x[4])*(first[2]-cap) < cut*(x[2]-cap))
    check(count == 4227201, "node count")
    print("nodes", count, "minimum unrounded slack at least 24")
    print("maximum left loss", F(maxleft,scale))
    print("retained candidates", len(candidates), flush=True)

    def minima(c):
        worst = [None]*5
        for i,j,value,lhs,correction,denominator in candidates:
            num = lhs-c*correction
            den = denominator*(value-c)
            for k in range(5):
                if cuts[k] <= i <= cuts[k+1]:
                    best = worst[k]
                    if best is None or num*best[1] < best[0]*den:
                        worst[k] = num, den, i, j, value
        return [(F(a,b), i, j, f0) for a,b,i,j,f0 in worst]

    # Each node ratio is monotone in c. Their minimum has interval upper
    # level sets. For adjacent integers compare the worst ratios directly.
    low, high = 0, cap
    while low < high:
        c = (low+high)//2
        if min(minima(c))[0] < min(minima(c+1))[0]:
            low = c+1
        else:
            high = c
    shift = low
    print("shift", shift)
    for c in (0, shift-1, shift, shift+1):
        check(0 <= c <= cap, "boundary shift")
        rate, i, j, value = min(minima(c))
        print("shift", c, "minimum rate", rate, "at", i,j,"f", value)
    worst = minima(shift)
    for t,(ratio,i,j,value) in enumerate(worst):
        print("strip", t, KNOTS[t], KNOTS[t+1], "minimum ratio", ratio)
        print("i,j,f", i,j,value)
    best = min(worst)[0]
    report(best)
    print("PASS")


if __name__ == "__main__":
    verify(Path(sys.argv[1]))
