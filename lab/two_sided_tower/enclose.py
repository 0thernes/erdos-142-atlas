# SPDX-License-Identifier: Apache-2.0
"""Two-sided bounds using signed curvature on blocks of at most 128 columns.

Run python -I -B enclose.py witness.bin with the little-endian witness.
All endpoint, interpolation and comparison operations are exact.
"""
from array import array
from fractions import Fraction as F
from hashlib import sha256
from math import isqrt, ceil, floor
from pathlib import Path
import sys

N, M = 32768, 128
W = N + 1
S = 10**15
Q = 3*4679*10**6*128
A = F(336557, 500000)
K = F(4679, 16384)
R = K + F(1, 256)
G = A*(1/(2*K)-2)
E, H, C, D = [F(i, 10**6) for i in (-1711, 1723, 916, -26)]
X, Y = F(-3, 8), F(-5, 4)
SHA = 'e71f02c4b5ca851cae7b874908db8380e8381edb8b72bf0f473b2bff0af0d6b2'


def endpoints(i, t):
    s = X + F(i, N)
    if s <= F(1, 4):
        shift = G*s + E*t
    elif s < K:
        shift = (G+2*A)*s - A/2 + E*t
    elif s < R:
        shift = E*t + 256*(s-K)*(H*t+C*R+D)
    else:
        shift = (E+H)*t + C*s + D
    a = shift - A/3
    b = a + A*(1+2*min(s, 0))
    d = -2*a
    e = d - A*min(1, max(0, 4*s))
    if not X <= a <= b <= X+1 or not X <= e <= d <= X+1:
        raise ValueError('invalid endpoint')
    if not (Y <= s <= Y+2 and Y <= -2*s <= Y+2):
        raise ValueError('invalid child')
    return a, b, e, d


def mul(a, b):
    vals = [x*y for x in a for y in b]
    return min(vals), max(vals)


def sq(a):
    return (0 if a[0] <= 0 <= a[1] else min(x*x for x in a), max(x*x for x in a))


def scale(pair, c):
    return mul(pair, (c, c))


def add(a, b):
    return (a[0]+b[0], a[1]+b[1])


def block_errors(y):
    # No block crosses a displacement or a child interpolation breakpoint.
    knots = [0, 12288, 20480, 21646, 21774, N]
    if [X+F(i, N) for i in knots] != [X, 0, F(1, 4), K, R, X+1]:
        raise ArithmeticError('knot')
    if (G+2*A)*K != A/2 or 256*(R-K) != 1:
        raise ArithmeticError('discontinuity')
    cuts = sorted(set(knots + list(range(0, N, 128))))
    errors = [(0, 0)]*W
    for l, r in zip(cuts, cuts[1:]):
        ss = tt = (F(0), F(0))
        corners = [endpoints(i, t) for t in (Y, Y+2) for i in (l, r)]
        for edge in range(4):
            low = edge < 2
            if not low and r <= 12288:
                continue  # Identical endpoints, identically zero integral.
            u = 1 if low else -2
            h = [(u*(X+F(i, N))-Y)*(M//2) for i in (l, r)]
            row = floor(min(h))
            if not 0 <= row < M or max(h) > row+1:
                raise ArithmeticError('child row')
            a, b, c, d = [v[edge] for v in corners]
            ds = sorted(((b-a)*N/(r-l), (d-c)*N/(r-l)))
            dt = sorted(((c-a)/2, (d-b)/2))
            # Include both adjacent cells at a knot, clipped to the domain.
            p = max(0, ceil((min(a,b,c,d)-X)*N)-1)
            q = min(N, floor((max(a,b,c,d)-X)*N)+1)
            dz = [(y[k+1]-y[k])*N for j in (row, row+1)
                  for k in range(W*j+p, W*j+q)]
            du = [(y[k+W]-y[k])*(M//2) for k in range(W*row+p, W*row+q+1)]
            fz, fu = (min(dz), max(dz)), (min(du), max(du))
            w = (1 if edge%2 else -1)/((2 if low else 4)*A)
            ss = add(ss, scale(add(mul(fz, sq(ds)), scale(mul(fu, ds), 2*u)), w))
            tt = add(tt, scale(mul(fz, sq(dt)), w))
        # Positive curvature puts the chord above the function.
        minus = max(ss[1], F(0))/(8*N*N) + max(tt[1], F(0))/(2*M*M)
        plus = max(-ss[0], F(0))/(8*N*N) + max(-tt[0], F(0))/(2*M*M)
        # Round both nonnegative allowances upward to a millionth of one unit.
        for i in range(l, r+1):
            errors[i] = (max(errors[i][0], ceil(minus*10**6)),
                         max(errors[i][1], ceil(plus*10**6)))
    print('blocks', len(cuts)-1, 'maximum allowances over 10^6',
          max(x[0] for x in errors), max(x[1] for x in errors))
    return errors


def check(path):
    raw = path.read_bytes()
    if sha256(raw).hexdigest() != SHA:
        raise ValueError('Input mismatch')
    y = array('q', raw)
    del raw
    if sys.byteorder != 'little':
        y.byteswap()
    if len(y) != W*(M+1) or min(y) <= 0 or max(y) > 10**10:
        raise ValueError('Unexpected grid or range')
    errors = block_errors(y)
    pref = array('q', [0])*len(y)
    for k, val in enumerate(y):
        if k % W:
            pref[k] = pref[k-1] + val + y[k-1]
    den = 2*N*Q*Q*512*4*A.numerator

    def area(z, t):
        # Primitive at microgrid point z, child index t/512.
        col, x = divmod(z, Q)
        j, r = divmod(t, 512)
        k = j*W+col
        if col == N:
            return (512-r)*pref[k]*Q*Q + (r*pref[k+W]*Q*Q if r else 0)
        # Endpoint hats for partial cell integral, no floating-point division.
        a, b = x*(2*Q-x), x*x
        v = pref[k]*Q*Q + a*y[k]+b*y[k+1]
        if r:
            k += W
            v = (512-r)*v + r*(pref[k]*Q*Q + a*y[k]+b*y[k+1])
            return v
        return 512*v
    lower, upper = S, 0
    base = 0

    for i in range(W):
        minus, plus = errors[i]
        first = endpoints(i, Y)
        second = endpoints(i, Y+F(2,M))
        edges = [((x-X)*N*Q, (z-x)*N*Q) for x,z in zip(first,second)]
        if any(v.denominator != 1 for pair in edges for v in pair):
            raise ArithmeticError('not on the exact grid')
        coeff = [(int(x), int(z)) for x,z in edges]
        for j in range(M+1):
            a,b,e,d = [x+j*z for x,z in coeff]
            if not (0 <= a <= b <= N*Q and 0 <= e <= d <= N*Q):
                raise ValueError('interval')
            v, w = 56*512+i, 128*512-2*i
            total = 2*(area(b,v)-area(a,v))
            if d != e:
                total += area(d,w)-area(e,w)
            t = A.denominator*total*10**6
            denom = den*10**6*y[j*W+i]
            lo = S*(t-minus*den)//denom
            hi = -((-S*(t+plus*den))//denom)
            if not 0 < lo <= hi < S:
                raise ArithmeticError('Invalid ratio')
            if lo < lower:
                lower, min_at = lo, (i,j)
            if hi > upper:
                upper, max_at = hi, (i,j)
            base += 1
    if base != W*(M+1) or not 580509630000000 <= lower <= upper < S:
        raise ArithmeticError('Certificate failed')
    print('nodes', base, 'witness range', min(y), max(y))
    print('lower numerator', lower, 'at', min_at)
    print('upper numerator', upper, 'at', max_at)
    print('common denominator', S, 'gap numerator', upper-lower)
    print('extreme allowances over 10^6', errors[min_at[0]], errors[max_at[0]])
    log_const(lower)
    log_const(upper)


def log_const(num):
    def ln(x):
        z = (x-1)/(x+1)
        if not 0 < z < 1:
            raise ValueError('log domain')
        v = 2*sum(z**k/k for k in range(1, 121, 2))
        return v, v+2*z**121/(121*(1-z*z))
    a, b = ln(F(S,num))
    u, v = ln(F(2))
    den = 10**17
    print('base-2 coefficient for', num, 'between',
          isqrt(int(8*a*den**2/v)), 'and', isqrt(int(8*b*den**2/u))+1, 'over', den)


if __name__ == '__main__':
    check(Path(sys.argv[1]))
