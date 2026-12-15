"""Independent nodal check for Pokulevskii's 091d255a witness. Python 3.11+."""
# SPDX-License-Identifier: Apache-2.0
from array import array
from fractions import Fraction as F
from hashlib import sha256
from itertools import accumulate
from math import lcm
from pathlib import Path
import argparse
import sys

N, M = 32768, 128
A = F(336557, 500000)
K = F(4679, 16384)
R = K + F(1, 256)
LO = F(-3, 8)
SHA = "e71f02c4b5ca851cae7b874908db8380e8381edb8b72bf0f473b2bff0af0d6b2"


def endpoints(s, t):
    # Piecewise affine displacement, written using interpolation at K and R.
    slope = A * (1 / (2*K) - 2)
    v = -F(1711, 10**6)*t
    def end(x):
        return (1723*t + 916*x - 26) / 10**6
    if s <= F(1, 4):
        v += slope*s
    elif s <= K:
        v += (s-K)*(slope+2*A)
    elif s <= R:
        v += end(R)*(s-K)/(R-K)
    else:
        v += end(s)
    offset = v - A/3
    return [N*(x-LO) for x in (
        offset, offset + A*(1+2*min(s, 0)),
        -2*offset - A*min(1, 4*max(s, 0)), -2*offset)]


def verify(path):
    blob = path.read_bytes()
    if sha256(blob).hexdigest() != SHA:
        raise ValueError("Expected the witness at 091d255a")
    w = array("q", blob)
    if sys.byteorder != "little":
        w.byteswap()
    if w.itemsize != 8 or len(w) != (N+1)*(M+1) or min(w) <= 0:
        raise ValueError("Invalid grid")
    rows = [w[j*(N+1):(j+1)*(N+1)] for j in range(M+1)]
    ls = N*max(abs(x-y) for row in rows for x, y in zip(row, row[1:]))
    lt = (M//2)*max(abs(x-y) for p, q in zip(rows, rows[1:]) for x, y in zip(p, q))
    # On each s-strip take the exact rational curvature budget before rounding.
    strips = [LO, F(0), F(1,4), K, R, F(5,8)]
    budgets = []
    for l, r in zip(strips, strips[1:]):
        cs = ct = F(0)
        for t in (F(-5,4), F(3,4)):
            a,b,e,d = [(y-x)/(N*(r-l)) for x,y in zip(endpoints(l,t),endpoints(r,t))]
            cs = max(cs, ls*((a*a+b*b)/(2*A)+(e*e+d*d)/(4*A)) +
                     lt*(abs(a)+abs(b)+abs(e)+abs(d))/A)
        for s in (l, r):
            a,b,e,d = [(y-x)/(2*N) for x,y in zip(endpoints(s,F(-5,4)),endpoints(s,F(3,4)))]
            ct = max(ct, ls*((a*a+b*b)/(2*A)+(e*e+d*d)/(4*A)))
        budgets.append((l,r,cs/(8*N*N)+ct/(2*M*M)))
    print("strip budgets", [str(b[2]) for b in budgets])
    prefix = [array("q", accumulate(row)) for row in rows]

    def twice_integral(j, u):
        # Twice the integral from grid point zero to u / den in grid units,
        # multiplied by den^2. Reconstruct via cumulative vertex sums.
        i, r = divmod(u, den)
        if not 0 <= u <= den*N:
            raise ValueError("Endpoint outside grid")
        row = rows[j]
        a = row[i]
        total = (2*prefix[j][i] - row[0] - a)*den*den
        return total if not r else total + r*((2*den-r)*a + r*row[i+1])

    def segment(q, x, y):
        if x > y:
            raise ValueError("Reversed endpoints")
        if x == y:
            return 0
        j, t = divmod(q, 512)
        v = (512-t)*(twice_integral(j, y)-twice_integral(j, x))
        if t:
            v += t*(twice_integral(j+1, y)-twice_integral(j+1, x))
        return v

    worst, point = None, None
    count = 0
    for i in range(N+1):
        s = LO + F(i, N)
        err = max(b for l,r,b in budgets if l <= s <= r)
        left = endpoints(s, F(-5, 4))
        right = endpoints(s, F(3, 4))
        den = M*lcm(*(v.denominator for v in left+right))
        lo = [int(v*den) for v in left]
        shift = [int((v-u)*(den//M)) for u, v in zip(left, right)]
        if any((v-u)*den != step*M for u,v,step in zip(left,right,shift)):
            raise ArithmeticError("Nonintegral grid shift")
        divisor = 2*N*den**2*512*4*A.numerator
        for j, row in enumerate(rows):
            x, y, z, h = (a+j*b for a, b in zip(lo, shift))
            # Scale the two real integrals by 1/(2A) and 1/(4A) exactly.
            val = 2*segment(56*512+i, x, y) + segment(128*512-2*i, z, h)
            num = val*A.denominator*err.denominator - err.numerator*divisor
            base = divisor*err.denominator*row[i]
            if num*10**8 < 58050963*base:
                raise ArithmeticError((i, j, num))
            if worst is None or num*worst.denominator < worst.numerator*base:
                worst, point = F(num, base), (i, j)
            count += 1
    print("nodes", count, "Ls", ls, "Lt", lt)
    print("minimum exact ratio", worst, "at", point)
    print("growth floor at 15 places", (worst*10**15).__floor__())

    def logs(x):
        z = (x-1)/(x+1)
        if not 0 < z < 1:
            raise ValueError("Logarithm outside range")
        lo = 2*sum(z**(2*i+1)/(2*i+1) for i in range(20))
        return lo, lo + 2*z**41/(41*(1-z*z))
    from math import isqrt
    upper = 8*logs(1/worst)[1]/logs(F(2))[0]
    digit = isqrt((upper*10**24).__floor__()) + 1
    if not upper < F(digit,10**12)**2:
        raise ArithmeticError("Strict comparison failed")
    print("base-two coefficient below", digit, "/ 10^12")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witness", type=Path)
    verify(parser.parse_args().witness)
