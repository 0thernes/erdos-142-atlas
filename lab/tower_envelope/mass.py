"""Compute exact nodal residual enclosures from an independently pinned witness."""
from array import array
from fractions import Fraction as F
from itertools import accumulate
from math import lcm
from pathlib import Path
import sys

from check import (N, M, COUNT, STRIDE, S0, T0, T1, a, endpoints, read_witness,
                   corner_bounds, local_errors, require)

REF = F(58050965, 10**8)
UNIT = 10**5


def coordinates(i):
    s = S0 + F(i, N)
    left = [(x-S0)*N for x in endpoints(s, T0)]
    delta = [((x-S0)*N-y)/M for x, y in zip(endpoints(s, T1), left)]
    scale = lcm(*(x.denominator for x in left+delta))
    return scale, [int(x*scale) for x in left], [int(x*scale) for x in delta]


def scan(w):
    """Return bounds for T f - REF f at each s column, scaled by UNIT."""
    total = array("Q", accumulate(w))

    def at(z, row):
        i, r = divmod(z, scale)
        k = row + i
        v = w[k]
        # Twice the interpolated integral in grid steps, times scale^2.
        p = (2*total[k]-v)*sq
        return p + r*(2*v*scale + (w[k+1]-v)*r) if r else p

    def span(low, high, row, rem):
        num = (512-rem)*(at(high,row)-at(low,row))
        if rem:
            row += STRIDE
            num += rem*(at(high,row)-at(low,row))
        return num

    for i in range(N+1):
        scale, coords, steps = coordinates(i)
        sq = scale**2
        lo, hi = divmod(56*512+i, 512), divmod(128*512-2*i, 512)
        denom = 512*2*N*sq*4*a.numerator
        mul = a.denominator*REF.denominator
        sub = denom*REF.numerator
        den = denom*REF.denominator
        A, B, E, D = coords
        dA, dB, dE, dD = steps
        lower = upper = smallest = largest = None
        for j in range(M+1):
            require(0 <= A <= B <= N*scale and 0 <= E <= D <= N*scale, "domain")
            v = w[j*STRIDE+i]
            num = 2*span(A,B,lo[0]*STRIDE,lo[1])
            if E != D:
                num += span(E,D,hi[0]*STRIDE,hi[1])
            diff = num*mul-v*sub
            if lower is None or diff < lower:
                lower = diff
            if upper is None or diff > upper:
                upper = diff
            if smallest is None or v < smallest:
                smallest = v
            if largest is None or v > largest:
                largest = v
            A, B, E, D = A+dA, B+dB, E+dE, D+dD
        yield (lower*UNIT//den, -((-upper*UNIT)//den), smallest, largest)


if __name__ == "__main__":
    w = read_witness(Path(sys.argv[1]))
    for i, data in enumerate(scan(w)):
        print(i, *data, flush=i%1024==0)
