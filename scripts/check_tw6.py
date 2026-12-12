"""Check the TW6B5 nodal inequality independently with exact integration.

Supply new_witness.bin from 555tery's pinned package. No rows.txt, C++ code,
microgrid or third-party libraries are used. This checks a finite certificate.
It does not verify the geometry or the transfer to progression-free integers.
"""
import argparse
from array import array
from fractions import Fraction as F
from hashlib import sha256
from math import lcm
from pathlib import Path
import sys

N, M = 32768, 128
COUNT = (N + 1) * (M + 1)
RATE = F(58050963, 10**8)
A = F(336557, 500000)
K = F(4679, 16384)
R = K + F(1, 256)
BREAKS = (-F(3, 8), F(0), F(1, 4), K, R, F(5, 8))
HASH = "e71f02c4b5ca851cae7b874908db8380e8381edb8b72bf0f473b2bff0af0d6b2"


def endpoints(s, t):
    # Compute the displacement from its values on the two sides of the ramp.
    g = A * (1 / (2 * K) - 2)
    v0 = g * s - F(1711, 10**6) * t
    v1 = v0 + 2 * A * (s - F(1, 4))
    last = (12 * t + 916 * s - 26) / 10**6
    if s <= F(1, 4):
        v = v0
    elif s <= K:
        v = v1
    elif s < R:
        v = ((R - s) * (-1711 * t) / 10**6 +
             (s - K) * (12 * t + 916 * R - 26) / 10**6) / (R - K)
    else:
        v = last
    p = (v - v0) / (2 * A)
    if not (0 <= p <= max(0, s - F(1, 4)) and p < F(1, 4)):
        raise ValueError("displacement")
    left = v - A / 3
    right = -2 * left
    width = max(0, min(s, F(1, 4)))
    values = (left, left + A * (1 + 2 * min(0, s)), right - 4 * A * width, right)
    if not all(BREAKS[0] <= z <= BREAKS[-1] for z in values):
        raise ValueError("state domain")
    return values


def curvature():
    cs = ct = ctt = F(0)
    for l, r in zip(BREAKS, BREAKS[1:]):
        for t in (-F(5, 4), F(3, 4)):
            a, b, c, d = [(y-x)/(r-l) for x, y in zip(endpoints(l, t), endpoints(r, t))]
            cs = max(cs, (2*a*a+2*b*b+c*c+d*d)/(4*A))
            ct = max(ct, (abs(a)+abs(b)+abs(c)+abs(d))/A)
        for s in (l, r):
            a, b, c, d = [(y-x)/2 for x,y in zip(endpoints(s, -F(5,4)), endpoints(s, F(3,4)))]
            ctt = max(ctt, (2*a*a+2*b*b+c*c+d*d)/(4*A))
    if cs > 7 or ct > 11 or ctt > F(14, 10**6):
        raise ValueError("derivative bounds")


def load_file(path):
    raw = path.read_bytes()
    if len(raw) != 8*COUNT or sha256(raw).hexdigest() != HASH:
        raise ValueError("witness length or digest")
    values = array('q')
    values.frombytes(raw)
    if sys.byteorder != "little":
        values.byteswap()
    if min(values) < 1 or max(values) > 10**10:
        raise ValueError("witness range")
    return values


def prefixes(values):
    prefix = array("q", [0]) * COUNT
    ls = lt = 0
    for i, y in enumerate(values):
        if i % (N+1):
            prefix[i] = prefix[i-1] + values[i-1] + y
            ls = max(ls, abs(y-values[i-1])*N)
        if i > N:
            lt = max(lt, abs(y-values[i-N-1])*(M//2))
    return prefix, ls, lt


def check(path):
    curvature()
    values = load_file(path)
    prefix, ls, lt = prefixes(values)
    allowance = -(-(7*ls+11*lt)//(8*N*N)) - (-(56*ls)//(8*10**6*M*M))
    worst = None
    exact = None
    for i in range(N+1):
        s = BREAKS[0] + F(i, N)
        bottom = endpoints(s, -F(5, 4))
        top = endpoints(s, F(3, 4))
        # All four limits are affine in the parent t for fixed s.
        base = [(x-BREAKS[0])*N for x in bottom]
        step = [(y-x)*N/M for x, y in zip(bottom, top)]
        den = lcm(*(x.denominator for x in base + step))
        start = [int(x*den) for x in base]
        delta = [int(x*den) for x in step]
        sq = den*den

        def primitive(x, row):
            cell, rem = divmod(x, den)
            loc = row*(N+1)+cell
            total = prefix[loc]*sq
            if rem:
                total += rem*((2*den-rem)*values[loc]+rem*values[loc+1])
            return total

        def integral(x, y, child):
            row, w = divmod(child, 512)
            score = (512-w)*(primitive(y,row)-primitive(x,row))
            if w:
                score += w*(primitive(y,row+1)-primitive(x,row+1))
            return score

        # Integrate at exact endpoints. Use one common denominator for the
        # sum of both integrals and round down only after combining them.
        divisor = 2*N*sq*512*4*A.numerator
        for j in range(M+1):
            a, b, c, d = (x+j*y for x, y in zip(start, delta))
            score = 2*integral(a, b, 56*512+i) + integral(c, d, 128*512-2*i)
            total = score*A.denominator//divisor
            need = -(-values[j*(N+1)+i]*RATE.numerator//RATE.denominator)
            gap = total - allowance - need
            if gap < 0:
                raise ValueError((i, j, gap))
            if worst is None or gap < worst[0]:
                worst = (gap, i, j)
            if exact is None or gap <= exact[0]:
                # gap is a certified integer lower bound for the true slack.
                slack = F(score*A.denominator, divisor) - RATE*values[j*(N+1)+i] - allowance
                if exact is None or slack < exact[0]:
                    exact = (slack, i, j)
    print("nodes", COUNT, "Ls", ls, "Lt", lt, "allowance", allowance)
    print("minimum integer slack and location (i,j)", worst)
    print("minimum rational slack", str(exact[0]), "at", exact[1:])
    if exact != (F(2422863091350692163427999, 464313498377420800000000), 4, 123):
        raise ValueError("different exact minimum from lab/behrend_issue6_exact")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witness", type=Path)
    check(parser.parse_args().witness)
