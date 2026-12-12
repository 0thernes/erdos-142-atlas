"""Independent exact-node audit of the 555tery step reported in Atlas issue 6.

Usage: python -B independent.py /path/to/new_witness.bin
Uses the pinned witness bytes only. No endpoint table or third-party checker.
"""
import argparse
import hashlib
import sys
from array import array
from fractions import Fraction as Q
from math import lcm
from pathlib import Path

DIGEST = "e71f02c4b5ca851cae7b874908db8380e8381edb8b72bf0f473b2bff0af0d6b2"
n, m = 32768, 128
stride = n + 1
a, k = Q(336557, 500000), Q(4679, 16384)
g = a * (1 / (2 * k) - 2)
e, h, c, d = [Q(j, 10**6) for j in (-1711, 1723, 916, -26)]
r = k + Q(1, 256)
s0, t0 = Q(-3, 8), Q(-5, 4)
ratio = Q(58050963, 10**8)


def offset(s, t):
    if s <= Q(1, 4):
        return g*s + e*t
    if s <= k:
        return e*t - a*(k-s)/(2*k)
    if s <= r:
        return e*t + (s-k)/(r-k) * (h*t + c*r + d)
    return (e+h)*t + c*s + d


def state(s, t):
    v = offset(s, t)
    x = v - a/3
    y = -2*x
    return x, x+a*(1+2*min(s, 0)), y-a*min(max(4*s, 0), 1), y


def bounds():
    cuts = (s0, 0, Q(1, 4), k, r, s0+1)
    assert all(((s-s0)*n).denominator == 1 for s in cuts)
    cs = ct = ctt = Q(0)
    for left, right in zip(cuts, cuts[1:]):
        for t in (t0, t0+2):
            u, v, w, z = [(b-a0)/(right-left) for a0, b in
                          zip(state(left, t), state(right, t))]
            cs = max(cs, (2*u*u+2*v*v+w*w+z*z)/(4*a))
            ct = max(ct, sum(map(abs, (u,v,w,z)))/a)
        for s in (left, right):
            for t in (t0, t0+2):
                x, y, z, w = state(s, t)
                assert s0 <= x <= y <= s0+1 and s0 <= z <= w <= s0+1
                p = (offset(s,t)-g*s-e*t)/(2*a)
                assert 0 <= p <= max(0, s-Q(1,4)) and p < Q(1,4)
            u, v, w, z = [(b-a0)/2 for a0, b in zip(state(s,t0), state(s,t0+2))]
            ctt = max(ctt, (2*u*u+2*v*v+w*w+z*z)/(4*a))
    assert cs <= 7 and ct <= 11 and ctt <= Q(14,10**6)
    return cs, ct, ctt


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("witness", type=Path)
    raw = cli.parse_args().witness.read_bytes()
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    assert hashlib.sha256(raw).hexdigest() == DIGEST
    F = array("q")
    F.frombytes(raw)
    if sys.byteorder != "little":
        F.byteswap()
    assert len(F) == stride*(m+1) and 0 < min(F) <= max(F) <= 10**10
    print("SHA256", DIGEST)
    print("Corner curvature bounds", *bounds())
    # P is twice the integral in grid units, accumulated across each row.
    P = array("q", [0])*len(F)
    ls = lt = 0
    for j in range(m+1):
        row = j*stride
        for i in range(row, row+stride):
            if i > row:
                P[i] = P[i-1]+F[i]+F[i-1]
                ls = max(ls, n*abs(F[i]-F[i-1]))
            if j:
                lt = max(lt, (m//2)*abs(F[i]-F[i-stride]))
    err = (7*ls+11*lt+8*n*n-1)//(8*n*n)+(56*ls+8*10**6*m*m-1)//(8*10**6*m*m)
    print("Lipschitz", ls, lt, "allowance", err, flush=True)

    def integral_at(x, den, row):
        cell, rem = divmod(x, den)
        assert 0 <= x <= n*den
        j = row*stride + cell
        value = P[j]*den*den
        if rem:
            # Twice the trapezoid over the partial cell, in units 1/den^2.
            value += rem*((2*den-rem)*F[j]+rem*F[j+1])
        return value

    def section(u, v, den, child):
        row, rem = divmod(child, 512)
        assert 0 <= child <= m*512
        value = (512-rem)*(integral_at(v,den,row)-integral_at(u,den,row))
        if rem:
            value += rem*(integral_at(v,den,row+1)-integral_at(u,den,row+1))
        return value

    margin = None
    worst = None
    lower, upper = Q(1), Q(0)
    low_at = high_at = None
    for i in range(stride):
        s = s0+Q(i, n)
        t1, t2 = [int((y-t0)*64*512) for y in (s,-2*s)]
        assert t1 == 56*512+i and t2 == 128*512-2*i
        # Affine in the parent t over the full range. Compute the whole
        # column from its two extreme rows using a common exact denominator.
        top = [(y-s0)*n for y in state(s,t0)]
        delta = [((y-s0)*n-x)/m for x,y in zip(top,state(s,t0+2))]
        den = lcm(*(x.denominator for x in top+delta))
        u,v,w,z = [int(x*den) for x in top]
        du,dv,dw,dz = [int(x*den) for x in delta]
        scale = 8*n*den*den*512*a.numerator
        for j in range(m+1):
            num = (2*section(u,v,den,t1)+section(w,z,den,t2))*a.denominator
            diff = num*ratio.denominator - scale*(err*ratio.denominator +
                                                  F[j*stride+i]*ratio.numerator)
            assert diff >= 0, (i,j,diff)
            if margin is None or diff*margin.denominator < margin.numerator*scale*ratio.denominator:
                margin, worst = Q(diff,scale*ratio.denominator), (i,j)
            div = scale*F[j*stride+i]
            if (num-err*scale)*lower.denominator < lower.numerator*div:
                lower, low_at = Q(num-err*scale,div), (i,j)
            if (num+err*scale)*upper.denominator > upper.numerator*div:
                upper, high_at = Q(num+err*scale,div), (i,j)
            u,v,w,z = u+du,v+dv,w+dw,z+dz
    print("Checked", stride*(m+1), "exact rational nodes")
    print("Minimum corrected nodal margin", margin, "at", worst)
    print("Lower ratio", lower, "at", low_at)
    print("Upper ratio", upper, "at", high_at)
    scale10 = 10**12
    assert lower >= Q(580509634454,scale10)
    assert upper <= Q(580509669844,scale10)
    print("Outward enclosure in trillionths", int(lower*scale10), -((-upper*scale10)//1))
    print("PASS finite bilinear certificate. Geometry and transfer require separate proofs.")


if __name__ == "__main__":
    main()
