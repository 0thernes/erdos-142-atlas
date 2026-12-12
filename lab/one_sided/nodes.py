"""Evaluate the exact bilinear operator at all nodes of the pinned witness.

See the parameter specification in 555tery/quandle-orbit-series,
091d255a21a654eb91e83e3b72af43c7ea3cafca/behrend-constant-2505367.
Python 3.9+, no third-party dependencies. No endpoint rounding or floats.
"""
import hashlib
import sys
from array import array
from fractions import Fraction as F
from math import lcm
from pathlib import Path

SHA = 'e71f02c4b5ca851cae7b874908db8380e8381edb8b72bf0f473b2bff0af0d6b2'
N, M = 32768, 128
W = N+1
a, k = F(336557,500000), F(4679,16384)
g, e, h = a*(1/(2*k)-2), F(-1711,10**6), F(1723,10**6)
r, c, d = k + F(1,256), F(916,10**6), F(-26,10**6)
left, bottom = F(-3,8), F(-5,4)
cuts = [left, F(0), F(1,4), k, r, left+1]


def endpoints(s,t):
    # Evaluate only the 12 corners. At k, both formulas give e*t.
    assert s in cuts and t in (bottom,bottom+2)
    if s <= F(1,4):
        v = g*s + e*t
    elif s == k:
        v = e*t
    else:
        v = (h+e)*t + c*s + d
    x = v-a/3
    y = -2*x
    return tuple((z-left)*N for z in
                 (x, x+a*(1+2*min(s,0)), y-4*a*max(0,min(s,F(1,4))), y))


def strips():
    """Derive (constant, i, j, ij) coefficients in local grid coordinates."""
    tables = []
    scale = 1
    for l,u in zip(cuts,cuts[1:]):
        start, stop = (l-left)*N, (u-left)*N
        assert start.denominator == stop.denominator == 1
        width = stop-start
        terms = []
        for ll,lr,ul,ur in zip(*(endpoints(s,t)
                                 for t in (bottom,bottom+2) for s in (l,u))):
            col = (ll, (lr-ll)/width, (ul-ll)/M, (ur-ul-lr+ll)/(width*M))
            scale = lcm(scale, *(z.denominator for z in col))
            terms.append(col)
        tables.append((int(start),int(stop),terms))
    return scale, [(lo,hi,[tuple(int(z*scale) for z in col) for col in cols])
                   for lo,hi,cols in tables]


def read_grid(path):
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != SHA:
        raise ValueError('wrong witness SHA-256')
    f = array('Q',raw)
    if sys.byteorder == 'big':
        f.byteswap()
    assert len(f) == W*(M+1) and 0 < min(f) and max(f) <= 10**10
    # P is twice the integral in grid units on each horizontal grid line.
    # All prefix sums fit unsigned 64 bits, since 2*N*10^10 < 2^64.
    p = array('Q',[0])*len(f)
    ds = dt = 0
    for j in range(M+1):
        total = 0
        for q in range(j*W,(j+1)*W):
            if q != j*W:
                total += f[q]+f[q-1]
                ds = max(ds,abs(f[q]-f[q-1]))
            if j:
                dt = max(dt,abs(f[q]-f[q-W]))
            p[q] = total
    print('nodes',len(f),'min',min(f),'max',max(f),'Ls',ds*N,'Lt',dt*(M//2),flush=True)
    return f,p


def main(path, allowance):
    if not __debug__:
        raise RuntimeError('run without -O')
    if allowance < 0:
        raise ValueError('allowance must be nonnegative')
    f,p = read_grid(path)
    b, tables = strips()
    # P(x) in units of 1/(2*N*b^2), where x is in grid units times b.
    b2 = b*b
    def primitive(x, row, w):
        i,z = divmod(x,b)
        q = row+i
        # Interpolate the prefix and two samples vertically in units of 1/512.
        v = 512-w
        base = (v*p[q]+w*p[q+W])*b2
        if z == 0:
            return base
        return base+z*((2*b-z)*(v*f[q]+w*f[q+W])+z*(v*f[q+1]+w*f[q+1+W]))

    # Tf has denominator den, from primitive scaling, child interpolation, 4a.
    den = 2*N*b2*512*4*a.numerator
    shift = allowance.numerator*den
    outden = den*allowance.denominator
    best = None
    count = 0
    for lo,hi,cols in tables:
        local = None
        for i in range(lo, hi+int(hi==N)):
            abcd = [(v+di*(i-lo),dj+dij*(i-lo)) for v,di,dj,dij in cols]
            (x,dx),(y,dy),(z,dz),(t,dt) = abcd
            # J-index of s or -2s, scaled by 512. At +3/4 take the last cell.
            s512 = i-3*N//8
            js, jt = 80*512+s512, 80*512-2*s512
            u,v = min(M-1,js//512), min(M-1,jt//512)
            h1,h2 = js-512*u,jt-512*v
            assert 0 <= u < M and 0 <= v < M and 0 <= h1 <= 512 and 0 <= h2 <= 512
            for j in range(M+1):
                assert 0 <= x <= y <= N*b and 0 <= z <= t <= N*b
                low = primitive(y,u*W,h1)-primitive(x,u*W,h1)
                high = primitive(t,v*W,h2)-primitive(z,v*W,h2) if z != t else 0
                num = (2*low+high)*a.denominator
                val = f[j*W+i]
                adjusted = num*allowance.denominator-shift
                if local is None or adjusted*local[1] < local[0]*val:
                    local = adjusted,val,i,j,num
                x,y,z,t = x+dx,y+dy,z+dz,t+dt
                count += 1
        assert local is not None
        if best is None or local[0]*best[1] < best[0]*local[1]:
            best = local
        print('strip',lo,'through',min(hi-1+int(hi==N),N),'argmin',local[2:4],
              'floor(10^16 ratio)',10**16*local[0]//(outden*local[1]),flush=True)
    assert count == (M+1)*W and best is not None
    adj,val,i,j,num = best
    ratio = F(adj,outden*val)
    if allowance == 2:
        expected = F(21126102518946441709969147735519403,
                     36392336502610193142178119680000000)
        if (i,j,val,ratio) != (17,104,1177566160,expected):
            raise ArithmeticError('unexpected minimum or minimizing node')
    print('checked',count,'allowance',allowance,'i',i,'j',j,'f',val,'Tf',F(num,den))
    print('minimum',ratio,'floor(10^16 ratio)',10**16*ratio//1)
    return ratio


if __name__ == '__main__':
    if not 2 <= len(sys.argv) <= 3:
        raise SystemExit('usage: python nodes.py new_witness.bin [allowance]')
    main(Path(sys.argv[1]),F(sys.argv[2]) if len(sys.argv)==3 else F(2))
