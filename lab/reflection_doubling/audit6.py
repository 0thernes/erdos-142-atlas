"""Exact nodal audit of 555tery's two-state certificate, Atlas issue 6.

Usage: python audit6.py path/to/new_witness.bin   (Python 3.10+)
Spec: 555tery/quandle-orbit-series @ 091d255a21a654eb91e83e3b72af43c7ea3cafca
      behrend-constant-2505367/PROOF.md
Uses the witness alone. Every integration endpoint is an exact rational.
This checks the finite inequalities, not the analytic transfer theorem.
"""
import hashlib
import sys
from array import array
from fractions import Fraction as F
from math import lcm
from pathlib import Path

N, M = 32768, 128
L, U = F(-3, 8), F(5, 8)
T, V = F(-5, 4), F(3, 4)
A, K = F(336557, 500000), F(4679, 16384)
R = K + F(1, 256)
G = A * (1 / (2 * K) - 2)
E, H, C, D = (F(x, 10**6) for x in (-1711, 1723, 916, -26))
CUTS = [L, F(0), F(1, 4), K, R, U]
SHA = "e71f02c4b5ca851cae7b874908db8380e8381edb8b72bf0f473b2bff0af0d6b2"


def require(test, why):
    if not test:
        raise ValueError(why)


def corners(s, t):
    # A clipped ramp plus the last affine piece blended over [K,R].
    ramp = min(max(s - F(1, 4), 0), K - F(1, 4))
    v = G * min(s, K) + 2*A*ramp + E*t
    v += max(0, min(1, (s-K)/(R-K))) * (H*t + C*max(s, R) + D)
    p = (v - G*s - E*t)/(2*A)
    x = v - A/3
    y = x + A*(1 + 2*min(s, 0))
    z = -2*x
    w = z - A*max(0, min(4*s, 1))
    require(0 <= p <= max(0, s-F(1,4)) and p < F(1,4), "displacement")
    require(L <= x <= y <= U and L <= w <= z <= U, "integration domain")
    require(T <= s <= V and T <= -2*s <= V, "child domain")
    return x, y, w, z


def mesh():
    # Endpoints are bilinear on each strip. Use one common integer
    # denominator for the grid-index coordinates of all endpoints.
    pts = {s: [corners(s, t) for t in (T, V)] for s in CUTS}
    index = [(s-L)*N for s in CUTS]
    require(all(i.denominator == 1 for i in index), "unaligned break")
    require(N % M == 0 and N % 8 == 0, "unaligned child interpolation")
    widths = [int(j-i) for i, j in zip(index, index[1:])]
    base = lcm(*[((x-L)*N).denominator for pair in pts.values()
                  for row in pair for x in row])
    den = base*M*lcm(*widths)
    mesh_rows = []
    for s, u, width in zip(CUTS, CUTS[1:], widths):
        for left, right in zip(pts[s], pts[u]):
            a, b, c, d = [(y-x)/(u-s) for x, y in zip(left, right)]
            require(2*(a*a+b*b) + c*c + d*d <= 28*A, "s curvature")
            require(abs(a)+abs(b)+abs(c)+abs(d) <= 11*A, "mixed term")
        for end in (s, u):
            a, b, c, d = [(y-x)/(V-T) for x, y in zip(*pts[end])]
            require(2*(a*a+b*b) + c*c + d*d <= 4*A*F(14,10**6), "t curvature")
        factor = den // (base * width * M)
        for i in range(width + int(u == U)):
            def edge(row):
                return [(width-i)*int((x-L)*N*base) + i*int((y-L)*N*base)
                        for x, y in zip(pts[s][row], pts[u][row])]
            mesh_rows.append([(x*M*factor, (y-x)*factor)
                              for x, y in zip(edge(0), edge(1))])
    require(len(mesh_rows) == N+1, "missing nodes")
    return den, mesh_rows


def audit(path):
    raw = Path(path).read_bytes()
    require(hashlib.sha256(raw).hexdigest() == SHA, "unexpected witness SHA-256")
    f = array("q", raw)
    if sys.byteorder == "big":
        f.byteswap()
    del raw
    require(len(f) == (N+1)*(M+1) and 0 < min(f) <= max(f) <= 10**10, "witness")
    print("SHA-256", SHA, flush=True)
    den, mesh_rows = mesh()
    prefix = array("q", [0]) * len(f)  # at most 2*N*10**10 < 2**63
    ls = lt = 0
    for j in range(M+1):
        start = j*(N+1)
        if j:
            lt = max(lt, max(abs(f[k]-f[k-N-1]) for k in range(start, start+N+1)))
        for k in range(start+1, start+N+1):
            prefix[k] = prefix[k-1] + f[k-1] + f[k]
            ls = max(ls, abs(f[k]-f[k-1]))
    ls, lt = ls*N, lt*(M//2)
    err = -(-(7*ls+11*lt)//(8*N*N)) - (-(14*ls*4)//(10**6*8*M*M))
    print("Ls", ls, "Lt", lt, "chord allowance", err, "den", den, flush=True)

    def primitive(k, r):
        # Exact integral times 2*N*den^2, from the left of row to
        # fraction r/den of the cell starting at flat index k.
        v = prefix[k]*den*den
        if r:
            v += r*((2*den-r)*f[k]+r*f[k+1])
        return v

    stride = N+1
    scale = 2*N//M

    def area(lo, hi, t):
        # Child row t/scale. Result is scaled by 2*N*den^2*scale.
        if hi == lo:
            return 0
        row, h = divmod(t, scale)
        a, r = divmod(lo, den)
        b, q = divmod(hi, den)
        a += row*stride
        b += row*stride
        val = (scale-h)*(primitive(b, q)-primitive(a, r))
        if h:
            val += h*(primitive(b+stride, q)-primitive(a+stride, r))
        return val

    common = 2*N*den**2*scale*4*A.numerator
    worst = None
    failed = stronger = 0
    for i, ((x, dx), (y, dy), (w, dw), (z, dz)) in enumerate(mesh_rows):
        # tchild = (s-T)*M/2 or (-2s-T)*M/2, in units 1/scale.
        t0, t1 = i + 7*N//8, 2*N - 2*i
        for j in range(M+1):
            val = A.denominator*(2*area(x, y, t0) + area(w, z, t1))
            target = f[j*stride+i]*common
            gap = (val-err*common)*10**8 - 58050963*target
            if worst is None or gap < worst:
                worst, at = gap, (i, j)
            failed += gap < 0
            stronger += gap < target
            x, y, w, z = x+dx, y+dy, w+dw, z+dz
        if (i+1) % 4096 == 0:
            print((i+1)*(M+1), "nodes checked", flush=True)
    print("nodes", len(f), "failed", failed, "minimum at (i,j)", at)
    print("minimum Tf - allowance - lambda*f =", F(worst, common*10**8))
    print("negative control with lambda = 58050964/10^8, failed", stronger)
    require(failed == 0 and stronger > 0, "audit or negative control failed")


if __name__ == "__main__":
    audit(sys.argv[1])
