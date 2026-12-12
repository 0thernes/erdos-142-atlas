"""Integer replay of the 091d255 certificate of 555tery. Run after witness.cpp."""
from array import array
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from sys import byteorder

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
N, M, Q = 32768, 128, 1 << 22
W = N+1
H = N*Q
pinned = "e71f02c4b5ca851cae7b874908db8380e8381edb8b72bf0f473b2bff0af0d6b2"


def steps(i):
    # Represent the four endpoints in units 1/(3*4679*10^6*N^2),
    # each as intercept and slope in y = j-80. No floating point.
    x = i - 12288
    a = 673114*4679*N
    u = 4679*N
    den = 3*10**6*u*N
    if x <= 8192:
        v, w = -1166*673114*N*x, -1711*512*u
    elif x <= 9358:
        v, w = 8192*673114*N*(x-9358), -1711*512*u
    elif x <= 9486:
        z = 256*(x-9358)*4679
        v, w = z*(916*9486-26*N), 512*(-1711*u + 1723*z)
    else:
        v, w = (916*x-26*N)*u, 12*512*u
    A = 3*v-a*N
    B = A+6*a*(N//2+min(x,0))
    D = -2*A
    E = D-12*a*min(max(x,0),8192)
    shift = 3*den//8
    return tuple((t+shift)*H for t in (A,B,E,D)) + (3*w*H,den)


def check():
    raw = Path("witness.bin").read_bytes()
    assert sha256(raw).hexdigest() == pinned
    print("witness SHA-256", pinned, flush=True)
    f = array("Q",raw)
    if byteorder != "little":
        f.byteswap()
    assert len(f) == W*(M+1) and min(f)>0 and max(f)<=10**10
    area = array("Q",[0])*len(f)
    dx = dy = 0
    for j in range(M+1):
        for ix in range(j*W,j*W+W):
            if ix%W:
                dx = max(dx,abs(f[ix]-f[ix-1]))
                area[ix] = area[ix-1]+f[ix-1]+f[ix]
            if j:
                dy = max(dy,abs(f[ix]-f[ix-W]))
    ls,lt = N*dx, M//2*dy
    err = -(-(7*ls+11*lt)//(8*N*N)) - (-(14*4*ls)//(10**6*8*M*M))
    print("min max Ls Lt allowance",min(f),max(f),ls,lt,err,flush=True)

    def primitive(t,x):
        i,r = divmod(x,Q)
        index = W*t+i
        return area[index]*Q*Q+(r*((2*Q-r)*f[index]+r*f[index+1]) if r else 0)

    def integral(left,right,child,divisor):
        if left >= right:
            return 0
        j,r = divmod(child,512)
        u = (512-r)*(primitive(j,right)-primitive(j,left))
        if r:
            u += r*(primitive(j+1,right)-primitive(j+1,left))
        return (u*500000)//(2*N*Q*Q*512*336557*divisor)

    worst = (10**30,0,0)
    nodes = 0
    for i in range(W):
        A,B,E,D,w,den = steps(i)
        for j in range(M+1):
            z = w*(j-80)
            assert 0 <= A+z <= B+z <= H*den
            assert 0 <= E-2*z <= D-2*z <= H*den
            low = integral(-((-A-z)//den),(B+z)//den,56*512+i,2)
            high = integral(-((2*z-E)//den),(D-2*z)//den,128*512-2*i,4)
            margin = low+high-err+((-58050963*f[j*W+i])//10**8)
            assert margin >= 0, (i,j,margin)
            worst = min(worst,(margin,i,j))
            nodes += 1
    print("nodes",nodes,"minimum margin and first (i,j)",worst)
    assert nodes == 4227201 and worst[0] == 4


def logs(x):
    y = (x-1)/(x+1)
    lo = sum(2*y**j/j for j in range(1,101,2))
    return lo, lo+2*y**101/(101*(1-y*y))


if __name__ == "__main__":
    L,U = logs(F(10**8,58050963))
    l,u = logs(F(2))
    assert F("2.5053671905")**2*u < 8*L and 8*U < F("2.5053671906")**2*l
    print("PASS 2.5053671905 < coefficient < 2.5053671906")
    check()
    print("PASS")
