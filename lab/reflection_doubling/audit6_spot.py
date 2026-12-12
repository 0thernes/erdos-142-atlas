"""Spot-check the reported minimum at (4,123) by direct trapezoids."""
from fractions import Fraction as F
from pathlib import Path
from struct import unpack_from
from sys import argv

buf = Path(argv[1]).read_bytes()
n = 32768
s = F(-3,8)+F(4,n)
t = F(-5,4)+F(123,64)
a = F(336557,500000)
k = F(4679,16384)
g = a*(1/(2*k)-2)
v = g*s-F(1711,10**6)*t
lo = v-a/3
hi = lo+2*a*(F(1,2)+s)
# The second branch has length zero as s is negative.
def get(i, j):
    return unpack_from("<q", buf, (j*(n+1)+i)*8)[0]
def node(i):
    j, offset = divmod((s+F(5,4))*64, 1)
    return (1-offset)*get(i,j)+offset*get(i,j+1)
def y(x):
    i, offset = divmod((x+F(3,8))*n, 1)
    return (1-offset)*node(i)+offset*node(i+1)
pts = [lo] + [x for i in range(n+1) if lo < (x := F(i,n)-F(3,8)) < hi] + [hi]
vals = list(map(y,pts))
integral = sum((b-a0)*(u+w)/2 for a0,b,u,w in zip(pts,pts[1:],vals,vals[1:]))
gap = integral/(2*a)-20-F(58050963,10**8)*get(4,123)
print("direct trapezoids",len(pts)-1,"gap",gap)
if gap != F(2422863091350692163427999,464313498377420800000000):
    raise ValueError("mismatch")
