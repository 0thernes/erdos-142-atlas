"""Exact replay for the fixed-rank projection note. Run python -I -B verify.py."""
from fractions import Fraction as F
from itertools import combinations
import sys

if sys.flags.optimize:
    raise RuntimeError("Assertions must remain enabled")

def f(text):
    return tuple(map(F, text.split()))

A, s, t, q, m, cap, sigma = f("1.712826 .57434814 1.00000001 3.983 2.42565198 .14358702 .50000001")
nu, eJ, b, K, y, x2, l2, w = f(".14358701 .3 2.95761 .70689 .08996 .85641298 .999999 .676414")
H, xi, B0 = A+s/2, A+s, 3*A/2
x1, u, z = (1-y)*s/(K-y*s/x2), 2*s/b, l2*s/x2
La, Ga = 2*(1-K)+(1-y)*u+y*z, 3*(1-K)+2*y*z
a2, ell = La+K-1, 1-La+Ga
lam = 2*s/B0
rho = 1-1/(2*q)
C = rho*(q+1)
T = lam**2/((C+lam)*(2-lam))
a1 = lam-(2-lam)*T
margin = F("0.00000004")
assert 1<t<A<2 and 3-t<2 and 2<m<2*A-t
assert 1-A/2<nu<cap<(m-t)/2 and F(1,2)<sigma<F(2,3)
assert s+nu<1 and nu<s/2 and xi/2+nu<F(3,2)<A
assert 2*nu<eJ<m-t and t+2*eJ+nu<xi and s<x1<x2<1-nu
assert 0<u<2*x1/b<1 and 0<l2<min(1,m/t) and l2*t+2*nu<2*x2
assert 0<y<1 and 0<K==(1-y)*s/x1+y*s/x2<1 and 0<w<1
assert 0<Ga<La<1 and a2>0 and ell>0 and xi>2+nu
assert xi<q*s and 1/q<lam<F(1,2) and 0<C<F(35,8)
assert 2*q*lam-q-1<0 and 0<a1==C*lam/(C+lam)
assert 2*(1-lam)*(1+T)>1 and (1+T)*(1-lam)+2*T/3>0
r = lam/(rho+lam/(q+1))
assert lam*r/(q+1)==lam-rho*r==T*(2-lam)
eps = F(1,10**12)
rbox, Rbox, b0 = A-2*eps, A-eps, m+eps
assert t<rbox<Rbox<A and m<b0<2*Rbox-t
assert x2+nu+3*eps<rbox and (b0-t)/2>nu+10*eps
assert A-rbox+3*eps<cap-nu and t+2*eJ+nu+6*eps<xi
print("Packing, projection and mixing passed")
for k in ('x1','La','Ga','lam','C','T','a1','a2'):
    print(k, globals()[k], float(globals()[k]))

def low(B,g,theta=T):
    D = max(3*A+3*g-2*B,0)
    R = s+g+max(lam*B-2*s,0)
    first = B-R+theta*(B/3-R)+(lam-(2-lam)*theta)*D
    second = B-s-K*g-(1-y)*max(u*B-2*s,0)+a2*D
    expanded = ((1+w*theta/3)*B-(1+w*theta)*s-(w*(1+theta)+(1-w)*K)*g
                +(w*(lam-(2-lam)*theta)+(1-w)*a2)*D
                -w*(1+theta)*lam*max(B-B0,0)-(1-w)*(1-y)*u*max(B-b,0))
    assert w*first+(1-w)*second==expanded
    return expanded-2*t

lines = [(1,0,m),(0,1,F(0)),(-sigma,1,cap-sigma*m),(1,0,B0),(1,0,b),(-2,3,-3*A)]
pts = set()
for (a,c,d),(j,k,p) in combinations(lines,2):
    det = a*k-c*j
    if det:
        B,g = (k*d-c*p)/det,(a*p-j*d)/det
        if m<=B and 0<=g<=cap+sigma*(B-m):
            pts.add((B,g))
assert len(pts)==8
for B,g in sorted(pts):
    gap = low(B,g)
    assert gap>F(2,10**6)>margin
    print("vertex",format(float(B),".10f"),format(float(g),".10f"),format(float(gap),".12f"))
B,g = max(pts)
assert B>b>B0>m and g==cap+sigma*(B-m)==2*B/3-A
for slope in [0,sigma]:
    inc = low(B+1,g+slope)-low(B,g)
    assert inc==w*(1-lam-slope+T*(F(1,3)-lam-slope))+(1-w)*(1-K*slope-(1-y)*u)
    assert inc>F(".11")
    print("recession increment",float(inc))
assert min(H,w*(H+1))-2*t>margin
print("high minimum bound above 2t",min(H,w*(H+1))-2*t)
oldT = lam**2/((F(35,8)+lam)*(2-lam))
assert low(B0,0,oldT)<0 and low(B0,0,0)<0
assert w*H+(1-w)*(1-La)*(xi+H/ell)<2*t
print("Old coefficient at new pivot",float(low(B0,0,oldT)))

eta = 1-1/t
c0,c1 = 2+eta/8,64/eta
R0,R,tc,tc2,delta,d0,e = f("1.2 1.7 1.6 1.61 .15 1.3 .01")
assert 1<R0<R<A and R+nu<2 and 2<c0<3<c1
assert 1+eta/4<min(R,t) and 3-(1+eta/4)/t>=2+3*eta/4
assert (2+3*eta/4)*(1-3*eta/64)>c0 and 3*(1-c0/c1)>c0
assert 1+2*nu<tc<tc2<R and 0<e<delta and nu<delta
assert 1+delta<tc-2*nu and 1+delta<d0<tc-nu and 1+3*delta+3*e<R
beta = 1/(2+A)
assert beta==F(500000,1856413)>F(20000,74257)
print("Interval arithmetic passed. Strict limiting threshold",beta)
print("Difference", beta-F(20000,74257))
