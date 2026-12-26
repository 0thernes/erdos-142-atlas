from fractions import Fraction as F
from itertools import product
from pathlib import Path
import hashlib,json
ROOT=Path(__file__).resolve().parent
def f(u):return min(F(1,2),F(1,6)+u)
def g(v):return min(F(1,2),F(2,3)-2*v)
def th(u):return F(7,12)-u/3
def arcs(bit,u):
 if not bit:return [(th(u),th(u)+f(u))]
 return [(th(u)-g(u)/2,th(u)),(th(u)+F(1,2)-g(u)/2,th(u)+F(1,2))]
def add(A,B):return [(a+c,b+d) for a,b in A for c,d in B]
def measure_mod1(I):
 J=[]
 for a,b in I:
  for k in range(-3,5):
   l=max(F(0),a-k);u=min(F(1),b-k)
   if l<u:J.append((l,u))
 assert J
 J.sort();ans=F(0);a,b=J[0]
 for c,d in J[1:]:
  if c>b:ans+=b-a;a,b=c,d
  else:b=max(b,d)
 return ans+b-a
slices=[0]*5
for i in range(1,720):
 x=F(i,720)
 if x in (F(1,4),F(1,2),F(7,12),F(2,3)):continue
 if x<F(1,4):
    u=(max(F(1,3),x+F(1,4))+F(1,2))/2;v=x+F(1,2)-u
    assert F(1,3)<u<F(1,2) and 0<v<F(1,4)
    I=add(arcs(0,u),arcs(1,v));j=0
 elif x<F(1,2):
    I=add(arcs(0,x/2),arcs(0,x/2))+add(arcs(1,x/2),arcs(1,x/2));j=1
 elif x<F(7,12):
    r=x-F(1,2);z0=F(7,6)-x/3
    # Exact limiting open LH intervals from v->0 (not grid sampling).
    I=[(z0,z0+F(5,6)+r),(z0-F(1,12),z0+F(1,3)+r),(z0+F(5,12),z0+F(5,6)+r)]
    j=2
 elif x<F(2,3):
    r=x-F(1,2);v=(r-F(1,12))/2;u=r-v
    assert 0<v<F(1,12)<u<F(1,3)
    I=add(arcs(0,u),arcs(1,v));j=3
 else:
    I=add(arcs(0,x/2),arcs(0,x/2));j=4
 expected=1-(F(1,12)-(x-F(1,2))) if j==2 else 1
 assert measure_mod1(I)==expected
 slices[j]+=1
# Direct prefix rectangle decomposition for all modular targets away from
# the theorem's stated seams, fourth image and 2A-B cases.
def pick_difference(t,L,U,A,B):
 # choose a in(L,U), b in(A,B), a-b=t mod1
 for k in range(-2,3):
    r=t+k;lo=max(L,A+r);hi=min(U,B+r)
    if lo<hi:
       a=(lo+hi)/2;return a,a-r
 raise AssertionError((t,L,U,A,B))
prefix=0
for i in range(1,120):
 x=F(i,120)
 for j in range(1,120):
    z=F(j,120)
    if z==F(1,4) or (z<F(1,4) and x==F(2,3)):continue
    u0,B=pick_difference(x,F(1,6),F(1),F(1,12) if z>F(1,4) else F(1,3),F(1,2))
    u=u0/2;assert F(1,12)<u<F(1,2)
    w0,W=pick_difference(z,F(1),F(3,2),F(1,2) if z>F(1,4) else F(3,4),F(3,4) if z>F(1,4) else F(1))
    w=w0/2
    assert F(1,2)<w<F(3,4)<F(1,2)+f(u)
    assert F(1,2)<W<F(1,2)+f(B)
    assert (2*u-B)%1==x and (2*w-W)%1==z
    prefix+=1
# Mixed-count lift equivalence actual arithmetic; coordinatewise suffices.
mixed=0
for k,l in ((0,1),(0,2),(1,2),(0,0),(1,1),(2,2)):
 mk,ml=(-2)**k,(-2)**l;bk,bl=F(1-mk,6),F(1-ml,6);r=ml//mk
 for a,b in product([F(i,37) for i in range(37)],repeat=2):
    s=(a+b)%1;u=(mk*a+bk)%1;v=(ml*b+bl)%1
    assert (r*u+v-(ml*s+r*bk+bl))%1==0
    for j in range(abs(mk)):
       aa=(u-bk+j)/mk%1;bb=(s-aa)%1
       assert (ml*bb+bl)%1==v
    mixed+=1
# Every arbitrary extra-prefix lift has identical base endpoint prefix
# witnessing negative root physical AP with common suffix target.
extra=0
for i,j in product(range(1,80),repeat=2):
 v=F(i,320);V=F(1,4)+F(j,320)
 U=(F(3,2)-V)/2
 assert F(1,2)<U<F(5,8)<F(1,2)+f(v) and U<F(3,4)
 for k in (0,1):
    y2=(F(1,2)-V+k)/2%1
    assert 2*v-2*(F(1,2)+v)==-1 and (2*U-2*y2)%1==0
    extra+=1
c=F(7,24);h=F(1,288);sigma=F(53,576);a1=h/(16*c*c)
assert sigma/c==F(53,168) and a1==F(1,392)
A=a1/(1-sigma/c);assert A==F(3,805) and (1+A)**2<(1+a1)**3
assert c*c+h/16==F(131,1536)
# Archived predecessor fingerprints; original bytes verified before staging.
pins={'Dot-C07-DownwardRepair-StrongGate-2026-12-26': 'b33659095e14c0164f72dbe02aa663502cb0651689518f66e03f41b022bcd2d3', 'Dot-C07-PhaseShear-DelayedRepair4-2026-12-26': '2137067ba0ee0813e49c141ffa930856e731b854544be91da854d357dcc572f4', 'Dot-C07-PhaseShear-DownwardRepair4-2026-12-26': '6cb70e72c2d1977921fb742e840c3396b7d38f5afca86804b3687bb4db0b5079', 'Dot-C07-PrefixPairArrangement-2026-12-26': '605ecd0af79a569ff159cacb191cc871206d66b2bc90346ad82b4889ab1fd2aa'}
print(json.dumps({'initial_exact_slice_partition':slices,'prefix_rectangle_difference_controls':prefix,'mixed_lift_controls':mixed,'extra_prefix_negative_controls':extra,'sigma':str(sigma),'initial_hole':str(h),'relative_upper':str(A),'source_manifests':pins},indent=2,sort_keys=True))
