from fractions import Fraction as F
from pathlib import Path
from itertools import product
import hashlib,json
ROOT=Path(__file__).resolve().parent
def T(t):return (F(1,2)-2*t)%1
def f(u):return min(F(1,2),F(1,6)+u)
def g(v):return min(F(1,2),F(2,3)-2*v)
def prefix(p):
 u,z=p
 if 0<u<F(1,2):a=0;L=f(u)
 elif F(1,2)<u<F(3,4):a=1;L=g(u-F(1,2))
 else:return None
 w=T(z) if a else z
 if F(1,2)<w<F(1,2)+L and w!=F(3,4):return (a,int(w>F(3,4)),'base')
 if a and F(1,4)<w<F(1,2):return (1,0,'extra')
def R3(p):
 x,z=p;return F(11,24)<x<F(1,2) and F(5,12)+x<z<1
def R(p):
 x,z=p
 return F(5,12)<x<F(1,2) and F(3,4)<z<F(1,3)+x or F(11,24)<x<F(1,2) and F(1,3)+x<z<1
pairs=qual=0
for Q in (24,32):
 points={x:tuple(F(3*i+1,3*Q) for i in x) for x in product(range(Q),repeat=2)}
 data={x:prefix(p) for x,p in points.items()};data={x:v for x,v in data.items() if v}
 for x,y in product(data,repeat=2):
    p=tuple((a+b)%1 for a,b in zip(points[x],points[y]));pairs+=1
    if R3(p):assert sum(data[x][:2])==sum(data[y][:2])==1;qual+=1
targeted=0;mixed=0;union=0
for i in range(1,120):
 x=F(11,24)+F(i,2880)
 z=(F(5,12)+x+1)/2
 v=x/2;u=F(1,2)+v
 endpoint=(u,z/2)
 assert R3((x,z)) and prefix(endpoint)==(1,0,'base')
 assert tuple(2*t%1 for t in endpoint)==(x,z);targeted+=1
 # Explicit base/added pair in R3, choose near-one sum.
 tmin=1-g(v)/2
 z=(max(tmin,F(5,12)+x)+1)/2
 extra=(z-tmin)/2;base=z-extra
 assert 0<extra<F(1,8) and tmin<base<1
 assert prefix((u,base))==(1,0,'base') and prefix((u,extra))==(1,0,'extra')
 assert R3((x,z));mixed+=1
 # Reflected prefix cannot sum into R with any accepted low prefix:
 C=(F(1,2)-x,F(3,2)-z)
 assert 0<C[0]<F(1,12) and F(1,2)<C[1]<F(3,4)
 for j in range(1,24):
    ux=F(j,48);w=F(1,2)+f(ux)/2
    assert not R(tuple((a+b)%1 for a,b in zip(C,(ux,w))))
    assert not R(tuple((2*a)%1 for a in C));union+=1
h=F(1,288);q=F(13,1152);c=F(7,24);a1=h/(16*c*c)
assert h*2+F(5,1152)==q and q/c==F(13,336)
assert (1+F(336,323)*a1)**2<(1+a1)**3
V=c;prev=None
for n in range(1,31):
 a=h*(q/4)**(n-1)/(16*c**(n+1))
 if prev:assert a/prev==F(13,1344)
 prev=a
 assert V<=c**n*(1+F(336,323)*a1)
 if n==2:assert V==F(131,1536)
 V=c*V+h*(q/4)**(n-1)/16
# Archived predecessor fingerprints; original bytes verified before staging.
pins={'Dot-C07-DownwardRepair-StrongGate-2026-12-26': 'b33659095e14c0164f72dbe02aa663502cb0651689518f66e03f41b022bcd2d3', 'Dot-C07-WholeHoleAllLow-2026-12-26': 'e2e6a7aaadb8461cafa1d01ff4d3abd4aa04d959b9d001805227d4d71b6663c2', 'Dot-C07-WholeHoleSecondTriangle-2026-12-26': '5e89c49c2ee5823c8172087f2366200d4e6c61fc2f4804b756667a349890363d'}
print(json.dumps({'physical_prefix_pairs':pairs,'qualifying_R3_pairs':qual,'targeted_base_pairs':targeted,'targeted_mixed_pairs':mixed,'union_prefix_controls':union,'recurrence_controls':30,'identified_prefix_area':'13/1152','source_manifests':pins},indent=2,sort_keys=True))
