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
def R2(p):
 x,z=p;return F(11,24)<x<F(1,2) and F(1,3)+x<z<F(5,12)+x
pairs=qual=0
for Q in (24,32):
 points={x:tuple(F(3*i+1,3*Q) for i in x) for x in product(range(Q),repeat=2)}
 data={x:prefix(p) for x,p in points.items()};data={x:v for x,v in data.items() if v}
 for x,y in product(data,repeat=2):
    p=tuple((a+b)%1 for a,b in zip(points[x],points[y]));pairs+=1
    if R2(p):assert data[x]==data[y]==(1,0,'base');qual+=1
targeted=0
geometry=0
for i in range(1,120):
 x=F(11,24)+F(i,2880)
 z=(F(1,3)+x+F(5,12)+x)/2
 assert R2((x,z))
 endpoint=(F(1,2)+x/2,z/2)
 assert prefix(endpoint)==(1,0,"base") and tuple(2*t%1 for t in endpoint)==(x,z)
 targeted+=1
 u=F(1,2)-x;w=F(3,2)-z
 assert 0<u<F(1,24) and F(7,12)+u<w<F(2,3)+u<F(3,4)
 for j in range(1,20):
    v=x-F(1,4)+(F(1,2)-x)*F(j,20);b=x-v
    assert F(5,24)<v<F(1,4) and F(5,24)<b<F(1,4)
    assert g(v)<F(1,4) and g(b)<F(1,4)
    assert g(v)/2<F(7,12)-x and g(b)/2<F(7,12)-x
    geometry+=1
h=F(1,288);q=2*h;c=F(7,24);a1=h/(16*c*c)
assert q==F(1,144) and q/c==F(1,42)
assert (1+F(42,41)*a1)**2<(1+a1)**3
V=c;old=c;prev=None
for n in range(1,31):
 C=h*(q/4)**(n-1);OC=h*(h/4)**(n-1)
 a=C/(16*c**(n+1))
 if prev is not None:assert a/prev==F(1,168)
 prev=a
 if n==2:assert V==old==F(131,1536)
 if n>=3:assert V>old
 assert V<=c**n*(1+F(42,41)*a1)
 V=c*V+C/16;old=c*old+OC/16
# Archived predecessor fingerprints; original bytes verified before staging.
pins={'Dot-C07-WholeHoleAllLow-2026-12-26': 'e2e6a7aaadb8461cafa1d01ff4d3abd4aa04d959b9d001805227d4d71b6663c2', 'Dot-C07-WholeHoleRecursiveRepair-2026-12-26': '855e03bf8ca24d95040a5699e3884cb01ae55ef0fc21260806409af21336a368'}
print(json.dumps({'physical_prefix_pairs':pairs,'qualifying_R2_pairs':qual,'targeted_R2_actual_pairs':targeted,'exact_geometry_controls':geometry,'recurrence_controls':30,'prefix_area':'1/144','source_manifests':pins},indent=2,sort_keys=True))
