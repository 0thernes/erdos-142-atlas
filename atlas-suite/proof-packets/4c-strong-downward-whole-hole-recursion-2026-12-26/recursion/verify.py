from fractions import Fraction as F
from pathlib import Path
from itertools import product
import hashlib,json,random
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
def R(p):
 x,z=p;return F(5,12)<x<F(1,2) and F(3,4)<z<F(1,3)+x
pairs=qual=0
for Q in (24,32):
 points={x:tuple(F(3*i+1,3*Q) for i in x) for x in product(range(Q),repeat=2)}
 data={x:prefix(p) for x,p in points.items()};data={x:v for x,v in data.items() if v}
 for x,y in product(data,repeat=2):
    p=tuple((a+b)%1 for a,b in zip(points[x],points[y]));pairs+=1
    if R(p):
        assert data[x]==data[y]==(0,1,'base');qual+=1
assert qual>0
rng=random.Random(142)
def Rpoint():
 x=F(5,12)+F(rng.randrange(1,1000),12000)
 z=(F(3,4)+F(1,3)+x)/2
 return x,z
def Hpoint():
 x=F(rng.randrange(1,1000),12000)
 z=(F(5,6)+2*x/3+F(11,12)-x/3)/2
 return x,z
def choose(point,j,last):
 x,z=point
 if j==0:return (F(1,2)-x)%1,(F(1,2)-z)%1
 if j%2:
    X=(F(1,2) if last else F(0))+x/2**j
    Z=z/2 if j==1 else F(1,2)+z/2**j
 else:
    X=F(1,2)-x/2**j if last else (1-x)/2**j
    Z=F(1,2)+(1-z)/2**j
 return X,Z
sheets=0
for n in range(1,11):
 for trial in range(100):
    C=[]
    for j in range(n):
       last=j==n-1;p=Hpoint() if last else Rpoint()
       t=choose(p,j,last)
       assert (F(1,4)<t[0]<F(3,4) if last else 0<t[0]<F(1,2))
       assert F(1,4)<t[1]<F(3,4)
       assert all(((-2)**j*(F(1,2)-s)-r)%1==0 for s,r in zip(t,p))
       C.append(t);sheets+=1
    if n>=2:
       u,z=C[0];assert 0<u<F(1,12) and F(2,3)+u<z<F(3,4)
# Rational recurrence and decay.
h=F(1,288);c=F(7,24)
V=c;a=[]
for n in range(1,31):
    assert V==c**n*(1+sum(a))
    if n==2:assert V==F(131,1536)
    if n==3:assert V==F(132049,5308416)
    C=h**n/F(4)**(n*(n-1)//2)
    aj=C/(16*c**(n+1))
    if a:assert aj/a[-1]==F(1,84)*F(4)**(-(n-1))
    a.append(aj)
    V=c*V+C/16
A=a[0]*F(336,335)
assert (1+A)**2<(1+a[0])**3
# Archived predecessor fingerprints; original bytes verified before staging.
pins={'Dot-C07-DownwardRepair-StrongGate-2026-12-26': 'b33659095e14c0164f72dbe02aa663502cb0651689518f66e03f41b022bcd2d3', 'Dot-C07-PhaseShear-DelayedRepair4-2026-12-26': '2137067ba0ee0813e49c141ffa930856e731b854544be91da854d357dcc572f4', 'Dot-C07-PhaseShear-DownwardRepair4-2026-12-26': '6cb70e72c2d1977921fb742e840c3396b7d38f5afca86804b3687bb4db0b5079'}
print(json.dumps({'physical_prefix_pair_controls':pairs,'qualifying_R_pairs':qual,'single_sheet_controls':sheets,'recurrence_controls':30,'V3':'132049/5308416','source_manifests':pins},indent=2,sort_keys=True))
