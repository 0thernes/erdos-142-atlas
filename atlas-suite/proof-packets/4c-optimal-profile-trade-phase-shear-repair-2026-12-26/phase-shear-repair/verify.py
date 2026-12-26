from fractions import Fraction as F
from itertools import product
from pathlib import Path
import hashlib,json,random
ROOT=Path(__file__).resolve().parent
def T(t,k=1):
 for _ in range(k):t=(F(1,2)-2*t)%1
 return t
def f(u):return min(F(1,2),F(1,6)+u)
def g(v):return min(F(1,2),F(2,3)-2*v)
def theta(u):return F(7,12)-u/3
def tau(v):return F(1,3)+2*v/3
def shear(x):
 u,z=x
 if 0<u<F(1,2):a=0;lo=theta(u);length=f(u)
 elif F(1,2)<u<F(3,4):a=1;lo=tau(u-F(1,2));length=g(u-F(1,2))
 else:return None
 b=T(z,a)
 if lo<b<lo+length and b!=F(3,4):return (a,int(b>F(3,4))),(u,b)
def C(x):
 X,Z=x
 if F(1,4)<X<F(7,24) and F(3,4)+2*X/3<Z<F(25,24)-X/3:
    return (0,1),(X,Z)
def classify(x,allow_wrong=False):
 u,z=x[:2]
 if 0<u<F(1,2):a=0;length=f(u)
 elif F(1,2)<u<F(3,4):a=1;length=g(u-F(1,2))
 else:return None
 w=T(z,a)
 if F(1,2)<w<F(1,2)+length and w!=F(3,4):extra=False
 elif a and u-F(1,2)>F(5,24) and F(1,2)+length<w<F(3,4):extra=True
 else:return None
 b=int(w>F(3,4))
 suffix=tuple(T(q,a+b) for q in x[2:])
 rest=(C(suffix) if extra and not allow_wrong else shear(suffix))
 if rest is None:return None
 return (a,b)+rest[0],(u,w)+rest[1],extra
# Verify exact shear geometry and all physical APs on offset rational grids.
shear_AP=0;shear_two=0
for Q in (16,24,32):
 pts={x:tuple(F(3*i+1,3*Q) for i in x) for x in product(range(Q),repeat=2)}
 data={x:shear(p) for x,p in pts.items()};data={x:a for x,a in data.items() if a}
 for x,y in product(data,repeat=2):
   z=tuple((2*b-a)%Q for a,b in zip(x,y))
   if z not in data:continue
   shear_AP+=1;shear_two+=x==z and x!=y
   for j in range(2):
     labels=[data[w][0][j] for w in (x,y,z)]
     defect=data[x][1][j]+data[z][1][j]-2*data[y][1][j]
     assert defect.denominator==1
     if len(set(labels))>1:
        assert defect>=0;break
     assert defect==0
# Exact hole interval bounds and all rational slice family choices.
holes=0
for i in range(1,120):
 r=F(i,1440);x=F(1,2)+r;z0=F(7,6)-x/3
 hole_lo=F(5,6)+r;hole_hi=F(11,12)
 assert hole_lo<hole_hi
 for j in range(1,12):
    v=r*F(j,12);u=r-v
    lo=F(1,6)-g(v)/2;hi=F(1,6)+f(u)
    assert lo>=-F(1,12) and hi<=F(1,3)+r
    assert hi+F(1,2)<=hole_lo and lo+1>=hole_hi
    holes+=1
 X=x/2;Z=(F(3,4)+2*X/3+F(25,24)-X/3)/2
 assert C((X,Z)) and hole_lo<(2*Z-z0)%1<hole_hi
# Targeted actual negative root repair cases with extra midpoint.
rng=random.Random(142)
def lift(t):return ((F(1,2)-t)/2)%1
targets=0;attempt=0
for q in range(3000):
 v=F(5,24)+F(rng.randrange(1,1000),24000); # range (5/24,1/4)
 V=(F(1,2)+g(v)+F(3,4))/2
 X=F(1,4)+F(rng.randrange(1,1000),24000)
 Z=(F(3,4)+2*X/3+F(25,24)-X/3)/2
 y=(F(1,2)+v,lift(V),lift(X),lift(Z))
 dy=classify(y);assert dy and dy[2]
 u=2*v*F(rng.randrange(1,1000),1000);w=2*v-u
 if not 0<u<F(1,2) or not 0<w<F(1,2):continue
 lo=max(F(1,2),F(5,2)-V-(F(1,2)+f(w)))
 hi=min(F(1,2)+f(u),F(5,2)-V-F(1,2))
 if lo>=hi:continue
 U=(lo+hi)/2;W=F(5,2)-V-U
 assert F(3,4)<U<1 and F(3,4)<W<1
 # Select any base suffix low point, then compute other endpoint by actual AP.
 a=F(rng.randrange(1,1000),2000);b=theta(a)+f(a)/3
 if b==F(3,4):b=theta(a)+f(a)/5
 if not shear((a,b)):continue
 x=(u,U,lift(a),lift(b))
 dx=classify(x);assert dx and not dx[2]
 z=tuple((2*y0-x0)%1 for y0,x0 in zip(y,x))
 assert z[:2]==(w,W)
 assert not classify(z)
 assert not shear(tuple(T(z0) for z0 in z[2:]))
 targets+=1
assert targets>1000
# Negative mutation: replace extra C by Y, choose both endpoints identical on
# first two physical reps and all suffix coordinates, midpoint extra.
v=F(11,48);V=(F(1,2)+g(v)+F(3,4))/2;U=(F(5,2)-V)/2
assert F(3,4)<U<F(1,2)+f(v)
a=F(1,8);b=theta(a)+f(a)/3
x=(v,U,lift(a),lift(b));y=(F(1,2)+v,lift(V),lift(a),lift(b))
assert classify(x) and not classify(y) and classify(y,True)
assert all((2*b-a-a)%1==0 for a,b in zip(x,y))
assert F(7,24)**2+F(1,576)*F(1,1152)==F(49,576)+F(1,663552)
r=F(580518528116805469012,10**21);Vtot=F(49,576)+F(1,663552)
assert F(7,24)**2<Vtot<r**4
# Archived predecessor fingerprints; original bytes verified before staging.
pins={'Dot-C07-CorrelatedHeadCapacity-2026-12-26': 'de35a69879b5f9b6779566cf009ca9026a90d4c27700a8d21316fd351bfb572e', 'Dot-C07-PhysicalTerminalFubini-2026-12-26': 'c066a9e54a9ed7a64ad261ec000359175d6b8d309a83949f8597267825fb74be', 'Dot-C07-TwoRowAttainment-2026-12-26': '22097f8eeacd34ab7d1222e132466de52f8a75d1b8b295cf7270b865362c9ba1', 'Dot-C07-TwoRowSumsetSaturation-2026-12-26': 'cbb274ddd8548da1bf0bba437ee19a608ef308079bf223decde3998d33905e68'}
print(json.dumps({'sheared_APs':shear_AP,'sheared_repeated_nonconstant':shear_two,'hole_controls':holes,'targeted_negative_root_repairs':targets,'negative_mutation_exhibits_AP':True,'actual_volume':str(Vtot),'source_manifests':pins},indent=2,sort_keys=True))
