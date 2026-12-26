from fractions import Fraction as F
from pathlib import Path
from itertools import product
import hashlib,json,random
ROOT=Path(__file__).resolve().parent
def T(t,k=1):
 for i in range(k):t=(F(1,2)-2*t)%1
 return t
def lift(t,k=1,j=0):
 m=(-2)**k;b=F(1-m,6)
 return (t-b+j)/m%1
def f(u):return min(F(1,2),F(1,6)+u)
def g(v):return min(F(1,2),F(2,3)-2*v)
def theta(u):return F(7,12)-u/3
def tau(v):return F(1,3)+2*v/3
def Y(x):
 u=x[0]-F(1,4);z=x[1]
 if 0<u<F(1,2):a=0;lo=theta(u);sz=f(u)
 elif F(1,2)<u<F(3,4):a=1;lo=tau(u-F(1,2));sz=g(u-F(1,2))
 else:return None
 b=T(z,a)
 if lo<b<lo+sz and b!=F(3,4):return (a,int(b>F(3,4))),(x[0],b)
def C(x):
 X,Z=x;r=F(1,2)-X
 if 0<r<F(1,12) and F(7,12)+r/3<Z<F(2,3)-2*r/3:return (0,0),x
def classify(x,wrong=False):
 u,z=x[:2]
 if 0<u<F(1,2):a=0;length=f(u)
 elif F(1,2)<u<F(3,4):a=1;length=g(u-F(1,2))
 else:return None
 w=T(z,a)
 if F(1,2)<w<F(1,2)+length and w!=F(3,4):extra=False
 elif a and F(1,4)<w<F(1,2):extra=True
 else:return None
 b=int(w>F(3,4));suffix=tuple(T(q,a+b) for q in x[2:])
 tail=(C(suffix) if extra and not wrong else Y(suffix))
 if tail:return (a,b)+tail[0],(u,w)+tail[1],extra
rng=random.Random(142)
def Csample():
 r=F(rng.randrange(1,1000),12000)
 lo=F(7,12)+r/3;hi=F(2,3)-2*r/3
 Z=(lo+hi)/2;return F(1,2)-r,Z
def Ysample():
 u=F(rng.randrange(1,1000),2000)
 return F(1,4)+u,theta(u)+f(u)/3
# First negative root cases.
first=0
for q in range(2000):
 v=F(rng.randrange(1,1000),4000);V=F(3,8)
 y=(F(1,2)+v,lift(V),*map(lift,Csample()));assert classify(y)
 u=2*v*F(rng.randrange(1,1000),1000);w=2*v-u
 if not 0<u<F(1,2) or not 0<w<F(1,2):continue
 lo=max(F(1,2),F(3,2)-V-(F(1,2)+f(w)))
 hi=min(F(1,2)+f(u),F(3,2)-V-F(1,2))
 if lo>=hi:continue
 U=(lo+hi)/2;W=F(3,2)-V-U
 assert F(1,2)<U<F(3,4) and F(1,2)<W<F(3,4)
 x=(u,U,*Ysample())
 if not classify(x):continue
 z=tuple((2*b-a)%1 for a,b in zip(x,y))
 assert z[:2]==(w,W) and not classify(z);first+=1
assert first>1000
# Common first-high repeated root coordinate, negative second row.
# Endpoint sheet mismatch exact via actual lifts, then suffix sum target.
one=both=0
for q in range(2000):
 v=F(rng.randrange(1,1000),12000);root=F(1,2)+v
 V=F(19,20);U=F(7,20);W=2*V-1-U # W=.55, base low
 x=(root,lift(U,1,0),*map(lift,Csample()))
 z=(root,lift(W,1,1),*map(lift,Ysample()))
 if not classify(x) or not classify(z):continue
 # Two physical midpoint lifts in each coordinate; both transform identically
 # under count>=1. Root midpoint fixed same physical prefix.
 for js in product((0,1),repeat=2):
    y=(root,((x[1]+z[1])/2)%1,*[((x[i]+z[i])/2+F(js[i-2],2))%1 for i in (2,3)])
    if T(y[1])!=V:y=(root,(y[1]+F(1,2))%1,*y[2:])
    assert T(y[1])==V and not classify(y)
    one+=1
 V=F(17,20);U=V-F(1,2);W=U # both extra
 x=(root,lift(U,1,0),*map(lift,Csample()));z=(root,lift(W,1,1),*map(lift,Csample()))
 assert classify(x) and classify(z)
 for js in product((0,1),repeat=2):
    y=(root,((x[1]+z[1])/2)%1,*[((x[i]+z[i])/2+F(js[i-2],2))%1 for i in (2,3)])
    assert T(y[1])==V and not classify(y);both+=1
assert one>1000 and both>1000
# Explicit mutation replacing extra C' with Y' admits negative first root AP.
v=F(1,8);V=F(3,8);U=(F(3,2)-V)/2
point=(F(1,2),F(5,6))
assert Y(point) and tuple(map(T,point))==point
x=(v,U,*point);y=(F(1,2)+v,lift(V),*point)
assert classify(x) and not classify(y) and classify(y,True)
assert all((2*b-2*a)%1==0 for a,b in zip(x,y))
# C'+Y'+Y' actual exact hole relation, C'+C'+Y' target rectangle exclusion.
for i in range(1,120):
 r=F(i,1440);X=F(1,2)-r
 Z=(F(7,12)+r/3+F(2,3)-2*r/3)/2
 assert C((X,Z))
 x=(F(1,2)-X)%1;y=(F(1,2)-Z)%1
 assert x==r and F(5,6)+2*r/3<y<F(11,12)-r/3
assert F(49,576)+F(1,16)*F(1,288)==F(131,1536)
r=F(580518528116805469012,10**21)
assert F(49,576)<F(131,1536)<r**4
assert F(1,4608)/F(1,663552)==144
# Archived predecessor fingerprints; original bytes verified before staging.
pins={'Dot-C07-PhaseShear-DelayedRepair4-2026-12-26': '2137067ba0ee0813e49c141ffa930856e731b854544be91da854d357dcc572f4', 'Dot-C07-TwoRowAttainment-2026-12-26': '22097f8eeacd34ab7d1222e132466de52f8a75d1b8b295cf7270b865362c9ba1'}
print(json.dumps({'first_negative_repairs':first,'second_one_extra_repairs':one,'second_two_extra_repairs':both,'hole_controls':119,'negative_mutation':True,'actual_volume':'131/1536','source_manifests':pins},indent=2,sort_keys=True))
