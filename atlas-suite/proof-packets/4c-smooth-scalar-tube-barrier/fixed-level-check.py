from fractions import Fraction as Q
from itertools import product
import json
def flat(x,y):return y*(1+x)
def circle(x,y):return x*x+y*y
def bucket(y,D,o):return (y-o)//D
def centerbin(s,D,o):return o+(bucket(s,D,o)+Q(1,2))*D
def same(F,x,v,D,o):
 return len({bucket(F(*(a+i*b for a,b in zip(x,v))),D,o)for i in (-1,0,1)})==1
nflat=0;ncircle=0
for m,off in product(range(1,9),range(7)):
 D=Q(1,4**m);r=Q(1,2**m);o=Q(off,7)*D
 t=centerbin(Q(0),D,o)
 assert abs(t)<=D/2
 for wi,ai in product(range(-8,9),range(-4,5)):
  w=Q(wi,64);a=Q(ai,64)*D;x=(Q(0),t);v=(w,a)
  assert abs(flat(w,t)-flat(0,t))==abs(w*t)
  assert same(flat,x,v,D,o);nflat+=1
 target=centerbin(Q(1),D,o)
 for j in range(-12,13):
  z=Q(j,64);x=(1-z*z)/(1+z*z),2*z/(1+z*z)
  assert sum(a*a for a in x)==1
  tangent=(-x[1],x[0]);assert sum(a*b for a,b in zip(x,tangent))==0
  # x'=(1+(target-1)/2)x differs midpoint only by O(Delta^2)
  a=1+(target-1)/2;xx=tuple(a*b for b in x)
  assert circle(*xx)-target==(target-1)**2/4
  for k in (-2,-1,1,2):
   v=tuple(Q(k,16)*r*b for b in tangent)
   assert same(circle,xx,v,D,o);ncircle+=1
print(json.dumps({'flat_level_cylinder_controls':nflat,'fixed_circle_tangent_controls':ncircle,'scope':'Fixed regular score level; selected bin width Delta and midpoint distance O(Delta). No freely changing rare-bin uniformity.'},sort_keys=True,indent=2))
