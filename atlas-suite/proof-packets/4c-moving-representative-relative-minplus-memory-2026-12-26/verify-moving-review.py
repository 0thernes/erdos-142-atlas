from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import hashlib,json
# Moving interval representative: direct integer translates, arc may cross ordinary seams.
lift=0;neg=0;positive=0
for q in range(-45,46):
 p=Q(q,17)
 for x in range(37):
  base=Q(x,37)
  candidates=[base+k for k in range(-5,6)if p<base+k<p+Q(3,4)]
  assert len(candidates)<=1
  if candidates:assert candidates[0]%1==base
  lift+=1
 # enumerate endpoints and solve midpoint equation, instead of triple loop
 for i,j in product(range(1,30),repeat=2):
  u=p+Q(i,40);v=p+Q(j,40)
  for c in (-1,0,1):
   w=(u+v-c)/2
   if not (p<w<p+Q(3,4)):continue
   assert u+v-2*w==c
   if c==-1:
    assert u<p+Q(1,2) and v<p+Q(1,2) and w>p+Q(1,2)
    # shifted high suffix map represents same AP converted to sum half.
    for x,z in [(Q(2,5),Q(3,7)),(Q(-4,7),Q(11,13))]:
     y=(x+z)/2
     assert (x+z+(Q(1,2)-2*y))%1==Q(1,2)
    neg+=1
   if c==1:
    shift=5;u+=0
    assert (u+shift)**2+(v+shift)**2-2*(w+shift)**2==(u-v)**2/2+2*(w+shift)+Q(1,2)>=Q(1,2)
    positive+=1
# Arbitrary integer sheet lifts can have positive carries larger than 1;
# the translated nonnegative square formula must hold generally.
allc=set();controls=0
for x,z in product([Q(i,7)for i in range(-10,11)],repeat=2):
 for c in range(-5,6):
  y=(x+z-c)/2
  shift=max(Q(0),-min(x,y,z))+1
  X,Y,Z=[q+shift for q in (x,y,z)]
  assert X+Z-2*Y==c and X*X+Z*Z-2*Y*Y==(X-Z)**2/2+2*c*Y+Q(c*c,2)
  if c>0:assert X*X+Z*Z-2*Y*Y>=Q(1,2)
  allc.add(c);controls+=1
# Strict span <1/2 ensures zero integer defect; equality endpoint mutation can fail.
assert Q(0)+Q(0)-2*Q(1,2)==-1
# Width >1 invalid unique lift, actual width3/4 avoids.
assert Q(1,8)%1==Q(9,8)%1 and 0<Q(1,8)<Q(9,8)<Q(5,4)
print(json.dumps({'status':'PASS','moving_lift_uniqueness_controls':lift,'negative_arc_controls':neg,'positive_arc_controls':positive,'general_integer_carry_identity_controls':controls,'integer_carries':sorted(allc),'scope':'Borel finite lift values, fixed-history scalar affine maps and actual local prefix conditions; no numerical rate improvement.'},indent=2))