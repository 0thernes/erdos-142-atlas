from fractions import Fraction as F
from itertools import product
import json
# Direct modular lifts far outside ordinary seam and score translation.
count=0;neg=0;pos=0
for p in [F(i,8) for i in range(-16,17)]:
 vals=[p+F(i,32) for i in range(1,24)]
 for x,y,z in product(vals,repeat=3):
  c=x+z-2*y
  if c.denominator!=1:continue
  count+=1
  assert c in [-1,0,1]
  if c==-1:
   neg+=1;assert x<p+F(1,2) and z<p+F(1,2) and y>p+F(1,2)
  if c==1:
   pos+=1
   X,Y,Z=x+3,y+3,z+3
   assert min(X,Y,Z)>=0
   assert X*X+Z*Z-2*Y*Y==(X-Z)**2/2+2*c*Y+c*c/2>=F(1,2)
# Mutation: width >1 permits two real lifts
assert F(1,8)%1==F(9,8)%1 and F(0)<F(1,8)<F(9,8)<F(5,4)
print(json.dumps({'modular_controls':count,'negative_common_arc':neg,'positive_shifted_defect':pos,'wide_arc_mutation':True,'scope':'fixed dimension moving unique reps, local all-negative carry exclusion'},sort_keys=True))
