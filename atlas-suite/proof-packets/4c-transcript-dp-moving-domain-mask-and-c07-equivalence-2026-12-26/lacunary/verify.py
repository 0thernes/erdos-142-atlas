from fractions import Fraction as F
import json
cases=[];t=24
for a,b in [(1,2),(1,1),(3,2),(1,10),(19,10)]:
 gamma=F(a,b); assert 0<gamma<2
 for d in (1,2,4,8):
  # Pick B as perfect b-th power so both real powers appearing in the proof are integers.
  v=2
  while v**(2*b-a)-1<128 or v**a-1<2*d*t*t: v*=2
  B=v**b; assert (v**(2*b-a))**b==B**(2*b-a) and (v**a)**b==B**a
  assert v**(2*b-a)-1>=128 and v**a-1>=2*d*t*t
  for m in (1,2,3,5,10):
   hlo=F(1,t*B**m); hhi=2*hlo
   phase_max=B**m*hhi; erosion=F(1,3)-2*phase_max
   assert phase_max==F(1,12) and erosion==F(1,6)
   assert (F(1,3)-2*B**m*hlo)==F(1,4)
   assert erosion**d>=F(1,6)**d
   # Bounds on scale-free contributions using conservative pi^2<16.
   lower_err=F(256,v**(2*b-a)-1); high_err=F(4*d*t*t,v**a-1)
   assert lower_err<=2 and high_err<=2 and 8-lower_err-high_err>=4
   cases.append(dict(gamma=str(gamma),d=d,m=m,B=str(B),hmin=str(hlo),hmax=str(hhi),low_error_cap=str(lower_err),high_error_cap=str(high_err),supported_measure_lower=str(erosion**d)))
print(json.dumps(dict(cases=cases,count=len(cases)),sort_keys=True,indent=2))
