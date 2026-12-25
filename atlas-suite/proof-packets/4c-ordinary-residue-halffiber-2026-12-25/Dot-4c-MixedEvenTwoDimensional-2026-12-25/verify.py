from fractions import Fraction as F
from decimal import Decimal, localcontext
from itertools import product
from collections import Counter
from pathlib import Path
import json
a=F(5,24);b=F(7,12);eps=F(1,96);rho=eps*eps/2
lo=a/2+b/8;u0=(1-F(1,2)/b)/2
hi=u0/2+b*((F(1,4)-F(1,16))-(u0-u0*u0))
assert lo==F(17,96) and u0==F(1,14) and hi==F(143,1344) and lo+hi==F(127,448)
def mem(x,v):
 if eps<=x<=F(1,2)-eps:
  w=v if v<F(1,2) else v-1;l=a+b*x
  if -l/2+eps<=w<=l/2-eps:return (0,w)
 elif F(1,2)+eps<=x<=F(3,4)-eps:
  w=(2*v)%1;H=min(F(1,2),b*(1-2*(x-F(1,2))))
  if F(1,2)-H/2+eps<=w<=F(1,2)+H/2-eps:return (1,w)
 return None
counts=Counter();min_exception=None
for q in [24,36,48]:
 S={}
 for i,j in product(range(q),repeat=2):
  x=F(i,q);v=F(j,q);res=mem(x,v)
  if res is not None:S[i,j]=(x,*res)
 for A,Z in product(S,repeat=2):
  if A==Z:continue
  s0=(A[0]+Z[0])%q;s1=(A[1]+Z[1])%q
  # solve 2Y=A+Z mod q
  if s0%2 or s1%2:continue
  for e0,e1 in product([0,q//2],repeat=2):
   Y=(s0//2+e0,s1//2+e1)
   if Y not in S:continue
   x,bx,wx=S[A];z,bz,wz=S[Z];y,by,wy=S[Y];k=x+z-2*y
   assert k in [0,1]
   D=x*x+z*z-2*y*y+rho*(wx*wx+wz*wz-2*wy*wy)
   assert D>0
   if k==1 or not bx==by==bz:
    assert D>eps*eps
    min_exception=D if min_exception is None else min(min_exception,D)
    counts['positive_carry' if k==1 else 'mixed_ordinary']+=1
   else:
    assert wx+wz==2*wy
    assert D==(x-z)**2/2+rho*(wx-wz)**2/2
    counts['ordinary_same_branch']+=1

# negative carry arc geometry exact on rational root triples
for q in [24,48,96]:
 for i,j in product(range(1,q//2),repeat=2):
  x,z=F(i,q),F(j,q);u=(x+z)/2
  if not 0<u<F(1,4):continue
  assert a+b*x+a+b*z+min(F(1,2),b*(1-2*u))<=1
  counts['negative_carry_arc_exclusion']+=1
with localcontext() as ctx:
 ctx.prec=50
 mu=Decimal(127)/Decimal(448)
 c=2*((1/mu).ln()/Decimal(2).ln()).sqrt()
 out={'status':'PASS','area':'127/448','root':str(mu.sqrt()),'C4c_upper_expression':'2 sqrt(log2(448/127))','C4c_upper_decimal':str(c),'checks':dict(counts),'minimum_sample_exception':str(min_exception),'scope':'analytic all-N theorem; no current record claim'}
Path(__file__).with_name('result.json').write_text(json.dumps(out,indent=2)+chr(10));print(json.dumps(out))
