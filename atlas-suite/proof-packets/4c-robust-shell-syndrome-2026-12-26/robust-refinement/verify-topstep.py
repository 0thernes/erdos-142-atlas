from fractions import Fraction as F
from itertools import product
import json
checks=0;pairchecks=0
for B in (16,32,64,128,256):
 for eta in (F(1,8),F(1,5),F(1,10)):
  MM={};EE={};tol=eta*B
  for c in (-1,0,1):
    mcount=[0]*B;ecount=[0]*B
    for x,y in product(range(B),repeat=2):
      z=2*y-x-c # outgoing carry zero
      if 0<=z<B and max(abs(x-y),abs(z-y))<=tol:
        mcount[y]+=1;ecount[x]+=1
    for t in range(B):
      q=F(t,B)
      lm=2*min(eta,q,1-q)
      le=min(eta,q/2)+min(eta,(1-q)/2)
      assert abs(F(mcount[t],B)-lm)<=F(4,B)
      assert abs(F(ecount[t],B)-le)<=F(4,B)
      checks+=1
    MM[c]=mcount;EE[c]=ecount
    assert abs(F(sum(mcount),B*B)-(2*eta-2*eta**2))<=F(6,B)
  for c,d in product((-1,0,1),repeat=2):
    # exact independent conditional counts on shared top digit, not independence claim for all digits.
    Tm=sum(x*y for x,y in zip(MM[c],MM[d]));Te=sum(x*y for x,y in zip(EE[c],EE[d]))
    # Riemann sum limit integrals, both exact piecewise-square:
    I_m=2*F(4,3)*eta**3+(1-2*eta)*4*eta**2
    # endpoint profile boundary t<2eta: eta+t/2, center 2eta
    I_e=2*(2*eta**3+2*eta**3+F(2,3)*eta**3)+(1-4*eta)*4*eta**2
    assert abs(F(Tm,B**3)-I_m)<=F(12,B)
    assert abs(F(Te,B**3)-I_e)<=F(12,B)
    pairchecks+=1
print(json.dumps({'single_top_profile_integer_counts':checks,'paired_weighted_conditional_counts':pairchecks,'status':'PASS'},indent=2))
