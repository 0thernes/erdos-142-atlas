from fractions import Fraction as F
from math import floor
import json

def psi(x):
    t=x-floor(x)
    return t**3*(1-t)**3

def defect(x,h): return psi(x+h)+psi(x-h)-2*psi(x)
def phi(x,a,J): return sum((psi(2**j*x)/a**j for j in range(J+1)),F(0))
# exact exponent gamma=log_2(a), selected rational a in (1,4)
controls={'identities':0,'finite_tail_zero':0,'tail':0,'mean_zero':0,'triple_overlap':0,'arbitrary_truncation':0}
M=132  # ||psi''|| <= 6+36+60+30 on [0,1]
for a in (F(2),F(5,2),F(3),F(7,2)):
  for m in range(1,8):
    h=F(1,2**m); P=2**(m+2); grid=[F(i,P) for i in range(P)]
    vals=[]
    for x in grid:
      pieces=[a**ell*defect(2**(m-ell)*x,F(1,2**ell)) for ell in range(1,m+1)]
      normalized=a**m*(phi(x+h,a,m-1)+phi(x-h,a,m-1)-2*phi(x,a,m-1))
      assert normalized==sum(pieces); controls['identities']+=1
      assert normalized==a**m*(phi(x+h,a,m+2)+phi(x-h,a,m+2)-2*phi(x,a,m+2)); controls['finite_tail_zero']+=1
      for L in range(m+1):
        assert abs(sum(pieces[L:]))<=M*sum((a/4)**ell for ell in range(L+1,m+1)); controls['tail']+=1
      for J in (0,m//2,m-1,m+1):
        left=a**m*(phi(x+h,a,J)+phi(x-h,a,J)-2*phi(x,a,J))
        assert left==sum(pieces[max(0,m-J-1):]); controls['arbitrary_truncation']+=1
      vals.append(normalized)
    assert sum(vals)==0;controls['mean_zero']+=1
    membership=lambda t:(F(0)<=t%1<F(1,3)) or (F(2,3)<=t%1<F(7,8))
    K={i for i,x in enumerate(grid) if membership(x)}
    trip={i for i in K if (i+4)%P in K and (i-4)%P in K}
    assert all(membership(grid[i]+h) and membership(grid[i]-h) for i in trip)
    assert len(K)-len(trip)<=16 # at most four interval boundary arcs of length h per sign
    controls['triple_overlap']+=1
print(json.dumps({'status':'PASS','seed':'periodic t^3(1-t)^3, C^2','exponents':'gamma=log2(a), a=2,5/2,3,7/2','checks':controls,'scope':'Exact finite identity and geometric-tail checks only; asymptotic measure argument in paper.'},indent=2))
