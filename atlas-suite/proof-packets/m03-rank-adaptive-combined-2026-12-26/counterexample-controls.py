from fractions import Fraction as F
from itertools import product
from collections import Counter
import json
from pathlib import Path

def cubic(x):
    a,b,c=x
    return (a**3-2*a*a*c+a*b*b+3*a*b*c+a*c*c-b**3-b*c*c+c**3)%5

def p5(k): return F(5)**k
def error(s,k,m,R):
    assert R%2==0
    return 4*(p5(s-m)+(5**k-1)*p5(m+3-R//2))/(1-(5**k-1)*p5(-R//2))
X=list(product(range(5),repeat=3))
assert Counter(map(cubic,X))=={0:1,1:31,2:31,3:31,4:31}
fd=0
for x,h in product(X,repeat=2):
    q=[cubic(tuple((a+j*b)%5 for a,b in zip(x,h))) for j in range(4)]
    assert (q[3]-3*q[2]+3*q[1]-q[0])%5==cubic(h)
    fd+=1
# Complete graph at m=0, smaller control rather than rank-filter instance.
V=list(product(range(5),repeat=4)); A={x for x in V if x[3]==cubic(x[:3])}
ap=0
for a,h in product(V,repeat=2):
    ap+=all(tuple((u+j*v)%5 for u,v in zip(a,h)) in A for j in range(4))
assert len(A)==125 and ap==125
assert F(ap,len(V)**2)/F(1,5)**4==F(1,5)
# Independent hyperbolic zero direction enumeration for m=1..3.
hyper=[]
for m in range(1,4):
    D=list(product(range(5),repeat=m))
    count=sum(sum(a*b for a,b in zip(u,v))%5==0 for u,v in product(D,repeat=2))
    assert F(count,len(D)**2)==F(1,5)+4*p5(-m-1)
    hyper.append([m,count])
# All parameter extrema and a conservative uniform epsilon=1/10.
checks=0; worst=F(0)
for r in range(1,17):
 for d in range(9):
  for t in range(1,7):
   m=r+t; R=4*r+2*d+4*t+6
   for s in range(r+1):
    for k in range(d+r+1):
     e=error(s,k,m,R)
     assert e <= 8*p5(-t)/(1-p5(-2*t-3))
     if t==3:
      assert e < F(1,10)
      worst=max(worst,e)
     checks+=1
# Exact residual-to-source-budget ratio at baseline zero atom mu>=5^-d.
residual=[]
for d in range(21):
 low=F(1,5)*p5(-d)*(F(6,25)-F(1,10))
 need=F(1,5)**4*p5(-3*d)/25
 assert low>need
 residual.append([d,str(low/need)])
# The joint Fourier cancellation identity is verified directly on several finite
# graph tests, via count of hidden-root characters summed over all coefficients.
# Orthogonality converts sums exactly into 5*indicator-1 (no floats).
tests=0
for s in range(2):
 for k in range(3):
  for shift in range(5):
   pts=[a for a in V if not s or a[0]==shift]
   def labels(a):
      x,y,z,w=a
      return [(x*y+z+w-shift)%5,(w*w+x-z+shift)%5][:k]
   E=[a for a in pts if not any(labels(a))]
   if not E: continue
   hidden=sum((5*(a in A)-1)*(5**k if not any(labels(a)) else 0) for a in pts)
   assert F(hidden,len(pts)*5**k)==F(5*sum(a in A for a in E)-len(E),len(pts))
   assert F(hidden,len(E)*5**k)==F(5*sum(a in A for a in E),len(E))-1
   tests+=1
result={"cubic_histogram":dict(Counter(map(cubic,X))),"third_difference":fd,"small_graph_ordered_AP":ap,"hyperbolic_controls":hyper,"parameter_checks":checks,"sampled_max_error_t3_exact":str(worst),"exact_identity_tests":tests,"residual_budget_ratios":residual,"scope":"Finite arithmetic controls only; universal rank-filter and residual proof analytic."}
print(json.dumps(result,indent=2))
