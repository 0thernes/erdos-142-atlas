import json,random
from fractions import Fraction as F
from itertools import product
from collections import Counter
# Exhaustive univariate reduced functions; random 2-variable reduced polynomials.
support=0
for c in product(range(5),repeat=5):
 if not any(c):continue
 D=max(i for i,x in enumerate(c) if x)
 S=sum(sum(a*x**j for j,a in enumerate(c))%5!=0 for x in range(5))
 assert S*5**D>=5
 support+=1
rng=random.Random(15926)
X=list(product(range(5),repeat=2))
for _ in range(1000):
 D=rng.randrange(9)
 coeff={(i,j):rng.randrange(5) for i,j in X if i+j<=D}
 if not any(coeff.values()):continue
 S=sum(sum(a*x**i*y**j for (i,j),a in coeff.items())%5!=0 for x,y in X)
 assert S*5**D>=25
 support+=1
# Exact source-displayed numerical inequalities.
assert F(79,80)-F(1,200)==F(393,400)
assert (F(79,80)-F(1,200))/F(201,200)==F(131,134)
assert (F(21,20)+F(1,200))/F(199,200)==F(211,199)
assert F(1,80)-F(1,200)==F(3,400)
assert F(3,400)/F(201,200)==F(1,134)
assert F(201,2000)**2/10<F(1,134)
assert F(79,80)**4-F(1,10)>F(201,200)**4/2
dim=0
for r in range(1,30):
 for d in range(11):
  for b in range(12,21):
   n=max(64,2*(8*d+12*r+b))
   assert r*24<=n
   assert n+1+(n+2)*(n+1)//2<=n*n
   assert 3+2*r+2*r*n*n<n**3
   assert 5**(n//2)>20000*n**3 and 5**(n//2)>4*1600
   assert n-8*d-12*r-b>=n//2
   assert n-b-6*d>=n//2
   dim+=1
# Overlap counts without reusing a variance formula.
overlap=[]
for n in (1,2):
 V=list(product(range(5),repeat=n)); N=len(V)
 AP=[frozenset(tuple((a+j*b)%5 for a,b in zip(x,h))for j in range(4))for x,h in product(V,repeat=2)]
 count=sum(bool(a&b) for a,b in product(AP,repeat=2))
 assert count<=16*N**3
 incidence=Counter(x for a in AP for x in a)
 assert max(incidence.values())<=4*N
 overlap.append([n,count,max(incidence.values())])
# All direct baseline hyperbolic blocks H=1,2; exact 4-label vs coefficient equations.
base=[]
for H in (1,2):
 V=list(product(range(5),repeat=H)); checked=0; good=0; minimum=5**(2*H)
 dot=lambda a,b:sum(x*y for x,y in zip(a,b))%5
 for u,du in product(V,repeat=2):
  local=0
  for v,dv in product(V,repeat=2):
   pred=all(dot(tuple((x+j*y)%5 for x,y in zip(u,du)),tuple((x+j*y)%5 for x,y in zip(v,dv)))==0 for j in range(4))
   coeff=dot(u,v)==0 and (dot(u,dv)+dot(du,v))%5==0 and dot(du,dv)==0
   assert pred==coeff
   checked+=1;local+=pred
  assert local*125>=5**(2*H)
  good+=local;minimum=min(minimum,local)
 base.append([H,checked,good,minimum])
result={"reduced_polynomial_support_controls":support,"dimension_budget_controls":dim,"ordered_AP_overlap_controls":overlap,"hyperbolic_coefficient_controls":base,"scope":"Exact finite tests, independently analytic review; no explicit huge set or Lean replay."}

print(json.dumps(result,sort_keys=True))
