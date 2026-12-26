from itertools import combinations,product
from fractions import Fraction as F
import json
checks=0;digit_words=0
for B in (3,6,9,12):
 for n in range(1,5):
  if B**n>25000:continue
  words=list(product(range(B),repeat=n))
  for M in range(n+1):
   for S in combinations(range(n),M):
    actual=sum(all(B//3<=w[i]<2*B//3 for i in S) for w in words)
    assert actual==(B//3)**M * B**(n-M)
    # Fractional part explicit on the exact rational grid; use a subset of words independent of position.
    for w in words[::max(1,len(words)//37)]:
     x=sum((F(a,B**(i+1)) for i,a in enumerate(w)),F(0))
     for i in S:
      phase=x*B**i;phase-=int(phase)
      assert (F(1,3)<=phase<F(2,3))==(B//3<=w[i]<2*B//3)
     digit_words+=1
    checks+=1
# Pairwise independent binary family Y_i=dot(u,i) mod2, nonzero i; common complement chance.
pair_cases=[]
for d in range(2,9):
 n=1<<d; ids=range(1,n); values=[sum((x&i).bit_count()%2 for i in ids) for x in range(n)]
 mu=F(sum(values),n);var=F(sum((F(y)-mu)**2 for y in values),n)
 assert mu==F(n-1,2) and var==F(n-1,4)
 zero=F(values.count(0),n);assert zero<=var/mu**2<=F(4,n-1)
 pair_cases.append(dict(d=d,M=n-1,mean=str(mu),variance=str(var),zero_probability=str(zero)))
# k-wise independent polynomial evaluation over F_p. Compare exact central moments and tail bound.
from math import comb,factorial
limited=[]
for p,k in [(3,2),(5,2),(5,4),(7,2),(7,4),(7,6)]:
 r=k//2; mu=F(1);vals=[]
 for co in product(range(p),repeat=k):
  Y=sum(sum(c*pow(x,j,p) for j,c in enumerate(co))%p==0 for x in range(p));vals.append(Y)
 mom=F(sum((F(y)-mu)**k for y in vals),len(vals))
 independent=sum(F(comb(p,y)*(p-1)**(p-y),p**p)*(F(y)-mu)**k for y in range(p+1))
 assert mom==independent
 zero=F(vals.count(0),len(vals));assert zero<=mom<=2*factorial(r)*F(p,2)**r
 limited.append(dict(p=p,k=k,assignments=len(vals),moment=str(mom),zero_probability=str(zero)))
print(json.dumps(dict(limited_independence=limited,mask_cases=checks,exact_grid_controls=digit_words,pairwise=pair_cases),indent=2,sort_keys=True))
