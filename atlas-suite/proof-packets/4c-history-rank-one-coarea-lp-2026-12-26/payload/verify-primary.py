from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
from math import comb
from random import Random
import json
def lp(d):
 n=d-1;cap=[F(comb(n,h),2**(d+h)) for h in range(d)];cost=[2**(d-h) for h in range(d)]
 rem=F(1);v=[F(0)]*d
 for m in range(n,-1,-1):
  v[m]=min(cap[m],rem/cost[m]);rem-=v[m]*cost[m]
  if rem==0:break
 assert rem==0 and all(0<=x<=y for x,y in zip(v,cap))
 assert sum(x*c for x,c in zip(v,cost))==1
 L=sum(v);lamb=F(1,cost[m])
 dual=lamb+sum(max(F(0),1-lamb*c)*a for a,c in zip(cap,cost))
 assert dual==L
 assert L==sum(cap[m+1:])+(1-sum(cap[h]*cost[h]for h in range(m+1,d)))/cost[m]
 return L,m
small=[];checks=0
for d in range(1,257):
 n=d-1;L,m=lp(d)
 assert L*L*2**(d+1)<=1
 assert L**4*d*2**(2*d)<=F(81,4)
 if d>1:assert L*L*2**(d+1)<1
 c=comb(n,n//2)
 assert c*c*(n+1)<=4**n
 if n:assert 16*n*c*c>=4**n
 if d<=12:small.append(dict(d=d,cutoff=m,optimum=str(L)))
 checks+=1
assert small[0]['optimum']=='1/2' and small[1]['optimum']=='5/16' and small[2]['optimum']=='27/128'
lowchecks=0
for d in range(65,513):
 n=d-1;q=n//2;k=(d.bit_length()-1)//4;hh=q-k
 assert 16*k*k<=n
 assert F(comb(n,hh),comb(n,q))>=F(1,2)
 x=min(F(comb(n,hh),2**(d+hh)),F(1,2**(d-hh)))
 assert x**4*d*2**(2*d)>=F(1,64**4)
 lowchecks+=1
# Binary observation count for arbitrary sequences of invertible or rank-one-deficient tail maps.
# Build as invertible row/column operations on diag(1,...,1,0 or 1), hence promised nullity.
rng=Random(142);binary=0;equal=0
def matrix(m,rankloss):
 rows=[(1<<i) if i<m-rankloss else 0 for i in range(m)]
 for _ in range(20):
  i=rng.randrange(m);j=rng.randrange(m)
  if i==j:continue
  if rng.randrange(2):rows[i]^=rows[j]
  else:
   rows=[r^((1<<j) if r>>i&1 else 0) for r in rows]
 return rows
def apply(rows,x):return sum(((r&x).bit_count()&1)<<i for i,r in enumerate(rows))
for d in range(2,11):
 for _ in range(35):
  labels=[rng.randrange(2) for i in range(d-1)]
  mats=[matrix(m,labels[d-1-m]) for m in range(d-1,0,-1)]
  count=0
  for bits in range(1<<d):
   x=bits;obs=0
   for a in mats:
    obs|=x&1;x=apply(a,x>>1)
   obs|=x&1
   count+=not obs
  assert count<=2**sum(labels);binary+=1;equal+=count==2**sum(labels)
# Numerical caps do not imply negative-carry exclusion: all products use identity tail.
u=F(1,10);mid=F(3,5);e=F(1,100)
assert 0<u-e<u+e<F(1,2) and F(1,2)<mid<F(3,4)
assert (u-e)+(u+e)-2*mid==-1
# Example high volume violates the proven ceiling when the missing safety premise is removed.
d=12;mu=F(1,2)*F(3,4)**(d-1);assert mu**2*2**(d+1)>1
print(json.dumps(dict(status='PASS',exact_lp_depths=checks,small_exact_lp=small,relaxed_single_class_lower_depths=lowchecks,binary_matrix_sequences=binary,binary_equality_cases=equal,negative_carry_countermodel='identity-tail product, volume (3/4)^(d-1)/2, proper negative head carry',scope='Analytic theorem for open history-dependent rank-one architecture; LP lower not physical construction, no global coefficient'),indent=2))
