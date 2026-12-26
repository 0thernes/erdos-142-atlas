import random,json
from fractions import Fraction as F
from itertools import product
from collections import defaultdict
delta=F(1,10)
struct=1-4*(delta*F(26,25)**2+F(26,15625))/F(24,25)
err=4*F(11,10)/(120*F(24,25))
assert struct==F(339,625) and err==F(11,288)
assert struct-err==F(90757,180000)>F(1,2)
assert F(26,25)**4+F(26,25)/625<=F(27,25)**4
assert F(26,25)**2*F(27,25)<F(11,10)**2
rng=random.Random(20261226)
clip=0
for alpha in (F(1,10),F(1,4),F(1,2),F(1)):
 vals=[min(F(1),alpha*i/10) for i in range(12)]
 for x in product(vals,repeat=4):
  v=F(1)
  for t in x:v*=t
  assert v>=alpha**4-alpha**3*sum(max(0,alpha-t) for t in x)
  clip+=1
def expectation(A,labels):
 buckets=defaultdict(list)
 for i,l in enumerate(labels):buckets[l].append(i)
 means={l:F(sum(A[i] for i in ix),len(ix)) for l,ix in buckets.items()}
 return [means[l] for l in labels]
energy=0
for N in (5,25,50):
 for _ in range(1000):
  A=[rng.randrange(2) for i in range(N)]
  b=[rng.randrange(5) for i in range(N)];q=[rng.randrange(5) for i in range(N)]
  f=expectation(A,b);g=expectation(A,list(zip(b,q)))
  assert sum(t*t for t in g)-sum(t*t for t in f)==sum((x-y)**2 for x,y in zip(f,g))
  assert sum(f)==sum(A)==sum(g)
  energy+=1
budgets=0
for r in range(1,200):
 C=min(r,(r-1)//2+2)
 for k in range(r):
  assert min(k+1,k//2+2)<=C
  budgets+=1
# Every-slot relative AP condition on independent random quadratic tuples.
def dot(a,b):return sum(x*y for x,y in zip(a,b))%5
def mv(M,y):return tuple(dot(row,y) for row in M)
def qh(M,y):return dot(y,mv(M,y))
def qval(M,l,c,y):return (qh(M,y)+dot(l,y)+c)%5
def deriv(M,l,x,y):return (2*dot(mv(M,x),y)+dot(l,y))%5
def rank(A):
 A=[list(r) for r in A]
 if not A:return 0
 m=len(A);n=len(A[0]);i=0
 for j in range(n):
  u=next((u for u in range(i,m) if A[u][j]%5),None)
  if u is None:continue
  A[i],A[u]=A[u],A[i];v=pow(A[i][j]%5,-1,5)
  A[i]=[x*v%5 for x in A[i]]
  for u in range(i+1,m):
   v=A[u][j]%5;A[u]=[(x-v*y)%5 for x,y in zip(A[u],A[i])]
  i+=1
 return i
slot=0;ker=0;bad=0
for n,d in ((2,1),(3,1),(3,2)):
 V=list(product(range(5),repeat=n))
 for rep in range(10):
  forms=[]
  for a in range(d):
   Z=[[rng.randrange(5) for j in range(n)] for i in range(n)]
   M=[[(Z[i][j]+Z[j][i])%5 for j in range(n)] for i in range(n)]
   l=tuple(rng.randrange(5) for i in range(n));c=rng.randrange(5)
   forms.append((M,l,c))
  labels={x:tuple(qval(M,l,c,x) for M,l,c in forms) for x in V}
  for x in V:
   rows=[tuple((2*a+b)%5 for a,b in zip(mv(M,x),l)) for M,l,c in forms]
   r=rank(rows)
   assert sum(all(dot(row,y)==0 for row in rows) for y in V)==5**(n-r)
   ker+=1
   if r<d:
    assert any(any(z) and all(sum(z[j]*rows[j][i] for j in range(d))%5==0 for i in range(n)) for z in product(range(5),repeat=d))
    bad+=1
   for y in V:
    pred=all(deriv(M,l,x,y)==0 and qh(M,y)==0 for M,l,c in forms)
    for i in range(4):
     actual=all(labels[tuple((a+(j-i)*b)%5 for a,b in zip(x,y))]==labels[x] for j in range(4))
     assert actual==pred
     slot+=1
# Bad derivative union count for all tested pencils by actual linear rank.
union=0
for n,d in ((2,1),(3,1),(3,2)):
 V=list(product(range(5),repeat=n))
 for rep in range(20):
  forms=[]
  for j in range(d):
   Z=[[rng.randrange(5) for j in range(n)] for i in range(n)]
   M=[[(Z[i][j]+Z[j][i])%5 for j in range(n)] for i in range(n)]
   l=tuple(rng.randrange(5) for i in range(n));forms.append((M,l))
  combos=[z for z in product(range(5),repeat=d) if any(z)]
  minrank=min(rank([[sum(z[k]*forms[k][0][i][j] for k in range(d))%5 for j in range(n)] for i in range(n)]) for z in combos)
  actual=sum(rank([tuple((2*a+b)%5 for a,b in zip(mv(M,x),l)) for M,l in forms])<d for x in V)
  assert actual<=len(combos)*5**(n-minrank)
  union+=1
out={"structured_margin":str(struct),"transfer_error":str(err),"final_margin":str(struct-err),"clip_product_controls":clip,"energy_refinement_controls":energy,"rank_budget_controls":budgets,"every_slot_AP_coefficient_controls":slot,"derivative_kernel_controls":ker,"bad_derivative_witnesses":bad,"exception_union_controls":union}

print(json.dumps(out,sort_keys=True))
