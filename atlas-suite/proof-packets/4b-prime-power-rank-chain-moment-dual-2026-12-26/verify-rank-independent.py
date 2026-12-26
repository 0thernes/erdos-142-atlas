import json,hashlib,subprocess,itertools,math,random
from functools import lru_cache
from pathlib import Path
@lru_cache(None)
def squares(n):return {x*x%n for x in range(n)}
# Independent recursive exact normalized tournament search, no pruning.
rr=[]
for p,T,w in zip([3,7,11,31,59,103],[2,3,4,7,9,11],[14,8,9,8,5,3]):
 assert p%4==3 and all(p%d for d in range(2,math.isqrt(p)+1))
 qs=squares(p)-{0}
 @lru_cache(None)
 def rec(U):
  if not U:return 0
  return 1+max(rec(tuple(z for z in U if (z-v)%p in qs)) for v in U)
 U=tuple(v for v in range(p) if v in qs and (v-1)%p in qs)
 actual=2+rec(U);assert actual==T
 assert (p*T)**(250*47)<=(p*p)**(187*47)*T**(187*w)
 rr.append({'p':p,'tau':T,'unpruned_memo_states':rec.cache_info().currsize})
assert sum([14,8,9,8,5,3])==47
# Independent graph representation by bit masks; recursive DFS discovers cycles
# and longest weighted path, rather than topological queue.
@lru_cache(None)
def adjacency(n):return tuple(tuple(j for j in range(n) if j!=i and (j-i)%n in squares(n)) for i in range(n))
def path_capacity(n,weights):
 G=adjacency(n);state=[0]*n;memo=[0]*n
 def v(i):
  if state[i]==1:raise ValueError
  if state[i]==2:return memo[i]
  state[i]=1
  memo[i]=weights[i]+max((v(j) for j in G[i] if weights[j]),default=0)
  state[i]=2;return memo[i]
 try:return max((v(i)for i,w in enumerate(weights)if w),default=0)
 except ValueError:return None
profiles=[];subsets=0
for p,k,T in [(3,1,2),(3,2,2),(5,1,2),(7,1,3),(11,1,4),(13,1,3)]:
 n=p**k;cap=[0]*(n+1);valid=0
 for x in itertools.product((0,1),repeat=n):
  h=path_capacity(n,x);subsets+=1
  if h is not None:cap[h]=max(cap[h],sum(x));valid+=1
 for h in range(1,n+1):
  cap[h]=max(cap[h],cap[h-1]);expected=p**(k//2)*(min(h,T**((k+1)//2)) if p%4==3 else T**((k+1)//2))
  assert cap[h]==expected
 profiles.append({'p':p,'k':k,'valid':valid,'max':cap[-1]})
# Weighted finite widths, independently evaluate exact path length. For half power
# square widths allow exact sqrt; model all real widths via proof, not sampling.
moment=[];vectors=0
for p,k,T,D,choices in [(3,1,2,2,(0,1,2)),(3,2,2,2,(0,1,2)),(5,1,2,3,(0,1,2,3)),(7,1,3,3,(0,1,2,3)),(3,2,2,8,(0,1,4))]:
 n=p**k;mx=[0,0,0,0];count=0
 for x in itertools.product(choices,repeat=n):
  vectors+=1;h=path_capacity(n,x)
  if h is None or h>D:continue
  count+=1;y=[sum(w>0 for w in x),sum(x),sum(w*w for w in x),sum(math.isqrt(w) for w in x)]
  mx=[max(a,b)for a,b in zip(mx,y)]
 if D!=8:
  q=p**(k//2);t=T**((k+1)//2);assert mx[:3]==([q*t,q*D,q*D*D]if p%4==3 else [q*t,q*t*D,q*t*D*D])
 else:assert mx[3]**2==3**2*2*D
 moment.append({'p':p,'k':k,'D':D,'feasible':count,'maxima':mx})
# Prime valuation square classification direct tests, exhaustive p=3,5 and several larger powers.
sq=0
for p in [3,5,7,11,13]:
 for k in range(1,5):
  n=p**k
  if n>20000:break
  for v in range(1,n):
   x=v;a=0
   while x%p==0:x//=p;a+=1
   assert (v in squares(n))==(a%2==0 and x%p in squares(p));sq+=1
# Actual small CRT product independent transfer via arithmetic modular square relation.
rng=random.Random(823);crt=0
for m,n in [(3,5),(9,5),(3,7),(9,25),(5,7),(7,11)]:
 for i in range(120):
  a=rng.sample(range(m),rng.randrange(1,min(m,6)+1));b=rng.sample(range(n),rng.randrange(1,min(n,6)+1))
  h1=path_capacity(m,[int(x in a)for x in range(m)]);h2=path_capacity(n,[int(x in b)for x in range(n)])
  wt=[int(x%m in a and x%n in b)for x in range(m*n)]
  actual=path_capacity(m*n,wt)
  assert actual==(None if h1 is None or h2 is None else h1+h2-1);crt+=1
# Character correlation all ordered pairs for small primes independently from roots of x^2.
char=0
for p in [5,13,17,29,37]:
 c=[0 if i==0 else 1 if i in squares(p) else -1 for i in range(p)]
 for a in range(p):
  for b in range(p):
   assert sum(c[(x-a)%p]*c[(x-b)%p]for x in range(p))==(p-1 if a==b else -1);char+=1
print(json.dumps({'status':'PASS','tournament_recursion':rr,'subset_controls':subsets,'profiles':profiles,'width_vectors':vectors,'moment':moment,'modular_valuation_checks':sq,'CRT_controls':crt,'character_correlations':char,'scope':'Exact rank and moment profiles, fixed six full Cartesian square-prime-power bases only, no global integer upper or Lean.'},indent=2))