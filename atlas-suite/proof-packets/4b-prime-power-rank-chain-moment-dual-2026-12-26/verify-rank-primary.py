from functools import lru_cache
from itertools import product
from math import prod,isqrt
from random import Random
import json,hashlib
from pathlib import Path
P=[3,7,11,31,59,103]
def bits(s):
 z=0
 for v in s:z|=1<<v
 return z
def tau(p):
 QR={j*j%p for j in range(1,p)}
 out=[bits((i+j)%p for j in QR) for i in range(p)]
 visited=0
 @lru_cache(None)
 def search(S):
  nonlocal visited
  visited+=1
  ans=();s=S
  while s:
   b=s&-s;s^=b;v=b.bit_length()-1
   q=S&out[v] # original S; no numerical-order pruning
   if q.bit_count()+1<=len(ans):continue
   z=(v,)+search(q)
   if len(z)>len(ans):ans=z
  return ans
 w=(0,1)+search(out[0]&out[1])
 assert all((b-a)%p in QR for i,a in enumerate(w) for b in w[i+1:])
 return {'p':p,'tau':len(w),'witness':w,'states':visited}
@lru_cache(None)
def squares(n):return frozenset(x*x%n for x in range(n))
def graph_height_mod(n,S):
 QR=squares(n);S=list(S); edges={a:[b for b in S if b!=a and (b-a)%n in QR] for a in S}
 indeg={a:0 for a in S};height={a:1 for a in S}
 for a in S:
  for b in edges[a]:indeg[b]+=1
 q=[a for a in S if indeg[a]==0]; done=0
 while q:
  a=q.pop();done+=1
  for b in edges[a]:
   height[b]=max(height[b],height[a]+1);indeg[b]-=1
   if indeg[b]==0:q.append(b)
 return max(height.values(),default=0)if done==len(S)else None
def graph_height(p,k,S):return graph_height_mod(p**k,S)
def structural_height(p,k,S):
 if not S:return 0
 if k==0:return 1
 low=sorted({a%p for a in S});h1=graph_height(p,1,low)
 if h1 is None:return None
 if k==1:return h1
 sub=[]
 for a in low:
  heights=[structural_height(p,k-2,[(x-a-p*b)//(p*p)for x in S if x%(p*p)==a+p*b]) for b in range(p)]
  if None in heights:return None
  sub.append(max(heights))
 return sum(sub) if p%4==3 else max(sub)
def exact_small(p,k):
 n=p**k;prof=[0]*(n+1);count=0
 for mask in range(1<<n):
  S=[i for i in range(n)if mask>>i&1]
  g=graph_height(p,k,S);h=structural_height(p,k,S)
  assert g==h
  if g is not None:prof[g]=max(prof[g],len(S));count+=1
 for h in range(1,n+1):prof[h]=max(prof[h],prof[h-1])
 return prof,count
def gen(p,k,h,chain):
 # actual extremizers for arbitrary h
 if k==0:return [0]
 if k==1:return chain[:h] if p%4==3 else chain
 if p%4==1:return [a+p*b+p*p*z for a in chain for b in range(p) for z in gen(p,k-2,h,chain)]
 cap=len(chain)**((k-1)//2)
 h=min(h,cap*len(chain));alloc=[]
 for a in chain:
  t=min(cap,h);h-=t
  if t:alloc.append((a,t))
 return [a+p*b+p*p*z for a,t in alloc for b in range(p) for z in gen(p,k-2,t,chain)]
def crt_tuple(vals,ms):
 m=prod(ms)
 return sum(x*(m//n)*pow(m//n,-1,n)for x,n in zip(vals,ms))%m
def char(p,t):
 t%=p
 return 0 if not t else (1 if t in squares(p) else -1)
out={'taus':[tau(p)for p in P],'small':[]}
for p,k in [(3,1),(3,2),(5,1),(7,1),(11,1),(13,1)]:
 prof,c=exact_small(p,k);out['small'].append({'p':p,'k':k,'acyclic_subsets':c,'profile':prof})
 z=prof[-1]//p**(k//2)
 for h in range(1,len(prof)):
  assert prof[h]==p**(k//2)*(min(h,z)if p%4==3 else z)
# Full rank profile actual extremizers, independent direct modular graph checks.
chains={r['p']:r['witness']for r in out['taus']};chains.update({5:[0,2],13:[0,2,7]})
ext=0;maxsize=0
for p,k in [(3,k)for k in range(1,7)]+[(5,k)for k in range(1,5)]+[(7,k)for k in range(1,4)]+[(11,2),(13,2)]:
 T=len(chains[p]);cap=T**((k+1)//2)
 for h in sorted(set([1,2,3,max(1,cap//2),cap,cap+1])):
  S=gen(p,k,h,chains[p]);assert len(S)==len(set(S)) and all(0<=a<p**k for a in S)
  expected=p**(k//2)*(min(h,cap)if p%4==3 else cap)
  g=graph_height(p,k,S);assert len(S)==expected and g==(min(h,cap)if p%4==3 else 1)
  ext+=1;maxsize=max(maxsize,len(S))
# Actual arithmetic vs recursive height on arbitrary random subsets.
rng=Random(412);random_checks=0
for p,k in [(3,3),(3,4),(5,2),(5,3),(7,2),(7,3),(11,2),(13,2)]:
 n=p**k
 for z in range(500):
  S=rng.sample(range(n),rng.randrange(min(35,n)+1))
  assert graph_height(p,k,S)==structural_height(p,k,S)
  random_checks+=1
# Direct CRT graph check, actual minimum rank height (acyclic iff factors).
crt_checks=0
for ms in [(3,5),(9,5),(3,7),(9,25),(5,7),(3,5,7)]:
 for z in range(100):
  ss=[rng.sample(range(m),rng.randrange(1,min(6,m)+1)) for m in ms]
  h=[graph_height_mod(m,S)for m,S in zip(ms,ss)]
  S=[crt_tuple(t,ms)for t in product(*ss)]
  H=graph_height_mod(prod(ms),S)
  assert H==(None if None in h else 1+sum(t-1 for t in h));crt_checks+=1
# Character correlation independent checks (Paley graph p1 upper).
char_checks=0
for p in [5,13,17,29,37,41,53,61,73,89,97]:
 for a in range(p):
  for b in range(p):
   assert sum(char(p,x-a)*char(p,x-b)for x in range(p))==(p-1 if a==b else -1)
   char_checks+=1
# Reuse exact previous weights, now justified for arbitrary rank profiles.
u,v,L=187,250,47;weights=[14,8,9,8,5,3];assert sum(weights)==L
for p,w in zip(P,weights):
 T=len(chains[p]);assert v*L>u*w
 assert (p*T)**(v*L)<=(p*p)**(u*L)*T**(u*w)
# Verify representative partial-height component comparisons independently.
power_checks=0
for p,w in zip(P,weights):
 T=len(chains[p])
 for m in range(5):
  cap=T**m
  for h in sorted(set([1,max(1,cap//2),cap,cap+1])):
   Q=p**m*min(h,cap);B=p**(2*m)
   assert Q**(v*L)<=B**(u*L)*h**(u*w)
   power_checks+=1
assert u*10**12<v*758076596813
out.update({'extremizer_checks':ext,'max_extremizer_size':maxsize,'random_subset_height_checks':random_checks,
 'CRT_product_height_checks':crt_checks,'Paley_character_correlations':char_checks,'partial_height_power_checks':power_checks,
 'scope':'Exact graph and arithmetic controls; all-scale profile and additive CRT minimal-height proof in note. No actual integer 4b upper or new global lower.'})
print(json.dumps(out,indent=2))

