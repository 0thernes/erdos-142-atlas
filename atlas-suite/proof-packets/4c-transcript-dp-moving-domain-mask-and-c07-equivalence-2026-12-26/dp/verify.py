from itertools import product
from math import prod
from random import Random
import json
rng=Random(1420310)
def ap(S):return any((a+c)%2==0 and (a+c)//2 in S for a in S for c in S if a<c)
r3={Q:max(len(S) for bits in product((0,1),repeat=Q) if not ap(S:={i for i,b in enumerate(bits) if b})) for Q in range(1,10)}
r3[0]=0

def upper(Q):return min(Q,*(Q//k*r3[k]+r3[Q%k] for k in range(1,10)))
results=[]; partitions=0; intervals_checked=0
for trial in range(300):
 d=rng.randint(1,10);B=[rng.randint(2,6) for _ in range(d)];s=rng.randint(1,4)
 mode=trial%5
 if mode==0:query=[]
 elif mode==1:query=[rng.randrange(d)]*rng.randint(1,25)
 elif mode==2:query=list(range(d))+list(reversed(range(d)))
 elif mode==3:query=list(reversed(range(d)))
 else:query=[rng.randrange(d) for _ in range(rng.randint(1,25))]
 intervals=[(min(a,b)+1,max(a,b)) for a,b in zip(query,query[1:]) if a!=b]
 freq=[[0]*(d+1) for _ in range(d+1)]
 for l,r in intervals:freq[l][r]+=1
 prefix=[[0]*(d+2) for _ in range(d+2)]
 for l in range(d+1):
  for r in range(d+1):prefix[l+1][r+1]=freq[l][r]+prefix[l][r+1]+prefix[l+1][r]-prefix[l][r]
 def weight(p,c):
  if c==d:return 0
  x=prefix[c+1][d+1]-prefix[p+1][d+1]-prefix[c+1][c]+prefix[p+1][c]
  assert x==sum(p<l<=c<=r for l,r in intervals)
  return x
 U={(p,c):upper(prod(B[p:c])) for c in range(1,d+1) for p in range(c)}
 D=[s*s if query else s];prev=[-1]
 for c in range(1,d+1):
  z,p=min((D[p]*U[p,c]*s**weight(p,c),p) for p in range(c));D.append(z);prev.append(p);intervals_checked+=c
 best=None;bestC=None
 for mask in range(1<<(d-1)):
  cuts=[i for i in range(1,d) if mask>>(i-1)&1];boundaries=[0]+cuts+[d]
  crossed=sum(any(l<=c<=r for c in cuts) for l,r in intervals)
  assert crossed==sum(weight(p,c) for p,c in zip(boundaries,boundaries[1:]))
  R=1+crossed if query else 0
  z=s**(R+1)*prod(U[p,c] for p,c in zip(boundaries,boundaries[1:]))
  if best is None or z<best:best,bestC=z,cuts
  partitions+=1
 assert best==D[d]
 C=[];c=d
 while c>0:
  c=prev[c];C.append(c)
 C=sorted(C)
 assert D[d]==D[0]*prod(U[p,c]*s**weight(p,c) for p,c in zip(C,C[1:]+[d]))
 results.append(dict(radices=B,width=s,L=len(query),min_bound=D[d],chosen_cuts=C[1:]))
print(json.dumps(dict(small_r3=r3,cases=results,partitions=partitions,intervals_checked=intervals_checked),sort_keys=True,indent=2))
