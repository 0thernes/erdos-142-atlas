from itertools import product,combinations
from fractions import Fraction as F
from math import prod,comb
from pathlib import Path
import random,json
rng=random.Random(142)
r={'moment_sign_checks':0,'root_polynomial_checks':0,'mixed_radix_checksums':0,'VC_checks':0,'syndrome_injection_checks':0,'carry_language_injection_checks':0}
for n in range(1,9):
 for c in product((-1,0,1),repeat=n):
  X=[(i+1,v) for i,v in enumerate(c) if v]
  if not X:continue
  roots=[F(a+b,2) for (a,x),(b,y) in zip(X,X[1:]) if x!=y]
  k=len(roots)
  P=lambda i:prod(F(i)-a for a in roots)
  sg=1 if P(X[0][0])*X[0][1]>0 else -1
  assert all(sg*P(i)*x>0 for i,x in X)
  assert sum(sg*P(i)*x for i,x in X)>0
  r['root_polynomial_checks']+=1
  v=[sum(x*i**j for i,x in X) for j in range(k+1)]
  assert any(v)
  assert any(v[j]%(1+sum(i**j for i in range(1,n+1))) for j in range(k+1))
  r['moment_sign_checks']+=1
def digs(x,B):
 w=[]
 for b in B:w.append(x%b);x//=b
 assert x==0
 return w
for _ in range(2000):
 n=rng.randrange(2,8);B=[rng.randrange(2,9) for _ in range(n)];N=prod(B)
 a=rng.randrange(N);d=rng.randrange((N-1-a)//2+1)
 x,y,z=[digs(a+t*d,B) for t in range(3)]
 c=[0]
 for i in range(n):
  v=c[-1]+x[i]+z[i]-2*y[i];assert v%B[i]==0;c.append(v//B[i])
 assert c[-1]==0 and all(abs(t)<=1 for t in c)
 for j in range(4):
  M=1+sum(i**j for i in range(1,n))
  w=[0]
  for i in range(1,n):w.append((B[i-1]*w[-1]-i**j)%M)
  delta=sum(wi*(xi+zi-2*yi) for wi,xi,yi,zi in zip(w,x,y,z))%M
  assert delta==sum(i**j*c[i] for i in range(1,n))%M
  r['mixed_radix_checksums']+=1
def signs(u,v,ori):
 return [a*(x-y) for a,x,y in zip(ori,u,v) if x!=y]
def changes(s):return sum(a!=b for a,b in zip(s,s[1:]))
def vc(A,n):
 d=0
 for k in range(1,n+1):
  if any(len({tuple(w[i] for i in C) for w in A})==2**k for C in combinations(range(n),k)):d=k
  else:break
 return d
for n in range(1,9):
 universe=list(product((0,1),repeat=n))
 for _ in range(50):
  A=rng.sample(universe,rng.randrange(1,min(len(universe),20)+1))
  ori=[rng.choice((-1,1)) for _ in range(n)]
  k=max((changes(signs(u,v,ori)) for u,v in combinations(A,2)),default=0)
  d=vc(A,n)
  assert d<=k+1 and len(A)<=sum(comb(n,j) for j in range(min(n,k+1)+1))
  r['VC_checks']+=1
  diffs={tuple(a*(x-y) for a,x,y in zip(ori,u,A[0])) for u in A}
  assert len(diffs)==len(A)
  r['carry_language_injection_checks']+=1
  M=rng.randrange(2,23);p=[rng.randrange(M) for _ in range(n)]
  # Choose a family with one member per syndrome (globally separating).
  selected={}
  for u in A:
   v=sum(a*x*w for a,x,w in zip(ori,u,p))%M
   selected[v]=u
  T=list(selected.values())
  assert all(sum(a*(x-y)*w for a,x,y,w in zip(ori,u,v,p))%M for u,v in combinations(T,2))
  assert len(T)<=M
  r['syndrome_injection_checks']+=1
Path('verified.json').write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps(r,indent=2));print('EXACT REPLAY PASS')
