from itertools import product
from random import Random
from collections import Counter
from pathlib import Path
import json
rng=Random(142);checks=Counter()
def rank(rows):
 piv={}
 for x in rows:
  while x:
   k=x.bit_length()-1
   if k in piv:x^=piv[k]
   else:piv[k]=x;break
 return len(piv)
def mult(M,rows):
 out=[]
 for a in M:
  r=0
  for v,x in zip(a,rows):
   if v%2:r^=x
  out.append(r)
 return out
def mat(n,even,shift):
 M=[[int(i==j) for j in range(n)] for i in range(n)]
 if n>1:
  i,j=shift%n,(shift+1)%n;M[i][j]+=1
  if shift%2:M[0],M[-1]=M[-1],M[0]
 if even and n: M[shift%n]=[2*x for x in M[shift%n]]
 return M
for d in range(1,10):
 for _ in range(200):
  rows=[1<<i for i in range(d)];obs=[];loss=0
  for k in range(d-1):
   obs.append(rows[0]);M=mat(d-k-1,rng.randrange(2),rng.randrange(20));loss+=(d-k-1)-rank([sum((x%2)<<j for j,x in enumerate(a)) for a in M]);rows=mult(M,rows[1:])
  obs+=rows;r=rank(obs);assert d-r<=loss
  ker=[e for e in range(1<<d) if all((a&e).bit_count()%2==0 for a in obs)]
  assert len(ker)==1<<(d-r);checks['rank_kernel']+=1
# Actual finite-grid controls: all state row supports fit open half-interval width,
# so negative root carries impossible. Tail map translations depend on current x.
q=12
def admit(X):
 X=list(X);d=len(X);state=0;rows=[1<<i for i in range(d)];obs=[];loss=0
 for k in range(d-1):
  x=X[0];lo=state;hi=state+q//2
  if not lo<x<hi:return None
  b=int(x>=lo+3);obs.append(rows[0]);nn=len(X)-1;M=mat(nn,b,state+x)
  loss+=nn-rank([sum((v%2)<<j for j,v in enumerate(a)) for a in M])
  X=[(sum(v*w for v,w in zip(a,X[1:]))+x+state)%q for a in M]
  rows=mult(M,rows[1:]);state=(state+b)%3
 if not state<X[0]<state+q//2:return None
 obs+=rows;r=rank(obs);assert d-r<=loss
 return r,tuple(obs)
out=[];partial=0
for d in range(1,5):
 U={X:z for X in product(range(q),repeat=d) if (z:=admit(X)) is not None};fibers={}
 for X,(r,R) in U.items():fibers.setdefault(tuple(2*x%q for x in X),[]).append(X)
 for z,V in fibers.items():
  X=V[0];r,R=U[X];assert len(V)==2**(d-r)
  pred={tuple((x+q//2*((e>>i)&1))%q for i,x in enumerate(X)) for e in range(1<<d) if all((a&e).bit_count()%2==0 for a in R)}
  assert set(V)==pred;checks['exact_grid_fibers']+=1;partial+=0<r<d
 assert sum(2**r for r,_ in U.values())==2**d*len(fibers)
 out.append({'dimension':d,'grid_members':len(U),'grid_images':len(fibers)})
assert partial>0
res={'status':'PASS','checks':dict(checks),'partial_rank_fibers':partial,'grid_controls':out,'scope':'finite rank/identity controls; analytic spectral theorem independent'}
Path(__file__).with_name('result.json').write_text(json.dumps(res,indent=2)+chr(10));print(json.dumps(res))
