from itertools import product
from random import Random
from collections import Counter
from fractions import Fraction
from pathlib import Path
import json
rng=Random(142); checks=Counter()
# Exact half-lift defect equation with rational grid representatives.
for n in [1,2,3,4]:
 K=list(product(range(2),repeat=n))
 for _ in range(400):
  q=rng.choice([3,5,7,9,11])
  y=tuple(rng.randrange(q) for _ in range(n))
  d=tuple(rng.randrange(q) for _ in range(n))
  if not any(d):continue
  x=tuple((a-b)%q for a,b in zip(y,d));z=tuple((a+b)%q for a,b in zip(y,d))
  t=tuple(((a+c-2*b)//q)%2 for a,b,c in zip(x,y,z)) # lifts x/(2q), etc; defect in halves.
  E=[rng.sample(K,rng.randrange(1,len(K)+1)) for _ in range(3)]
  gate=any(tuple(a^b for a,b in zip(k1,k3))==t for k1,k3 in product(E[0],E[2]))
  actual=False
  for k1,k3 in product(E[0],E[2]):
   k2=E[1][0] # center choice does not affect defect modulo 2q
   X=tuple(a+q*k for a,k in zip(x,k1));Y=tuple(a+q*k for a,k in zip(y,k2));Z=tuple(a+q*k for a,k in zip(z,k3))
   good=all((a+c-2*b)%(2*q)==0 for a,b,c in zip(X,Y,Z))
   assert good==(tuple(a^b for a,b in zip(k1,k3))==t)
   actual|=good;checks['lift_identities']+=1
  assert actual==gate
  if len(E[0])>len(K)/2 and len(E[2])>len(K)/2:assert gate;checks['heavy_gate']+=1
# Doubled label translate incidence exact on small groups.
for q,n in [(3,2),(5,2),(7,2),(9,2),(3,3)]:
 G=list(product(range(q),repeat=n));A=[]
 for x in G:
  if not any(all((a-b)%q in [0,1,q-1] for a,b in zip(x,y)) for y in A):A.append(x)
 counts=[sum(tuple((a+b)%q for a,b in zip(x,w)) in A for w in product(range(2),repeat=n)) for x in G]
 assert max(counts)<=1 and sum(counts)==len(A)*2**n<=q**n
 checks['translate_incidence']+=len(G)
res={'status':'PASS','checks':dict(checks),'scope':'analytic continuous proofs and exact finite lift/control; no Lean/global coefficient'}
Path(__file__).with_name('result.json').write_text(json.dumps(res,indent=2)+'\n');print(json.dumps(res))
