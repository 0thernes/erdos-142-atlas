from fractions import Fraction as F
from random import Random
import json
rng=Random(142160);checks=0;rows=[]
for d in range(1,25):
 for trial in range(48):
  types=''.join(rng.choice('SE') for _ in range(d));T=[]
  for x in types:
   if x=='S':
    a=F(rng.randrange(1,20),20);b=(1-a)*F(rng.randrange(1,21),20)
    T.append(((F(rng.randrange(1,21),20),a),(F(rng.randrange(1,21),20),b)))
   else:
    a=F(rng.randrange(1,20),20);b=F(rng.randrange(1,20),20)
    T.append((((1-b)*F(rng.randrange(1,21),20),a),((1-a)*F(rng.randrange(1,21),20),b)))
  F0=F1=F(1)
  for x,((l0,h0),(l1,h1)) in reversed(list(zip(types,T))):
   old0,old1=F0,F1
   F0=max(old0/(2*l0),old1/(4*h0));F1=max(old1/(2*l1),old0/(4*h1))
   lam=F(1,2) if x=='S' else F(3,4)
   assert F0*F1>=lam**2*old0*old1;checks+=1
  symmetric=F(1,2)**types.count('S')*F(3,4)**types.count('E')
  assert F0**2>=F(2,9)*symmetric**2
  rows.append(dict(d=d,types=types,ratio_squared=str((F0/symmetric)**2)))
print(json.dumps(dict(geometric_controls=checks,cases=len(rows),minimum_ratio_squared=str(min(F(r['ratio_squared']) for r in rows))),indent=2,sort_keys=True))
