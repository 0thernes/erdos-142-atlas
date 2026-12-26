from fractions import Fraction as Q
from itertools import product
import json,random
# Independent exact constants and all-set F5 fiber incidence.
checks=0
for k in range(1,101):
 e=Q(k,10000); assert (1+e)/(1-e)<=1+3*e;assert (3*e+e*e)/(1-e)**2<=4*e; checks+=2
assert Q(49,50)**3>=Q(24,25)**2
assert Q(1,5)<Q(1,4)
for b in [Q(1,k) for k in range(5,501)]:
 for R in [1,2,5,10]:
  for z in [Q(1,2),Q(1,7),Q(2,3)]:
   # Sufficient size bound independently implies each s tail bound.
   N=5*(4/(b*z*z))**R
   for s in range(1,R+1): assert 5/N*(2/b)**s<=(z*z/2)**s;checks+=1
rng=random.Random(142);inc=0
for n in [1,2]:
 V=list(product(range(5),repeat=n)); N=len(V)
 add=lambda x,y:tuple((a+b)%5 for a,b in zip(x,y))
 zero=(0,)*n
 sets=[{x for i,x in enumerate(V) if (mask>>i)&1} for mask in range(2**N)] if n==1 else [{x for x in V if rng.randrange(2)} for _ in range(20)]
 for A in sets:
  B={h:{x for x in A if add(x,h) in A} for h in V}
  assert sum(map(len,B.values()))==len(A)**2
  total=0; rest=0
  for h in V:
   for k in V:
    m=sum(add(x,h) in B[k] for x in B[h]);total+=m
    if h!=zero and k not in {zero,h,tuple((-a)%5 for a in h)}:rest+=m
  assert total==len(A)**3;assert total-rest<=4*N*N;inc+=1
print(json.dumps({'rational_inequality_checks':checks,'set_identity_cases':inc,'scope':'supporting scalar and actual mixed incidence controls; abstract existence proof reviewed analytically, not Lean'},indent=2))