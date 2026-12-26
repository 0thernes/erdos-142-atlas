from pathlib import Path
from fractions import Fraction as F
from itertools import product
from hashlib import sha256
from collections import Counter
import json
e=F(1,7**5);b=F(24,125);q=F(17,2500)
assert b<F(1,5)
reserve=q*q-4*b*e/(1-e)
margin=1-e-5*(1+e)*(b+q)-(1-5*b)*(1+e)/7
assert reserve==F(9489,17506250000)>0
assert margin==F(2452,14706125)>0
# Partial derivative beta = -5(1+e)(1-t); t derivative = -(1-5 beta)(1+e).
for t in [F(0),F(1,7),F(1,49)]:assert -5*(1+e)*(1-t)<0
for beta in [F(0),b]:assert -(1-5*beta)*(1+e)<0
# Exhaustive all subsets of all scalar cubic atoms with up to 7 vertices.
V=list(range(7));controls=0;cases=0
for C in product(range(7),repeat=4):
 val=[sum(a*x**i for i,a in enumerate(C))%7 for x in V]
 for c in set(val):
  W=[x for x in V if val[x]==c];Wset=set(W)
  allap=[tuple((x+i*h)%7 for i in range(5)) for x,h in product(V,repeat=2) if all((x+i*h)%7 in Wset for i in range(5))]
  prop=[a for a in allap if len(set(a))==5]
  assert len(allap)-len(prop)==len(W)
  for mask in range(1<<len(W)):
   B={x for i,x in enumerate(W) if mask>>i&1};cases+=1
   allbad=[sum(a[i] in B for a in allap) for i in range(5)]
   propbad=[sum(a[i] in B for a in prop) for i in range(5)]
   assert all(x-y==len(B) for x,y in zip(allbad,propbad));controls+=5
   assert sum(not any(x in B for x in a) for a in prop)>=len(allap)-sum(allbad)-len(W)+5*len(B)
print(json.dumps(dict(status='PASS',squared_reserve=str(reserve),margin=str(margin),threshold='101/125',subset_cases=cases,role_controls=controls,scope='independent check of exact proper-only subtraction, monotonic worst case and constants; no low-density increment'),indent=2))
