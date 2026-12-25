from fractions import Fraction as F
from itertools import product,combinations
from pathlib import Path
import random,json
r={'q3_pair_alignment_checks':0,'trimmed_visit_controls':0,'circle_direction_controls':0,'quadratic_midpoint_controls':0,'transfer_budget_controls':0}
for d in range(1,6):
 W=list(product(range(3),repeat=d))
 for a,b in combinations(W,2):
  v=tuple(0 if x==y else 1 if (y-x)%3==1 else -1 for x,y in zip(a,b))
  assert any(v)
  X=tuple(F(2*x+1,6) for x in a)
  Y=tuple((x+F(z,3))%1 for x,z in zip(X,v))
  assert Y==tuple(F(2*y+1,6)%1 for y in b)
  r['q3_pair_alignment_checks']+=1
  for delta in (F(0),F(1,20),F(1,10),F(3,25)):
   width=(1-2*delta)/3
   assert 2*width>F(1,2)
   # Both circle visits: interior at midpoint ± quarter visit-width.
   for center,box in ((F(0),a),(F(1,3),b)):
    for t in (center-width/4,center+width/4):
     w=tuple((x+t*z)%1 for x,z in zip(X,v))
     assert all(F(k,3)+delta/3<u<F(k+1,3)-delta/3 for u,k in zip(w,box))
     r['trimmed_visit_controls']+=1
# Exact axis/diagonal grid circle alignment at arbitrary q.
for q in range(2,12):
 for a in product(range(q),repeat=2):
  for v in ((1,0),(0,1),(1,1),(1,-1)):
   center=tuple(F(2*x+1,2*q) for x in a)
   for j in range(q):
    w=tuple((x+F(j*z,q))%1 for x,z in zip(center,v))
    assert w==tuple(F(2*((a[i]+j*v[i])%q)+1,2*q) for i in range(2))
    r['circle_direction_controls']+=1
rng=random.Random(142)
# Piecewise strong convexity midpoint diameter algebra: exact quadratic Hessian.
for _ in range(2000):
 a,b=[F(rng.randrange(-20,21),7) for _ in range(2)]
 u,v=[F(rng.randrange(-20,21),11) for _ in range(2)]
 A=F(rng.randrange(1,10),3);D=F(rng.randrange(1,10),3)
 c=F(rng.randrange(-10,11),5)
 f=lambda x,y:A*x*x+D*y*y+c*x-2*c*y
 assert f(a,b)+f(u,v)-2*f((a+u)/2,(b+v)/2)==(A*(a-u)**2+D*(b-v)**2)/2
 r['quadratic_midpoint_controls']+=1
# Transfer probability budget with rational choices making layer width exact.
for d in (2,4,6):
 for j in (1,2,3,4):
  for t in range(2,7):
   N=t**(d*j);C=2**(d//2);mu=F(1,3)
   eta=F(1,2)*F(1,2)**(1) # replace by exact (2C)^(-2/d) only if integral root chosen
   C=2**(d//2-1);eta=F(1,4*t*t)
   prob=mu**j*(C*(2*eta)**(d//2))**j
   assert prob==mu**j*F(1,2**j*N)
   assert N*mu**j-N*N*prob>=N*mu**j/2
   r['transfer_budget_controls']+=1
Path('verified.json').write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps(r,indent=2));print('EXACT REPLAY PASS')
