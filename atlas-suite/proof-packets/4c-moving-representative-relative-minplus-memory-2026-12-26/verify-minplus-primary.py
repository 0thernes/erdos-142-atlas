from fractions import Fraction as F
from itertools import product
import json
K=[F(0),F(1,12),F(1,6),F(1,4),F(1,2)]
V=[F(1,6)-r+(F(1,10) if r==F(1,6) else 0) for r in K]
def q(x):
 for a,b,u,v in zip(K,K[1:],V,V[1:]):
  if a<=x<=b:return u+(v-u)*(x-a)/(b-a)
 raise ValueError(x)
def Q(s):
 ts={F(0),s}|{k for k in K if 0<=k<=s}|{s-k for k in K if 0<=s-k<=s}
 return min(q(t)+q(s-t) for t in ts)
cnt=0
for x,y,z in product(K,repeat=3):
 if x+y+z<=F(1,2): assert q(x)+q(y)+q(z)>=0;cnt+=1
for x,y in product(K,repeat=2):
 z=F(1,2)-x-y
 if 0<=z<=F(1,2):assert q(x)+q(y)+q(z)>=0;cnt+=1
n=0
for i in range(61):
 s=F(i,120)
 for j in range(i+1):
  t=F(j,120)
  assert q(t)+q(s-t)>=Q(s);n+=1
assert Q(F(1,3))<=q(F(1,12))+q(F(1,4))==0<2*q(F(1,6))==F(1,5)
print(json.dumps({'exact_feasible_vertex_checks':cnt,'exact_allocation_checks':n,'midpoint_mutation_fails':True,'scope':'continuous relative score min-plus, piecewise-affine rational design'},sort_keys=True))
