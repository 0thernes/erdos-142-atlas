from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json
# states: low and high interval in units /12, multiplier, shift /4
# template A has root support below half-width with even branch: no negative carry.
# template B: L=(3/12,7/12), H=(9/12,10/12), low identity high -2+1/4;
# sole child forbidden sum =1/4, scalar relation can never occur in mixed branches;
# exact relation closure checked below.
templates=[[(1,4,1,0),(4,6,-2,1)],[(3,7,1,0),(9,10,-2,1)],[(2,5,1,0),(5,8,-1,1)]]
# third template support width1/2, odd only.
q=48
def branch(x,B):
 for l,h,m,t in B:
  if l*q<12*x<h*q:return m,t
 return None
def membership(X,B):
 X=list(X);d=len(X);first=d
 for i in range(d-1):
  b=branch(X[i],B)
  if b is None:return None
  m,t=b
  if m%2==0 and first==d:first=i+1
  X[i+1:]=[(m*x+t*q//4)%q for x in X[i+1:]]
 # terminal (1/12,1/6) in T; triple sum in (1/4,1/2).
 if not q<12*X[-1]<2*q:return None
 return first
def rg(B,c):
 lo=sum(ci*(b[0] if ci>0 else b[1]) for ci,b in zip(c,B))
 hi=sum(ci*(b[1] if ci>0 else b[0]) for ci,b in zip(c,B))
 return lo,hi
# verify exact root/child forbidden relations for B.
B=templates[1];seeds=set()
for rows in product(B,repeat=3):
 lo,hi=rg(rows,(1,1,-2))
 if lo<-12<hi:
  assert tuple(x[2] for x in rows)==(1,1,-2);seeds.add(1)
assert seeds=={1}
for rows in product(B,repeat=3):
 lo,hi=rg(rows,(1,1,1))
 if any(lo<3+12*k<hi for k in range(-2,4)):
  assert all(x[2]==1 for x in rows)
# finite exact memberships and doubling images
out=[];checks=0;nontrivial=0
for idx,B in enumerate(templates):
 for d in [1,2,3]:
  U={X:j for X in product(range(q),repeat=d) if (j:=membership(X,B)) is not None}
  fibers={}
  for X,j in U.items():
   z=tuple(2*x%q for x in X);fibers.setdefault(z,[]).append((X,j))
  for z,V in fibers.items():
   js={j for X,j in V};assert len(js)==1;j=next(iter(js));assert len(V)==2**(d-j);checks+=1;nontrivial+=len(V)>1
   X=V[0][0];assert all(all(Y[t]==X[t] for t in range(j)) for Y,_ in V)
  assert sum(2**j for j in U.values())==2**d*len(fibers)
  out.append({'template':idx,'d':d,'grid_members':len(U),'grid_image':len(fibers)})
# exact continuous matrix arithmetic and budget
for B in templates:
 o=sum(F(h-l,12) for l,h,m,t in B if m%2);e=sum(F(h-l,12) for l,h,m,t in B if not m%2);v=F(1,12);M=o+e
 for d in range(1,20):
  u=2**d*o**(d-1)*v+sum(2**j*o**(j-1)*e*M**(d-1-j)*v for j in range(1,d))
  assert u<=1
assert nontrivial>0
res={'nontrivial_even_fibers':nontrivial,'status':'PASS','half_fiber_checks':checks,'exact_matrix_budgets':57,'finite_restrictions':out,'scope':'analytic mechanism theorem; rational-grid controls only'}
Path(__file__).with_name('result.json').write_text(json.dumps(res,indent=2)+chr(10));print(json.dumps(res))
