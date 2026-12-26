from fractions import Fraction as Q
from itertools import product,combinations
from pathlib import Path
import json,hashlib
# Exact independent polygon proof of the min-plus envelope, not just grid.
K=[Q(0),Q(1,12),Q(1,6),Q(1,4),Q(1,2)]
J=[Q(0),Q(1,6),Q(5,24),Q(1,4),Q(1,2)]
def bump(t):return Q(6,5)*max(Q(0),min(t-Q(1,12),Q(1,4)-t))
def q(t):return Q(1,6)-t+bump(t)
def env(s):return Q(1,3)-s+Q(6,5)*max(Q(0),min(s-Q(1,6),Q(1,4)-s))
vertices=set();cells=0;checks=0
for (a,b),(c,d),(l,r) in product(zip(K,K[1:]),zip(K,K[1:]),zip(J,J[1:])):
 # Polygon rectangle [a,b]×[c,d] intersect l≤x+y≤r.
 inequalities=[(Q(-1),Q(0),-a),(Q(1),Q(0),b),(Q(0),Q(-1),-c),(Q(0),Q(1),d),(Q(-1),Q(-1),-l),(Q(1),Q(1),r)]
 cand=set()
 for (A0,B0,C0),(A1,B1,C1)in combinations(inequalities,2):
  det=A0*B1-A1*B0
  if not det:continue
  x=(C0*B1-C1*B0)/det;y=(A0*C1-A1*C0)/det
  if all(u*x+v*y<=w for u,v,w in inequalities):
   cand.add((x,y))
 if not cand:continue
 cells+=1
 for x,y in cand:
  assert q(x)+q(y)>=env(x+y);vertices.add((x,y));checks+=1
# On each s-piece the stated allocation produces the lower envelope exactly.
def alloc(s,i):
 if i==0:return s/2
 if i==1:return Q(1,12)
 return Q(0)
for i,(l,r) in enumerate(zip(J,J[1:])):
 # Check allocation crosses no q knot in interior except if identically at knot,
 # then endpoint equality and affinity prove equality throughout.
 t0,t1=alloc(l,i),alloc(r,i);u0,u1=l-t0,r-t1
 for a,b in [(t0,t1),(u0,u1)]:
  assert not any(min(a,b)<k<max(a,b)for k in K)
 for s in (l,(l+r)/2,r):
  t=alloc(s,i);assert 0<=t<=s and q(t)+q(s-t)==env(s)
# Triple inequality exact affine support in all cells; verify vertices independently
# via actual rectangle corner and sum-half intersections on clipped 3D box.
triples=set();boxchecks=0
for I in product(list(zip(K,K[1:])),repeat=3):
 cand=set(product(*I))
 for j in range(3):
  others=[i for i in range(3)if i!=j]
  for a,b in product(I[others[0]],I[others[1]]):
   vals=[Q(0)]*3;vals[others[0]]=a;vals[others[1]]=b;vals[j]=Q(1,2)-a-b
   if I[j][0]<=vals[j]<=I[j][1]:cand.add(tuple(vals))
 for x in cand:
  if sum(x)<=Q(1,2):
   assert sum(q(z)for z in x)>=0;triples.add(x);boxchecks+=1
assert env(Q(1,3))==0 and 2*q(Q(1,6))==Q(1,5)
# Actual signed compensated memory, with nonzero kappa, Bh.
comp=0
for a,b in product([Q(i,100)for i in range(1,50)],repeat=2):
 s=a+b
 if s>=Q(1,2):continue
 r=(1+s)/2;h=Q(7,11);B=Q(-2,5);k=Q(3,2)
 lo=lambda z:B*h+k*(Q(1,6)-z)+q(z)
 hi=-2*B*h+2*k*(r-Q(2,3))-env(2*r-1)
 assert lo(a)+lo(b)+hi==q(a)+q(b)-env(s)>=0;comp+=1
print(json.dumps({'status':'PASS','piecewise_envelope_cells':cells,'polygon_vertex_checks':checks,'unique_vertices':len(vertices),'tetrahedron_cell_vertex_checks':boxchecks,'unique_triple_vertices':len(triples),'negative_carry_affine_cancel_controls':comp,'exact_envelope_breakpoints':[str(x)for x in J],'envelope_formula':'1/3-s+(6/5)*max(0,min(s-1/6,1/4-s))','midpoint_mutation_exact':'s=1/3, Q=0, 2q(s/2)=1/5','scope':'Actual relative min-plus compensation sufficient gates only; no rate improvement or Lean.'},indent=2))