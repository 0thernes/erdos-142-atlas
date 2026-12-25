from fractions import Fraction as F
from itertools import product,combinations,combinations_with_replacement
from pathlib import Path
import json,re
p=Path(__file__).parent
q=2;cells=list(product(range(q),range(q),range(2)));bits=list(product(range(2),repeat=2));verts=list(product(cells,bits));M=len(cells);N=len(verts)
pairs=list((i,j,a) for i,j in combinations_with_replacement(range(M),2) for a in bits)
def parse_fr(s):
 return [F(int(a),int(b)) for a,b in re.findall(r'Fraction\((-?\d+), (\d+)\)',s)]
def tri(cell):
 i,j,o=cell;x=F(i)-1;y=F(j)-1
 if o==0:return [(0,-1, -y),(1,0,x+1),(-1,1,y-x)]
 return [(-1,0,-x),(0,1,y+1),(1,-1,x-y)]
def linear_solve(A,b):
 n=len(b);a=[[F(x) for x in row]+[F(y)] for row,y in zip(A,b)]
 for j in range(n):
  i=next((i for i in range(j,n) if a[i][j]),None)
  if i is None:return None
  a[i],a[j]=a[j],a[i];t=a[j][j];a[j]=[x/t for x in a[j]]
  for i in range(n):
   if i==j:continue
   t=a[i][j];a[i]=[x-t*y for x,y in zip(a[i],a[j])]
 return tuple(a[i][-1] for i in range(n))
def dot(a,b):return sum(x*y for x,y in zip(a,b))
from collections import Counter
from functools import lru_cache
@lru_cache(None)
def poly(i,j,k,L):
 A=[];b=[]
 for branch,idx in enumerate([i,j,k]):
  for u,v,c in tri(cells[idx]):
   A.append((u,v,u if branch==0 else -u if branch==1 else 0,v if branch==0 else -v if branch==1 else 0))
   b.append(c-dot((u,v),L) if branch==2 else c)
 vs=set()
 for J in combinations(range(9),4):
  x=linear_solve([A[t] for t in J],[b[t] for t in J])
  if x is not None and all(dot(r,x)<=t for r,t in zip(A,b)):vs.add(x)
 assert vs
 centroid=tuple(sum(v[t] for v in vs)/len(vs) for t in range(4))
 assert all(dot(r,centroid)<t for r,t in zip(A,b))
 return A,b
line=json.loads((p/'line-rows.json').read_text())
classes=json.loads((p/'line-classes.json').read_text())['shape_classes']
certs=json.loads((p/'pertriangle-dual-certs.json').read_text())+json.loads((p/'pertriangle-dual-recovery-certs.json').read_text())
assert len(certs)==len(classes)==311 and {x['class_index'] for x in certs}==set(range(311))
key=[((x[0]-1+2*e[0])%4,(x[1]-1+2*e[1])%4,x[2]) for x,e in verts];ix={v:i for i,v in enumerate(key)}
perms=[]
for dx,dy,sw,neg in product(range(4),range(4),range(2),range(2)):
 p0=[]
 for x,y,o in key:
  if neg:x,y,o=-x-1,-y-1,1-o
  if sw:x,y,o=y,x,1-o
  p0.append(ix[((x+dx)%4,(y+dy)%4,o)])
 perms.append(p0)
checks=Counter();orbits=set();eqcols=[6*i+j for i in range(M) for j in [1,3,4,5]];diag=[6*i+j for i in range(M) for j in [0,2]]
for cert in certs:
 shape=cert['shape'];idx=cert['class_index'];assert shape==classes[idx]
 chosen={verts[l] for l in shape['indices']};assert len(chosen)==11
 assert chosen=={(tuple(x),tuple(e)) for x,e in shape['cells']}
 for r in line:
  assert sum(w for x,w in zip(verts,r['weights']) if x in chosen)<=r['bound'];checks['line_inequalities']+=1
 orbit={tuple(sorted(p0[l] for l in shape['indices'])) for p0 in perms}
 assert len(orbit)==shape['orbit_size'] and min(orbit)==tuple(shape['indices'])
 assert not orbit&orbits;orbits|=orbit
 E={i:{e for x,e in chosen if x==z} for i,z in enumerate(cells)}
 total=[F(0)]*(6*M)
 for row in cert['rows']:
  v=F(row['lambda']);assert v>=0
  i,j,k,a,L,point=row['source'];a=tuple(a);L=tuple(map(F,L));point=tuple(map(F,point))
  assert E[k] and any(tuple(x^y for x,y in zip(e,f))==a for e,f in product(E[i],E[j]))
  assert all((L[t]-F(a[t]*q,2))%q==0 for t in [0,1])
  A,b=poly(i,j,k,L);assert all(dot(r,point)<=t for r,t in zip(A,b))
  s0,s1,h0,h1=point;X=[s0+h0,s1+h1];Z=[s0-h0,s1-h1];Y=[s0+L[0],s1+L[1]]
  co=[F(0)]*(6*M)
  for t,w,sign in [(i,X,1),(j,Z,1),(k,Y,-2)]:
   x,y=w
   for u,c in enumerate([x*x,2*x*y,y*y,x,y,F(1)]):co[6*t+u]+=sign*c
  assert co==list(map(F,row['coefficients']))
  total=[x+v*y for x,y in zip(total,co)];checks['source_AP_inequalities']+=1
 assert all(total[j]==0 for j in eqcols) and all(total[j]<=0 for j in diag) and sum(total[j] for j in diag)==-1
 checks['exact_dual_certificates']+=1
out={'status':'PASS','checks':dict(checks),'unique_open_AP_polytopes':poly.cache_info().currsize,'certified_symmetry_classes':len(certs),'distinct_shape_orbit_images':len(orbits),'scope':'sampled enumerated classes only, not complete universe'}
(p/'result.json').write_text(json.dumps(out,indent=2)+chr(10));print(json.dumps(out))
