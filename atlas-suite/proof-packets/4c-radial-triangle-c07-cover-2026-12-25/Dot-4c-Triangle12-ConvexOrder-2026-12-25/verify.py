from fractions import Fraction as F
from itertools import product,combinations,combinations_with_replacement
from pathlib import Path
import json,re
p=Path(__file__).parent
q=2;cells=list(product(range(q),range(q),range(2)));bits=list(product(range(2),repeat=2));verts=list(product(cells,bits));M=len(cells);N=len(verts)
pairs=list((i,j,a) for i,j in combinations_with_replacement(range(M),2) for a in bits)
shape=json.loads((p/'line-result.json').read_text())['selected_cells'];chosen={(tuple(x),tuple(e)) for x,e in shape}
assert len(chosen)==12
E={i:{e for x,e in chosen if x==z} for i,z in enumerate(cells)}
for row in json.loads((p/'line-rows.json').read_text()):
 assert sum(w for v,w in zip(verts,row['weights']) if v in chosen)<=row['bound']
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
def verify(name):
 cert=json.loads((p/name).read_text());S=[F(0)]*(3*M);Q=[F(0)]*3;rhs=F(0)
 for row in cert['rows']:
  lam=F(row['lambda']);assert lam>=0
  i,j,k,tr=map(int,row['provenance'][:4]);L=parse_fr(row['provenance'][4]);point=parse_fr(row['provenance'][5]);assert len(L)==2 and len(point)==4
  ii,jj,a=pairs[tr-N-M];assert (ii,jj)==(i,j)
  assert E[k] and any(tuple(x^y for x,y in zip(e,f))==a for e,f in product(E[i],E[j]))
  assert all((L[t]-F(a[t]*q,2))%q==0 for t in [0,1])
  A=[];b=[]
  for branch,idx in enumerate([i,j,k]):
   for u,v,c in tri(cells[idx]):
    A.append((u,v,u if branch==0 else -u if branch==1 else 0,v if branch==0 else -v if branch==1 else 0))
    b.append(c-dot((u,v),L) if branch==2 else c)
  assert all(dot(r,point)<=t for r,t in zip(A,b))
  vs=set()
  for J in combinations(range(9),4):
   x=linear_solve([A[t] for t in J],[b[t] for t in J])
   if x is not None and all(dot(r,x)<=t for r,t in zip(A,b)):vs.add(x)
  assert vs
  centroid=tuple(sum(v[t] for v in vs)/len(vs) for t in range(4))
  assert all(dot(r,centroid)<t for r,t in zip(A,b)) # proves full open feasibility
  s0,s1,h0,h1=point;X=[s0+h0,s1+h1];Z=[s0-h0,s1-h1];Y=[s0+L[0],s1+L[1]]
  co=[F(0)]*(3*M)
  for idx,x,sign in [(i,X,1),(j,Z,1),(k,Y,-2)]:
   for t,xx in enumerate(x+[F(1)]):co[3*idx+t]+=sign*xx
  mat=[X[0]**2+Z[0]**2-2*Y[0]**2,X[0]*X[1]+Z[0]*Z[1]-2*Y[0]*Y[1],X[1]**2+Z[1]**2-2*Y[1]**2]
  assert co==list(map(F,row['coefficients'])) and mat==list(map(F,row['quadratic_matrix']))
  assert -mat[0]-mat[2]==F(row['rhs'])
  S=[x+lam*y for x,y in zip(S,co)];Q=[x+lam*y for x,y in zip(Q,mat)];rhs+=lam*F(row['rhs'])
 assert not any(S) and rhs==F(cert['margin'])
 assert rhs==1
 return {'name':name,'verified_source_inequalities':len(cert['rows']),'affine_sum_zero':True,'quadratic_matrix_sum':[str(x) for x in Q],'identity_Q_contradiction':str(rhs)}

from collections import Counter
base=verify('fixed-line-perQ-cert.json')
cert=json.loads((p/'fixed-line-perQ-cert.json').read_text());atoms=[Counter() for _ in range(M)];mat=[F(0)]*(3*M)
for row in cert['rows']:
 lam=F(row['lambda']);i,j,k,tr=map(int,row['provenance'][:4]);L=parse_fr(row['provenance'][4]);s0,s1,h0,h1=parse_fr(row['provenance'][5])
 X=(s0+h0,s1+h1);Z=(s0-h0,s1-h1);Y=(s0+L[0],s1+L[1])
 for idx,a,sign in [(i,X,1),(j,Z,1),(k,Y,-2)]:
  atoms[idx][a]+=lam*sign
  mat[3*idx]+=lam*sign*a[0]**2;mat[3*idx+1]+=lam*sign*a[0]*a[1];mat[3*idx+2]+=lam*sign*a[1]**2
assert mat==list(map(F,cert['per_triangle_matrix_sum']))
assert all(mat[3*i+1]==0 and mat[3*i]<=0 and mat[3*i+2]<=0 for i in range(M))
assert sum(mat[3*i]+mat[3*i+2] for i in range(M))==-1
trans=json.loads((p/'convex-order-result.json').read_text());seen=set();splits=0;variance=F(0);edges=0
for rec in trans:
 i=rec['triangle'];seen.add(i);A=Counter({x:v for x,v in atoms[i].items() if v>0});B=Counter({x:-v for x,v in atoms[i].items() if v<0})
 row=Counter();col=Counter();mean={a:[F(0),F(0)] for a in A};targets={a:set() for a in A}
 for e in rec['transport']:
  a,b,w=tuple(map(F,e['positive'])),tuple(map(F,e['negative'])),F(e['mass'])
  assert a in A and b in B and w>0
  row[a]+=w;col[b]+=w;mean[a]=[x+w*y for x,y in zip(mean[a],b)];targets[a].add(b)
  variance+=w*sum((x-y)**2 for x,y in zip(a,b));edges+=1
 assert row==A and col==B
 assert all(mean[a]==[v*x for x in a] for a,v in A.items())
 splits+=sum(len(x)>1 for x in targets.values())
assert all(not any(v for v in atoms[i].values()) for i in range(M) if i not in seen)
assert splits>0 and variance==1
out={'status':'PASS','source_inequalities':base['verified_source_inequalities'],'per_triangle_matrix_sum':[str(x) for x in mat],'transported_triangles':len(seen),'transport_edges':edges,'nontrivial_Jensen_splits':splits,'transport_variance':str(variance)}
(p/'result.json').write_text(json.dumps(out,indent=2)+chr(10));print(json.dumps(out))
