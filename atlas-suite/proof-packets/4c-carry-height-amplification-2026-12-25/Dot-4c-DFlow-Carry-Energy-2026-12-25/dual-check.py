from fractions import Fraction as F
from itertools import product
from collections import deque
from pathlib import Path
import json
# No SciPy or numpy. Regenerate exact rational constraints of independently
# defined Markov interval LP and verify supplied nonnegative dual weights.
def verts(q,a,b,d,cp):
 lo,hi=2*b+q*cp,2*b+2+q*cp
 V={(x,z) for x,z in product((a,a+1),(d,d+1)) if lo<=x+z<=hi}
 for x,k in product((a,a+1),(lo,hi)):
  z=k-x
  if d<=z<=d+1:V.add((x,z))
 for z,k in product((d,d+1),(lo,hi)):
  x=k-z
  if a<=x<=a+1:V.add((x,z))
 return V
def expected(q,A):
 init=q;E=[[(j,j) for j in range(q) if A[i][j]] for i in range(q)]+[[(j,j) for j in range(q)]]
 st=(init,init,init,0);S={st};todo=deque([st]);tr={}
 while todo:
  a,b,c,k=todo.popleft();out=[]
  for (x,p),(y,t),(z,u) in product(E[a],E[b],E[c]):
   for cp in (-1,0,1):
    if abs(q*cp-(x+z-2*y))<=1:
     v=(p,t,u,cp);out.append((v,x,y,z))
     if v not in S:S.add(v);todo.append(v)
  tr[a,b,c,k]=out
 back={v:[] for v in S}
 for v,es in tr.items():
  for u,*_ in es:back[u].append(v)
 T={v for v in S if v[3]==0};C=set(T);todo=deque(C)
 while todo:
  v=todo.popleft()
  for u in back[v]:
   if u not in C:C.add(u);todo.append(u)
 states=sorted(C);idx={v:i for i,v in enumerate(states)}
 ns=(q+1)*q;k0=3*ns;ei=k0+1;pi=k0+2;nv=pi+len(states)
 rows=set()
 def row(terms,rhs=0):
  D={}
  for i,v in terms:D[i]=D.get(i,F(0))+F(v)
  rows.add((tuple(sorted((i,v) for i,v in D.items() if v)),F(rhs)))
 for old in states:
  a,b,c,k=old
  for new,x,y,z in tr[old]:
   if new not in C:continue
   cp=new[3];aa=a*q+x;bb=b*q+y;cc=c*q+z
   base=[(k0,cp),(ei,int(cp!=0)),(pi+idx[new],1),(pi+idx[old],-1)]
   for X,Z in verts(q,x,y,z,cp):
    Y=F(X+Z-q*cp,2)
    prior=[(F(0),F(0),F(0))] if a==q else [(F(P,q),F(P+R-q*k,2*q),F(R,q)) for P,R in verts(q,a,b,c,k)]
    for PX,PY,PZ in prior:
     row(base+[(aa,-F(X,q)),(bb,2*Y/q),(cc,-F(Z,q)),(ns+aa,-1),(ns+bb,2),(ns+cc,-1),
       (2*ns+aa,-PX*F(X,q)),(2*ns+bb,2*PY*Y/q),(2*ns+cc,-PZ*F(Z,q))])
 # Include exact zero RHS boundary constraints. No need boundedness constraints,
 # because nonzero dual rows using positive-RHS bounds would violate rhs0.
 for v in T:row([(pi+idx[v],-1)])
 row([(pi+idx[st],1)]);row([(ei,-1)])
 return rows,states,ei,nv
R=json.loads(Path('dual.json').read_text(encoding='utf-8'))
for case in R:
 assert case['exact_dual']
 rows,states,ei,nv=expected(case['q'],case['A'])
 assert case['state_order']==[list(v) for v in states] and ei==case['epsilon_index'] and nv==case['nv']
 vec=[F(0)]*nv;rhs=F(0)
 for z in case['rows']:
  key=tuple((i,F(v)) for i,v in z['terms']);b=F(z['rhs']);w=F(z['weight'])
  assert (key,b) in rows and w>0
  for i,v in key:vec[i]+=w*v
  rhs+=w*b
 assert vec==[F(int(i==ei)) for i in range(nv)] and rhs==0
 print('EXACT DUAL PASS',case['q'],case['A'],len(case['rows']),len(rows))
print('INDEPENDENT RATIONAL REPLAY PASS')
