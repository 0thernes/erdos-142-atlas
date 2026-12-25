from fractions import Fraction as F
from itertools import product,combinations
from pathlib import Path
from collections import Counter
import json
from search import one,generate
from pysat.card import CardEnc,EncType
p=Path(__file__).parent;checks=Counter()
def independent(q,i,j,a):
 ans={}
 l=F(i)-F(q,2); m=F(j)-F(q,2)
 for k in range(q):
  y=F(k)-F(q,2)
  for t in [-1,0,1]:
   L=F(a*q,2)-t*q
   # A*s+B*h<=C for x=s+h, z=s-h, y=s+L
   c=[(1,1,l+1),(-1,-1,-l),(1,-1,m+1),(-1,1,-m),(1,0,y+1-L),(-1,0,-y+L)]
   vs=set()
   for (aa,b,c0),(d,e,f0) in combinations(c,2):
    det=aa*e-b*d
    if not det:continue
    v=((c0*e-b*f0)/det,(aa*f0-c0*d)/det)
    if all(A*v[0]+B*v[1]<=C for A,B,C in c):vs.add(v)
   if len(vs)<3:continue
   s=sum(v[0] for v in vs)/len(vs);h=sum(v[1] for v in vs)/len(vs)
   if not all(A*s+B*h<C for A,B,C in c):continue
   def fun(s,h):return h*h-2*L*s-L*L
   val=min(fun(*v) for v in vs)
   for (s,h),(ss,hh) in combinations(vs,2):
    ds=ss-s;dh=hh-h
    if dh:
     T=min(F(1),max(F(0),(L*ds-h*dh)/(dh*dh)))
     val=min(val,fun(s+T*ds,h+T*dh))
   ans[k]=min(val,ans.get(k,val))
 return ans
for q in [3,4,5,6]:
 for i,j,a in product(range(q),range(q),range(2)):
  assert independent(q,i,j,a)==one(q,i,j,a),(q,i,j,a,independent(q,i,j,a),one(q,i,j,a))
  checks['independent_polygon_minima']+=1
res=json.loads((p/'result.json').read_text())
for row in res:
 q,n=row['q'],row['n'];pts,verts,bad=generate(q,n);ix={z:i for i,z in enumerate(pts)};vi={z:i for i,z in enumerate(verts)}
 chosen={vi[(tuple(x),tuple(e))] for x,e in row['selected_cells']};Y={ix[verts[i][0]] for i in chosen}
 assert len(chosen)==row['selected'] and not any(l in chosen and r in chosen and k in Y for l,r,k in bad)
 # trivial baseline: all quotient cells, one fixed half support.
 base={i for i,(x,e) in enumerate(verts) if not any(e)}
 assert len(base)==q**n and not any(l in base and r in base for l,r,k in bad)
 checks['feasible_witnesses']+=2
 if q in [3,4] and n==2:
  target=q*q+1;N=len(verts);M=len(pts)
  clauses=[[-i-1,N+ix[x]+1] for i,(x,e) in enumerate(verts)]
  clauses += [[-l-1,-r-1,-N-k-1] if l!=r else [-l-1,-N-k-1] for l,r,k in bad]
  clauses += CardEnc.atleast(lits=list(range(1,N+1)),bound=target,top_id=N+M,encoding=EncType.seqcounter).clauses
  stored=[list(map(int,l.split()))[:-1] for l in (p/f'q{q}-n{n}-target{target}.cnf').read_text().splitlines() if l and l[0] not in 'pc']
  assert stored==clauses;checks['CNF_clause_replays']+=len(clauses)
out={'status':'PASS','checks':dict(checks)}
(p/'verify-result.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out))
