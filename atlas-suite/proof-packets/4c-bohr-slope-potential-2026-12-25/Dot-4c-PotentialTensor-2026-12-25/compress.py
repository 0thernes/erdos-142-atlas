import json,itertools
from pathlib import Path
from collections import Counter
from fractions import Fraction
from math import lcm
import numpy as np
from scipy.optimize import milp,Bounds,LinearConstraint
p=Path(__file__).parent
data=json.loads((p/'finite.json').read_text())
out=[]
for row in data:
 q,n,order=row['q'],row['n'],[tuple(x) for x in row['order']];m=len(order)
 ix={x:i for i,x in enumerate(order)};edges=[]
 for i,j in itertools.combinations(range(m),2):
  y=tuple((a+b)*pow(2,-1,q)%q for a,b in zip(order[i],order[j]))
  if y in ix:edges.append((i,ix[y],j))
 f=[]
 for i in range(m):
  val=f[-1] if f else 0
  for a,b,c in edges:
   if max(a,b,c)==i:
    assert b!=i
    val=max(val,2*f[b]-f[a if c==i else c]+1)
  f.append(val)
 assert all(f[a]+f[c]-2*f[b]>=1 for a,b,c in edges)
 greedy=list(f)
 mat=[];lb=[]
 for a,b,c in edges:
  v=np.zeros(m+1);v[a]=1;v[c]=1;v[b]=-2;mat.append(v);lb.append(1)
 for i in range(m):
  v=np.zeros(m+1);v[-1]=1;v[i]=-1;mat.append(v);lb.append(0)
 c=np.zeros(m+1);c[-1]=1
 sol=milp(c,integrality=np.ones(m+1),bounds=Bounds(np.zeros(m+1),np.full(m+1,max(greedy) if max(greedy)>0 else 1)),constraints=LinearConstraint(np.array(mat),np.array(lb),np.full(len(lb),np.inf)),options={'time_limit':3})
 if sol.x is not None:
  g=[int(round(x)) for x in sol.x[:m]]
  if min(g)>=0 and all(g[a]+g[c]-2*g[b]>=1 for a,b,c in edges) and max(g)-min(g)<=max(f):
   f=[x-min(g) for x in g]
 assert all(f[a]+f[c]-2*f[b]>=1 for a,b,c in edges)
 hist=Counter({0:1});single=Counter(f);layers={}
 for j in range(1,11):
  nxt=Counter()
  for a,v in hist.items():
   for b,w in single.items():nxt[a+b]+=v*w
  hist=nxt;assert sum(hist.values())==m**j
  if j in [2,5,10]:layers[j]=max(hist.values())
 out.append(dict(q=q,n=n,size=m,greedy_height=max(greedy),integer_height=max(f),integer_potential=f,strict_edges=len(edges),largest_levels=layers,solver_status=int(sol.status),solver_dual_bound=float(sol.mip_dual_bound) if sol.mip_dual_bound is not None else None))
(p/'compressed.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out))
