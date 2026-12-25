import json,itertools
from pathlib import Path
from collections import Counter
p=Path(__file__).parent
data=json.loads((p/'finite.json').read_text())
comp=json.loads((p/'compressed.json').read_text())
checks=Counter()
for row,cr in zip(data,comp):
 q,n,order=row['q'],row['n'],[tuple(x) for x in row['order']]
 ix={x:i for i,x in enumerate(order)};m=len(order); f=cr['integer_potential']; edges=[]
 for i,j in itertools.combinations(range(m),2):
  y=tuple((a+b)*pow(2,-1,q)%q for a,b in zip(order[i],order[j]))
  if y in ix: edges.append((i,ix[y],j))
 assert max(f)-min(f)==cr['integer_height']
 assert len(edges)==cr['strict_edges']
 for i,k,j in edges:
  assert f[i]+f[j]-2*f[k]>=1;checks['integer_defects']+=1
 # Independent coefficient recurrence.
 c=[1]
 for j in range(1,11):
  v=[0]*(len(c)+max(f))
  for a,x in enumerate(c):
   for t in f:v[a+t]+=x
  c=v
  assert sum(c)==m**j
  if j in [2,5,10]:assert max(c)==cr['largest_levels'][str(j)]
  checks['layer_counts']+=1
 if q==5 and n==2:
  # Every integer potential of oscillation <=2 can be translated into {0,1,2}.
  for g in itertools.product(range(3),repeat=m):
   assert any(g[i]+g[j]-2*g[k]<=0 for i,k,j in edges)
   checks['height2_negative_controls']+=1
res={'status':'PASS','checks':dict(checks),'exact_optimum_scope':'height3 is minimal integer height for saved F5^2 size10 witness only; other solver outputs are valid upper heights'}
(p/'compressed-result.json').write_text(json.dumps(res,indent=2)+'\n');print(json.dumps(res))
