from math import isqrt
from pathlib import Path
import json
rows=json.loads(Path('witnesses.json').read_text())
edges=pairs=0
for r in rows:
 B,n,p,D,a=r['B'],r['n'],r['p'],r['D'],r['multiplier']; k=(3*B+3)//4
 # State-recursive accepted parent and exact shell, rather than all-word scan.
 W=[(0,0,0)]
 for i in range(n):
  W=[(x+d*B**i,q+d*d,d%2)for x,q,j in W for d in (range(k) if j==0 else range(B-k,B))]
 S={x for x,q,_ in W if q==r['score']}
 assert len(S)==r['sourceSize'] and 2*B**n<p<4*B**n and all(p%q for q in range(2,isqrt(p)+1))
 A={a*x%p for x in S};parent_edges=0;bad=0;removed=set();first=p
 for y in A:
    for x in A:
        z=(2*y-x)%p
        if x>=z or z not in A:continue
        parent_edges+=1;step=min((y-x)%p,(x-y)%p)
        if step<=D:bad+=1;removed.add(y)
 assert parent_edges==r['sourceAP'] and bad==r['badEdges'] and len(removed)==r['removedMidpoints']
 V=A-removed;assert sorted(V)==r['retained'] and len(V)*2>=len(S)
 for y in V:
    for x in V:
        z=(2*y-x)%p
        if x<z and z in V:
            first=min(first,(y-x)%p,(x-y)%p)
 assert first==r['actualFirstBad'] and first>D
 pairs+=len(V)*(len(V)-1)//2;edges+=parent_edges
print(json.dumps(dict(cases=len(rows),source_AP_edges=edges,retained_pair_domain=pairs,status='PASS')))
