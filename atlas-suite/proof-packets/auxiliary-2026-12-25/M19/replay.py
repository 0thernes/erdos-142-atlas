from itertools import combinations
import json,time,hashlib
rows=[]
for n in range(5,23):
 t=time.time(); E=sorted({sum(1<<((a+j*d)%n) for j in range(5)) for a in range(n) for d in range(1,n) if len({(a+j*d)%n for j in range(5)})==5})
 # brute-force all cardinality layers up to first witness; all larger forbidden by hereditary property
 checked=0
 for k in range(n,-1,-1):
  witness=None
  for c in combinations(range(n),k):
   m=sum(1<<x for x in c);checked+=1
   if all(m&e!=e for e in E):witness=list(c);break
  if witness is not None:break
 # independent validation of witness using literal x,d progression check
 W=set(witness); assert not any(len({(a+j*d)%n for j in range(5)})==5 and all((a+j*d)%n in W for j in range(5)) for a in range(n) for d in range(1,n))
 row={'n':n,'exact':k,'witness':witness,'edges':len(E),'tested':checked,'seconds':round(time.time()-t,6)};rows.append(row);print(row,flush=True)
open('cyclic5-extrema.json','w',encoding='utf8').write(json.dumps(rows,indent=2)+'\n')
