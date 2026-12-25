from pathlib import Path
from itertools import product,combinations_with_replacement
import json
import numpy as np
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import coo_matrix
out=[]
for q in [8,12,16,24,32,48]:
 # index 2*i for L, 2*i+1 for H. open intervals (i/q,(i+1)/q)
 rows=[];cols=[];data=[];ub=[]
 def add(V,b):
  i=len(ub);ub.append(b)
  for j,v in V.items():rows.append(i);cols.append(j);data.append(v)
 for i in range(q):add({2*i:1,2*i+1:1},1)
 forb=set()
 for i,j in combinations_with_replacement(range(q),2):
  for k in range(q):
   # endpoint sum/2+.5 intersects center cell iff strict interval overlap
   if max(i+j+q,2*k)>=min(i+j+q+2,2*k+2):continue
   for a,b,c in product(range(2),repeat=3):
    if (a,b,c)==(0,0,1):continue
    ls=tuple(sorted(set([2*i+a,2*j+b,2*k+c])))
    # if same root cell selected with opposite colors impossible anyway
    if any(x//2==y//2 and x!=y for x,y in combinations_with_replacement(ls,2)):continue
    forb.add(ls)
 for ls in forb:add(dict.fromkeys(ls,1),len(ls)-1)
 C=coo_matrix((data,(rows,cols)),shape=(len(ub),2*q)).tocsc()
 sol=milp(-np.ones(2*q),integrality=np.ones(2*q),bounds=Bounds(np.zeros(2*q),np.ones(2*q)),constraints=LinearConstraint(C,np.full(len(ub),-np.inf),np.array(ub)),options={'time_limit':10})
 picked={i for i in range(2*q) if sol.x is not None and sol.x[i]>.5}
 assert all(not set(v)<=picked for v in forb)
 rec={'q':q,'selected':len(picked),'measure':len(picked)/q,'status':int(sol.status),'bound':float(-sol.mip_dual_bound) if sol.mip_dual_bound is not None else None,'forbidden':len(forb),'L':[i//2 for i in sorted(picked) if i%2==0],'H':[i//2 for i in sorted(picked) if i%2==1]}
 out.append(rec);print(json.dumps(rec),flush=True);Path(__file__).with_name('result.json').write_text(json.dumps(out,indent=2)+chr(10))
