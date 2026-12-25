from fractions import Fraction as F
from itertools import product,combinations_with_replacement
from collections import Counter
from pathlib import Path
import json
import numpy as np
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import coo_matrix
# q-scaled coords z in [-q/2,q/2], s,h in same scale.
def one(q,i,j,a):
    l1=F(i)-F(q,2);u1=l1+1;l2=F(j)-F(q,2);u2=l2+1
    # Sort endpoints because h^2 invariant.
    l=min(l1,l2); u=l+1; L2=max(l1,l2)
    ans={}
    for k in range(q):
      ly=F(k)-F(q,2);uy=ly+1
      for t in [-1,0,1]:
       shift=F(a*q,2)-t*q
       lo=max((l1+l2)/2,ly-shift);hi=min((u1+u2)/2,uy-shift)
       if lo>=hi:continue # no actual open-cell AP
       if i==j:
        v=min(-2*shift*s-shift*shift for s in [lo,hi])
       else:
        # h_min=max(L2-s,s-u), switch at (L2+u)/2
        br=(L2+u)/2
        cand=[]
        for low,high,root,sign in [(lo,min(hi,br),L2,-1),(max(lo,br),hi,u,1)]:
         if low>high:continue
         center=root+shift
         for s in [low,high,min(max(center,low),high)]:
          h=sign*(s-root)
          cand.append(h*h-2*shift*s-shift*shift)
        v=min(cand)
       ans[k]=min(v,ans.get(k,v))
    return ans

def generate(q,n):
 pts=list(product(range(q),repeat=n)); bits=list(product(range(2),repeat=n))
 verts=list(product(pts,bits)); ix={z:i for i,z in enumerate(pts)}
 tab={(i,j,a):one(q,i,j,a) for i,j,a in product(range(q),range(q),range(2))}
 bad=set()
 for l,r in combinations_with_replacement(range(len(verts)),2):
  x,e=verts[l];z,f=verts[r]
  vals=[tab[x[i],z[i],e[i]^f[i]] for i in range(n)]
  for terms in product(*(a.items() for a in vals)):
   if sum(t[1] for t in terms)<0:
    k=ix[tuple(t[0] for t in terms)]
    bad.add((l,r,k))
 return pts,verts,sorted(bad)

def run(q,n,limit):
 pts,verts,bad=generate(q,n);N=len(verts);M=len(pts)
 row=[];col=[];dat=[];ub=[]
 def add(vals,b):
  i=len(ub);ub.append(b)
  for j,v in vals.items():row.append(i);col.append(j);dat.append(v)
 ix={z:i for i,z in enumerate(pts)}
 for i,(x,e) in enumerate(verts):add({i:1,N+ix[x]:-1},0)
 for l,r,k in bad:
  if l==r:add({l:1,N+k:1},1)
  else:add({l:1,r:1,N+k:1},2)
 C=coo_matrix((dat,(row,col)),shape=(len(ub),N+M)).tocsc()
 obj=np.zeros(N+M);obj[:N]=-1
 sol=milp(obj,integrality=np.ones(N+M),bounds=Bounds(np.zeros(N+M),np.ones(N+M)),constraints=LinearConstraint(C,np.full(len(ub),-np.inf),np.array(ub)),options={'time_limit':limit})
 chosen={i for i in range(N) if sol.x is not None and sol.x[i]>.5}
 Y={ix[verts[i][0]] for i in chosen}
 assert not any(l in chosen and r in chosen and k in Y for l,r,k in bad)
 return {'q':q,'n':n,'selected':len(chosen),'ambient':N,'density':len(chosen)/N,'root':(len(chosen)/N)**(1/n),'bad_constraints':len(bad),'solver_status':int(sol.status),'solver_bound':float(-sol.mip_dual_bound) if sol.mip_dual_bound is not None else None,'selected_cells':[verts[i] for i in sorted(chosen)]}
if __name__=='__main__':
 out=[]
 for q,n,t in [(3,2,10),(4,2,15),(5,2,20),(6,2,30),(3,3,30)]:
  row=run(q,n,t);out.append(row);print(json.dumps(row),flush=True)
  Path(__file__).with_name('result.json').write_text(json.dumps(out,indent=2)+'\n')
