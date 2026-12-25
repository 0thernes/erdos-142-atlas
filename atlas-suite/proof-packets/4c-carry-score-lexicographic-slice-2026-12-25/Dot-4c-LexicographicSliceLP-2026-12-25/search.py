import numpy as np
from scipy.optimize import linprog
from fractions import Fraction as F
from pathlib import Path
import json
out=[]
for q in [2,4,8,16,32,64,128]:
 rows=[];rhs=[];src=[]
 for i in range(q):
  for j in range(i,q):
   if (i+j+q)%2:continue
   k=(i+j+q)//2
   if k>=q:continue
   r=[0]*q;r[i]+=1;r[j]+=1;r[k]+=1;rows.append(r);rhs.append(1);src.append([i,j,k])
 for i in range(q):
  r=[0]*q;r[i]=1;rows.append(r);rhs.append(F(1,2));src.append([i])
 sol=linprog(-np.ones(q),A_ub=np.array(rows,float),b_ub=np.array(rhs,float),bounds=[(0,None)]*q,method='highs')
 dual=[F(float(-x)).limit_denominator(10000000) for x in sol.ineqlin.marginals]
 assert all(x>=0 for x in dual)
 assert all(sum(v*r[j] for v,r in zip(dual,rows))>=1 for j in range(q))
 b=sum(v*r for v,r in zip(dual,rhs));prim=[F(float(x)).limit_denominator(10000000) for x in sol.x]
 assert all(x>=0 for x in prim) and all(sum(x*r for x,r in zip(prim,row))<=z for row,z in zip(rows,rhs)) and sum(prim)==b
 rec={'q':q,'max_sum':str(b),'volume_bound':str(b/q),'float':float(b/q),'primal':[str(x) for x in prim],'dual':[[s,str(v),str(z)] for s,v,z in zip(src,dual,rhs) if v]}
 out.append(rec);print(q,b/q,float(b/q))
Path(__file__).with_name('result.json').write_text(json.dumps(out,indent=2)+chr(10))
