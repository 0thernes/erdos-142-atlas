from itertools import combinations,product
from pathlib import Path
from pysat.solvers import Glucose3
import json,time

def edges(q):
 pairs=list(combinations(range(q),2)); equivalence={p:q*q+i+1 for i,p in enumerate(pairs)}
 # Use abstract pair sets, encode later.
 def ep(x,y):return tuple(sorted((x%q,y%q)))
 forbid_single=set();forbid_both=set()
 for a,d in product(range(q),range(1,q)):
  if d==q//2:continue
  V=[(a+j*d)%q for j in range(4)]
  eq=[ep(x,y) for x,y in combinations(V,2)]
  for e,f in combinations(eq,2):
   if e[0]==e[1] and f[0]==f[1]:raise ValueError("order2")
   if e[0]==e[1]:forbid_single.add(f)
   elif f[0]==f[1] or e==f:forbid_single.add(e)
   else:forbid_both.add(tuple(sorted((e,f))))
 for a in range(q):forbid_single.add(ep(a,a+q//2))
 for b,l,eps in product(range(q),range(q),(0,1)):
  u=2*l+1
  e=ep(b,b+u);f=ep(b+l+eps,b+l+eps+u)
  if e==f:forbid_single.add(e)
  else:forbid_both.add(tuple(sorted((e,f))))
 return pairs,forbid_single,forbid_both

def build(q,k,carry=True):
 pairs,one,two=edges(q)
 def x(a,c):return a*k+c+1
 E={p:q*k+i+1 for i,p in enumerate(pairs)}
 clauses=[]
 for a in range(q):
  clauses.append([x(a,c) for c in range(k)])
  clauses += [[-x(a,c),-x(a,d)] for c,d in combinations(range(k),2)]
 for (a,b),e in E.items():
  for c in range(k):
   clauses.append([-x(a,c),-x(b,c),e])
   clauses.append([-e,-x(a,c),x(b,c)])
 for p in one:clauses.append([-E[p]])
 for p,r in two:clauses.append([-E[p],-E[r]])
 clauses.append([x(0,0)])
 # Color first-occurrence normalization: any image can be renamed accordingly.
 for a in range(1,q):
  for c in range(1,k):
   clauses.append([-x(a,c)]+[x(b,c-1) for b in range(a)])
 return clauses,x

def verify(c):
 q=len(c)
 assert all(c[a]!=c[(a+q//2)%q] for a in range(q))
 for a,d in product(range(q),range(1,q)):
  if d!=q//2:assert len({c[(a+j*d)%q] for j in range(4)})>=3
 for b,l,eps in product(range(q),range(q),(0,1)):
  u=2*l+1
  assert c[b]!=c[(b+u)%q] or c[(b+l+eps)%q]!=c[(b+l+eps+u)%q]
 return True

out=[]
for q in range(4,34,2):
 start=time.monotonic()
 for k in range(3,min(q,10)+1):
  clauses,x=build(q,k)
  with Glucose3(bootstrap_with=clauses) as s:
   s.conf_budget(30000)
   status=s.solve_limited()
   if status:
    m=set(s.get_model());c=[next(i for i in range(k)if x(a,i) in m)for a in range(q)]
    verify(c)
    out.append({"q":q,"palette":len(set(c)),"map":c,"mixed_parity_colors":len(set(c[::2])&set(c[1::2]))})
    print(out[-1],flush=True)
    break
   print(q,k,"no model (not certified)" if status is False else "budget",flush=True)
 if time.monotonic()-start>60:break
 Path(__file__).with_name("witnesses.json").write_text(json.dumps(out,indent=2)+"\n")
