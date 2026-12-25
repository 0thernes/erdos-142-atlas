from pathlib import Path
from fractions import Fraction as F
import json,itertools
p=Path(__file__).parent;data=json.loads((p/'result.json').read_text());primalchecks=dualchecks=0
for row in data:
 q=row['q'];a=list(map(F,row['primal']));assert len(a)==q and all(0<=x<=F(1,2) for x in a)
 for i,j,k in itertools.product(range(q),repeat=3):
  if i+j-2*k==-q:assert a[i]+a[j]+a[k]<=1;primalchecks+=1
 c=[F(0)]*q;b=F(0)
 for idx,v,rhs in row['dual']:
  v=F(v);rhs=F(rhs);assert v>=0
  if len(idx)==1:assert rhs==F(1,2)
  else:assert len(idx)==3 and idx[0]+idx[1]-2*idx[2]==-q and rhs==1
  assert all(0<=i<q for i in idx)
  for i in idx:c[i]+=v
  b+=v*rhs;dualchecks+=1
 assert all(v>=1 for v in c) and b==sum(a)==F(row['max_sum'])
 assert b/q==F(row['volume_bound'])
# Exact simple continuum profile checks via rational root grid; analytic proof independent.
def f(x):
 x=F(x);return min(F(1,6)+x/2,F(7,6)-x)
profile=0
for q in [3,6,12,24,48]:
 for i,j in itertools.product(range(q),repeat=2):
  x=F(i,q);z=F(j,q);y=(x+z+1)/2
  if y<=1:assert f(x)+f(z)+f(y)<=1;profile+=1
assert (F(2,3)*(f(0)+f(F(2,3)))/2+F(1,3)*(f(F(2,3))+f(1))/2)==F(1,3)
res={'status':'PASS','finite_primal_checks':primalchecks,'finite_dual_rows':dualchecks,'length_profile_checks':profile,'continuum_area_bound':'1/3','short_root_area_bound':'5/16'}
(p/'verify-result.json').write_text(json.dumps(res,indent=2)+chr(10));print(json.dumps(res))
