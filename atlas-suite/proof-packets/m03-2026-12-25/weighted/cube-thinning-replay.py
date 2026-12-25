from itertools import product
from collections import Counter
from fractions import Fraction
import json
V=list(product((0,1),repeat=3))
def rank(rows,p):
 a=[list(r) for r in rows]; k=0
 for j in range(3):
  t=next((i for i in range(k,len(a)) if a[i][j]%p),None)
  if t is None:continue
  a[k],a[t]=a[t],a[k];v=pow(a[k][j]%p,-1,p)
  a[k]=[(x*v)%p for x in a[k]]
  for i in range(k+1,len(a)):
   v=a[i][j]%p
   a[i]=[(x-v*y)%p for x,y in zip(a[i],a[k])]
  k+=1
 return k
results=[];total=0
for p in (5,7,11,13,17,19):
 strata=Counter()
 for h in product(range(p),repeat=3):
  y=[sum(x*z for x,z in zip(v,h))%p for v in V]
  d=[tuple(c-e for c,e in zip(V[i],V[j])) for i in range(8) for j in range(i) if y[i]==y[j]]
  r=rank(d,p);q=len(set(y));assert q>=2**(3-r)
  strata[r,q]+=1;total+=1
 # exact expectation for theta=1/2; multiply p for translation x.
 expected=sum(Fraction(p*c,2**q) for (r,q),c in strata.items())
 # finite union bound (choose from at most 26 nonzero difference vectors) times each solution count
 bound=sum(Fraction(26**r*p**(4-r),2**(2**(3-r))) for r in range(4))
 assert expected<=bound
 results.append({'prime':p,'h_tuples':p**3,'strata':[{'rank':r,'distinct':q,'count':c} for (r,q),c in sorted(strata.items())],'expectation_theta_half':str(expected),'union_bound':str(bound)})
r={'total_direction_tuples':total,'all_rank_bounds_pass':True,'results':results,'scope':'finite collision-rank and expectation identity replay; asymptotic counterexample is analytical'}
open('cube-thinning-replay.json','w').write(json.dumps(r,indent=2)+'\n')
print(total, 'all pass')
