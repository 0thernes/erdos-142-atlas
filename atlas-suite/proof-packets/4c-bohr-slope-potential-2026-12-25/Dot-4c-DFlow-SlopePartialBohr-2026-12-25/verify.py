from itertools import product
from random import Random
from fractions import Fraction
from collections import Counter
import json
from pathlib import Path
rng=Random(142); counts=Counter()
for p in [11,17,29,43,61,101,251,503]:
 for alpha in [1,2,p-1]:
  for _ in range(32):
   a,b=rng.sample(range(p),2); t=-alpha*pow((a-b)%p,-1,p)%p
   K=p//10; D=3*p*p//4; ed=[]
   for d in range(1,K+1):
    u=t*d*d%p;e=(a*d+2*alpha*t*d**3)%p
    if K+1<=u<=p-1-K and e<D//p:
     ed.append(frozenset(((a,u-d),(b,u),(a,u+d))))
   assert len(set(ed))==len(ed)
   deg=Counter(x for E in ed for x in E)
   assert all(v<=(4 if x[0]==a else 1) for x,v in deg.items())
   avail=list(ed); matching=[]
   while avail:
    E=avail.pop();matching.append(E); old=len(avail)
    avail=[G for G in avail if G.isdisjoint(E)]
    assert old-len(avail)<=6
   assert len(matching)*7>=len(ed)
   assert sum(map(len,matching))==len(set().union(*matching))
   counts['matching_edges']+=len(matching);counts['pair_witnesses']+=len(ed)
   # coefficient map injective for frequency triple, independent exact check
   for C,E,z in (rng.choices(range(p),k=3) for _ in range(20)):
    coeff=((z*2*alpha*t)%p,(C*t)%p,(E+z*a)%p)
    assert (coeff==(0,0,0))==(C==E==z==0)
    for d in rng.sample(range(p),min(5,p)):
     assert (coeff[0]*d**3+coeff[1]*d*d+coeff[2]*d-C*(t*d*d)-E*d-z*(a*d+2*alpha*t*d**3))%p==0
     counts['phase_identities']+=1
# Positive exact low-mask nonvacuity example, including clipped u=0.
p=10007;M=16;K=p//(8*M);U={u for u in range(p) if min(u,p-u)<=Fraction(p,4)};W={u for u in range(p) if min(u,p-u)<=Fraction(p,16)}
low_count=sum(1 for d in set(range(1,K+1))&W for u in W if K+1<=u<=p-1-K and all(x in U for x in [u-d,u,u+d]))
assert 8*M*M*low_count>=p*K
counts['low_AP_nonvacuity']=low_count
res={'status':'PASS','checks':dict(counts),'scope':'exact finite degree and phase controls plus analytic theorem, no Lean/global coefficient'}
Path(__file__).with_name('result.json').write_text(json.dumps(res,indent=2)+'\n')
print(json.dumps(res))
