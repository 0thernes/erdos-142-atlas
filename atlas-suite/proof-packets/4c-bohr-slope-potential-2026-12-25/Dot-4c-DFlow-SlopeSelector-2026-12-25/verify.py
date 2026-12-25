from random import Random
from collections import Counter
from pathlib import Path
import json
r=Random(142)
checks=Counter(); summary=[]
for p in [5,7,11,17,31,61,101,251,503,1009,4001]:
    hits=0; trials=0; mins=[]
    for alpha in {1,2,p-1}:
      for _ in range(min(200,p*p)):
        a,b=r.sample(range(p),2)
        den=pow((a-b)%p,-1,p)
        D=(p*p*3)//4
        count=0
        for d in range(1,p//10+1):
          u=-alpha*d*d*den%p
          e=(a*d-2*alpha*alpha*d*d*d*den)%p
          vm=(alpha*(u-d)**2+a*(u-d))%p
          v0=(alpha*u*u+b*u)%p
          vp=(alpha*(u+d)**2+a*(u+d))%p
          assert (vp-v0)%p==e and (v0-vm)%p==e
          checks['field_identities']+=1
          if not ((p+3)//4<=u<=3*p//4 and 0<=e<D//p):continue
          s=d+p*e
          xm=u-d+p*vm; x0=u+p*v0; xp=u+d+p*vp
          assert 1<=s<=D and 0<u-d<u<u+d<p
          assert (x0-xm)% (p*p)==s and (xp-x0)%(p*p)==s
          assert len({xm,x0,xp})==3
          assert ((vm-alpha*(u-d)**2)*pow(u-d,-1,p))%p==a
          assert ((v0-alpha*u*u)*pow(u,-1,p))%p==b
          assert ((vp-alpha*(u+d)**2)*pow(u+d,-1,p))%p==a
          checks['actual_AP']+=1;count+=1
        hits+=count>0;trials+=1;mins.append(count)
    summary.append(dict(p=p,trials=trials,positive=hits,min_count=min(mins),D=D))
# Exact conservative proof of a numerical large-scale sufficient example.
# p must be prime; use known Mersenne prime 2^127-1 (trial not needed for
# arithmetic control: separate primality proof by Lucas-Lehmer).
p=2**127-1
s=4
for _ in range(125):s=(s*s-2)%p
assert s==0
D=3*p*p//4
A=(p//10)*(3*p//4-(p+3)//4+1)*(D//p)
# R<91 since ln(2^127)<89; sqrt(2)<2; p^(3/4)<2^96.
E=2*(2**96)*91**3
assert A>E*p*p
res={'status':'PASS','checks':dict(checks),'finite_sample':summary,'large_sufficient_exact_control':{'p':p,'D':D,'main_numerator':A,'main_denominator':p*p,'error_upper':E},'scope':'finite sampled pair controls plus analytic theorem; no Lean/global coefficient'}
Path(__file__).with_name('result.json').write_text(json.dumps(res,indent=2)+'\n')
print(json.dumps(res))
