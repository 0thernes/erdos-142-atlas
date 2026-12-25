from collections import Counter
from itertools import product
from pathlib import Path
from random import Random
import math,json
rng=Random(142)
counts=0;unique_controls=0;pool_controls=0;cases=[]
for p in (17,31,43,61):
  for _ in range(5):
    alpha=rng.randrange(1,p)
    B=set(rng.sample(range(p),rng.randrange(p//3,p+1)));b=len(B)
    K=rng.randrange(1,max(2,p//8))
    S={-2*alpha*d*d%p for d in range(1,K+1)}
    assert len(S)==K
    T=sum((x+z-2*y)%p in S for x,y,z in product(B,repeat=3))
    formal=[];actual=[];repeats=0
    for d in range(1,K+1):
      for u in range(p):
        for v in B:
          bm=(v+2*alpha*u*d-alpha*d*d)%p;bp=(v-2*alpha*u*d-alpha*d*d)%p
          if bm not in B or bp not in B:continue
          labels=(bm,v,bp)
          formal.append(labels)
          if len(set(labels))<3:repeats+=1;continue
          if not d<=u<p-d:continue
          vv=(alpha*u*u+v)%p;x=u+p*vv
          y=x-d;z=x+d
          assert (y//p-alpha*(y%p)**2)%p==bm and (z//p-alpha*(z%p)**2)%p==bp
          actual.append((y,x,z,labels));counts+=1
    assert len(formal)==T and len(set(formal))==len(formal)
    assert repeats<=3*b*b
    assert len(actual)>=T-K*(K+1)*b-3*b*b
    assert len({t[3] for t in actual})==len(actual)
    unique_controls+=len(actual)
    parent={u+p*((alpha*u*u+v)%p) for u in range(p) for v in B}
    removed=set(rng.sample(sorted(parent),max(1,b//2)))
    kept=[t for t in actual if not removed.intersection(t[:3])]
    assert len(actual)-len(kept)<=3*K*len(removed)
    F=Counter(tuple(sorted((bb,x%p%3) for bb,x in zip(t[3],t[:3]))) for t in kept)
    assert all(v<=6 for v in F.values())
    assert 6*len(F)>=len(kept)
    L=max((sum(any(bb==b0 for bb,c in key) for key in F) for b0 in B),default=0)
    assert b*L>=3*len(F)
    pool_controls+=1
    cases.append(dict(p=p,b=b,K=K,formal_count=T,actual_distinct=len(actual),retained=len(kept),dedup=len(F),L=L))
# Full B analytic-count control, large enough that the theorem's explicit
# sufficient inequalities are nonvacuous; no huge arrays or loops.
p=100000007;assert all(p%d for d in range(2,math.isqrt(p)+1))
b=p;K=p//32;D=K
Hupper=(math.isqrt(p)+1)*(2+p.bit_length())  # >= sqrt(p)*(2+ln p)
assert K*p>=8*Hupper*p
assert K<=p//10 and 32*K*p<=b*b
# Within each no-wrap midpoint, every residual in full B qualifies.
no_wrap_total=(K*p-K*(K+1))*p
# At most 3p² repeated-label triples over all d, so lower bound below is rigorous.
assert 2*(no_wrap_total-3*p*p)>=K*p*p
# Hypothetical deletion of floor(p²/12) vertices: still enough counted APs.
removed=(p*b)//12
assert 4*(no_wrap_total-3*p*p-3*K*removed)>=K*p*p
out=dict(status='PASS',actual_AP_identity_checks=counts,unique_ordered_triple_checks=unique_controls,arbitrary_pool_dedup_controls=pool_controls,cases=cases,large_closed_form_control=dict(p=p,K=K,Hupper=Hupper,no_wrap_total=no_wrap_total,removed_bound=removed))
Path(__file__).with_name('result.json').write_text(json.dumps(out,indent=2)+'\n')
print({k:v for k,v in out.items() if k!='cases'})
