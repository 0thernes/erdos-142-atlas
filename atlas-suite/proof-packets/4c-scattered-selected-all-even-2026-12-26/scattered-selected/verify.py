from random import Random
from math import gcd
from fractions import Fraction as F
from itertools import product
import json
rng=Random(20261226)
def reduce_zero(items,g,fn):
    items=list(items)
    while len(items)>=g:
        partial=0;seen={0:0}
        for i,x in enumerate(items):
            partial=(partial+fn(x))%g
            if partial in seen:
                items=items[:seen[partial]]+items[i+1:];break
            seen[partial]=i+1
        else:raise AssertionError('pigeonhole failed')
    return items
residue=0;subgroup=0;minor=0
for g in range(1,52):
 for _ in range(40):
    B=120;m=rng.randrange(B)
    digits=[rng.randrange(B) for i in range(rng.randrange(1,150))]
    a=[rng.randrange(g),rng.randrange(g)]
    scores=lambda x:(x-m)**2
    exc=[(i,x) for i,x in enumerate(digits) if (scores(x)-a[x%2])%g]
    fn=lambda p:(scores(p[1])-a[p[1]%2])%g
    keep=reduce_zero(exc,g,fn)
    assert len(keep)<g and sum(map(fn,keep))%g==sum(map(fn,exc))%g
    Q=sum(map(scores,digits));counts=[sum(x%2==j for x in digits) for j in (0,1)]
    for i,x in keep:Q-=scores(x);counts[x%2]-=1
    assert (Q-sum(c*x for c,x in zip(counts,a)))%g==0
    for l in range(g):assert l*(Q-sum(c*x for c,x in zip(counts,a)))%g==0
    residue+=1
for q in range(1,81):
 for _ in range(15):
    A=[set(rng.randrange(q) for _ in range(rng.randrange(1,q+1))) for j in (0,1)]
    diffs=[x-next(iter(T)) for T in A for x in T]
    g=gcd(q,*diffs)
    U={t for t in range(q) if all(t*d%q==0 for d in diffs)}
    assert U==set(range(0,q,q//g))
    assert all((a+b)%q in U and (a-b)%q in U for a in U for b in U)
    subgroup+=1
for _ in range(4000):
 b0,b1=F(rng.randrange(1,101),100),F(rng.randrange(1,101),100)
 if b0+b1<=1:continue
 eta=F(rng.randrange(0,10),10000);alpha=(b0+b1)/2
 bounds=[min(F(1),(1-b+eta)/b) for b in (b0,b1)]
 weighted=(b0*bounds[0]+b1*bounds[1])/(b0+b1)
 assert weighted<=(1-alpha+eta)/alpha
 minor+=1
# Exact finite scattered AP padding DP; failures retained and not used as theorem proof.
def dp_pad(S,m,parities,R):
    if R<0:return None
    ds=[[x for x in S if x%2==j] for j in (0,1)]
    opts=[[(x,(x-m)**2) for x in T] for T in ds]
    reach=[1];lim=(1<<(R+1))-1
    for p in parities:
      z=0
      for x,a in opts[p]:
       if a<=R:z|=reach[-1]<<a
      reach.append(z&lim)
    if not (reach[-1]>>R&1):return None
    out=[]
    for p,bits in zip(parities[::-1],reach[-2::-1]):
      for x,a in opts[p]:
       if a<=R and bits>>(R-a)&1:
        R-=a;out.append(x);break
      else:raise AssertionError('DP witness error')
    assert R==0
    return out[::-1]
success=0;failure=0;no_orbit=0
for _ in range(160):
 B=rng.choice((32,40,48,64));n=72;S=set(rng.sample(range(B),rng.randrange(B//2+1,B)))
 m=rng.randrange(B)
 a=next(x for x in S if x+B//2 in S);b=a+B//2
 u=next(x for x in S if x+1 in S);v=u+1
 X,Y,Z,W=(b,u,a,v),(a,v,b,u),(b,v,a,u),(a,u,b,v)
 orig=[rng.choice(tuple(S)) for i in range(n)];p=[x%2 for x in orig];Q=sum((x-m)**2 for x in orig)
 G=[j for j in range(n//4) if p[4*j]==p[4*j+2]==a%2 and p[4*j+1]!=p[4*j+3]]
 if len(G)<2:no_orbit+=1;continue
 # Fixed selected parity colour; create a collision, then use original-Q-compatible count.
 col=lambda w:sum((i+1)*w[i]*w[(i+5)%n] for i in range(n))%2
 seen={};p2=None
 for k in range(4):
    w=p[:]
    for i,j in enumerate(G[:2]):
      if k>>i&1:w[4*j+1],w[4*j+3]=w[4*j+3],w[4*j+1]
    t=col(w)
    if t in seen:p2=seen[t];p=w;break
    seen[t]=w
 assert p2 is not None and col(p)==col(p2)
 J=[j for j in G[:2] if p[4*j:4*j+4]!=p2[4*j:4*j+4]]
 frozen=set();ws=[[None]*n for _ in range(3)];A=0
 for j in J:
    T=(X,Y,Z) if [x%2 for x in Y]==p[4*j:4*j+4] else (Y,X,W)
    A+=sum((d-m)**2 for d in T[1])
    for i in range(4):
      frozen.add(4*j+i)
      for w,T0 in zip(ws,T):w[4*j+i]=T0[i]
 tail=[i for i in range(n) if i not in frozen]
 pad=dp_pad(S,m,[p[i] for i in tail],Q-A)
 if pad is None:failure+=1;continue
 for i,d in zip(tail,pad):
  for w in ws:w[i]=d
 assert all(set(w)<=S and sum((x-m)**2 for x in w)==Q and col([x%2 for x in w])==col(p) for w in ws)
 vals=[sum(x*B**i for i,x in enumerate(w)) for w in ws]
 assert vals[0]+vals[2]==2*vals[1] and vals[0]!=vals[2]
 success+=1
print(json.dumps({'exception_residue_checks':residue,'unit_subgroup_checks':subgroup,'weighted_minor_inequality_checks':minor,'scattered_exact_padding_AP_success':success,'scattered_exact_padding_finite_miss':failure,'no_good_orbit_finite_miss':no_orbit,'status':'PASS finite arithmetic controls; misses retained'},indent=2))
