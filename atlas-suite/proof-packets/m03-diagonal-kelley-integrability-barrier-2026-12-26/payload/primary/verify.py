from fractions import Fraction as F
from itertools import product
from random import Random
import json,argparse
from pathlib import Path
# exact sufficient dimension calculation, not random-family realization
def dimension(beta,zeta,r,R):
    eps=min(F(1,100),zeta*zeta/8);n=1
    while True:
        N=5**n;C=1+n+n*(n+1)//2;D=r*(n+C+3)
        if n>=12*r and N>=max(100/beta**2,5*(4/(beta*zeta*zeta))**R) and 2*eps**2*beta**2*5**(n-12*r)>=4+3*n+2*(r+1)+3*D and 5*N*eps**2*beta**4/8>=4+6*n and N*beta**4/400>=3:
            return n
        n+=1
budgets=[]
for beta,zeta,r,R in product([F(1,5),F(1,25),F(1,125)],[F(1,4),F(1,10)],[0,2,5],[1,4,8]):
    n=dimension(beta,zeta,r,R);eps=min(F(1,100),zeta*zeta/8);N=5**n
    assert (3*eps+eps**2)/(1-eps)**2<=4*eps
    assert (1+eps)/(1-eps)<=1+3*eps
    for s in range(1,R+1):
        assert (4*eps)**s+F(5,N)*(2/beta)**s<=zeta**(2*s)
    assert (1-F(1,N))*(1-eps)>=F(49,50)
    assert F(49,50)**3>=F(24,25)**2
    assert F(47,50)>F(11,20)
    budgets.append(dict(beta=str(beta),zeta=str(zeta),r=r,R=R,n=n))
# finite line partition test and exact bounded differences on F5^2
V=list(product(range(5),repeat=2));N=len(V);zero=(0,0)
def add(x,y):return tuple((u+v)%5 for u,v in zip(x,y))
def neg(x):return tuple(-u%5 for u in x)
def scalar(c,x):return tuple(c*u%5 for u in x)
def line(h):return {scalar(c,h) for c in range(5)}
def partition(h):
    L=line(h);groups={min(add(x,y) for y in L) for x in V}
    return [tuple(sorted(add(x,y) for y in L)) for x in sorted(groups)]
def counts(B):return {d:sum(add(x,d) in B for x in B) for d in V}
def T(B):
    return sum(x in B[h] and add(x,h) in B[k] for h in V if h!=zero for k in V if k not in {zero,h,neg(h)} for x in V)
rng=Random(3160);B={};pairs=0;diff=0;cross=0
directions=[h for h in V if h!=zero and h<neg(h)]
for h in directions:
    L=line(h);groups=partition(h)
    assert len(groups)==N//5 and len(set(sum((list(z) for z in groups),[])))==N
    # expectation of off-line autocorrelation terms: independent line choices.
    for x,d in product(V,V):
        if d not in L:
            assert not any(x in z and add(x,d) in z for z in groups)
            pairs+=1
    chosen=[rng.choice((None,)+g) for g in groups]
    X={x for x in chosen if x is not None}
    B[h]=X;B[neg(h)]={add(x,h) for x in X}
    assert all(not (X & {add(x,d) for x in X}) for d in L-{zero})
    baseline=counts(X)
    for i,g in enumerate(groups):
        for v in (None,)+g:
            new=(X-{chosen[i]})|({v} if v is not None else set())
            C=counts(new)
            assert all(abs(C[d]-baseline[d])<=4 for d in V)
            diff+=N
base=T(B)
for h in directions:
    old=B[h];new={rng.choice(g) for g in partition(h)}
    B[h]=new;B[neg(h)]={add(x,h) for x in new}
    assert abs(T(B)-base)<=4*N*N
    B[h]=old;B[neg(h)]={add(x,h) for x in old};cross+=1
# Deterministic exact pair-fiber identities for random actual small A; proper AP diagonal.
identities=0
for _ in range(30):
    A={x for x in V if rng.randrange(3)==0}
    D={h:{x for x in A if add(x,h) in A} for h in V}
    assert sum(len(D[h]) for h in V)==len(A)**2
    assert sum(x in D[h] and add(x,h) in D[k] for x,h,k in product(V,V,V))==len(A)**3
    assert sum(x in D[h] and add(x,scalar(2,h)) in D[h] for x,h in product(V,V))==sum(all(add(x,scalar(j,h)) in A for j in range(4)) for x,h in product(V,V))
    identities+=1
result={'dimension_budget_controls':len(budgets),'dimension_examples':budgets[:4]+budgets[-4:],'independent_line_pair_controls':pairs,'line_change_autocorrelation_controls':diff,'direction_family_bounded_difference_controls':cross,'actual_pair_fiber_identity_controls':identities,'scope':'synthetic pair families, not actual 4AP-free sets; no M03 global claim'}
p=argparse.ArgumentParser();p.add_argument('--compare');a=p.parse_args()
if a.compare:assert result==json.loads(Path(a.compare).read_text())
print(json.dumps(result,indent=2))
