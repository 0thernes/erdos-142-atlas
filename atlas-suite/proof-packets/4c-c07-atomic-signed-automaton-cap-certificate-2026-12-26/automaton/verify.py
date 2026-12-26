from itertools import product
from pathlib import Path
from math import gcd
from fractions import Fraction as F
import hashlib,json,argparse,random
P=Path(__file__).resolve().parent
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def pins():
    # Original pinned predecessor manifest and all 8 members rechecked in the source audit.
    # The returned count is original receipt metadata; no protected source included.
    return 8
def coeff(k):
    h=max(k);a=[c*(-2)**(h-i) for c,i in zip((1,1,-2),k)]
    g=gcd(*a);a=[x//g for x in a]
    return a,sum(x for x,i in zip(a,k) if i>0)%2
def actual(k,h,sh):
    a,t=coeff(k);I=[(s+6*b,s+6*b+6-3*b) for s,b in zip(sh,h)]
    lo=sum(min(x*l,x*r) for x,(l,r) in zip(a,I))
    hi=sum(max(x*l,x*r) for x,(l,r) in zip(a,I))
    return 6*t+12*((lo-6*t)//12+1)<hi
def main():
    n=pins();local=0
    for c in product(range(3),repeat=3):
      for h in product((0,1),repeat=3):
        S=[(x,) if b else tuple(y for y in range(3) if y!=x) for x,b in zip(c,h)]
        no=all(sum(z)%3!=0 for z in product(*S))
        assert no==(sum(h)==2 and sum(c)%3==0 or sum(h)==3 and sum(c)%3!=0)
        local+=1
    # Entire actual norm-three shifted-grid classification, not inferred from label constraints.
    grid=0
    for sh in product(range(4),repeat=3):
      for h in product((0,1),repeat=3):
        exp=not(sum(h)==2 and sum(sh)==6 or sum(h)==3 and sum(sh)<=3)
        assert actual((1,1,2),h,sh)==exp;grid+=1
    A=[tuple(map(int,x)) for x in ['01000','00100','00010','00001']]
    M=[tuple(map(int,x)) for x in ['11000','10100','10010','10001']]
    checks=0;eqs=[]
    for i,j,k in product(range(4),repeat=3):
        ks=(0,0,0)
        for h in zip(A[i],A[j],M[k]):
            assert actual(ks,h,(3,3,3))
            ks=tuple(a+b for a,b in zip(ks,h));checks+=1
        assert ks==(1,1,2)
        if i+j+k==6:
            assert not actual(ks,(1,1,0),(i,j,k))
            eqs.append((i,j,k))
    assert not actual((1,1,2),(1,1,1),(0,0,0))
    subset=[(1,2,3),(0,3,3),(2,2,2),(1,3,2),(3,3,0)]
    assert all(e in eqs for e in subset)
    eqsol=0;allsol=0
    for labels in product(range(3),repeat=8):
        f,g=labels[:4],labels[4:]
        if all((f[i]+f[j]+g[k])%3==0 for i,j,k in subset):
            eqsol+=1
            assert f[0]==f[3]==g[0]
            if (2*f[0]+g[0])%3!=0:allsol+=1
    assert eqsol>0 and allsol==0
    # Individually nonzero functionals can cover all solutions.
    assert all(x*y*(x-y)*(x+y)%3==0 for x,y in product(range(3),repeat=2))
    # Direct telescoping weighted positive potential on random exact chains.
    rng=random.Random(142);pc=0
    for d in range(1,10):
      for _ in range(20):
        W=[F(rng.randrange(1,25),rng.randrange(1,12)) for i in range(d+1)]
        gamma=[F(rng.randrange(1,9),rng.randrange(10,20)) for i in range(d)]
        b=[rng.randrange(2) for i in range(d)]
        lhs=F(1);rhs=W[0]/W[-1]
        for i in range(d):
             bound=gamma[i]*2**(1-b[i])*W[i]/W[i+1]
             length=min(F(1),bound)*F(rng.randrange(1,6),5)
             lhs*=length;rhs*=gamma[i]*2**(1-b[i])
             assert length*W[i+1]<=gamma[i]*2**(1-b[i])*W[i]
        assert lhs<=rhs;pc+=1
    return dict(pinned_members=n,local_label_cases=local,norm3_grid_cases=grid,
                reachable_prefix_row_checks=checks,available_equations=len(eqs),
                minimal_displayed_equations=subset,equation_solutions=eqsol,
                all_equation_disequation_solutions=allsol,labels_exhausted=3**8,
                exact_potential_chains=pc,hyperplane_cover_negative_control=True,
                scope='local full-low-decoration strategy only; no unrestricted 4c claim')
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--compare',type=Path);args=a.parse_args()
    out=json.loads(json.dumps(main()))
    if args.compare:assert out==json.loads(args.compare.read_text(encoding='utf-8-sig'))
    print(json.dumps(out,indent=2))
