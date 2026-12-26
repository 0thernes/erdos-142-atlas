from fractions import Fraction as F
from random import Random
from math import isqrt
from itertools import product
from collections import Counter
import json
rng=Random(20261226)
# Independent exact central completion at extreme and middle integer centers.
def four(r):
    # Parity-scaled remainder. Build pair sum table using only unordered summands.
    tab={}
    for a in range(isqrt(r)+1):
        for b in range(a,isqrt(r-a*a)+1):
            tab[a*a+b*b]=(a,b)
    for s,(a,b) in tab.items():
        if r-s in tab:return (a,b,*tab[r-s])
    raise AssertionError
def test(B,m,upper):
    n=96;D=max(m,B-1-m);p=[rng.randrange(2) for _ in range(n)]
    p[:4]=[0,0,0,1];q=p[:];q[1],q[3]=q[3],q[1]
    # Actual rank-3 hash with equal column vectors on swapped positions, arbitrary elsewhere.
    h=[rng.randrange(8) for _ in p];h[1]=h[3]
    def H(v):
        a=0
        for x,y in zip(v,h):
            if x:a^=y
        return a
    assert H(p)==H(q)
    # Arbitrary nonlinear label depending on a symmetric function of the changed pair.
    G=lambda v:(sum(v[4:])*sum(v[4:])+(v[1]*v[3])*5+v[0]*v[2])%13
    assert G(p)==G(q)
    a=0;b=B//2;u=1;v=2
    X=[b,u,a,v];Y=[a,v,b,u];Z=[b,v,a,u]
    assert [x%2 for x in X]==q[:4] and [x%2 for x in Y]==p[:4]==[x%2 for x in Z]
    A=sum((x-m)**2 for x in Y)
    Q=(n*D**2-n*B**2//10 if upper else n*B**2//10)
    Q-= (Q-sum(x!=m%2 for x in p))%4
    rem=Q-A;P=p[4:];N=len(P)
    keep=[i for i,x in enumerate(P) if x==m%2][:4];assert len(keep)==4
    amplitudes=[0]*N;free=[i for i in range(N) if i not in keep]
    # Floor sqrt(Q'/(N-4)) exact integer division, then parity.
    root=isqrt(rem//len(free))
    assert root<=D
    for i in free:
        x=root-((root-(P[i]^ (m%2)))%2)
        assert x>=0;amplitudes[i]=x
    R=rem-sum(a*a for a in amplitudes);assert R>=0 and R%4==0
    for i,a in zip(keep,four(R//4)):
        amplitudes[i]=2*a;assert 2*a<=D
    s=1 if B-1-m>=m else -1
    suffix=[m+s*a for a in amplitudes]
    rows=[X+suffix,Y+suffix,Z+suffix]
    assert all(all(0<=x<B for x in row) and sum((x-m)**2 for x in row)==Q for row in rows)
    assert [[x%2 for x in row] for row in rows]==[q,p,p]
    vals=[sum(x*B**i for i,x in enumerate(row)) for row in rows]
    assert vals[0]+vals[2]==2*vals[1] and vals[0]!=vals[2]
    return R
B=2048;R=[]
for m in (0,1,B//2-1,B//2,B-2,B-1):
    for upper in (False,True):R.append(test(B,m,upper))
# Exact centered mean and distance to farthest square, no asymptotic floats.
means=0
for B0 in range(4,101,4):
 for m in range(B0):
    D=max(m,B0-1-m);mean=F(sum((x-m)**2 for x in range(B0)),B0)
    assert mean==F(B0**2-1,12)+(F(B0-1,2)-m)**2
    assert mean>=F(B0**2-1,12) and D**2-mean>=F((B0-1)*(B0-2),6)
    means+=1
# Affine quadratic level support check on random small affine subspaces (including dimensions0,1).
quad=0
for n in range(2,10):
 for d in range(0,n+1):
    for _ in range(12):
        C={0};basis=[]
        for j in range(d):
            b=rng.choice([x for x in range(1<<n) if x not in C]);basis.append(b);C|={b^x for x in C}
        a=rng.randrange(1<<n)
        assert len(C)==1<<d
        levels=Counter((a^x).bit_count()%4 for x in C)
        # first parity bit nonempty affine subspace, dimension d or d-1.
        for bit in (0,1):
            v=sum(k for l,k in levels.items() if l%2==bit)
            if v:
                assert v in (1<<d,1<<(max(0,d-1)))
                for lev,count in levels.items():
                    if lev%2==bit:assert count*4>=v
        quad+=1
print(json.dumps(dict(extreme_and_middle_center_selected_APs=len(R),max_remainder=max(R),
                      exact_mean_checks=means,affine_quadratic_level_systems=quad,status='PASS')))
