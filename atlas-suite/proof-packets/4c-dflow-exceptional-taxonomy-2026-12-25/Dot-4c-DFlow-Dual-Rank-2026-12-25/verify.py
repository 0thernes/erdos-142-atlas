from fractions import Fraction as F
from itertools import product,combinations
from math import factorial,ceil
from pathlib import Path
import random,json
P=Path(__file__).parent
# Exact scalar Fourier tail bound, no trigonometric evaluation.
checks=0
for k in range(1,81):
    order=2*k+2
    for eta in (F(1,8), F(1,3*k**2), F(1,10*k**4)):
        A=F(order)/eta;R=ceil(12*A*A)
        assert A>=1
        tail=2*k*A*(6*A)**(k-1)*(A/R)**(order-1)
        assert 0<tail<1
        checks+=1
# Exact linear algebra utilities
def det(M):
    n=len(M)
    if n==0:return 1
    if n==1:return M[0][0]
    return sum((-1)**i*M[0][i]*det([row[:i]+row[i+1:] for row in M[1:]]) for i in range(n))
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def rankmod2(M,k):
    basis={}
    for row in M:
        v=sum((x&1)<<j for j,x in enumerate(row))
        while v:
            i=v.bit_length()-1
            if i in basis:v^=basis[i]
            else:basis[i]=v;break
    return len(basis)
def centered_dist(x,h,p):
    # distance in units 1/(2p) from x/p to h/2 on circle
    y=(2*x-p*h)%(2*p)
    return min(y,2*p-y)
# Explicit exceptional orbit misses half periods but short return.
# At p=101, a=(1,1), short dual rows include (1,-1).
p=101;a=(1,1);k=2; eta=F(1,100);D=50
dual=[n for n in product(range(-1,2),repeat=k) if any(n) and dot(n,a)%p==0]
rank2=rankmod2(dual,k)
compatible=[h for h in product((0,1),repeat=k) if all(dot(n,h)%2==0 for n in dual)]
hits={}
for h in product((0,1),repeat=k):
    full=[j for j in range(p) if max(F(centered_dist((j*x)%p,z,p),2*p) for x,z in zip(a,h))<=eta]
    trunc=[j for j in range(1,D+1) if j in full]
    assert (h==(0,0) or bool(full)==bool(trunc))
    hits[str(h)]=full
assert compatible==[(0,0),(1,1)] and rank2==1
assert hits[str((0,1))]==[] and hits[str((1,0))]==[] and hits[str((1,1))]
# General exact grid count. Build dual matrix with r independent rows
# annihilating a chosen a modulo small p, verify pivot determinant
# and residue fibers; random orbit cell counts do not certify rate.
rng=random.Random(142);gridchecks=0;fibchecks=0;rankchecks=0;cellidentities=0
for k in (2,3,4):
    for p in (11,17,29):
        for r in range(1,k):
            for _ in range(20):
                # pivot identity, free columns arbitrary bounded ints
                tail=[[rng.randrange(-3,4) for _ in range(k-r)] for _ in range(r)]
                M=[[int(i==j) for j in range(r)]+tail[i] for i in range(r)]
                free=[rng.randrange(p) for _ in range(k-r)]
                if not any(free):free[0]=1
                a=[-dot(row,free)%p for row in tail]+free
                assert all(dot(row,a)%p==0 for row in M)
                # unimodular triangular row changes produce varied determinants
                for i in range(r):
                    c=rng.randrange(1,4)
                    M[i]=[c*x for x in M[i]]
                if r>1:
                    for _ in range(3):
                        i,j=rng.sample(range(r),2); c=rng.choice((-2,-1,1,2))
                        M[i]=[u+c*v for u,v in zip(M[i],M[j])]
                B=[row[:r] for row in M];d=abs(det(B));assert d
                C=1
                for row in M:C*=sum(abs(x) for x in row)+1
                C*=d
                for q in (2,3,4,5,7):
                    cells={tuple((j*x%p)*q//p for x in a) for j in range(p)}
                    assert len(cells)<=C*q**(k-r)
                    residue={tuple(dot(row,j)%q for row in M) for j in cells}
                    assert len(residue)<=C//d
                    for t in range(p):
                        residues=[t*x%p for x in a]
                        cell=tuple(y*q//p for y in residues)
                        u=[F(y*q-p*z,p) for y,z in zip(residues,cell)]
                        for row in M:
                            mu=dot(row,u);mz=dot(row,cell)
                            assert mu.denominator==1 and (mz+mu.numerator)%q==0
                            assert sum(min(0,x) for x in row)<=mu<=sum(max(0,x) for x in row)
                            cellidentities+=1
                    counts={}
                    for x in product(range(q),repeat=r):
                        y=tuple(dot(row,x)%q for row in B)
                        counts[y]=counts.get(y,0)+1
                    assert max(counts.values())<=d;fibchecks+=1
                    gridchecks+=1
                assert rankmod2(M,k)<=r;rankchecks+=1
# Remove synthetic matrix determinant divisibility check from finite p
# asymptotic theorem: test rank-k determinant is 0 mod p whenever all rows dual.
for p in (3,5,7):
    k=2
    for a in product(range(p),repeat=k):
        if not any(a):continue
        R=2
        rows=[n for n in product(range(-R,R+1),repeat=k) if dot(n,a)%p==0]
        for u,v in combinations(rows,2):
            assert det([u,v])%p==0
            rankchecks+=1
out=dict(fourier_tail_rational_checks=checks,exceptional_orbit=dict(p=101,a=[1,1],eta="1/100",compatible=compatible,hits=hits),
         grid_count_checks=gridchecks,pivot_fiber_checks=fibchecks,rank_mod_controls=rankchecks,exact_cell_identities=cellidentities)
(P/"result.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf8")
print(json.dumps(out,indent=2))
