from fractions import Fraction as F
from itertools import product
from collections import defaultdict
import json
# Independent one-coordinate quotient-map analysis: exact minimum odd-label separation.
pairs=0
for B in range(2,82,2):
    M=B//2; shift=(M+1)//2 if M%2 else M//2
    bucket=defaultdict(list)
    for x in range(B): bucket[(x//2+shift*(x%2))%M].append(x)
    assert len(bucket)==M
    for xs in bucket.values():
        assert len(xs)==2 and (xs[0]-xs[1])%2
        dist=abs(xs[0]-xs[1])
        assert dist>=M if M%2 else dist>=M-1
        pairs+=1
# Original certificate does NOT imply injectivity for bases divisible by four.
# Even M=10, n=40, endpoints share full and all prefix J; they satisfy strict separation and large-radius gate.
B=20;M=10;n=40
x=(18,)*n;y=(9,)*n;m=F(27,2)
Q=sum((F(a)-m)**2 for a in x)
assert Q==810 and Q>=8*(M-1)**2
assert F(n)>16*Q/(B-1)**2
assert tuple((a//2+M//2*(a%2))%M for a in x)==tuple((a//2+M//2*(a%2))%M for a in y)
# Three-point list bound has strict slack; arithmetic r_M comparison expanded, monotone positive polynomial.
for M in range(10,10000,2):
    assert 32*(M-1)**2-7*(2*M-1)**2>=0
# Weak potentials may fail reducibility at finitely many primes: general odd q lift, composite q included.
primes=(3,5,7,11,13,17,19,23,29)
slices=0;aps=0;bad_slices=0
for q in (3,5,7,9,15):
    for p in primes:
        for t in (F(1,137),F(2,137),F(3,137)):
            S={((t+F(i,p))%1) for i in range(p)}
            u=lambda a:q*a%1
            S={a for a in S if 0<u(a)<F(1,2)}
            # Group by gradient (q constant, so equality same as u).
            G=defaultdict(set)
            for a in S:G[u(a)].add(a)
            bad=set().union(*(v for v in G.values() if len(v)>1))
            if q%p==0:
                assert bad==S
                bad_slices+=1
            else:assert not bad
            for a,b in product(S,repeat=2):
                if a==b:continue
                for mid in (((a+b)/2)%1,((a+b+1)/2)%1):
                    if mid not in S:continue
                    defect=u(a)**2+u(b)**2-2*u(mid)**2
                    assert defect>=0
                    if defect==0:assert u(a)==u(b)==u(mid)
                    aps+=1
            R=S-bad
            assert 2*len(R)<=p+1  # reflection bound in dimension one
            while R:
                z=max(R,key=lambda a:u(a)**2)
                assert not any(a!=b and (a+b-2*z)%1==0 for a,b in product(R,repeat=2))
                R.remove(z)
            slices+=1
print(json.dumps(dict(quotient_pairs=pairs, original_even_div4_noninjective_control=True,
                      large_radius_prefix_two_label_control=True, ratio_checks=4995,
                      weak_grid_slices=slices, bad_prime_slices=bad_slices, weak_ap_checks=aps,
                      status='PASS'), indent=2))
