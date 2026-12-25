from pathlib import Path
from random import Random
from collections import Counter
from itertools import product
import math,json
rng=Random(142)
apchecks=0;weightchecks=0;mainchecks=0;cases=[]
for p in (11,17,31,61):
 for _ in range(6):
    alpha=rng.randrange(1,p);kappa=rng.randrange(1,p)
    B=set(rng.sample(range(p),rng.randrange(2,p+1)));b=len(B)
    U={-kappa*x%p for x in B}
    K=rng.randrange(2,max(3,p//4))
    if K>=p//2:continue
    J=range(K,p-K);F=[sum((u-kappa*z)%p in U for z in B) for u in range(p)]
    assert sum(F)==b*b and max(F)<=b
    C=Counter((x-y)%p for x,y in product(range(K),repeat=2))
    for d in range(-(p//2),p//2+1):
        assert C[d%p]==max(0,K-abs(d));weightchecks+=1
    # integer weights K*w(d) exactly
    main_full=sum((K-abs(d))*F[(u-d)%p]*F[u]*F[(u+d)%p] for u in range(p) for d in range(-K+1,K))
    main_inner=sum((K-abs(d))*F[u-d]*F[u]*F[u+d] for u in J for d in range(-K+1,K))
    assert main_full*p*p>=K*K*b**6
    assert main_full-main_inner<=2*K**3*b**3
    mainchecks+=2
    A={u+p*((alpha*u*u+z)%p) for z in B for r in U for u in [(r+kappa*z)%p]}
    assert len(A)==b*b
    T=0;nonzero=0
    for u,d,z in product(J,range(-K+1,K),B):
        v=(alpha*u*u+z)%p;x=u+p*v
        bminus=(z-alpha*d*d+2*alpha*u*d)%p;bplus=(z-alpha*d*d-2*alpha*u*d)%p
        r0=(u-kappa*z)%p;rm=(u-d-kappa*bminus)%p;rp=(u+d-kappa*bplus)%p
        condition=(bminus in B and bplus in B and r0 in U and rm in U and rp in U)
        actual=x in A and x-d in A and x+d in A
        assert condition==actual;apchecks+=1
        if actual:T+=K-abs(d);nonzero+=d!=0
    assert (T>K*b*b)==False or nonzero>0
    cases.append(dict(p=p,b=b,K=K,main_full_scaled=main_full,main_inner_scaled=main_inner,weighted_actual_scaled=T,nonzero_APs=nonzero))
# Large full B nonvacuous exact parameter and count control.
p=100000007;assert all(p%d for d in range(2,math.isqrt(p)+1))
b=p;K=p//10;Rupper=2+p.bit_length();sqrtupper=math.isqrt(p)+1
assert 8*K<=p and K>=4*sqrtupper*Rupper and K>2
# all vertices present: every u in J, b, d supported contributes.
actual=(p-2*K)*p*K
assert actual>p*p
out=dict(status='PASS',actual_role_membership_checks=apchecks,triangular_convolution_checks=weightchecks,integer_main_boundary_controls=mainchecks,large_nonvacuous_control=dict(p=p,K=K,G=1,delta_B=1,actual_weighted_AP_count=actual),cases=cases)
Path(__file__).with_name('result.json').write_text(json.dumps(out,indent=2)+'\n')
print({k:v for k,v in out.items() if k!='cases'})
