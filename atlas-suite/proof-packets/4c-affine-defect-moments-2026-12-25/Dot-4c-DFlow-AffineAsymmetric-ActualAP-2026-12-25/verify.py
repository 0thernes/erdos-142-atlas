from pathlib import Path
from random import Random
from itertools import product
from collections import Counter
import math,json
rng=Random(142)
convchecks=0;energychecks=0;weightchecks=0;actualchecks=0;cases=[]
for p in (11,17,31,61):
  for _ in range(5):
    alpha=rng.randrange(1,p);kappa=rng.randrange(1,p)
    B=set(rng.sample(range(p),rng.randrange(2,p+1)))
    U=set(rng.sample(range(p),rng.randrange(2,p+1)))
    b=len(B);u=len(U);X={kappa*z%p for z in B};Y=U
    F=[sum((t-x)%p in Y for x in X) for t in range(p)]
    rho=[];K=rng.randrange(2,max(3,p//4))
    for h in range(p):
      Xh={x for x in X if (x+h)%p in X};Yh={y for y in Y if (y+h)%p in Y}
      q=len(Xh)*len(Yh);rho.append(q)
      FH=[sum((t-x)%p in Yh for x in Xh) for t in range(p)]
      for t in range(p):
        assert min(F[t],F[(t+h)%p],F[(t+2*h)%p])>=FH[t]
        convchecks+=1
      AP=sum(F[t]*F[(t+h)%p]*F[(t+2*h)%p] for t in range(p))
      assert p*p*AP>=q**3
    assert sum(rho)==sum(v*v for v in F)
    assert p*sum(rho)>=(b*u)**2;energychecks+=1
    W=sum((K-abs(h))*rho[h%p] for h in range(-K+1,K))
    assert p*p*W>=K*K*b*b*u*u
    main_scaled=sum((K-abs(h))*F[t]*F[(t+h)%p]*F[(t+2*h)%p] for h in range(-K+1,K) for t in range(p))
    assert main_scaled*p**8>=K*K*b**6*u**6;weightchecks+=2
    J=range(K,p-K)
    main_inner=sum((K-abs(d))*F[l-d]*F[l]*F[l+d] for l in J for d in range(-K+1,K))
    assert main_scaled-main_inner <=2*K**3*min(b,u)**3
    A={l+p*((alpha*l*l+z)%p) for z in B for r in U for l in [(r+kappa*z)%p]}
    assert len(A)==b*u
    actual=0
    for l,d,z in product(J,range(-K+1,K),B):
      v=(alpha*l*l+z)%p;x=l+p*v
      bm=(z-alpha*d*d+2*alpha*l*d)%p;bp=(z-alpha*d*d-2*alpha*l*d)%p
      cond=bm in B and bp in B and (l-kappa*z)%p in U and (l-d-kappa*bm)%p in U and (l+d-kappa*bp)%p in U
      assert cond==(x in A and x-d in A and x+d in A)
      if cond:actual+=K-abs(d)
      actualchecks+=1
    cases.append(dict(p=p,b=b,u=u,K=K,weighted_rho_scaled=W,weighted_F_AP_scaled=main_scaled,actual_AP_scaled=actual))
p=100000007;assert all(p%d for d in range(2,math.isqrt(p)+1))
K=p//10;b=u=p;Rupper=2+p.bit_length();rootupper=math.isqrt(p)+1
assert 8*K<=p and K>=4*rootupper*Rupper and K>2
actual=(p-2*K)*p*K
assert actual>p*p
out=dict(status='PASS',convolution_pointwise_controls=convchecks,energy_identity_controls=energychecks,integer_weighted_lower_controls=weightchecks,actual_affine_membership_checks=actualchecks,cases=cases,large_full_mask_control=dict(p=p,K=K,delta_B=1,delta_U=1,G_B=1,G_U=1,T=actual))
Path(__file__).with_name('result.json').write_text(json.dumps(out,indent=2)+'\n')
print({k:v for k,v in out.items() if k!='cases'})
