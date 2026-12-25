from pathlib import Path
import math,json
import sympy as sp
x=sp.symbols('x')
even_checks=0;root_checks=0;cyclotomic_checks=0;diff_checks=0
results={}
primes=[p for p in range(5,150) if sp.isprime(p)]
for ell in range(2,9):
    R=int(sp.resultant(sum(x**j for j in range(ell)),(2-x)**ell-1,x))
    assert R!=0
    results[str(ell)]=str(R)
    for p in primes:
        if p<=ell:continue
        a=1
        if ell%2==0 and (3**ell-1)%p:
            C=a*(1-pow(3,ell,p))*pow(pow(2,ell,p),-1,p)%p
            assert C
            for d in range(1,(p-1)//3+1,2):
                u=(p-d)//2
                assert u-d>=0 and u+d<p
                assert pow(u+d,ell,p)==pow(u,ell,p)
                assert (pow(u,ell,p)-pow(u-d,ell,p))%p==C*pow(d,ell,p)%p
                even_checks+=1
        for h in range(3,ell+1):
            if ell%h or (p-1)%h or R%p==0:continue
            z=next(z for z in range(2,p) if pow(z,h,p)==1 and all(pow(z,i,p)!=1 for i in range(1,h)))
            t=pow(z-1,-1,p);C=(pow(t,ell,p)-pow(t-1,ell,p))%p
            assert C
            poly=sp.Poly(sp.cyclotomic_poly(h,x),x)
            g=poly.degree();coef=[int(poly.nth(j)) for j in range(g+1)]
            for d in range(-p//2,p//2+1):
                u=t*d%p
                if u>p//2:u-=p
                if d or u:
                    Q=sum(coef[j]*(u+d)**j*u**(g-j) for j in range(g+1))
                    assert Q and Q%p==0
                    assert Q*Q<=5**g*(d*d+u*u)**g
                    cyclotomic_checks+=1
            K=p//10
            for d in range(1,K+1):
                u=t*d%p
                if K<=u<=p-1-K:
                    assert 0<=u-d<u+d<p
                    assert pow(u+d,ell,p)==pow(u,ell,p)
                    assert (pow(u,ell,p)-pow(u-d,ell,p))%p==C*pow(d,ell,p)%p
                    root_checks+=1
        for n in range(3,ell+1):
            for h in (1,2,p-1):
                coeff=math.comb(n,n-1)*h%p
                assert coeff!=0
                for z in (0,1,2,p-1):
                    assert (pow(z+h,n,p)-pow(z,n,p))%p==sum(math.comb(n,j)*h**(n-j)*z**j for j in range(n))%p
                    diff_checks+=1
out=dict(status='PASS',even_pair_checks=even_checks,root_pair_checks=root_checks,cyclotomic_integer_checks=cyclotomic_checks,differencing_checks=diff_checks,exact_resultants=results)
Path(__file__).with_name('result.json').write_text(json.dumps(out,indent=2)+'\n')
print(out)
