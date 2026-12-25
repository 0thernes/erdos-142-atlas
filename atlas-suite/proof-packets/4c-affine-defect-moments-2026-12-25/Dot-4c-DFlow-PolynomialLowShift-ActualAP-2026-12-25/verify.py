from pathlib import Path
from random import Random
from itertools import product
import math,json
rng=Random(142)
role=0;degree=0;exception=0;cases=[]
def evalpoly(g,x,p):
    z=0
    for a in reversed(g):z=(z*x+a)%p
    return z
def coeffs(p,g,xi,eta,l,d,a):
    n=len(g)-1;h=[-a*d*d+2*a*l*d,0,-a*d*d-2*a*l*d]
    P=[0]*(n+1)
    for x,e,H,i in zip(xi,eta,h,(-1,0,1)):
        P[0]+=x*H+e*(l+i*d);P[1]+=x
        for j in range(n+1):
            for k in range(j+1):P[k]-=e*g[j]*math.comb(j,k)*pow(H,j-k)
    return [v%p for v in P]
for p in (11,17,31,61):
 for n in (2,3,4,5):
    if n>=p:continue
    a=rng.randrange(1,p);g=[rng.randrange(p) for _ in range(n)]+[rng.randrange(1,p)]
    B=set(rng.sample(range(p),rng.randrange(2,p+1)));U=set(rng.sample(range(p),rng.randrange(2,p+1)))
    A={l+p*((a*l*l+b)%p) for b in B for r in U for l in [(r+evalpoly(g,b,p))%p]}
    assert len(A)==len(B)*len(U)
    K=max(1,p//10);J=range(K,p-K);I=range(1,K+1);T=0
    for l,d,b0 in product(J,I,range(p)):
        v=(a*l*l+b0)%p;x=l+p*v
        bs=[(b0-a*i*i*d*d-2*a*i*l*d)%p for i in (-1,0,1)]
        rs=[(l+i*d-evalpoly(g,z,p))%p for i,z in zip((-1,0,1),bs)]
        cond=all(z in B for z in bs) and all(z in U for z in rs)
        actual=x-d in A and x in A and x+d in A
        assert cond==actual;role+=1;T+=actual
    for trial in range(12):
        xi=[rng.randrange(p) for i in range(3)]
        if trial%3==0:
            eta=[rng.randrange(p) for i in range(3)]
        elif trial%3==1:
            m=rng.randrange(p);z=rng.randrange(p);eta=[m,(-m-z)%p,z]
        else:
            m=rng.randrange(1,p);eta=[m,(-2*m)%p,m]
        if not any(eta):continue
        bad=0
        for l,d in product(J,I):
            P=coeffs(p,g,xi,eta,l,d,a)
            E=sum(eta)%p
            assert P[n]==(-g[n]*E)%p
            if E:assert P[n]!=0
            else:
                h=[-a*d*d+2*a*l*d,0,-a*d*d-2*a*l*d]
                v=(-n*g[n]*sum(e*y for e,y in zip(eta,h))+(sum(xi) if n==2 else 0))%p
                assert P[n-1]==v
                if not v:bad+=1
            # Independently evaluate polynomial expansion at sample b.
            for b0 in (0,1,p-1):
                bs=[(b0-a*i*i*d*d-2*a*i*l*d)%p for i in (-1,0,1)]
                direct=sum(z*y for z,y in zip(xi,bs))+sum(e*(l+i*d-evalpoly(g,z,p)) for e,i,z in zip(eta,(-1,0,1),bs))
                assert evalpoly(P,b0,p)==direct%p
                degree+=1
        assert bad<=K+2*p;exception+=1
    cases.append(dict(p=p,n=n,K=K,B=len(B),U=len(U),actual_APs=T))
# Large full mask check for n=2: exact conservative parameter inequality
# using integer upper bounds, no huge arrays.
p=1000000007;K=p//10
# E_n <= 2K p^2/sqrt(p)+(K+2p)p; E_lin <= p^2 sqrt(p) R^2.
# Bound sqrt(p) by integer lower/upper separately.
lo=math.isqrt(p);hi=lo+1;R=2+p.bit_length()
main=(p-2*K)*K*p
error_upper=2*K*p*p//lo+1+(K+2*p)*p+p*p*hi*R*R
assert main>error_upper
out=dict(status='PASS',actual_nonlinear_membership_checks=role,exact_phase_degree_checks=degree,exception_count_controls=exception,cases=cases,large_full_control=dict(p=p,K=K,n=2,main=main,error_upper=error_upper))
Path(__file__).with_name('result.json').write_text(json.dumps(out,indent=2)+'\n')
print({k:v for k,v in out.items() if k!='cases'})
