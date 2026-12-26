from collections import defaultdict
from itertools import product,combinations
from fractions import Fraction as F
import json,random

def alteration_controls():
    n=0
    for V in range(1,21):
        for K in range(1,13):
            H=(V*K)//2
            for b in range(1,15):
                for a in range(1,b+1):
                    p=F(a,b)
                    if p*p*K<=F(2,3):
                        assert p*V-p**3*H>=F(2,3)*p*V;n+=1
    return n

def toy():
    bins=0;pairs=0;edges=0
    for B in (4,6,8,10):
        b=B//2
        for n in range(1,5):
            P=B**n;D=defaultdict(set)
            for w in product(range(b),repeat=n):
                v=sum(d*B**i for i,d in enumerate(w));q=sum(d*d for d in w)
                D[q].add(v)
            for C in D.values():
                A={x+e*P for x in C for e in range(3)}
                H=set();K=defaultdict(int)
                for x,z in combinations(sorted(A),2):
                    pairs+=1
                    if (x+z)%2==0 and (x+z)//2 in A:
                        y=(x+z)//2;H.add((x,y,z));K[y]+=2
                assert H=={(x,x+P,x+2*P) for x in C},(B,n,C,H)
                assert max(K.values())==2
                R={x+e*P for x in C for e in (0,2)}
                assert not any(set(h)<=R for h in H)
                assert len(R)==2*len(A)//3
                bins+=1;edges+=len(H)
    return bins,pairs,edges

def central_degree():
    checks=0;param=0
    rng=random.Random(142)
    for k in list(range(21))+[10**6,10**12]:
        B=20+44*k;b=10+22*k;a=8+18*k;c=6+14*k;t=19+42*k;u=13+30*k
        X=(a,a,t,u,c);Y=(t,u,c,b,a);Z=(b,t,u,c,b)
        assert c+b==2*a and c!=b
        assert all(B<4*d<3*B and d%2==0 for d in (a,b,c))
        assert t%2==u%2==1 and 0<=t<B and 0<=u<B
        assert all(x+z-2*y==q for x,y,z,q in zip(X,Y,Z,(-B,1,B,-1,0)))
        param+=1
        r=(B-1)//8
        for n in (2,4,8,20):
            for _ in range(30):
                es=[e for j in range(n//2) for z in (rng.randint(-r,r),) for e in (2*z,-2*z)]
                X=[b+e for e in es];Y=[b]*n;Z=[b-e for e in es]
                assert all(B<4*d<3*B and d%2==0 for W in (X,Y,Z) for d in W)
                assert sum(X)==sum(Y)==sum(Z)
                assert all(x+z==2*y for x,y,z in zip(X,Y,Z))
                checks+=1
    return param,checks

def roots():
    checks=0
    for a in range(-3,4):
        if not a:continue
        for b,c in product(range(-7,8),repeat=2):
            assert sum(a*x*x+b*x+c==0 for x in range(-20,21))<=2;checks+=1
    return checks

if __name__=='__main__':
    a=alteration_controls();b,c,d=toy();e,f=central_degree();g=roots()
    print(json.dumps(dict(alteration_rational_controls=a,mixed_radix_actual_score_bins=b,
        midpoint_endpoint_pair_checks=c,mixed_radix_exact_AP_hyperedges=d,
        even_run_parametric_checks=e,central_affine_degree_samples=f,
        quadratic_root_controls=g),indent=2))
