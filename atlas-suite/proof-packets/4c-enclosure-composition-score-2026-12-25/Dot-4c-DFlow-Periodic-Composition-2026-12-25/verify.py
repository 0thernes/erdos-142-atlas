"""Exact, dependency-free controls for the actual integer base construction."""
from collections import Counter
from itertools import permutations, combinations, product
from math import gcd, comb, factorial
import json

def val(B,w): return sum(a*B**i for i,a in enumerate(w))
def verify_ap(B,X,Y,Z):
    assert all(0<=a<B for w in (X,Y,Z) for a in w)
    x,y,z=(val(B,w) for w in (X,Y,Z))
    assert x!=z and x+z==2*y

def template(B,a,mirror=False):
    k=B//2; b=a+1; c=a+k+1
    if B%2: W=((b,c,a),(c,a,b),(a,c,b))
    else: W=((c,b,a),(b,c,a),(c,a,b))
    if mirror: W=tuple(tuple(B-1-x for x in w) for w in W)
    assert Counter(W[0])==Counter(W[1])==Counter(W[2])
    verify_ap(B,*W)
    return W

def masks(B):
    return {sum(1<<x for x in w[0]) for a in range(B-B//2-1)
            for mirror in (False,True)
            for w in (template(B,a,mirror),)}

def schedule(k,t):
    g=gcd(k,t)
    return [r*(t*k//g+1)+t*j for r in range(g) for j in range(k//g)]

def grouped_witness(B,W,k,pad=0):
    t=len(W[0]); starts=schedule(k,t); n=t*k+gcd(k,t)-1+pad
    X,Y,Z=([0]*n for _ in range(3))
    for s in starts:
        for v,w in zip((X,Y,Z),W):v[s:s+t]=w
    verify_ap(B,X,Y,Z)
    for r in range(k):
        assert Counter(X[r::k])==Counter(Y[r::k])==Counter(Z[r::k])
    return n

def main():
    results={}
    tests=0
    for B in range(3,129):
        for a in range(B-B//2-1):
            for mirror in (False,True):template(B,a,mirror);tests+=1
    results["explicit_even_odd_mirrors"]=tests
    stats={};tested=0
    for B in range(3,17):
        M=masks(B);best=0
        for S in range(1<<B):
            if any(S&m==m for m in M):continue
            best=max(best,S.bit_count());tested+=1
        k=B//2
        assert best<=k+(k+2)//3+(B%2)
        assert 5*best<=4*B
        stats[B]=best
    results["template_avoiding_supports_checked"]=tested
    results["maximum_avoiding_support"]=stats
    phases=0
    for k in range(1,129):
        for t in (3,4):
            starts=schedule(k,t)
            assert len(starts)==k and sorted(s%k for s in starts)==list(range(k))
            assert all(b-a>=t for a,b in zip(starts,starts[1:]))
            assert starts[-1]+t==t*k+gcd(k,t)-1
            for offset in range(t):
                assert sorted((s+offset)%k for s in starts)==list(range(k))
            phases+=1
    results["phase_schedules"]=phases
    tests=0
    W=((1,1,0,0),(0,1,1,0),(1,0,0,1))
    for k in range(1,25):
        for pad in (0,1,3):
            grouped_witness(2,W,k,pad);tests+=1
        for B in range(3,12):
            for a in range(B-B//2-1):
                for mirror in (False,True):
                    grouped_witness(B,template(B,a,mirror),k,k//2)
                    tests+=1
    results["integer_grouped_AP_replays"]=tests
    # Independent brute test every AP among all permutations, not only templates.
    tested=0; apfree=0
    for m in range(1,8):
        B=2*m
        A={val(B,w) for w in permutations(range(m))}
        assert len(A)==factorial(m)
        # Any two endpoints determine the midpoint; exact integer arithmetic.
        assert all((x+z)%2 or (x+z)//2 not in A for x,z in combinations(A,2))
        tested+=comb(len(A),2);apfree+=1
    results["benchmark_lengths"]=apfree
    results["benchmark_endpoint_pairs"]=tested
    # All two-label conditional binomial bounds and balanced multinomial bound.
    tests=0
    for t in range(201):
        C=comb(t,t//2)
        assert C*C*(t+1)<=4**t;tests+=1
    for B in range(2,31):
        for m in range(1,101):
            q,r=divmod(m,B)
            denom=factorial(q)**(B-r)*factorial(q+1)**r
            if q:
                # p^2*(1+m/B)^floor(B/2) <=1
                e=B//2
                assert factorial(m)**2*(B+m)**e<=denom**2*B**(2*m+e)
            else:
                assert factorial(m)*2**(m//2)<=m**m
            tests+=1
    results["exact_multinomial_binomial_checks"]=tests
    # Negative controls: dropping a digit from any phase is not a witness;
    # changing one AP digit breaks arithmetic.
    X,Y,Z=template(7,0)
    try: verify_ap(7,X,Y,(Z[0]+1,*Z[1:]))
    except AssertionError: pass
    else: raise AssertionError("corrupt AP accepted")
    assert masks(3)=={7}
    results["negative_controls"]=2
    print(json.dumps(results,indent=2,sort_keys=True))

if __name__=="__main__":main()
