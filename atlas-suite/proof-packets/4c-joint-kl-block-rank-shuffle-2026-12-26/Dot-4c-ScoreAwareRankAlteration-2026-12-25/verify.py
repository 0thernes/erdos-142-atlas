from itertools import product
from collections import defaultdict
from fractions import Fraction as Q
from math import gcd
import json
def digits(x,B,d):return [(x//B**i)%B for i in range(d)]
def aps(S):
    return [(x,y,2*y-x) for x in S for y in S if x<y and 2*y-x in S]
def carry(U,V,B):
    c=[0]
    for a,b in zip(U,V):
        assert (a+b+c[-1])%B==0
        c.append((a+b+c[-1])//B)
    assert c[-1]==0 and all(abs(v)<=1 for v in c)
    return c
def rank(U,V,p):
    if any((a*d-b*c)%p for a,b in zip(U,V) for c,d in zip(U,V)):return 2
    return int(any(x%p for x in U+V))
n=0;probes=0;shells=[]
for B,d in [(3,3),(4,3),(5,3),(3,4),(4,4),(5,4),(6,3)]:
    groups=defaultdict(set)
    for x in range(B**d):groups[sum(v*v for v in digits(x,B,d))].add(x)
    for S in groups.values():
        T=aps(S)
        if T:shells.append((B,d,S,T))
        for X,Y,Z in T:
            x,y,z=[digits(t,B,d) for t in (X,Y,Z)]
            U=[a-b for a,b in zip(x,y)];V=[a-b for a,b in zip(z,y)]
            c=carry(U,V,B)
            j=max(i for i in range(1,d) if c[i])
            assert abs(U[j]+V[j])==1
            minors=[a*e-b*c0 for a,b in zip(U,V) for c0,e in zip(U,V)]
            assert any(minors) and max(map(abs,minors))<=2*(B-1)**2
            for p in (2,3,5,7,11):
                R=rank(U,V,p)
                assert R>=1
                if p>2*(B-1)**2:assert R==2
                # Exactly enumerate linear weights; one matching target for each valid w.
                if n<60 and p<=5:
                    cnt=sum(sum(a*b for a,b in zip(w,U))%p==0 and sum(a*b for a,b in zip(w,V))%p==0 for w in product(range(p),repeat=d))
                    assert Q(cnt,p**(d+1))==Q(1,p**(R+1))
                    probes+=1
            n+=1
# finite random-prime expected count exact, independent deletion
replays=0
for B,d,S,T in shells[:20]:
    primes=[2,3]
    er=Q(0);ea=Q(0);best=0
    for p in primes:
        for w in product(range(p),repeat=d):
            cls=defaultdict(set)
            for x in S:
                cls[sum(a*b for a,b in zip(w,digits(x,B,d)))%p].add(x)
            for t in range(p):
                R=cls[t].copy();bad=aps(R);pr=Q(1,len(primes)*p**(d+1))
                er+=len(R)*pr;ea+=len(bad)*pr
                for x,y,z in bad:
                    if {x,y,z}<=R:R.remove(y)
                assert not aps(R)
                best=max(best,len(R))
    assert er==sum(Q(len(S),p*len(primes)) for p in primes)
    assert best>=er-ea
    replays+=1
print(json.dumps(dict(proper_AP_rank_checks=n,exact_probability_checks=probes,full_expected_count_and_deletion_replays=replays,status='PASS')))
