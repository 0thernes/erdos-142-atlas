from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from pathlib import Path
from random import Random
import json, math

def prime(n):
    return n>=2 and all(n%j for j in range(2,math.isqrt(n)+1))
def centered(x,p):
    x%=p
    return x if 2*x<p else x-p
rng=Random(142)
cases=[]; controls=0
for D,m in [(2,2),(5,2),(10,2),(20,2),(50,2),(2,3),(5,3),(10,3)]:
    L=1
    while L**m<D:L+=1
    p=max(2*D,24*L)+1
    while not prime(p):p+=1
    M=(p+1)//2; R=p//(12*L); W=m*R*R
    def b(x):return sum(v*v for v in x)//(W+1)
    H=Counter(map(b,product(range(M),repeat=m)))
    score_bin=max(H,key=H.get); A=[x for x in product(range(M),repeat=m) if b(x)==score_bin]
    assert len(A)==H[score_bin]
    assert Fraction(len(A),p**m)>=Fraction(M,p)**m*Fraction(R*R,2*M*M)
    assert D*(8*R)**m < p**m-1
    while True:
        a=tuple(rng.randrange(p) for _ in range(m))
        if any(a) and all(sum(centered(j*v,p)**2 for v in a)>W for j in range(1,D+1)):break
    pivot=next(i for i,v in enumerate(a) if v); inv=pow(a[pivot],-1,p)
    groups=defaultdict(set)
    for x in A:
        t=x[pivot]*inv%p
        base=tuple((v-t*w)%p for v,w in zip(x,a))
        groups[base].add(t)
    x,Q=max(groups.items(),key=lambda e:len(e[1]))
    Aset=set(A)
    assert Q=={t for t in range(p) if tuple((v+t*w)%p for v,w in zip(x,a)) in Aset}
    assert Fraction(len(Q),p)>=Fraction(len(A),p**m)
    assert not any((t+j)%p in Q and (t+2*j)%p in Q for t in Q for j in range(1,D+1))
    controls+=len(Q)*D
    bad=[j for j in range(1,p) if any((t+j)%p in Q and (t+2*j)%p in Q for t in Q)]
    cases.append(dict(D=D,m=m,p=p,W=W,R=R,score_bin=score_bin,A_size=len(A),direction=a,line_base=x,occupied=sorted(Q),density=str(Fraction(len(Q),p)),first_bad_step=min(bad,default=p)))
# Exact first-moment identity on small nontrivial A, not dependent on shell lemma.
p=5;m=2;D=2;V=list(product(range(p),repeat=m));zero=(0,0)
A={x for x in V if (x[0]+x[1]*x[1])%p<2}
def add(x,h,k):return tuple((u+k*v)%p for u,v in zip(x,h))
T=sum(add(x,h,1) in A and add(x,h,2) in A for x in A for h in V if h!=zero)
occ=0; ap=0; lines=0
for a in V:
    if a==zero:continue
    for x in V:
        Q={t for t in range(p) if add(x,a,t) in A}
        occ+=len(Q)
        ap+=sum((t+j)%p in Q and (t+2*j)%p in Q for t in Q for j in range(1,D+1))
        lines+=1
assert Fraction(occ,lines)==p*Fraction(len(A),len(V))
assert Fraction(ap,lines)==p*D*Fraction(T,len(V)*(len(V)-1))
Q={3*k+t for k in range(33) for t in (0,1)};p0=101
A0={(x,y) for x in range(p0) for y in range(p0) if (x-y*y)%p0 in Q}
assert len(A0)==66*p0
assert not any(((x+j)%p0,y) in A0 and ((x+2*j)%p0,y) in A0 for x,y in A0 for j in (1,2))
assert all((x,0) in A0 for x in (0,3,6))
out=dict(nonlocal_control=dict(p=p0,D=2,density='66/101',short_step_checks=len(A0)*2,large_step_AP=[0,3,6]),status='PASS',cases=cases,short_step_checks=controls,exact_first_moment=dict(lines=lines,ordered_APs=T,occupancy=str(Fraction(occ,lines)),listed_APs=str(Fraction(ap,lines))))
Path(__file__).with_name('result.json').write_text(json.dumps(out,indent=2)+'\n')
print({k:v for k,v in out.items() if k!='cases'})
for c in cases:print(c['D'],c['m'],c['p'],c['density'],c['first_bad_step'])
