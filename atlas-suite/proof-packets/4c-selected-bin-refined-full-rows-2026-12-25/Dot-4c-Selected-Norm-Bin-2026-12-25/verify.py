"""Exact selected-bin contamination and local prefix/successor gates."""
from collections import Counter
from itertools import product
from math import isqrt
import json,random

def val(B,w):return sum(d*B**i for i,d in enumerate(w))
def norm(w):return sum(d*d for d in w)
def pairtable(W):
    D={}
    for a in range(W+1):
        for b in range(a,W+1):
            s=a*a+b*b
            if s<W*W:D.setdefault(s,(a,b))
    return D

def padding(W,R,n,D):
    q,r=divmod(R,W*W)
    assert q<=n
    h=next(h for h in D if h<=r and r-h in D)
    return (W,)*q+D[h]+D[r-h]+(0,)*(n-q)

def badbin(B,W,n,Q,D):
    b=B//2
    if B%2:
        c=b+1;Q0=c*c+1;P=padding(W,Q-Q0,n-7,D)
        X=(1,c,0)+P;Y=(c,0,1)+P;Z=(0,c,1)+P
    else:
        Q0=b*b+1;P=padding(W,Q-Q0,n-8,D)
        X=(b,0,0,1)+P;Y=(0,1,b,0)+P;Z=(b,1,0,0)+P
    assert len(X)==len(Y)==len(Z)==n
    assert all(0<=d<=W<B for w in (X,Y,Z) for d in w)
    assert norm(X)==norm(Y)==norm(Z)==Q
    x,y,z=(val(B,w) for w in (X,Y,Z))
    assert x!=z and x+z==2*y
    c=0;proper=False
    for x,y,z in zip(X,Y,Z):
        d=x+z-2*y+c
        assert d%B==0;c=d//B;proper|=c!=0
    assert c==0 and proper

def selected_tests():
    tests=0
    for B in range(2,23):
        for W in range((B+1)//2,B):
            D=pairtable(W);q0=((B+1)//2)**2+1
            for n in range(8,13):
                for Q in range(q0,q0+(n-8+B%2)*W*W+1):
                    badbin(B,W,n,Q,D);tests+=1
    rng=random.Random(142);large=0
    for B in (63,64,127,128,255,256,511,512,999,1000):
        for W in ((B+1)//2,B-1):
            D=pairtable(W);q0=((B+1)//2)**2+1
            for n in (8,20,100):
                for j in range(20):
                    Q=rng.randrange(q0,q0+(n-8+B%2)*W*W+1)
                    badbin(B,W,n,Q,D);large+=1
    peaks=0
    for B in range(2,14):
        for W in range((B+1)//2,B):
            S=Counter({0:1});Q0=((B+1)//2)**2+1
            for n in range(1,41):
                T=Counter()
                for q,k in S.items():
                    for d in range(W+1):T[q+d*d]+=k
                S=T
                if n>=20:
                    peak=max(S.values())
                    assert all(Q0<=q<=Q0+(n-8+B%2)*W*W for q,k in S.items() if k==peak)
                    peaks+=1
    return tests,large,peaks

def centered_tests():
    rng=random.Random(142);count=0;cache={}
    for B in range(2,70):
        for rep in range(12):
            W=rng.randrange((B+1)//2,B);L=rng.randrange(B-W);U=L+W
            M=rng.randrange(L,U+1);R=max(M-L,U-M)
            s=1 if U-M>=M-L else -1
            b=B//2
            raw=((b,0,0,1),(0,1,b,0),(b,1,0,0)) if B%2==0 else ((1,b+1,0),(b+1,0,1),(0,b+1,1))
            T=tuple(tuple(L+d for d in w) for w in raw);ell=len(T[0])
            q0=sum((d-M)**2 for d in T[0]);n=rng.randrange(ell+4,ell+40)
            Q=rng.randrange(q0,q0+(n-ell-4)*R*R+1)
            D=cache.setdefault(R,pairtable(R))
            P=tuple(M+s*d for d in padding(R,Q-q0,n-ell-4,D))
            X,Y,Z=(w+P for w in T)
            assert all(L<=d<=U for w in (X,Y,Z) for d in w)
            assert all(sum((d-M)**2 for d in w)==Q and len(w)==n for w in (X,Y,Z))
            assert val(B,X)+val(B,Z)==2*val(B,Y) and X!=Z
            count+=1
    return count
def partial_core_tests():
    rng=random.Random(142);count=0
    for B in range(8,80,2):
        for rep in range(12):
            M=rng.randrange(B//4,3*B//4)
            r=max(1,B//8);sgn=1 if M+r<B else -1
            S=set(rng.sample(range(B),B//2+1))|{M+sgn*i for i in range(r+1)}
            R=max(abs(d-M) for d in S);far=next(d for d in S if abs(d-M)==R)
            a=next(a for a in S if a+B//2 in S);b=a+B//2
            u=next(u for u in S if u+1 in S);v=u+1
            T=((b,u,a,v),(a,v,b,u),(b,v,a,u))
            Q0=sum((d-M)**2 for d in T[0]);extra=(R*R+r*r-1)//(r*r)+4
            n=4+extra+rng.randrange(1,20)
            Q=rng.randrange(Q0,Q0+(n-4-extra)*R*R+1)
            q,d=divmod(Q-Q0,R*R);p,h=divmod(d,r*r)
            D=pairtable(r);i=next(i for i in D if i<=h and h-i in D)
            P=(far,)*q+(M+sgn*r,)*p+tuple(M+sgn*j for j in D[i]+D[h-i])
            P+=(M,)*(n-4-len(P))
            X,Y,Z=(w+P for w in T)
            assert all(d in S for w in (X,Y,Z) for d in w)
            assert all(len(w)==n and sum((d-M)**2 for d in w)==Q for w in (X,Y,Z))
            assert val(B,X)+val(B,Z)==2*val(B,Y) and X!=Z
            count+=1
    return count
def successor_tests():
    count=0
    for B in range(2,17,2):
        for mask in range(1,1<<B):
            S={d for d in range(B) if mask>>d&1};A=set()
            for y in S:
                for z in S:
                    for e in (-1,1):
                        x=2*y-z+B*e
                        if x in S:A|={x,z}
            I=S-A
            for p in (0,1):
                Ip=sum(d%2==p for d in I);Sp=sum(d%2==p for d in S)
                assert Ip+Sp<=B//2+1
                assert 2*Ip+sum(d%2==p for d in A)<=B//2+1
            assert 2*len(I)+len(A)<=B+2
            count+=1
    return count

def affine_tests():
    count=0
    for M in range(2,30):
        for q in range(1,10):
            B=M*q
            S=[a+M*j for a in range((M+1)//2) for j in range(q)]
            F=lambda d:d%M
            assert 2*len(S)<=B+q
            for y,x in product(S,repeat=2):
                z=(2*y-x)%B
                if z in S:
                    assert F(x)+F(z)==2*F(y)
                    count+=1
    return count

if __name__=='__main__':
    a,b,c=selected_tests();d=successor_tests();e=affine_tests();f=centered_tests();g=partial_core_tests()
    print(json.dumps(dict(exhaustive_selected_bins=a,large_selected_bins=b,
          exact_peak_controls=c,successor_supports=d,affine_alignment_triples=e,centered_selected_bins=f,partial_core_bins=g),indent=2))
