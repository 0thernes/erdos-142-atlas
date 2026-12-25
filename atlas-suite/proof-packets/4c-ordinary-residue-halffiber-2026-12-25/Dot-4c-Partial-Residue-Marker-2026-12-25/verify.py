"""Exact finite controls for partial-residue cover and isolated-tail unwrapping."""
from itertools import product, combinations
from collections import defaultdict
from math import comb
import json

def categories(B):
    return ([d for d in range(B) if d%2==0 and B<4*d<3*B],
            list(range(1,B,2)))

def transitions(B):
    D=categories(B);out={};tests=0
    assert 4*len(D[0])<=B and 2*len(D[1])==B
    for a,b,z in product(range(2),repeat=3):
        sums={}
        for x,y,w in product(D[a],D[b],D[z]):
            sums.setdefault(x+w-2*y,(x,y,w))
        for c,e in product((-1,0,1),repeat=2):
            got=B*e-c in sums
            want=(a^z)==(c!=0) and (e==0 or (a,b,z)!=(0,0,0))
            assert got==want,(B,a,b,z,c,e,got,want)
            if got:out[a,b,z,c,e]=sums[B*e-c]
            tests+=1
    return out,tests

def badtriple(X,Y,Z):
    if X==Z or X[0]!=Z[0]:return False
    return all(not(X[i]==Y[i]==Z[i]==0 and X[i+1]!=Z[i+1]) for i in range(len(X)-1))

def direct(Bs,X,Y,Z,T):
    n=len(X);c=0;Q=[[],[],[]];v=[0,0,0];p=1
    for i,B in enumerate(Bs):
        e=int(i+1<n and X[i+1]!=Z[i+1])
        w=T[B][X[i],Y[i],Z[i],c,e]
        for j,d in enumerate(w):Q[j].append(d);v[j]+=d*p
        c=e;p*=B
    assert v[0]!=v[2] and v[0]+v[2]==2*v[1]

def mask_checks():
    total=0;witnesses=0;classes=0;allowed=0
    T={}
    for B in range(32,65,4):
        T[B],t=transitions(B);total+=t
    for n in range(1,5):
        W=list(product(range(2),repeat=n));K=len(W);bad=set()
        for i,j,k in product(range(K),repeat=3):
            if badtriple(W[i],W[j],W[k]):
                bad.add((1<<i)|(1<<j)|(1<<k))
                direct([32+4*(r%3) for r in range(n)],W[i],W[j],W[k],T)
                witnesses+=1
        for S in range(1<<K):
            if any(S&b==b for b in bad):continue
            allowed+=1
            U=[x for i,x in enumerate(W) if S>>i&1]
            assert sum(2**sum(x) for x in U)<=2**(n+1)
            if not U:continue
            Y=U[0]
            for f in product(range(2),repeat=n-1):
                V=[x for x in U if all(not(x[i]==Y[i]==0) or x[i+1]==f[i] for i in range(n-1))]
                assert len(V)<=2 and len({x[0] for x in V})==len(V)
                classes+=1
    return total,witnesses,allowed,classes

def marker_checks():
    count=0;gates=0
    for B in range(2,9):
        W=range(B)
        sets=[{i for i in W if S>>i&1} for S in range(1,1<<B)]
        for A in sets:
            for D in sets:
                Q={(a+d+e)%B for a in A for d in D for e in (0,1)}
                assert len(Q)>=min(B,len(A)+len(D));count+=1
    for B in range(2,11):
        for lab in product(range(3),repeat=B):
            C={i for i,a in enumerate(lab) if a==1};T={i for i,a in enumerate(lab) if a==2}
            if not C or not T:continue
            S=C|T
            if {(x+z)%B for x in C for z in S}&{(2*y+e)%B for y in T for e in (-1,0,1)}:continue
            assert 2*len(S)<=B;gates+=1
    return count,gates

def tail_sets(B):
    C=list(range(30*B//100,70*B//100+1))
    T0=list(range(24*B//100,26*B//100+1))
    T1=[d+B//2 for d in T0]
    return C,T0,T1

def marker(w,C):return tuple(int(d not in C) for d in w)

def score(B,w,C):
    m=marker(w,C);s=[int(m[i] and w[i]>B//2) for i in range(len(w))]
    u=[2*d-B*s[i]+(s[i-1] if i else 0) for i,d in enumerate(w)]
    return sum(m),sum(a*a for a in u),tuple(u)

def tail_checks():
    local=0;groups=0;pairs=0;carried=0
    for B in (100,200):
        C,T0,T1=tail_sets(B);S=C+T0+T1;Cs=set(C);Ts=set(T0+T1)
        for x,y,z in product(S,repeat=3):
            D=x+z-2*y
            for c in (-1,0,1):
                if (D+c)%B:continue
                e=(D+c)//B
                assert abs(e)<=1
                if e:assert x in Ts and y in Ts and z in Ts
                if y in Ts:assert x in Ts and z in Ts
                if c==0 and x in Ts and y in Ts and z in Ts:
                    sx,sy,sz=(int(a>B//2) for a in (x,y,z))
                    assert sx+sz-2*sy==2*e
                    assert (2*x-B*sx)+(2*z-B*sz)==2*(2*y-B*sy)
                local+=1
    B=100;C,T0,T1=tail_sets(B);C=set(C);T=T0+T1
    for n in (1,2,3):
        bins=defaultdict(set);N=0
        for m in product(range(2),repeat=n):
            if m[-1] or any(a==b==1 for a,b in zip(m,m[1:])):continue
            for w in product(*(T if a else C for a in m)):
                h,q,u=score(B,w,C)
                v=sum(d*B**i for i,d in enumerate(w))
                bins[h,q].add(v);N+=1
        F=[1,len(C)]
        for j in range(2,n+1):F.append(len(C)*F[-1]+len(T)*len(C)*F[-2])
        assert N==F[n]
        for A in bins.values():
            groups+=1;pairs+=comb(len(A),2)
            assert all((x+z)%2 or (x+z)//2 not in A for x,z in combinations(A,2))
    X,Y,Z=(74,48),(25,50),(76,51)
    v=[sum(d*B**i for i,d in enumerate(w)) for w in (X,Y,Z)]
    assert v[0]+v[2]==2*v[1] and v[0]!=v[2]
    q=[score(B,w,C) for w in (X,Y,Z)]
    assert all(a+c==2*b for a,b,c in zip(q[0][2],q[1][2],q[2][2]))
    assert not(q[0][1]==q[1][1]==q[2][1]);carried+=1
    return local,groups,pairs,carried

if __name__=='__main__':
    a,b,c,d=mask_checks();e,f=marker_checks();g,h,i,j=tail_checks()
    print(json.dumps(dict(local_residue_transitions=a,actual_carried_integer_witnesses=b,
          safe_mask_families=c,weighted_class_checks=d,adjacent_sumset_checks=e,
          feasible_marker_partition_checks=f,tail_local_transition_checks=g,
          tail_score_bins=h,tail_score_endpoint_pairs=i,explicit_carried_AP_repaired=j),indent=2))
