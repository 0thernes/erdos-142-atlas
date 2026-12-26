from itertools import product
from math import comb
from random import Random
import json
rng=Random(79311)
def rank(A,p):
    A=[list(r) for r in A];n=0
    for j in range(len(A[0])):
        i=next((i for i in range(n,len(A)) if A[i][j]%p),None)
        if i is None:continue
        A[i],A[n]=A[n],A[i]
        v=pow(A[n][j],-1,p);A[n]=[v*x%p for x in A[n]]
        for i in range(len(A)):
            if i!=n:
                z=A[i][j];A[i]=[(x-z*y)%p for x,y in zip(A[i],A[n])]
        n+=1
        if n==len(A):break
    return n
def V(n,k):return sum(comb(n,i) for i in range(min(n,k)+1))
controls=0;matrices=0;identities=0;matched=0
for p,B,n,deg,m in product((2,3,5),(16,17),(3,4,5),(1,2,3),(1,2)):
    h=B//2;d=n+1;D=deg*m*(p-1)
    poly=[]
    for r in range(m):
        # Random genuinely mixed monomials of bounded total degree, repeated indices allowed.
        poly.append([(rng.randrange(p),[rng.randrange(d) for _ in range(rng.randrange(deg+1))]) for _ in range(11)])
    def labels(x):
        out=[]
        for terms in poly:
            v=0
            for a,idx in terms:
                for i in idx:a*=x[i]
                v+=a
            out.append(v%p)
        return tuple(out)
    u=[rng.randrange(2,h-1) for i in range(n)]+[h]
    def X(b):return [a+h*t for a,t in zip(u,b+(0,))]
    def Z(b,e):
        v=b+(0,);w=e+(0,)
        c=[0]+[a-t for a,t in zip(b,e)]+[0]
        x=X(b);y=X(e)
        z=[x[i]+(2*h-B)*(w[i]-v[i])+(w[i-1]-v[i-1] if i else 0) for i in range(d)]
        assert all(a+t-2*v==B*c[i+1]-c[i] for i,(a,v,t) in enumerate(zip(x,y,z)))
        assert all(0<=t<B for t in z)
        return z,c
    bits=list(product((0,1),repeat=n))
    for w in range(n+1):
        A=[b for b in bits if sum(b)==w]
        K=[]
        for b in A:
            row=[]
            for e in A:
                z,c=Z(b,e)
                delta=[(a-t)%p for a,t in zip(labels(z),labels(X(b)))]
                v=1
                for a in delta:v=v*(1-pow(a,p-1,p))%p
                assert v==(labels(z)==labels(X(b)))
                assert c.count(-1)==c.count(1)==sum(a!=t for a,t in zip(b,e))//2
                controls+=1;matched+=v;row.append(v)
            K.append(row)
        R=min(2**n,V(n,D),2*V(n,D//2))
        assert rank(K,p)<=R
        matrices+=1
        # Greedy independent code in directed label-match graph, not an actual S construction.
        ids=[]
        for i in range(len(A)):
            if all(K[i][j]==K[j][i]==0 for j in ids):ids.append(i)
        I=[[K[i][j] for j in ids] for i in ids]
        assert rank(I,p)==len(ids)<=R
        identities+=1
print(json.dumps(dict(exact_kernel_controls=controls,matching_labels=matched,rank_controls=matrices,identity_subcode_controls=identities,status='PASS')))
