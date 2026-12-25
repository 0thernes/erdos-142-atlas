"""Exact checks for universal histogram-dependent score obstruction."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import factorial, lcm
import json, random

def val(B,W):return sum(a*B**i for i,a in enumerate(W))
def check(B,W):
    assert all(0<=d<B for w in W for d in w)
    X,Y,Z=W
    assert len(X)==len(Y)==len(Z) and X!=Z
    assert Counter(X)==Counter(Y)==Counter(Z)
    c=0
    for x,y,z in zip(*W):
        d=x+z-2*y+c
        assert d%B==0
        c=d//B
        assert abs(c)<=1
    assert c==0
    assert val(B,X)+val(B,Z)==2*val(B,Y)

def even(B,S):
    a=next(a for a in S if a+B//2 in S)
    u=next(u for u in S if u+1 in S)
    b=a+B//2;v=u+1
    W=((b,u,a,v),(a,v,b,u),(b,v,a,u))
    check(B,W)

def solve(M,b):
    A=[[F(x) for x in row]+[F(y)] for row,y in zip(M,b)]
    n=len(A)
    for i in range(n):
        j=next(j for j in range(i,n) if A[j][i])
        A[j],A[i]=A[i],A[j]
        d=A[i][i];A[i]=[a/d for a in A[i]]
        for j in range(n):
            if j!=i and A[j][i]:
                d=A[j][i];A[j]=[a-d*c for a,c in zip(A[j],A[i])]
    return [a[-1] for a in A]

def determinant(M):
    """Fraction-free Bareiss determinant."""
    A=[row[:] for row in M];n=len(A);prev=1;sign=1
    for k in range(n-1):
        j=next((j for j in range(k,n) if A[j][k]),None)
        if j is None:return 0
        if j!=k:A[k],A[j]=A[j],A[k];sign=-sign
        pivot=A[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                num=A[i][j]*pivot-A[i][k]*A[k][j]
                assert num%prev==0
                A[i][j]=num//prev
        for i in range(k+1,n):A[i][k]=0
        prev=pivot
    return sign*A[-1][-1] if n else 1

def tree_count(C,E,r):
    D=[x for x in C if x!=r];n=0
    for choice in product(*(E[x] for x in D)):
        f=dict(zip(D,choice));ok=True
        for x in D:
            seen=set()
            while x!=r and x not in seen:seen.add(x);x=f[x]
            if x!=r:ok=False;break
        n+=ok
    return n
def stationary(B,S):
    E={}
    for y in S:
        x,z=next((x,(2*y-x)%B) for x in S if x<(2*y-x)%B and (2*y-x)%B in S)
        E[y]=(x,z)
    def reach(y):
        R={y};Q=[y]
        while Q:
            v=Q.pop()
            for w in E[v]:
                if w not in R:R.add(w);Q.append(w)
        return R
    R={y:reach(y) for y in S}
    C=sorted(next(R[y] for y in S if all(y in R[z] for z in R[y])))
    s=len(C)
    M=[[2*(i==j)-E[y].count(x) for j,y in enumerate(C)] for i,x in enumerate(C)]
    M[-1]=[1]*s
    pi=solve(M,[0]*(s-1)+[1])
    assert all(p>0 for p in pi) and sum(pi)==1
    d=lcm(*(p.denominator for p in pi))
    w={y:int(p*d) for y,p in zip(C,pi)}
    L=[[2*(i==j)-E[y].count(x) for j,x in enumerate(C)] for i,y in enumerate(C)]
    co=[determinant([row[:i]+row[i+1:] for j,row in enumerate(L) if j!=i]) for i in range(s)]
    assert all(1<=v<=2**(s-1) for v in co)
    assert all(F(co[i],sum(co))==pi[i] for i in range(s))
    if s<=8:
        assert all(tree_count(C,E,C[i])==co[i] for i in range(s))
    assert sum(w.values())<=s*2**(s-1)
    assert all(sum(w[y]*E[y].count(x) for y in C)==2*w[x] for x in C)
    return E,w

def odd(B,S):
    E,w=stationary(B,S)
    u=next(u for u in S if u+1 in S);v=u+1
    blocks=[];balance=Counter();carries=Counter();proper=False
    for y,q in w.items():
        x,z=E[y]; D=x+z-2*y
        assert D in (-B,0,B)
        U=[(x,y,z)]
        if D==B:U.append((u,v,v))
        if D==-B:U.append((v,u,u))
        c=0
        for x0,y0,z0 in U:
            d=x0+z0-2*y0+c
            assert d%B==0
            c=d//B
            assert abs(c)<=1
            balance[x0]+=q;balance[y0]-=2*q;balance[z0]+=q
            proper|=x0!=z0
        assert c==0
        carries[D//B]+=q;blocks.append((U,q))
    assert carries[1]==carries[-1] and all(a==0 for a in balance.values())
    assert proper
    n=2*sum(len(U)*q for U,q in blocks)
    assert n<=4*sum(w.values())
    # Independent direct integer replay when reasonable; otherwise run-length
    # certificate above plus exact histogram totals for swapped blocks.
    X=Counter();Y=Counter();Z=Counter()
    for U,q in blocks:
        for x,y,z in U:
            X[x]+=q;X[z]+=q;Z[z]+=q;Z[x]+=q;Y[y]+=2*q
    assert X==Y==Z and sum(X.values())==n
    direct=n<=2500
    if direct:
        T=[r for U,q in blocks for _ in range(q) for r in U]
        U=T+[(z,y,x) for x,y,z in T]
        check(B,tuple(zip(*U)))
    return n,direct,len(w)

def main():
    even_count=0;odd_count=0;direct_count=0;max_length=0;max_s=0
    for B in range(2,17,2):
        for n in range(B//2+1,B+1):
            for S in combinations(range(B),n):even(B,S);even_count+=1
    for B in range(3,14,2):
        for n in range((B+1)//2+1,B+1):
            for S in combinations(range(B),n):
                l,d,s=odd(B,S);odd_count+=1;direct_count+=d
                max_length=max(max_length,l);max_s=max(max_s,s)
    rng=random.Random(142)
    random_count=0
    for B in (15,17,21,25,31,39,47,59,73,91,97):
        for t in range(12):
            S=tuple(sorted(rng.sample(range(B),(B+1)//2+1+t%(B//2))))
            l,d,s=odd(B,S);random_count+=1;direct_count+=d
            max_length=max(max_length,l);max_s=max(max_s,s)
    pair_count=0
    for B in range(3,130,2):
        k=B//2
        for a in range(B-k-1):
            b=a+k
            check(B,((b,a,a+1,b+1),(a,a+1,b+1,b),(b+1,a+1,a,b)))
            pair_count+=1
    # Narrow digit interval: arbitrary actual integer AP is carry-free;
    # verify the norm increment identity for all coordinate triples.
    norm_count=0
    for B in range(2,40):
        for x,y,z in product(range((B+1)//2),repeat=3):
            d=x+z-2*y;assert abs(d)<B
            if d==0:
                assert 2*(x*x+z*z-2*y*y)==(x-z)**2
                norm_count+=1
    try:check(4,((2,0,0,1),(0,1,2,0),(2,1,0,1)))
    except AssertionError:pass
    else:raise AssertionError("corrupt trade accepted")
    print(json.dumps(dict(even_exhaustive_supports=even_count,
          odd_exhaustive_supports=odd_count,odd_random_supports=random_count,
          odd_direct_integer_replays=direct_count,odd_max_trade_length=max_length,
          odd_max_closed_class=max_s,odd_four_digit_templates=pair_count,
          narrow_norm_controls=norm_count,negative_control=1),indent=2))

if __name__=="__main__":main()
