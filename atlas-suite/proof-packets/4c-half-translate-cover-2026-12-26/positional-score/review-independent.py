from itertools import combinations
from collections import Counter
from math import comb
from random import Random
import json
rng=Random(20261226)
cases=0
for B in range(2,12,2):
    for size in range(B//2+1,B+1):
        for S in combinations(range(B),size):
            # Exhaust all dense supports, including overlapping pair symbols.
            a=next(i for i in S if i+B//2 in S);b=a+B//2
            u=next(i for i in S if i+1 in S);v=u+1
            X=(b,u,a,v);Y=(a,v,b,u);Z=(b,v,a,u);W=(a,u,b,v)
            value=lambda w:sum(t*B**i for i,t in enumerate(w))
            T=list(map(value,(Z,Y,X,W)));rb=(B**3-B)//2
            assert [s-t for s,t in zip(T[1:],T)]==[rb]*3
            assert all(Counter(t)==Counter(X) for t in (Y,Z,W))
            assert all(Counter((X[i],Y[i]))==Counter((Z[i],W[i])) for i in range(4))
            # Actual complete carry recurrence for both orientations.
            for A,C,D,e in ((X,Y,Z,1),(Y,X,W,-1)):
                carry=0;cs=[carry]
                for x,y,z in zip(A,C,D):
                    q=x+z-2*y+carry
                    assert q%B==0;carry=q//B;cs.append(carry)
                assert cs==[0,e,0,-e,0]
            cases+=1
# Nonprime group Z/4 x Z/6, true image R<=24 and 2^10>24².
B=8;S=tuple(range(B));a=0;b=4;u=0;v=1
X=(b,u,a,v);Y=(a,v,b,u);Z=(b,v,a,u);W=(a,u,b,v)
m=10;f=[{a:(rng.randrange(4),rng.randrange(6)) for a in S} for i in range(4*m)]
plus=lambda a,b:((a[0]+b[0])%4,(a[1]+b[1])%6)
sub=lambda a,b:((a[0]-b[0])%4,(a[1]-b[1])%6)
def score(w,j=0):
    v=(0,0)
    for i,a in enumerate(w):v=plus(v,f[j+i][a])
    return v
d=[sub(score(X,4*j),score(Y,4*j)) for j in range(m)]
e=[sub(score(Z,4*j),score(Y,4*j)) for j in range(m)]
D={}
for s in range(1<<m):
    a=b=(0,0)
    for j in range(m):
        if s>>j&1:a=plus(a,d[j]);b=plus(b,e[j])
    k=(a,b)
    if k in D:
        t=D[k]; eps=[(s>>j&1)-(t>>j&1) for j in range(m)];break
    D[k]=s
else:raise AssertionError
rows=[[],[],[]]
for sign in eps:
    for r,w in zip(rows,{1:(X,Y,Z),-1:(Y,X,W),0:(Y,Y,Y)}[sign]):r.extend(w)
assert len({score(r) for r in rows})==1
V=[sum(a*B**i for i,a in enumerate(w)) for w in rows]
assert V[0]+V[2]==2*V[1] and V[0]!=V[2]
assert all(Counter(r)==Counter(rows[0]) for r in rows)
# Integer-valued polynomial basis (binomial), periodic offsets arbitrary.
moments=0
for k in range(9):
    signs=[(-1)**j.bit_count() for j in range(2**(k+1))]
    for q in (1,2,3,4,5,7):
        L=q*((4+q-1)//q)
        for i in range(4):
            for h in range(k+1):
                assert sum(s*comb(L*j+i,h) for j,s in enumerate(signs))==0
                moments+=1
print(json.dumps(dict(exhaustive_dense_supports=cases, composite_group_AP=True, periodic_binomial_moments=moments,
                      status='PASS'),indent=2))
