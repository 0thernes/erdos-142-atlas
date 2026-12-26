from itertools import product
from random import Random
import json
rng=Random(20261226)
def templates(B,S):
    a=next(a for a in S if a+B//2 in S);b=a+B//2
    u=next(u for u in S if u+1 in S);v=u+1
    return (b,u,a,v),(a,v,b,u),(b,v,a,u),(a,u,b,v)
def value(w,B):return sum(x*B**i for i,x in enumerate(w))
def sign_words(T,eps,L=4,pad=0):
    X,Y,Z,W=T
    out=[[],[],[]]
    for e in eps:
        rows=(X,Y,Z) if e==1 else ((Y,X,W) if e==-1 else ((Y,)*3))
        for r,w in zip(out,rows):r+=list(w)+[pad]*(L-4)
    return out
def assert_AP(words,B):
    v=[value(w,B) for w in words]
    assert v[0]+v[2]==2*v[1] and v[0]!=v[2]
    assert len({tuple(sorted(w)) for w in words})==1
template_cases=0; collision_cases=0; pr_cases=0; neg=0
for B in range(2,18,2):
    for _ in range(100):
        S=set(rng.sample(range(B),rng.randrange(B//2+1,B+1)))
        T=templates(B,S);X,Y,Z,W=T
        vals=list(map(lambda x:value(x,B),T))
        rb=(B**3-B)//2
        assert vals[0]-vals[1]==vals[1]-vals[2]==vals[3]-vals[0]==rb
        assert len({tuple(sorted(w)) for w in T})==1
        for i in range(4):assert sorted((X[i],Y[i]))==sorted((Z[i],W[i]))
        template_cases+=1
        m=12; H=13
        fs=[{v:rng.randrange(H) for v in S} for _ in range(4*m)]
        score=lambda w:sum(fs[i][v] for i,v in enumerate(w))%H
        d=[];e=[]
        for j in range(m):
            f=lambda w:sum(fs[4*j+i][v] for i,v in enumerate(w))%H
            d.append((f(X)-f(Y))%H);e.append((f(Z)-f(Y))%H)
            assert (f(Y)-f(X))%H==(-d[-1])%H and (f(W)-f(X))%H==(-e[-1])%H
        seen={}
        for s in range(1<<m):
            key=(sum(d[j] for j in range(m) if s>>j&1)%H,sum(e[j] for j in range(m) if s>>j&1)%H)
            if key in seen:
                k=seen[key];eps=[(s>>j&1)-(k>>j&1) for j in range(m)]
                words=sign_words(T,eps,pad=min(S))
                assert len({score(w) for w in words})==1
                assert_AP(words,B);collision_cases+=1
                break
            seen[key]=s
        else:raise AssertionError('pigeonhole failed')
for k in range(9):
    m=2**(k+1);eps=[(-1)**j.bit_count() for j in range(m)]
    assert all(sum(e*j**r for j,e in enumerate(eps))==0 for r in range(k+1))
    bad=eps[:];bad[0]=-bad[0]
    assert sum(bad)!=0;neg+=1
    for q in (1,2,3,5,7):
        L=((4+q-1)//q)*q
        B=20;S=set(range(B));T=templates(B,S)
        words=sign_words(T,eps,L,pad=0)
        assert_AP(words,B)
        g=[{v:rng.randrange(-30,31) for v in S} for _ in range(q)]
        weights=[rng.randrange(-3,4) for _ in range(k+1)]
        score=lambda w:sum(sum(c*i**r for r,c in enumerate(weights))*g[i%q][v] for i,v in enumerate(w))
        assert len({score(w) for w in words})==1
        pr_cases+=1
print(json.dumps({'templates':template_cases,'pigeonhole_actual_APs':collision_cases,'Prouhet_periodic_APs':pr_cases,'negative_sign_controls':neg,'status':'PASS'},indent=2))
