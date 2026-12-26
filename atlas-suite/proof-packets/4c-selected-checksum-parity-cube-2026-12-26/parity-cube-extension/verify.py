import pathlib,json,random
from itertools import product
from math import isqrt
def four(n):
    pairs={}
    for a in range(isqrt(n)+1):
        for b in range(isqrt(n-a*a)+1):pairs.setdefault(a*a+b*b,(a,b))
    for k,p in pairs.items():
        if n-k in pairs:return (*p,*pairs[n-k])
    raise AssertionError
def score(v):return sum(x*x for x in v)
def val(v,B):return sum(x*B**i for i,x in enumerate(v))
def parity(v):return tuple(x%2 for x in v)
P=(0,0,1,0);Q=(0,1,0,0)
def flip(v,s):return tuple(x^s for x in v)
def valid(v,B,s):
    M=B//4
    for x in v:
        assert (0<=x<3*M if s==0 else M<=x<B)
        s=x%2
    return s
def key(w,s):
    head,tail=w[:4],w[4:]
    if head in (flip(P,s),flip(Q,s)) and all(tail[i]==tail[i+1] for i in range(0,8,2)):
        return flip(P,s)+tail
    return w
def row(B,s,o,tail):
    M=B//4
    X=[2,2*M,2*M+1,M];Y=[2*M+2,0,2*M+1,M];Z=[2,2*M+1,2*M,M]
    if o:
        for v in (X,Y,Z):
            for i in (1,2):v[i]+=1
    for i,g in enumerate(four(M if not o else M//2)):
        assert tail[2*i]==tail[2*i+1]
        a=2*M+(tail[2*i]^s)
        X.extend((a+2*g,a-2*g));Y.extend((a,a));Z.extend((a-2*g,a+2*g))
    if s:X,Y,Z=([B-1-x for x in v] for v in (X,Y,Z))
    assert score(X)==score(Y)==score(Z) and sum(X)==sum(Y)==sum(Z)
    assert val(X,B)+val(Z,B)==2*val(Y,B) and val(X,B)!=val(Z,B)
    assert all(valid(v,B,s)==tail[-1] for v in (X,Y,Z))
    assert parity(X)==parity(Y)==flip((P,Q)[o],s)+tail
    assert parity(Z)==flip((Q,P)[o],s)+tail
    return X,Y,Z
def build(B,n,t,u,v):
    M=B//4;s=0;X=[];Y=[];Z=[]
    for a,b in zip(u,v):
        assert key(a,s)==key(b,s)
        if a==b:
            x=y=z=[2*M+c for c in a]
            assert valid(x,B,s)==a[-1]
        else:
            o=int(a[:4]==flip(Q,s))
            x,y,z=row(B,s,o,a[4:])
        X+=x;Y+=y;Z+=z;s=a[-1]
    k=sum(sum(a) for a in u);j=(t-k)%4
    pad=[M]+[1,M]*j;R=t-score(X)-score(pad)
    assert score(X)==score(Y)==score(Z) and R>=0 and R%4==0
    K=(3*M-2)//2;h,e=divmod(R//4,K*K)
    pad += [2*K]*h+[2*g for g in four(e)]
    assert len(pad)<=n-len(X)
    pad += [0]*(n-len(X)-len(pad))
    X+=pad;Y+=pad;Z+=pad
    assert all(valid(w,B,0)==0 and score(w)==t and len(w)==n for w in(X,Y,Z))
    assert parity(X)==parity(Y) and val(X,B)+val(Z,B)==2*val(Y,B)
    assert (val(X,B)!=val(Z,B))==(u!=v)
    return parity(X),parity(Z)
def main():
    keys=0;blocks=0;pairs=0
    for s in(0,1):
        words=list(product(range(2),repeat=12));g={}
        for w in words:g.setdefault(key(w,s),[]).append(w)
        assert len(g)==4080 and sum(len(v)==2 for v in g.values())==16
        for group in g.values():
            assert len(group)<=2 and len({w[-1] for w in group})==1 and len({sum(w) for w in group})==1
        keys+=len(words)
    for B in(256,264,512):
        for s,o,tail4 in product(range(2),range(2),product(range(2),repeat=4)):
            tail=tuple(x for x in tail4 for _ in range(2));row(B,s,o,tail);blocks+=1
    rng=random.Random(42)
    for B in(256,264):
        n=96;r=2
        for _ in range(50):
            u=[];v=[];s=0
            for i in range(r):
                if rng.randrange(3):
                    h=flip(P,s);tail=tuple(x for x in [rng.randrange(2) for _ in range(4)] for _ in range(2))
                    a=h+tail;b=flip(Q,s)+tail
                else:a=b=tuple(rng.randrange(2) for _ in range(12))
                if rng.randrange(2):a,b=b,a
                u.append(a);v.append(b);s=a[-1]
            for t in(9*n*B*B//32,5*n*B*B//16+1,n*B*B//3):
                a,b=build(B,n,t,u,v);c,d=build(B,n,t,v,u)
                assert (a,b)==(d,c)
                pairs+=2
    out={'schema':'4c-nonlinear-parity-cube-extension-v1','quotient_block_profiles':keys,'exact_active_blocks':blocks,'exact_padded_pairs':pairs,'status':'PASS'}
    pathlib.Path(__file__).with_name('result.json').write_text(json.dumps(out,indent=2)+'\n')
    print(out)
if __name__=='__main__':main()
