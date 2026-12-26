from itertools import product
from math import isqrt
import json, pathlib
def four(n):
    pairs={}
    for a in range(isqrt(n)+1):
        for b in range(isqrt(n-a*a)+1):
            pairs.setdefault(a*a+b*b,(a,b))
    for k,p in pairs.items():
        if n-k in pairs:return (*p,*pairs[n-k])
    raise AssertionError(n)
def score(v): return sum(x*x for x in v)
def parity(v):return tuple(x%2 for x in v)
def val(v,B):return sum(x*B**i for i,x in enumerate(v))
def valid(v,B):
    s=0
    for x in v:
        assert 0<=x<B
        assert (0<=x<3*B//4 if s==0 else B//4<=x<B)
        s=x%2
    return s==0
def triple(B,orientation):
    M=B//4; a=0; b=2*M; d=M; D=2
    X=[a+D,b,b+1,d]; Y=[b+D,a,b+1,d]; Z=[a+D,b+1,b,d]
    if orientation:
        for v in (X,Y,Z):
            for i in (1,2):v[i]+=1
    for g in four(M if not orientation else M//2):
        X.extend((M+2*g,M-2*g));Y.extend((M,M));Z.extend((M-2*g,M+2*g))
    assert all(valid(v,B) for v in (X,Y,Z))
    assert score(X)==score(Y)==score(Z)
    assert val(X,B)+val(Z,B)==2*val(Y,B)
    assert len({val(v,B) for v in (X,Y,Z)})==3
    return X,Y,Z
def build(B,n,t,u,v):
    r=len(u); X=[];Y=[];Z=[]
    for a,b in zip(u,v):
        x,y,z=triple(B,a)
        if a==b:x=y=z=y
        X.extend(x);Y.extend(y);Z.extend(z)
    assert score(X)==score(Y)==score(Z)
    M=B//4; j=(t-r)%4; pad=[1,M]*j
    rem=t-score(X)-score(pad)
    assert rem>=0 and rem%4==0
    K=(3*M-2)//2
    h,e=divmod(rem//4,K*K)
    pad += [2*K]*h+[2*g for g in four(e)]
    assert len(pad)<=n-12*r
    pad += [0]*(n-12*r-len(pad))
    X+=pad;Y+=pad;Z+=pad
    assert all(valid(q,B) and len(q)==n and score(q)==t for q in (X,Y,Z))
    assert val(X,B)+val(Z,B)==2*val(Y,B)
    assert parity(X)==parity(Y)
    assert (parity(X)!=parity(Z))==(u!=v)
    return parity(X),parity(Z)
def main():
    cnt=0; block=0
    for B in range(256,513,8):
        p=triple(B,0);q=triple(B,1)
        assert parity(p[0])==parity(p[1])==parity(q[2]) and parity(q[0])==parity(q[1])==parity(p[2])
        block+=2
    for B in (256,264):
        n=96;r=n//48;cube=list(product(range(2),repeat=r))
        for t in (n*B*B//4,5*n*B*B//16,5*n*B*B//16+1, n*B*B//3):
            profiles={}
            for u in cube:
                for v in cube:
                    a,b=build(B,n,t,u,v)
                    assert profiles.setdefault(u,a)==a and profiles.setdefault(v,b)==b
                    cnt+=1
            assert len(set(profiles.values()))==2**r
    out={'schema':'4c-nonlinear-parity-cube-controls-v1','block_certificates':block,'ordered_cube_pairs_including_diagonals':cnt,'status':'PASS'}
    pathlib.Path(__file__).with_name('result.json').write_text(json.dumps(out,indent=2)+'\n')
    print(out)
if __name__=='__main__': main()
