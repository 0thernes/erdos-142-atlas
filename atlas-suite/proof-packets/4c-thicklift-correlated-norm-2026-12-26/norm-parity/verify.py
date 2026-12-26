from random import Random
from math import isqrt
from collections import defaultdict
import json
rng=Random(20261226)
def quad_weight(p,m):return sum(x!=(m%2) for x in p)%4
def good(p):return [j for j in range(len(p)//4) if p[4*j]==p[4*j+2] and p[4*j+1]!=p[4*j+3]]
def four(N):
    R=isqrt(N);tab={}
    for a in range(R+1):
      for b in range(R+1):
        s=a*a+b*b
        if s>N:break
        tab[s]=(a,b)
    for s,(a,b) in tab.items():
      if N-s in tab:return a,b,*tab[N-s]
    raise AssertionError('four squares absent')
def construct(B,m,p,p2,Q):
    n=len(p);D=max(m,B-1-m)
    J=[j for j in range(n//4) if p[4*j:4*j+4]!=p2[4*j:4*j+4]]
    assert J and all(j in good(p) and p2[4*j:4*j+4]==[p[4*j],p[4*j+3],p[4*j+2],p[4*j+1]] for j in J)
    frozen=set();words=[[None]*n for _ in range(3)];A=0
    for j in J:
      a=p[4*j];b=a+B//2;u=p[4*j+3];v=u+1
      T=((b,u,a,v),(a,v,b,u),(b,v,a,u))
      assert sorted(T[0])==sorted(T[1])==sorted(T[2])
      A+=sum((x-m)**2 for x in T[1])
      for i in range(4):
        pos=4*j+i;frozen.add(pos)
        for w,z in zip(words,T):w[pos]=z[i]
    tail=[i for i in range(n) if i not in frozen]
    reserved=[i for i in tail if p[i]==m%2][:4];assert len(reserved)==4
    free=[i for i in tail if i not in reserved]
    Qp=Q-A;r=isqrt(Qp//len(free));assert 2<=r<=D
    direction=1 if B-1-m>=m else -1
    R=Qp
    for i in free:
      q=(p[i]-m)%2;a=r-ifmod(r,q)
      assert 0<=a<=D
      x=m+direction*a;R-=a*a
      for w in words:w[i]=x
    assert R>=0 and R%4==0
    for i,a in zip(reserved,four(R//4)):
      assert 2*a<=D;x=m+direction*2*a
      for w in words:w[i]=x
    assert all(sum((x-m)**2 for x in w)==Q for w in words)
    assert [[x%2 for x in w] for w in words]==[p2,p,p]
    vals=[sum(x*B**i for i,x in enumerate(w)) for w in words]
    assert vals[0]+vals[2]==2*vals[1] and vals[0]!=vals[2]
    return R
def ifmod(r,q):return (r-q)%2
def hashval(p,v):
    r=0
    for a,b in zip(p,v):
      if a:r^=b
    return r
linear=0;nonlinear=0;maxR=0
for _ in range(300):
    B=1024;n=96;k=2;m=rng.randrange(B)
    p=[rng.randrange(2) for _ in range(n)];G=good(p)
    if len(G)<8 or sum(x==m%2 for x in p)<24:continue
    h=[rng.randrange(1<<k) for _ in range(n)]
    seen={};J=None
    for a in range(1<<(k+1)):
      Gs=[G[i] for i in range(k+1) if a>>i&1];v=0
      for j in Gs:v^=h[4*j+1]^h[4*j+3]
      if v in seen:
        J=set(Gs)^set(seen[v]);break
      seen[v]=Gs
    assert J
    p2=p[:]
    for j in J:p2[4*j+1],p2[4*j+3]=p2[4*j+3],p2[4*j+1]
    assert hashval(p,h)==hashval(p2,h)
    D=max(m,B-1-m);Q=n*D*D//2;Q-= (Q-quad_weight(p,m))%4
    maxR=max(maxR,construct(B,m,p,p2,Q));linear+=1
for _ in range(180):
    B=1024;n=96;m=rng.randrange(B);p=[rng.randrange(2) for _ in range(n)];Gs=good(p)
    if len(Gs)<6 or sum(x==m%2 for x in p)<24:continue
    # A nonlinear low-range parity colour; use an orbit collision on 4 blocks.
    def color(w):return sum((i+1)*w[i]*w[(i+7)%len(w)] for i in range(len(w)))%7
    seen={}
    for k in range(16):
      w=p[:]
      for i,j in enumerate(Gs[:4]):
        if k>>i&1:w[4*j+1],w[4*j+3]=w[4*j+3],w[4*j+1]
      c=color(w)
      if c in seen:p2=seen[c];p=w;break
      seen[c]=w
    else:raise AssertionError('no orbit collision')
    assert color(p)==color(p2)
    D=max(m,B-1-m);Q=n*D*D//2;Q-=(Q-quad_weight(p,m))%4
    maxR=max(maxR,construct(B,m,p,p2,Q));nonlinear+=1
assert linear and nonlinear
print(json.dumps({'linear_exact_selected_APs':linear,'nonlinear_parity_exact_selected_APs':nonlinear,'max_four_square_remainder':maxR,'status':'PASS'},indent=2))
