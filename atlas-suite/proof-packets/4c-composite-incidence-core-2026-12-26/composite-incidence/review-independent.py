from itertools import product
from fractions import Fraction as F
from math import isqrt
from random import Random
import json
# Exact reference distribution mass and domination for small odd/even k.
count=0
for M in range(1,7):
 B=4*M;k=3*M;n=4
 rows=[list(range(s*M,s*M+k))for s in (0,1)]
 sizes=[[sum(x%2==e for x in row)for e in (0,1)]for row in rows]
 assert all(sum(r)==k for r in sizes)
 A=[((),F(1),0)]
 for _ in range(n):
    A=[(w+(x,),v/(2*sizes[s][x%2]),x%2)for w,v,s in A for x in rows[s]]
 assert len(A)==k**n and sum(v for _,v,_ in A)==1
 assert all(F(1,k**n)<=v*(1+F(1,k))**n for _,v,_ in A)
 count+=len(A)
# Construct independent exact APs via four-square correction for odd/even composite M.
def four(r):
    tab={}
    for a in range(isqrt(r)+1):
      for b in range(a,isqrt(r-a*a)+1):tab[a*a+b*b]=(a,b)
    for x,p in tab.items():
      if r-x in tab:return p+tab[r-x]
    raise AssertionError
rng=Random(142);blocks=0
for M in (1440,1729,3600,4097,8190,8191):
 B=4*M;m=8;H=M//(4*m);assert H>=isqrt(M-1)
 for _ in range(4):
    g=[rng.randrange(1,H+1)for _ in range(m-4)]
    S0=sum(t*t for t in g);r=(-S0)%M;g+=list(four(r))
    S=sum(t*t for t in g);assert S%M==0 and S>0 and max(g)<=H
    delta=2*S//M;a=2*((M+7)//8);b=a+2*M;d=2*((M+1)//2)
    y=[2*rng.randrange(M+M//16,M+M//8)for _ in g];perm=list(reversed(range(m)));gg=[g[j]for j in perm];yy=[y[j]for j in perm]
    X=[a+delta,b,b+1,d]+[v+2*t for v,t in zip(y,g)]+[v-2*t for v,t in zip(yy,gg)]
    Y=[b+delta,a,b+1,d]+y+yy
    Z=[a+delta,b+1,b,d]+[v-2*t for v,t in zip(y,g)]+[v+2*t for v,t in zip(yy,gg)]
    for w in (X,Y,Z):
        s=0
        for x in w:assert s*M<=x<s*M+3*M;s=x%2
        assert s==0
    V=[sum(x*B**i for i,x in enumerate(w))for w in (X,Y,Z)]
    assert V[0]+V[2]==2*V[1] and V[0]!=V[2]
    assert len({sum(x*x for x in w)for w in (X,Y,Z)})==1
    assert Y[1]==a and Y[0]-b==delta and Y[3]==d and [(X[i+4]-Y[i+4])//2 for i in range(m)]==g
    blocks+=1
print(json.dumps(dict(exact_reference_prefix_words=count,composite_balance_APs=blocks,status='PASS')))
