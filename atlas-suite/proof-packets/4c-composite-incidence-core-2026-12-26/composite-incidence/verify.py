from pathlib import Path
from math import isqrt
from fractions import Fraction as F
import json,random
P=Path(__file__).parent
rng=random.Random(20261226)
def four(t):
 r=isqrt(t);tab={}
 for x in range(r+1):
  for y in range(x,r+1):
   q=x*x+y*y
   if q>t:break
   tab[q]=(x,y)
 for q,xy in tab.items():
  if t-q in tab:return (*xy,*tab[t-q])
 raise AssertionError(t)
def valid(w,B):
 prev=0;k=3*B//4
 for x in w:
  lo=0 if prev%2==0 else B-k
  assert lo<=x<lo+k;prev=x
 assert prev%2==0
def value(w,B):return sum(x*B**i for i,x in enumerate(w))
def Q(w):return sum(v*v for v in w)
def block(M,m,g,gg,y,yy,a,d):
 B=4*M;S=sum(x*x for x in g);assert S==sum(x*x for x in gg) and S%M==0
 assert sum(x*v for x,v in zip(g,y))==sum(x*v for x,v in zip(gg,yy))
 D=2*S//M;b=a+B//2;assert D%2==0
 X=[a+D,b,b+1,d];Y=[b+D,a,b+1,d];Z=[a+D,b+1,b,d]
 assert Q(X)-Q(Y)==Q(Z)-Q(Y)==-B*D
 X += [v+2*x for v,x in zip(y,g)]+[v-2*x for v,x in zip(yy,gg)]
 Y += y+yy
 Z += [v-2*x for v,x in zip(y,g)]+[v+2*x for v,x in zip(yy,gg)]
 for w in (X,Y,Z):valid(w,B)
 assert Q(X)==Q(Y)==Q(Z) and value(X,B)+value(Z,B)==2*value(Y,B) and len({value(X,B),value(Y,B),value(Z,B)})==3
 c=0
 for x,y,z in zip(X,Y,Z):
  q=x+z-2*y+c;assert q%B==0;c=q//B
 assert c==0
 # Exact injection reconstruction.
 assert Y[1]==a and Y[3]==d and Y[0]-(a+B//2)==D
 assert [(x-y)//2 for x,y in zip(X[4:4+m],Y[4:4+m])]==g
 assert [(y-x)//2 for x,y in zip(X[4+m:],Y[4+m:])]==gg
 return Q(Y)
cases=[]
for M in (4096,4097,5000,5001,8191,8192,10000,10001):
 m=8;H=M//(4*m);assert H>=isqrt(M-1)
 tests=[];parity=[]
 for s in (0,1):
  digits=range(s*M,s*M+3*M);n=[sum(x%2==e for x in digits)for e in (0,1)];assert sum(n)==3*M
  assert all(F(3*M-1,2)<=v<=F(3*M+1,2)for v in n)
  parity.append(n)
 for j in range(12):
  g=[rng.randint(1,H)for _ in range(m-4)];r=(-sum(x*x for x in g))%M;corr=four(r);assert sum(x*x for x in corr)==r and all(0<=x<=H for x in corr);g+=list(corr)
  y=[2*rng.randint(M+M//32,M+M//8)for _ in range(m)];perm=list(range(m));rng.shuffle(perm);gg=[g[i]for i in perm];yy=[y[i]for i in perm]
  a=2*rng.randint(M//8,M//4-1);d=2*rng.randint((M+1)//2,M)
  tests.append(block(M,m,g,gg,y,yy,a,d))
 cases.append(dict(M=M,B=4*M,parity_counts=parity,examples=len(tests),first_score=tests[0]))
out=dict(status='PASS',cases=cases,exact_blocks=sum(x['examples']for x in cases),scope='finite controls of all-multiple-four theorem, analytic proof separately')
(P/'result.json').write_text(json.dumps(out,indent=2)+chr(10));print(json.dumps(out))
