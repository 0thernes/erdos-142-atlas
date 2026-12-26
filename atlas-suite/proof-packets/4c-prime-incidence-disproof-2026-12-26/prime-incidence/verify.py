from pathlib import Path
from collections import defaultdict
from itertools import product
from math import isqrt
from fractions import Fraction as F
import json,random
P=Path(__file__).parent
def valid(w,B):
 prev=0;k=3*B//4
 for x in w:
  assert 0<=x<B
  a=0 if prev%2==0 else B-k
  assert a<=x<a+k,(w,x,a)
  prev=x
 return prev%2==0
def value(w,B):return sum(x*B**i for i,x in enumerate(w))
def norm(w):return sum(x*x for x in w)
def check(X,Y,Z,B,score=True):
 assert all(valid(w,B)for w in (X,Y,Z))
 assert value(X,B)+value(Z,B)==2*value(Y,B)
 assert len({value(w,B)for w in (X,Y,Z)})==3
 if score:assert norm(X)==norm(Y)==norm(Z)
 c=0
 for x,y,z in zip(X,Y,Z):
  d=x+z-2*y+c
  assert d%B==0;c=d//B;assert -1<=c<=1
 assert c==0
def block(P0,g,gg,y,yy,a,d):
 B=16*P0;S=sum(x*x for x in g);assert S==sum(x*x for x in gg) and S%P0==0
 assert sum(x*z for x,z in zip(g,y))==sum(x*z for x,z in zip(gg,yy))
 Delta=2*S//P0;b=a+B//2
 assert Delta%2==0 and a%2==d%2==0 and all(v%2==0 for v in y+yy)
 X=[a+Delta,b,b+1,d];Y=[b+Delta,a,b+1,d];Z=[a+Delta,b+1,b,d]
 assert norm(X)-norm(Y)==norm(Z)-norm(Y)==-B*Delta
 X += [v+4*x for v,x in zip(y,g)]+[v-4*x for v,x in zip(yy,gg)]
 Y += y+yy
 Z += [v-4*x for v,x in zip(y,g)]+[v+4*x for v,x in zip(yy,gg)]
 check(X,Y,Z,B);return X,Y,Z
# Exact DP norm congruence count and sample vectors in interval used by proof.
def congr(P0,m,H):
 counts=[0]*P0;counts[0]=1;paths={0:()}
 for j in range(m):
  nxt=[0]*P0;pp={}
  for s,c in enumerate(counts):
   if c:
    for v in range(1,H+1):
     t=(s+v*v)%P0;nxt[t]+=c
     if t not in pp:pp[t]=paths[s]+(v,)
  counts=nxt;paths=pp
 assert sum(counts)==H**m
 return counts[0],list(paths[0]) if counts[0]else None
rng=random.Random(20261226);cases=[];exact_blocks=0
for p in (257,521,1009,2017,4001):
 assert all(p%i for i in range(2,isqrt(p)+1))
 m=8;H=p//(4*m);count,g=congr(p,m,H)
 if g:
  for j in range(20):
   y=[rng.randrange((9*p+1)//2,(9*p+p//8)//2+1)*2 for _ in range(m)]
   perm=list(range(m));rng.shuffle(perm)
   gg=[g[i]for i in perm];yy=[y[i]for i in perm]
   a=2*rng.randrange((p+1)//2,(p+p//8)//2+1);d=2*rng.randrange(4*p,(8*p+p//8)//2+1)
   X,Y,Z=block(p,g,gg,y,yy,a,d);exact_blocks+=1
  cases.append(dict(prime=p,H=H,congruence_solutions=count,sample=g,example_midpoint_score=norm(Y)))
 else:cases.append(dict(prime=p,H=H,congruence_solutions=count,sample=None))
# Explicit original four-digit same-multiset trap.
for B in (16,32,48,64,160,256):
 for a in range(0,B//4-1,2):
  b=a+B//2
  for d in range(B//4,3*B//4,2):
   X=[a,b,b+1,d];Y=[b,a,b+1,d];Z=[a,b+1,b,d];check(X,Y,Z,B);assert sorted(X)==sorted(Y)==sorted(Z)
# Padding construction exact controls: choose arbitrary even free words and target residual
# requiring 0..3 residue pairs plus reserve maximal even squares and four-square remainder.
def squares4(t,M):
 tab={}
 for x in range(M+1):
  for y in range(x,M+1):
   v=x*x+y*y
   if v<=t:tab[v]=(x,y)
 for v,(x,y) in tab.items():
  if t-v in tab:return (x,y,*tab[t-v])
 raise AssertionError(t)
def pad(B,q,p,r,free):
 h=q%4;lead=[x for _ in range(h)for x in (1,B//2)]
 assert len(free)==p-len(lead)-r and all(v%2==0 for v in free)
 residual=q-norm(lead)-norm(free);M=(3*B//4-1)//2;assert residual%4==0 and 0<=residual//4<=(r-4)*M*M
 j,s=divmod(residual//4,M*M);tail=[2*M]*j+[2*v for v in squares4(s,M)]+[0]*(r-j-4)
 out=lead+free+tail;assert len(out)==p and valid(out,B) and norm(out)==q;return out
pads=0
for B in (32,80,176,272,528):
 M=(3*B//4-1)//2
 for h in range(4):
  for j in range(10):
   p=36;r=14;free=[2*rng.randint(B//8,B//4)for _ in range(p-2*h-r)]
   residual=rng.randint(0,(r-4)*M*M)
   q=norm([x for _ in range(h)for x in(1,B//2)])+norm(free)+4*residual
   assert q%4==h;pad(B,q,p,r,free);pads+=1
out=dict(status='PASS',exact_blocks=exact_blocks,congruence_controls=cases,padding_controls=pads,scope='finite arithmetic controls only; asymptotic proof in README')
(P/'verified.json').write_text(json.dumps(out,indent=2)+chr(10));print(json.dumps(out))
