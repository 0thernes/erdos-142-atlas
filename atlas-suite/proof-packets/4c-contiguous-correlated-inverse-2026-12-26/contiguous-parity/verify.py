from random import Random
from math import isqrt
import json
rng=Random(20261226)
def four(N):
 R=isqrt(N);d={}
 for a in range(R+1):
  for b in range(R+1):
   s=a*a+b*b
   if s>N:break
   d[s]=(a,b)
 for s,(a,b) in d.items():
  if N-s in d:return a,b,*d[N-s]
 raise AssertionError('no squares')
def val(w,B):return sum(x*B**i for i,x in enumerate(w))
cases=0;negative=0
for _ in range(180):
 B=1024;n=128;L=rng.randrange(B//2);U=rng.randrange(L+B//2,B);s=U-L+1
 assert s>B//2
 m=rng.randrange(L,U+1);D=max(m-L,U-m);a=L;b=a+B//2;u=L;v=u+1
 X,Y,Z,W=(b,u,a,v),(a,v,b,u),(b,v,a,u),(a,u,b,v)
 p=[rng.randrange(2) for _ in range(n)]
 G=[j for j in range(n//4) if p[4*j]==p[4*j+2]==a%2 and p[4*j+1]!=p[4*j+3]]
 if len(G)<2:continue
 J=rng.sample(G,rng.randrange(1,min(3,len(G))+1))
 p2=p[:];words=[[None]*n for _ in range(3)];frozen=set();A=0
 for j in J:
  start=4*j;h=p[start:start+4]
  T=(X,Y,Z) if [z%2 for z in Y]==h else (Y,X,W)
  assert [z%2 for z in T[1]]==h
  if T[1]==X:negative+=1
  p2[start+1],p2[start+3]=p2[start+3],p2[start+1]
  A+=sum((z-m)**2 for z in T[1])
  for i in range(4):
   frozen.add(start+i)
   for w,T0 in zip(words,T):w[start+i]=T0[i]
 tail=[i for i in range(n) if i not in frozen]
 res=[i for i in tail if p[i]==m%2][:4]
 if len(res)<4:continue
 free=[i for i in tail if i not in res]
 Q=n*D*D//2;Q-=(Q-sum(z!=m%2 for z in p))%4
 Qp=Q-A
 assert Qp>0
 r=isqrt(Qp//len(free));direction=1 if U-m>=m-L else -1;R=Qp
 for i in free:
  d=r-(r-(p[i]-m)%2)%2
  assert 0<=d<=D
  R-=d*d
  for w in words:w[i]=m+direction*d
 assert R>=0 and R%4==0
 for i,d in zip(res,four(R//4)):
  if 2*d>D:break
  for w in words:w[i]=m+direction*2*d
 else:
  assert all(L<=x<=U for w in words for x in w)
  assert [[x%2 for x in w] for w in words]==[p2,p,p]
  assert all(sum((x-m)**2 for x in w)==Q for w in words)
  x,y,z=map(lambda w:val(w,B),words);assert x+z==2*y and x!=z
  cases+=1
assert cases and negative
print(json.dumps({'exact_contiguous_APs':cases,'swapped_midpoint_blocks':negative,'status':'PASS'},indent=2))
