from math import isqrt
from random import Random
import json
rng=Random(20261226)
def addbasis(b,x,mask):
 while x:
  i=x.bit_length()-1
  if i not in b:b[i]=(x,mask);return None
  v,r=b[i];x^=v;mask^=r
 return mask
def all_fiber(d,e,k,target):
 m=len(d);b={}
 for i,x in enumerate(d):addbasis(b,x,1<<i)
 E=[]
 for i,x in enumerate(e):
  old=len(b);addbasis(b,x,1<<(m+i))
  if len(b)>old:E.append(i)
 assert m>2*len(b)
 x=target;coeff=0
 while x:
  v,r=b[x.bit_length()-1];x^=v;coeff^=r
 C={};D=0
 for i in range(m):
  if i in E:continue
  z=addbasis(C,(d[i]<<k)|e[i],1<<i)
  if z is not None:D=z;break
 assert D
 out=[]
 for i in range(m):
  a=(coeff>>i)&1;b=(coeff>>(m+i))&1
  if D>>i&1:
   assert not b
   out.append((2,1,0) if not a else (1,2,3))
  else:
   x=(2 if a else 1) if not b else (3 if a else 0)
   out.append((x,x,x))
 return out
def four(N):
 R=isqrt(N);a={}
 for x in range(R+1):
  for y in range(R+1):
   s=x*x+y*y
   if s>N:break
   a[s]=x,y
 for s,v in a.items():
  if N-s in a:return *v,*a[N-s]
 raise AssertionError
def eq(w,B):return sum(x*B**i for i,x in enumerate(w))
def hashv(p,v):
 z=0
 for a,b in zip(p,v):
  if a:z^=b
 return z
cases=0;neg=0
for _ in range(150):
 B=1026;n=160;k=2;L=rng.randrange(B//2);U=rng.randrange(L+B//2,B);m=rng.randrange(L,U+1);D=max(m-L,U-m)
 a=L;b=a+B//2;u=L;v=u+1
 X,Y,Z,W=(b,u,a,v),(a,v,b,u),(b,v,a,u),(a,u,b,v)
 ranks=(Z,Y,X,W)
 p=[rng.randrange(2) for i in range(n)];G=[j for j in range(n//4) if p[4*j]!=p[4*j+2] and p[4*j+1]!=p[4*j+3]]
 if len(G)<2*k+1:continue
 J=G[:2*k+1];h=[rng.randrange(1<<k) for _ in p]
 d=[];e=[];target=0
 for j in J:
  z=[hashv([x%2 for x in w],h[4*j:4*j+4]) for w in ranks]
  d.append(z[2]^z[1]);e.append(z[0]^z[1])
  target^=hashv(p[4*j:4*j+4],h[4*j:4*j+4])^z[1]
 choice=all_fiber(d,e,k,target)
 words=[[None]*n for _ in range(3)];A=0;frozen=set()
 for j,C in zip(J,choice):
  if C==(1,2,3):neg+=1
  T=[ranks[i] for i in C];A+=sum((x-m)**2 for x in T[0])
  for i in range(4):
   frozen.add(4*j+i)
   for w,t in zip(words,T):w[4*j+i]=t[i]
 Q=n*D*D//2;Q-=(Q-sum(z!=m%2 for z in p))%4
 tail=[i for i in range(n) if i not in frozen];res=[i for i in tail if p[i]==m%2][:4];assert len(res)==4
 free=[i for i in tail if i not in res];R=Q-A;root=isqrt(R//len(free));direction=1 if U-m>=m-L else -1
 for i in free:
  amp=root-(root-(p[i]-m)%2)%2;assert amp<=D
  R-=amp*amp
  for w in words:w[i]=m+direction*amp
 assert R>=0 and R%4==0
 for i,amp in zip(res,four(R//4)):
  assert 2*amp<=D
  for w in words:w[i]=m+direction*2*amp
 assert all(set(w)<=set(range(L,U+1)) and sum((x-m)**2 for x in w)==Q and hashv([x%2 for x in w],h)==hashv(p,h) for w in words)
 xx,yy,zz=[eq(w,B) for w in words];assert xx+zz==2*yy and xx!=zz
 cases+=1
assert cases and neg
print(json.dumps({'B_mod4_eq2_selected_actual_APs':cases,'negative_step_blocks':neg,'status':'PASS'},indent=2))
