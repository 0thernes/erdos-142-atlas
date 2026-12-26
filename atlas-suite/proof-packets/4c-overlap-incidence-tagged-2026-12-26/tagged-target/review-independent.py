from fractions import Fraction as F
from pathlib import Path
from math import lcm
from itertools import combinations_with_replacement
import json
r=json.loads(Path('reachable-local.json').read_text());c=json.loads(Path('candidate-local.json').read_text());tag=json.loads(Path('tagged.json').read_text())
N=r['N'];L=F(-1,2);U=F(1);dx=(U-L)/N;g=F(-1,6);tau=F(1,2)
z=[L+(i+F(1,2))*dx for i in range(N)];grid=[L+i*dx for i in range(N+1)]
ell=list(map(F,r['l']));b=list(map(F,c['b']));W=c['W'];upper=[min(x+F(3,4),1,y+F(tag['trust'])) for x,y in zip(ell,b)]
tags={int(i):F(x) for i,x in tag['tags'].items()}
Rt={F(t):{tuple(x) for x in R} for t,R in tag['relations'].items()}
def ranges(i,cap):
    a=ell[i];h=a+F(1,2);u=min(cap,a+F(3,4),1)
    f=lambda w:g*z[i]+2*w-2*tau/3
    v=lambda w:-2*g*z[i]-4*w+2+4*tau/3
    return ((max(L,f(a)),min(U,f(min(h,u)))),(max(L,v(u)),min(U,v(h))))
allranges=[ranges(i,up) for i,up in enumerate(upper)]
D=lcm(*(v.denominator for s in allranges for row in s for v in row),*(v.denominator for v in grid),*((g*v).denominator for v in z),*(t.denominator for t in Rt))
B=[int(v*D) for v in grid];dl=B[1]-B[0];Z=[int(g*v*D) for v in z]
raw=[[(int(a*D),int(b*D))for a,b in s]for s in allranges]
P=[]
for s in raw:
    P.append([[(i,max(a,B[i]),min(b,B[i+1]))for i in range(N) if max(a,B[i])<=min(b,B[i+1])]for a,b in s])
out=[]
for t,R in Rt.items():
 count=0;found=set();pairchecks=0
 def check(i,j,k,kind,target):
  global count,pairchecks
  for x,a,b0 in P[i][0]:
   for y,u,v in P[j][0]:
    pairchecks+=1
    q,s=raw[k][kind]
    lo=max(q,target-b0-v);hi=min(s,target-a-u)
    if lo>hi:continue
    k0=max(0,-(-(lo-B[0])//dl)-1);k1=min(N-1,(hi-B[0])//dl)
    for zz in range(k0,k1+1):
      v=tuple(sorted((x,y,zz)));assert v in R
      count+=1;found.add(v)
 E=(2*abs(t-tau)+3*dx/2)/(1-abs(g))
 assert all(abs(sum(z[i] for i in s))<=E and sum(b[i] for i in s)<=1+t and F(1,2)+sum(ell[i] for i in s)>=t for s in R)
 for i in range(N):
    if tags.get(i,tau)==t:check(i,i,i,1,0)
 for i,j,k in R:check(i,j,k,0,Z[i]+Z[j]+Z[k]+int(2*(t-tau)*D))
 out.append(dict(tag=str(t),input_relation=len(R),output_relation=len(found),forward_pair_intervals=pairchecks,admitted_output_checks=count))
assert (1+min(Rt)-max(Rt))/3==F(19,60)
assert Rt[tau]=={tuple(x) for x in r['R']}
def mass(a,b):return sum(max(F(0),min(b,y)-max(a,x))*w for x,y,w in zip(grid,grid[1:],W)) if a<b else F(0)
rat=[]
for i,v in enumerate(b):
 lo,hi=ranges(i,v);rat.append((mass(*lo)/2+mass(*hi)/4)/W[i])
assert min(rat)==F(192289784992946341,333889766400000000)
print(json.dumps(dict(tags=out,state_rows=N,min_ratio=str(min(rat)),terminal_length='19/60',status='PASS')))
