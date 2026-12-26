from fractions import Fraction as F
from pathlib import Path
from math import lcm
import itertools,json
r=json.loads(Path('reachable-local.json').read_text());c=json.loads(Path('candidate-local.json').read_text());p=json.loads(Path('candidate.json').read_text())
N=r['N'];L=F(-1,2);U=F(1);Dlt=(U-L)/N;g=F(-1,6);tau=F(1,2)
z=[L+(i+F(1,2))*Dlt for i in range(N)];grid=[L+i*Dlt for i in range(N+1)]
ell=list(map(F,r['l']));b=list(map(F,c['b']));pre=list(map(F,p['b']));W=c['W'];upper=[min(x+F(3,4),1,y+F(1,100)) for x,y in zip(ell,pre)]
R={tuple(x) for x in r['R']};full={t for t in itertools.combinations_with_replacement(range(N),3) if abs(sum(z[i] for i in t))<=F(9,5)*Dlt}
assert len(full)==3168 and len(R)==2066 and R<=full
assert all(x<=y+F(1,100) for x,y in zip(b,pre))
assert all(sum(b[i] for i in t)<=F(3,2) for t in R)
def ranges(i,cap):
    a=ell[i];h=a+F(1,2);u=min(cap,a+F(3,4),1)
    f=lambda w:g*z[i]+2*w-2*tau/3
    v=lambda w:-2*g*z[i]-4*w+2+4*tau/3
    return ((max(L,f(a)),min(U,f(min(h,u)))),(max(L,v(u)),min(U,v(h))))
allranges=[ranges(i,up) for i,up in enumerate(upper)]
D=lcm(*(v.denominator for s in allranges for row in s for v in row),*(v.denominator for v in grid),*((g*v).denominator for v in z))
B=[int(v*D) for v in grid];dl=B[1]-B[0];Z=[int(g*v*D) for v in z]
raw=[[(int(a*D),int(b*D))for a,b in s]for s in allranges]
# Forward pair interval sum, solve the third raw child's allowable range,
# then list exactly the grid bins that intersect it (both closed endpoints).
P=[]
for s in raw:
    P.append([[(i,max(a,B[i]),min(b,B[i+1]))for i in range(N) if max(a,B[i])<=min(b,B[i+1])]for a,b in s])
count=0;found=set();pairchecks=0
def check(i,j,k,kind,target):
 global count,pairchecks
 for x,a,b in P[i][0]:
  for y,u,v in P[j][0]:
   pairchecks+=1
   q,s=raw[k][kind]
   lo=max(q,target-b-v);hi=min(s,target-a-u)
   if lo>hi:continue
   k0=max(0,-(-(lo-B[0])//dl)-1)
   k1=min(N-1,(hi-B[0])//dl)
   for zz in range(k0,k1+1):
    t=tuple(sorted((x,y,zz)));assert t in R
    count+=1;found.add(t)
for i in range(N):check(i,i,i,1,0)
for i,j,k in R:check(i,j,k,0,Z[i]+Z[j]+Z[k])
# Direct binwise raw interval intersection (no prefix sums).
def mass(a,b):return sum(max(F(0),min(b,y)-max(a,x))*w for x,y,w in zip(grid,grid[1:],W)) if a<b else F(0)
rat=[]
for i,v in enumerate(b):
    lo,hi=ranges(i,v)
    rat.append((mass(*lo)/2+mass(*hi)/4)/W[i])
assert min(rat)==F(192289784992946341,333889766400000000)
bad=[(sum(b[i] for i in t),t) for t in full-R if sum(b[i] for i in t)>F(3,2)]
assert len(bad)==15 and max(bad)==(F(150687431,100000000),(6,44,46))
print(json.dumps(dict(forward_pair_intervals=pairchecks,forward_admitted_output_triples=count,
                      unique_output_relation=len(found),state_rows=N,min_ratio=str(min(rat)),excluded_cap_violations=len(bad),status='PASS')))
