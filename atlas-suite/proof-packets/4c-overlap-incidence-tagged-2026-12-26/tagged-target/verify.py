from fractions import Fraction as F
from pathlib import Path
from itertools import permutations
import json,math,numpy as np,hashlib
P=Path(__file__).parent;src=P
pins={'reachable-local.json':'2a1e31a457190c400daab9ac607004ba7f252552dd2cc22261fb8dc3bb90f4f0','candidate-local.json':'1b44f5d238913058db02e6091207d1b4530d8ed27e02233dd9baa67b2f17f722'}
assert all(hashlib.sha256((src/n).read_bytes()).hexdigest()==v for n,v in pins.items())
d=json.loads((src/'reachable-local.json').read_text());q=json.loads((src/'candidate-local.json').read_text());data=json.loads((P/'tagged.json').read_text())
N=d['N'];L=F(-1,2);U=F(1);dx=(U-L)/N;g=-F(1,6);tau0=F(1,2);l=list(map(F,d['l']));b=list(map(F,q['b']));W=q['W'];z=[L+(F(i)+F(1,2))*dx for i in range(N)];bd=[L+i*dx for i in range(N+1)];ts={int(s):F(v)for s,v in data['tags'].items()};tags=sorted(map(F,data['relations']));assert tags==[F(9,20),F(1,2)]
trust=F(data['trust']);assert trust==F(1,1000)
def intervals(i,u):
 a=l[i];x=z[i];h=a+F(1,2)
 return max(L,g*x+2*a-2*tau0/3),min(U,g*x+2*min(h,u)-2*tau0/3),max(L,-2*g*x-4*u+2+4*tau0/3),min(U,-2*g*x-4*h+2+4*tau0/3)
ranges=[intervals(i,min(a+F(3,4),F(1),v+trust))for i,(a,v)in enumerate(zip(l,b))]
targets=[g*x for x in z]
D=math.lcm(*(v.denominator for r in ranges for v in r),*(v.denominator for v in bd),*(v.denominator for v in targets),*(v.denominator for v in tags));assert max(abs(v*D)for r in ranges for v in r)<10**15
ri=np.array([[int(v*D)for v in r]for r in ranges],dtype=np.int64);bi=np.array([int(v*D)for v in bd],dtype=np.int64);ti=np.array([int(v*D)for v in targets],dtype=np.int64)
low=[(np.maximum(bi[:-1],r[0]),np.minimum(bi[1:],r[1]))for r in ri];high=[(np.maximum(bi[:-1],r[2]),np.minimum(bi[1:],r[3]))for r in ri]
checks=[]
for tag in tags:
 R={tuple(t)for t in data['relations'][str(tag)]}
 bound=(2*abs(tag-tau0)+F(3,2)*dx)/(1-abs(g))
 bot=((-bound+F(3,2))/dx-F(3,2)).__ceil__();top=((bound+F(3,2))/dx-F(3,2)).__floor__()
 full={(i,j,k)for i in range(N)for j in range(i,N)for k in range(max(j,bot-i-j),min(N-1,top-i-j)+1)}
 assert R<=full
 assert all(sum(b[i]for i in t)<=1+tag and F(1,2)+sum(l[i]for i in t)>=tag for t in R)
 outside=np.array(sorted({u for t in full-R for u in permutations(t)}),dtype=np.int64).T
 x,y,k=outside
 def no_out(a,c,e,target):
  lo1,hi1=a[0][x],a[1][x];lo2,hi2=c[0][y],c[1][y];lo3,hi3=e[0][k],e[1][k]
  assert not np.any((lo1<=hi1)&(lo2<=hi2)&(lo3<=hi3)&(lo1+lo2+lo3<=target)&(hi1+hi2+hi3>=target))
 seeds=[s for s in range(N) if ts.get(s,tau0)==tag]
 for s in seeds:no_out(low[s],low[s],high[s],0)
 for i,j,k0 in R:no_out(low[i],low[j],low[k0],ti[i]+ti[j]+ti[k0]+int(2*(tag-tau0)*D))
 checks.append(dict(tag=str(tag),states=len(seeds),relation=len(R),full=len(full),outside_tests=(len(seeds)+len(R))*len(x)))
# Tail shifts change no volume: verify matrix anew with actual b.
Psum=[0]
for w in W:Psum.append(Psum[-1]+w)
def integral(lo,hi):
 if lo>=hi:return F(0)
 assert L<=lo<hi<=U
 def prim(x):
  t=(x-L)/dx;k=min(t.numerator//t.denominator,N-1)
  return dx*(Psum[k]+(t-k)*W[k])
 return prim(hi)-prim(lo)
rat=[]
for i in range(N):
 lo,hi,hlo,hhi=intervals(i,min(l[i]+F(3,4),F(1),b[i]));rat.append((integral(lo,hi)/2+integral(hlo,hhi)/4)/W[i])
m=min(rat);lam=F((m*10**9).__floor__(),10**9);assert lam==F(71988499,125000000)
out=dict(status='PASS',checks=checks,terminal_length=str((1+min(tags)-max(tags))/3),lambda_=str(lam),scope='actual tagged-target finite graph, no rate improvement; no global claim')
(P/'verified.json').write_text(json.dumps(out,indent=2)+chr(10));print(json.dumps(out))
