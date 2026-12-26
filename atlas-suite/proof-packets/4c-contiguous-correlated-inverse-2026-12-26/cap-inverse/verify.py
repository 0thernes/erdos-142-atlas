from fractions import Fraction as F
from pathlib import Path
import json,math,hashlib
P=Path(__file__).parent;src=P.parent/'correlated-reachability'
pins={'reachable-local.json':'2a1e31a457190c400daab9ac607004ba7f252552dd2cc22261fb8dc3bb90f4f0','candidate-local.json':'1b44f5d238913058db02e6091207d1b4530d8ed27e02233dd9baa67b2f17f722','candidate.json':'71272aab004246824d9cf5ece7008fa93f7371bb32de77d9a93f5c1a3973923f'}
assert all(hashlib.sha256((src/n).read_bytes()).hexdigest()==v for n,v in pins.items())
d=json.loads((src/'reachable-local.json').read_text());q=json.loads((src/'candidate-local.json').read_text());prev=list(map(F,json.loads((src/'candidate.json').read_text())['b']))
N=d['N'];L=F(-1,2);U=F(1);dx=(U-L)/N;g=-F(1,6);tau=F(1,2);l=list(map(F,d['l']));W=q['W'];R=d['R'];z=[L+(F(i)+F(1,2))*dx for i in range(N)];bd=[L+i*dx for i in range(N+1)]
upper=[min(a+F(3,4),F(1),p+F(1,100)) for a,p in zip(l,prev)]
rows=[]
for i in range(N):
 a=l[i];h=a+F(1,2);z0=z[i];u=upper[i];segs=[]
 for j in range(N):
  # raw low child belongs [bd_j,bd_{j+1}], solve explicitly for representative w
  lo=max(a,(bd[j]-g*z0+2*tau/3)/2)
  hi=min(h,u,(bd[j+1]-g*z0+2*tau/3)/2)
  if lo<hi:segs.append((lo,hi,W[j]))
  # raw high child decreasing in w
  lo=max(h,(-2*g*z0+2+4*tau/3-bd[j+1])/4)
  hi=min(u,(-2*g*z0+2+4*tau/3-bd[j])/4)
  if lo<hi:segs.append((lo,hi,W[j]))
 segs.sort()
 assert all(segs[j][1]<=segs[j+1][0] for j in range(len(segs)-1))
 rows.append(segs)
def beta(lam):
 out=[]
 for i,segs in enumerate(rows):
  need=lam*W[i]
  for lo,hi,w in segs:
   mass=(hi-lo)*w
   if mass>=need:out.append(lo+need/w);break
   need-=mass
  else:return None,dict(row_impossible=i,missing=str(need))
 bad=[(sum(out[i] for i in t),t)for t in R if sum(out[i] for i in t)>F(3,2)]
 if bad:
  v,t=max(bad);return None,dict(cap_triple=t,cap_sum=str(v))
 return out,None
# Independent direct evaluation for returned cap vector.
def direct(i,b):
 return sum(max(F(0),min(b,hi)-lo)*w for lo,hi,w in rows[i])
# exact bisection on decimal grid
lo=0;hi=600000000
while lo+1<hi:
 m=(lo+hi)//2
 if beta(F(m,10**9))[0] is not None:lo=m
 else:hi=m
lam=F(lo,10**9);b,err=beta(lam);assert err is None
_,neg=beta(F(hi,10**9));assert neg is not None
assert all(b_i<=up and direct(i,b_i)>=lam*W[i] for i,(b_i,up) in enumerate(zip(b,upper)))
assert all(sum(b[i]for i in t)<=F(3,2) for t in R)
# Exact optimum: smallest max-row ratio is a universal upper for fixed W.
exact_lim,limiting=min((sum((hi-lo)*w for lo,hi,w in segs)/W[i],i) for i,segs in enumerate(rows))
exact_caps,err=beta(exact_lim);assert err is None and limiting==6 and exact_lim==F(211712309355044417,367614752850000000)
assert exact_caps[limiting]==upper[limiting] and all(direct(i,v)>=exact_lim*W[i] for i,v in enumerate(exact_caps))
v,t=max((sum(exact_caps[i] for i in t),t) for t in R);assert v<=F(3,2)
out=dict(exact_optimum=str(exact_lim),exact_caps=list(map(str,exact_caps)),limiting_row=limiting,limiting_upper=str(upper[limiting]),tightest_triple=t,tightest_triple_slack=str(F(3,2)-v),status='PASS',lambda_=str(lam),lambda_decimal=float(lam),next_grid_rejected=str(F(hi,10**9)),negative_certificate=neg,caps=list(map(str,b)),states=N,reachable_triples=len(R),segments=sum(map(len,rows)),scope='exact optimum for FIXED W, fixed l, fixed safe trust region and fixed R, not global graph optimum')
(P/'result.json').write_text(json.dumps(out,indent=2)+chr(10));print(json.dumps({k:v for k,v in out.items() if k not in ('caps','exact_caps')}))
