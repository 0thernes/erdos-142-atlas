from fractions import Fraction as F
from pathlib import Path
import json,hashlib,math,numpy as np
P=Path(__file__).parent;src=P;cs=P/'lower-cert.json';assert hashlib.sha256(cs.read_bytes()).hexdigest()=='9b773016f1684ee8f4f226c6607d028fab7c1b81c32e13a44572e9bf6a30d89c'
c=json.loads(cs.read_text());N=c['all_state_cells'];L=F(-1,2);U=F(1);dx=(U-L)/N;g=F(c['g']);tau=F(c['tau']);ll=list(map(F,c['l']));caps=list(map(F,json.loads((src/'correlated-cap.json').read_text())['cap_values']));a,b=json.loads((P/'core.json').read_text())['core'];n=b-a+1;Jlo=L+a*dx;Jhi=L+(b+1)*dx
assert (a,b,n,Jlo,Jhi)==(325,3957,3633,F(-1211,3072),F(1211,1536))
def rs(i,l,cap,lo,hi):
 z=L+(F(i)+F(1,2))*dx;u=min(cap,l+F(3,4),F(1));h=l+F(1,2)
 return max(lo,g*z+2*l-2*tau/3),min(hi,g*z+2*min(h,u)-2*tau/3),max(lo,-2*g*z-4*u+2+4*tau/3),min(hi,-2*g*z-4*h+2+4*tau/3)
def children(indices):
 out=set()
 for i in indices:
  lo,hi,hlo,hhi=rs(i,ll[i],caps[i],L,U)
  for x,y in ((lo,hi),(hlo,hhi)):
   if x<y:out.update(range(max(0,((x-L)/dx).__floor__()),min(N,((y-L)/dx).__ceil__())))
 return out
core=set(range(a,b+1));assert children(range(N))==core and children(core)==core
target=F(4535301,7812500)
def bracket(cap,l,W):
 assert len(cap)==len(l)==len(W)==n and min(l)>=0 and min(W)>0
 D=math.lcm(2,*(x.denominator for x in cap));arr=np.array([int(x*D)for x in cap],dtype=np.int64);assert max(abs(int(v))for v in arr)<10**15
 pm=[]
 for s in range(2*n-1):
  j0=max(0,s-n+1);j1=min(n-1,s)
  pm.append(int(np.max(arr[j0:j1+1]+arr[s-j1:s-j0+1][::-1])))
 T=N-3*a
 for i in range(n):
  q=pm[max(0,T-3-i):min(2*n-2,T-i)+1]
  if q:assert int(arr[i])+max(q)<=3*D//2
 ps=[0]
 for w in W:ps.append(ps[-1]+w)
 def integral(lo,hi):
  if lo>=hi:return F(0)
  assert Jlo<=lo<hi<=Jhi
  def prim(x):
   t=(x-Jlo)/dx;k=min(t.numerator//t.denominator,n-1)
   return dx*(ps[k]+(t-k)*W[k])
  return prim(hi)-prim(lo)
 rat=[]
 for i,(w,low,cap_i) in enumerate(zip(W,l,cap)):
  x,y,z,t=rs(a+i,low,cap_i,Jlo,Jhi)
  rat.append((integral(x,y)/2+integral(z,t)/4)/w)
 assert max(rat)<target
 return dict(min_ratio=str(min(rat)),max_ratio=str(max(rat)),min_decimal=float(min(rat)),max_decimal=float(max(rat)),strict_below_target=True,cap_checks=n)
base=bracket(caps[a:b+1],ll[a:b+1],json.loads((P/'eigen-candidate.json').read_text())['W'])
new_caps=list(map(F,json.loads((P/'core-caps.json').read_text())))
exp=bracket(new_caps,ll[a:b+1],json.loads((P/'eigen-expanded.json').read_text())['W'])
op=json.loads((P/'lower-optimized.json').read_text());opt=bracket(new_caps,list(map(F,op['l'])),op['W'])
out=dict(status='PASS',core_indices=[a,b],core_size=n,domain=[str(Jlo),str(Jhi)],original_full_graph_size=N,image_core_exact=True,target=str(target),baseline=base,expanded_caps=exp,optimized_l=opt,scope='exact spectral brackets for these three specific finite matrices, no upper bound for arbitrary revised geometry')
(P/'result.json').write_text(json.dumps(out,indent=2)+chr(10));print(json.dumps(out))
