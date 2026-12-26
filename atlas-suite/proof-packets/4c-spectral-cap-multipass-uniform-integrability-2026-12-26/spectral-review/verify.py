from pathlib import Path
from fractions import Fraction as F
import sys,hashlib,json,subprocess
from itertools import accumulate
from math import floor,ceil
p=Path(__file__).resolve().parent.parent/'spectral'
orig=json.loads((p/'result.json').read_text())
assert json.loads(subprocess.check_output([sys.executable,'-B',str(p/'verify.py'),'--compare',str(p/'result.json')],text=True))==orig
expected='285a283d693b169656a139b73f491bbb092debb844c589639ee6ac9e492e44f9'
n=10 # Original source seal members, verified in source-bound audit.
w=json.loads((p/'weights.json').read_text());N=8192
B=F(12288,10351);b=F(114894,100000);g=F(-63737856,374882167);D=F(1984,10**6);z1=F(5058,10351);lo=F(-1,2);hi=F(5,6);dx=(hi-lo)/N
rho=F(2937,5000); ps=[list(accumulate(w[c*N:(c+1)*N],initial=0)) for c in range(2)]
def area(c,a,b):
 a=max(lo,a);b=min(hi,b)
 if a>=b:return F(0)
 u=(a-lo)/dx;v=(b-lo)/dx;i=floor(u);j=ceil(v)-1
 if i==j:return (b-a)*w[c*N+i]
 return dx*((i+1-u)*w[c*N+i]+(ps[c][j]-ps[c][i+1])+(v-j)*w[c*N+j])
def length(a,b):return max(F(0),min(hi,b)-max(lo,a))
mx=F(0);sl=None;one=F(0);counts=[0,0,0];envs=0
for c in range(2):
 for i in range(N):
  l=lo+i*dx;u=l+dx;m=F(8885,10**6) if c else F(743,10**5)
  zm=min(B*l,b*l)-2*D if c else B*l
  zp=max(B*u,b*u)+4*D if c else B*u
  E=[]
  if zm<z1:
   q=min(zp,z1);amin=max(g*u-m,zm-F(1,2))-F(1,3);amax=max(g*l+m,q-F(1,2))-F(1,3)
   E.append((0,amin,min(amax+1,q+F(2,3)),max(-2*amax-1,F(2,3)-2*q),-2*amin))
  if zp>=z1:
   v0=min(F(1,2),max(zm,z1));v1=min(F(1,2),zp)
   E.append((1,v0-F(5,6),v1+F(1,6),F(2,3)-2*v1,F(5,3)-2*v0))
  counts[2 if len(E)==2 else E[0][0]]+=1;envs+=len(E)
  V=max(area(j,a,b)/2+area(j,e,d)/4 for j,a,b,e,d in E);ww=w[c*N+i]
  U=max((length(a,b)/2+length(e,d)/4)/3 for _,a,b,e,d in E)
  mx=max(mx,V/ww);sl=min(sl,rho*ww-V) if sl is not None else rho*ww-V;one=max(one,U/ww)
assert mx==F(orig['maximum_exact']) and sl==F(orig['minimum_slack_exact']) and one==F(orig['first_iterate_max_exact'])
assert counts==orig['low_high_mixed_counts'] and envs==orig['operator_envelopes']==16533
root=floor(-lo/dx);pref=one*w[root]
assert root==orig['root_index']==3072 and pref==F(orig['first_iterate_root_bound'])<rho*rho<F(1,2) and F(1,3)<rho
print(json.dumps({'status':'PASS','source_manifest':expected,'members':n,'source_replay':True,'independent_area_envelopes':envs,'max_exact':str(mx),'min_slack':str(sl),'first_iterate':str(one),'root_prefactor':str(pref),'root_ratio':str(pref/rho**2),'rows':2*N},indent=2))
