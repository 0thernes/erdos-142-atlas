from fractions import Fraction as F
from pathlib import Path
from itertools import product
import json
B=F(24576,20684);a=F(24576,36272);g=B-2*a
T=216*B/24576;kappa=F(9,2000)
R=json.loads(Path('witnesses.json').read_text())
def trace(P,S):
 x,t,s,h=S;x,t,s,h=F(x),F(t),int(s),F(h)
 P=list(P);margins=[]
 for i in range(len(P)-1):
  b=B*(1-3*t)
  q=-(g*s*t)/2
  u=(b-g)*x/2
  p=max(h/2,min(u-F(1,4),(T-g*x)/2))
  a0=q-F(1,100)
  # unique representative, use integer floor correction
  v=P[i]-a0
  floor=v.numerator//v.denominator
  w=P[i]-floor
  assert a0<=w<a0+1
  y=w-q
  lower=y-p;upper=min(F(3,4)+p,F(1,2)+u)-y
  seam=abs(y-F(1,2)-p);threshold=abs(b*x-F(1,2))
  assert min(lower,upper,seam,threshold)>0
  margins.extend([lower,upper,seam,threshold])
  tt=max(F(0),min(T,b*x-F(1,2)))
  if y<F(1,2)+p:
   xx=g*x+2*y-F(1,3)-tt;ss=1
  else:
   xx=-2*g*x+F(8,3)-4*y+2*tt;ss=-2
   for j in range(i+1,len(P)):P[j]=(F(1,2)-2*P[j])%1
  hh=-kappa*ss*x if tt==0 else F(0)
  x,t,s,h=xx,tt,ss,hh
  assert 0<=t<=T
  if t==0:assert F(-1,2)<=x<=F(5,6) and abs(h)<=kappa
  else:assert F(-1,3)<=x<=F(2,3) and h==0
 terminal=min(P[-1]-F(1,6),F(1,2)-P[-1]);assert terminal>0
 margins.append(terminal)
 return min(margins)
total=0;global_margin=None;rows=[]
for case in R:
 S=tuple(F(x) for x in case['initial']);d=case['d']
 assert len(case['witnesses'])==2**d-1 and not case['missing']
 assert {tuple(w['h']) for w in case['witnesses']}==set(product((0,1),repeat=d))-{(0,)*d}
 mm=None
 for W in case['witnesses']:
  X,Y,Z=(tuple(F(x) for x in W[k]) for k in ('X','Y','Z'))
  assert all((x+z-2*y)%1==F(h,2) for x,y,z,h in zip(X,Y,Z,W['h']))
  v=min(trace(P,S) for P in (X,Y,Z))
  mm=v if mm is None else min(mm,v)
  total+=1
 global_margin=mm if global_margin is None else min(mm,global_margin)
 rows.append({'initial':case['initial'],'d':d,'nonzero_targets':len(case['witnesses']),'minimum_margin':str(mm)})
Path('verified.json').write_text(json.dumps({'cases':rows,'total_witnesses':total,'global_minimum_margin':str(global_margin)},indent=2)+'\n')
print('EXACT STRICT MEMBERSHIP + HALF RESIDUAL PASS',total)
print('global min margin rational',str(global_margin))
