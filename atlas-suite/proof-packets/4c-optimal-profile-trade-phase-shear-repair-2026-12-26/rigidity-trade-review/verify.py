from fractions import Fraction as Q
from pathlib import Path
from math import comb
import hashlib,json,subprocess,sys
ROOT=Path(__file__).resolve().parent.parent
for slug,name in [('rigidity','Dot-C07-TwoRowOptimalProfileRigidity-2026-12-26'),('trade','Dot-C07-TwoRowSumsetQuantitativeTrade-2026-12-26')]:
 p=ROOT/slug
 result=subprocess.check_output([sys.executable,'-B',str(p/'verify.py')],cwd=p)
 assert json.loads(result)==json.loads((p/'result.json').read_bytes())
 print(name,'portable result exact; original manifest verified before staging')
# Independent exact integral coefficient calculation from interval overlap, not copying source obj vector.
h=Q(1,24);low=[(i*h,(i+1)*h)for i in range(12)];high=[(i*h/2,(i+1)*h/2)for i in range(12)]
def overlap(a,b):return max(Q(0),min(a[1],b[1])-max(a[0],b[0]))
obj=[8*(b-a)-4*overlap((a,b),(Q(1,12),Q(1,4)))-4*overlap((a,b),(Q(1,3),Q(1,2)))for a,b in low]+[8*(b-a)-2*overlap((a,b),(Q(1,12),Q(1,4)))-4*overlap((a,b),(0,Q(1,12)))for a,b in high]
rows=[(0,4,1),(0,6,3),(1,3,1),(1,7,3),(2,2,1),(3,7,1),(4,6,1),(5,5,1)]
coef=[Q(0)]*24;rhs=Q(0)
for i,j,w0 in rows:
 w=Q(w0,12);rhs+=w;coef[i]+=w;coef[j]+=w
 M=((i+j)*h/2,Q(i+j,2)*h+h)
 assert M[1]<=Q(1,4)
 for k,I in enumerate(high):coef[12+k]+=w*overlap(M,I)/h
for k in range(8,12):coef[k]+=Q(1,6);rhs+=Q(1,12)
for k in range(12,16):coef[k]+=Q(1,12);rhs+=Q(1,24)
assert coef==obj and rhs==Q(3,2)
constant=Q(1,6)+2*(Q(1,4)-Q(1,12))+4*Q(1,2)*((Q(1,2)-Q(1,3))+Q(1,12))-8*Q(7,24)
assert constant==-Q(4,3) and constant+rhs==Q(1,6)
# Exact optimum profiles via direct integral and independent rational grid, including diagonal links.
d=Q(1,6);f=lambda x:min(Q(1,2),d+x);g=lambda x:min(Q(1,2),4*d-2*x)
# f integral at break u=1/3; g at v=1/12.
If=(d+Q(1,2))/2*Q(1,3)+Q(1,2)*Q(1,6);Ig=Q(1,2)*Q(1,12)+(Q(1,2)+Q(1,6))*Q(1,6)/2
assert If+Ig==Q(7,24)
pts=[Q(i,240)for i in range(1,120)];checks=0
for x in pts:
 for y in pts:
  if x+y>=Q(1,2):continue
  assert f(x)+f(y)+g((x+y)/2)<=1;checks+=1
for t in [Q(i,600)for i in range(1,100)]:assert f(t)+f(t+d)+g(t+d/2)==1
for v in [Q(i,600)for i in range(51,150)]:assert 2*f(v)+g(v)==1
assert Q(1,6)+(Q(1,2)-Q(1,6))+(1-Q(2,3))==Q(5,6)
print('24 dual coefficients',list(map(str,coef)),'RHS',rhs,'constant',constant,'profile integral',If+Ig,'scalar checks',checks,'PASS')

