from pathlib import Path
from fractions import Fraction as F
from itertools import product
import hashlib,json
p=Path(__file__).resolve().parent
seen=set()
for line in (p/'MANIFEST.sha256').read_text().splitlines():
 h,n=line.split('  ',1);q=(p/n).resolve();assert q.is_relative_to(p) and n not in seen and hashlib.sha256(q.read_bytes()).hexdigest()==h;seen.add(n)
assert seen=={q.relative_to(p).as_posix() for q in p.rglob('*') if q.is_file() and q.name not in {'MANIFEST.sha256','SHA256SUMS'}}
a=json.loads((p/'common-review-receipt.json').read_bytes());b=json.loads((p/'bv-review-receipt.json').read_bytes());s=json.loads((p/'source-provenance.json').read_bytes())
assert s['common_primary'] in a['pins'].values() and a['physical_lift_controls']==8096 and a['cross_inequality_controls']==7084
assert b['actual_shifted_sheet_lift_equations']==55736 and b['actual_negative_lifts']==27868 and b['primary_replay']=='exact'
# Re-run finite shifted interval inequality, independent of private source.
N=12;sub=[{i for i in range(6) if k>>i&1} for k in range(64)];count=0
for A,B,d in product(sub,sub,range(-3,4)):
 S={i+j+d+k for i in A for j in B for k in (0,1)};unused=6-len(S&set(range(6)))
 assert len(A)+len(B)+unused<=N+abs(d);count+=1
# Saturated mass and exact triangle endpoint controls.
for a0,a1,c0,c1 in product(range(13),repeat=4):
 if c0>6 or c1>6 or a0+a1+c0+c1!=24 or a0+a1+2*c0>24 or a0+a1+2*c1>24:continue
 assert c0==c1
 assert F(max(a0,a1)+max(c0,c1),24)==F(1,2)+abs(F(a0-a1,48))
for i in range(101):
 m=F(i,600);t=(F(1,12)+m/2)**2/2
 assert F(1,288)<=t<=F(1,72)
assert (F(1,12))**2/2==F(1,288) and (F(1,6))**2/2==F(1,72)
# Nonconstant imbalance and cancellation controls.
L=lambda v:F(3,8)-v*v;D=lambda v:v/100;v=F(1,24)
for h in [F(1,1000),F(1,2000),F(1,4000)]:assert abs(D(v+h)-D(v-h))>2*L(v)-L(v+h)-L(v-h)
assert abs(F(1,8)-F(1,9))<F(1,8)+F(1,9)
print('PASS receipt integrity,',count,'shifted interval controls and exact trade checks; not a dynamic attaining example')
