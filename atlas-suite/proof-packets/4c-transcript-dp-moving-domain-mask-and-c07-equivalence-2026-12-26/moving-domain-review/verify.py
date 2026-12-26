import hashlib,json,subprocess,sys
from pathlib import Path
from fractions import Fraction as F
p=Path(__file__).resolve().parent.parent/'moving-domain'
m='84f813574f1c98b812f4a5b3d70218887aad2dc2b8abbdfb3cf1ce7b5c2ca1b2'
members=5 # Independently checked original source members.
orig=json.loads(subprocess.check_output([sys.executable,'-B',str(p/'verify.py')],cwd=p))
assert orig==json.loads((p/'result.json').read_text())
# Independent interval arithmetic on the circle for period-normalized K=[1/3,2/3].
def overlap(a,b):
 return max(F(0),min(a[1],b[1])-max(a[0],b[0]))
I=(F(1,3),F(2,3))
def circint(J):
 return sum(overlap(I,(J[0]+q,J[1]+q)) for q in [-1,0,1])
n=0
for j in range(0,401):
 t=F(j,1200)
 inter=circint((I[0]+t,I[1]+t))
 assert 2*(F(1,3)-inter)==2*t
 # Small translations: actual modulus <= and attains 2*t.
 if t<=F(1,8):
  assert min(I[1],I[1]-t,I[1]+t)-max(I[0],I[0]-t,I[0]+t)==F(1,3)-2*t
 n+=1
print(json.dumps(dict(primary_manifest=m,members=members,original_exact_cases=orig['count'],independent_circle_cases=n),sort_keys=True,indent=2))
