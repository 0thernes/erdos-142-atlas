import hashlib,json,subprocess,sys
from pathlib import Path
from fractions import Fraction as F
p=Path(__file__).resolve().parent.parent/'orbit'
m='f296374335e35f9b83b26554d389ffc1524d463b6c78ec8dbc696b2154ecd595'
members=5 # Original sealed source checked before curation.
orig=json.loads(subprocess.check_output([sys.executable,'-B',str(p/'verify.py')],cwd=p))
assert orig==json.loads((p/'result.json').read_text())
# Exact strict-margin sharpness: q scores with centered Laplacian spikes,
# at equality Delta=(q-1)eps all vertices satisfy the relaxed condition.
n=0
for q in range(2,50):
 for eps in (F(1,7),F(1),F(5,2)):
  scores=[]
  for j in range(q):
   d=[-eps]*q;d[j]=(q-1)*eps
   u=[F(0)]
   for x in d[:-1]:u.append(u[-1]+x)
   avg=sum(u)/q;u=[x-avg for x in u]
   f=[F(0)]
   for x in u[1:]:f.append(f[-1]+x)
   assert [f[(i+1)%q]+f[(i-1)%q]-2*f[i] for i in range(q)]==d
   scores.append(d)
  assert all(min(s[i] for s in scores)==-eps and max(s[i] for s in scores)==(q-1)*eps for i in range(q))
  n+=1
print(json.dumps(dict(primary_manifest=m,members=members,original_controls=orig['controls'],original_sharp_examples=len(orig['sharp']),independent_margin_equality_controls=n),sort_keys=True,indent=2))
