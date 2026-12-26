import hashlib,json,subprocess,sys
from pathlib import Path
from fractions import Fraction as F
p=Path(__file__).resolve().parent.parent/'lacunary'
m='c66dac6fbf88fdda1b9702b85c827710656341f2c2818f0dacb530f39008c893'
members=5 # Independently checked original source members.
orig=json.loads(subprocess.check_output([sys.executable,'-B',str(p/'verify.py')],cwd=p))
assert orig==json.loads((p/'result.json').read_text())
# independent signed anisotropic phase vectors, including mixed zero/negative coordinates
from itertools import product
n=0
for d in range(1,5):
 for v in product(range(-3,4),repeat=d):
  u=[F(a,36) for a in v]; norm2=sum(a*a for a in u)
  if F(1,24)**2<=norm2<=F(1,12)**2:
   er=[min(F(2,3),F(2,3)+a,F(2,3)-a)-max(F(1,3),F(1,3)+a,F(1,3)-a) for a in u]
   assert all(z==F(1,3)-2*abs(a) and z>=F(1,6) for a,z in zip(u,er))
   n+=1
print(json.dumps(dict(primary_manifest=m,members=members,original_cases=orig['count'],independent_signed_phase_vectors=n),sort_keys=True,indent=2))
