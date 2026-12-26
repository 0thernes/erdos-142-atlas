import hashlib,json,subprocess,sys
from pathlib import Path
from fractions import Fraction as F
from math import comb,factorial
from itertools import product
p=Path(__file__).resolve().parent.parent/'multiscale'
m='c6cf21391170560c456b9806d2a4d870a4ebf2488930edf0d181de8648c1b595'
members=5 # Independently checked original source members.
orig=json.loads(subprocess.check_output([sys.executable,'-B',str(p/'verify.py')],cwd=p))
assert orig==json.loads((p/'result.json').read_text())
# nonidentical independent Bernoulli mean configurations, including deterministic endpoints
n=0
for M in range(2,7):
 for q in product([F(0),F(1,3),F(1)],repeat=M):
  dist=[F(1)]
  for v in q:
   z=[F(0)]*(len(dist)+1)
   for i,x in enumerate(dist):
    z[i]+=x*(1-v); z[i+1]+=x*v
   dist=z
  mu=sum(q)
  for r in range(1,M//2+1):
   mom=sum(w*(i-mu)**(2*r) for i,w in enumerate(dist))
   assert mom<=2*factorial(r)*F(M,2)**r
   if mu>0: assert dist[0]*mu**(2*r)<=mom
   n+=1
print(json.dumps(dict(primary_manifest=m,members=members,original_limited_cases=len(orig['limited_independence']),original_assignments=sum(c['assignments'] for c in orig['limited_independence']),independent_nonidentical_moment_controls=n,original_grid_controls=orig['exact_grid_controls']),sort_keys=True,indent=2))
