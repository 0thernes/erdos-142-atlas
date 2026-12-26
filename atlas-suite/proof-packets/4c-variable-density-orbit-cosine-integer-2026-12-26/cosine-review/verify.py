import hashlib,json,subprocess,sys
from pathlib import Path
p=Path(__file__).resolve().parent.parent/'cosine'
m='0e15ef467d0e1d79d368b01e9775ed58dfa54fbae5da9b8ebf62e70198da91f0'
members=5 # Original sealed source checked before curation.
orig=json.loads(subprocess.check_output([sys.executable,'-B',str(p/'verify.py')],cwd=p))
assert orig==json.loads((p/'result.json').read_text())
n=0
# Independent complete integer 3AP test for each explicit witness using midpoint+step instead of endpoint pairs.
for row in orig['cases']:
 N=row['N']; A=set(row['witness']); assert len(A)==len(row['witness'])
 assert all(0<=a<N for a in A)
 for a in A:
  for d in range(1,min(a,N-1-a)+1):
   assert not (a-d in A and a+d in A); n+=1
print(json.dumps(dict(primary_manifest=m,members=members,cases=len(orig['cases']),distinct_cos_enclosures=orig['distinct_cos_enclosures'],witness_sizes=[len(r['witness']) for r in orig['cases']],independent_midpoint_step_tests=n),sort_keys=True,indent=2))
