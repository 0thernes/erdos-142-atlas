from pathlib import Path
from fractions import Fraction as F
import hashlib,json
p=Path(__file__).resolve().parent
seen=set()
for line in (p/'MANIFEST.sha256').read_text().splitlines():
 h,n=line.split('  ',1);q=(p/n).resolve();assert q.is_relative_to(p) and n not in seen and hashlib.sha256(q.read_bytes()).hexdigest()==h;seen.add(n)
assert seen=={q.relative_to(p).as_posix() for q in p.rglob('*') if q.is_file() and q.name not in {'MANIFEST.sha256','SHA256SUMS'}}
r=json.loads((p/'aggregate-receipt.json').read_bytes());s=json.loads((p/'source-provenance.json').read_bytes())
assert r['pins']['sweep']==s['primary_full_sweep'] and r['pins']['agg']==s['primary_aggregate']
assert (r['batches'],r['chunk_theorems'],r['aggregate_modules'],r['all_literal_nodes'])==(71,1694,12,89617)
assert r['actual_row_checks']==2*r['all_literal_nodes'] and r['actual_address_checks']==439396
assert r['sweep_named_axioms']+r['aggregate_named_axioms']==1778 and r['min_gap']==1430 and not r['fresh_lean']
# Synthetic exact coverage and cross-multiplication; not the actual private source rows.
def cover(chunks,n):return chunks[0][0]==0 and chunks[-1][1]==n-1 and all(a<=b for a,b in chunks) and all(b+1==c for (_,b),(c,_) in zip(chunks,chunks[1:]))
assert cover([(0,2),(3,4),(5,8)],9)
assert not cover([(0,2),(4,8)],9) and not cover([(0,3),(3,8)],9)
checks=0
for D in range(1,9):
 for E in range(1,60):
  for a in range(0,20):
   assert (a*D<=E)==(F(a)<=F(E,D));checks+=1
print('PASS aggregate receipt integrity and',checks,'synthetic arithmetic controls; no private source or Lean replay')
