from pathlib import Path
from fractions import Fraction as F
from itertools import product
import hashlib,json
p=Path(__file__).resolve().parent
seen=set()
for line in (p/'MANIFEST.sha256').read_text().splitlines():
 h,n=line.split('  ',1);q=(p/n).resolve();assert q.is_relative_to(p) and n not in seen and hashlib.sha256(q.read_bytes()).hexdigest()==h;seen.add(n)
assert seen=={q.relative_to(p).as_posix() for q in p.rglob('*') if q.is_file() and q.name not in {'MANIFEST.sha256','SHA256SUMS'}}
r=json.loads((p/'aggregate-receipt.json').read_bytes());s=json.loads((p/'source-provenance.json').read_bytes())
assert r['pins']['source']==s['source_partition_primary'] and r['pins']['curvature']==s['integer_Horner_primary']
assert r['partition_cells']==89616+94+24+1 and r['source_joins']==r['partition_cells']-1==r['positive_jumps']+r['zero_jumps']
assert (r['positive_jumps'],r['zero_jumps'],r['raw_jump_total'])==(48,89686,19549406521)
assert r['W_blocks']==88 and r['W_adjacent_cells']==87*1024+528==r['packed_nodes']-1
assert r['chart_terms']==r['exact_term_ceilings']==42 and r['exact_static_ceilings']==8
assert r['actual_positive_overlap_cells']==143715 and r['guard_checks']==421 and r['exact_chart_seams']==7
assert r['integer_micro_caps']==[740238,547140,337504,-13784,-672177,-257821,-1525417,-2116748] and max(r['integer_micro_caps'])<750000
assert r['local_modules']=={'source':6,'curvature':23} and r['named_reports']=={'source':39,'curvature':105}
# Synthetic exact interval product and Horner inclusion controls.
def mul(A,B):v=[x*y for x,y in product(A,B)];return min(v),max(v)
def add(A,B):return A[0]+B[0],A[1]+B[1]
def horner(c,X):
 h=(F(0),F(0))
 for a in reversed(c):h=add((a,a),mul(h,X))
 return h
checks=0
for a,b,c,d in product(range(-3,4),repeat=4):
 if a>b or c>d:continue
 A=(F(a),F(b));B=(F(c),F(d));lo,hi=mul(A,B)
 for x,y in product((A[0],sum(A)/2,A[1]),(B[0],sum(B)/2,B[1])):assert lo<=x*y<=hi;checks+=1
for c in product(range(-2,3),repeat=4):
 X=(F(-2,3),F(3,4));lo,hi=horner(c,X)
 for j in range(13):
  x=X[0]+F(j,12)*(X[1]-X[0]);assert lo<=sum(a*x**i for i,a in enumerate(c))<=hi;checks+=1
# Synthetic boundary crossing and discontinuity controls.
w=[0,2,7,8,9];blocks=[w[:3],w[2:]]
assert sum(len(row)-1 for row in blocks)==len(w)-1 and max(b-a for row in blocks for a,b in zip(row,row[1:]))==5
assert len(w[:2])+len(w[2:])-2<len(w)-1 # endpoint omitted mutation
assert F(1,2)-F(1,3)>0 # value jump not a derivative jump
print('PASS local receipt integrity and',checks,'synthetic interval/curvature controls; no private source or fresh Lean replay')
