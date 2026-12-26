from pathlib import Path
from fractions import Fraction as F
from math import comb,factorial
import hashlib,json
p=Path(__file__).resolve().parent
seen=set()
for line in (p/'MANIFEST.sha256').read_text().splitlines():
 h,n=line.split('  ',1);q=(p/n).resolve();assert q.is_relative_to(p) and n not in seen and hashlib.sha256(q.read_bytes()).hexdigest()==h;seen.add(n)
assert seen=={q.relative_to(p).as_posix() for q in p.rglob('*') if q.is_file() and q.name not in {'MANIFEST.sha256','SHA256SUMS'}}
e=json.loads((p/'envelope-receipt.json').read_bytes());r=json.loads((p/'propagation-receipt.json').read_bytes())
assert e['receipts']==4634 and e['endpoint_primitive_error_checks']==r['endpoint_primitive_checks']==6*4634
for z in e['bounds_by_k_P_H_J']:assert z['positive']==z['strict_abs']==z['strict_chord']==2754 and z['zero']==1880
assert r['chart_checks']['charts']==r['chart_checks']['strict_charts']==222
assert r['chart_checks']['source_trace_subintervals']==3996 and r['chart_checks']['tree_nodes']==581956
for k,n in [('pre',1504),('marked',496)]:
 z=r['old_new_branch_reserves'][k];assert z['rows']==z['strict']==n
 assert F(z['new_min']['exact'])>=F(z['old_min']['exact'])+F(z['delta_min']['exact'])>0
# Synthetic exact beta-convolution comparison against power-basis expansion.
checks=0
for k in range(1,4):
 for a in range(5):
  for b in range(5):
   for L in range(1,5):
    for C in range(5):
     B=L+C
     bern=F(L*sum(comb(k-1,j)*B**(k-1-j)*C**j*(a*factorial(j)*factorial(k-j)+b*factorial(j+1)*factorial(k-1-j)) for j in range(k)),factorial(k-1)*factorial(k+1))
     power=sum(F(comb(k-1,j)*(-1)**j*B**(k-1-j),factorial(k-1))*(F(a*L**(j+1),j+1)+F((b-a)*L**(j+1),j+2)) for j in range(k))
     assert 0<=bern==power<=F(max(a,b)*B**k,factorial(k));checks+=1
# Exact monotonicity of a synthetic positive AST; signed negative weight is an invalid mutation.
for a,b in [(F(1,4),F(1,5)),(F(7,9),F(3,8))]:
 assert 2*b+b*b<=2*a+a*a and -b>-a
print('PASS exact aggregate reserve arithmetic and',checks,'synthetic convolution controls; no private source replay')
