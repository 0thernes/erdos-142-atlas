from pathlib import Path
from fractions import Fraction as F
from itertools import product
import hashlib,json,math
p=Path(__file__).resolve().parent
seen=set()
for line in (p/'MANIFEST.sha256').read_text().splitlines():
 h,n=line.split('  ',1);q=(p/n).resolve();assert q.is_relative_to(p) and n not in seen and hashlib.sha256(q.read_bytes()).hexdigest()==h;seen.add(n)
assert seen=={q.relative_to(p).as_posix() for q in p.rglob('*') if q.is_file() and q.name not in {'MANIFEST.sha256','SHA256SUMS'}}
a=json.loads((p/'amendment-receipt.json').read_bytes());r=json.loads((p/'transfer-independent-receipt.json').read_bytes());b=json.loads((p/'amendment-independent-receipt.json').read_bytes());s=json.loads((p/'source-provenance.json').read_bytes())
assert a['exact_original_replay'] and b['exact_amendment_replay'] and b['single_premise_diff'];assert b['nonzero_map_preimage_checks']==333
assert s['corrected_primary'] in b['pins'].values() and s['original_historical'] in r['pins'].values()
assert a['constant_map_all_steps']==49 and r['exact_balance_controls_including_odd_Dj']==96
tex=(p/'paper.tex').read_text();assert 'm_i x_i+b_i' in tex and '\\setminus\\{0\\}' in tex
# Exact physical negative control and nonzero-first-exception rescue.
u,v,w=F(1,100),F(7,200),F(3,50);assert u+w==2*v and u<F(1,36)<v<w
x,y,z=F(1,5),F(73,100),F(13,50);assert x+z-2*y==-1
assert (u-w)**2/2+F(1,10000)*(x*x+z*z-2*y*y)==F(r['rescued_defect'])>0
# Nonzero integer maps preserve Haar in continuum; exact synthetic grid preimage counts.
checks=0
for m in (1,-2,3,4,-8,16):
 n=abs(m)*41
 for j in range(41):assert sum((m*x)%n==j*abs(m) for x in range(n))==abs(m);checks+=1
assert all(0*x%41==0 for x in range(41)) # constant-map mutation
# Exact squared expectation balance including odd D*j.
for D,j,k in product(range(1,7),range(1,5),(2,3,5)):
 w=F(1,k**D);N=4**(D*j)//2;delta=F(1,16*k*k)
 assert (2*N)**2*delta**(D*j)==w**(2*j)
V=F(7,24)**2+F(49,10368)/16;assert V==F(a.get('volume',r['volume']))==F(b['volume'])==F(14161,165888)
assert V<F(580518528116805469012,10**21)**4
assert abs(math.sqrt(2*math.log2(float(1/V)))-r['binary_coefficient'])<1e-12
print('PASS corrected receipt integrity,',checks,'nonzero-map grid controls, exact transfer balancing; no new record or Lean')
