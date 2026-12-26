from pathlib import Path
from fractions import Fraction as F
import hashlib,json
p=Path(__file__).resolve().parent
H=lambda b:hashlib.sha256(b).hexdigest()
seen=set()
for line in (p/'MANIFEST.sha256').read_text(encoding='utf8').splitlines():
    h,n=line.split('  ',1);q=(p/n).resolve()
    assert q.is_relative_to(p) and n not in seen and H(q.read_bytes())==h;seen.add(n)
assert seen=={q.relative_to(p).as_posix() for q in p.rglob('*') if q.is_file() and q.name not in {'MANIFEST.sha256','SHA256SUMS'}}
prov=json.loads((p/'source-provenance.json').read_bytes());z=json.loads((p/'arithmetic-receipt.json').read_bytes())
for n,r in prov['included_public_copies'].items():
    assert H((p/n).read_bytes())==r['public_sha256'] and len(r['source_sha256'])==64
assert z['literal_source_cells']==89616+94+24+1 and z['term_classes']==[23,18,1] and sum(z['term_classes'])==42
assert len(z['outward_upper_caps'])==8 and all(x<=750000 for x in z['outward_upper_caps'])
assert all(a<=b for a,b in zip(z['ceil_after_sum_caps'],z['outward_upper_caps']))
assert z['positive_source_jumps']==48 and z['events']==103 and z['positive_jumps']==49
assert z['seam_signs']==['negative','zero','negative','zero','positive','zero','negative']
N=98304;U=37000000000000000;lam=F(580518527690,10**12);eps=F(82,10**12);J=F(4,10**7)
source_mass=F(19549406521,U);assert F(z['total_source_mass'])==source_mass
bound=F(6144,10351)*source_mass+F(25,10**9)
assert F(z['global_budget_bound'])==bound and F(z['sum_positive_jumps'])<=bound<J
node=z['exact_node_replay'];assert node['nodes']==89617 and node['min_gap']==1430 and node['digest']==prov['source_binding']['source_nodes_digest']
loss=F(3,4)/(8*N*N)+J/(4*N);assert F(z['loss'])==loss
allow=[F(a,1000)/(8*N*N)+F(25,10**9)/(4*N) for a in (995,1217)]
assert all(a>loss for a in allow) and list(map(F,z['official_slack']))==[a-loss for a in allow]
reserve=eps*F(79,500)+(lam+eps)*F(1430,U)-loss;assert F(z['reserve'])==reserve>0
# Independent finite sanity for hinge Jensen maximum, all endpoint/order cases on exact grid.
checks=0
for k in range(21):
    t=F(k,20)
    for j in range(-10,31):
        s=F(j,20);h=lambda u:max(F(0),u-s)
        gap=(1-t)*h(0)+t*h(1)-h(t)
        assert 0<=gap<=t*(1-t)<=F(1,4)
        if s<=0 or s>=1:assert gap==0
        checks+=1
# Negative controls: incorrect budget, missing reserve, altered node surplus cannot match.
assert not (bound<F(3,10**7));assert eps*F(79,500)-loss<reserve
assert eps*F(79,500)+(lam+eps)*F(1429,U)-loss!=reserve
print('PASS exact aggregate global chord arithmetic, %d hinge controls, three negative controls; prior source replay receipt only, no new Lean claim'%checks)
