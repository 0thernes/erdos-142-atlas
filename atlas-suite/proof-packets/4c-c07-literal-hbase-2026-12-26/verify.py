"""Public receipt integrity + exact scalar and synthetic generic controls, not Lean replay."""
from fractions import Fraction as Q
from pathlib import Path
import hashlib,json
P=Path(__file__).resolve().parent
H=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
m=P/'SHA256SUMS'
if m.exists():
    names=[]
    for row in m.read_text(encoding='ascii').splitlines():
        d,n=row.split('  ',1); assert n not in names and '/' not in n and '\\' not in n
        assert H(P/n)==d;names.append(n)
    assert set(names)=={p.name for p in P.iterdir() if p.is_file() and p.name!='SHA256SUMS'}
a=json.loads((P/'source-provenance.json').read_text(encoding='utf8'));g=a['aggregate'];N=98304;U=37000000000000000;lam=Q(580518527690,10**12);eps=Q(82,10**12);M=Q(3,4);J=Q(4,10**7)
assert len(a['predecessors'])==15 and sum(x['members'] for x in a['predecessors'])==769
assert all(len(x['sha256'])==64 and x['private_manifest_reverified'] for x in a['predecessors'])
assert g['fine_cells']==89616 and g['nodes']==g['fine_cells']+1 and g['chunks']==1694 and g['batches']==71
assert g['source_cells']==89616+94+24+1 and g['charts']==8 and g['source_jumps']==48 and g['seams']==7
assert len(g['curvature_upper_millionths'])==8 and max(g['curvature_upper_millionths'])<=750000==g['curvature_cap_millionths']
assert Q(g['source_jump_pull_factor'])*Q(g['actual_source_jump_integer_sum'],U)+Q(g['seam_allowance'])==Q(2026347322891,5984171875000000000)<J
loss=M/(8*N*N)+J/(4*N);cap=lambda k:Q(995 if k<6144 else 1217,1000)/(8*N*N)+Q(25,10**9)/(4*N)
gap=(lam+eps)*Q(1430,U);reserve=eps*Q(79,500)+gap-loss
assert reserve==Q(12843502516351736131,5683200000000000000000000000000)>0
assert loss<cap(0) and loss<cap(6144)
assert a['final_receipts']['named']==10
assert sum(len(x['axioms']) for x in a['final_receipts']['modules'])==10
for row in a['final_receipts']['modules']:
    assert row['exit']==0 and all(set(v)=={'propext','Classical.choice','Quot.sound'} for v in row['axioms'].values())
assert a['fresh_attempt']['result']=='INTERRUPTED_TIME_GUARD' and not a['fresh_attempt']['successful_fresh']
# Exhaustive index arithmetic over the grid; synthetic positions, not original source profile data.
controls=0
for i in range(89616):
    for t in [Q(0),Q(1,7),Q(1,2),Q(999,1000)]:
        x=Q(i, N)-Q(1,2)+t/N
        assert -Q(1,2)<=x<Q(40464,N)
        assert (N*(x+Q(1,2))).__floor__()==i
        assert (N//8*(x+Q(1,2))).__floor__()==i//8
        assert (-Q(1,2)+Q(i//8+1,N//8)<=0)==(i//8<6144)
        controls+=1
assert controls==358464
# Synthetic continuous test: F is a concave quadratic; restoring hinges and Mx²/2.
# The chord allowance deliberately uses the abstract worst-case cap, not private source coefficients.
count=0
for s in [Q(-1),Q(0),Q(1,5),Q(1,2),Q(1),Q(2)]:
    for k in [Q(0),Q(1,3),Q(1)]:
        w=J*k
        K=lambda x: -x*x/13+M*x*x/2+w*max(0,x-s)
        for t in [Q(0),Q(1,9),Q(1,2),Q(8,9),Q(1)]:
            x=t
            assert (1-t)*K(Q(0))+t*K(Q(1))-K(x)<=M/8+J/4
            count+=1
# Falsification witnesses: remove the needed hinge allowance or assert incorrect floor at upper endpoint.
K=lambda x:J*max(0,x-Q(1,2))
assert (K(Q(0))+K(Q(1)))/2-K(Q(1,2))==J/4>0
assert (N*(Q(40464,N)+Q(1,2))).__floor__()==89616
# Drop derivative curvature bound: pure quadratic violates zero loss.
assert M/8>0
print(f'PASS: {controls:,} synthetic floor/sign controls; {count} generic hinge controls; 3 negative controls; exact aggregate rational reserve and provenance schema. NOT a private source or Lean replay.')
