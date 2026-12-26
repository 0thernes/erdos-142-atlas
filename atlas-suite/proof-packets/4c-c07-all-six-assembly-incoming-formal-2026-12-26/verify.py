"""Portable exact scalar and receipt checks; no Lean invocation, no private data reconstruction."""
from pathlib import Path
from fractions import Fraction as Q
from math import factorial
import json,hashlib,re
P=Path(__file__).resolve().parent; M=P/'mathematical-assembly'; F=P/'incoming-formal'
H=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
a=json.loads((M/'result.json').read_bytes()); v=json.loads((M/'independent-review-result.json').read_bytes()); pins=json.loads((P/'source-provenance.json').read_bytes()); ir=json.loads((F/'local-lean-receipts.json').read_bytes())
assert len(a['packets'])==19 and a['total_manifest_members']==345 and a['source_signatures_checked']==7
assert v['status']=='PASS' and v['dependency_manifests']==19 and v['dependency_members']==345 and v['source_signature_count']==7
mu=Q(580518528116805469013,10**21);r=Q(580518528116805469012,10**21);c=Q(25053318842698252,10**16);la=Q(580518527690,10**12)
L=Q(543833560839667094753659,10**24);B=Q(693147180559945309417232,10**24)
S=lambda x:sum(x**i/factorial(i) for i in range(21))
margins={'mu-r':mu-r,'exp_lower':S(L)-1/r,'exp_upper':2-S(B)-B**21*Q(22,21*factorial(21)),'square':(c/2)**2-2*L/B}
assert min(margins.values())>0 and 0<la<r<mu<1 and 0<B<1
assert {k:Q(x) for k,x in v['rational_margins'].items()}==margins
assert Q(a['strict_squared_slack'])==4*margins['square'] and Q(a['mu'])==mu and Q(a['r'])==r and Q(a['c'])==c
assert Q(12968,10**4)+Q(3131775882656928,10**24)<2 and Q(137000,10**15)>Q(28265,10**15)>0
source=(M/'C07LiteralFinalReduction.lean').read_text(encoding='utf8'); assert all(source.count('('+n+' :')==1 for n in ('hBase','hPlus','hMinus','hPre','hMark','hRows'))
rc=json.loads((M/'C07LiteralFinalReduction-receipt.json').read_bytes());assert rc['exit']==0 and rc['source'].lower()==a['final_source_sha256']==v['final_source'] and rc['log'].lower()==v['source_log']
assert len(ir['modules'])==21 and ir['named_reports']==333 and ir['no_new_kernel_replay'] and ir['raw_profile_arrays_omitted']
allow={'propext','Classical.choice','Quot.sound'}
for module in ir['modules']:
 assert module['compile_exit']==0 and all(set(names)<=allow for names in module['named_axioms'].values())
 assert len(module['source_sha256'])==len(module['log_sha256'])==len(module['olean_sha256'])==64
final=next(x for x in ir['modules'] if x['module']=='C07ActualPackedIncoming');assert len(final['named_axioms'])==4 and set(final['named_axioms']['C07ActualPackedIncoming.actual_incoming_every_state'])==allow
for entry in pins['selected_public_mapping']:
 assert H(P/entry['destination'])==entry['public_sha256'],entry['destination']
assert sum(len(x['members']) for x in pins['original_manifests'])==125
print(json.dumps({'status':'PASS','scalar_margin_checks':4,'dependency_manifest_receipt':19,'dependency_member_receipt':345,'incoming_module_receipts':21,'incoming_named_reports':333,'scope':'Exact portable arithmetic and byte/receipt controls only; not private-source replay or fresh Lean kernel.'},indent=2))
