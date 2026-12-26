from pathlib import Path
import hashlib,json,subprocess,sys
from fractions import Fraction as Q
p=Path(__file__).resolve().parent;H=lambda b:hashlib.sha256(b).hexdigest()
seen=set()
for line in (p/'MANIFEST.sha256').read_text(encoding='utf8').splitlines():
 h,n=line.split('  ',1);q=(p/n).resolve()
 assert q.is_relative_to(p) and n not in seen and H(q.read_bytes())==h,n;seen.add(n)
assert seen=={q.relative_to(p).as_posix() for q in p.rglob('*') if q.is_file() and q.name not in {'MANIFEST.sha256','SHA256SUMS'}}
prov=json.loads((p/'source-provenance.json').read_bytes())
for slug,packet in prov.items():
 assert len(packet['source_manifest_sha256'])==64 and packet['source_member_count']>0
 for name,r in packet['included'].items():
  assert H((p/slug/name).read_bytes())==r['public_sha256']
  assert len(r['original_sha256'])==64
x=json.loads((p/'high-chart'/'receipt-index.json').read_bytes());rev=json.loads((p/'high-chart-review'/'result.json').read_bytes());sumry=json.loads((p/'high-chart'/'summary.json').read_bytes())
assert H((p/'high-chart'/'receipt-index.json').read_bytes())==prov['high-chart']['derived_receipt_index']['sha256']
assert x['source_manifest_sha256']==rev['primary_manifest']==prov['high-chart']['source_manifest_sha256']
assert x['modules']==rev['receipt_modules'] and len(x['modules'])==sumry['receipts']==34
rd={}
for m in x['modules']:
 assert m['exit']==0 and all(len(m[k])==64 for k in ('source_sha256','log_sha256','olean_sha256','receipt_sha256'))
 for k,ax in m['reports'].items():
  assert k not in rd and set(ax)<={'propext','Classical.choice','Quot.sound'}
  rd[k]=ax
assert len(rd)==sumry['named_axiom_reports']==rev['named_reports']==96
assert sum(a==['propext','Classical.choice','Quot.sound'] for a in rd.values())==sumry['standard_reports']==10
assert sum(a==['propext'] for a in rd.values())==sumry['propext_only_reports']==60
assert sum(not a for a in rd.values())==sumry['no_axioms_reports']==26
assert rev['individual_rows']+rev['packed_rows']==2000 and rev['shards']==28 and rev['source_rows']=={'pre':1504,'marked':496}
assert rev['all_rows_original_chart_horner_reconstruction']==rev['all_rows_residual_and_bernstein_expansions']==2000
assert rev['target_endpoint_controls']==4000 and rev['independent_rational_evaluations']==8000
assert not rev['fresh_whole_replay'] and sumry['monolithic_guard_stopped']
z=json.loads(subprocess.check_output([sys.executable,'-B',str(p/'high-chart'/'generic-comparator-demo.py')]))
assert z['positive_fixtures']==1 and len(z['rejected_mutations'])==4 and z['scope'].startswith('synthetic')
w=p/'onehot';data=json.loads((w/'result.json').read_bytes())
assert json.loads(subprocess.check_output([sys.executable,'-B',str(w/'verify.py'),'--compare',str(w/'result.json')],cwd=w))==data
assert data['weighted_count']==2304 and Q(data['head_volume'])==Q(9,16384)
assert data['ternary_restrictions']==16 and data['repeated_endpoint_blocks']==36 and data['distinct_blocks']==46 and data['two_high_first_exempt']==38 and data['reset_checks']==410
r=json.loads((p/'onehot-precision'/'result.json').read_bytes());v=json.loads((p/'onehot-review'/'result.json').read_bytes())
mu=Q(r['mu']);rstar=Q(r['conservative_transfer_rate']);ceiling=Q(r['ceiling'])
assert mu==Q(data['literal_mu']) and rstar==Q(data['conservative_transfer_comparison'])==Q(v['strict_comparison_rate'])
assert mu-rstar==Q(1,10**21)==Q(r['difference'])==Q(v['mu_minus_rstar'])
assert rstar-ceiling==Q(r['strict_margin'])>0
assert v['independent_negative_orientation_cases']==128 and v['independent_reset_route_checks']==2304
assert v['source_manifests']['primary']==prov['onehot']['source_manifest_sha256'] and v['source_manifests']['precision']==prov['onehot-precision']['source_manifest_sha256']
print('PASS exact public metadata, synthetic comparator controls, portable one-hot and precision; no public source chart replay, Lean rebuild, or global coefficient change')
