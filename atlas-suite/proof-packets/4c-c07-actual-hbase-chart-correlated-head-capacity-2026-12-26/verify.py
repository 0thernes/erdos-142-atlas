from pathlib import Path
import hashlib,json,subprocess,sys
p=Path(__file__).resolve().parent;H=lambda b:hashlib.sha256(b).hexdigest()
seen=set()
for line in (p/'MANIFEST.sha256').read_text(encoding='utf8').splitlines():
 h,n=line.split('  ',1);q=(p/n).resolve();assert q.is_relative_to(p) and n not in seen and H(q.read_bytes())==h;seen.add(n)
assert seen=={f.relative_to(p).as_posix() for f in p.rglob('*') if f.is_file() and f.name not in {'MANIFEST.sha256','SHA256SUMS'}}
prov=json.loads((p/'source-provenance.json').read_bytes());assert len(prov)==6
for slug,row in prov.items():
 assert len(row['source_manifest_sha256'])==64 and row['verified_original_members']>0
 for n,v in row['included'].items():assert H((p/slug/n).read_bytes())==v['public_sha256'] and len(v['source_sha256'])==64
 if 'derived_summary' in row:
  z=row['derived_summary'];assert H((p/z['file']).read_bytes())==z['sha256']
x=json.loads((p/'hbase'/'local-receipt-summary.json').read_bytes());r=json.loads((p/'hbase-review'/'result.json').read_bytes());assert x['source_manifest_sha256']==r['primary']==prov['hbase']['source_manifest_sha256']
assert x['aggregate_actual_chart'] and r['actual_chart_identity_discharged'] and not x['node_reflection_closed'] and not x['continuous_hbase_closed'] and not r['fresh_kernel_replay']
assert len(x['modules'])==len(r['modules'])==17;m={v['module']:v for v in r['modules']};ax={}
for v in x['modules']:
 a=m[v['module']];assert v['exit']==0
 for k in ('source','log','olean','receipt'):assert v[k+'_sha256']==a[k] and len(a[k])==64
 assert v['named_axioms']==a['named_axioms'] and all(set(aa)=={'propext','Classical.choice','Quot.sound'} for aa in v['named_axioms'].values());ax.update(v['named_axioms'])
assert ax==r['named_reports'] and len(ax)==56
for slug,key in [('fubini','exact_original_replay'),('capacity','exact_replay')]:
 q=p/slug;out=json.loads(subprocess.check_output([sys.executable,'-B',str(q/'verify.py')],cwd=q));assert out==json.loads((q/'result.json').read_bytes())
 rev=json.loads((p/(slug+'-review')/'result.json').read_bytes());assert rev[key]==out and rev['primary']==prov[slug]['source_manifest_sha256']
print('PASS exact receipt metadata and two portable physical-head arithmetic replays; no public source/Lean replay or global bound')
