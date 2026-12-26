from pathlib import Path
import hashlib,json,subprocess,sys
p=Path(__file__).resolve().parent;h=lambda b:hashlib.sha256(b).hexdigest()
seen=set()
for row in (p/'MANIFEST.sha256').read_text(encoding='utf8').splitlines():
 a,n=row.split('  ',1);q=(p/n).resolve();assert q.is_relative_to(p) and n not in seen and h(q.read_bytes())==a,n;seen.add(n)
assert seen=={q.relative_to(p).as_posix() for q in p.rglob('*') if q.is_file() and q.name not in {'MANIFEST.sha256','SHA256SUMS'}}
for slug,num,reports,proponly in [('geometry',7,21,0),('primitive',4,14,2)]:
 x=json.loads((p/slug/'local-receipt-summary.json').read_bytes());review=json.loads((p/(slug+'-review')/'result.json').read_bytes())
 assert x['source_manifest_sha256']==review['source_manifest'] and review['fresh_kernel_replay']==False
 assert len(x['modules'])==num and len(review['modules'])==num
 ax={};rmap={v['module']:v for v in review['modules']}
 for v in x['modules']:
  a=rmap[v['module']];assert v['exit']==a['exit']==0
  for k in ('source','log','olean','receipt'):assert v[k+'_sha256']==a[k+'_sha'] and len(v[k+'_sha256'])==64
  assert all(set(aa)<={'propext','Classical.choice','Quot.sound'} for aa in v['named_axioms'].values());ax.update(v['named_axioms'])
 assert len(ax)==reports and sum(a==['propext'] for a in ax.values())==proponly
 assert ax=={v['name']:v['axioms'] for v in review['reports']}
for slug in ('renewal','onehot'):
 q=p/slug;a=json.loads(subprocess.check_output([sys.executable,'-B',str(q/'verify.py'),'--compare',str(q/'result.json')],cwd=q));assert a==json.loads((q/'result.json').read_bytes())
print('PASS exact public metadata and two portable arithmetic replays; no public Lean replay or global coefficient change')
