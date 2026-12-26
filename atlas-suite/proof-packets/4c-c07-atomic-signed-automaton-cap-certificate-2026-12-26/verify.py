import hashlib,json,subprocess,sys
from pathlib import Path
p=Path(__file__).resolve().parent;h=lambda x:hashlib.sha256(x).hexdigest()
seen=set()
for line in (p/'MANIFEST.sha256').read_text(encoding='utf8').splitlines():
 a,n=line.split('  ',1);assert n not in seen and h((p/n).read_bytes())==a,n;seen.add(n)
assert seen=={q.relative_to(p).as_posix() for q in p.rglob('*') if q.is_file() and q.name not in {'MANIFEST.sha256','SHA256SUMS'}}
r=json.loads((p/'atomic'/'local-receipt-summary.json').read_text());assert len(r['modules'])==21
assert sum(len(x['named_axioms']) for x in r['modules'])==54
assert sum(not a for x in r['modules'] for a in x['named_axioms'].values())==38
for x in r['modules']:
 assert x['exit']==0 and all(len(x[k])==64 for k in ['source_sha256','log_sha256','olean_sha256','receipt_sha256'])
 assert all(set(a)<={'propext','Classical.choice','Quot.sound'} for a in x['named_axioms'].values())
q=p/'automaton'
r=json.loads(subprocess.check_output([sys.executable,'-B',str(q/'verify.py'),'--compare','result.json'],cwd=q));assert r==json.loads((q/'result.json').read_text())
print('PASS public bytes, receipt scope, automaton exact arithmetic; no public Lean replay')
