from pathlib import Path
import json,hashlib,subprocess,sys
p=Path(__file__).resolve().parent;h=lambda b:hashlib.sha256(b).hexdigest()
seen=set()
for line in (p/'MANIFEST.sha256').read_text(encoding='utf8').splitlines():
 a,n=line.split('  ',1);assert n not in seen and h((p/n).read_bytes())==a,n;seen.add(n)
assert seen=={f.relative_to(p).as_posix() for f in p.rglob('*') if f.is_file() and f.name not in {'MANIFEST.sha256','SHA256SUMS'}}
for slug,count,reports,free in [('hRows',68,136,131),('hBase',16,115,88),('signed',7,18,0)]:
 x=json.loads((p/slug/'local-receipt-summary.json').read_text(encoding='utf8'))
 assert len(x['modules'])==count and x['named_report_count']==reports and x['axiom_free']==free
 assert sum(len(v['named_axioms']) for v in x['modules'])==reports
 for v in x['modules']:
  assert v['exit']==0 and all(len(v[k])==64 for k in ('source_sha256','log_sha256','olean_sha256','receipt_sha256'))
  assert all(set(a)<={'propext','Classical.choice','Quot.sound'} for a in v['named_axioms'].values())
for slug,args in [('history',['--compare','result.json']),('parity',[])]:
 q=p/slug;r=json.loads(subprocess.check_output([sys.executable,'-B',str(q/'verify.py'),*args],cwd=q))
 assert r==json.loads((q/'result.json').read_text(encoding='utf8'))
print('PASS: public bytes, receipt metadata, exact history and parity arithmetic; no public Lean replay')
