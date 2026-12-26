from pathlib import Path
import hashlib,json,subprocess,sys
p=Path(__file__).resolve().parent
for l in (p/'MANIFEST.sha256').read_text().splitlines():
 h,f=l.split(maxsplit=1);assert hashlib.sha256((p/f).read_bytes()).hexdigest()==h
for n in ('dp','moving-domain','lacunary','multiscale'):
 for k in (n,n+'-review'):
  q=p/k
  assert json.loads(subprocess.check_output([sys.executable,'-B',str(q/'verify.py')],cwd=q,text=True))==json.loads((q/'result.json').read_text()),k
r=json.loads((p/'c07-evaluator-equivalence'/'local-receipts.json').read_text());assert r['source_members']==168 and len(r['verified_module_receipts'])==33
assert all(z['exit']==0 and all(len(z[k])==64 for k in ('receipt_sha256','source_sha256','log_sha256','olean_sha256')) for z in r['verified_module_receipts'])
print('PASS eight exact control replays and scoped C07 receipt consistency (not Lean replay)')
