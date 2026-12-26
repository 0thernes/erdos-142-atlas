from pathlib import Path
import hashlib,sys,subprocess,json,argparse
P=Path(__file__).resolve().parent;H=lambda b:hashlib.sha256(b).hexdigest()
a=argparse.ArgumentParser();a.add_argument('--source-repo',type=Path);o=a.parse_args()
seen=set()
for row in (P/'MANIFEST.sha256').read_text().splitlines():
 h,n=row.split('  ',1);assert n not in seen and H((P/n).read_bytes())==h;seen.add(n)
assert seen=={q.name for q in P.iterdir()if q.is_file()and q.name!='MANIFEST.sha256'}
for s,n in [('primary-controls.py','primary-receipt.json'),('review-controls.py','independent-receipt.json')]:assert json.loads(subprocess.check_output([sys.executable,'-B',str(P/s)]))==json.loads((P/n).read_bytes())
if o.source_repo:
 q=json.loads((P/'source-receipts.json').read_bytes());assert H(subprocess.check_output(['git','-C',str(o.source_repo),'show',q['source_commit']+':CLAIMS.md']))==q['source_claim_blob_sha256'];print('PASS exact public source claim blob')
print('PASS plane-star and independent exact controls; no new Lean or global claim.')
