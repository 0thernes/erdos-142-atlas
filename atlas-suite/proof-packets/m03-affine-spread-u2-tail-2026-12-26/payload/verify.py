from pathlib import Path
import subprocess,sys,argparse,json,hashlib
P=Path(__file__).resolve().parent;H=lambda b:hashlib.sha256(b).hexdigest()
pa=argparse.ArgumentParser();pa.add_argument('--source-repo',type=Path);a=pa.parse_args()
expected={q.name for q in P.iterdir()if q.is_file()and q.name!='SHA256SUMS'};seen=set()
for line in (P/'SHA256SUMS').read_text().splitlines():
 h,n=line.split('  ',1);assert n in expected and n not in seen and H((P/n).read_bytes())==h;seen.add(n)
assert seen==expected
prov=json.loads((P/'source-receipts.json').read_bytes())
for n,h in prov['public_sha256'].items():assert H((P/n).read_bytes())==h
for n,label in [('primary-controls.py','primary'),('independent-controls.py','independent')]:
 assert json.loads(subprocess.check_output([sys.executable,'-B',str(P/n)]))==json.loads((P/(label+'-receipt.json')).read_bytes())
if a.source_repo:
 pins=json.loads((P/'source-pins.json').read_bytes())
 for n,x in pins['files'].items():
  key=pins['commit']+':'+n
  assert H(subprocess.check_output(['git','-C',str(a.source_repo),'show',key]))==x['sha256']
  assert subprocess.check_output(['git','-C',str(a.source_repo),'rev-parse',key]).decode().strip()==x['blob']
 print('Four source blobs exact; no Lean.')
print('PASS reviewed original 44/144 affine Fourier-tail controls, exact independent arithmetic, manifest; no global/Lean.')
