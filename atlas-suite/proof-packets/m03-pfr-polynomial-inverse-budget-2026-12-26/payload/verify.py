from pathlib import Path
import subprocess,sys,argparse,json,hashlib
P=Path(__file__).resolve().parent;H=lambda b:hashlib.sha256(b).hexdigest()
a=argparse.ArgumentParser();a.add_argument('--source-repo',type=Path);o=a.parse_args()
seen=set()
for row in (P/'SHA256SUMS').read_text().splitlines():
 h,n=row.split('  ',1); assert n not in seen and H((P/n).read_bytes())==h; seen.add(n)
assert seen=={q.name for q in P.iterdir() if q.is_file() and q.name!='SHA256SUMS'}
assert json.loads(subprocess.check_output([sys.executable,'-B',str(P/'independent-controls.py'),'--compare']))==json.loads((P/'independent-receipt.json').read_bytes())
if o.source_repo:
 pins=json.loads((P/'source-pins.json').read_bytes())
 for i in pins['source_pins']:
  k=pins['source_commit']+':'+i['file']; assert H(subprocess.check_output(['git','-C',str(o.source_repo),'show',k]))==i['sha256']; assert subprocess.check_output(['git','-C',str(o.source_repo),'rev-parse',k]).decode().strip()==i['blob']
 print('PASS exact two public source blobs.')
print('PASS exact PFR substitution finite controls; literature theorem dependency, no new Lean/global claim.')
