from pathlib import Path
import hashlib,json,subprocess,sys
p=Path(__file__).resolve().parent
for l in (p/'MANIFEST.sha256').read_text().splitlines():
 h,f=l.split(maxsplit=1);assert hashlib.sha256((p/f).read_bytes()).hexdigest()==h
for n in ('boundary','orbit','cosine'):
 for k in (n,n+'-review'):
  q=p/k;assert json.loads(subprocess.check_output([sys.executable,'-B',str(q/'verify.py')],cwd=q,text=True))==json.loads((q/'result.json').read_text()),k
print('PASS six exact arithmetic/control replays; no new Lean')
