from pathlib import Path
import hashlib,json,subprocess,sys
p=Path(__file__).resolve().parent
for row in (p/'MANIFEST.sha256').read_text().splitlines():
    h,f=row.split(maxsplit=1);assert hashlib.sha256((p/f).read_bytes()).hexdigest()==h,f
for label in ('spectral','multipass','ui'):
    q=p/label
    args=[sys.executable,'-B',str(q/'verify.py')]
    if label=='spectral': args+=['--compare',str(q/'result.json')]
    assert json.loads(subprocess.check_output(args,text=True))==json.loads((q/'result.json').read_text()),label
for label in ('spectral-review','multipass-review','ui-review'):
    q=p/label
    assert json.loads(subprocess.check_output([sys.executable,'-B',str(q/'verify.py')],text=True))==json.loads((q/'result.json').read_text()),label
print('PASS: exact three source-control and three independent arithmetic replays; no new Lean')
