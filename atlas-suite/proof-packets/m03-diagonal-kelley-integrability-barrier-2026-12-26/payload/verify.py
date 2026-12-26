from pathlib import Path
import hashlib,subprocess,sys,argparse,json
P=Path(__file__).resolve().parent
def H(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def manifest(base,name='SHA256SUMS',pin=None):
    f=base/name
    if pin:assert H(f)==pin
    rows={}
    for line in f.read_text(encoding='utf-8').splitlines():
        h,n=line.split('  ',1);p=base/n
        assert n not in rows and p.resolve().is_relative_to(base) and H(p)==h,n
        rows[n]=h
    return rows
a=argparse.ArgumentParser();a.add_argument('--source-repo',type=Path);o=a.parse_args()
all_rows=manifest(P)
assert set(all_rows)=={p.relative_to(P).as_posix() for p in P.rglob('*') if p.is_file() and p!=P/'SHA256SUMS' and '__pycache__' not in p.parts}
primary=P/'primary';review=P/'independent-review'
manifest(primary,pin='ef8097b61b1415e56c9b570de916531bcb5e1c81b7a7f386f4fdc67e3239133f')
manifest(review,pin='3a3ba585b4f8a2de66bc9dde57996f5a2b8758fe9b853d0b5d7f8eef245f8643')
for folder,program in ((primary,'verify.py'),(review,'review.py')):
    assert json.loads(subprocess.check_output([sys.executable,'-B',str(folder/program)],text=True))==json.loads((folder/'result.json').read_text())
assert (primary/'paper.pdf').read_bytes().startswith(b'%PDF-')
source=o.source_repo or P.parents[1]
pins=json.loads((P/'source-pins.json').read_text())
p=source/pins['file']
if o.source_repo or P.parent.name=='reconstruction':
    b=p.read_bytes()
    assert hashlib.sha256(b).hexdigest()==pins['sha256']
    assert hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()==pins['git_blob']
    print('PASS public source bytes and Git blob pin, no old commit object required.')
else:
    print('Standalone packet: pass --source-repo to additionally check pinned source bytes.')
for name,h in all_rows.items():assert H(P/name)==h
print('PASS exact primary and independent finite controls; synthetic nonintegrable pair-family obstruction only.')
