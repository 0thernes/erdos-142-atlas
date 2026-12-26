from pathlib import Path
import hashlib,json,subprocess,sys
P=Path(__file__).resolve().parent
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
for line in (P/'MANIFEST.sha256').read_text().splitlines():
    d,f=line.split(maxsplit=1);assert h(P/f)==d
allowed={'propext','Classical.choice','Quot.sound'}
for folder,n,named,free in [('signed',5,18,6),('hbase',24,141,35)]:
    r=json.loads((P/folder/'local-receipt-summary.json').read_text())
    assert len(r)==n
    a=[v for z in r for v in z['named_axioms'].values()]
    assert len(a)==named and sum(not v for v in a)==free
    assert all(set(v)<=allowed for v in a)
for folder in ['d8','full','product']:
    subprocess.run([sys.executable,str(P/folder/'verify.py'),'--compare',str(P/folder/'result.json')],check=True,capture_output=True)
print('PASS: exact packet members; 3 portable arithmetic replays; local receipt counts and axiom boundary only')
