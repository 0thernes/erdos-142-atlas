from pathlib import Path
from fractions import Fraction as F
import hashlib,json,subprocess,sys
p=Path(__file__).resolve().parent
H=lambda b:hashlib.sha256(b).hexdigest()
seen=set()
for line in (p/'MANIFEST.sha256').read_text(encoding='utf8').splitlines():
    h,n=line.split('  ',1);q=(p/n).resolve()
    assert q.is_relative_to(p) and n not in seen and H(q.read_bytes())==h;seen.add(n)
assert seen=={f.relative_to(p).as_posix() for f in p.rglob('*') if f.is_file() and f.name not in {'MANIFEST.sha256','SHA256SUMS'}}
prov=json.loads((p/'source-provenance.json').read_bytes());assert len(prov)==2
for slug,row in prov.items():
    assert len(row['source_manifest_sha256'])==64 and row['verified_original_members']>0
    for n,v in row['included'].items():
        assert H((p/slug/n).read_bytes())==v['public_sha256'] and len(v['source_sha256'])==64
q=p/'ceiling';out=json.loads(subprocess.check_output([sys.executable,'-B',str(q/'verify.py')],cwd=q))
assert out==json.loads((q/'result.json').read_bytes())
rev=json.loads((p/'independent-review'/'result.json').read_bytes())
assert rev['exact_original_replay'] and rev['primary']==prov['ceiling']['source_manifest_sha256']
assert rev['exact_entire_initial_hole']==out['initial_hole']=='1/288'
assert out['sigma']=='53/576' and out['relative_upper']=='3/805'
assert (1+F(3,805))**2<(1+F(1,392))**3
print('PASS fixed-operator entire-hole portable replay and archived independent review binding')
