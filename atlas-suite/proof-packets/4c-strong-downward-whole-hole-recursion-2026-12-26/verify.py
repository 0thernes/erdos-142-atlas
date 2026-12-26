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
prov=json.loads((p/'source-provenance.json').read_bytes());assert len(prov)==6
for slug,row in prov.items():
    assert len(row['source_manifest_sha256'])==64 and row['verified_original_members']>0
    for n,v in row['included'].items():
        assert H((p/slug/n).read_bytes())==v['public_sha256'] and len(v['source_sha256'])==64
primary={}
for slug in ('strong-gate','recursion','all-low'):
    q=p/slug;out=json.loads(subprocess.check_output([sys.executable,'-B',str(q/'verify.py')],cwd=q))
    assert out==json.loads((q/'result.json').read_bytes());primary[slug]=out
rev=json.loads((p/'strong-gate-review'/'result.json').read_bytes())
assert rev['original_replay']==primary['strong-gate'] and rev['primary_manifest']==prov['strong-gate']['source_manifest_sha256']
rev=json.loads((p/'recursion-review'/'result.json').read_bytes())
assert rev['original_replay']=='PASS' and rev['primary_manifest']==prov['recursion']['source_manifest_sha256']
rev=json.loads((p/'all-low-review'/'result.json').read_bytes())
assert rev['original_exact_replay'] and rev['primary']==prov['all-low']['source_manifest_sha256']
assert (1+F(3,1162))**2<(1+F(1,392))**3
print('PASS three exact portable recursion replays and archived independent reviews; scoped strong gate and fixed identified-hole decay only')
