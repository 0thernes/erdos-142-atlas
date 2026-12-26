from pathlib import Path
from fractions import Fraction as F
import hashlib,json,subprocess,sys
p=Path(__file__).resolve().parent
H=lambda b:hashlib.sha256(b).hexdigest()
seen=set()
for line in (p/'MANIFEST.sha256').read_text(encoding='utf8').splitlines():
    h,n=line.split('  ',1); q=(p/n).resolve()
    assert q.is_relative_to(p) and n not in seen and H(q.read_bytes())==h
    seen.add(n)
assert seen=={f.relative_to(p).as_posix() for f in p.rglob('*') if f.is_file() and f.name not in {'MANIFEST.sha256','SHA256SUMS'}}
prov=json.loads((p/'source-provenance.json').read_bytes());assert len(prov)==9
for slug,row in prov.items():
    assert len(row['source_manifest_sha256'])==64 and row['verified_original_members']>0
    for n,v in row['included'].items():
        assert H((p/slug/n).read_bytes())==v['public_sha256'] and len(v['source_sha256'])==64
primary={}
for slug in ('rigidity','trade','phase-shear-repair','downward-repair'):
    q=p/slug;out=json.loads(subprocess.check_output([sys.executable,'-B',str(q/'verify.py')],cwd=q))
    assert out==json.loads((q/'result.json').read_bytes());primary[slug]=out
r=subprocess.check_output([sys.executable,'-B',str(p/'rigidity-trade-review'/'verify.py')],cwd=p/'rigidity-trade-review').decode()
assert 'scalar checks 7021 PASS' in r
rev=json.loads((p/'phase-shear-review'/'result.json').read_bytes())
assert rev['original_replay']==primary['phase-shear-repair'] and rev['primary_manifest']==prov['phase-shear-repair']['source_manifest_sha256']
rev=json.loads((p/'phase-shear-second-review'/'result.json').read_bytes())
assert rev['original_replay_equal'] and rev['primary']==prov['phase-shear-repair']['source_manifest_sha256']
rev=json.loads((p/'downward-review'/'result.json').read_bytes())
assert rev['original_replay_equal'] and rev['primary']==prov['downward-repair']['source_manifest_sha256']
rev=json.loads((p/'downward-independent-review'/'result.json').read_bytes())
assert rev['original_replay']==primary['downward-repair'] and rev['primary_manifest']==prov['downward-repair']['source_manifest_sha256']
a=F(primary['phase-shear-repair']['actual_volume']);b=F(primary['downward-repair']['actual_volume'])
r=F(580518528116805469012,10**21)
assert F(7,24)**2<a<b<r**4 and (b-F(7,24)**2)/(a-F(7,24)**2)==144
print('PASS four portable exact replays + independent rigidity/trade arithmetic and archived repair reviews; actual d4 gains below incumbent, conditional transfer only')
