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
for slug in ('second-region','union-hole','prefix-arrangement'):
    q=p/slug;out=json.loads(subprocess.check_output([sys.executable,'-B',str(q/'verify.py')],cwd=q))
    assert out==json.loads((q/'result.json').read_bytes());primary[slug]=out
rev=json.loads((p/'second-region-review'/'result.json').read_bytes())
assert rev['original_exact_replay'] and rev['primary']==prov['second-region']['source_manifest_sha256']
rev=json.loads((p/'union-hole-review'/'result.json').read_bytes())
assert rev['original_replay']=='exact' and rev['q']==primary['union-hole']['identified_prefix_area']=='13/1152'
rev=json.loads((p/'prefix-arrangement-review'/'result.json').read_bytes())
assert rev['original_exact_replay'] and rev['primary']==prov['prefix-arrangement']['source_manifest_sha256'] and rev['all_area_partition_exact_match']
assert rev['label_classes']==len(primary['prefix-arrangement']['partition'])==67
assert rev['no_mixed_base_area']==primary['prefix-arrangement']['no_mixed_base_area']=='53/576'
assert F(1,144)+F(5,1152)==F(13,1152)
print('PASS three exact portable prefix-region replays and independent review metadata; finite prefix geometry/identified holes, no global claim')
