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
res={}
for slug in ('character-mask','actual-count','phase-fubini'):
    q=p/slug;res[slug]=json.loads(subprocess.check_output([sys.executable,'-B',str(q/'verify.py')],cwd=q))
    assert res[slug]==json.loads((q/'result.json').read_bytes())
rev=json.loads((p/'character-review'/'result.json').read_bytes())
assert rev['primary_replay']=='exact' and rev['unequal_arc_length_controls']==66384
rev=json.loads((p/'count-review'/'result.json').read_bytes())
assert prov['actual-count']['source_manifest_sha256'] in rev['pins'].values()
assert rev['maximum']==res['actual-count']['factor']=='37/288' and F(37,288)<F(7,24)
rev=json.loads((p/'fubini-review'/'result.json').read_bytes())
assert rev['original_exact_replay'] and rev['primary']==prov['phase-fubini']['source_manifest_sha256']
print('PASS three portable exact phase-mask replays and archived independent reviews; scoped phase-only limitation')
