from pathlib import Path
import hashlib,json,subprocess,sys
from fractions import Fraction as F
p=Path(__file__).resolve().parent;H=lambda b:hashlib.sha256(b).hexdigest()
seen=set()
for line in (p/'MANIFEST.sha256').read_text(encoding='utf8').splitlines():
 h,n=line.split('  ',1);q=(p/n).resolve();assert q.is_relative_to(p) and n not in seen and H(q.read_bytes())==h;seen.add(n)
assert seen=={f.relative_to(p).as_posix() for f in p.rglob('*') if f.is_file() and f.name not in {'MANIFEST.sha256','SHA256SUMS'}}
prov=json.loads((p/'source-provenance.json').read_bytes());assert len(prov)==9
for slug,row in prov.items():
 assert len(row['source_manifest_sha256'])==64 and row['verified_original_members']>0
 for n,v in row['included'].items():assert H((p/slug/n).read_bytes())==v['public_sha256'] and len(v['source_sha256'])==64
for slug in ('crossfiber','two-cap','two-attain','three-cap'):
 q=p/slug;out=json.loads(subprocess.check_output([sys.executable,'-B',str(q/'verify.py')],cwd=q));assert out==json.loads((q/'result.json').read_bytes());r=json.loads((p/(slug+'-review')/'result.json').read_bytes());assert r['exact_replay']==out and r['primary']==prov[slug]['source_manifest_sha256']
assert F(7,24)>F(1,4) and F(7,24)<F(580518528116805469012,10**21)**2
assert F(580518528116805469012,10**21)**3<F(19,96) and F(19,96)**2<F(1,8)
print('PASS four exact portable physical fiber arithmetic replays, independent metadata and editorial source; no Lean/global claim')
