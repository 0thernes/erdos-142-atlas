from pathlib import Path
from fractions import Fraction as F
import hashlib,json,subprocess,sys
p=Path(__file__).resolve().parent;H=lambda b:hashlib.sha256(b).hexdigest()
seen=set()
for l in (p/'MANIFEST.sha256').read_text(encoding='utf8').splitlines():
 h,n=l.split('  ',1);q=(p/n).resolve();assert q.is_relative_to(p) and n not in seen and H(q.read_bytes())==h;seen.add(n)
assert seen=={f.relative_to(p).as_posix() for f in p.rglob('*') if f.is_file() and f.name not in {'MANIFEST.sha256','SHA256SUMS'}}
prov=json.loads((p/'source-provenance.json').read_bytes());assert len(prov)==4
for slug,row in prov.items():
 assert len(row['source_manifest_sha256'])==64 and row['verified_original_members']>0
 for n,v in row['included'].items():assert H((p/slug/n).read_bytes())==v['public_sha256'] and len(v['source_sha256'])==64
for slug in ['quantile','rigidity']:
 q=p/slug;out=json.loads(subprocess.check_output([sys.executable,'-B',str(q/'verify.py')],cwd=q));assert out==json.loads((q/'result.json').read_bytes())
 rev=json.loads((p/(slug+'-review')/'result.json').read_bytes());assert rev['original_replay']==out and rev['primary_manifest']==prov[slug]['source_manifest_sha256']
r=F(580518528116805469012,10**21);u=F(98554357129183,504000000000000)
assert F(7,24)<r**2 and u<r**3<F(19,96) and r**3-u>F(9,10**5)
print('PASS two exact quantile/rigidity replays; finite-depth scope, no Lean/global claim')
