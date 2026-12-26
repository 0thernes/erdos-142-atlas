from pathlib import Path
import hashlib,json,sys,subprocess
P=Path(__file__).resolve().parent
H=lambda b:hashlib.sha256(b).hexdigest()
seen=set()
for line in (P/'MANIFEST.sha256').read_text(encoding='ascii').splitlines():
 h,n=line.split('  ',1);q=(P/n).resolve();assert q.is_relative_to(P) and n not in seen and H(q.read_bytes())==h;seen.add(n)
assert seen=={f.relative_to(P).as_posix() for f in P.rglob('*') if f.is_file() and f.name not in {'MANIFEST.sha256','SHA256SUMS'}}
p=json.loads((P/'source-provenance.json').read_bytes())
assert H((P/'paper.tex').read_bytes())==p['combined_paper']['sha256']
assert H((P/'paper.pdf').read_bytes())==p['combined_paper']['pdf_sha256']
for obj in p['packets'].values():
 assert len(obj['source_manifest_sha256'])==64
 for n,v in obj['public_copies'].items():assert H((P/n).read_bytes())==v['sha256']
for n in ('moving-primary','moving-review','convex-primary','convex-review','minplus-primary','minplus-review'):
 got=json.loads(subprocess.check_output([sys.executable,'-B',str(P/('verify-'+n+'.py'))],cwd=P))
 exp=json.loads((P/(n+'-receipt.json')).read_bytes())
 if n.endswith('review'):exp.pop('primary_manifest')
 assert got==exp,(n,got,exp)
 print('PASS',n,flush=True)
print('PASS three primary and three independent arithmetic checks, combined PDF and historical manifests; no private source replay or Lean')