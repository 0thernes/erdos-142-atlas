from pathlib import Path
import hashlib,json,subprocess,sys
P=Path(__file__).resolve().parent
H=lambda b:hashlib.sha256(b).hexdigest()
seen=set()
for line in (P/'MANIFEST.sha256').read_text(encoding='ascii').splitlines():
 h,n=line.split('  ',1);q=(P/n).resolve()
 assert q.is_relative_to(P) and n not in seen and H(q.read_bytes())==h;seen.add(n)
assert seen=={f.relative_to(P).as_posix() for f in P.rglob('*') if f.is_file() and f.name not in {'MANIFEST.sha256','SHA256SUMS'}}
def read(n):return json.loads((P/n).read_bytes())
pro=read('source-provenance.json')
assert set(pro)=={'rank-primary','rank-review','chain-primary','chain-review'}
for obj in pro.values():
 assert len(obj['source_manifest_sha256'])==64
 for n,v in obj['public_copies'].items():assert H((P/n).read_bytes())==v['sha256']
assert 'Consider distinct primes $p,q' in (P/'chain-paper.tex').read_text(encoding='utf8')
assert 'cycle_indices_in_pinned_certificate' not in (P/'projection-cycle-receipt.json').read_text()
q=read('projection-cycle-receipt.json')
assert q['q215']['forward_edges']==78 and [z['cycle_length'] for z in q['q215']['projection_cycles']]==[2,3]
assert [z['cycle_length'] for z in q['q437']['projection_cycles']]==[3,3]
checks=[
 ('verify-rank-primary.py','rank-primary-receipt.json',()),
 ('verify-moment-primary.py','moment-primary-receipt.json',()),
 ('verify-chain-primary.py','chain-primary-receipt.json',()),
 ('verify-rank-independent.py','rank-review-receipt.json',('primary_manifest','source_git_objects','prior_manifest_trees')),
 ('verify-chain-independent.py','chain-review-receipt.json',('primary_manifest','q215_forward_edges','source_projection_cycles'))]
for script,f,removed in checks:
 got=json.loads(subprocess.check_output([sys.executable,'-B',str(P/script)],cwd=P))
 exp=read(f)
 for k in removed:exp.pop(k)
 assert got==exp,(script,got,exp)
 print('PASS',script,flush=True)
print('PASS public mathematical controls and historical source/independent receipt hashes; no private q437 replay or Lean')