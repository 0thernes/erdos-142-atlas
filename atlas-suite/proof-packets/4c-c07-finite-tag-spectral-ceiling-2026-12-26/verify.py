from pathlib import Path
import json,hashlib,subprocess,sys
P=Path(__file__).resolve().parent
H=lambda b:hashlib.sha256(b).hexdigest()
m=P/'MANIFEST.sha256'
if m.exists():
 for line in m.read_text().splitlines():
    h,n=line.split(maxsplit=1);assert H((P/n).read_bytes())==h
prov=json.loads((P/'source-provenance.json').read_bytes())
for row in prov['projections']:assert H((P/row['public']).read_bytes())==row['public_sha256']
results={}
for k,f in [('primary','verify-primary.py'),('review','verify-independent.py')]:
 o=json.loads(subprocess.check_output([sys.executable,'-B',str(P/f)]))
 expected=json.loads((P/(k+'-receipt.json')).read_bytes())
 if 'primary_members' in expected:expected['primary_members_receipt']=expected.pop('primary_members')
 assert o==expected;results[k]=o
print(json.dumps({'portable_replays':results,'scope':'exact arithmetic only; historical manifests retained; no Lean/global'},indent=2))
