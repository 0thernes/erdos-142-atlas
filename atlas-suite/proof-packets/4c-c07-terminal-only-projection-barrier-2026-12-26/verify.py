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
for k in ('primary','review'):
 o=json.loads(subprocess.check_output([sys.executable,'-B',str(P/('verify-'+k+'.py'))]))
 expected=json.loads((P/(k+'-receipt.json')).read_bytes())
 if 'manifest_members' in expected:expected['manifest_members_receipt']=expected.pop('manifest_members')
 assert o==expected;results[k]=o
print(json.dumps({'portable_replays':results,'scope':'arithmetic replays; prior source manifests are historical receipts only'},indent=2))
