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
old=(P/'historical-unamended.tex').read_text();new=(P/'amended-source.tex').read_text()
a='be convex on a convex domain containing all'
b='be Borel measurable on the relevant convex domain, and convex\non that domain containing all'
assert old.count(a)==1 and new==old.replace(a,b)
one=json.loads(subprocess.check_output([sys.executable,'-B',str(P/'verify-primary.py')]))
two=json.loads(subprocess.check_output([sys.executable,'-B',str(P/'verify-independent.py')]))
assert one==json.loads((P/'result.json').read_bytes())
assert two==json.loads((P/'independent-result.json').read_bytes())
am=json.loads((P/'amendment-receipt.json').read_bytes());amr=json.loads((P/'amendment-independent-receipt.json').read_bytes())
assert am['single_premise_replacement'] and amr['single_exact_premise_replacement']
assert one==am['arithmetic_replay']==amr['amendment_original_replay']['arithmetic_replay'] and two==amr['independent_scalar_replay']
print(json.dumps({'exact_single_premise_replacement':True,'primary_arithmetic':one,'independent_arithmetic':two,'scope':'public arithmetic only; predecessor manifests pinned from historical receipts; no Lean'},indent=2))
