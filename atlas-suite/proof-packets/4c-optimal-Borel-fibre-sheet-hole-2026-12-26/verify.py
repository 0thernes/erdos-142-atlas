from pathlib import Path
import hashlib,json,subprocess,sys
p=Path(__file__).resolve().parent
H=lambda b:hashlib.sha256(b).hexdigest()
seen=set()
for line in (p/'MANIFEST.sha256').read_text(encoding='utf8').splitlines():
    h,n=line.split('  ',1);q=(p/n).resolve()
    assert q.is_relative_to(p) and n not in seen and H(q.read_bytes())==h;seen.add(n)
assert seen=={f.relative_to(p).as_posix() for f in p.rglob('*') if f.is_file() and f.name not in {'MANIFEST.sha256','SHA256SUMS'}}
prov=json.loads((p/'source-provenance.json').read_bytes());assert len(prov)==2
for slug,row in prov.items():
    assert len(row['source_manifest_sha256'])==64 and row['verified_original_members']>0
    for n,v in row['included'].items():
        assert H((p/slug/n).read_bytes())==v['public_sha256'] and len(v['source_sha256'])==64
q=p/'Borel-sheet-hole';out=json.loads(subprocess.check_output([sys.executable,'-B',str(q/'verify.py')],cwd=q))
assert out==json.loads((q/'result.json').read_bytes())
rev=json.loads((p/'independent-review'/'result.json').read_bytes())
assert prov['Borel-sheet-hole']['source_manifest_sha256'] in rev['pins'].values()
assert rev['full_sheet_sharp']==out['full_sheet_exact_cap']=='1/288'
assert rev['partial_bound']==out['partial_sheet_upper']=='1/72'
assert rev['disconnected_sumset_negative']
print('PASS Borel full/partial sheet hole exact portable replay and archived independent review')
