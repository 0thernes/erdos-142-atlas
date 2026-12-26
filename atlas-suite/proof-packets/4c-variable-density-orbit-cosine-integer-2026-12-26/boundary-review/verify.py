import hashlib,json,subprocess,sys
from pathlib import Path
p=Path(__file__).resolve().parent.parent/'boundary'
m='575d5b73aaa0a67416ab8c697e6fe0d9a91e27ecb2fd762e2918d3bd121d6812'
members=5 # Original sealed source checked before curation.
orig=json.loads(subprocess.check_output([sys.executable,'-B',str(p/'verify.py')],cwd=p))
assert orig==json.loads((p/'result.json').read_text())
print(json.dumps(dict(primary_manifest=m,members=members,original=orig),sort_keys=True,indent=2))
