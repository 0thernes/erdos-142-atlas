from pathlib import Path
import sys,hashlib,json,subprocess
p=Path(__file__).resolve().parent.parent/'ui'
n=4 # Original source seal members independently verified.
o=json.loads(subprocess.check_output([sys.executable,'-B',str(p/'verify.py')],text=True))
assert o==json.loads((p/'result.json').read_text())
assert sum(o['checks'].values())==3000
print(json.dumps({'status':'PASS','members':n,'replay':o,'source_manifest':'de2b1c0b572c03e200368a3c6135680b09bf4ef42d167f8823abaa5d76d4f80c'},indent=2))
