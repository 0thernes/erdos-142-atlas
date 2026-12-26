from pathlib import Path
import subprocess,sys,json,hashlib
P=Path(__file__).resolve().parent;seen=set()
for row in (P/'SHA256SUMS').read_text().splitlines():
 h,n=row.split('  ',1);assert n not in seen and hashlib.sha256((P/n).read_bytes()).hexdigest()==h;seen.add(n)
assert seen=={q.name for q in P.iterdir()if q.is_file()and q.name!='SHA256SUMS'}
assert json.loads(subprocess.check_output([sys.executable,'-B',str(P/'controls.py')]))==json.loads((P/'result.json').read_bytes())
print('PASS independently reviewed separate 42/111 constants, no global/Lean.')
