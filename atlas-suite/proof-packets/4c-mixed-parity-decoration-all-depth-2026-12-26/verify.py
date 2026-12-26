from pathlib import Path
import hashlib,json,subprocess,sys
p=Path(__file__).resolve().parent
seen=set()
for row in (p/'MANIFEST.sha256').read_text().splitlines():
 a,n=row.split('  ',1);assert n not in seen and hashlib.sha256((p/n).read_bytes()).hexdigest()==a,n;seen.add(n)
assert seen=={q.relative_to(p).as_posix() for q in p.rglob('*') if q.is_file() and q.name not in {'MANIFEST.sha256','SHA256SUMS'}}
q=p/'primary';actual=json.loads(subprocess.check_output([sys.executable,'-B',str(q/'verify.py'),'--compare','result.json'],cwd=q))
assert actual==json.loads((q/'result.json').read_text(encoding='utf8'))
print('PASS exact finite mixed-parity checks and byte manifest; architecture-specific theorem, not global 4c')
