from pathlib import Path
import hashlib,json,subprocess,sys,argparse,tempfile,shutil
D=Path(__file__).resolve().parent;P=D/'payload';H=lambda b:hashlib.sha256(b).hexdigest()
a=argparse.ArgumentParser();a.add_argument('--source-repo',type=Path);o=a.parse_args()
seen=set()
for l in (D/'SHA256SUMS').read_text(encoding='utf8').splitlines():
 h,n=l.split('  ',1);assert n not in seen and (D/n).resolve().is_relative_to(D) and H((D/n).read_bytes())==h;seen.add(n)
assert seen=={f.relative_to(D).as_posix()for f in D.rglob('*')if f.is_file()and f!=D/'SHA256SUMS' and '__pycache__' not in f.parts}
subprocess.check_call([sys.executable,'-B',str(P/'verify.py')]+(["--source-repo",str(o.source_repo)] if o.source_repo else []))
print('PASS atlas wrapper and exact original packet. Scope unchanged.')
