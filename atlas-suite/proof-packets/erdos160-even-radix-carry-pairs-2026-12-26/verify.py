from pathlib import Path
import hashlib,json,subprocess,sys,argparse,tempfile,shutil
D=Path(__file__).resolve().parent;P=D/'payload';H=lambda b:hashlib.sha256(b).hexdigest()
a=argparse.ArgumentParser();a.add_argument('--source-repo',type=Path);o=a.parse_args()
seen=set()
for l in (D/'SHA256SUMS').read_text(encoding='utf8').splitlines():
 h,n=l.split('  ',1);assert n not in seen and (D/n).resolve().is_relative_to(D) and H((D/n).read_bytes())==h;seen.add(n)
assert seen=={f.relative_to(D).as_posix()for f in D.rglob('*')if f.is_file()and f!=D/'SHA256SUMS' and '__pycache__' not in f.parts}
with tempfile.TemporaryDirectory() as t:
 q=Path(t)/'primary';shutil.copytree(P/'primary',q)
 subprocess.check_call([sys.executable,'-B',str(q/'verify.py')]);assert json.loads((q/'replay.json').read_bytes())==json.loads((P/'primary/replay.json').read_bytes())
if o.source_repo:
 got=json.loads(subprocess.check_output([sys.executable,'-B',str(P/'verify-portable.py'),'--primary',str(P/'primary'),'--repo',str(o.source_repo)]));assert got==json.loads((P/'independent-review/result.json').read_bytes());print('PASS source-linked actual wrap controls')
else:
 text=(P/'verify-portable.py').read_text();prefix=text[:text.index('wrap=[]')];args=sys.argv;sys.argv=[str(P/'verify-portable.py'),'--primary',str(P/'primary'),'--repo',str(P)]
 namespace={};exec(compile(prefix,str(P/'verify-portable.py'),'exec'),namespace);sys.argv=args
 got={'independent_full_partition_census':namespace['census'],'exact_weak_cyclic_two_digit_seams_q4_q6':namespace['seam'],'mixed_3AP_controls':namespace['mixed'],'local_maps':len(namespace['maps'])};expect=json.loads((P/'independent-review/result.json').read_bytes());assert json.loads(json.dumps(got))=={k:expect[k]for k in got}
 print('PASS independent census/composition; historical source wrap checks not replayed without source repo.')
print('PASS atlas wrapper and exact original packet. Scope unchanged.')
