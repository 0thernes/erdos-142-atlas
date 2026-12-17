# SPDX-License-Identifier: Apache-2.0
"""Build the MRST p=11 proof with the pinned Lean kernel. Interruptible."""
import argparse, hashlib, json, os, re, subprocess, time
from pathlib import Path
ROOT=Path(__file__).resolve().parent
project=Path(os.environ.get('MRST_ROOT',ROOT.parents[1]/'04_Research_Campaigns'/'10_Dec14_Novel_Frontier_Breakthroughs'/'05_MRST_AllPrime_ZeroMathlib')).resolve()
revision='bc1decf57c303804575d6f3299f13d32f3135555'
tool='+leanprover/lean4:v4.35.0'
os.chdir(ROOT)
lib=project/'.lake/build/lib/lean'
if not (lib/'MRST/SmallPrimesCore.olean').is_file():
    raise SystemExit('First run lake build MRST.SmallPrimesCore in the pinned MRST project.')
if subprocess.check_output(['git','--no-optional-locks','-C',str(project),'rev-parse','HEAD']).decode().strip()!=revision:
    raise SystemExit('Wrong MRST revision')
if subprocess.check_output(['git','--no-optional-locks','-C',str(project),'status','--porcelain','--','MRST']).strip():
    raise SystemExit('MRST sources have changed')
os.environ['LEAN_PATH']=str(lib)+os.pathsep+str(ROOT)
os.environ['LEAN_NUM_THREADS']='1'
parser=argparse.ArgumentParser()
parser.add_argument('--resume',action='store_true',help='Reuse outputs with matching source and dependency digests.')
parser.add_argument('--memory',type=int,default=1500,help='Lean memory cap in MB.')
args=parser.parse_args()
def digest(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def build(name,deps,reports):
    src=Path(name+'.lean')
    out=Path(name+'.olean')
    log=Path(name+'.log')
    stamp=Path(name+'.checked.json')
    check={'source':digest(src),'deps':{f.name:digest(f) for f in deps},'tool':tool,'mrst':revision}
    if args.resume and stamp.is_file() and out.is_file() and log.is_file():
        record=json.loads(stamp.read_text())
        if all(check[k]==record.get(k) for k in check) and record['olean']==digest(out) and record['log']==digest(log):
            print('REUSED',name,flush=True)
            return out
    print('START',name,flush=True)
    t=time.monotonic()
    cmd=['lean',tool,'-j1',f'-M{args.memory}','-o',out.name,src.name]
    with log.open('wb') as h:
        r=subprocess.run(cmd,stdout=h,stderr=subprocess.STDOUT)
    elapsed=round(time.monotonic()-t,2)
    body=log.read_text('utf8',errors='replace')
    found=re.findall(r"depends on axioms: \[(.*?)\]",body)
    if (r.returncode or 'warning:' in body or 'error:' in body or len(found)!=reports
        or any(dep.strip() not in ['propext','Classical.choice','Quot.sound'] for group in found for dep in group.split(','))):
        print('FAILED',name,r.returncode,elapsed,body[:450],flush=True)
        raise SystemExit(1)
    check.update(olean=digest(out),log=digest(log),seconds=elapsed)
    stamp.write_text(json.dumps(check,indent=1)+'\n',encoding='utf8')
    print('CHECKED',name,elapsed,flush=True)
build('Words11',[lib/'MRST/SmallPrimesCore.olean'],2)
build('Mask11',[Path('Words11.olean')],1)
rows=[Path(f'MaskRow{x}.olean') for x in range(11)]
for i in reversed(range(11)):
    build(f'MaskRow{i}',[Path('Mask11.olean'),Path('Words11.olean')],1)
build('Final11',rows+[Path('Words11.olean'),Path('Mask11.olean')],3)
build('Exact11',[Path('Final11.olean')]+rows+[Path('Words11.olean'),Path('Mask11.olean')],1)
print('All 66 patterns, both threshold directions and the four extremal sizes passed.',flush=True)
