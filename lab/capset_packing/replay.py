"""Sequential clean replay. Requires Python 3.9+ and Lean 4.36.0 via elan."""
import hashlib, json, os, re, subprocess, sys, time
from pathlib import Path

here=Path(__file__).resolve().parent
root=here.parent
src=(Path(sys.argv[1]).resolve() if len(sys.argv)>1 else
     root/'capset_world_record')
out=(Path(sys.argv[2]).resolve() if len(sys.argv)>2 else
     here/'replay')
out.mkdir(exist_ok=False,parents=True)
env=dict(os.environ,ELAN_TOOLCHAIN='leanprover/lean4:v4.36.0',LEAN_PATH=str(out),LEAN_NUM_THREADS='1')
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
inputs=[src/file for file in json.loads((here/'inputs.json').read_text())]+[
    here/name for name in ('CapTransfer.lean','check.py','replay.py','inputs.json','certificate.json')]
hashes={f.name:sha(f) for f in inputs}
(out/'files.json').write_text(json.dumps(hashes,indent=2)+'\n')

def run(name,cmd,cwd):
    print(name,flush=True)
    start=time.monotonic()
    with (out/(name+'.txt')).open('wb') as log:
        result=subprocess.run(cmd,cwd=cwd,env=env,stdout=log,stderr=subprocess.STDOUT)
    with (out/'commands.log').open('a',encoding='utf8') as record:
        print(f'{name} | exit {result.returncode} | {time.monotonic()-start:.2f} s |',
              subprocess.list2cmdline(list(map(str,cmd))),file=record)
    result.check_returncode()
    return (out/(name+'.txt')).read_text(encoding='utf8')

run('python-version',[sys.executable,'-V'],here)
run('finite',[sys.executable,'-B','-I','check.py',src],here)
version=run('lean-version',['lean','--version'],here)
if '4.36.0' not in version: raise RuntimeError(version)
modules=['FlagTable22222','PivotCodeS28','Alphabets7D','Sync27','BootstrapRecord',
         'CapSetTransfer','VerifyAxioms','CapTransfer']
counts={}
for mod in modules:
    where=here if mod=='CapTransfer' else src
    txt=run(mod,['lean','-j1','-DwarningAsError=true','-o',out/(mod+'.olean'),mod+'.lean'],where)
    if mod in ('VerifyAxioms','CapTransfer'):
        groups=re.findall(r"depends on axioms:\s*\[([^]]*)\]",txt)
        if any(set(re.split(r',\s*',s.strip()))-{'propext','Quot.sound','Classical.choice'} for s in groups):
            raise ValueError(txt)
        counts[mod]=len(groups)+txt.count('does not depend on any axioms')
        if counts[mod] != (46 if mod=='VerifyAxioms' else 9):
            raise ValueError(counts)
    if mod=='CapTransfer':
        expected=(here/'AXIOMS.txt').read_text(encoding='utf8')
        if txt.split() != expected.split():
            raise ValueError('Final declaration or axiom list changed')
    if mod!='VerifyAxioms':
        run(mod+'-fresh',['leanchecker','--fresh',mod],out)
if {f.name:sha(f) for f in inputs}!=hashes: raise RuntimeError('inputs changed')
report={'result':'PASS','fresh_checks':len(modules)-1,'axiom_reports':counts,
        'scope':'finite checks and Lean implications only, see Transfer.tex for packing'}
(out/'result.json').write_text(json.dumps(report,indent=2)+'\n')
print(report)
