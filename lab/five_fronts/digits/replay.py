"""Self-contained digit-alphabet proof replay, Python 3.9+ and elan."""
from pathlib import Path
import hashlib, os, re, subprocess, sys, tempfile
base=Path(__file__).resolve().parent
names='Rows Transfer Blocks Cut BalanceExact LinearGrid Seed Realize SharpBound SingleWeight'.split()
pin='+'+(base/'lean-toolchain').read_text().strip()
if pin!='+leanprover/lean4:v4.35.0':raise ValueError(pin)
required={'Sharp.sharp_upper','Sharp.sharp_attained','Sharp.extremizer',
          'Sharp.gridUp','Sharp.gridDown','Sharp.balance','Sharp.cut_eq','Sharp.realize',
          'SingleWeight.localLift','SingleWeight.symbolPrefix','SingleWeight.digitAP',
          'SingleWeight.constantWeight','SingleWeight.injective','SingleWeight.symbolInj'}
def check(log):
    found=set()
    if any(i in log for i in ('sorryAx','error:','warning:')):raise ValueError('Build diagnostic')
    for decl,items in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",log):
        if set(items.split(', '))-{'propext','Classical.choice','Quot.sound'}:raise ValueError((decl,items))
        found.add(decl)
    if required-found:raise ValueError(required-found)
    return len(found)
def clean():
    with tempfile.TemporaryDirectory(dir=base) as tmp:
        env=dict(os.environ,LEAN_PATH=tmp,LEAN_NUM_THREADS='1')
        def run(*args):
            p=subprocess.run(args,cwd=tmp,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                             encoding='utf8',errors='replace')
            if p.stdout.strip():print(p.stdout.strip(),flush=True)
            p.check_returncode()
            return p.stdout
        ver=run('lean',pin,'--version')
        if 'version 4.35.0' not in ver:raise ValueError(ver)
        log=''
        for n in names:
            data=(base/(n+'.lean')).read_bytes()
            print(n,hashlib.sha256(data).hexdigest(),flush=True)
            (Path(tmp)/(n+'.lean')).write_bytes(data)
            log+=run('lean',pin,'-j1','-DwarningAsError=true','-o',n+'.olean',n+'.lean')
            result=run('leanchecker',pin,'--verbose',n)
            if 'replaying '+n not in result:raise ValueError(result)
            print('Kernel replay passed',n,flush=True)
        count=check(log)
        run(sys.executable,'-B',str(base/'cells.py'))
        print('PASS',len(names),'modules,',count,'dependency reports')
if __name__=='__main__':clean()
