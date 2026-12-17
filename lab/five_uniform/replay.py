"""Rebuild from Lean sources only. See README.md for the exact toolchain and Mathlib pin."""
import os, re, subprocess, sys, tempfile, hashlib
from pathlib import Path
IS_UPPER = False
base=Path(__file__).resolve().parent
pin='+'+(base/'lean-toolchain').read_text().strip()
assert pin=='+leanprover/lean4:v4.35.0'
prior=base.parent/'scale_stability'
old=[] if IS_UPPER else 'Extremal Packing Five Outer FiveTransfer Inner Bound FiveAsymptotic'.split()
new='Rows Patterns Digits Balance Geometry Transfer Barrier'.split() if IS_UPPER else ['FiveUniform','Asymptotic']
required={'Prefix.two_band_bound','Prefix.transfer','Geometry.dense_rows','Geometry.combine'} if IS_UPPER else {
    'Five.five_bound','FiveUniform.five_uniform','FiveReal.five_bound_real','FiveReal.five_asymptotic'}
def run(args,cwd,env):
    proc=subprocess.run(args,cwd=cwd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf8',errors='replace')
    if proc.stdout:print(proc.stdout.rstrip(),flush=True)
    proc.check_returncode()
    return proc.stdout
with tempfile.TemporaryDirectory(dir=base) as tmp:
    work=Path(tmp)
    env=dict(os.environ,LEAN_PATH=tmp,LEAN_NUM_THREADS=os.environ.get('LEAN_NUM_THREADS','2'))
    version=run(['lean',pin,'--version'],tmp,env)
    if 'version 4.35.0' not in version: raise RuntimeError(version)
    if not IS_UPPER:
        math=Path(os.environ['MATHLIB_DIR']).resolve()
        sha=subprocess.check_output(['git','-C',str(math),'rev-parse','HEAD'],text=True).strip()
        if sha!='56a005855ea17e0b0958f73ec801ae140b0a1679':raise ValueError('Mathlib revision '+sha)
        paths=[math/'.lake/build/lib/lean']+[p/'.lake/build/lib/lean' for p in sorted((math/'.lake/packages').iterdir()) if (p/'.lake/build/lib/lean').is_dir()]
        print('Mathlib',sha,flush=True)
    reports=set()
    for name in old+new:
        path=(prior if name in old else base)/(name+'.lean')
        data=path.read_bytes()
        print(name,hashlib.sha256(data).hexdigest(),flush=True)
        (work/path.name).write_bytes(data)
        if name=='Asymptotic':
            env['LEAN_PATH']=os.pathsep.join(map(str,[work]+paths))
        out=run(['lean',pin,'-DwarningAsError=true','-o',name+'.olean',path.name],tmp,env)
        for theorem,raw in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",out):
            if set(raw.split(', '))-{'propext','Classical.choice','Quot.sound'}: raise ValueError((theorem,raw))
            reports.add(theorem)
        reports.update(re.findall(r"'([^']+)' does not depend on any axioms",out))
    if required-reports:raise RuntimeError('Missing '+repr(required-reports))
    run(['leanchecker',pin,*old,*new],tmp,env)
    print('PASS',len(old+new),'modules,',len(reports),'dependency reports',flush=True)
if IS_UPPER and (base/'paper.tex').is_file():
    subprocess.run([sys.executable,'-B','check_geometry.py','paper.tex'],cwd=base,check=True)
