"""Recompile the five-term concentration proof and run the kernel replay."""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib, os, re, subprocess

base = Path(__file__).resolve().parent
pin = '+' + (base / 'lean-toolchain').read_text().strip()
if pin != '+leanprover/lean4:v4.35.0':
    raise ValueError(pin)
math = Path(os.environ['MATHLIB_DIR']).resolve(strict=True)
revision = subprocess.check_output(['git', '-C', str(math), 'rev-parse', 'HEAD'], text=True).strip()
if revision != '56a005855ea17e0b0958f73ec801ae140b0a1679':
    raise ValueError('Mathlib revision '+revision)
paths = [math/'.lake/build/lib/lean']
paths += [p/'.lake/build/lib/lean' for p in sorted((math/'.lake/packages').iterdir())
          if (p/'.lake/build/lib/lean').is_dir()]
prior = 'Extremal Packing Five Outer FiveTransfer Inner Bound FiveAsymptotic FiveUniform'.split()
fresh = 'Spread Fibre DigitsWide Concentrated SharpShell SharpReal'.split()
targets = {'Five.free_slice', 'FiveUniform.five_uniform', 'Spread.fibre', 'DigitsWide.outer_pop',
           'DigitsWide.inner_pop', 'DigitsWide.count_pair', 'DigitsWide.concentrated_bound',
           'SharpShell.shell', 'SharpReal.to_real', 'SharpReal.five_bound_real',
           'SharpReal.five_asymptotic'}
allowed = {'Classical.choice', 'propext', 'Quot.sound'}

def run(args):
    result = subprocess.run(args, cwd=work, env=env, stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT, encoding='utf8', errors='replace')
    if result.stdout:
        print(result.stdout.rstrip(), flush=True)
    result.check_returncode()
    return result.stdout

with TemporaryDirectory(dir=base) as tmp:
    work = Path(tmp)
    env = dict(os.environ, TMP=tmp, TEMP=tmp, LEAN_PATH=tmp,
               LEAN_NUM_THREADS=os.environ.get('LEAN_NUM_THREADS', '2'))
    version = run(['lean',pin,'--version'])
    if 'version 4.35.0' not in version:
        raise ValueError(version)
    print('Mathlib',revision,flush=True)
    reports = set()
    for name in prior+fresh:
        folder = base
        if name in prior and not (base/(name+'.lean')).exists():
            folder = base.parent / ('five_uniform' if name == 'FiveUniform' else 'scale_stability')
        src = (folder/(name+'.lean')).read_bytes()
        print(name,hashlib.sha256(src).hexdigest(),flush=True)
        (work/(name+'.lean')).write_bytes(src)
        if name in fresh:
            env['LEAN_PATH'] = os.pathsep.join(map(str, [work]+paths))
        out = run(['lean',pin,'-DwarningAsError=true','-o',name+'.olean',name+'.lean'])
        for fact, raw in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",out):
            if set(raw.split(', ')) - allowed:
                raise RuntimeError(fact+' depends on '+raw)
            reports.add(fact)
        reports.update(re.findall(r"'([^']+)' does not depend on any axioms",out))
    if targets - reports:
        raise RuntimeError('missing dependency reports '+str(targets-reports))
    # Release each imported environment before replaying the next module.
    # The nine inherited modules import only Std or one another.
    for name in prior + fresh:
        env['LEAN_PATH'] = tmp if name in prior else os.pathsep.join(map(str, [work]+paths))
        print('Kernel',name,flush=True)
        run(['leanchecker',pin,'--verbose',name])
    print('PASS',len(prior+fresh),'modules,',len(reports),'dependency reports, leanchecker exit 0',flush=True)
