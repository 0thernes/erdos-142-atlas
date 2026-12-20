"""Rebuild selected projects in isolated directories. No download or repository edit."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import hashlib
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
PIN = '+leanprover/lean4:v4.35.0'
MATHLIB = '56a005855ea17e0b0958f73ec801ae140b0a1679'
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
STUDIES = {
    'digits': 'Rows Transfer Blocks Cut BalanceExact LinearGrid Seed Realize SharpBound SingleWeight',
    'concentration': ('Extremal Packing Five Outer FiveTransfer Inner Bound FiveAsymptotic FiveUniform '
                      'Spread Fibre DigitsWide Concentrated SharpShell SharpReal'),
    'transfer': 'RowMemoryBehrend.Defs RowMemoryBehrend.LatticeBridge SignedHeight Transfer',
    'matching': 'Scalar Ceiling',
}
TARGETS = {
    'digits': ('Sharp.sharp_upper Sharp.sharp_attained Sharp.extremizer Sharp.gridUp Sharp.gridDown '
               'Sharp.balance Sharp.cut_eq Sharp.realize SingleWeight.localLift SingleWeight.symbolPrefix '
               'SingleWeight.digitAP SingleWeight.constantWeight SingleWeight.injective SingleWeight.symbolInj '
               'SingleWeight.improvement'),
    'concentration': ('Five.free_slice FiveUniform.five_uniform Spread.fibre DigitsWide.outer_pop '
                      'DigitsWide.inner_pop DigitsWide.count_pair DigitsWide.concentrated_bound '
                      'SharpShell.shell SharpReal.to_real SharpReal.five_bound_real SharpReal.five_asymptotic'),
    'transfer': ('SignedHeight.compact_gap SignedHeight.ordered_bound SignedHeight.compact_row_block '
                 'SignedHeight.integer_transfer'),
    'matching': ('Matching.params Matching.kernelStep Matching.bandStep Matching.balance Matching.lowBound '
                 'Matching.highBound Ceiling.loss Ceiling.gain Ceiling.obstruction'),
}

def require(condition, message):
    if not condition:
        raise ValueError(message)

def dependency_reports(output):
    found = set()
    for fact, raw in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output):
        reject = set(re.split(r',\s*', raw.strip())) - AXIOMS
        require(not reject, f'{fact} has unapproved dependencies {sorted(reject)}')
        found.add(fact)
    found.update(re.findall(r"'([^']+)' does not depend on any axioms", output))
    require('sorryAx' not in output and 'warning:' not in output and 'error:' not in output,
            'Lean emitted a diagnostic')
    return found

def check_kernel(module, output):
    require('replaying '+module in (line.strip() for line in output.splitlines()),
            'Missing kernel replay for '+module)

def libraries():
    value = os.environ.get('MATHLIB_DIR')
    require(value, 'Set MATHLIB_DIR to the built Mathlib repository')
    math = Path(value).resolve(strict=True)
    def git(*args):
        return subprocess.check_output(['git','-C',str(math),*args],text=True).strip()
    require(Path(git('rev-parse','--show-toplevel')).resolve() == math, 'Wrong Mathlib root')
    require(git('rev-parse','HEAD') == MATHLIB, 'Wrong Mathlib revision')
    require(not git('status','--porcelain','--untracked-files=no'), 'Tracked Mathlib edits')
    built = Path('.lake/build/lib/lean')
    require((math/built/'Mathlib').is_dir(), 'Missing Mathlib build')
    deps = math/'.lake/packages'
    if not deps.is_dir():
        require(math.parent.name == 'packages', 'Missing Mathlib dependency directory')
        deps = math.parent
    print('Mathlib', MATHLIB, flush=True)
    return [math/built] + [p/built for p in sorted(deps.iterdir()) if p!=math and (p/built).is_dir()]

def run_study(name):
    source = ROOT/name
    modules = STUDIES[name].split()
    expected = set(TARGETS[name].split())
    pin_file = source/'lean-toolchain'
    require('+'+pin_file.read_text().strip() == PIN, 'Wrong toolchain in '+name)
    lib = [] if name == 'digits' else libraries()
    with TemporaryDirectory(prefix='five-'+name+'-') as d:
        build = Path(d).resolve()
        env = dict(os.environ, LEAN_NUM_THREADS='1', TMP=str(build), TEMP=str(build), LEAN_PATH=str(build))
        def checked(*cmd):
            proc = subprocess.run(cmd,env=env,cwd=build,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                                  encoding='utf8',errors='replace')
            if proc.stdout.strip():
                print(proc.stdout.strip(),flush=True)
            proc.check_returncode()
            return proc.stdout
        version = checked('elan','run',PIN[1:],'lean','--version')
        require('version 4.35.0,' in version, 'Unexpected Lean compiler')
        reports = set()
        for i,module in enumerate(modules):
            rel = Path(*module.split('.')).with_suffix('.lean')
            file = source/rel
            raw = file.read_bytes()
            print(module,hashlib.sha256(raw).hexdigest(),flush=True)
            (build/rel.parent).mkdir(parents=True,exist_ok=True)
            (build/rel).write_bytes(raw)
            if name != 'concentration' or i>=9:
                env['LEAN_PATH'] = os.pathsep.join(map(str,[build]+lib))
            result = checked('elan','run',PIN[1:],'lean','-j1','-DwarningAsError=true','-o',str(rel.with_suffix('.olean')),str(rel))
            reports.update(dependency_reports(result))
            check_kernel(module,checked('elan','run',PIN[1:],'leanchecker','--verbose',module))
            print('PASS', module,flush=True)
        require(not expected-reports, 'Missing reported targets '+str(sorted(expected-reports)))
        for script in {'digits':['cells.py'],'matching':['verify.py']}.get(name,[]):
            checked(sys.executable,'-I','-B',str(source/script))
        print('PASS',name,len(modules),'modules,',len(reports),'dependency reports',flush=True)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('study',choices=[*STUDIES,'all'],nargs='?',default='all')
    args=parser.parse_args()
    for study in STUDIES if args.study=='all' else [args.study]:
        run_study(study)

if __name__=='__main__':
    main()
