# SPDX-License-Identifier: Apache-2.0
"""Check the exact-size transfer in a clean build, with no network or package updates.

Use Python >= 3.9. Supply --lean and --packages or run inside a Lean 4.35.0
Mathlib environment with lean on PATH and LEAN_PATH already set.
"""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
MODULES = ('Kernel', 'Shift', 'Weights', 'Gram', 'Homogeneous', 'Transfer',
           'BlockBound', 'Budget', 'FourierBound')
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def run(cmd, cwd, env):
    done = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, encoding='utf-8')
    if done.returncode:
        raise SystemExit(done.stdout or f'{cmd[0]} exited {done.returncode}')
    return done.stdout


def check_report(source, report):
    expected = len(re.findall(r'^#print axioms ', source, re.MULTILINE))
    lines = report.splitlines()
    if not expected or len(lines) != expected:
        raise SystemExit(f'Expected {expected} axiom reports, received\n{report}')
    for line in lines:
        m = re.fullmatch(r"'[^']+' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])", line)
        if m is None or (m[1] and not set(m[1].split(', ')) <= ALLOWED):
            raise SystemExit(f'Unexpected Lean output or dependency: {line}')


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--lean', default='lean', help='Lean 4.35.0 executable')
    ap.add_argument('--packages', type=Path, help='Built Lake packages directory including Mathlib')
    ap.add_argument('--python-only', action='store_true', help='Only run the finite regression suite')
    ap.add_argument('--record', action='store_true', help='Replace receipts after successful execution')
    args = ap.parse_args()
    reports = {}
    with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
        work = Path(tmp)
        env = dict(os.environ, TEMP=tmp, TMP=tmp, TMPDIR=tmp, PYTHONIOENCODING='utf-8')
        shutil.copyfile(ROOT / 'stress.py', work / 'stress.py')
        reports['stress.txt'] = run([sys.executable, '-B', '-I', 'stress.py'], tmp, env)
        print(reports['stress.txt'], end='', flush=True)
        if not args.python_only:
            executable = shutil.which(args.lean)
            if not executable:
                raise SystemExit('Lean 4.35.0 executable not found')
            lean = str(Path(executable).absolute())
            libs = [env.get('LEAN_PATH', '')]
            if args.packages:
                libs = sorted(str(p.resolve()) for p in args.packages.glob('*/.lake/build/lib/lean'))
            env['LEAN_PATH'] = os.pathsep.join([tmp] + [p for p in libs if p])
            version = run([lean, '--version'], tmp, env)
            if not re.search(r'version 4\.35\.0[,)]', version):
                raise SystemExit(f'Expected Lean 4.35.0, got {version}')
            reports['axioms.txt'] = ''
            for name in MODULES:
                source = ROOT / (name + '.lean')
                shutil.copyfile(source, work / source.name)
                output = run([lean, '-j1', '-DwarningAsError=true', '-o', name + '.olean',
                              source.name], tmp, env)
                check_report(source.read_text(encoding='utf-8'), output)
                reports['axioms.txt'] += output
                print(output, end='', flush=True)
    for file, data in reports.items():
        if args.record:
            (ROOT / file).write_bytes(data.encode('utf-8'))
        elif data != (ROOT / file).read_text(encoding='utf-8'):
            raise SystemExit(f'Replay output differs from {file}')
    print('Recorded' if args.record else 'Matched', ', '.join(reports))


if __name__ == '__main__':
    main()
