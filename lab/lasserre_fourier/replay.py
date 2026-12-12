# SPDX-License-Identifier: Apache-2.0
"""Replay the finite checks and Lean modules. No package installation or network access."""
import argparse
from hashlib import sha256
from pathlib import Path
import os
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ATLAS_SHA = 'cc5d3da08b6fb2ec380e3b9ce7c5d72c39c95acd4e057f977afc8891dfb3dc5b'


def run(args, cwd=HERE, env=None):
    result = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, encoding='utf-8')
    if result.returncode:
        raise SystemExit(result.stdout or 'command failed')
    return result.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', help='Lean 4.35 executable. Omit for just the Python checks.')
    parser.add_argument('--atlas', type=Path, default=HERE.parents[1],
                        help='Atlas root containing lean/LasserreUniversalBarrier.lean')
    parser.add_argument('--packages', type=Path,
                        help='Optional directory of built Lake dependencies including Mathlib')
    opt = parser.parse_args()
    result = run([sys.executable, '-B', 'check_fourier.py'])
    if result != (HERE / 'check_fourier.txt').read_text(encoding='utf-8'):
        raise SystemExit('Exact regression transcript differs')
    print(result, end='')
    if not opt.lean:
        print('Python checks passed. Lean replay omitted.')
        return
    lean = shutil.which(opt.lean)
    if not lean or 'version 4.35.0,' not in run([lean, '--version']):
        raise SystemExit('Use the Lean 4.35.0 executable')
    source = opt.atlas / 'lean' / 'LasserreUniversalBarrier.lean'
    if sha256(source.read_bytes().replace(b'\r\n', b'\n')).hexdigest() != ATLAS_SHA:
        raise SystemExit('Check the Atlas dependency revision and line endings')
    paths = [os.environ.get('LEAN_PATH', '')]
    if opt.packages:
        paths = [str(p.resolve()) for p in opt.packages.glob('*/.lake/build/lib/lean')]
    with tempfile.TemporaryDirectory(dir=HERE) as wd:
        env = dict(os.environ, TMP=wd, TEMP=wd, TMPDIR=wd,
                   LEAN_PATH=os.pathsep.join([wd] + [p for p in paths if p]))
        shutil.copyfile(source, Path(wd) / source.name)
        run([lean, '-j1', '-o', 'LasserreUniversalBarrier.olean', source.name], wd, env)
        reports = []
        for name in ['Crossing', 'Overlap', 'Frequency', 'SliceParseval', 'Absorption']:
            src = HERE / (name + '.lean')
            shutil.copyfile(src, Path(wd) / src.name)
            report = run([lean, '-j1', src.name], wd, env)
            if 'sorryAx' in report or 'warning:' in report or 'axioms' not in report:
                raise SystemExit(report or 'Axiom report missing')
            reports.append(report)
            print(report, end='')
        if ''.join(reports) != (HERE / 'axioms.txt').read_text(encoding='utf-8'):
            raise SystemExit('Axiom transcript differs')
    print('Five Lean modules passed. The all-size theorem remains paper-only.')


if __name__ == '__main__':
    main()
