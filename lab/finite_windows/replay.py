# SPDX-License-Identifier: Apache-2.0
"""Rebuild the finite saturation argument from its sources and replay the kernel."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
MODS = [HERE.parent / 'period_transfer' / 'PeriodTransfer.lean',
        HERE.parent / 'fibre_growth' / 'Exact.lean',
        HERE / 'Density.lean', HERE / 'Run.lean', HERE / 'Finite.lean']


def replay():
    env = dict(os.environ, ELAN_TOOLCHAIN='leanprover/lean4:v4.35.0')
    with tempfile.TemporaryDirectory(dir=HERE) as tmp:
        env.update(LEAN_PATH=tmp, TMP=tmp, TEMP=tmp, TMPDIR=tmp)

        def run(*cmd):
            proc = subprocess.run(cmd, env=env, cwd=tmp, capture_output=True,
                                  encoding='utf-8', errors='replace')
            if proc.returncode:
                raise SystemExit(proc.stdout + proc.stderr)
            return (proc.stdout + proc.stderr).strip()

        lean = Path(run('elan', 'which', 'lean'))
        checker = lean.with_name('leanchecker' + lean.suffix)
        print(run(lean, '--version'), flush=True)
        for src in MODS:
            shutil.copyfile(src, Path(tmp) / src.name)
            raw = src.read_text(encoding='utf-8')
            if re.search(r'\b(?:axiom|sorry|admit|unsafe|native_decide)\b', raw):
                raise SystemExit('Unexpected declaration or proof escape in ' + src.name)
            expected = re.findall(r'^#print axioms (\S+)', raw, re.MULTILINE)
            out = run(lean, '-j1', '-DwarningAsError=true', '-o', src.stem+'.olean', src.name)
            seen = []
            for line in out.splitlines():
                match = re.fullmatch(r"'PeriodTransfer\.(\w+)' depends on axioms: \[(.*?)\]", line)
                if not match or not set(match[2].split(', ')) <= {'propext', 'Quot.sound'}:
                    raise SystemExit('Unexpected axiom report ' + line)
                seen.append(match[1])
            if not seen or expected != seen:
                raise SystemExit('Missing report in ' + src.name)
            print(out, flush=True)
            run(checker, src.stem)
            print('leanchecker passed', src.stem, flush=True)


if __name__ == '__main__':
    sys.stdout.reconfigure(encoding='utf-8')
    replay()
