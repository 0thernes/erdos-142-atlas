"""Verify the package, regenerate the exact certificate, and optionally run Lean."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
REVISION = '56a005855ea17e0b0958f73ec801ae140b0a1679'
TOOL = 'leanprover/lean4:v4.35.0'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def require(ok, why):
    if not ok:
        raise SystemExit(why)


def content_id(raw):
    obj = b'blob ' + str(len(raw)).encode('ascii') + b'\0' + raw
    return 'swh:1:cnt:' + hashlib.sha1(obj).hexdigest()


def files():
    sums = (HERE/'SHA256SUMS').read_text(encoding='utf8').splitlines()
    seen = set()
    for row in sums:
        checksum, name = row.split('  ', 1)
        require(name == Path(name).name and name not in seen, 'Bad inventory entry')
        seen.add(name)
        raw = (HERE/name).read_bytes()
        require(checksum == hashlib.sha256(raw).hexdigest(), 'Checksum mismatch for ' + name)
    expected = {'README.md', 'PersistentGap.lean', 'PersistentGap.tex', 'PersistentGap.pdf',
                'certificate.py', 'certificate.json', 'lean-toolchain', 'replay.py',
                'axioms.txt', 'SWHIDS.txt'}
    require(seen == expected, 'Incomplete or unexpected inventory')
    require((HERE/'lean-toolchain').read_text().strip() == TOOL, 'Unexpected Lean version')
    ids = (HERE/'SWHIDS.txt').read_text(encoding='utf8').splitlines()
    require(ids == [content_id((HERE/f).read_bytes()) + '  ' + f
                    for f in sorted(seen - {'SWHIDS.txt'})], 'Content identifier mismatch')
    print('Verified', len(seen), 'SHA-256 checksums and', len(ids), 'intrinsic identifiers')


def integers():
    report = subprocess.check_output([sys.executable, '-B', str(HERE/'certificate.py')], cwd=HERE)
    data = json.loads(report)
    require(data == json.loads((HERE/'certificate.json').read_text(encoding='utf8')), 'Certificate mismatch')
    print('Verified', data['interval']['counts'], 'and', len(data['boxes']), 'digit boxes')


def check_lean(lib):
    lib = lib.resolve()
    rev = subprocess.check_output(['git','-C',str(lib),'rev-parse','HEAD'],text=True).strip()
    require(rev == REVISION, 'Use the pinned Mathlib revision ' + REVISION)
    dirty = subprocess.check_output(['git','-C',str(lib),'status','--porcelain','--untracked-files=no'])
    require(not dirty.strip(), 'Mathlib has local changes to tracked files')
    roots = [lib, *sorted((lib/'.lake/packages').iterdir())]
    paths = [str(p/'.lake/build/lib/lean') for p in roots if p.is_dir()]
    with TemporaryDirectory(dir=HERE) as temp:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(paths), LEAN_NUM_THREADS='1',
                   TMP=temp, TEMP=temp, TMPDIR=temp)
        src = Path(temp)/'PersistentGap.lean'
        shutil.copyfile(HERE/src.name, src)
        src_text = src.read_text(encoding='utf8')
        expected = re.findall(r'^#print axioms (\S+)',src_text,re.MULTILINE)
        job = subprocess.run(['lean','+'+TOOL,'-j1','-DwarningAsError=true',src.name],
                             cwd=temp, env=env, capture_output=True,encoding='utf8')
        require(job.returncode == 0, job.stdout + job.stderr)
        require(not job.stderr.strip(), job.stderr)
        got = []
        for line in job.stdout.splitlines():
            m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line)
            require(m and set(m[2].split(', ')) <= ALLOWED, 'Unexpected Lean output ' + line)
            got.append(m[1])
        require(len(got) == len(set(got)) == len(expected) == 57, 'Incomplete declaration audit')
        require(all(n == e or n.endswith('.'+e) for n,e in zip(got,expected)), 'Audit order mismatch')
        require(got[-1] == 'Splice.r_three_eq_rothNumberNat', 'Main theorem missing')
        require(job.stdout == (HERE/'axioms.txt').read_text(encoding='utf8'), 'Axiom logs differ')
        print('Lean 4.35.0 checked the standalone source with warnings as errors')
        require({'Rankin.sp35', 'Rankin.lower', 'Splice.long_infinite', 'Splice.sharp_buffer'} <= set(got), 'Missing theorem')
        print(len(got), 'audited declarations including Rankin.sp35 and Splice.sharp_buffer')


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    mode = ap.add_mutually_exclusive_group(required=True)
    mode.add_argument('--mathlib', type=Path, help='compiled Mathlib v4.35.0 Git checkout')
    mode.add_argument('--finite', action='store_true', help='checksums and integer verification only')
    args = ap.parse_args()
    files()
    integers()
    if args.mathlib is not None:
        check_lean(args.mathlib)
    else:
        print('Finite checks only. Lean was not invoked.')
