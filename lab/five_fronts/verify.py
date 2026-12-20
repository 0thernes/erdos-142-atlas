"""Validate the exact release file set, archived evidence and executable controls."""
from pathlib import Path
from hashlib import sha256
import argparse
import os
import re
import runpy
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
replay = runpy.run_path(str(ROOT / 'replay.py'))
require = replay['require']
digest = lambda p: sha256(p.read_bytes()).hexdigest()

def manifest(folder):
    actual = set()
    for p in folder.rglob('*'):
        rel = p.relative_to(folder).as_posix()
        require(not p.is_symlink(), 'Unexpected symlink '+rel)
        if p.is_file() and rel != 'CHECKSUMS.sha256' and '__pycache__' not in p.parts:
            actual.add(rel)
    expected = set()
    for line in (folder/'CHECKSUMS.sha256').read_text(encoding='utf8').splitlines():
        m = re.fullmatch(r'([a-f0-9]{64})  (.+)',line)
        require(m is not None,'Malformed manifest entry')
        h,rel = m.groups()
        require(rel in actual and rel not in expected, 'Unknown, missing or duplicate file '+rel)
        require(digest(folder/rel)==h, 'Hash mismatch '+rel)
        expected.add(rel)
    require(actual==expected, 'Unexpected files '+str(sorted(actual-expected)))
    require(bool(expected), 'Empty manifest')
    return len(expected)

def receipts():
    for name, order in replay['STUDIES'].items():
        folder = ROOT/name
        expected = {Path(*mod.split('.')).with_suffix('.lean').as_posix() for mod in order.split()}
        actual = {p.relative_to(folder).as_posix() for p in folder.rglob('*.lean')}
        require(actual == expected, 'Lean coverage mismatch '+name)
        pin = (folder/'lean-toolchain').read_text().strip()
        require('+'+pin == replay['PIN'], 'Toolchain mismatch')
        files = {'transfer':['compile.txt'], 'matching':['replay.log','ceiling.log']}.get(name,['proof-receipt.txt'])
        output = '\n'.join((folder/file).read_text(encoding='utf8') for file in files)
        targets = set(replay['TARGETS'][name].split())
        found = replay['dependency_reports'](output)
        require(not targets-found, 'Missing dependency reports '+repr(targets-found))
        if name in ('concentration','digits'):
            for module in order.split():
                h=digest(folder/(module+'.lean'))
                require(module+' '+h+' olean ' in output,'Stale elaboration hash '+module)
                require('PASS '+module in output.splitlines(), 'Missing receipt '+module)
                replay['check_kernel'](module,output)
        if name=='transfer':
            for rel in sorted(expected):
                norm=sha256((folder/rel).read_bytes().replace(b'\r\n',b'\n')).hexdigest()
                require(norm in output,'Stale transfer digest '+rel)
        print('Recorded', name, len(expected), 'modules and', len(found), 'dependency reports')

def negative_controls():
    def reject(fn,*args):
        try:
            fn(*args)
        except ValueError:
            return
        raise RuntimeError('Negative control accepted '+fn.__name__)
    reject(replay['dependency_reports'], "'Example' depends on axioms: [Classical.choice, custom]")
    reject(replay['dependency_reports'], "'Example' depends on axioms: [sorryAx]")
    reject(replay['check_kernel'],'Sharp','replaying SharpBound\n')
    reject(replay['check_kernel'],'Sharp','')
    with tempfile.TemporaryDirectory() as temp:
        root=Path(temp)
        src=root/'sample'
        src.write_bytes(b'checked')
        good=digest(src)+'  sample\n'
        index=root/'CHECKSUMS.sha256'
        index.write_text(good)
        require(manifest(root)==1,'Valid fixture rejected')
        index.write_text(good*2)
        reject(manifest,root)
        index.write_text(good)
        src.write_bytes(b'changed')
        reject(manifest,root)
        src.write_bytes(b'checked')
        (root/'extra').write_bytes(b'extra')
        reject(manifest,root)
        src.unlink()
        reject(manifest,root)
    print('PASS 8 negative controls')

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--v3',type=Path,help='Git checkout of the corrected signed-memory witness')
    args=parser.parse_args()
    print('PASS',manifest(ROOT),'hashed files')
    receipts()
    negative_controls()
    def run(script,*args):
        subprocess.run([sys.executable,'-B','-I',str(script),*map(str,args)],check=True)
    run(ROOT/'digits/cells.py')
    run(ROOT/'matching/verify.py')
    if args.v3:
        path = args.v3.resolve(strict=True)
        run(ROOT/'transfer/check_margins.py',path)
        run(path/'verify_independent.py','--witness',path/'witness_n73728.json',
            '--expected-sha256','273f0c2e220721a35fcfe86e580237ee57ccaa78a8995b7ab9031c005ad12fdc','--controls')
    else:
        print('SKIP live v3 verifier and margins. Supply --v3 to run both.')
    print('PASS recorded evidence and selected arithmetic checks. Use replay.py to build Lean.')

if __name__ == '__main__':
    main()
