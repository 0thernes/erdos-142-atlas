"""Run in a clean checkout with Python 3.10+, Lean 4.35.0 and the external grid."""
import hashlib
import os
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent


def check(*cmd):
    out = subprocess.run(cmd, cwd=root, check=True, stdout=subprocess.PIPE,
                         encoding='utf-8').stdout
    print(out.rstrip(), flush=True)
    return out


def main(witness):
    if not __debug__:
        raise RuntimeError('Run without -O')
    expected = 'e71f02c4b5ca851cae7b874908db8380e8381edb8b72bf0f473b2bff0af0d6b2'
    if hashlib.sha256(witness.read_bytes()).hexdigest() != expected:
        raise ValueError('Wrong witness SHA-256')
    print('witness', expected, flush=True)
    if (root/'SHA256SUMS').is_file():
        for line in (root/'SHA256SUMS').read_text(encoding='utf8').splitlines():
            digest, name = line.split('  ', 1)
            if hashlib.sha256((root/name).read_bytes()).hexdigest() != digest:
                raise ValueError(name)
    lean = os.environ.get('LEAN_EXE', 'lean')
    assert '4.35.0' in check(lean, '--version')
    audit = check(lean, '-DwarningAsError=true', 'Margin.lean')
    assert audit.count("'Margin142.") == 7
    for row in audit.splitlines():
        assert row.endswith(('does not depend on any axioms',
                             'depends on axioms: [propext, Quot.sound]')), row
    for name in ('curvature.py', 'nodes.py', 'spot_check.py'):
        check(sys.executable, '-B', '-X', 'utf8', name, str(witness))
    assert '2.505367111909' in check(sys.executable, '-B', 'coefficient_bounds.py')
    print('PASS')


if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit('usage: python verify.py path/to/new_witness.bin')
    main(Path(sys.argv[1]).resolve())
