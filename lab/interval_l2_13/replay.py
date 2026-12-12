"""Replay all exact angle 13 checks without NumPy or a solver."""
from fractions import Fraction
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import check_upper
import crosscheck
import evaluate17
import verify
import verify_affine_seventh
import verify_faces
import verify_perturbation


HERE = Path(__file__).resolve().parent


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def reject(check, path, label):
    try:
        check(path)
    except ValueError:
        print('PASS rejected', label)
        return
    raise AssertionError(f'accepted {label}')


def main():
    finite = HERE / 'cert.json'
    verify.check(finite)
    require(evaluate17.check(finite) == [1, 17, 136, 616, 1580], 'clean support counts')
    verify_faces.verify(finite, HERE / 'exposing.json')
    verify_affine_seventh.main()
    verify_perturbation.main()
    factor = HERE / 'upper59.txt'
    upper = check_upper.check(factor)
    second = crosscheck.verify(factor)
    expected = json.loads((HERE / 'upper.json').read_text(encoding='ascii'))
    require(second == expected, 'upper coefficient totals')
    require(second['n'] == 59 and second['rank'] == 162, 'factor dimensions')
    require(upper == Fraction(second['refined']) < Fraction(27624251, 10**8),
            'refined bound')
    print('PASS exact upper certificates agree')
    with TemporaryDirectory(dir=HERE) as folder:
        scratch = Path(folder)
        bad = scratch / 'corrupt.json'
        data = json.loads(finite.read_text(encoding='ascii'))
        data['D'] += 1
        bad.write_text(json.dumps(data), encoding='ascii')
        reject(verify.check, bad, 'changed finite scale')
        reject(evaluate17.check, bad, 'changed scale by evaluation')
        data['D'] -= 1
        data['Q'][0][1] += 1
        bad.write_text(json.dumps(data), encoding='ascii')
        reject(verify.check, bad, 'asymmetric dual')
        bad.write_text('{}', encoding='ascii')
        reject(lambda path: verify_faces.verify(finite, path), bad, 'empty exposing functional')
        tiny = scratch / 'tiny.txt'
        tiny.write_text('2 1 1\n1\n-1\n-1\n1\n', encoding='ascii')
        reject(check_upper.check, tiny, 'too few sites for pair projection')
        reject(crosscheck.verify, tiny, 'too few sites in second checker')
        tiny.write_text('8 1 1\n0\n', encoding='ascii')
        reject(check_upper.check, tiny, 'truncated Gram factor')
        reject(crosscheck.verify, tiny, 'truncated factor in second checker')
    print('PASS interval L2 angle 13')


if __name__ == '__main__':
    main()
