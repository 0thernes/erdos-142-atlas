"""Reconstruct the H5 SAT inputs from plane blockers, independently of the solver.

Usage: python -B audit_h5.py [path to lab/h5_five]
No solver, network, imported project code, third-party module or proof stream required.
This checks coverage and retained receipt prefixes. It does not check UNSAT.
"""
import argparse
import csv
import gzip
import hashlib
from itertools import combinations, product
import json
from pathlib import Path
import re


MODES = {
    'p9_18': ((3, 9), (2, 9), (4, 18)),
    'p10_17': ((3, 9), (2, 10), (4, 17)),
    'p11_16': ((3, 9), (2, 11), (4, 16)),
    'two9_a': ((2, 10), (3, 10), (4, 16)),
    'two9_b': ((2, 10), (4, 10), (3, 16)),
}
R = range(5)
P = range(25)


def require(ok, why):
    if not ok:
        raise ValueError(why)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def point(x, y):
    return x % 5 + 5 * (y % 5)


LINES = [tuple(point(x, m*x+b) for x in R) for m in R for b in R]
LINES += [tuple(point(x, y) for y in R) for x in R]
LINE_MASKS = [sum(1 << v for v in row) for row in LINES]


def pairs():
    # Generate all nine-point sets by choosing their x coordinates in each
    # horizontal row. Nonempty rows eliminate all missing-horizontal-line cases.
    groups = {n: [sum(1 << j for j in row) for row in combinations(R, n)]
              for n in range(1, 6)}
    masks = set()
    examined = 0
    for sizes in product(range(1, 6), repeat=5):
        if sum(sizes) != 9:
            continue
        for a, b, c, d, e in product(*(groups[n] for n in sizes)):
            examined += 1
            m = a | (b << 5) | (c << 10) | (d << 15) | (e << 20)
            if all(m & l for l in LINE_MASKS[5:]):
                masks.add(m)
    require(len(masks) == 28375, 'plane blocker count')
    maps = [[1 << point(i % 5 + x, i // 5 + y) for i in P] for x, y in product(R, repeat=2)]
    nor = {}
    for m in sorted(masks):
        if m in nor:
            continue
        pts = [i for i in P if m >> i & 1]
        orbit = {sum(t[i] for i in pts) for t in maps}
        require(len(orbit) == 25 and orbit <= masks and m == min(orbit), 'translations')
        nor.update(dict.fromkeys(orbit, m))
    reps = sorted(set(nor.values()))
    require(len(reps) == 1135, 'translation classes')
    gl = [[1 << point(x*(i % 5) + y*(i // 5), z*(i % 5) + t*(i // 5)) for i in P]
          for x, y, z, t in product(R, repeat=4) if (x*t-y*z) % 5]
    require(len(gl) == 480, 'linear group')
    supports = {m: tuple(i for i in P if m >> i & 1) for m in reps}
    def image(g, m):
        return nor[sum(g[i] for i in supports[m])]
    def classes(group):
        unseen = set(reps)
        for x in reps:
            if x in unseen:
                orbit = {image(g, x) for g in group}
                require(orbit <= unseen and min(orbit) == x, 'orbit intersection')
                unseen -= orbit
                yield x, len(orbit)
        require(not unseen, 'uncovered mask')
    result = []
    mass = 0
    counts = {}
    for a, sa in classes(gl):
        stabilizer = [g for g in gl if image(g, a) == a]
        require(len(stabilizer) * sa == 480, 'orbit stabilizer')
        counts[a] = 0
        for b, sb in classes(stabilizer):
            mass += sa * sb
            result.append((a, b))
            counts[a] += 1
    require(mass == len(reps)**2 and len(result) == 2759, 'orbit mass')
    return result, dict(row_candidates=examined, blockers=len(masks), masks=len(reps),
                        ordered_pair_mass=mass, pair_classes=len(result), per_rep=counts)


def row(*args):
    return (' '.join(map(str, args)) + ' 0\n').encode('ascii')


def counter(z, cap, base, sign=1):
    # Inputs are the 25 positions of one plane, or their negations for holes.
    def x(i):
        return sign * ((z-2)*25 + i)
    def y(i, j):
        return base + (i-1)*cap + j-1
    cs = [row(-x(1), y(1, 1))]
    cs.extend(row(-y(1, j)) for j in range(2, cap+1))
    for i in range(2, 25):
        cs += [row(-x(i), y(i, 1)), row(-y(i-1, 1), y(i, 1))]
        for j in range(2, cap+1):
            cs += [row(-x(i), -y(i-1, j-1), y(i, j)), row(-y(i-1, j), y(i, j))]
        cs.append(row(-x(i), -y(i-1, cap)))
    cs.append(row(-x(25), -y(24, cap)))
    return cs, base + cap*25


def template(steps):
    require(sum(k for z, k in steps) == 36, 'plane sizes')
    cs = []
    offset = 76
    high = steps[-1][0]
    for z, cap in steps:
        lines, offset = counter(z, cap, offset)
        cs.extend(lines)
    lines, offset = counter(high, 9, offset, -1)
    cs.extend(lines)
    for line in LINES:
        for skip in line:
            cs.append(row(*((high-2)*25+i+1 for i in line if i != skip)))
    return offset-1, len(cs), b''.join(cs)


def cross_rows():
    # Interpolate from the first two slices, ordered by base and displacement.
    tr = []
    for i, j in product(P, repeat=2):
        dx = j % 5 - i % 5
        dy = j // 5 - i // 5
        pts = [point((1-z)*(i % 5)+z*(j % 5), (1-z)*(i // 5)+z*(j // 5)) for z in range(2,5)]
        tr.append((i, point(dx, dy), j, row(1+pts[0], 26+pts[1], 51+pts[2])))
    return sorted(tr)


def audit(directory, lean_pairs=None, controls=False, *, cnf_digests=None):
    pairs_list, report = pairs()
    lean = (directory/'OrbitCover5Data.lean').read_text('utf8')
    lean_reps = re.search(r'def reps6 : List Nat := \[([0-9, ]+)\]', lean)
    require(lean_reps and list(map(int, lean_reps[1].split(','))) == list(report['per_rep']),
            'Lean representative order')
    packed = (directory/'ag35_lrat_13795.tsv.gz').read_bytes()
    raw = gzip.decompress(packed)
    summary = (directory/'LRAT_CERTIFICATES_70.txt').read_text('utf8')
    require('gz_sha256='+sha(packed) in summary and 'tsv_sha256='+sha(raw) in summary, 'table hash')
    lines = raw.decode('ascii').splitlines()
    report.update(table_sha256=sha(raw), gzip_sha256=sha(packed))
    ordered = ''.join(f'{a} {b}\n' for a,b in pairs_list).encode('ascii')
    fingerprint = f'pairs_count={len(pairs_list)} pairs_sha256={sha(ordered)}'
    require(lines[0] == '# ' + fingerprint and fingerprint in summary, 'pair digest')
    if lean_pairs is not None:
        require(lean_pairs.read_text('ascii').encode('ascii') == ordered, 'Lean pair order')
    report.update(pairs_sha256=sha(ordered), lean_export_checked=lean_pairs is not None)
    items = list(csv.DictReader(lines[1:], delimiter='\t'))

    def index(entries):
        records = {}
        for item in entries:
            key = item['mode'], int(item['pair_idx'])
            require(key not in records, ('duplicate', key))
            require(item['status'] == 'OK', ('failed record', key))
            require(re.fullmatch('[0-9a-f]{16}', item['lrat_sha16']), ('LRAT prefix format', key))
            require(int(item['rup']) > 0 and int(item['rat']) == 0 and int(item['lrat_bytes']) > 0,
                    ('counter mismatch', key))
            records[key] = item
        require(set(records) == set(product(MODES, range(len(pairs_list)))), 'receipt coverage')
        return records

    def match(rec, count, full):
        require(int(rec['orig']) == count, 'clause count')
        require(full[:16] == rec['cnf_sha16'], 'CNF prefix')

    records = index(items)
    tested = []

    def reject(label, reason, fn):
        try:
            fn()
        except ValueError as exc:
            if exc.args != (reason,):
                raise ValueError('unexpected rejection for ' + label) from exc
            tested.append(label)
        else:
            raise ValueError('negative control accepted: ' + label)

    if controls:
        first = items[0]
        key = first['mode'], int(first['pair_idx'])
        reject('duplicate', ('duplicate', key), lambda: index([first, *items]))
        reject('missing placement', 'receipt coverage',
               lambda: index([r for r in items if r['mode'] != 'two9_b']))
        # Change just one field in a complete table. A partial table would also
        # fail coverage if the intended validator were accidentally removed.
        reject('invalid proof digest', ('LRAT prefix format', key),
               lambda: index([dict(first, lrat_sha16='bad'), *items[1:]]))
        reject('failed record', ('failed record', key),
               lambda: index([dict(first, status='FAIL'), *items[1:]]))
    planar = b''.join(row(*(i+base for i in line)) for base in (1,26,51) for line in LINES)
    fragments = {mode: template(rules) for mode, rules in MODES.items()}
    trans = cross_rows()
    commit = hashlib.sha256()
    sums = {m: [0]*4 for m in MODES}
    for ix, (a,b) in enumerate(pairs_list):
        remaining = [r for i, v, j, r in trans if not (a >> i & 1 or b >> j & 1)]
        require(len(remaining) == 256, 'unblocked transversals')
        mid = b''.join(remaining)
        for mode, (nv, nc, suffix) in fragments.items():
            rec = records.pop((mode, ix))
            count = 90 + len(remaining) + nc
            require((nv, count) == (1200, 2707), ('DIMACS shape', mode, ix))
            header = f'p cnf {nv} {count}\n'.encode()
            full = sha(header + planar + mid + suffix)
            match(rec, count, full)
            if cnf_digests is not None:
                cnf_digests[mode, ix] = full
            if controls and ix == 0 and mode == 'p9_18':
                reject('wrong original count', 'clause count',
                       lambda: match(dict(rec, orig=str(count + 1)), count, full))
                reject('swapped inputs', 'CNF prefix', lambda: match(records[mode, 1], count, full))
                # Flip one literal without changing the DIMACS shape or terminators.
                literal, rest = suffix.split(b' ', 1)
                wrong = sha(header + planar + mid + str(-int(literal)).encode() + b' ' + rest)
                reject('corrupted clause', 'CNF prefix', lambda: match(rec, count, wrong))
            commit.update(f'{mode}\t{ix}\t{a}\t{b}\t{full}\n'.encode())
            for j, k in enumerate(('lrat_bytes','rup','rat','del')):
                sums[mode][j] += int(rec[k])
    require(not records, 'unexpected receipts')
    total = [sum(col) for col in zip(*sums.values())]
    require(total == [288633035451, 1767981030, 0, 1672036501], 'reported proof accounting')
    report.update(cnf_prefix_matches=len(items), cnf_index_sha256=commit.hexdigest(),
                  negative_controls_rejected=tested,
                  by_mode=dict(zip(MODES, [dict(zip(('bytes','rup','rat','del'), v))
                                          for v in sums.values()])),
                  recorded_lrat_bytes=total[0], recorded_rup=total[1], recorded_rat=total[2],
                  recorded_deletions=total[3], proof_streams_rechecked=0)
    return report


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', nargs='?', type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument('--lean-pairs', type=Path, help='stdout of lean --run ExportPairs.lean')
    parser.add_argument('--controls', action='store_true', help='run seven negative controls')
    args = parser.parse_args()
    print(json.dumps(audit(args.directory, args.lean_pairs, args.controls), indent=2))
