"""Exact complement triple counts over all maximum 3-AP-free subsets of [N]."""

import argparse
import csv
import io
from pathlib import Path


def triples(n):
    return [(a, a + d, a + 2 * d) for d in range(1, (n + 1) // 2)
            for a in range(n - 2 * d)]


def census(n, earlier):
    edges = triples(n)
    edge_masks = [sum(1 << v for v in edge) for edge in edges]
    degree = [0] * n
    codegree = [[0] * n for _ in range(n)]
    # Adding x with all earlier choices < x only bans future endpoints.
    future = [[0] * n for _ in range(n)]
    for a, b, c in edges:
        for v in (a, b, c):
            degree[v] += 1
        for u, v in ((a, b), (a, c), (b, c)):
            codegree[u][v] += 1
        future[a][b] |= 1 << c

    records = []
    best = earlier[n-1]  # A maximizer in [n-1] remains valid in [n].

    def visit(chosen, available, removed):
        nonlocal best
        size = len(chosen)
        if size > best:
            best = size
            records.clear()
        if size == best:
            records.append((chosen, len(edges) - removed))
        while available:
            point = (available & -available).bit_length() - 1
            if size + min(available.bit_count(), earlier[n-point] if point else n) < best:
                break
            available ^= 1 << point
            blocked = 0
            shared = 0
            for a in chosen:
                blocked |= future[a][point]
                shared += codegree[a][point]
            visit(chosen + (point,), available & ~blocked, removed + degree[point] - shared)

    visit((), (1 << n) - 1, 0)
    for points, value in records:
        mask = sum(1 << a for a in points)
        assert not any(mask & edge == edge for edge in edge_masks)
        assert value == sum(mask & edge == 0 for edge in edge_masks)
    if n <= 15:
        oracle = []
        for mask in range(1 << n):
            if all(mask & edge != edge for edge in edge_masks):
                oracle.append((mask.bit_count(), sum(mask & edge == 0 for edge in edge_masks)))
        assert best == max(size for size, _ in oracle)
        assert sorted(v for _, v in records) == sorted(v for size, v in oracle if size == best)
    low = min(v for _, v in records)
    high = max(v for _, v in records)
    def witness(target):
        return ' '.join(str(a + 1) for a in next(p for p, v in records if v == target))
    return [n, best, len(records), low, high, witness(low), witness(high)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verify', action='store_true')
    args = parser.parse_args()
    out = io.StringIO(newline='')
    writer = csv.writer(out, delimiter='\t', lineterminator='\n')
    writer.writerow(('N', 'r3', 'maximizers', 'min_complement_triples',
                     'max_complement_triples', 'min_witness', 'max_witness'))
    earlier = [0]
    for n in range(1, 41):
        row = census(n, earlier)
        earlier.append(row[1])
        writer.writerow(row)
    data = out.getvalue()
    if args.verify:
        assert data == Path(__file__).with_name('census.tsv').read_text(encoding='utf-8')
        print('Checked all maximizers through N=40 and direct subset oracle through N=15.')
    else:
        print(data, end='')


if __name__ == '__main__':
    main()
