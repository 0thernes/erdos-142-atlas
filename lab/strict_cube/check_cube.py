# SPDX-License-Identifier: Apache-2.0
"""Exhaust the indicated finite groups and independently peel each produced cube.

Run python -B check_cube.py. The output is deterministic. Each input subset
uses one removable point and one missing point. No reduction order on the
constructed cube is taken from the proof. Python 3.10+, standard library.
"""
from itertools import combinations, product
from heapq import heapify, heappop, heappush
from array import array
from json import dumps


def check(condition, label):
    if not condition:
        raise RuntimeError(label)


def peel(points, mid):
    """Return a maximal removal order and number of initial midpoint pairs."""
    active = set(points)
    counts = dict.fromkeys(points, 0)
    for x, z in combinations(points, 2):
        y = mid[x][z]
        if y in counts:
            counts[y] += 1
    initial = sum(counts.values())
    ready = [x for x in active if counts[x] == 0]
    heapify(ready)
    order = []
    while ready:
        x = heappop(ready)
        active.remove(x)
        order.append(x)
        row = mid[x]
        for z in active:
            y = row[z]
            if y in active:
                counts[y] -= 1
                if counts[y] == 0:
                    heappush(ready, y)
    return order, initial


def verify(modulus, dim):
    # Vector indices are lexicographic in (Z/modulus Z)^dim.
    vectors = list(product(range(modulus), repeat=dim))
    n = len(vectors)
    G = list(range(n))
    idx = {v: k for k, v in enumerate(vectors)}
    half = pow(2, -1, modulus)

    def table(f):
        return [[idx[tuple(f(x, y) % modulus for x, y in zip(u, v))]
                 for v in vectors] for u in vectors]

    add = table(lambda x, y: x + y)
    sub = table(lambda x, y: x - y)
    mid = table(lambda x, y: (x + y) * half)
    triples = list(product(G, repeat=3))

    def encode(x, y, z):
        return n * (n * x + y) + z

    # All cube midpoints, one packed integer per pair. No triple enumeration.
    cube_mid = [array('H', (encode(mid[x][a], mid[y][b], mid[z][c])
                           for a, b, c in triples)) for x, y, z in triples]
    check(peel(G, mid)[0] == [], "full group must fail to peel")
    check(peel([encode(x, 0, 0) for x in G], cube_mid)[0] == [],
          "embedded full subgroup must fail to peel")
    sizes = [0] * (n + 1)
    with_progression = 0
    max_cube = 0
    for size in range(1, n + 1):
        for source in combinations(G, size):
            order, pairs = peel(source, mid)
            if len(order) != size:
                continue
            sizes[size] += 1
            with_progression += int(pairs > 0)
            root = order[0]
            D = {sub[x][root] for x in source}
            t = min(set(G) - D)
            P = {(b, sub[a][t] if b == 0 else a) for b, a in product(D, repeat=2)}
            Q = {(sub[a][t] if b != 0 else a, b) for b, a in product(D, repeat=2)}
            check(len(P) == len(Q) == size ** 2, "square size")
            check(not (P & {(sub[0][x], sub[0][y]) for x, y in Q}), "opposite pair")
            B = set()
            for x in D:
                reflection = sub[add[t][t]][x]
                check(reflection != x, "unexpected reflection fixed point")
                fiber = P if x < reflection else Q
                B.update(encode(x, u, v) for u, v in fiber)
            marker = encode(t, 0, 0)
            check(marker not in B, "marker collision")
            check(all(cube_mid[x][z] != marker for x, z in combinations(B, 2)),
                  "marker not removable")
            B.add(marker)
            check(len(B) == size ** 3 + 1, "cube size")
            check(len(peel(B, cube_mid)[0]) == len(B), "cube did not peel")
            max_cube = max(max_cube, len(B))
    if (modulus, dim) == (5, 1):
        order, pairs = peel([0, 1, 2], mid)
        check(pairs > 0 and len(order) == 3, "progression-containing positive control")
    return dict(group=f"(Z/{modulus}Z)^{dim}", subsets=2**n - 1,
                reducible=sum(sizes), by_size_from_1=sizes[1:],
                with_progression=with_progression, largest_cube=max_cube,
                irreducible_controls=2)


def main():
    records = [verify(m, 1) for m in (3, 5, 7, 9, 11)] + [verify(3, 2)]
    for record in records:
        print(dumps(record, separators=(",", ":")))
    print(dumps({k: sum(r[k] for r in records) for k in
                 ("subsets", "reducible", "with_progression", "irreducible_controls")},
                separators=(",", ":")))


if __name__ == "__main__":
    main()
