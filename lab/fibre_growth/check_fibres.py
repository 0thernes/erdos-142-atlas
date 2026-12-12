# SPDX-License-Identifier: Apache-2.0
"""Construct marked cubes and peel them using the actual midpoint triples."""
from itertools import combinations, product
from json import dumps
from random import Random


def require(value, msg):
    if not value:
        raise ValueError(msg)


def test(p, a, b, limit, samples=0):
    d = a + b
    V = list(product(range(p), repeat=d))
    lookup = {v: i for i, v in enumerate(V)}
    scale = p ** b
    inv = pow(2, -1, p)

    def tab(f):
        return [[lookup[tuple(f(x, y) % p for x, y in zip(s, t))]
                 for t in V] for s in V]

    sub = tab(lambda x, y: x - y)
    mid = tab(lambda x, y: (x + y) * inv)
    ref = tab(lambda x, y: 2 * x - y)
    rng = Random(142)
    group = range(len(V))

    def peel(S, cube=False):
        live = set(S)
        edges = {y: set() for y in live}
        for x, z in combinations(S, 2):
            if cube:
                y = (mid[x[0]][z[0]], mid[x[1]][z[1]], mid[x[2]][z[2]])
            else:
                y = mid[x][z]
            if y in live:
                edges[y].add((x, z))
        initial = sum(map(len, edges.values()))
        order = []
        while live:
            ready = {y for y in live if not any(x in live and z in live for x, z in edges[y])}
            if not ready:
                break
            live -= ready
            order.extend(sorted(ready))
        return order, initial

    require(not peel(group)[0], "the full group cannot be reducible")
    n = passed = with_ap = biggest = 0
    for k in range(limit + 1):
        cases = combinations(group, k)
        if samples and k > 2:
            cases = sorted({tuple(sorted(rng.sample(group, k))) for _ in range(samples)})
        for S in cases:
            n += 1
            order, count = peel(S)
            if len(order) != k:
                continue
            passed += 1
            with_ap += bool(count)
            D = {sub[x][order[0]] for x in S}
            u = min(set(group) - D)
            P = {(x, y if x else sub[y][u]) for x, y in product(D, repeat=2)}
            Q = {(sub[x][u] if y else x, y) for x, y in product(D, repeat=2)}
            t = min(set(range(p ** a)) - {x // scale for x in S})
            B = set()
            for x in S:
                h = x // scale
                other = ref[t * scale][x] // scale
                require(h != other, "reflection fixed point")
                B.update((x, y, z) for y, z in (P if h < other else Q))
            W = {(lookup[V[t * scale][:a] + suffix], 0, 0)
                 for suffix in product(range(2), repeat=b)}
            require(not B & W and len(B | W) == k ** 3 + 2 ** b, "wrong size")
            require(len(peel(B | W, True)[0]) == k ** 3 + 2 ** b, "unpeelable output")
            biggest = max(biggest, len(B | W))
    return dict(modulus=p, head=a, tail=b, max_input=limit, sampled=bool(samples),
                tested=n, reducible=passed, with_progression=with_ap, largest_output=biggest)


if __name__ == "__main__":
    records = [test(3, 1, 1, 2), test(5, 1, 1, 4), test(3, 2, 1, 8, 40),
               test(3, 1, 2, 2)]
    for r in records:
        print(dumps(r, separators=(",", ":")))
    print(dumps({k: sum(r[k] for r in records) for k in
                 ("tested", "reducible", "with_progression")}, separators=(",", ":")))
