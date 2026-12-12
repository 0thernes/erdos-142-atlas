"""Replay the N=17 optimal faces after verifying the Gram certificate.

Usage: python verify_faces.py cert.json exposing.json
All operations are over integers. No third-party libraries are needed.
"""
from collections import Counter
from functools import reduce
from itertools import combinations
import json
from math import gcd
from pathlib import Path
import sys


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def null_basis(rows, n):
    """Intersect successive kernels and certify that every cut drops dimension."""
    B = [[int(i == j) for j in range(n)] for i in range(n)]
    for row in rows:
        dots = [sum(x*y for x, y in zip(v, row)) for v in B]
        check(any(dots), "dependent evaluation vectors")
        i = min((i for i, x in enumerate(dots) if x), key=lambda i: abs(dots[i]))
        c, w = dots.pop(i), B.pop(i)
        for j, d in enumerate(dots):
            if d:
                v = [c*x-d*y for x, y in zip(B[j], w)]
                g = reduce(gcd, v)
                B[j] = [x//g for x in v]
    return B


def rank(rows):
    """Exact sparse row elimination. Pivot on a short column to limit fill."""
    cols = {}
    for i, row in enumerate(rows):
        for j in row:
            cols.setdefault(j, set()).add(i)
    total = 0
    while cols:
        j = min(cols, key=lambda k: len(cols[k]))
        i = min(cols[j], key=lambda k: (len(rows[k]), abs(rows[k][j]), k))
        pivot = rows[i]
        for h in list(cols[j]):
            if h == i:
                continue
            row = rows[h]
            a, b = pivot[j], row[j]
            g = gcd(a, b)
            a, b = a//g, b//g
            new = {k: a*v for k, v in row.items()}
            for k, v in pivot.items():
                new[k] = new.get(k, 0) - b*v
                if new[k]:
                    cols[k].add(h)
                else:
                    del new[k]
                    cols[k].remove(h)
            if abs(a) > 1:
                g = reduce(gcd, new.values(), 0)
                if g > 1:
                    new = {k: v//g for k, v in new.items()}
            rows[h] = new
        for k in pivot:
            cols[k].remove(i)
            if not cols[k]:
                del cols[k]
        rows[i] = {}
        total += 1
    return total


def verify(cert_path, z_path):
    ap = {(1 << i) | (1 << j) | (1 << (2*j-i))
          for i in range(17) for j in range(i+1, 17) if 2*j-i < 17}

    def sets(k):
        for c in combinations(range(17), k):
            m = sum(1 << i for i in c)
            if all(m & a != a for a in ap):
                yield m

    masks = [m for k in range(3) for m in sets(k)]
    moments = {m for k in range(5) for m in sets(k)}
    opts = list(sets(8))
    check((len(masks), len(moments), len(opts)) == (154, 2350, 43), "counts")
    E = [[int(m & s == m) for m in masks] for s in opts]
    K = null_basis(E, len(masks))
    check(len(K) == 111, "evaluation rank")

    cert = json.loads(Path(cert_path).read_text(encoding="utf-8"))
    R = [{int(j): c for j, c in r.items() if c} for r in cert["R"]]
    check(len(R) == 109 and rank(R.copy()) == 109, "Gram factor rank")
    equations = []
    for row in R:
        for m in masks:
            r = Counter()
            for j, c in row.items():
                t = m | masks[j]
                if t in moments:
                    r[t] += c
            equations.append({k: v for k, v in r.items() if v})
    d = rank(equations)
    check(d == 2307, "optimal moment equations")
    print("PASS: 43 independent evaluations, rank R = 109, rank(y -> R M(y)) = 2307")

    z = {int(k): v for k, v in json.loads(Path(z_path).read_text(encoding="utf-8")).items()}
    check(all(m in moments and type(x) is int for m, x in z.items()), "z support")
    check(8*z.get(0, 0) == sum(z.get(1 << i, 0) for i in range(17)), "z objective")
    A = [[z.get(m|n, 0) for n in masks] for m in masks]
    T = [[sum(x*y for x, y in zip(row, col)) for col in A] for row in K]
    G = [[sum(x*y for x, y in zip(row, col)) for col in K] for row in T]
    # A positive scalar times the Schur complement, keeping a zero pivot row.
    for _ in range(2):
        i = max(range(len(G)), key=lambda j: G[j][j])
        p = G[i][i]
        check(p > 0, "positive pivot")
        G = [[p*x-row[i]*y for x, y in zip(row, G[i])] for row in G]
    check(not any(map(any, G)), "rank of restricted exposing matrix")
    print("PASS: z annihilates the objective and K M(z) K^T is PSD of rank 2")


if __name__ == "__main__":
    verify(*sys.argv[1:])
