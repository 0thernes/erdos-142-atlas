"""Independent replay of the 17-site dual via evaluation and congruence.

No optimizer, numerical linear algebra, symbolic algebra, or third-party imports.
"""
from itertools import combinations
from math import isqrt
from pathlib import Path
import json
import sys


def require(condition, description):
    if not condition:
        raise ValueError(description)


def dot(a, b):
    return sum(map(int.__mul__, a, b))


def positive(q):
    """Build an integer approximate inverse Cholesky factor. Only the exact
    strict diagonal dominance check on W Q W^t is needed for soundness.
    """
    n = len(q)
    scale = 10**24
    lower = []
    for i, row in enumerate(q):
        u = []
        for j in range(i):
            u.append((row[j]*scale**2 - dot(u, lower[j])) // lower[j][j])
        u.append(isqrt(row[i]*scale**2 - dot(u, u)))
        lower.append(u)
    inverse = []
    for i, u in enumerate(lower):
        a = [0]*n
        a[i] = scale**2 // u[i]
        for j in reversed(range(i)):
            a[j] = -sum(a[k]*lower[k][j] for k in range(j+1, i+1)) // lower[j][j]
        require(a[i] > 0, 'singular change of basis')
        inverse.append(a)
    margins = []
    for i, a in enumerate(inverse):
        v = [dot(a, row) for row in q]
        w = [dot(v, b) for b in inverse]
        margins.append(w[i] - sum(abs(x) for j, x in enumerate(w) if i != j))
    require(min(margins) > 0, 'congruence failed strict diagonal dominance')
    return min(margins)


def free(s):
    return all(2*y != x+z for x, y, z in combinations(s, 3))


def check(path):
    data = json.loads(Path(path).read_text(encoding='ascii'))
    d, q, r = data['D'], data['Q'], data['R']
    require(type(d) is int and d > 0, 'scale')
    require(len(q) == len(r) == 109 and all(len(row) == len(q) for row in q), 'shape')
    require(all(type(x) is int and x == q[j][i]
                for i, row in enumerate(q) for j, x in enumerate(row)), 'symmetric integers')
    require(all(type(v) is int and str(int(k)) == k and 0 <= int(k) < 154
                for row in r for k, v in row.items()), 'polynomial coefficient')
    margin = positive(q)
    index = {s: str(i) for i, s in enumerate(
        s for k in range(3) for s in combinations(range(17), k))}
    counts = []
    for k in range(5):
        count = 0
        for s in combinations(range(17), k):
            if not free(s):
                continue
            # Evaluate every quadratic at the Boolean indicator of s.
            keys = [index[t] for j in range(3) for t in combinations(s, j)]
            b = [sum(row.get(key, 0) for key in keys) for row in r]
            val = sum(x * dot(b, row) for x, row in zip(b, q) if x)
            require(val == (8-k)*d, f'failed at {s}')
            count += 1
        counts.append(count)
    # A clean support's coefficient is determined by evaluations on its subsets.
    witness = (0, 1, 3, 4, 9, 10, 12, 13)
    require(free(witness) and len(set(witness)) == 8 and set(witness) <= set(range(17)),
            'witness')
    print('PASS 17-site congruence margin', margin, 'clean evaluation counts', counts)
    return counts


if __name__ == '__main__':
    check(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name('cert.json'))
