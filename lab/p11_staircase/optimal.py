"""Exact continuous extremum for the doubled fractional-part construction.

In doubled coordinates take one interval per unit cell. Translate both to the
left by the smaller left offset, then swap the cells if necessary. Every point
moves by the same amount in the doubled fractional coordinate, so lifting is
unchanged. Thus the two intervals may be written [0,x), [2-y,1+z).
The original measure is (x+y+z-1)/2. Empty cells give measure <= 1/2.

This is a certificate for this restricted construction, not for general sets.
Only Python integers are used. There is no grid or floating point tolerance.
"""

from itertools import combinations, product
from math import gcd

# A row (a,b,c,d) denotes a*x + b*y + c*z <= d.
BOX = ((1, 0, 0, 1), (0, 1, 0, 1), (0, 0, 1, 1),
       (-1, 0, 0, 0), (0, -1, 0, 0), (0, 0, -1, 0), (0, -1, -1, -1))

# k: (x,y,z,denominator). These are the two optimality claims in the paper.
POINTS = {4: (1, 2, 1, 2), 5: (4, 6, 3, 6)}


def paths(k):
    # Reverse if necessary to take step v in [0,1] modulo 2.
    # The lifted fractional coordinates form an AP iff the integer floors do.
    for start in (0, 1):
        for bits in product((0, 1), repeat=k-1):
            if min(bits) == max(bits):
                continue
            h = [start]
            for bit in bits:
                h.append(h[-1] + bit)
            yield h


def exclusions(h):
    """One floor path is impossible iff at least one returned row holds.

    For p_i=h_i mod 2, let L_i=h_i+p_i*(1-y), U_i=h_i+(1-p_i)*x+p_i*z.
    Existence of intercept u with L_i <= u+i*v < U_i is equivalent to
    (L_j-U_i)/(j-i) < v < (U_j-L_i)/(j-i) for every i<j.
    Nonconstant bits force 0<v<1. Compare every lower to every upper.
    """
    lower = [(0, 0, 0, 0, 1)]
    upper = [(0, 0, 0, 1, 1)]
    for i, j in combinations(range(len(h)), 2):
        p, q, d = h[i] % 2, h[j] % 2, h[j]-h[i]
        # (constant - linear)/denominator and (constant + linear)/denominator
        lower.append((1-p, q, p, d+q, j-i))
        upper.append((1-q, p, q, d-p, j-i))
    rows = set()
    for (a,b,c,d,n), (e,f,g,h0,m) in product(lower, upper):
        row = (a*m+e*n, b*m+f*n, c*m+g*n, d*m-h0*n)
        if sum(row[:3]) <= row[3]:
            return None  # impossible even for the full two cells
        if row[3] <= 0:
            continue  # never holds with x,y,z positive
        divisor = gcd(*row)
        rows.add(tuple(t // divisor for t in row))
    # A stronger half-space is redundant in a disjunction.
    return tuple(sorted(r for r in rows if not any(
        s != r and all(r[i]*s[3] >= s[i]*r[3] for i in range(3))
        for s in rows)))


def holds(row, point):
    a,b,c,d = row
    x,y,z,t = point
    return a*x+b*y+c*z <= d*t


def maximum(faces):
    """Bounded closed polytope. Cramer's rule at all independent triples."""
    best = (0, 0, 0, 1)
    for (a,b,c,d), (e,f,g,h), (r,s,t,u) in combinations(faces, 3):
        det = a*(f*t-g*s)+b*(g*r-e*t)+c*(e*s-f*r)
        if not det:
            continue
        x = d*(f*t-g*s)+b*(g*u-h*t)+c*(h*s-f*u)
        y = d*(g*r-e*t)+a*(h*t-g*u)+c*(e*u-h*r)
        z = d*(e*s-f*r)+a*(f*u-h*s)+b*(h*r-e*u)
        if det < 0:
            x,y,z,det = -x,-y,-z,-det
        if (x+y+z)*best[3] <= sum(best[:3])*det:
            continue
        point = (x,y,z,det)
        if all(holds(row, point) for row in faces):
            best = point
    return best


def prove(k, witness):
    rules = []
    for h in paths(k):
        rows = exclusions(h)
        if rows is None:
            continue
        if not any(holds(r, witness) for r in rows):
            raise ValueError(('invalid witness', k, h))
        rules.append((rows, h))
    if not all(holds(r, witness) for r in BOX):
        raise ValueError(('invalid box', witness))
    rules.sort(key=lambda pair: len(pair[0]))
    target, den = sum(witness[:3]), witness[3]
    used = set()

    def visit(faces):
        point = maximum(faces)
        if sum(point[:3])*den <= target*point[3]:
            return 1
        for rows, h in rules:
            if not any(holds(r, point) for r in rows):
                # Every valid larger solution belongs to one of the children.
                # This rule is satisfied everywhere inside each such child.
                used.add(tuple(h))
                return 1 + sum(visit(faces + (r,)) for r in rows)
        raise ValueError(('larger valid point', k, point))

    nodes = visit(BOX)
    num, div = target-den, 2*den
    common = gcd(num, div)
    print(f'k={k} optimal volume={num//common}/{div//common} '
          f'branches_including_root={nodes} distinct_obstructions={len(used)}',
          flush=True)


if __name__ == '__main__':
    for length, data in POINTS.items():
        prove(length, data)
