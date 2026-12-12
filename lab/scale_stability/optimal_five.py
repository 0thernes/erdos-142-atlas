"""Sharp constant-count bound for two intervals under doubling.

In coordinates u=2x mod 2 keep one half-open interval per unit cell.
The label is floor(u) and the output is the fractional part of u.
Consider an arbitrary finite list of five-term circle APs in this set.
Require that equal column sums of the labels force every row of outputs
to be an ordinary AP. The maximum measure is 3/5 in the original unit
circle. This concerns the independent rows model. It places no upper
bound on r_5 or on constructions testing only correlated digit prefixes.

Why either sign suffices. A row has cost p0+p4-2p2. Ordinary lifts have
cost zero (their integer parts before reduction mod 2 are affine, so
the labels have period dividing 2). If the density exceeds 1/2 the two
fractional intervals overlap, giving both alternating rows by a half
turn in x. Suppose one nonlift has cost zero or two have opposite signs.
Take positive integral multiplicities with zero total cost, and add
reversed copies. Even columns then agree, as do the two odd columns.
Add copies of the appropriate alternating row to match even and odd
totals. Thus the required property would fail. Conversely a common
strict sign for all nonlifts suffices since equal totals give cost zero.

Normalization. Subtract the smaller left offset in both cells. This is
a circle translation with no crossing of a cell boundary, so preserves
ordinary lifting. If needed swap cells by adding 1 mod 2. Costs may
reverse sign. Write the intervals as [0,x) and [2-y,1+z), with x,y,z
in [0,1] and y+z >= 1. Original measure = (x+y+z-1)/2. Empty cells
give at most 1/2. A density above 3/5 therefore requires x+y+z > 11/5
and all x,y,z positive.

The elimination follows the exact polytope method in P11 optimal.py.
Each path to be excluded requires at least one closed half-space in
its rule. At every node maximize x+y+z on a compact polytope by
Cramer's rule on all triples of bounding planes. If the maximizing
vertex beats 11/5 and fails a rule, branch over all rows of that rule.
Each child satisfies that rule, so the search terminates. Empty nodes
also close. No floating-point arithmetic or sampled endpoints occur.
"""

from itertools import combinations, product
from math import gcd

# a*x + b*y + c*z <= d
BOX = ((1, 0, 0, 1), (0, 1, 0, 1), (0, 0, 1, 1),
       (-1, 0, 0, 0), (0, -1, 0, 0), (0, 0, -1, 0), (0, -1, -1, -1))


def rules(sign):
    # Reverse a row to make its step v in [0,1] modulo 2. The integer
    # parts h of the unwrapped AP increase by 0 or 1 per step. Exactly
    # the mixed increment paths are nonlifts (which require 0<v<1).
    for start in (0, 1):
        for bits in product((0, 1), repeat=4):
            if min(bits) == max(bits):
                continue
            h = [start]
            for bit in bits:
                h.append(h[-1] + bit)
            p = [a % 2 for a in h]
            if sign*(p[0]+p[4]-2*p[2]) > 0:
                continue
            rows = exclude(h)
            if rows is not None:
                yield rows, tuple(h)


def exclude(h):
    # L_i = h_i+p_i*(1-y), U_i = h_i+(1-p_i)*x+p_i*z.
    # L_i <= a+i*v < U_i is feasible iff all lower bounds
    # (L_j-U_i)/(j-i), 0 are below all upper bounds (U_j-L_i)/(j-i), 1
    # for i<j. The bounds are strict. To exclude the path reverse at
    # least one comparison. Store lower as (constant - linear)/den
    # and upper as (constant + linear)/den.
    lower = [(0, 0, 0, 0, 1)]
    upper = [(0, 0, 0, 1, 1)]
    for i, j in combinations(range(5), 2):
        p, q, diff = h[i] % 2, h[j] % 2, h[j]-h[i]
        lower.append((1-p, q, p, diff+q, j-i))
        upper.append((1-q, p, q, diff-p, j-i))
    rows = set()
    for (a,b,c,d,n), (e,f,g,k,m) in product(lower, upper):
        row = (a*m+e*n, b*m+f*n, c*m+g*n, d*m-k*n)
        if sum(row[:3]) <= row[3]:
            return None  # always excluded
        if row[3] <= 0:
            continue  # unsatisfiable at positive x,y,z
        divisor = gcd(*row)
        rows.add(tuple(t // divisor for t in row))
    # Drop stronger inequalities from a disjunction.
    return tuple(sorted(r for r in rows if not any(
        s != r and all(r[i]*s[3] >= s[i]*r[3] for i in range(3))
        for s in rows)))


def holds(row, point):
    a,b,c,d = row
    x,y,z,t = point
    return a*x+b*y+c*z <= d*t


def maximum(faces):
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


def prove(sign, point):
    exclusions = sorted(rules(sign), key=lambda pair: len(pair[0]))
    if (5*sum(point[:3]) != 11*point[3]
            or not all(holds(row, point) for row in BOX)
            or not all(any(holds(r, point) for r in rows) for rows, _ in exclusions)):
        raise ValueError(("invalid witness", sign, point))
    used = set()

    def visit(faces):
        vertex = maximum(faces)
        if 5*sum(vertex[:3]) <= 11*vertex[3]:
            return 1
        for rows, h in exclusions:
            if not any(holds(r, vertex) for r in rows):
                used.add(h)
                return 1 + sum(visit(faces + (r,)) for r in rows)
        raise ValueError(("larger feasible solution", sign, vertex))

    nodes = visit(BOX)
    print(f"sign={sign:+d} optimal density=3/5 nodes={nodes} obstructions={len(used)}")


if __name__ == "__main__":
    # Positive witness comes from [4/30,14/30) union [22/30,1).
    prove(1, (10, 12, 11, 15))
    prove(-1, (8, 14, 11, 15))
