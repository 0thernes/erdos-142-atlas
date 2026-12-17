"""Independent finite checks for the two-fibre construction, Python 3.10+."""
from itertools import combinations, product
import json


def check(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def peel(points, moduli):
    """Delete all exposed points in parallel. Return False if a nonempty core remains."""
    pts = set(points)
    inv = [pow(2, -1, n) for n in moduli]
    while pts:
        middle = {tuple((a+b)*c % n for a,b,c,n in zip(x,y,inv,moduli))
                  for x,y in combinations(pts,2)}
        if pts <= middle:
            return False
        pts &= middle
    return True


def colour(occupied, t, u, n):
    """Colour each occupied component by BFS. Orient the exceptional vertex first."""
    c = {}
    first = (2*t-u) % n
    for start in [first, *sorted(occupied)]:
        if start not in occupied or start in c:
            continue
        c[start] = 0
        queue = [start]
        for x in queue:
            for w in (t, u):
                y = (2*w-x) % n
                if y not in occupied:
                    continue
                if y not in c:
                    c[y] = 1-c[x]
                    queue.append(y)
                check(c[x] != c[y], 'invalid colouring')
    return c


D = (0,1)
P = {(b, (a-(2 if b == 0 else 0)) % 3) for b,a in product(D,repeat=2)}
Q = {((a-(0 if b == 0 else 2)) % 3, b) for b,a in product(D,repeat=2)}


def lift(S,t,u,n):
    tags = colour({x[0] for x in S},t,u,n)
    return {(*x,*v) for x in S for v in (P,Q)[tags[x[0]]]}


def verify(S, W, V, t, u, n, moduli):
    old = lift(S,t,u,n)
    output = old | {(*x,0,0) for x in W | V}
    check(len(output) == 4*len(S)+len(W)+len(V), 'size failed')
    check(peel(output,(*moduli,3,3)), 'reducibility failed')


def main():
    check((0,0) not in P and (0,0) in Q, 'incorrect zero orientation')
    check(all(((-a)%3,(-b)%3) not in P for a,b in Q), 'square separation')
    counts = dict(pairs=0, reducible=0, blocked_both=0, product_fibres=0)
    for n in (3,5,7,9):
        for t,u in combinations(range(n),2):
            pool = sorted(set(range(n))-{t,u})
            for mask in range(1 << len(pool)):
                S = {(x,) for i,x in enumerate(pool) if mask >> i & 1}
                counts['pairs'] += 1
                if not peel(S,(n,)):
                    continue
                counts['reducible'] += 1
                if ((2*t-u)%n,) in S and ((2*u-t)%n,) in S:
                    counts['blocked_both'] += 1
                verify(S,{(t,)},{(u,)},t,u,n,(n,))
    for n in (3,5,7,9):
        for t,u in combinations(range(n),2):
            pool = sorted(set(range(n))-{t,u})
            for a,b in combinations(pool,2):
                S = set(product([a,b],D))
                W,V = set(product([t],D)),set(product([u],D))
                verify(S,W,V,t,u,n,(n,3))
                counts['product_fibres'] += 1
    # Negative control. Both marked points are blocked if the colours are flipped.
    S = {(2,), (3,), (4,)}
    c = colour({2,3,4},0,1,5)
    bad = {(*x,*v) for x in S for v in (P,Q)[1-c[x[0]]]}
    check((4,0,0) in bad and (2,0,0) in bad, 'flipped guard should fail')
    check(not peel(bad | {(0,0,0),(1,0,0)},(5,3,3)), 'bad orientation should leave a nonempty core')
    check(counts['blocked_both'] > 0, 'missing mixed endpoint tests')
    print(json.dumps(counts,sort_keys=True))
    print('PASS orientation, size, mixed endpoints, peeling and negative control')


if __name__ == '__main__':
    main()
