"""Exact controls for D=2 lifting, the four-term obstruction and a full small example."""
from itertools import product
from collections import Counter, defaultdict
from windows import alphabet, WINDOWS
from collapse import QUAD, ACTIVE


def quad_check():
    for k, active in [(8, (0,)), *ACTIVE.items()]:
        m = 4 if k == 8 else 16
        peak = 0
        for start in product(range(m), repeat=3):
            p = list(start)
            for j in range(3,k):
                p.append((p[-3]-3*p[-2]+3*p[-1]+(-1)**j) % m)
            peak = max(peak, sum(v in active for v in p[1::2]))
        print("quadratic length", k, "peak", peak)
        if peak > k//2-2:
            raise ValueError((k, peak))
    for b, d in product(range(4), repeat=2):
        f = (2-b+2*d) % 4
        h = (2-d+2*f) % 4
        if (b,d,f,h).count(0) > 2:
            raise ValueError("label obstruction")
    q = 49
    Y = alphabet(q, QUAD)
    if len(Y) != 14:
        raise ValueError("quadratic alphabet count")
    for a,b,c in product(Y, repeat=3):
        path = [a,b,c]
        for i in range(5):
            path.append((path[-3]-3*path[-2]+3*path[-1]) % q)
        if all(x in Y for x in path):
            if any(path[i]-3*path[i+1]+3*path[i+2]-path[i+3] for i in range(5)):
                raise ValueError(path)


def four():
    cols = [(3,11,19,27)] + [(19+j,1+j,20+j,2+j) for j in range(8)]
    cols += [(1,3,5,7), (5,7,9,11)]
    cols += [c[::-1] for c in cols]
    digits = alphabet(37, WINDOWS[5])
    values = [[(2*x)%37 for x in row] for row in zip(*cols)]
    for row in values:
        if Counter(row) != Counter(values[0]) or not set(row) <= digits:
            raise ValueError(row)
    for a,b,c,d in zip(*values):
        if a == b or (a+c-2*b)%37 or (b+d-2*c)%37:
            raise ValueError((a,b,c,d))


def example():
    # q=13, n=3, m=9, t=3, inner digits 0..2. Find the best radius and shift.
    buckets = defaultdict(list)
    for word in product(range(3), repeat=3):
        buckets[sum(x*x for x in word)].append(sum(x*9**i for i,x in enumerate(word)))
    outer = defaultdict(list)
    for word in product(alphabet(13, WINDOWS[5]), repeat=3):
        outer[sum(x*x for x in word)].append(sum(x*13**i for i,x in enumerate(word)))
    counts = Counter()
    for radius, numbers in buckets.items():
        for v in numbers:
            for E, words in outer.items():
                counts[radius,E-v] += len(words)
    size, r, z = max((s,r,z) for (r,z),s in counts.items())
    family = {w for v in buckets[r] for w in outer[v+z]}
    if len(family) != size or not family or max(family) >= 13**3:
        raise ValueError("count")
    for x, y in product(family, repeat=2):
        if x < y and all(x+i*(y-x) in family for i in (2,3,4)):
            raise ValueError((x,y))
    print("exhaustive example", size, "radius", r, "shift", z)


if __name__ == "__main__":
    quad_check()
    four()
    example()
    print("quadratic and four-term checks passed")
