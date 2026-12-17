"""Exhaust the short-cycle boundary independently of the RUP proofs."""
from itertools import combinations, product


def cycles(n, dmax):
    return {frozenset((a+i*d) % n for i in range(4))
            for a in range(n) for d in range(1, dmax+1)}


def require(condition):
    if not condition:
        raise ValueError("failed boundary check")


def main():
    short = cycles(9, 4)
    for t in combinations(range(9), 5):
        require(any(e.issubset(t) for e in short))
    four = [t for t in combinations(range(9), 4)
            if all(not e.issubset(t) for e in short)]
    roots = [(0, 1, 2, 4), (0, 1, 3, 4)]
    groups = [{tuple(sorted((u*x+v) % 9 for x in t))
               for u in (1, 2, 4, 5, 7, 8) for v in range(9)} for t in roots]
    require(groups[0].isdisjoint(groups[1]) and set(four) == groups[0] | groups[1])
    # Use only steps crossing the three fibres. Every one of the 81^3
    # combinations has size 12 and must contain an obstruction.
    crossing = [sum(1 << x for x in e) for e in cycles(27, 13)
                if len({x % 3 for x in e}) > 1]
    parts = [[sum(1 << (3*x+r) for x in t) for t in four] for r in range(3)]
    count = 0
    for a, b, c in product(*parts):
        occupied = a | b | c
        require(any(occupied & e == e for e in crossing))
        count += 1
    w = {0, 1, 2, 4, 5, 7, 8, 9, 15, 17, 19}
    v = w | {x+27 for x in w}
    require(len(w) == 11 and all(not e <= w for e in cycles(27, 13)))
    require(len(v) == 22 and all(not e <= v for e in cycles(54, 26)))
    require(sum(e <= v for e in cycles(54, 27)) == 11)
    print("Order-9 orbit sizes", [len(g) for g in groups])
    print("Crossing edges", len(crossing), "excluded triples", count)
    print("Doubling gives 22 sites at cutoff 26 and 11 violations at 27.")


if __name__ == "__main__":
    main()
