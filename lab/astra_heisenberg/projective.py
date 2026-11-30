"""Test the affine 42-point witness in every projective direction over F5.

Run `python -B projective.py` from this directory. The program enumerates
PG(3,5) with the first nonzero homogeneous coordinate normalized to one.
It checks every line, every possible additional point, and every plane. Local
unextendibility of this particular set does not optimize over other witnesses.
"""
from collections import Counter
from itertools import combinations, product


AFFINE_WITNESS = (0,1,4,7,9,15,16,18,22,25,26,29,31,36,37,39,48,55,56,59,60,63,
                  64,67,68,69,78,79,81,82,83,85,91,92,94,100,101,103,109,110,111,117)


def normalize(v):
    first = next(x for x in v if x)
    inverse = pow(first, -1, 5)
    return tuple(x*inverse % 5 for x in v)


def main():
    pspace = {normalize(v) for v in product(range(5), repeat=4) if any(v)}
    witness = {(1, i//25, i//5 % 5, i % 5) for i in AFFINE_WITNESS}
    lines = set()
    for p, q in combinations(pspace, 2):
        # Finite slopes p+t*q and the remaining point q span the whole line.
        line = {normalize(tuple((x+t*y) % 5 for x, y in zip(p, q))) for t in range(5)}
        lines.add(frozenset(line | {q}))
    planes = {frozenset(q for q in pspace if sum(x*y for x, y in zip(p, q)) % 5 == 0)
              for p in pspace}
    assert len(pspace) == 156 and len(lines) == 806 and len(planes) == 156
    assert {len(line) for line in lines} == {6} and {len(plane) for plane in planes} == {31}
    assert len(witness) == 42 and witness <= pspace
    line_hist = Counter(len(witness & line) for line in lines)
    assert max(line_hist) == 3
    blocked = set().union(*(line for line in lines if len(witness & line) == 3)) - witness
    candidates = pspace - witness
    infinity = {p for p in pspace if p[0] == 0}
    plane_hist = Counter(len(witness & plane) for plane in planes)
    assert blocked == candidates and infinite_plane_is_unique(planes, witness, infinity)
    print(f"points={len(pspace)} lines={len(lines)} planes={len(planes)} witness={len(witness)}")
    print("line intersections", sorted(line_hist.items()))
    print("plane intersections", sorted(plane_hist.items()))
    print(f"nonaddable={len(blocked)} affine-nonaddable={len(blocked-infinity)} "
          f"infinity-nonaddable={len(blocked & infinity)}")
    print("unique disjoint plane: original plane at infinity")


def infinite_plane_is_unique(planes, witness, infinity):
    return [plane for plane in planes if not witness & plane] == [infinity]


if __name__ == "__main__":
    main()
