"""Determine the optimum at period 54 by joining three 18-site support tables."""
import argparse
from itertools import combinations
from math import gcd

PERIOD = 54
WITNESS = "111011011000011011000001010000100100101000000000000100"


def progressions(period, cutoff):
    return {tuple(sorted({(a + j * d) % period for j in range(4)}))
            for a in range(period) for d in range(1, cutoff + 1)}


def mask(indices):
    return sum(1 << i for i in indices)


def representatives(words):
    # Translating all sites by a multiple of three rotates each 18-site word.
    return [w for w in words
            if all(w <= ((w >> i) | ((w << (18 - i)) & 0x3ffff)) for i in range(1, 18))]


def affine_representatives(words):
    # On class zero, x -> ux + 3v on Z/54Z acts as t -> ut + v on Z/18Z.
    # Every nonzero step is forbidden at D=27, up to reading the AP backwards.
    units = [u for u in range(18) if gcd(u, 18) == 1]
    if not all(gcd(u, PERIOD) == 1 for u in units):
        raise ValueError("a local affine multiplier does not lift to a unit")
    seen = set()
    first = []
    for tail in (8, 12, 15):
        representative = (0, 1, 2, 4, 5, 7, tail)
        first.append(mask(representative))
        orbit = {mask((u*x + v) % 18 for x in representative)
                 for u in units for v in range(18)}
        if len(orbit) != 108 or seen & orbit:
            raise ValueError("affine representatives overlap or have a stabilizer")
        seen.update(orbit)
    if seen != set(words):
        raise ValueError("affine representatives do not cover all legal supports")
    return first


def check(affine=False):
    rows = progressions(PERIOD, 27)
    witness = {i for i, x in enumerate(WITNESS) if x == "1"}
    if len(WITNESS) != PERIOD or len(witness) != 18 or any(set(r) <= witness for r in rows):
        raise ValueError("invalid period-54 lower witness")

    internal = [mask(edge) for edge in progressions(18, 9)]
    legal = {}
    for weight in range(5, 9):
        words = map(mask, combinations(range(18), weight))
        legal[weight] = [w for w in words if all((w & e) != e for e in internal)]
    if legal[8]:
        raise ValueError("coset upper bound failed")

    # A heterogeneous edge meets all three classes. Each mask records just
    # the required occupied positions inside its own class.
    cross = set()
    for row in rows:
        parts = tuple(mask(i // 3 for i in row if i % 3 == r) for r in range(3))
        if all(parts):
            cross.add(parts)
        elif sum(bool(p) for p in parts) != 1:
            raise ValueError("unexpected two-class edge")

    # Every exact weight-19 word has a seven-site class. Translation puts it
    # first. The other ordered weights sum to 12 and each lies in [5,7].
    first_supports = affine_representatives(legal[7]) if affine else representatives(legal[7])
    tested = 0
    for third_weight in (5, 6, 7):
        third = legal[third_weight]
        # A bit here indexes one whole support in the third class.
        forbidden = {c: mask(i for i, w in enumerate(third) if w & c == c)
                     for _, _, c in cross}
        for first in first_supports:
            constraints = [(b, forbidden[c]) for a, b, c in sorted(cross)
                           if first & a == a]
            for second in legal[12 - third_weight]:
                tested += 1
                candidates = (1 << len(third)) - 1
                for required, disallowed in constraints:
                    if second & required == required:
                        candidates &= ~disallowed
                        if not candidates:
                            break
                if candidates:
                    raise ValueError("found a 19-site candidate")
    print(f"Period 54 optimum = 18. Excluded weight 19 in {tested} pairs of coset supports.")
    print("Legal coset counts by weight:", {k: len(v) for k, v in legal.items()})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--affine", action="store_true",
                        help="use all affine units and translations on the seven-site class")
    check(parser.parse_args().affine)
