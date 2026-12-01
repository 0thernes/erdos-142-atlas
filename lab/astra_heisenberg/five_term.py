"""Check the five-distinct-term extremum on H_4 and its order-64 abelian control."""

from itertools import product


POINTS = tuple(product(range(4), repeat=3))
IDENTITY = (0, 0, 0)


def multiply(a, b, cocycle):
    x, y, z = a
    u, v, w = b
    return (x + u) % 4, (y + v) % 4, (z + w + cocycle * x * v) % 4


def inverse(a):
    x, y, z = a
    return -x % 4, -y % 4, (x * y - z) % 4


def progression(start, step, length, cocycle=1):
    points = [start]
    for _ in range(1, length):
        points.append(multiply(points[-1], step, cocycle))
    return tuple(points)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    # The group law yields [a,b] = (0,0,x*v - y*u).
    commutators = set()
    for a, b in product(POINTS, repeat=2):
        ab = multiply(a, b, 1)
        commutator = multiply(multiply(ab, inverse(a), 1), inverse(b), 1)
        require(commutator == (0, 0, (a[0] * b[1] - a[1] * b[0]) % 4),
                "commutator identity")
        commutators.add(commutator)
    require(commutators == {(0, 0, z) for z in range(4)}, "derived subgroup")

    order_eight = set()
    for step in POINTS:
        powers = progression(IDENTITY, step, 9)
        u, v, _ = step
        require(powers[4] == (0, 0, (2 * u * v) % 4) and powers[8] == IDENTITY,
                "power identity")
        if powers[4] != IDENTITY:
            order_eight.add(step)
    require(len(order_eight) == 16, "order-eight increments")

    ordered = set()
    for start, step in product(POINTS, repeat=2):
        word = progression(start, step, 5)
        require((len(set(word)) == 5) == (step in order_eight), "step criterion")
        if step in order_eight:
            ordered.add(word)
        require(len(set(progression(start, step, 5, cocycle=0))) < 5,
                "abelian exponent-four control")
    supports = {frozenset(word) for word in ordered}
    require(len(ordered) == 1024 and len(supports) == 512, "progression counts")

    # Left cosets of <(1,1,0)> partition H_4. Each contains an 8-cycle.
    step = (1, 1, 0)
    cosets = set()
    for start in POINTS:
        orbit = progression(start, step, 9)
        require(orbit[0] == orbit[-1] and len(set(orbit)) == 8, "coset cycle")
        cosets.add(frozenset(orbit))
    require(len(cosets) == 8 and set().union(*cosets) == set(POINTS), "coset partition")
    windows = [sum(1 << ((i + j) % 8) for j in range(5)) for i in range(8)]
    cycle_max = max(mask.bit_count() for mask in range(256)
                    if all(mask & window != window for window in windows))
    witness = {point for point in POINTS if point[0] != 0}
    require(all(not edge <= witness for edge in supports), "48-site lower witness")
    require(len(witness) == cycle_max * len(cosets) == 48, "matching upper and lower bounds")

    print("H4: 16 order-eight increments; 1024 ordered five-tuples; 512 distinct supports")
    print("H4: commutator subgroup order 4; nonidentity fourth powers order 2")
    print(f"H4: {len(cosets)} disjoint cycles x {cycle_max} sites; matching witness {len(witness)}")
    print("(Z/4)^3: no five-distinct-term progressions; maximum 64")


if __name__ == "__main__":
    main()
