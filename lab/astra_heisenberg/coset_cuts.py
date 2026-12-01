"""Compare cyclic occupancy bounds with exact progression constraints on H_4."""
from itertools import product
from math import gcd

from five_term import IDENTITY, POINTS, multiply, progression, require


def cyclic_capacity(order, length):
    edges = set()
    for start, step in product(range(order), repeat=2):
        sites = {(start + j * step) % order for j in range(length)}
        if len(sites) == length:
            edges.add(sum(1 << x for x in sites))
    return max(mask.bit_count() for mask in range(1 << order)
               if all(mask & edge != edge for edge in edges))


def cyclic_cosets():
    # Keep one ordered cycle per distinct coset. Distinct generators of a
    # subgroup permute its cyclic coordinates by multiplication by a unit.
    cycles = {}
    for start, step in product(POINTS, repeat=2):
        orbit = [start]
        point = multiply(start, step, 1)
        while point != start:
            orbit.append(point)
            point = multiply(point, step, 1)
        cycles.setdefault(frozenset(orbit), tuple(orbit))
    return cycles


def exact_edges(cycles, length):
    edges = set()
    for cycle in cycles.values():
        order = len(cycle)
        if order < length:
            continue
        for step in range(1, order):
            if gcd(step, order) == 1:
                for start in range(order):
                    edges.add(frozenset(cycle[(start + j * step) % order] for j in range(length)))
    return edges


def main():
    cycles = cyclic_cosets()
    orders = {len(c) for c in cycles}
    require(orders == {1, 2, 4, 8}, "cyclic orders in H_4")
    for length in (4, 5):
        capacities = {order: cyclic_capacity(order, length) for order in sorted(orders)}
        forbidden = set()
        for start, step in product(POINTS, repeat=2):
            support = frozenset(progression(start, step, length))
            if len(support) == length:
                forbidden.add(support)
        require(exact_edges(cycles, length) == forbidden, "coset coordinates recover every forbidden support")

        bad = frozenset(progression(IDENTITY, (1, 1, 0), length))
        require(bad in forbidden, "counterexample contains the claimed progression")
        require(all(len(bad & coset) <= capacities[len(coset)] for coset in cycles),
                "counterexample satisfies every occupancy bound")
        print(f"H4 k={length}, capacities {capacities}, {len(cycles)} distinct cosets, "
              f"{len(forbidden)} exact supports. The {length}-point progression passes every count.")


if __name__ == "__main__":
    main()
