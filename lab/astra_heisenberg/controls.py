"""Exact direct checks for the finite abelian control and odd-modulus coordinates."""
from itertools import product


def abelian_supports(m):
    sites = list(product(range(m), repeat=3))
    edges = set()
    for a in sites:
        for d in sites:
            word = [tuple((x + j * u) % m for x, u in zip(a, d)) for j in range(4)]
            if len(set(word)) == 4:
                edges.add(tuple(sorted(word)))
    return edges


def multiply8(a, b):
    result = 0
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
        if a & 8:
            a ^= 0b1011
    return result


def abelian_control():
    trace_zero = {0, 2, 4, 6}
    functionals = (0, 1, 3, 6, 7, 4, 5, 2)
    field, kernels = set(), set()
    for site in product(range(4), repeat=3):
        p = sum((x % 2) << (2-i) for i, x in enumerate(site))
        h = sum((x // 2) << (2-i) for i, x in enumerate(site))
        if p == 0 or h in {multiply8(p, u) for u in trace_zero}:
            field.add(site)
        if p == 0 or (h & functionals[p]).bit_count() % 2 == 0:
            kernels.add(site)
    edges = abelian_supports(4)
    assert len(edges) == 448
    for name, witness in (("field", field), ("kernels", kernels)):
        hits = sum(set(edge) <= witness for edge in edges)
        assert len(witness) == 36 and hits == 0
        ix = sorted(16*x+4*y+z for x, y, z in witness)
        print(f"Z4^3 {name} size={len(witness)} supports={len(edges)} hits={hits} indices={ix}")


def odd_control(m):
    inv2 = pow(2, -1, m)
    sites = list(product(range(m), repeat=3))
    edges, words = set(), 0
    for x, y, z in sites:
        base = (x, y, (z-x*y*inv2) % m)
        for u, v, w in sites:
            delta = (u, v, (w + (x*v-y*u-u*v)*inv2) % m)
            a, b, c = x, y, z
            word = []
            for j in range(4):
                mapped = (a, b, (c-a*b*inv2) % m)
                assert mapped == tuple((t+j*d) % m for t, d in zip(base, delta))
                word.append(mapped)
                a, b, c = (a+u) % m, (b+v) % m, (c+w+a*v) % m
            if len(set(word)) == 4:
                words += 1
                edges.add(tuple(sorted(word)))
    assert edges == abelian_supports(m)
    print(f"H{m} odd map starts-and-steps={len(sites)**2} directed-distinct={words} image-supports={len(edges)}")


if __name__ == "__main__":
    abelian_control()
    for modulus in (3, 5):
        odd_control(modulus)
