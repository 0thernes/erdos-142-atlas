"""Independent finite bounds for H5 after odd-coordinate rectification."""
from itertools import product

from controls import abelian_supports


def plane_extremum():
    lines = {
        tuple(sorted(5*((x+j*u) % 5) + (y+j*v) % 5 for j in range(5)))
        for x, y, u, v in product(range(5), repeat=4) if u or v
    }
    assert len(lines) == 30
    by_site = [[sum(1 << v for v in line if v != x) for line in lines if x in line]
               for x in range(25)]
    best = 0
    nodes = 0

    def visit(selected, available):
        nonlocal best, nodes
        nodes += 1
        best = max(best, selected.bit_count())
        while available and selected.bit_count() + available.bit_count() > best:
            bit = available & -available
            available ^= bit
            next_available = available
            for others in by_site[bit.bit_length()-1]:
                if (others & selected).bit_count() == 2:
                    next_available &= ~others
            visit(selected | bit, next_available)

    visit(0, (1 << 25)-1)
    assert best == 11
    print(f"F5^2 lines={len(lines)} maximum={best} nodes={nodes}")
    return best


def bounds():
    upper_plane = plane_extremum()
    size = 50
    lower_plane = size - 4*upper_plane
    # 155 affine planes, 31 through a point and 6 through two distinct points.
    moment = (6*size*(size-1) + 31*size
              - (upper_plane+lower_plane)*31*size + upper_plane*lower_plane*155)
    assert lower_plane == 6 and moment == 130
    print(f"putative-size={size} plane-min={lower_plane} plane-max={upper_plane} sum-product={moment}")

    affine_indices = {0,1,4,7,9,15,16,18,22,25,26,29,31,36,37,39,48,55,56,59,60,
                      63,64,67,68,69,78,79,81,82,83,85,91,92,94,100,101,103,109,
                      110,111,117}
    affine = {(i//25, i//5 % 5, i % 5) for i in affine_indices}
    edges = abelian_supports(5)
    assert len(affine) == 42 and len(edges) == 3875
    assert not any(set(edge) <= affine for edge in edges)
    group = {(x, y, (t+3*x*y) % 5) for x, y, t in affine}
    hits = 0
    for a, g in product(product(range(5), repeat=3), repeat=2):
        x, y, z = a
        u, v, w = g
        seq = []
        for j in range(4):
            seq.append((x,y,z))
            x, y, z = (x+u)%5, (y+v)%5, (z+w+x*v)%5
        if len(set(seq)) == 4 and set(seq) <= group:
            hits += 1
    assert len(group) == 42 and hits == 0
    ix = sorted(25*x+5*y+z for x,y,z in group)
    print(f"H5 group witness={len(group)} hits={hits} indices={ix}")
    print("H5 interval 42..49")


if __name__ == "__main__":
    bounds()
