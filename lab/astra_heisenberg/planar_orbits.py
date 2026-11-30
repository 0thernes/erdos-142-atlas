"""Classify the 11-site subsets of AG(2,5) with at most three points on a line.

Run with Python 3.10+ and assertions enabled. The integer encoding puts (x,y)
at bit 5*x+y. Enumerate increasing lists of 11 sites. When a site is the
third on a line, all remaining points on that line become unavailable.
The orbits use every affine map v -> Mv+t with M invertible over F5.

Edel-Landjev Theorem 8 implies that a putative affine 43- or 44-cap contains
such a plane section. These two orbits reduce the possible base configurations.
This calculation does not determine which sizes extend in dimension three.
"""
from itertools import product


def plane_sections():
    lines = {
        tuple(sorted(5*((x+j*u) % 5) + (y+j*v) % 5 for j in range(5)))
        for x, y, u, v in product(range(5), repeat=4) if u or v
    }
    through_site = [
        [sum(1 << v for v in line if v != x) for line in lines if x in line]
        for x in range(25)
    ]
    assert len(lines) == 30
    sections = set()

    def visit(selected, available, need):
        if need == 0:
            sections.add(selected)
            return
        while available.bit_count() >= need:
            bit = available & -available
            available ^= bit
            after = available
            for others in through_site[bit.bit_length()-1]:
                if (selected & others).bit_count() == 2:
                    after &= ~others
            visit(selected | bit, after, need-1)

    visit(0, (1 << 25)-1, 11)
    return sections


def affine_orbit(mask):
    points = [divmod(i, 5) for i in range(25) if mask & (1 << i)]
    orbit = set()
    matrices = 0
    for a, b, c, d in product(range(5), repeat=4):
        if (a*d-b*c) % 5 == 0:
            continue
        matrices += 1
        image = [((a*x+b*y) % 5, (c*x+d*y) % 5) for x, y in points]
        for s, t in product(range(5), repeat=2):
            orbit.add(sum(1 << (5*((x+s) % 5) + (y+t) % 5) for x, y in image))
    assert matrices == 480
    return orbit


def main():
    sections = plane_sections()
    total = len(sections)
    classes = []
    while sections:
        representative = min(sections)
        orbit = affine_orbit(representative)
        assert min(orbit) == representative and orbit <= sections
        sections -= orbit
        classes.append((representative, len(orbit)))
    assert total == 9000 and classes == [(106197, 6000), (110485, 3000)]
    print(f"11-site sections={total}, AGL(2,5) orbit count={len(classes)}")
    for representative, size in classes:
        print(f"least mask={representative}, orbit size={size}, bit index=5*x+y")


if __name__ == "__main__":
    main()
