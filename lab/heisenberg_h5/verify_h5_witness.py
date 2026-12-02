#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Independent Python exact verifier for m_3(AG(3,5)) = alpha_4(H_5) = 42.

Verifies:
1. Exact 42-point witness in AG(3,5) (all 125*124 affine lines have <= 3 points).
2. Odd-modulus bijection T(x,y,z) = (x, y, z - 3xy) mod 5 and all 125*124
   right-multiplication 4-APs in H(Z/5Z) (zero violations).
3. Exact 155-plane double-counting moment identity (+606 > 0), proving every
   43-point subset of AG(3,5) has a plane with >= 10 points.
4. Exact AGL(2,5) orbit enumeration of all 11-caps (2 orbits = 9,000 sets) and
   all 10-caps (12 orbits = 96,600 sets), confirming exact canonical representatives
   used by h5_exact.rs and verify_h5_11plane.go.
"""
from __future__ import annotations

SLICE_MASKS = (106197, 112071, 16985808, 131076, 1215250)
EXPECTED_ORBITS_11 = {106197: 6000, 110485: 3000}
EXPECTED_ORBITS_10 = {
    40182, 40302, 40310, 40314, 40316, 40374,
    40391, 101814, 103790, 106100, 106193, 110484,
}


def verify_witness_and_bijection() -> None:
    ag_pts = {
        (x, y, z)
        for z, mask in enumerate(SLICE_MASKS)
        for x in range(5)
        for y in range(5)
        if (mask >> (5 * x + y)) & 1
    }
    assert len(ag_pts) == 42, f"expected 42, got {len(ag_pts)}"
    for x in range(5):
        for y in range(5):
            for z in range(5):
                for dx in range(5):
                    for dy in range(5):
                        for dz in range(5):
                            if dx == dy == dz == 0:
                                continue
                            cnt = sum(
                                ((x + j * dx) % 5, (y + j * dy) % 5, (z + j * dz) % 5) in ag_pts
                                for j in range(5)
                            )
                            assert cnt <= 3, f"4 points on affine line {(x,y,z)} + t*{(dx,dy,dz)}"

    # Pull back to H_5 via T^{-1}(x, y, z) = (x, y, z + 3xy mod 5)
    h5_pts = {(x, y, (z + 3 * x * y) % 5) for (x, y, z) in ag_pts}
    assert len(h5_pts) == 42

    def hmul(a: tuple[int, int, int], g: tuple[int, int, int]) -> tuple[int, int, int]:
        x, y, z = a
        u, v, w = g
        return ((x + u) % 5, (y + v) % 5, (z + w + x * v) % 5)

    for a in [(x, y, z) for x in range(5) for y in range(5) for z in range(5)]:
        for g in [(u, v, w) for u in range(5) for v in range(5) for w in range(5)]:
            if g == (0, 0, 0):
                continue
            p0 = a
            p1 = hmul(p0, g)
            p2 = hmul(p1, g)
            p3 = hmul(p2, g)
            assert not (p0 in h5_pts and p1 in h5_pts and p2 in h5_pts and p3 in h5_pts)
    print("OK witness42 verified in AG(3,5) (15,500 lines) and H_5 (15,500 right 4-APs)")


def verify_double_counting() -> None:
    # 31 canonical plane normals in PG(2,5)
    normals = [
        (x, y, z)
        for x in range(5)
        for y in range(5)
        for z in range(5)
        if x == 1 or (x == 0 and y == 1) or (x == 0 and y == 0 and z == 1)
    ]
    assert len(normals) == 31
    planes = [(n, t) for n in normals for t in range(5)]
    assert len(planes) == 155
    pts = [(x, y, z) for x in range(5) for y in range(5) for z in range(5)]
    for p in pts:
        c = sum((n[0] * p[0] + n[1] * p[1] + n[2] * p[2]) % 5 == t for n, t in planes)
        assert c == 31
    p0 = (0, 0, 0)
    for q in pts[1:]:
        c = sum(
            (n[0] * p0[0] + n[1] * p0[1] + n[2] * p0[2]) % 5 == t
            and (n[0] * q[0] + n[1] * q[1] + n[2] * q[2]) % 5 == t
            for n, t in planes
        )
        assert c == 6
    # Moment contradiction at |S| = 43 under max plane <= 9 (hence 7 <= X_p <= 9):
    deficit = 6 * 43 * 42 - 15 * 31 * 43 + 63 * 155
    assert deficit == 606 and deficit > 0
    print(f"OK 155-plane double counting verified: deficit at |S|=43, max<=9 is +{deficit} > 0")


def verify_agl25_orbits() -> None:
    # Enumerate all 10-caps and 11-caps in AG(2,5) and partition under AGL(2,5).
    lines = set()
    for x in range(5):
        for y in range(5):
            for u in range(5):
                for v in range(5):
                    if u == 0 and v == 0:
                        continue
                    m = 0
                    for j in range(5):
                        m |= 1 << (5 * ((x + j * u) % 5) + ((y + j * v) % 5))
                    lines.add(m)
    assert len(lines) == 30
    lt = [[m ^ (1 << i) for m in lines if (m >> i) & 1] for i in range(25)]

    caps10: list[int] = []
    caps11: list[int] = []

    def dfs(sel: int, avail: int, sz: int) -> None:
        if sz == 10:
            caps10.append(sel)
        elif sz == 11:
            caps11.append(sel)
            return
        while avail:
            if sz + avail.bit_count() < 10:
                return
            bit = avail & -avail
            avail ^= bit
            idx = bit.bit_length() - 1
            nxt = avail
            for oth in lt[idx]:
                if (sel & oth).bit_count() == 2:
                    nxt &= ~oth
            dfs(sel | bit, nxt, sz + 1)

    dfs(0, (1 << 25) - 1, 0)
    assert len(caps11) == 9000, f"expected 9000 11-caps, got {len(caps11)}"
    assert len(caps10) == 96600, f"expected 96600 10-caps, got {len(caps10)}"

    # Build AGL(2,5) generators (12,000 elements -> fast orbit BFS with 4 generators!)
    def make_perm(fn):
        return [5 * fn(x, y)[0] + fn(x, y)[1] for x in range(5) for y in range(5)]

    gens = [
        make_perm(lambda x, y: ((x + 1) % 5, y)),
        make_perm(lambda x, y: (x, (y + 1) % 5)),
        make_perm(lambda x, y: (y, x)),
        make_perm(lambda x, y: ((2 * x) % 5, y)),
        make_perm(lambda x, y: ((x + y) % 5, y)),
    ]

    def apply_perm(mask: int, perm: list[int]) -> int:
        out = 0
        while mask:
            bit = mask & -mask
            mask ^= bit
            out |= 1 << perm[bit.bit_length() - 1]
        return out

    def orbits(caps: list[int]) -> dict[int, int]:
        rem = set(caps)
        res: dict[int, int] = {}
        while rem:
            start = min(rem)
            orb = {start}
            stack = [start]
            while stack:
                cur = stack.pop()
                for g in gens:
                    nxt = apply_perm(cur, g)
                    if nxt not in orb:
                        orb.add(nxt)
                        stack.append(nxt)
            rem -= orb
            res[min(orb)] = len(orb)
        return res

    o11 = orbits(caps11)
    assert o11 == EXPECTED_ORBITS_11, f"11-cap orbits mismatch: {o11}"
    o10 = orbits(caps10)
    assert set(o10.keys()) == EXPECTED_ORBITS_10, f"10-cap orbits mismatch: {sorted(o10)}"
    assert sum(o10.values()) == 96600
    print(f"OK AGL(2,5) orbits verified: 11-caps={o11}, 10-caps={len(o10)} orbits totaling 96,600")


if __name__ == "__main__":
    verify_witness_and_bijection()
    verify_double_counting()
    verify_agl25_orbits()
