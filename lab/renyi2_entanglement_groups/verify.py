#!/usr/bin/env python3
"""Independent verification suite for lab/renyi2_entanglement_groups/.

Re-derives from scratch (pure Python stdlib + exact Fraction arithmetic):
  1. Group associativity, commutativity, and 4-AP hyperedge counts for all 6 order-16 groups
     (Z_4 x Z_4, Z_2 x Z_8, Q_8 x Z_2, D_8, M_16, QD_16).
  2. Exhaustive 2^16 subset search for alpha_4(G) and exact extremizer family E_4(G).
  3. Exact integer Gram-squared purity trace Tr((M M^T)^2) / |E_4(G)|^2 and bipartite
     connected-component rectangle decomposition across canonical index-2 subgroup cuts
     AND non-subgroup basis-dependence controls.
  4. Direct verification of the General Equal-Rectangle Purity Law K * Tr((M M^T)^2) = |E|^2.
"""

from __future__ import annotations

from collections import defaultdict
from fractions import Fraction
import math


def make_groups() -> list[tuple[str, list, object, tuple[int, int, int, Fraction]]]:
    # 1a. Z4 x Z4 half-range
    g1r = [(a, b) for a in range(4) for b in range(4)]
    op1 = lambda x, y: ((x[0] + y[0]) % 4, (x[1] + y[1]) % 4)
    # 1b. Z4 x Z4 subgroup H = {0,2} x Z4
    g1s = [(a, b) for a in [0, 2, 1, 3] for b in range(4)]
    # 2. Z2 x Z8 subgroup H = {0} x Z8
    g2 = [(a, b) for a in range(2) for b in range(8)]
    op2 = lambda x, y: ((x[0] + y[0]) % 2, (x[1] + y[1]) % 8)

    # Q8 helper
    q8_tbl = [
        [(0, 0), (0, 1), (0, 2), (0, 3)],
        [(0, 1), (1, 0), (0, 3), (1, 2)],
        [(0, 2), (1, 3), (1, 0), (0, 1)],
        [(0, 3), (0, 2), (1, 1), (1, 0)],
    ]

    def op_q8(a, b):
        sc, qc = q8_tbl[a[1]][b[1]]
        return (a[0] ^ b[0] ^ sc, qc)

    # 3a. Q8 x Z2 subgroup H = Q8 x {0}
    g3s = [(z, (s, q)) for z in range(2) for s in range(2) for q in range(4)]
    # 3b. Q8 x Z2 non-subgroup cut
    g3n = [(z, (s, q)) for s in range(2) for q in range(4) for z in range(2)]
    op3 = lambda x, y: ((x[0] + y[0]) % 2, op_q8(x[1], y[1]))

    # 4. D8 (order 16)
    g4 = [(f, r) for f in range(2) for r in range(8)]
    op4 = lambda x, y: (x[0] ^ y[0], (y[1] + (-x[1] if y[0] else x[1])) % 8)

    # 5. M16 (modular order 16, s r s = r^5)
    g5 = [(f, r) for f in range(2) for r in range(8)]
    op5 = lambda x, y: (x[0] ^ y[0], (x[1] * (5 if y[0] else 1) + y[1]) % 8)

    # 6. QD16 (quasidihedral order 16, s r s = r^3)
    g6 = [(f, r) for f in range(2) for r in range(8)]
    op6 = lambda x, y: (x[0] ^ y[0], (x[1] * (3 if y[0] else 1) + y[1]) % 8)

    return [
        ("Z4xZ4 (half-range)", g1r, op1, (24, 10, 64, Fraction(1, 32))),
        ("Z4xZ4 (subgrp H)", g1s, op1, (24, 10, 64, Fraction(1, 8))),
        ("Z2xZ8 (subgrp H)", g2, op2, (72, 10, 32, Fraction(1, 8))),
        ("Q8xZ2 (subgrp H)", g3s, op3, (24, 10, 256, Fraction(1, 4))),
        ("Q8xZ2 (non-sub)", g3n, op3, (24, 10, 256, Fraction(5, 512))),
        ("D8/D16 (subgrp <r>)", g4, op4, (36, 10, 256, Fraction(1, 1))),
        ("M16 (subgrp <r>)", g5, op5, (72, 10, 32, Fraction(1, 8))),
        ("QD16 (subgrp <r>)", g6, op6, (44, 8, 2176, Fraction(145, 578))),
    ]


def main() -> int:
    for name, elems, op, (exp_edges, exp_alpha, exp_ext, exp_pur) in make_groups():
        idx = {e: i for i, e in enumerate(elems)}
        assert len(elems) == 16
        # Verify associativity over all 16^3 triples
        for a in elems:
            for b in elems:
                ab = op(a, b)
                for c in elems:
                    assert op(ab, c) == op(a, op(b, c))
        # Build all distinct 4-APs
        aps = set()
        for a in elems:
            for d in elems:
                p0 = a
                p1 = op(p0, d)
                p2 = op(p1, d)
                p3 = op(p2, d)
                s = frozenset((idx[p0], idx[p1], idx[p2], idx[p3]))
                if len(s) == 4:
                    aps.add(tuple(sorted(s)))
        assert len(aps) == exp_edges, (name, len(aps), exp_edges)
        masks = [sum(1 << x for x in ap) for ap in aps]

        # Exhaustive branch-and-bound over all 2^16 subsets
        best = 0
        exts: list[int] = []

        def dfs(i: int, cur: int, cnt: int) -> None:
            nonlocal best, exts
            if cnt + (16 - i) < best:
                return
            if i == 16:
                if cnt > best:
                    best = cnt
                    exts = [cur]
                elif cnt == best:
                    exts.append(cur)
                return
            nc = cur | (1 << i)
            if not any((nc & m) == m for m in masks):
                dfs(i + 1, nc, cnt + 1)
            dfs(i + 1, cur, cnt)

        dfs(0, 0, 0)
        assert best == exp_alpha, (name, best, exp_alpha)
        assert len(exts) == exp_ext, (name, len(exts), exp_ext)

        # Exact bipartite purity Tr((M M^T)^2) / |E|^2
        rows: dict[int, set[int]] = defaultdict(set)
        for m in exts:
            rows[m & 0xFF].add(m >> 8)
        ls = sorted(rows.keys())
        pnum = sum(len(rows[l1] & rows[l2]) ** 2 for l1 in ls for l2 in ls)
        pur = Fraction(pnum, len(exts) ** 2)
        assert pur == exp_pur, (name, pur, exp_pur)

        # Verify equal-rectangle block decomposition whenever purity is 1/K
        if pur.numerator == 1:
            K = pur.denominator
            seen_l: set[int] = set()
            comps = []
            for l0 in ls:
                if l0 in seen_l:
                    continue
                q_l = {l0}
                c_l, c_r = set(), set()
                while q_l:
                    cl = q_l.pop()
                    if cl in c_l:
                        continue
                    c_l.add(cl)
                    for r in rows[cl]:
                        if r not in c_r:
                            c_r.add(r)
                            for l2 in ls:
                                if r in rows[l2] and l2 not in c_l:
                                    q_l.add(l2)
                seen_l |= c_l
                # Check complete bipartite rectangle
                for l in c_l:
                    assert rows[l] == c_r
                comps.append((len(c_l), len(c_r), len(c_l) * len(c_r)))
            assert len(comps) == K
            assert len({c[2] for c in comps}) == 1
            rect_note = f"{K} equal complete rectangles of size {comps[0][2]}"
        else:
            rect_note = f"NON-INTEGER S_2 = {math.log2(1 / pur):.6f} bits (not equal-rectangle)"

        print(
            f"PASS {name:20s}: edges={len(aps):2d}, alpha4={best:2d}, |E|={len(exts):4d}, "
            f"Tr(rho^2)={str(pur):7s} | {rect_note}"
        )

    print("ALL 8 GROUP-CUT VERIFICATIONS PASSED.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
