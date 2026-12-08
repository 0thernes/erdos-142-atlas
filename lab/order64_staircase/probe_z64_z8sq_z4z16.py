#!/usr/bin/env python3
"""Quick structural & Binary-Totalizer LRAT complexity probe for the final 3 order-64
abelian groups in P1 Proposition 5.21:
  #9/11:  Z_64       (alpha_4 = 24)
  #10/11: Z_8 x Z_8  (alpha_4 = 28)
  #11/11: Z_4 x Z_16 (alpha_4 = 28)
"""
from __future__ import annotations

import subprocess
import time
from pathlib import Path

CADICAL = Path(Path.home() / '.elan' / 'toolchains' / 'leanprover--lean4---v4.35.0' / 'bin' / 'cadical.exe')
ROOT = Path(__file__).resolve().parents[2]
TMP = ROOT / ".tmp" / "probe_ab64"
TMP.mkdir(parents=True, exist_ok=True)


def build_ttree(fuel: int, lits: list[int]):
    if fuel == 0 or len(lits) <= 1:
        return ("leaf", lits[0] if lits else 0)
    mid = len(lits) // 2
    return ("node", build_ttree(fuel - 1, lits[:mid]), build_ttree(fuel - 1, lits[mid:]))


def tot_merge_clauses(outs_l: list[int], outs_r: list[int], outs: list[int], k: int, is_root: bool) -> list[list[int]]:
    cl: list[list[int]] = []
    for a in range(len(outs_l) + 1):
        for b in range(len(outs_r) + 1):
            s = a + b
            if s == 0:
                continue
            elif s == k + 1:
                cl.append(([] if a == 0 else [-outs_l[a - 1]]) + ([] if b == 0 else [-outs_r[b - 1]]))
            elif s <= len(outs) and not is_root:
                cl.append(([] if a == 0 else [-outs_l[a - 1]]) + ([] if b == 0 else [-outs_r[b - 1]]) + [outs[s - 1]])
    return cl


def tot_encode(tree, k: int, is_root: bool, next_var: int):
    if tree[0] == "leaf":
        return ([tree[1]], [], next_var)
    _, left, right = tree
    outs_l, cl_l, nv1 = tot_encode(left, k, False, next_var)
    outs_r, cl_r, nv2 = tot_encode(right, k, False, nv1)
    m = min(len(outs_l) + len(outs_r), k)
    outs = [] if is_root else [nv2 + i + 1 for i in range(m)]
    nv3 = nv2 if is_root else nv2 + m
    return (outs, cl_l + cl_r + tot_merge_clauses(outs_l, outs_r, outs, k, is_root), nv3)


def count_trimmed_lrat(tag: str, clauses: list[list[int]], nv: int) -> tuple[int, float]:
    cnf_path = TMP / f"{tag}.cnf"
    lrat_path = TMP / f"{tag}.lrat"
    num_init = len(clauses)
    with cnf_path.open("w", encoding="ascii") as f:
        f.write(f"p cnf {nv} {num_init}\n")
        for c in clauses:
            f.write(" ".join(map(str, c)) + " 0\n")
    t0 = time.time()
    r = subprocess.run(
        [str(CADICAL), "-q", "--lrat=true", "--binary=false", str(cnf_path), str(lrat_path)],
        capture_output=True,
    )
    dt = time.time() - t0
    if r.returncode != 20:
        return -1, dt
    adds: dict[int, list[int]] = {}
    empty_id = None
    with lrat_path.open("r", encoding="ascii") as f:
        for line in f:
            parts = line.split()
            if not parts or parts[1] == "d":
                continue
            cid = int(parts[0])
            z = parts.index("0")
            hints = [abs(int(x)) for x in parts[z + 1 : -1]]
            adds[cid] = hints
            if z == 1:
                empty_id = cid
    used = {empty_id}
    stack = [empty_id]
    while stack:
        c = stack.pop()
        if c <= num_init:
            continue
        for h in adds[c]:
            if h not in used:
                used.add(h)
                if h > num_init:
                    stack.append(h)
    return sum(1 for c in used if c > num_init), dt


def ap4_dedup(n: int, add) -> list[list[int]]:
    seen = set()
    cl = []
    for a in range(n):
        for g in range(n):
            t0 = a
            t1 = add(t0, g)
            t2 = add(t1, g)
            t3 = add(t2, g)
            if len({t0, t1, t2, t3}) == 4:
                s = tuple(sorted((t0, t1, t2, t3)))
                if s not in seen:
                    seen.add(s)
                    cl.append([-(x + 1) for x in s])
    return cl


def probe_z64():
    print("=== PROBE #9: Z_64 (alpha_4 = 24) ===")
    # Enumerate all 4-AP-free sets in Z_16 of size 7 or 8 with 0 in E0, up to AGL(1, Z_16)
    ap4_16 = []
    for a in range(16):
        for d in range(1, 16):
            quad = (a, (a + d) % 16, (a + 2 * d) % 16, (a + 3 * d) % 16)
            if len(set(quad)) == 4:
                m = sum(1 << x for x in quad)
                ap4_16.append(m)
    ap4_16 = sorted(set(ap4_16))
    ap4_16_by_v = [[] for _ in range(16)]
    for m in ap4_16:
        for v in range(16):
            if (m >> v) & 1:
                ap4_16_by_v[v].append(m)

    # Enumerate all 4-AP-free subsets of Z_16 of size 7 or 8
    sets16 = []
    def dfs16(pos, mask, sz, need_min):
        if sz + (16 - pos) < need_min:
            return
        if pos == 16:
            if sz >= need_min:
                sets16.append(mask)
            return
        # try include pos
        ok = True
        nm = mask | (1 << pos)
        for q in ap4_16_by_v[pos]:
            if (nm & q) == q:
                ok = False
                break
        if ok:
            dfs16(pos + 1, nm, sz + 1, need_min)
        dfs16(pos + 1, mask, sz, need_min)

    dfs16(1, 1, 1, 7)
    # Canonicalize under AGL(1, Z_16)
    def canon16(m):
        best = m
        for u in range(1, 16, 2):
            for t in range(16):
                nm = 0
                for x in range(16):
                    if (m >> x) & 1:
                        nm |= 1 << ((u * x + t) % 16)
                if nm < best:
                    best = nm
        return best

    orbs16 = sorted(set(canon16(m) for m in sets16))
    print(f"Z_16 orbits of size 7..8: {len(orbs16)}")

    # For each orb16, find all valid odd cosets E1 in Z_32 of size 13 - |E0|
    # A mixed 4-AP in Z_32 has odd step d: (e0, o0, e1, o1) or (o0, e0, o1, e1)
    # i.e. 2 in even coset (at x, x+d mod 16) and 2 in odd coset (at x+(d-1)/2, x+(3d-1)/2 mod 16)
    # Wait: even=2x, odd=2y+1. Step 2k+1:
    #   start even 2x: 2x, 2(x+k)+1, 2(x+2k+1), 2(x+3k+1)+1
    #   start odd 2y+1: 2y+1, 2(y+k+1), 2(y+2k+1)+1, 2(y+3k+2)
    z32_size13 = set()
    enum_nodes = 0
    for e0 in orbs16:
        need1 = 13 - e0.bit_count()
        # Forbidden pairs in E1 induced by E0!
        forb_pairs = [0] * 16
        for x in range(16):
            for k in range(16):
                # even start: E0 has x and (x+2k+1)%16 -> E1 cannot have both (x+k)%16 and (x+3k+1)%16
                x2 = (x + 2 * k + 1) % 16
                if ((e0 >> x) & 1) and ((e0 >> x2) & 1):
                    y1 = (x + k) % 16
                    y2 = (x + 3 * k + 1) % 16
                    forb_pairs[y1] |= (1 << y2)
                    forb_pairs[y2] |= (1 << y1)
                # odd start: E0 has (x+k+1)%16 and (x+3k+2)%16 -> E1 cannot have both x and (x+2k+1)%16
                ex1 = (x + k + 1) % 16
                ex2 = (x + 3 * k + 2) % 16
                if ((e0 >> ex1) & 1) and ((e0 >> ex2) & 1):
                    y1 = x
                    y2 = (x + 2 * k + 1) % 16
                    forb_pairs[y1] |= (1 << y2)
                    forb_pairs[y2] |= (1 << y1)

        def dfs_e1(pos, mask, sz, forb):
            nonlocal enum_nodes
            enum_nodes += 1
            if sz == need1:
                # Build 32-bit mask
                full = 0
                for i in range(16):
                    if (e0 >> i) & 1:
                        full |= 1 << (2 * i)
                    if (mask >> i) & 1:
                        full |= 1 << (2 * i + 1)
                z32_size13.add(full)
                return
            avail = (((1 << 16) - 1) & ~((1 << pos) - 1) & ~forb).bit_count()
            if sz + avail < need1:
                return
            if pos == 16:
                return
            if not ((forb >> pos) & 1):
                # check Z_16 4-APs
                nm = mask | (1 << pos)
                ok = True
                for q in ap4_16_by_v[pos]:
                    if (nm & q) == q:
                        ok = False
                        break
                if ok:
                    dfs_e1(pos + 1, nm, sz + 1, forb | forb_pairs[pos])
            dfs_e1(pos + 1, mask, sz, forb)

        dfs_e1(0, 0, 0, 0)

    def canon32(m):
        best = m
        for u in range(1, 32, 2):
            for t in range(32):
                nm = 0
                for x in range(32):
                    if (m >> x) & 1:
                        nm |= 1 << ((u * x + t) % 32)
                if nm < best:
                    best = nm
        return best

    orbs32 = sorted(set(canon32(m) for m in z32_size13))
    print(f"Z_32 size-13 enumeration nodes={enum_nodes}, raw={len(z32_size13)}, AGL(1,Z_32) orbits={len(orbs32)}")

    # Now probe Binary Totalizer LRAT for the 32-var odd coset O (size >= 12) for all 78 orbits!
    ap4_32 = ap4_dedup(32, lambda a, b: (a + b) % 32)
    tree32 = build_ttree(10, [-(v + 1) for v in range(32)])
    _, tot32_cl, nv32 = tot_encode(tree32, 32 - 12, True, 32)
    tot_steps = 0
    max_steps = 0
    t0 = time.time()
    for idx, e_mask in enumerate(orbs32):
        # Mixed odd-step 4-APs in Z_64 induce pair bans in O (32 vars)!
        pair_cl = []
        seen_p = set()
        for x in range(32):
            for k in range(32):
                # even start 2x, step 2k+1: even at x, x+2k+1; odd at x+k, x+3k+1 (mod 32)
                if ((e_mask >> x) & 1) and ((e_mask >> ((x + 2 * k + 1) % 32)) & 1):
                    y1, y2 = (x + k) % 32, (x + 3 * k + 1) % 32
                    if y1 != y2:
                        p = (min(y1, y2), max(y1, y2))
                        if p not in seen_p:
                            seen_p.add(p)
                            pair_cl.append([-(p[0] + 1), -(p[1] + 1)])
                # odd start 2x+1, step 2k+1: odd at x, x+2k+1; even at x+k+1, x+3k+2 (mod 32)
                if ((e_mask >> ((x + k + 1) % 32)) & 1) and ((e_mask >> ((x + 3 * k + 2) % 32)) & 1):
                    y1, y2 = x, (x + 2 * k + 1) % 32
                    if y1 != y2:
                        p = (min(y1, y2), max(y1, y2))
                        if p not in seen_p:
                            seen_p.add(p)
                            pair_cl.append([-(p[0] + 1), -(p[1] + 1)])
        st, _ = count_trimmed_lrat(f"z64_o{idx}", ap4_32 + pair_cl + tot32_cl, nv32)
        assert st > 0, f"SAT on z64 orbit {idx}!"
        tot_steps += st
        max_steps = max(max_steps, st)
    print(f"Z_64 Binary Totalizer LRAT (nv={nv32}): {len(orbs32)} orbits, total={tot_steps:,} steps, avg={tot_steps/len(orbs32):.1f}, max={max_steps}, solve={time.time()-t0:.2f}s")


def probe_z8_sq():
    print("\n=== PROBE #10: Z_8 x Z_8 (alpha_4 = 28) ===")
    add = lambda a, b: ((a // 8 + b // 8) % 8) * 8 + ((a % 8 + b % 8) % 8)
    # Subgroup H = 2Z_8 x 2Z_8 (16 elems)
    H = [(2 * x) * 8 + (2 * y) for x in range(4) for y in range(4)]
    FREE48 = [i for i in range(64) if i not in H]
    aps = ap4_dedup(64, add)
    print(f"Z_8^2 unordered 4-APs = {len(aps)}")

    # Enumerate 4-AP-free subsets of Z_4^2 of size 8,9,10 up to AGL(2, Z_4)
    ap4_h = []
    for a in range(16):
        ax, ay = a // 4, a % 4
        for dx in range(4):
            for dy in range(4):
                pts = [((ax + t * dx) % 4) * 4 + ((ay + t * dy) % 4) for t in range(4)]
                if len(set(pts)) == 4:
                    ap4_h.append(sum(1 << p for p in pts))
    ap4_h = sorted(set(ap4_h))
    ap4_h_v = [[] for _ in range(16)]
    for m in ap4_h:
        for v in range(16):
            if (m >> v) & 1:
                ap4_h_v[v].append(m)

    # All GL(2, Z_4) matrices (order 96)
    gl24 = []
    for a in range(4):
        for b in range(4):
            for c in range(4):
                for d in range(4):
                    if ((a * d - b * c) % 4) in (1, 3):
                        gl24.append((a, b, c, d))

    sets_h = []
    def dfs_h(pos, mask, sz):
        if sz + (16 - pos) < 8:
            return
        if pos == 16:
            sets_h.append(mask)
            return
        nm = mask | (1 << pos)
        if all((nm & q) != q for q in ap4_h_v[pos]):
            dfs_h(pos + 1, nm, sz + 1)
        dfs_h(pos + 1, mask, sz)
    dfs_h(0, 0, 0)

    def canon_h(m):
        best = m
        for a, b, c, d in gl24:
            for tx in range(4):
                for ty in range(4):
                    nm = 0
                    for p in range(16):
                        if (m >> p) & 1:
                            x, y = p // 4, p % 4
                            nx = (a * x + b * y + tx) % 4
                            ny = (c * x + d * y + ty) % 4
                            nm |= 1 << (nx * 4 + ny)
                    if nm < best:
                        best = nm
        return best

    orbs = sorted(set(canon_h(m) for m in sets_h))
    print(f"Z_4^2 size 8..10 AGL(2,Z_4) orbits ({len(orbs)}): {[(m, m.bit_count()) for m in orbs]}")
    tree48 = build_ttree(10, [-(v + 1) for v in FREE48])
    tot_steps = 0
    for m in orbs:
        p = m.bit_count()
        units = [[(H[i] + 1) if ((m >> i) & 1) else -(H[i] + 1)] for i in range(16)]
        _, tot_cl, nv = tot_encode(tree48, 48 - (29 - p), True, 64)
        st, dt = count_trimmed_lrat(f"z8sq_m{m}", aps + units + tot_cl, nv)
        print(f"  Z_8^2 mask={m} (p={p}): nv={nv}, trimmed={st:,} ({dt:.2f}s)")
        tot_steps += st
    print(f"Z_8^2 TOTAL Binary Totalizer LRAT steps = {tot_steps:,}")


def probe_z4_z16():
    print("\n=== PROBE #11: Z_4 x Z_16 (alpha_4 = 28) ===")
    add = lambda a, b: ((a // 16 + b // 16) % 4) * 16 + ((a % 16 + b % 16) % 16)
    # Subgroup H = 2Z_4 x 2Z_16 (16 elems, isomorphic to Z_2 x Z_8)
    H = [(2 * x) * 16 + (2 * y) for x in range(2) for y in range(8)]
    FREE48 = [i for i in range(64) if i not in H]
    aps = ap4_dedup(64, add)
    print(f"Z_4xZ_16 unordered 4-APs = {len(aps)}")

    ap4_h = []
    for a in range(16):
        ax, ay = a // 8, a % 8
        for dx in range(2):
            for dy in range(8):
                pts = [((ax + t * dx) % 2) * 8 + ((ay + t * dy) % 8) for t in range(4)]
                if len(set(pts)) == 4:
                    ap4_h.append(sum(1 << p for p in pts))
    ap4_h = sorted(set(ap4_h))
    ap4_h_v = [[] for _ in range(16)]
    for m in ap4_h:
        for v in range(16):
            if (m >> v) & 1:
                ap4_h_v[v].append(m)

    # Automorphisms of Z_4 x Z_16 restricted to H = 2Z_4 x 2Z_16:
    # f(x, y) = (a*x + b*y, c*x + d*y) where a in {1,3}, b in {0,1,2,3}, c in {0,4,8,12}, d odd in Z_16
    # On 2Z_4 x 2Z_16 (x2 in Z_2, y2 in Z_8):
    # (2x2, 2y2) -> (2(a*x2 + b*y2) mod 4, 2(c*x2 + d*y2) mod 16) = (x2 + b*y2 mod 2, (c/2)*x2 + d*y2 mod 8)
    # where c/2 in {0, 4} (so c2 = 4*e, e in {0,1})!
    auts_h = []
    for b in (0, 1):
        for e in (0, 1):
            for d in (1, 3, 5, 7):
                tab = [(( (p // 8 + b * (p % 8)) % 2 ) * 8 + ( (4 * e * (p // 8) + d * (p % 8)) % 8 )) for p in range(16)]
                if len(set(tab)) == 16:
                    auts_h.append(tab)

    sets_h = []
    def dfs_h(pos, mask, sz):
        if sz + (16 - pos) < 8:
            return
        if pos == 16:
            sets_h.append(mask)
            return
        nm = mask | (1 << pos)
        if all((nm & q) != q for q in ap4_h_v[pos]):
            dfs_h(pos + 1, nm, sz + 1)
        dfs_h(pos + 1, mask, sz)
    dfs_h(0, 0, 0)

    def canon_h(m):
        best = m
        for tab in auts_h:
            for tx in range(2):
                for ty in range(8):
                    nm = 0
                    for p in range(16):
                        if (m >> p) & 1:
                            q = tab[p]
                            nx = (q // 8 + tx) % 2
                            ny = (q % 8 + ty) % 8
                            nm |= 1 << (nx * 8 + ny)
                    if nm < best:
                        best = nm
        return best

    orbs = sorted(set(canon_h(m) for m in sets_h))
    print(f"Z_2xZ_8 size 8..10 Aut(Z_4xZ_16)-orbits ({len(orbs)}): {[(m, m.bit_count()) for m in orbs]}")
    tree48 = build_ttree(10, [-(v + 1) for v in FREE48])
    tot_steps = 0
    for m in orbs:
        p = m.bit_count()
        units = [[(H[i] + 1) if ((m >> i) & 1) else -(H[i] + 1)] for i in range(16)]
        _, tot_cl, nv = tot_encode(tree48, 48 - (29 - p), True, 64)
        st, dt = count_trimmed_lrat(f"z4z16_m{m}", aps + units + tot_cl, nv)
        print(f"  Z_4xZ_16 mask={m} (p={p}): nv={nv}, trimmed={st:,} ({dt:.2f}s)")
        tot_steps += st
    print(f"Z_4xZ_16 TOTAL Binary Totalizer LRAT steps = {tot_steps:,}")


if __name__ == "__main__":
    probe_z64()
    probe_z8_sq()
    probe_z4_z16()
