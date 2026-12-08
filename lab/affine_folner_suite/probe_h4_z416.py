#!/usr/bin/env python3
"""Measure tightened subgroup-bound LRAT sizes for H_4 <= 32 and Z_4 x Z_16 <= 26."""
from __future__ import annotations

import subprocess
import time
from itertools import combinations
from pathlib import Path
from pysat.solvers import Cadical195

WORK = Path(Path.home() / '.gemini' / 'antigravity' / 'brain' / '2646deac-2557-4797-9909-77a8c58fc778' / 'scratch' / 'lrat_work')
WORK.mkdir(parents=True, exist_ok=True)


def win_to_wsl(p: Path) -> str:
    s = str(p.resolve())
    return f"/mnt/{s[0].lower()}{s[2:].replace(chr(92), '/')}"


def sinz_at_most(lits, k, aux_base):
    n = len(lits)
    if k >= n:
        return [], aux_base
    if k == 0:
        return [[-l] for l in lits], aux_base
    cl = []
    def s(i, j): return aux_base + i * k + j + 1
    cl.append([-lits[0], s(0, 0)])
    for j in range(1, k):
        cl.append([-s(0, j)])
    for i in range(1, n - 1):
        cl.append([-lits[i], s(i, 0)])
        cl.append([-s(i - 1, 0), s(i, 0)])
        for j in range(1, k):
            cl.append([-lits[i], -s(i - 1, j - 1), s(i, j)])
            cl.append([-s(i - 1, j), s(i, j)])
        cl.append([-lits[i], -s(i - 1, k - 1)])
    cl.append([-lits[n - 1], -s(n - 2, k - 1)])
    return cl, aux_base + (n - 1) * k


def sinz_at_least(vars_1idx, m, aux_base):
    return sinz_at_most([-v for v in vars_1idx], len(vars_1idx) - m, aux_base)


def ap4_tuples(n, mul):
    seen = set()
    res = []
    for a in range(n):
        for g in range(n):
            t0 = a
            t1 = mul(t0, g)
            t2 = mul(t1, g)
            t3 = mul(t2, g)
            if t0 < t3 and len({t0, t1, t2, t3}) == 4:
                key = tuple(sorted((t0, t1, t2, t3)))
                if key not in seen:
                    seen.add(key)
                    res.append(key)
    return res


def project_clauses(tuples, fixed_map, var_map):
    cl = []
    seen = set()
    for tup in tuples:
        rem = []
        sat = False
        for x in tup:
            if x in fixed_map:
                if fixed_map[x] == 0:
                    sat = True
                    break
            else:
                rem.append(-var_map[x])
        if sat:
            continue
        key = tuple(sorted(set(rem)))
        if key not in seen:
            seen.add(key)
            cl.append(list(key))
    return cl


def canon_mask(mask, perms):
    best = mask
    for p in perms:
        nm = 0
        mm = mask
        while mm:
            lb = mm & -mm
            nm |= 1 << p[lb.bit_length() - 1]
            mm ^= lb
        if nm < best:
            best = nm
    return best


def lrat_size(nvars, clauses):
    if any(len(c) == 0 for c in clauses):
        return True, 1
    with Cadical195(bootstrap_with=clauses, with_proof=True) as s:
        if s.solve():
            return False, 0
        proof = s.get_proof()
    cnf_p, drat_p, lrat_p = WORK / "p3.cnf", WORK / "p3.drat", WORK / "p3.lrat"
    with open(cnf_p, "w", newline="\n") as f:
        f.write(f"p cnf {nvars} {len(clauses)}\n")
        for c in clauses:
            f.write(" ".join(map(str, c)) + " 0\n")
    with open(drat_p, "w", newline="\n") as f:
        for line in proof:
            f.write(line + "\n")
    r2 = subprocess.run(
        ["wsl", "-d", "Ubuntu", "--", "/root/sat42/drat-trim",
         win_to_wsl(cnf_p), win_to_wsl(drat_p), "-L", win_to_wsl(lrat_p)],
        capture_output=True, text=True,
    )
    assert r2.returncode == 0
    return True, sum(1 for _ in open(lrat_p))


def main():
    # === H_4 <= 32 via 9 Z_4^2 orbits PLUS |C_0|+|C_2|<=18 & |C_1|+|C_3|<=18 ===
    t0 = time.time()
    def mul_H4(u, v):
        x1, y1, z1 = u // 16, (u // 4) % 4, u % 4
        x2, y2, z2 = v // 16, (v // 4) % 4, v % 4
        return ((x1 + x2) % 4) * 16 + ((y1 + y2) % 4) * 4 + ((z1 + z2 + x1 * y2) % 4)
    ap_h4 = ap4_tuples(64, mul_H4)
    stab_perms = [
        [(((d * (u // 4) + dy) % 4) * 4 + ((a * d * (u % 4) + e * (u // 4) + dz) % 4)) for u in range(16)]
        for a in [1, 3] for d in [1, 3] for e in range(4) for dy in range(4) for dz in range(4)
    ]
    ap44 = ap4_tuples(16, lambda u, v: (((u // 4) + (v // 4)) % 4) * 4 + ((u + v) % 4))
    def ok16(mask): return all(not all((mask >> x) & 1 for x in t) for t in ap44)
    vmap48 = {16 + i: i + 1 for i in range(48)}
    tot = 0
    maxs = 0
    for sz0 in [10, 9]:
        orbs = sorted({
            canon_mask(sum(1 << i for i in comb), stab_perms)
            for comb in combinations(range(16), sz0)
            if ok16(sum(1 << i for i in comb))
        })
        for idx, orb in enumerate(orbs):
            fmap = {i: ((orb >> i) & 1) for i in range(16)}
            cl = project_clauses(ap_h4, fmap, vmap48)
            sc, nv = sinz_at_least(list(range(1, 49)), 33 - sz0, 48)
            u_c2, nv = sinz_at_most(list(range(17, 33)), min(sz0, 18 - sz0), nv)
            u_c13, nv = sinz_at_most(list(range(1, 17)) + list(range(33, 49)), 18, nv)
            u_c1, nv = sinz_at_most(list(range(1, 17)), sz0, nv)
            u_c3, nv = sinz_at_most(list(range(33, 49)), sz0, nv)
            ok, sz = lrat_size(nv, cl + sc + u_c2 + u_c13 + u_c1 + u_c3)
            assert ok
            tot += sz
            maxs = max(maxs, sz)
            print(f"  H_4 sz0={sz0} orb#{idx}: lrat={sz}", flush=True)
    print(f"[H_4] TOTAL LRAT across 9 orbits = {tot}, max={maxs} ({time.time()-t0:.2f}s)", flush=True)

    # === Z_4 x Z_16 <= 26 via 4 cosets of Z_2 x Z_8 ===
    t0 = time.time()
    mul_Z4x16 = lambda u, v: (((u // 16) + (v // 16)) % 4) * 16 + ((u + v) % 16)
    mul_Z2x8 = lambda u, v: (((u // 8) + (v // 8)) % 2) * 8 + ((u + v) % 8)
    ap_z416 = ap4_tuples(64, mul_Z4x16)
    ap_z28 = ap4_tuples(16, mul_Z2x8)
    def ok_z28(mask): return all(not all((mask >> x) & 1 for x in t) for t in ap_z28)
    cosets_416 = [[((2 * a + p) * 16 + (2 * b + q)) for a in range(2) for b in range(8)] for p in range(2) for q in range(2)]
    perms_z28 = []
    for d in [0, 1]:
        for e in [0, 1]:
            for f in [1, 3, 5, 7]:
                for da in [0, 1]:
                    for db in range(8):
                        perms_z28.append([(((u // 8 + d * (u % 8) + da) % 2) * 8 + ((4 * e * (u // 8) + f * (u % 8) + db) % 8)) for u in range(16)])
    vmap_416 = {}
    iv = 1
    for b in range(1, 4):
        for elem in cosets_416[b]:
            vmap_416[elem] = iv
            iv += 1
    tot = 0
    maxs = 0
    cnt = 0
    for sz0 in [10, 9, 8, 7]:
        orbs = sorted({
            canon_mask(sum(1 << i for i in comb), perms_z28)
            for comb in combinations(range(16), sz0)
            if ok_z28(sum(1 << i for i in comb))
        })
        cnt += len(orbs)
        sub_tot = 0
        for orb in orbs:
            fmap = {cosets_416[0][i]: ((orb >> i) & 1) for i in range(16)}
            cl = project_clauses(ap_z416, fmap, vmap_416)
            sc, nv = sinz_at_least(list(range(1, 49)), 27 - sz0, 48)
            u1, nv = sinz_at_most(list(range(1, 17)), min(sz0, 16 - sz0), nv)
            u2, nv = sinz_at_most(list(range(17, 33)), min(sz0, 16 - sz0), nv)
            u3, nv = sinz_at_most(list(range(33, 49)), sz0, nv)
            u_q1, nv = sinz_at_most(list(range(1, 17)) + list(range(33, 49)), 16, nv)
            u_p1, nv = sinz_at_most(list(range(17, 49)), 16, nv)
            ok, sz = lrat_size(nv, cl + sc + u1 + u2 + u3 + u_q1 + u_p1)
            assert ok
            sub_tot += sz
            tot += sz
            maxs = max(maxs, sz)
        print(f"  Z_4xZ_16 (Z_2xZ_8 split) |C00|={sz0}: {len(orbs):3d} orbs -> lrat={sub_tot}", flush=True)
    print(f"[Z_4xZ_16] TOTAL LRAT across {cnt} orbs = {tot}, max={maxs} ({time.time()-t0:.2f}s)", flush=True)


if __name__ == "__main__":
    main()
