#!/usr/bin/env python3
"""Probe exact coset-orbit + CaDiCaL/drat-trim LRAT sizes for the 5 remaining Order-64 groups:
  1. Z_4^3      <= 36  (1 unique Z_4^2 orbit of size 10!)
  2. H_4        <= 32  (Z_4^2 orbits of size 9, 10 under Stab_{Aut(H_4)}(x=0))
  3. Z_64       <= 24  (direct sym-broken vs Z_32 size-13 78 orbits)
  4. Z_4 x Z_16 <= 26  (direct sym-broken vs Z_16 orbits of size 7, 8)
  5. Z_8 x Z_8  <= 28  (direct sym-broken vs Z_4^2 orbits of size 8, 9, 10)
Run inside WSL Ubuntu where /root/sat42/drat-trim and /root/sat42/lrat-check live.
"""
from __future__ import annotations

import os
import subprocess
import tempfile
import time
from pathlib import Path


def sinz_at_least(n: int, m: int, aux_base: int) -> tuple[list[list[int]], int]:
    """Exact match to LeanLRAT.sinzAtLeastVars (List.range n) m n (1-indexed DIMACS)."""
    # At least m of x_1..x_n  <=>  at most k = n - m of (-x_1)..(-x_n)
    k = n - m
    lits = [-(i + 1) for i in range(n)]
    clauses: list[list[int]] = []
    if k == 0:
        for l in lits:
            clauses.append([-l])
        return clauses, aux_base
    if k >= n:
        return [], aux_base

    def s(i: int, j: int) -> int:
        return aux_base + i * k + j + 1

    # row 0
    clauses.append([-lits[0], s(0, 0)])
    for j in range(1, k):
        clauses.append([-s(0, j)])
    # mid rows i = 1..n-2
    for i in range(1, n - 1):
        clauses.append([-lits[i], s(i, 0)])
        clauses.append([-s(i - 1, 0), s(i, 0)])
        for j in range(1, k):
            clauses.append([-lits[i], -s(i - 1, j - 1), s(i, j)])
            clauses.append([-s(i - 1, j), s(i, j)])
        clauses.append([-lits[i], -s(i - 1, k - 1)])
    # last row
    clauses.append([-lits[n - 1], -s(n - 2, k - 1)])
    return clauses, aux_base + (n - 1) * k


def group_ap4_clauses(n: int, mul) -> list[list[int]]:
    """Exact match to LeanLRAT.groupAP4Clauses (t0 < t3, 1-indexed DIMACS)."""
    cl: list[list[int]] = []
    for a in range(n):
        for g in range(n):
            t0 = a
            t1 = mul(t0, g)
            t2 = mul(t1, g)
            t3 = mul(t2, g)
            if t0 < t3 and len({t0, t1, t2, t3}) == 4:
                cl.append([-(t0 + 1), -(t1 + 1), -(t2 + 1), -(t3 + 1)])
    return cl


def win_to_wsl(p: Path) -> str:
    s = str(p.resolve())
    drive = s[0].lower()
    rest = s[2:].replace("\\", "/")
    return f"/mnt/{drive}{rest}"


def run_cadical_lrat(num_vars: int, clauses: list[list[int]], label: str, timeout: int = 30) -> tuple[bool, int, int, float]:
    """Run pysat Cadical195 (Windows) + WSL drat-trim + WSL lrat-check."""
    from pysat.solvers import Cadical195
    t0 = time.time()
    work = Path(Path.home() / '.gemini' / 'antigravity' / 'brain' / '2646deac-2557-4797-9909-77a8c58fc778' / 'scratch' / 'lrat_work')
    work.mkdir(parents=True, exist_ok=True)
    cnf_p = work / "in.cnf"
    drat_p = work / "out.drat"
    lrat_p = work / "out.lrat"
    with open(cnf_p, "w", encoding="utf-8", newline="\n") as f:
        f.write(f"p cnf {num_vars} {len(clauses)}\n")
        for c in clauses:
            f.write(" ".join(map(str, c)) + " 0\n")
    with Cadical195(bootstrap_with=clauses, with_proof=True) as s:
        sat = s.solve()
        if sat:
            print(f"  {label:34s}: SAT! (unexpected)", flush=True)
            return False, 0, 0, time.time() - t0
        proof = s.get_proof()
    with open(drat_p, "w", encoding="utf-8", newline="\n") as f:
        for line in proof:
            f.write(line + "\n")
    drat_lines = len(proof)
    w_cnf, w_drat, w_lrat = win_to_wsl(cnf_p), win_to_wsl(drat_p), win_to_wsl(lrat_p)
    r2 = subprocess.run(["wsl", "-d", "Ubuntu", "--", "/root/sat42/drat-trim", w_cnf, w_drat, "-L", w_lrat],
                        capture_output=True, text=True, timeout=timeout)
    if r2.returncode != 0:
        raise RuntimeError(f"drat-trim failed for {label}: {r2.stdout[-200:]} {r2.stderr[-200:]}")
    r3 = subprocess.run(["wsl", "-d", "Ubuntu", "--", "/root/sat42/lrat-check", w_cnf, w_lrat],
                        capture_output=True, text=True, timeout=timeout)
    if r3.returncode != 0:
        raise RuntimeError(f"lrat-check failed for {label}: {r3.stdout[-200:]}")
    lrat_lines = sum(1 for _ in open(lrat_p, encoding="utf-8"))
    dt = time.time() - t0
    print(f"  {label:34s}: UNSAT | vars={num_vars:4d} cl={len(clauses):5d} | drat={drat_lines:7d} -> lrat={lrat_lines:6d} | {dt:.2f}s", flush=True)
    return True, drat_lines, lrat_lines, dt


def main():
    # 1. Z_4^3 <= 36 with canonical C_0 = E_0 (THE UNIQUE 10-element 4-AP-free subset of Z_4^2!)
    mul_Z4_3 = lambda u, v: (((u // 16) + (v // 16)) % 4) * 16 + ((((u // 4) % 4) + ((v // 4) % 4)) % 4) * 4 + ((u + v) % 4)
    # Canonical 10-element mask in Z_4^2 from Order64Abelian.lean: 0xee4b
    E0 = 0xee4b
    assert bin(E0).count("1") == 10
    ap_Z4_3 = group_ap4_clauses(64, mul_Z4_3)
    sinz_37, nvars_37 = sinz_at_least(64, 37, 64)
    fix_E0 = [[(i + 1) if ((E0 >> i) & 1) else -(i + 1)] for i in range(16)]
    run_cadical_lrat(nvars_37, ap_Z4_3 + sinz_37 + fix_E0, "Z_4^3 >= 37 (C0 = unique E0)")

    # 2. H_4 <= 32: find orbits of size 9 and 10 in Z_4^2 under Stab_{Aut(H_4)}(x=0)!
    # Elements of H_4: u = x*16 + y*4 + z, mul: (x1+x2, y1+y2, z1+z2+x1*y2)
    def mul_H4(u, v):
        x1, y1, z1 = u // 16, (u // 4) % 4, u % 4
        x2, y2, z2 = v // 16, (v // 4) % 4, v % 4
        return ((x1 + x2) % 4) * 16 + ((y1 + y2) % 4) * 4 + ((z1 + z2 + x1 * y2) % 4)

    # Automorphisms of H_4 preserving B = {x=0}:
    # (x, y, z) -> (a*x, d*y + c*x, a*d*z + e*y + f*x + a*c*x*(x-1)/2) -- check on x=0:
    # (0, y, z) -> (0, d*y, a*d*z + e*y) with a, d in {1, 3}, e in {0,1,2,3}, plus translation (0, dy, dz)!
    # Wait: verify each map is an EXACT group automorphism of H_4!
    stab_perms_16 = []
    for a in [1, 3]:
        for d in [1, 3]:
            for e in [0, 1, 2, 3]:
                for dy in range(4):
                    for dz in range(4):
                        # Check map phi(x,y,z) = (a*x, d*y, a*d*z + e*y) composed with left-mul by (0, dy, dz)
                        # Wait: left-mul by (0, dy, dz) sends (x, y, z) -> (x, y+dy, z+dz), which IS a 4-AP-preserving bijection!
                        p16 = [(((d * (u // 4) + dy) % 4) * 4 + ((a * d * (u % 4) + e * (u // 4) + dz) % 4)) for u in range(16)]
                        stab_perms_16.append(p16)

    # Enumerate all 10-element and 9-element 4-AP-free subsets of Z_4^2
    mul_Z4xZ4 = lambda u, v: (((u // 4) + (v // 4)) % 4) * 4 + ((u + v) % 4)
    ap44 = group_ap4_clauses(16, mul_Z4xZ4)
    def is_ap4free_16(mask):
        for c in ap44:
            if all((mask >> (-l - 1)) & 1 for l in c):
                return False
        return True
    def canon16(mask, perms):
        best = mask
        for p in perms:
            nm = 0
            for i in range(16):
                if (mask >> i) & 1:
                    nm |= 1 << p[i]
            if nm < best: best = nm
        return best

    orbs_H4 = {}
    for sz in [10, 9]:
        from itertools import combinations
        orbs = set()
        for comb in combinations(range(16), sz):
            m = sum(1 << i for i in comb)
            if is_ap4free_16(m):
                orbs.add(canon16(m, stab_perms_16))
        orbs_H4[sz] = sorted(orbs)
        print(f"H_4 coset C_0 (Z_4^2) size {sz}: {len(orbs_H4[sz])} orbits under Stab_Aut(H_4)", flush=True)

    ap_H4 = group_ap4_clauses(64, mul_H4)
    sinz_33, nvars_33 = sinz_at_least(64, 33, 64)
    tot_h4_lrat = 0
    for sz in [10, 9]:
        for idx, orb in enumerate(orbs_H4[sz]):
            fix_C0 = [[(i + 1) if ((orb >> i) & 1) else -(i + 1)] for i in range(16)]
            # Also for sz == 9, we can assume max coset size <= 9 (add atmost 9 on C_1, C_2, C_3? Not even needed if fast!)
            _, _, lrat_n, _ = run_cadical_lrat(nvars_33, ap_H4 + sinz_33 + fix_C0, f"H_4 >= 33 (|C0|={sz} orb#{idx})")
            tot_h4_lrat += lrat_n
    print(f"TOTAL H_4 LRAT across all {len(orbs_H4[10])+len(orbs_H4[9])} orbits = {tot_h4_lrat}", flush=True)

    # 3. Z_64 <= 24: test direct with 0 in S (and 1 in S or not)
    mul_Z64 = lambda u, v: (u + v) % 64
    ap_Z64 = group_ap4_clauses(64, mul_Z64)
    sinz_25, nvars_25 = sinz_at_least(64, 25, 64)
    run_cadical_lrat(nvars_25, ap_Z64 + sinz_25 + [[1]], "Z_64 >= 25 (0 in S)", timeout=60)

    # 4. Z_4 x Z_16 <= 26: test direct with 0 in S
    mul_Z4xZ16 = lambda u, v: (((u // 16) + (v // 16)) % 4) * 16 + ((u + v) % 16)
    ap_Z4x16 = group_ap4_clauses(64, mul_Z4xZ16)
    sinz_27, nvars_27 = sinz_at_least(64, 27, 64)
    run_cadical_lrat(nvars_27, ap_Z4x16 + sinz_27 + [[1]], "Z_4xZ_16 >= 27 (0 in S)", timeout=60)

    # 5. Z_8 x Z_8 <= 28: test direct with 0 in S
    mul_Z8xZ8 = lambda u, v: (((u // 8) + (v // 8)) % 8) * 8 + ((u + v) % 8)
    ap_Z8x8 = group_ap4_clauses(64, mul_Z8xZ8)
    sinz_29, nvars_29 = sinz_at_least(64, 29, 64)
    run_cadical_lrat(nvars_29, ap_Z8x8 + sinz_29 + [[1]], "Z_8xZ_8 >= 29 (0 in S)", timeout=60)


if __name__ == "__main__":
    main()
