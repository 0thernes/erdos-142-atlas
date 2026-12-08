#!/usr/bin/env python3
"""Generate exact verified LRAT certificates for:
  1. Z_8 x Z_8 <= 28 (11 AGL(2, Z_4) coset orbits, 48-var projected CNF, ~5,515 LRAT lines total)
  2. Z_32 antipodal-free <= 11 (exact ingredient for alpha_4(Q_64) = 13 + 11 = 24!)
Saves DIMACS .cnf + trimmed .lrat + manifest.json under lab/affine_folner_suite/certs/order64/
and verifies EVERY certificate with WSL /root/sat42/lrat-check.
"""
from __future__ import annotations

import json
import subprocess
import time
from pathlib import Path
from pysat.solvers import Cadical195

ROOT = Path(__file__).resolve().parent
CERT_DIR = ROOT / "certs" / "order64"
WORK = Path(Path.home() / '.gemini' / 'antigravity' / 'brain' / '2646deac-2557-4797-9909-77a8c58fc778' / 'scratch' / 'lrat_work')


def win_to_wsl(p: Path) -> str:
    s = str(p.resolve())
    return f"/mnt/{s[0].lower()}{s[2:].replace(chr(92), '/')}"


def sinz_at_most_lits(lits: list[int], k: int, aux_base: int) -> tuple[list[list[int]], int]:
    """Exact match to LeanLRAT.sinzAtMostLits lits k aux_base."""
    n = len(lits)
    if n == 0 or k >= n:
        return [], aux_base
    if k == 0:
        return [[-l] for l in lits], aux_base
    clauses: list[list[int]] = []

    def s(i: int, j: int) -> int:
        return aux_base + i * k + j + 1

    clauses.append([-lits[0], s(0, 0)])
    for j in range(1, k):
        clauses.append([-s(0, j)])
    for i in range(1, n - 1):
        clauses.append([-lits[i], s(i, 0)])
        clauses.append([-s(i - 1, 0), s(i, 0)])
        for j in range(1, k):
            clauses.append([-lits[i], -s(i - 1, j - 1), s(i, j)])
            clauses.append([-s(i - 1, j), s(i, j)])
        clauses.append([-lits[i], -s(i - 1, k - 1)])
    clauses.append([-lits[n - 1], -s(n - 2, k - 1)])
    return clauses, aux_base + (n - 1) * k


def sinz_at_least_vars(vars_list: list[int], m: int, aux_base: int) -> tuple[list[list[int]], int]:
    """Exact match to LeanLRAT.sinzAtLeastVars: at least m of vars_list <=> at most (n - m) of (-v)."""
    n = len(vars_list)
    if m <= 0:
        return [], aux_base
    if m > n:
        return [[]], aux_base
    return sinz_at_most_lits([-v for v in vars_list], n - m, aux_base)


def group_ap4_clauses_raw(n: int, mul) -> list[list[int]]:
    """Exact match to LeanLRAT.groupAP4Clauses (t0 < t3, 4 distinct, 1-indexed DIMACS)."""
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


def solve_and_lrat(num_vars: int, clauses: list[list[int]], cnf_out: Path, lrat_out: Path, label: str) -> dict:
    t0 = time.time()
    WORK.mkdir(parents=True, exist_ok=True)
    cnf_out.parent.mkdir(parents=True, exist_ok=True)
    drat_p = WORK / "tmp.drat"
    with open(cnf_out, "w", encoding="utf-8", newline="\n") as f:
        f.write(f"p cnf {num_vars} {len(clauses)}\n")
        for c in clauses:
            f.write(" ".join(map(str, c)) + " 0\n")
    with Cadical195(bootstrap_with=clauses, with_proof=True) as s:
        sat = s.solve()
        if sat:
            raise RuntimeError(f"UNEXPECTED SAT for {label}!")
        proof = s.get_proof()
    with open(drat_p, "w", encoding="utf-8", newline="\n") as f:
        for line in proof:
            f.write(line + "\n")
    r2 = subprocess.run(
        ["wsl", "-d", "Ubuntu", "--", "/root/sat42/drat-trim", win_to_wsl(cnf_out), win_to_wsl(drat_p), "-L", win_to_wsl(lrat_out)],
        capture_output=True, text=True, timeout=60,
    )
    if r2.returncode != 0:
        raise RuntimeError(f"drat-trim failed for {label}: {r2.stdout[-300:]} {r2.stderr[-300:]}")
    r3 = subprocess.run(
        ["wsl", "-d", "Ubuntu", "--", "/root/sat42/lrat-check", win_to_wsl(cnf_out), win_to_wsl(lrat_out)],
        capture_output=True, text=True, timeout=60,
    )
    if r3.returncode != 0:
        raise RuntimeError(f"lrat-check failed for {label}: {r3.stdout[-300:]}")
    lrat_lines = sum(1 for _ in open(lrat_out, encoding="utf-8"))
    dt = time.time() - t0
    print(f"  {label:30s}: UNSAT | vars={num_vars:4d} cl={len(clauses):5d} | drat={len(proof):6d} -> lrat={lrat_lines:5d} | {dt:.2f}s", flush=True)
    return {
        "label": label,
        "num_vars": num_vars,
        "num_clauses": len(clauses),
        "drat_steps": len(proof),
        "lrat_steps": lrat_lines,
        "cnf": str(cnf_out.relative_to(ROOT)),
        "lrat": str(lrat_out.relative_to(ROOT)),
    }


def enumerate_z4x4_orbits() -> list[tuple[int, int]]:
    """All AGL(2, Z_4) canonical orbits of 4-AP-free subsets of Z_4^2 of sizes 8, 9, 10."""
    # Precompute 4-AP masks on Z_4^2 (idx = 4*x + y)
    ap4_masks = set()
    for x in range(4):
        for y in range(4):
            for dx in range(4):
                for dy in range(4):
                    pts = {4 * ((x + t * dx) % 4) + ((y + t * dy) % 4) for t in range(4)}
                    if len(pts) == 4:
                        m = 0
                        for p in pts:
                            m |= 1 << p
                        ap4_masks.add(m)
    ap4_list = sorted(ap4_masks)

    # AGL(2, Z_4): (x,y) -> (a*x+b*y+tx, c*x+d*y+ty) mod 4 with (a*d - b*c) odd
    perms = []
    for a in range(4):
        for b in range(4):
            for c in range(4):
                for d in range(4):
                    if ((a * d - b * c) % 2) == 1:
                        for tx in range(4):
                            for ty in range(4):
                                perm = [4 * ((a * (i // 4) + b * (i % 4) + tx) % 4) + ((c * (i // 4) + d * (i % 4) + ty) % 4) for i in range(16)]
                                perms.append(perm)

    def apply_perm(mask: int, perm: list[int]) -> int:
        out = 0
        for i in range(16):
            if (mask >> i) & 1:
                out |= 1 << perm[i]
        return out

    def canon(mask: int) -> int:
        return min(apply_perm(mask, p) for p in perms)

    orbits: dict[int, int] = {}
    for mask in range(1 << 16):
        sz = mask.bit_count()
        if sz < 8:
            continue
        if any((mask & ap) == ap for ap in ap4_list):
            continue
        cm = canon(mask)
        orbits[cm] = sz
    return sorted(((sz, m) for m, sz in orbits.items()), key=lambda t: (-t[0], t[1]))


def project_z8x8_clauses(mask_c00: int, c00_sz: int) -> tuple[int, list[list[int]]]:
    """Projected 48-variable CNF for Z_8 x Z_8 >= 29 given C_00 = mask_c00 and |C_p| <= c00_sz.
    Coset indexing (matches Order64Abelian.Z8xZ8: idx = 8*x + y):
      C_00 = {(2a, 2b)} -> fixed by mask_c00 (bit 4*a + b)
      Remaining 48 elements in order:
        vars 1..16:  C_01 = {(2a, 2b+1)} (var = 1 + 4*a + b)
        vars 17..32: C_10 = {(2a+1, 2b)} (var = 17 + 4*a + b)
        vars 33..48: C_11 = {(2a+1, 2b+1)} (var = 33 + 4*a + b)
    """
    # Map element (x, y) -> 0 (fixed false), -1 (fixed true), or 1..48 (free var)
    var_of = {}
    for x in range(8):
        for y in range(8):
            a, p = divmod(x, 2)
            b, q = divmod(y, 2)
            if p == 0 and q == 0:
                bit = 4 * a + b
                var_of[8 * x + y] = -1 if ((mask_c00 >> bit) & 1) else 0
            elif p == 0 and q == 1:
                var_of[8 * x + y] = 1 + 4 * a + b
            elif p == 1 and q == 0:
                var_of[8 * x + y] = 17 + 4 * a + b
            else:
                var_of[8 * x + y] = 33 + 4 * a + b

    def mul_z8x8(u: int, v: int) -> int:
        return 8 * ((u // 8 + v // 8) % 8) + ((u % 8 + v % 8) % 8)

    clauses: list[list[int]] = []
    # 1. Projected 4-AP clauses (EXACT order of groupAP4Clauses filtered by C_00 assignment!)
    for a in range(64):
        for g in range(64):
            t0 = a
            t1 = mul_z8x8(t0, g)
            t2 = mul_z8x8(t1, g)
            t3 = mul_z8x8(t2, g)
            if t0 < t3 and len({t0, t1, t2, t3}) == 4:
                vs = [var_of[t0], var_of[t1], var_of[t2], var_of[t3]]
                if 0 in vs:
                    continue  # already satisfied!
                free = [-v for v in vs if v > 0]
                clauses.append(free)

    # 2. Cardinality: total in C_01 + C_10 + C_11 >= 29 - c00_sz
    need = 29 - c00_sz
    c_tot, aux = sinz_at_least_vars(list(range(1, 49)), need, 48)
    clauses.extend(c_tot)
    # 3. Max-coset symmetry caps: |C_01| <= c00_sz, |C_10| <= c00_sz, |C_11| <= c00_sz
    for start in [1, 17, 33]:
        c_cap, aux = sinz_at_most_lits(list(range(start, start + 16)), c00_sz, aux)
        clauses.extend(c_cap)
    return aux, clauses


def main() -> None:
    manifest: dict = {"z32_antipodal_free": {}, "z8x8_orbits": []}

    # 1. Z_32 antipodal-free <= 11 (exact ingredient for Q_64 = 24!)
    print("=== [1] Generating LRAT for Z_32 antipodal-free >= 12 (closes Q_64 = 24!) ===")
    mul_z32 = lambda u, v: (u + v) % 32
    ap_z32 = group_ap4_clauses_raw(32, mul_z32)
    anti_z32 = [[-(i + 1), -(i + 17)] for i in range(16)]
    card_z32, nvars_z32 = sinz_at_least_vars(list(range(1, 33)), 12, 32)
    z32_info = solve_and_lrat(
        nvars_z32,
        ap_z32 + anti_z32 + card_z32,
        CERT_DIR / "q64_z32_anti" / "z32_anti_ge12.cnf",
        CERT_DIR / "q64_z32_anti" / "z32_anti_ge12.lrat",
        "Z_32 antipodal-free >= 12",
    )
    manifest["z32_antipodal_free"] = z32_info

    # 2. Z_8 x Z_8 <= 28 across all 11 AGL(2, Z_4) orbits!
    print("=== [2] Generating LRAT for Z_8 x Z_8 >= 29 (11 AGL(2, Z_4) orbits) ===")
    orbits = enumerate_z4x4_orbits()
    print(f"Found {len(orbits)} AGL(2, Z_4) orbits of size >= 8: {[(sz, hex(m)) for sz, m in orbits]}")
    total_lrat = 0
    for idx, (sz, mask) in enumerate(orbits):
        nvars, cls = project_z8x8_clauses(mask, sz)
        info = solve_and_lrat(
            nvars, cls,
            CERT_DIR / "z8x8" / f"orbit_{idx:02d}_sz{sz}_{mask:04x}.cnf",
            CERT_DIR / "z8x8" / f"orbit_{idx:02d}_sz{sz}_{mask:04x}.lrat",
            f"Z_8^2 orb {idx:02d} sz={sz} 0x{mask:04x}",
        )
        info["orbit_idx"] = idx
        info["size"] = sz
        info["mask"] = mask
        manifest["z8x8_orbits"].append(info)
        total_lrat += info["lrat_steps"]
    manifest["z8x8_total_lrat_steps"] = total_lrat
    print(f"TOTAL Z_8 x Z_8 LRAT steps across all {len(orbits)} orbits = {total_lrat}")
    (CERT_DIR / "manifest.json").write_text(json.dumps(manifest, indent=2), encoding="utf-8")
    print(f"Wrote {CERT_DIR / 'manifest.json'}")


if __name__ == "__main__":
    main()
