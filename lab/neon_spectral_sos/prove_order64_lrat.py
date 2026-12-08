#!/usr/bin/env python3
"""
Exact CaDiCaL 2.1.2 Pure-RUP LRAT Proofs & Witnesses for Order-64 Groups (Erdos #142 P5.21):
  1. Z_4^3 (abelian exponent-4 order-64): exact alpha_4(Z_4^3) = 36 (SAT witness + LRAT UNSAT for >= 37)
  2. H_4 = Heis(Z/4Z) (non-abelian order-64 Heisenberg group mod 4, right progressions
     (g, g*d, g*d^2, g*d^3) with all 4 elements distinct): exact alpha_4(H_4) via SAT + LRAT UNSAT!
  3. Z_2 x Z_4 x Z_8 and Z_8^2 (abelian order-64 comparison benchmarks) via SAT + LRAT UNSAT!

Every UNSAT bound produces a standalone LRAT certificate verified independently by
neon4-dossier/sat/lrat_checker.py.
"""
import json
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
REPO = ROOT.parent.parent
CADICAL = Path(Path.home() / '.elan' / 'toolchains' / 'leanprover--lean4---v4.35.0' / 'bin' / 'cadical.exe')
LRAT_CHECKER = REPO / "neon4-dossier" / "sat" / "lrat_checker.py"
LRAT_DIR = ROOT / "results" / "lrat"
OUT_JSON = ROOT / "results" / "order64_lrat_results.json"


def h4_mul(a, b):
    x1, y1, z1 = a
    x2, y2, z2 = b
    return ((x1 + x2) % 4, (y1 + y2) % 4, (z1 + z2 + x1 * y2) % 4)


def group_4aps_h4():
    elems = [(x, y, z) for x in range(4) for y in range(4) for z in range(4)]
    idx = {e: i for i, e in enumerate(elems)}
    aps = set()
    for g in elems:
        for d in elems:
            g1 = h4_mul(g, d)
            g2 = h4_mul(g1, d)
            g3 = h4_mul(g2, d)
            quad = (idx[g], idx[g1], idx[g2], idx[g3])
            if len(set(quad)) == 4:
                aps.add(tuple(sorted(quad)))
    return elems, sorted(aps)


def group_4aps_abelian(moduli):
    import itertools
    elems = list(itertools.product(*(range(m) for m in moduli)))
    idx = {e: i for i, e in enumerate(elems)}
    aps = set()
    for g in elems:
        for d in elems:
            pts = []
            cur = g
            for _ in range(4):
                pts.append(idx[cur])
                cur = tuple((cur[k] + d[k]) % moduli[k] for k in range(len(moduli)))
            if len(set(pts)) == 4:
                aps.add(tuple(sorted(pts)))
    return elems, sorted(aps)


def write_sinz_cnf(n_vars: int, forbidden_quads, target_k: int, cnf_path: Path, fix_var0: bool = True):
    """Sinz sequential counter encoding sum_{i=1}^n x_i >= target_k (i.e. <= n - target_k zeros)."""
    # Encode at-most-(n - k) of (~x_i) using Sinz sequential counter s[i][j] (1-indexed)
    # Equivalently: at-least-k of x_i: s[i][j] <=> sum_{t=1}^i x_t >= j (for 1 <= j <= k)
    clauses = []
    if fix_var0:
        clauses.append([1])  # vertex-transitive symmetry breaking: include identity element 0!
    for q in forbidden_quads:
        clauses.append([-(u + 1) for u in q])

    # Sequential counter for sum_{i=1}^n x_i >= target_k
    # Let y_i = -x_i; require sum y_i <= m where m = n_vars - target_k
    m = n_vars - target_k
    next_var = n_vars + 1
    if m < 0:
        clauses.append([])
    elif m == 0:
        for i in range(1, n_vars + 1):
            clauses.append([i])
    else:
        s = {}
        for i in range(1, n_vars):
            for j in range(1, min(i, m) + 1):
                s[(i, j)] = next_var
                next_var += 1
        # y_i is (-i); so (-y_i) is (+i)
        # (1) -y_1 v s[1,1] => x_1 v s[1,1]
        clauses.append([1, s[(1, 1)]])
        for i in range(2, n_vars):
            # -y_i v s[i,1]
            clauses.append([i, s[(i, 1)]])
            # -s[i-1, 1] v s[i, 1]
            clauses.append([-s[(i - 1, 1)], s[(i, 1)]])
            for j in range(2, min(i, m) + 1):
                # -y_i v -s[i-1, j-1] v s[i, j]
                clauses.append([i, -s[(i - 1, j - 1)], s[(i, j)]])
                if j <= i - 1:
                    clauses.append([-s[(i - 1, j)], s[(i, j)]])
            if i - 1 >= m:
                # -y_i v -s[i-1, m]
                clauses.append([i, -s[(i - 1, m)]])
        # Final variable n_vars: -y_n v -s[n-1, m]
        clauses.append([n_vars, -s[(n_vars - 1, m)]])

    total_vars = next_var - 1
    with cnf_path.open("w", encoding="utf-8") as f:
        f.write(f"p cnf {total_vars} {len(clauses)}\n")
        for cl in clauses:
            f.write(" ".join(map(str, cl)) + " 0\n")
    return total_vars, len(clauses)


def run_cadical(cnf_path: Path, lrat_path: Path | None = None):
    cmd = [str(CADICAL), "--quiet", str(cnf_path)]
    if lrat_path is not None:
        cmd = [str(CADICAL), "--lrat", "--binary=false", str(cnf_path), str(lrat_path)]
    t0 = time.perf_counter()
    p = subprocess.run(cmd, capture_output=True, text=True, check=False)
    dt = time.perf_counter() - t0
    if p.returncode == 10:
        # SAT: parse witness
        vals = []
        for line in p.stdout.splitlines():
            if line.startswith("v "):
                for tok in line.split()[1:]:
                    v = int(tok)
                    if v != 0:
                        vals.append(v)
        return "SAT", vals, dt
    elif p.returncode == 20:
        return "UNSAT", [], dt
    else:
        raise RuntimeError(f"CaDiCaL rc={p.returncode}: {p.stderr[:300]}")


def verify_lrat(cnf_path: Path, lrat_path: Path):
    t0 = time.perf_counter()
    p = subprocess.run(
        [sys.executable, str(LRAT_CHECKER), str(cnf_path), str(lrat_path)],
        capture_output=True,
        text=True,
        check=True,
    )
    dt = time.perf_counter() - t0
    out = (p.stdout + p.stderr).strip()
    assert "VERIFIED UNSAT" in out, f"LRAT check failed: {out}"
    return out, dt


def solve_group(name: str, elems, aps, start_k: int, emit_lrat: bool = True):
    n = len(elems)
    print(f"\n=== {name}: |G|={n}, distinct 4-APs={len(aps)} ===", flush=True)
    # Find exact maximum by scanning from start_k
    best_sat_k = None
    best_witness = None
    unsat_k = None

    k = start_k
    while True:
        cnf = LRAT_DIR / f"{name}_ge{k}.cnf"
        write_sinz_cnf(n, aps, k, cnf, fix_var0=True)
        status, vals, dt = run_cadical(cnf, None)
        print(f"  k={k}: {status} ({dt:.2f}s)", flush=True)
        if status == "SAT":
            wit = sorted([v - 1 for v in vals if 1 <= v <= n])
            assert len(wit) >= k
            wset = set(wit)
            for q in aps:
                assert not all(u in wset for u in q), f"Witness violated 4-AP {q}!"
            best_sat_k = len(wit)
            best_witness = wit
            k = best_sat_k + 1
        else:
            unsat_k = k
            if best_sat_k is not None:
                break
            k -= 1

    # Generate and independently verify LRAT proof for unsat_k!
    lrat_info = None
    if emit_lrat:
        cnf = LRAT_DIR / f"{name}_ge{unsat_k}.cnf"
        lrat = LRAT_DIR / f"{name}_ge{unsat_k}.lrat"
        nvars, nclauses = write_sinz_cnf(n, aps, unsat_k, cnf, fix_var0=True)
        if lrat.exists() and lrat.stat().st_size > 0:
            dt_sat = 0.0
        else:
            status, _, dt_sat = run_cadical(cnf, lrat)
            assert status == "UNSAT"
        lrat_lines = sum(1 for _ in lrat.open("r", encoding="utf-8"))
        chk_out, dt_chk = verify_lrat(cnf, lrat)
        print(f"  LRAT VERIFIED ({name} >= {unsat_k} UNSAT): {lrat_lines} lines, cadical={dt_sat:.2f}s, check={dt_chk:.2f}s | {chk_out}", flush=True)
        lrat_info = {
            "cnf": str(cnf.relative_to(ROOT)),
            "lrat": str(lrat.relative_to(ROOT)),
            "n_vars": nvars,
            "n_clauses": nclauses,
            "lrat_lines": lrat_lines,
            "cadical_s": round(dt_sat, 3),
            "checker_s": round(dt_chk, 3),
            "checker_out": chk_out,
        }

    return {
        "group": name,
        "order": n,
        "num_4aps": len(aps),
        "alpha4": best_sat_k,
        "unsat_target": unsat_k,
        "witness_indices": best_witness,
        "witness_elements": [list(elems[i]) for i in best_witness],
        "lrat": lrat_info,
    }


def main():
    LRAT_DIR.mkdir(parents=True, exist_ok=True)
    by_name = {}
    if OUT_JSON.exists():
        for row in json.loads(OUT_JSON.read_text(encoding="utf-8")):
            by_name[row["group"]] = row

    jobs = [
        ("z4_3", lambda: group_4aps_abelian((4, 4, 4)), 36, True),
        ("heisenberg_h4", group_4aps_h4, 32, True),
        ("z2_z4_z8", lambda: group_4aps_abelian((2, 4, 8)), 32, True),
        ("z8_2", lambda: group_4aps_abelian((8, 8)), 28, True),
    ]
    targets = set(sys.argv[1:]) if len(sys.argv) > 1 else {j[0] for j in jobs}

    for name, fn, start_k, emit_lrat in jobs:
        if name not in targets:
            continue
        elems, aps = fn()
        by_name[name] = solve_group(name, elems, aps, start_k=start_k, emit_lrat=emit_lrat)
        ordered = [by_name[j[0]] for j in jobs if j[0] in by_name]
        OUT_JSON.write_text(json.dumps(ordered, indent=2) + "\n", encoding="utf-8")
        print(f"  -> checkpoint saved to {OUT_JSON}", flush=True)


if __name__ == "__main__":
    main()
