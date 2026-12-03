#!/usr/bin/env python3
"""Generate exact Cayley tables + native CaDiCaL LRAT certificates for the Order-32
Non-Abelian Splitting Theorems (Theorems C.4, C.5, C.6, C.7) matching LeanLRAT's
exact Sinz sequential counter clause numbering.
"""
import json
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from order32_atlas import enumerate_all_51_order32, classify_famous_name
from order16_atlas import extract_aps

CADICAL = Path(shutil.which("cadical") or (Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.35.0" / "bin" / "cadical.exe"))


def sinz_at_most_lits(lits, k, aux_base):
    """Exact mirror of LeanLRAT.sinzAtMostLits (0-indexed lit = 2*v pos, 2*v+1 neg)."""
    n = len(lits)
    def flip(l):
        return l + 1 if l % 2 == 0 else l - 1
    def pos(v):
        return 2 * v
    def neg(v):
        return 2 * v + 1
    def svar(i, j):
        return aux_base + i * k + j
    if k >= n:
        return []
    if k == 0:
        return [[flip(l)] for l in lits]
    clauses = []
    # row 0
    clauses.append([flip(lits[0]), pos(svar(0, 0))])
    for j0 in range(k - 1):
        clauses.append([neg(svar(0, j0 + 1))])
    # mid rows i = 1..n-2
    for i0 in range(n - 2):
        i = i0 + 1
        clauses.append([flip(lits[i]), pos(svar(i, 0))])
        clauses.append([neg(svar(i - 1, 0)), pos(svar(i, 0))])
        for j0 in range(k - 1):
            j = j0 + 1
            clauses.append([flip(lits[i]), neg(svar(i - 1, j - 1)), pos(svar(i, j))])
            clauses.append([neg(svar(i - 1, j)), pos(svar(i, j))])
        clauses.append([flip(lits[i]), neg(svar(i - 1, k - 1))])
    # last row
    clauses.append([flip(lits[n - 1]), neg(svar(n - 2, k - 1))])
    return clauses


def sinz_at_least_vars(vars_list, m, aux_base):
    """Exact mirror of LeanLRAT.sinzAtLeastVars."""
    n = len(vars_list)
    if m == 0:
        return []
    if m > n:
        return [[]]
    k = n - m
    neg_lits = [2 * v + 1 for v in vars_list]
    return sinz_at_most_lits(neg_lits, k, aux_base)


def sinz_aux_count(n, k):
    if k == 0 or k >= n:
        return 0
    return (n - 1) * k


def group_ap3_clauses(T):
    """Exact mirror of Lean groupAP3Clauses: a < t2, all 3 distinct."""
    n = len(T)
    clauses = []
    for a in range(n):
        for g in range(n):
            t0 = a
            t1 = T[t0][g]
            t2 = T[t1][g]
            if t0 < t2 and t0 != t1 and t1 != t2:
                clauses.append([2 * t0 + 1, 2 * t1 + 1, 2 * t2 + 1])
    return clauses


def group_ap4_clauses(T):
    """Exact mirror of LeanLRAT.groupAP4Clauses: a < t3, all 4 distinct."""
    n = len(T)
    clauses = []
    for a in range(n):
        for g in range(n):
            t0 = a
            t1 = T[t0][g]
            t2 = T[t1][g]
            t3 = T[t2][g]
            if t0 < t3 and len({t0, t1, t2, t3}) == 4:
                clauses.append([2 * t0 + 1, 2 * t1 + 1, 2 * t2 + 1, 2 * t3 + 1])
    return clauses


def lit0_to_dimacs(l):
    v = (l // 2) + 1
    return v if l % 2 == 0 else -v


def dimacs_to_lit0(d):
    v = abs(d) - 1
    return 2 * v if d > 0 else 2 * v + 1


def solve_lrat(clauses, num_vars, tag):
    """Run native CaDiCaL with --lrat and parse LRAT proof into LeanLRAT steps."""
    with tempfile.TemporaryDirectory() as td:
        cnf_path = Path(td) / f"{tag}.cnf"
        lrat_path = Path(td) / f"{tag}.lrat"
        with open(cnf_path, "w", encoding="utf-8") as f:
            f.write(f"p cnf {num_vars} {len(clauses)}\n")
            for cl in clauses:
                f.write(" ".join(str(lit0_to_dimacs(l)) for l in cl) + " 0\n")
        t0 = time.perf_counter()
        res = subprocess.run(
            [str(CADICAL), "--lrat", "--no-binary", str(cnf_path), str(lrat_path)],
            capture_output=True, text=True,
        )
        dt = time.perf_counter() - t0
        assert res.returncode == 20, f"{tag}: expected UNSAT (20), got {res.returncode}\n{res.stdout}\n{res.stderr}"
        steps = []
        n_adds = 0
        n_hints = 0
        for line in lrat_path.read_text(encoding="utf-8").splitlines():
            toks = line.strip().split()
            if not toks:
                continue
            if toks[1] == "d":
                dids = [int(x) for x in toks[2:] if x != "0"]
                if dids:
                    steps.append(("d", dids))
            else:
                cid = int(toks[0])
                z1 = toks.index("0", 1)
                lits = [dimacs_to_lit0(int(x)) for x in toks[1:z1]]
                hints = [int(x) for x in toks[z1 + 1:] if x != "0"]
                # Verify RUP-only (all hints positive; CaDiCaL without RAT produces positive hints)
                assert all(h > 0 for h in hints), f"{tag}: negative RAT hint in cid {cid}!"
                steps.append(("a", cid, lits, hints))
                n_adds += 1
                n_hints += len(hints)
        print(f"  LRAT {tag:<16}: vars={num_vars:>3}, orig={len(clauses):>4}, adds={n_adds:>5}, steps={len(steps):>5}, hints={n_hints:>6} ({dt:.2f}s)", flush=True)
        return {"num_vars": num_vars, "orig_clauses": len(clauses), "n_adds": n_adds, "n_hints": n_hints, "steps": steps}


def main():
    out_dir = Path(__file__).parent
    classes = enumerate_all_51_order32()
    res_data = json.loads((out_dir / "order32_results.json").read_text(encoding="utf-8"))
    assert len(classes) == 51 and len(res_data) == 51

    # Save all 51 tables + witnesses for independent Zig verifier
    tables_dump = []
    for idx, (origin, T, finv) in enumerate(classes):
        r = res_data[idx]
        tables_dump.append({
            "id": idx + 1,
            "name": r["name"],
            "abelian": r["abelian"],
            "order_profile": r["order_profile"],
            "alpha3": r["alpha3"],
            "w3": r["w3"],
            "alpha4": r["alpha4"],
            "w4": r["w4"],
            "table": T,
        })
    (out_dir / "order32_tables.json").write_text(json.dumps(tables_dump), encoding="utf-8")
    print(f"Saved {out_dir / 'order32_tables.json'} (51 groups)")

    # Generate native CaDiCaL LRAT certificates for all 7 Order-32 Crown Jewel upper bounds!
    # IDs are 1-indexed matching order32_results.json:
    #   #6  Q32       a3 <= 8   (beats ALL 7 Abelian order-32 groups!)
    #   #19 NA_Z4_D4  a3 <= 8   (quadruple isospectral split: 8 < 10 < 12 < 16 on prof {1:1,2:7,4:24})
    #   #9  NA_Z8_D2  a3 <= 10  (quadruple isospectral split)
    #   #7  C4xC4xC2  a3 <= 12  (quadruple isospectral split)
    #   #21 NA_Z8_D2  a4 <= 16  (bidirectional split: 16 < 20 = a4(C8xC2^2))
    #   #8  C8xC4     a4 <= 16  (bidirectional split: 16 < 17 = a4(#12), ODD!)
    #   #51 2_-^{1+4} a4 <= 18  (2-qubit extraspecial Pauli drop: 18 < 20 = a4(#50))
    targets = [
        ("Q32_a3_le_8",       6,  3, 9),
        ("G19_a3_le_8",       19, 3, 9),
        ("G09_a3_le_10",      9,  3, 11),
        ("C4C4C2_a3_le_12",   7,  3, 13),
        ("G21_a4_le_16",      21, 4, 17),
        ("C8C4_a4_le_16",     8,  4, 17),
        ("Pauli2_a4_le_18",   51, 4, 19),
    ]
    lrat_certs = {}
    print("\nGenerating CaDiCaL LRAT upper-bound proofs (exact LeanLRAT Sinz encoding):")
    for tag, gid, k, m in targets:
        T = classes[gid - 1][1]
        ap_cl = group_ap3_clauses(T) if k == 3 else group_ap4_clauses(T)
        card_cl = sinz_at_least_vars(list(range(32)), m, 32)
        num_vars = 32 + sinz_aux_count(32, 32 - m)
        lrat_certs[tag] = solve_lrat(ap_cl + card_cl, num_vars, tag)
        lrat_certs[tag]["gid"] = gid
        lrat_certs[tag]["k"] = k
        lrat_certs[tag]["m"] = m
    (out_dir / "order32_lrat.json").write_text(json.dumps(lrat_certs), encoding="utf-8")
    print(f"Saved {out_dir / 'order32_lrat.json'}")


if __name__ == "__main__":
    main()
