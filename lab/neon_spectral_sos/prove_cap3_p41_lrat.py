#!/usr/bin/env python3
"""
Generate and independently verify a CaDiCaL LRAT UNSAT certificate for cap_3(Z_41) <= 9
(completing the sharp first prime integrality gap of Order-2 Lasserre:
    cap_3(Z_41) = 9 < 10 < 10.293788 <= L_2(Z_41) <= 10.848255).

Soundness of AGL(1, Z_41) symmetry breaking:
  For prime p = 41, if S subseteq Z_41 has |S| >= 10 >= 2, pick any distinct x, y in S.
  Let a = (y - x)^{-1} mod 41 (exists since p=41 is prime and y != x), s = (-a*x) mod 41.
  Then T(z) = (a*z + s) mod 41 is a bijection on Z_41 preserving 3-AP-freeness and |T(S)| = |S|,
  with 0 = T(x) in T(S) and 1 = T(y) in T(S).
  Hence (exists 3-AP-free S with |S| >= 10)  <=>  (exists 3-AP-free S with 0,1 in S and |S| >= 10).
"""
import hashlib
import json
import subprocess
import sys
import time
from pathlib import Path
from pysat.card import CardEnc, EncType

ROOT = Path(__file__).resolve().parent
REPO = ROOT.parents[1]
CADICAL = Path(Path.home() / '.elan' / 'toolchains' / 'leanprover--lean4---v4.35.0' / 'bin' / 'cadical.exe')
LRAT_CHECKER = REPO / "neon4-dossier" / "sat" / "lrat_checker.py"
OUT_DIR = ROOT / "results" / "lrat"
OUT_DIR.mkdir(parents=True, exist_ok=True)


def write_dimacs(path: Path, nvars: int, clauses: list[list[int]]) -> None:
    with path.open("w", encoding="utf-8", newline="\n") as f:
        f.write(f"p cnf {nvars} {len(clauses)}\n")
        for cl in clauses:
            f.write(" ".join(str(lit) for lit in cl) + " 0\n")


def prove_prime_cap3_unsat(p: int, target_k: int) -> dict:
    # Variables 1..p correspond to residues 0..p-1 in Z_p
    clauses = []
    # Symmetry break: 0 in S, 1 in S (valid since target_k >= 2 and p is prime)
    clauses.append([1])
    clauses.append([2])
    # All distinct cyclic 3-APs (a, a+d, a+2d) mod p with 1 <= d <= (p-1)//2
    # Note (a, a+d, a+2d) and (a+2d, a+d, a) are the same unordered 3-set; iterating d=1..(p-1)//2
    # emits each unordered 3-AP exactly once!
    for a in range(p):
        for d in range(1, (p - 1) // 2 + 1):
            b = (a + d) % p
            c = (a + 2 * d) % p
            clauses.append([-(a + 1), -(b + 1), -(c + 1)])
    # Cardinality: at least target_k variables true => at most (p - target_k) false
    # Using seqcounter on lits [1..p]
    cnf = CardEnc.atleast(
        lits=list(range(1, p + 1)),
        bound=target_k,
        top_id=p,
        encoding=EncType.seqcounter,
    )
    clauses.extend(cnf.clauses)
    nvars = cnf.nv

    cnf_path = OUT_DIR / f"cap3_z{p}_ge{target_k}.cnf"
    lrat_path = OUT_DIR / f"cap3_z{p}_ge{target_k}.lrat"
    write_dimacs(cnf_path, nvars, clauses)

    t0 = time.perf_counter()
    proc = subprocess.run(
        [str(CADICAL), "--lrat=true", "--binary=false", str(cnf_path), str(lrat_path)],
        capture_output=True,
        text=True,
    )
    t_solve = time.perf_counter() - t0
    assert proc.returncode == 20, f"Expected UNSAT (20), got {proc.returncode}:\n{proc.stdout}\n{proc.stderr}"

    # Independent LRAT verification
    t1 = time.perf_counter()
    chk = subprocess.run(
        [sys.executable, str(LRAT_CHECKER), str(cnf_path), str(lrat_path)],
        capture_output=True,
        text=True,
    )
    t_chk = time.perf_counter() - t1
    assert chk.returncode == 0, f"LRAT checker FAILED ({chk.returncode}):\n{chk.stdout}\n{chk.stderr}"

    lrat_lines = sum(1 for _ in lrat_path.open("r", encoding="utf-8"))
    rec = {
        "p": p,
        "proved_bound": f"cap_3(Z_{p}) <= {target_k - 1}",
        "refuted_target": target_k,
        "nvars": nvars,
        "nclauses": len(clauses),
        "lrat_lines": lrat_lines,
        "cadical_seconds": round(t_solve, 4),
        "lrat_check_seconds": round(t_chk, 4),
        "cnf_sha256": hashlib.sha256(cnf_path.read_bytes()).hexdigest(),
        "lrat_sha256": hashlib.sha256(lrat_path.read_bytes()).hexdigest(),
        "lrat_checker_stdout": chk.stdout.strip(),
    }
    print(json.dumps(rec, indent=2))
    return rec


def main():
    results = []
    # Prove cap_3(Z_41) <= 9 (locks the first prime integrality gap!), plus Z_43 <= 9
    for p, k in [(41, 10), (43, 10)]:
        results.append(prove_prime_cap3_unsat(p, k))
    (OUT_DIR / "lrat_summary.json").write_text(json.dumps(results, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
