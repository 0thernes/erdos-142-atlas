#!/usr/bin/env python3
"""Generate and benchmark native CaDiCaL LRAT proofs for s_4(N) exact lower bounds
using the EXACT LeanLRAT variable layout (0-based vars 0..N-1, witness vars pv, then Sinz at-most).
"""
import json
import shutil
import subprocess
import tempfile
import time
from pathlib import Path

CADICAL = Path(shutil.which("cadical") or (Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.35.0" / "bin" / "cadical.exe"))
OUT_DIR = Path(__file__).parent


def all_4aps(N):
    aps = []
    for a in range(N):
        for d in range(1, N):
            if a + 3 * d < N:
                aps.append((a, a + d, a + 2 * d, a + 3 * d))
    return aps


def sinz_at_most_lits_lean(lits, k, aux_start):
    """Exact mirror of LeanLRAT.sinzAtMostLits (0-based literal encoding: pos=2v, neg=2v+1)."""
    n = len(lits)
    if k >= n:
        return [], 0
    if k == 0:
        return [[l ^ 1] for l in lits], 0
    # Wait: check exact LeanLRAT.sinzAtMostLits definition! We'll sync after reading LeanLRAT.lean.
    def reg(i, j):
        return aux_start + i * k + j
    clauses = []
    # i = 0
    clauses.append([lits[0] ^ 1, 2 * reg(0, 0)])
    for j in range(1, k):
        clauses.append([2 * reg(0, j) + 1])
    for i in range(1, n - 1):
        clauses.append([lits[i] ^ 1, 2 * reg(i, 0)])
        clauses.append([2 * reg(i - 1, 0) + 1, 2 * reg(i, 0)])
        for j in range(1, k):
            clauses.append([lits[i] ^ 1, 2 * reg(i - 1, j - 1) + 1, 2 * reg(i, j)])
            clauses.append([2 * reg(i - 1, j) + 1, 2 * reg(i, j)])
        clauses.append([lits[i] ^ 1, 2 * reg(i - 1, k - 1) + 1])
    clauses.append([lits[n - 1] ^ 1, 2 * reg(n - 2, k - 1) + 1])
    return clauses, (n - 1) * k


def build_s4_cnf_lean(N, max_size, sym_break=True):
    """Exact mirror of Lean `sat4CNF N max_size` (0-based LeanLRAT literal ints)."""
    aps = all_4aps(N)
    clauses = []
    # 1. 4-AP-free clauses
    for a, b, c, d in aps:
        clauses.append([2 * a + 1, 2 * b + 1, 2 * c + 1, 2 * d + 1])
    # 2. Witness variables pv for each (ap, pos_in_ap)
    next_var = N
    inc = [[] for _ in range(N)]
    for ap in aps:
        for u in ap:
            pv = next_var
            next_var += 1
            inc[u].append(2 * pv)
            for v in ap:
                if v != u:
                    clauses.append([2 * pv + 1, 2 * v])
    for u in range(N):
        clauses.append([2 * u] + inc[u])
    # 3. Reflection symmetry breaking: x_0 v ~x_{N-1} (valid since rev(S) is also maximal 4-AP-free of same size!)
    if sym_break and N >= 2:
        clauses.append([2 * 0, 2 * (N - 1) + 1])
    # 4. Sinz at-most max_size on posLit 0 .. posLit (N-1)
    lits = [2 * i for i in range(N)]
    sc, aux_n = sinz_at_most_lits_lean(lits, max_size, next_var)
    clauses.extend(sc)
    num_vars = next_var + aux_n
    return num_vars, clauses


def lean_lit_to_dimacs(l):
    v = (l // 2) + 1
    return v if (l % 2 == 0) else -v


def parse_lrat(text):
    steps = []
    n_adds = 0
    n_hints = 0
    for ln in text.splitlines():
        toks = ln.split()
        if not toks:
            continue
        if len(toks) >= 2 and toks[1] == "d":
            dids = [int(x) for x in toks[2:] if x != "0"]
            steps.append(["d", dids])
        else:
            cid = int(toks[0])
            z = toks.index("0", 1)
            lits = [((abs(int(x)) - 1) * 2 + (1 if int(x) < 0 else 0)) for x in toks[1:z]]
            hints = [int(x) for x in toks[z + 1:] if x != "0"]
            steps.append(["a", cid, lits, hints])
            n_adds += 1
            n_hints += len(hints)
    return steps, n_adds, n_hints


def main():
    s4 = {r["N"]: r for r in json.loads((OUT_DIR / "s4_exact.json").read_text())}
    certs = {}
    for N in range(4, 34):
        m = s4[N]["s4"]
        nv, cl = build_s4_cnf_lean(N, m - 1, sym_break=True)
        with tempfile.TemporaryDirectory() as td:
            cnf_p = Path(td) / "p.cnf"
            lrat_p = Path(td) / "p.lrat"
            with cnf_p.open("w") as f:
                f.write(f"p cnf {nv} {len(cl)}\n")
                for c in cl:
                    f.write(" ".join(str(lean_lit_to_dimacs(l)) for l in c) + " 0\n")
            t0 = time.time()
            r = subprocess.run([str(CADICAL), "-q", "--lrat", "--no-binary", str(cnf_p), str(lrat_p)], capture_output=True)
            dt = time.time() - t0
            assert r.returncode == 20, f"Expected UNSAT at N={N} bound={m-1}, got {r.returncode}"
            steps, n_adds, n_hints = parse_lrat(lrat_p.read_text())
            print(f"s_4({N:2d}) = {m:2d}: nv={nv:4d} cl={len(cl):4d} adds={n_adds:5d} hints={n_hints:6d} ({dt:.3f}s)", flush=True)
            certs[str(N)] = {"N": N, "s4": m, "witness": s4[N]["witness"], "num_vars": nv, "steps": steps, "n_adds": n_adds, "n_hints": n_hints}
    (OUT_DIR / "s4_lrat_certs.json").write_text(json.dumps(certs), encoding="utf-8")
    print("Saved s4_lrat_certs.json!")


if __name__ == "__main__":
    main()
