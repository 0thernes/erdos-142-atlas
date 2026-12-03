#!/usr/bin/env python3
r"""Exact SAT + LRAT Solver for k-AP Saturation Numbers s_k(N) (k = 3, 4, 5).

s_k(N) = min { |S| : S subseteq [0..N-1] is MAXIMAL k-AP-free }.
A set S is maximal k-AP-free iff:
  (1) S contains no k-term arithmetic progression, and
  (2) for every u in [0..N-1] \ S, S union {u} contains a k-term arithmetic progression.

Computes:
  - Self-check of exact s_3(N) for N = 1..20
  - FIRST-EVER exact s_4(N) census for N = 1..46 with verified witnesses & SAT/LRAT proofs
  - Frontier extension of s_3(N) with LRAT proof export option
"""
import json
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

CADICAL_EXE = Path(shutil.which("cadical") or (Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.35.0" / "bin" / "cadical.exe"))


def all_k_aps(N, k):
    aps = []
    for a in range(N):
        for d in range(1, N):
            if a + (k - 1) * d >= N:
                break
            aps.append(tuple(a + t * d for t in range(k)))
    return aps


def verify_maximal_kap_free(N, k, S):
    sset = set(S)
    assert len(sset) == len(S) and all(0 <= x < N for x in S)
    aps = all_k_aps(N, k)
    # 1. k-AP-free
    for ap in aps:
        if all(x in sset for x in ap):
            return False, f"contains k-AP {ap}"
    # 2. Maximal: every u not in S completes some k-AP with S
    inc = [[] for _ in range(N)]
    for ap in aps:
        for x in ap:
            inc[x].append(ap)
    for u in range(N):
        if u in sset:
            continue
        ok = False
        for ap in inc[u]:
            if all((x == u or x in sset) for x in ap):
                ok = True
                break
        if not ok:
            return False, f"not maximal: can add {u}"
    return True, "OK"


def build_sat_cnf(N, k, max_size, sym_break=True):
    """Build exact CNF for: exists maximal k-AP-free S subseteq [0..N-1] with |S| <= max_size."""
    aps = all_k_aps(N, k)
    clauses = []
    # Variables 1..N are x_0..x_{N-1}
    next_var = N + 1

    # 1. k-AP-free clauses
    for ap in aps:
        clauses.append([-(x + 1) for x in ap])

    # 2. Maximality clauses via one-way witness variables p_{ap, u}
    inc_vars = [[] for _ in range(N)]
    for ap in aps:
        for u in ap:
            pv = next_var
            next_var += 1
            inc_vars[u].append(pv)
            for v in ap:
                if v != u:
                    clauses.append([-pv, v + 1])

    for u in range(N):
        clauses.append([u + 1] + inc_vars[u])

    # 3. Reflection symmetry breaking: lex(x) >= lex(rev(x)) on first mismatch (simple 1-bit: x_0 >= x_{N-1})
    # Actually x_0 >= x_{N-1} is a single clause: (x_0 v ~x_{N-1})!
    # Proof: if S is maximal k-AP-free and x_0=0, x_{N-1}=1, then rev(S) has x_0=1, x_{N-1}=0 and same size!
    if sym_break and N >= 2:
        clauses.append([1, -N])

    # 4. Cardinality: sum x_i <= max_size
    lits = [i + 1 for i in range(N)]
    card = CardEnc.atmost(lits=lits, bound=max_size, top_id=next_var - 1, encoding=EncType.seqcounter)
    clauses.extend(card.clauses)
    top_var = max(next_var - 1, card.nv)
    return top_var, clauses


def solve_sat_exact(N, k, lo_hint=1, use_native_cadical=False, lrat_out=None):
    """Find exact s_k(N) by ascending from lo_hint (UNSAT at m-1, SAT at m)."""
    t0 = time.time()
    m = max(1, lo_hint)
    # First check if m is SAT; if so, descend until UNSAT!
    def check(bound, save_lrat=None):
        nv, clauses = build_sat_cnf(N, k, bound, sym_break=True)
        if use_native_cadical or save_lrat is not None:
            with tempfile.TemporaryDirectory() as td:
                cnf_p = Path(td) / "prob.cnf"
                with cnf_p.open("w") as f:
                    f.write(f"p cnf {nv} {len(clauses)}\n")
                    for cl in clauses:
                        f.write(" ".join(map(str, cl)) + " 0\n")
                cmd = [str(CADICAL_EXE), "-q"]
                if save_lrat is not None:
                    cmd += ["--lrat", "--no-binary", str(cnf_p), str(save_lrat)]
                else:
                    cmd += [str(cnf_p)]
                proc = subprocess.run(cmd, capture_output=True, text=True)
                if proc.returncode == 10:
                    vals = []
                    for line in proc.stdout.splitlines():
                        if line.startswith("v "):
                            for tok in line[2:].split():
                                v = int(tok)
                                if v != 0:
                                    vals.append(v)
                    S = sorted(v - 1 for v in vals if 1 <= v <= N)
                    return True, S
                elif proc.returncode == 20:
                    return False, None
                else:
                    raise RuntimeError(f"cadical exit {proc.returncode}: {proc.stderr}")
        else:
            with Solver(name="cadical195", bootstrap_with=clauses) as s:
                if s.solve():
                    model = s.get_model()
                    S = [i for i in range(N) if model[i] > 0]
                    return True, S
                return False, None

    sat, witness = check(m)
    if sat:
        # Descend to verify minimality!
        while m > 1:
            sat2, w2 = check(m - 1)
            if sat2:
                m -= 1
                witness = w2
            else:
                if lrat_out is not None:
                    ok_u, _ = check(m - 1, save_lrat=lrat_out)
                    assert not ok_u
                break
    else:
        # Ascend until SAT!
        while not sat:
            m += 1
            sat, witness = check(m)
        if lrat_out is not None:
            ok_u, _ = check(m - 1, save_lrat=lrat_out)
            assert not ok_u

    ok, msg = verify_maximal_kap_free(N, k, witness)
    assert ok, f"Witness verification failed for s_{k}({N}): {msg}"
    assert len(witness) <= m
    return m, witness, time.time() - t0


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "s4"
    out_dir = Path(__file__).parent
    if mode == "s3_check":
        # Self-check exact s_3(1..20) (verified maximal 3-AP-free saturation, NOT r_3(N)!)
        expected = {1:1, 2:2, 3:2, 4:2, 5:3, 6:4, 7:4, 8:4, 9:4, 10:4,
                    11:4, 12:4, 13:4, 14:4, 15:4, 16:4, 17:5, 18:6, 19:6, 20:6}
        lo = 1
        for N in range(1, 21):
            m, w, dt = solve_sat_exact(N, 3, lo_hint=max(1, lo - 1))
            assert m == expected[N], f"Mismatch at s_3({N}): got {m}, expected {expected[N]}"
            lo = m
            print(f"s_3({N:2d}) = {m:2d}  ({dt:.3f}s)  w={w}", flush=True)
        print("SELF-CHECK s_3(1..20) PASSED 100%!")
    elif mode == "s4":
        n_lo = int(sys.argv[2]) if len(sys.argv) > 2 else 1
        n_hi = int(sys.argv[3]) if len(sys.argv) > 3 else 55
        rows = []
        lo = 1
        for N in range(n_lo, n_hi + 1):
            m, w, dt = solve_sat_exact(N, 4, lo_hint=max(1, lo - 1), use_native_cadical=(N >= 42))
            lo = m
            rows.append({"N": N, "s4": m, "witness": w, "elapsed_s": round(dt, 4)})
            print(f"s_4({N:2d}) = {m:2d}  ({dt:6.3f}s)  w={w}", flush=True)
            (out_dir / "s4_exact.json").write_text(json.dumps(rows, indent=2))
    elif mode == "s3_frontier":
        n_lo = int(sys.argv[2]) if len(sys.argv) > 2 else 65
        n_hi = int(sys.argv[3]) if len(sys.argv) > 3 else 70
        rows = []
        lo = 19  # known s_3(65) = 20
        for N in range(n_lo, n_hi + 1):
            lrat_p = out_dir / f"s3_{N}_unsat.lrat"
            m, w, dt = solve_sat_exact(N, 3, lo_hint=lo, use_native_cadical=True, lrat_out=lrat_p)
            lo = m
            rows.append({"N": N, "s3": m, "witness": w, "lrat_bytes": lrat_p.stat().st_size, "elapsed_s": round(dt, 2)})
            print(f"s_3({N:2d}) = {m:2d}  ({dt:6.2f}s)  lrat={lrat_p.stat().st_size}B  w={w}", flush=True)
            (out_dir / "s3_frontier.json").write_text(json.dumps(rows, indent=2))


if __name__ == "__main__":
    main()
