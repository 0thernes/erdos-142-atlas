#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Parallel CaDiCaL 2.1.2 High-Period Roth-Escape & Cyclic Witness Hunter across k=3,4,5,6 open cutoffs."""
from __future__ import annotations

import concurrent.futures
import math
import subprocess
import tempfile
import time
from fractions import Fraction
from pathlib import Path

CADICAL = Path(Path.home() / '.elan' / 'toolchains' / 'leanprover--lean4---v4.35.0' / 'bin' / 'cadical.exe')


def sinz_at_least(vs: list[int], k: int, next_var: int, clauses: list[list[int]]) -> int:
    n = len(vs)
    m = n - k
    if k <= 0:
        return next_var
    if m < 0:
        clauses.append([])
        return next_var
    if m == 0:
        for v in vs:
            clauses.append([v])
        return next_var
    xs = [-v for v in vs]
    s = [[next_var + i * m + j for j in range(m)] for i in range(n - 1)]
    next_var += (n - 1) * m
    clauses.append([-xs[0], s[0][0]])
    for j in range(1, m):
        clauses.append([-s[0][j]])
    for i in range(1, n - 1):
        clauses.append([-xs[i], s[i][0]])
        clauses.append([-s[i - 1][0], s[i][0]])
        for j in range(1, m):
            clauses.append([-xs[i], -s[i - 1][j - 1], s[i][j]])
            clauses.append([-s[i - 1][j], s[i][j]])
        clauses.append([-xs[i], -s[i - 1][m - 1]])
    clauses.append([-xs[n - 1], -s[n - 2][m - 1]])
    return next_var


def verify_periodic(k: int, D: int, bits: str) -> tuple[bool, int, int, int]:
    P = len(bits)
    ones = bits.count("1")
    def has_step(d: int) -> bool:
        for i in range(P):
            ok = True
            for t in range(k):
                if bits[(i + t * d) % P] != "1":
                    ok = False
                    break
            if ok:
                return True
        return False
    for d in range(1, D + 1):
        if has_step(d):
            return False, ones, P, d
    first_ap = P
    for d in range(1, P + 1):
        if has_step(d):
            first_ap = d
            break
    return True, ones, P, first_ap


def test_period(k: int, D: int, P: int, target_w: int, timeout_s: float = 12.0):
    if P <= D:
        return (P, target_w, "TRIV_UNSAT", None, 0.0, 0)
    clauses: list[list[int]] = []
    # Symmetry break: bit 0 = 1 (shift invariance!)
    clauses.append([1])
    seen = set()
    for d in range(1, D + 1):
        for i in range(P):
            cl = tuple(sorted({-((i + t * d) % P + 1) for t in range(k)}))
            if cl not in seen:
                seen.add(cl)
                clauses.append(list(cl))
    next_var = P + 1
    next_var = sinz_at_least(list(range(1, P + 1)), target_w, next_var, clauses)
    nvars = next_var - 1
    with tempfile.TemporaryDirectory() as td:
        cnf = Path(td) / "p.cnf"
        with open(cnf, "w", encoding="ascii") as f:
            f.write(f"p cnf {nvars} {len(clauses)}\n")
            for cl in clauses:
                f.write(" ".join(map(str, cl)) + " 0\n")
        t0 = time.perf_counter()
        try:
            res = subprocess.run([str(CADICAL), str(cnf)], capture_output=True, text=True, timeout=timeout_s)
            dt = time.perf_counter() - t0
        except subprocess.TimeoutExpired:
            return (P, target_w, "TIMEOUT", None, timeout_s, 0)
        if res.returncode == 10:
            vals = set()
            for line in res.stdout.splitlines():
                if line.startswith("v "):
                    for tok in line.split()[1:]:
                        v = int(tok)
                        if 1 <= v <= P:
                            vals.add(v - 1)
            bits = "".join("1" if i in vals else "0" for i in range(P))
            ok, ones, _, first_ap = verify_periodic(k, D, bits)
            assert ok and ones >= target_w
            return (P, ones, "SAT", bits, dt, first_ap)
        elif res.returncode == 20:
            return (P, target_w, "UNSAT", None, dt, 0)
        return (P, target_w, f"ERR({res.returncode})", None, dt, 0)


def sweep_target(name: str, k: int, D: int, lb: Fraction, p_min: int, p_max: int, timeout_s: float = 8.0):
    print(f"\n=== SWEEP {name}: k={k}, D={D}, beat > {lb} ({float(lb):.6f}), P={p_min}..{p_max} ===", flush=True)
    jobs = []
    for P in range(p_min, p_max + 1):
        # Need W / P > lb <=> W >= floor(lb * P) + 1
        w = (lb.numerator * P) // lb.denominator + 1
        jobs.append((P, w))
    hits = []
    timeouts = 0
    unsats = 0
    with concurrent.futures.ThreadPoolExecutor(max_workers=16) as ex:
        futs = [ex.submit(test_period, k, D, P, w, timeout_s) for P, w in jobs]
        for fut in concurrent.futures.as_completed(futs):
            P, w, st, bits, dt, fap = fut.result()
            if st == "SAT":
                fr = Fraction(w, P)
                esc = "ROTH_ESCAPE!!" if fap < P else "cyclic-free"
                print(f"  *** HIT {name}: P={P} W={w} frac={fr} ({float(fr):.6f}) first_ap={fap} [{esc}] dt={dt:.3f}s word={bits}", flush=True)
                hits.append((fr, P, w, fap, bits))
            elif st == "UNSAT":
                unsats += 1
            else:
                timeouts += 1
    hits.sort(reverse=True)
    print(f"  SUMMARY {name}: {len(hits)} hits, {unsats} UNSAT, {timeouts} timeouts", flush=True)
    if hits:
        best = hits[0]
        print(f"  BEST {name}: {best[0]} ({float(best[0]):.6f}) P={best[1]} W={best[2]} first_ap={best[3]} word={best[4]}", flush=True)
    return hits


def main():
    # 1. k=6, D=7 (beat 2/3) & D=8 (beat 2/3) & D=9 (beat 2/3) & D=10 (beat 17/26)
    sweep_target("k6_D7", 6, 7, Fraction(2, 3), 8, 90, timeout_s=6.0)
    sweep_target("k6_D8", 6, 8, Fraction(2, 3), 9, 90, timeout_s=6.0)
    sweep_target("k6_D10", 6, 10, Fraction(17, 26), 11, 80, timeout_s=6.0)
    # 2. k=5, D=25 (beat 5/9!! Check for FIRST-EVER k=5 Roth escape!!)
    sweep_target("k5_D25", 5, 25, Fraction(5, 9), 26, 130, timeout_s=8.0)
    # 3. k=3, D=52 (beat 14/65!! Check for SECOND k=3 Roth escape -> REFUTES Q2?!)
    sweep_target("k3_D52", 3, 52, Fraction(14, 65), 53, 180, timeout_s=8.0)
    # 4. k=4, D=27 (beat 2/5 beyond Astra's P<=81 search!!)
    sweep_target("k4_D27", 4, 27, Fraction(2, 5), 82, 160, timeout_s=10.0)


if __name__ == "__main__":
    main()
