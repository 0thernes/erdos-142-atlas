#!/usr/bin/env python3
"""Generate and independently LRAT-verify UNSAT proofs for MRST Conjecture 4.2 prime thresholds
p in {5, 7, 11, 13, 17, 19, 23, 29, 31} (n = p(p-1)+3) using CaDiCaL --lrat=true + lrat_check.cpp.

Zero external Python packages (pure Python stdlib unary totalizer + independent C++20 LRAT checker).
Executes mandatory negative controls (truncated LRAT, bogus unit clause) and a positive SAT control
before running the prime sequence.
"""
import hashlib
import os
import subprocess
import sys
import tempfile
import time


def add_totalizer(lits, ubound, next_var, clauses):
    """Exact unary totalizer tree capped at ubound+1."""
    if len(lits) == 1:
        return [lits[0]], next_var
    mid = len(lits) // 2
    left, next_var = add_totalizer(lits[:mid], ubound, next_var, clauses)
    right, next_var = add_totalizer(lits[mid:], ubound, next_var, clauses)
    out_len = min(len(left) + len(right), ubound + 1)
    out = [next_var + i for i in range(out_len)]
    next_var += out_len
    for i in range(len(left)):
        if i < out_len:
            clauses.append([-left[i], out[i]])
    for j in range(len(right)):
        if j < out_len:
            clauses.append([-right[j], out[j]])
    for i in range(len(left)):
        for j in range(len(right)):
            if i + j + 1 < out_len:
                clauses.append([-left[i], -right[j], out[i + j + 1]])
    return out, next_var


def build_cnf(p: int):
    n = p * (p - 1) + 3
    clauses = [
        [a + d * i for i in range(p)]
        for a in range(1, n + 1)
        for d in range(1, (n - a) // (p - 1) + 1)
    ]
    ap_count = len(clauses)
    lower = set(range(1, n, p)) | {2}
    assert len(lower) == p + 1 and all(not lower.isdisjoint(e) for e in clauses if e[-1] < n)

    top = n + 1
    for d in (1, p - 1):
        spare = list(range(n - 2, n + 1))
        for a in range(1, n - 2, p * d):
            for r in range(d):
                block = [a + r + i * d for i in range(p)]
                rhs, top = add_totalizer(block, 3, top, clauses)
                spare.extend(rhs[1:3])
                if len(rhs) >= 4:
                    clauses.append([-rhs[3]])
        srhs, top = add_totalizer(spare, 2, top, clauses)
        if len(srhs) >= 3:
            clauses.append([-srhs[2]])
    return n, ap_count, top - 1, clauses


def run_controls(checker_bin: str):
    with tempfile.TemporaryDirectory() as td:
        cnf_p = os.path.join(td, "php32.cnf")
        lrat_p = os.path.join(td, "php32.lrat")
        with open(cnf_p, "w", encoding="ascii") as f:
            f.write(
                "p cnf 6 9\n"
                "1 2 0\n3 4 0\n5 6 0\n"
                "-1 -3 0\n-1 -5 0\n-3 -5 0\n"
                "-2 -4 0\n-2 -6 0\n-4 -6 0\n"
            )
        p1 = subprocess.run(["cadical", "--lrat=true", "--binary=false", "-q", cnf_p, lrat_p])
        assert p1.returncode == 20, f"PHP(3,2) expected UNSAT (20), got {p1.returncode}"
        p2 = subprocess.run([checker_bin, cnf_p, lrat_p], capture_output=True, text=True)
        assert p2.returncode == 0, f"PHP(3,2) LRAT failed: {p2.stderr}"

        lines = open(lrat_p, "r", encoding="ascii").readlines()
        trunc_p = os.path.join(td, "trunc.lrat")
        open(trunc_p, "w", encoding="ascii").writelines(lines[:-1])
        r_trunc = subprocess.run([checker_bin, cnf_p, trunc_p], capture_output=True, text=True)
        assert r_trunc.returncode != 0, "Truncated LRAT proof was not rejected"

        bogus_p = os.path.join(td, "bogus.lrat")
        open(bogus_p, "w", encoding="ascii").write("10 1 0 1 0\n11 0 10 0\n")
        r_bogus = subprocess.run([checker_bin, cnf_p, bogus_p], capture_output=True, text=True)
        assert r_bogus.returncode != 0, "Bogus LRAT proof was not rejected"

        sat_p = os.path.join(td, "sat.cnf")
        open(sat_p, "w", encoding="ascii").write("p cnf 2 1\n1 2 0\n")
        r_sat = subprocess.run(["cadical", "--lrat=true", "--binary=false", "-q", sat_p, os.path.join(td, "sat.lrat")])
        assert r_sat.returncode == 10, f"SAT control expected 10, got {r_sat.returncode}"
    print(
        f"NEGATIVE_CONTROLS: PASS (php32_ok=0; bogus_clause exit={r_bogus.returncode}; "
        f"truncated_proof exit={r_trunc.returncode}; sat_control rc={r_sat.returncode})",
        flush=True,
    )


def run_prime(p: int, checker_bin: str):
    t0 = time.perf_counter()
    n, ap_count, nvars, clauses = build_cnf(p)
    tmp_dir = "/dev/shm" if os.path.isdir("/dev/shm") else None
    with tempfile.TemporaryDirectory(dir=tmp_dir) as td:
        cnf_p = os.path.join(td, f"p{p}.cnf")
        lrat_p = os.path.join(td, f"p{p}.lrat")
        lines = [f"p cnf {nvars} {len(clauses)}\n"] + [" ".join(map(str, c)) + " 0\n" for c in clauses]
        cnf_bytes = "".join(lines).encode("ascii")
        with open(cnf_p, "wb") as f:
            f.write(cnf_bytes)
        cnf_sha = hashlib.sha256(cnf_bytes).hexdigest()

        p1 = subprocess.run(["cadical", "--lrat=true", "--binary=false", "-q", cnf_p, lrat_p])
        t1 = time.perf_counter()
        if p1.returncode != 20:
            raise RuntimeError(f"p={p} cadical rc={p1.returncode}")
        lrat_bytes = open(lrat_p, "rb").read()
        lrat_sha = hashlib.sha256(lrat_bytes).hexdigest()
        lrat_lines = lrat_bytes.count(b"\n")

        p2 = subprocess.run([checker_bin, cnf_p, lrat_p], capture_output=True, text=True, check=True)
        t2 = time.perf_counter()
        print(
            f"p={p:2d} n={n:3d} APs={ap_count:5d} vars={nvars:4d} clauses={len(clauses):5d} "
            f"lrat_lines={lrat_lines:7d} solve={t1-t0:.2f}s check={t2-t1:.2f}s "
            f"cnf_sha256={cnf_sha[:16]} lrat_sha256={lrat_sha[:16]} | {p2.stdout.strip()}",
            flush=True,
        )


def main():
    checker_bin = os.environ.get("LRAT_CHECK_BIN", "./lrat_check")
    primes = [int(x) for x in sys.argv[1:]] if len(sys.argv) > 1 else [5, 7, 11, 13, 17, 19, 23, 29, 31]
    print("# Independent C++20 LRAT UNSAT Proof Verification Receipts (MRST Conjecture 4.2, p <= 31)")
    print(f"# Primes: {primes}; n = p(p-1) + 3")
    print("# Solver: CaDiCaL --lrat=true --binary=false (untrusted proof producer)")
    print("# Verifier: standalone zero-dependency C++20 RUP+RAT LRAT checker (lrat_check.cpp)")
    print()
    run_controls(checker_bin)
    print()
    for p in primes:
        run_prime(p, checker_bin)
    print()
    print(f"ALL {len(primes)} PRIMES ({','.join(map(str, primes))}) INDEPENDENTLY LRAT-VERIFIED UNSAT.")


if __name__ == "__main__":
    main()
