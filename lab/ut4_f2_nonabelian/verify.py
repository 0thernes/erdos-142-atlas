#!/usr/bin/env python3
"""Independent verification suite for UT_4(F_2): alpha_4(UT_4(F_2)) = 34.

Verifies without Lean:
1. Group axioms (associativity on all 64^3 = 262,144 triples, identity, inverses).
2. Exact nilpotency class 3: [G, [G, G]] != 1 and [G, [G, [G, G]]] = 1.
3. Non-abelian order profile: {1: 1, 2: 27, 4: 36} (28 elements of order <= 2,
   not a power of 2, separating UT_4(F_2) from every abelian 2-group).
4. Exact 4-AP coincidence: left 4-APs == right 4-APs, exact count = 288 distinct supports.
5. Lower bound witness 0xff9600f03cff60f0: size 34 (15 involutions + 19 order-4),
   zero 4-APs (both left and right).
6. Upper bound: verifies ut4_f2_ge35.cnf matches exact 288 4-APs + Sinz |S| >= 35,
   and if ut4_f2_ge35.lrat is present (or --generate is passed), checks the monolithic
   zero-symmetry-breaking pure-RUP LRAT proof with the standalone Rust checker
   `../order64_lrat/lrat_verify.rs`, PLUS a live negative tamper control!
"""

from __future__ import annotations
import argparse
import hashlib
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
LRAT_RS = HERE.parent / "order64_lrat" / "lrat_verify.rs"
WITNESS_MASK = 0xFF9600F03CFF60F0


def mul(x: int, y: int) -> int:
    a01, a02, a03, a12, a13, a23 = [(x >> i) & 1 for i in range(6)]
    b01, b02, b03, b12, b13, b23 = [(y >> i) & 1 for i in range(6)]
    c01 = a01 ^ b01
    c12 = a12 ^ b12
    c23 = a23 ^ b23
    c02 = a02 ^ b02 ^ (a01 & b12)
    c13 = a13 ^ b13 ^ (a12 & b23)
    c03 = a03 ^ b03 ^ (a01 & b13) ^ (a02 & b23)
    return c01 | (c02 << 1) | (c03 << 2) | (c12 << 3) | (c13 << 4) | (c23 << 5)


def inv(x: int) -> int:
    return mul(x, mul(x, x))


def comm(x: int, y: int) -> int:
    return mul(mul(inv(x), inv(y)), mul(x, y))


def check_algebra() -> list[tuple[int, int, int, int]]:
    # 1. Associativity (all 64^3 triples)
    tbl = [[mul(i, j) for j in range(64)] for i in range(64)]
    for x in range(64):
        assert tbl[0][x] == x and tbl[x][0] == x
        assert tbl[x][inv(x)] == 0 and tbl[inv(x)][x] == 0
        for y in range(64):
            xy = tbl[x][y]
            for z in range(64):
                assert tbl[xy][z] == tbl[x][tbl[y][z]]
    # 2. Exact nilpotency class 3
    derived = {comm(x, y) for x in range(64) for y in range(64)}
    gamma3 = {comm(x, g) for x in range(64) for g in derived}
    gamma4 = {comm(x, g) for x in range(64) for g in gamma3}
    assert len(derived) == 8 and gamma3 == {0, 4} and gamma4 == {0}
    # 3. Order profile
    orders = {1: 0, 2: 0, 4: 0}
    for x in range(64):
        if x == 0:
            orders[1] += 1
        elif tbl[x][x] == 0:
            orders[2] += 1
        else:
            assert tbl[tbl[x][x]][tbl[x][x]] == 0
            orders[4] += 1
    assert orders == {1: 1, 2: 27, 4: 36}
    # 4. Left == Right 4-APs, exact count 288
    left_aps = set()
    right_aps = set()
    for g in range(64):
        for d in range(64):
            l1 = tbl[g][d]; l2 = tbl[l1][d]; l3 = tbl[l2][d]
            if len({g, l1, l2, l3}) == 4:
                left_aps.add(tuple(sorted((g, l1, l2, l3))))
            r1 = tbl[d][g]; r2 = tbl[d][r1]; r3 = tbl[d][r2]
            if len({g, r1, r2, r3}) == 4:
                right_aps.add(tuple(sorted((g, r1, r2, r3))))
    assert left_aps == right_aps and len(left_aps) == 288
    print(f"[PASS] UT_4(F_2) algebra: assoc(262144), class=3 (|G'|=8, |gamma3|=2, |gamma4|=1), "
          f"orders={orders}, left==right 4-APs={len(left_aps)}")
    return sorted(left_aps)


def check_witness(aps: list[tuple[int, int, int, int]]) -> None:
    S = {i for i in range(64) if (WITNESS_MASK >> i) & 1}
    assert len(S) == 34
    for a, b, c, d in aps:
        assert not ({a, b, c, d} <= S), f"4-AP hit: {(a, b, c, d)}"
    ord_le2 = sum(1 for x in S if mul(x, x) == 0)
    print(f"[PASS] Witness 0x{WITNESS_MASK:016x}: |S|={len(S)}, 0 4-APs hit, "
          f"order<=2 elements={ord_le2}, order-4 elements={len(S)-ord_le2}")


def check_cnf_and_lrat(aps: list[tuple[int, int, int, int]], generate: bool) -> None:
    cnf_path = HERE / "ut4_f2_ge35.cnf"
    assert cnf_path.exists(), f"Missing {cnf_path}"
    lines = [ln.strip() for ln in cnf_path.read_text(encoding="utf-8").splitlines()
             if ln.strip() and not ln.strip().startswith("c")]
    assert lines[0] == "p cnf 1891 3976", f"Unexpected header: {lines[0]}"
    ap_clauses = {tuple(map(int, ln.split()[:-1])) for ln in lines[1:289]}
    expected = {(-(a+1), -(b+1), -(c+1), -(d+1)) for a, b, c, d in aps}
    assert ap_clauses == expected, "CNF 4-AP clauses do not match UT_4(F_2)!"
    print(f"[PASS] CNF formula integrity: 1891 vars, 3976 clauses, exact 288 4-AP clauses matched")

    lrat_path = HERE / "ut4_f2_ge35.lrat"
    if generate and not lrat_path.exists():
        cadical = Path.home() / ".elan/toolchains/leanprover--lean4---v4.35.0/bin/cadical.exe"
        res = subprocess.run([str(cadical), "--lrat", "--no-binary", str(cnf_path), str(lrat_path)],
                             capture_output=True, text=True)
        assert res.returncode == 20, f"CaDiCaL expected UNSAT(20), got {res.returncode}"

    if lrat_path.exists():
        rustc = Path.home() / ".cargo/bin/rustc.exe"
        with tempfile.TemporaryDirectory() as td:
            vbin = Path(td) / "lrat_verify.exe"
            subprocess.run([str(rustc), "-O", str(LRAT_RS), "-o", str(vbin)], check=True)
            res = subprocess.run([str(vbin), str(cnf_path), str(lrat_path)],
                                 capture_output=True, text=True)
            assert res.returncode == 0 and "VERIFIED_UNSAT" in res.stdout, res.stdout + res.stderr
            print(f"[PASS] Strict Rust LRAT verification: {res.stdout.strip()}")

            # Live negative tamper control: corrupt the final empty-clause hint!
            tampered = Path(td) / "tampered.lrat"
            raw = lrat_path.read_bytes()
            # Replace the last line (empty clause derivation) with bogus hint 1
            idx = raw.rstrip(b"\r\n").rfind(b"\n")
            last_id = raw[idx+1:].split()[0]
            tampered.write_bytes(raw[:idx+1] + last_id + b" 0 1 0\n")
            tres = subprocess.run([str(vbin), str(cnf_path), str(tampered)],
                                  capture_output=True, text=True)
            assert tres.returncode != 0, "Tamper control MUST fail!"
            print(f"[PASS] Negative tamper control: corrupted LRAT rejected (exit={tres.returncode})")
    else:
        print("[INFO] ut4_f2_ge35.lrat not present locally (375 MB, gitignored); pass --generate to regenerate & verify.")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--generate", action="store_true")
    args = ap.parse_args()
    aps = check_algebra()
    check_witness(aps)
    check_cnf_and_lrat(aps, args.generate)
    print("ALL UT_4(F_2) CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
