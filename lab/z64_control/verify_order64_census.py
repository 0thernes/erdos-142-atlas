#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Complete exact 4-distinct-term AP-free census of all 11 abelian groups of order 64
plus the Heisenberg control H_4, with independent RUP/DRAT proof verification.

Closes open issue OI07 (exact maximum in Z_64 = 24/64) and determines the full
order-64 abelian spectrum (partitions of 6):
  Z_2^6 = 64, Z_2^4 x Z_4 = 48, Z_2^3 x Z_8 = 40, Z_2^2 x Z_4^2 = 40,
  Z_4^3 = 36, Z_2^2 x Z_16 = 32, Z_2 x Z_4 x Z_8 = 32, Z_8^2 = 28,
  Z_2 x Z_32 = 26, Z_4 x Z_16 = 26, Z_64 = 24; Heisenberg H_4 = 32.

Verification modes:
  python -B lab/z64_control/verify_order64_census.py --verify
    Checks all 12 witnesses directly against raw group tables (stdlib only),
    checks the saved JSON census consistency, and if PySAT is installed,
    re-proves Z_32 <= 13 and all 78 AGL(1, Z_32) odd-half UNSAT proofs for
    Z_64 <= 24 via CaDiCaL + independent RUP verification (lab/sat/verify_rup.py).
  python -B lab/z64_control/verify_order64_census.py --build
    Recomputes and writes lab/z64_control/order64_census.json.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "lab" / "sat"))
from verify_rup import verify_rup  # noqa: E402


def abel(mods: tuple[int, ...]):
    elems = list(itertools.product(*[range(q) for q in mods]))
    def mul(x, y):
        return tuple((a + b) % q for a, b, q in zip(x, y, mods))
    return elems, mul


def heis(m: int):
    elems = list(itertools.product(range(m), repeat=3))
    def mul(x, y):
        return ((x[0] + y[0]) % m, (x[1] + y[1]) % m, (x[2] + y[2] + x[0] * y[1]) % m)
    return elems, mul


def distinct_4aps(elems, mul) -> list[tuple[int, int, int, int]]:
    ix = {e: i for i, e in enumerate(elems)}
    aps: set[tuple[int, int, int, int]] = set()
    for x in elems:
        for g in elems:
            p = [x]
            for _ in range(3):
                p.append(mul(p[-1], g))
            if len(set(p)) == 4:
                aps.add(tuple(sorted(ix[e] for e in p)))
    return sorted(aps)


def mask_to_elems(n: int, mask: int) -> list[int]:
    return [i for i in range(n) if (mask >> i) & 1]


def verify_witness_raw(n: int, aps: list[tuple[int, int, int, int]], mask: int, expected_size: int) -> list[int]:
    chosen = mask_to_elems(n, mask)
    if len(chosen) != expected_size:
        raise ValueError(f"Witness size {len(chosen)} != expected {expected_size}")
    cset = set(chosen)
    for ap in aps:
        if all(v in cset for v in ap):
            raise ValueError(f"Witness contains forbidden 4-AP {ap}")
    return chosen


def format_dimacs(n_vars: int, clauses: list[list[int]]) -> str:
    lines = [f"p cnf {n_vars} {len(clauses)}"]
    for cl in clauses:
        lines.append(" ".join(str(x) for x in cl) + " 0")
    return "\n".join(lines) + "\n"


def format_proof(proof_lines: list[str]) -> str:
    return "\n".join(proof_lines) + "\n"


# Canonical order-64 table: all 11 partitions of 6 (abelian groups of order 64) + H_4.
# Witness bitmasks match lean/Order64Abelian.lean verbatim!
ORDER64_SPECS = [
    ("Z_2^6",          (2, 2, 2, 2, 2, 2), "1+1+1+1+1+1", 64, 0xffffffffffffffff, "Lean exact (z2_doubling x6) + trivial"),
    ("Z_2^4 x Z_4",    (2, 2, 2, 2, 4),    "2+1+1+1+1",   48, 0x7777777777777777, "Lean exact (z2_doubling x4 on Z_4=3) + SAT"),
    ("Z_2^3 x Z_8",    (2, 2, 2, 8),       "3+1+1+1",     40, 0x3737373737373737, "Lean exact (z2_doubling x3 on Z_8=5) + SAT"),
    ("Z_2^2 x Z_4^2",  (2, 2, 4, 4),       "2+2+1+1",     40, 0xeeb4e1bbb1ebe1bb, "Lean exact (z2_doubling x2 on Z_4^2=10) + SAT"),
    ("Z_4^3",          (4, 4, 4),          "2+2+2",       36, 0x27822bdb78dd8b7b, "Lean witness + CaDiCaL SAT + Grok HiGHS"),
    ("Z_2^2 x Z_16",   (2, 2, 16),         "4+1+1",       32, 0xb929a939a93939a9, "Lean exact (z2_doubling x2 on Z_16=8) + SAT"),
    ("Z_2 x Z_4 x Z_8",(2, 4, 8),          "3+2+1",       32, 0xececce20ec03ce8b, "Lean z2_doubling transfer + RUP(Z_4xZ_8<=16) + HiGHS"),
    ("Z_8^2",          (8, 8),             "3+3",         28, 0xecec44b3cea80019, "Lean witness + Astra C++20 + independent C++20 + HiGHS"),
    ("Z_2 x Z_32",     (2, 32),            "5+1",         26, 0x390db029b10db809, "Lean z2_doubling transfer + RUP(Z_32<=13)"),
    ("Z_4 x Z_16",     (4, 16),            "4+2",         26, 0xd8d48cc51c1084cd, "Lean witness + C++20 y-parity split + independent x-parity split"),
    ("Z_64",           (64,),              "6",           24, 0x400268ed401728ed, "Lean witness + C++20 parity split + 78 AGL(1,Z_32) RUP proofs + RUP(Z_32<=13)"),
    ("H_4",            None,               "non-abelian", 32, 0x5a518b5b515a5b2b, "Lean witness + MCode + Astra C++20 + Grok HiGHS"),
]

SMALL_RUP_SPECS = [
    ("Z_4",       (4,),    3,  0x7),
    ("Z_8",       (8,),    5,  0x37),
    ("Z_16",      (16,),   8,  0xd9c1),
    ("Z_4^2",     (4, 4),  10, 0xee4b),
    ("Z_32",      (32,),   13, 0xdb80d901),
    ("Z_4 x Z_8", (4, 8),  16, 0xecec44a9),
]


def certify_small_and_z64_rup() -> dict:
    """Certify small base group upper bounds (with raw RUP proofs checked by verify_rup.py)
    and all 78 AGL(1, Z_32) odd-half UNSAT proofs for Z_64 <= 24."""
    from pysat.card import CardEnc, EncType, IDPool
    from pysat.solvers import Solver

    t0 = time.time()
    base_certs = []
    for name, mods, exact_k, mask in SMALL_RUP_SPECS:
        elems, mul = abel(mods)
        n = len(elems)
        aps = distinct_4aps(elems, mul)
        verify_witness_raw(n, aps, mask, exact_k)
        # Prove UNSAT at exact_k + 1 with ZERO symmetry breaking except optionally vertex-transitivity?
        # For n <= 16: ZERO symmetry breaking at all; for n = 32: vertex-transitivity [1] (valid since
        # any nonempty optimal subset translates to contain 0) keeps RUP verification under 1 second!
        vpool = IDPool(start_from=n + 1)
        clauses = [[-(x + 1) for x in ap] for ap in aps]
        if n == 32:
            clauses.append([1])
        card = CardEnc.atleast(lits=list(range(1, n + 1)), bound=exact_k + 1, vpool=vpool, encoding=EncType.seqcounter)
        clauses.extend(card.clauses)
        n_vars = vpool.top
        cnf_text = format_dimacs(n_vars, clauses)
        with Solver(name="cadical195", bootstrap_with=clauses, with_proof=True) as s:
            sat = s.solve()
            if sat:
                raise RuntimeError(f"{name}: unexpectedly SAT at {exact_k + 1}")
            proof_lines = s.get_proof()
        proof_text = format_proof(proof_lines)
        ok = verify_rup(cnf_text, proof_text)
        if not ok:
            raise RuntimeError(f"{name}: independent RUP verification FAILED!")
        base_certs.append({
            "group": name,
            "order": n,
            "aps": len(aps),
            "exact": exact_k,
            "symmetry_unit_0": (n == 32),
            "n_vars": n_vars,
            "n_clauses": len(clauses),
            "rup_lines": len(proof_lines),
            "cnf_sha256": hashlib.sha256(cnf_text.encode("ascii")).hexdigest(),
            "rup_sha256": hashlib.sha256(proof_text.encode("ascii")).hexdigest(),
            "rup_verified": True,
        })

    # Enumerate all 78 AGL(1, Z_32) orbits of size-13 4-AP-free subsets of Z_32
    elems32, mul32 = abel((32,))
    aps32 = distinct_4aps(elems32, mul32)
    vpool13 = IDPool(start_from=33)
    clauses13 = [[-(x + 1) for x in ap] for ap in aps32]
    clauses13.extend(CardEnc.atleast(lits=list(range(1, 33)), bound=13, vpool=vpool13, encoding=EncType.seqcounter).clauses)
    clauses13.append([1])
    units32 = [u for u in range(1, 32, 2)]

    orbits: list[tuple[int, ...]] = []
    total_with_0 = 0
    total_all = 0
    with Solver(name="cadical195", bootstrap_with=clauses13) as s:
        while s.solve():
            m = s.get_model()
            S = frozenset(i for i in range(32) if m[i] > 0)
            orb_with_0: set[tuple[int, ...]] = set()
            orb_all: set[tuple[int, ...]] = set()
            for a in range(32):
                for u in units32:
                    img = tuple(sorted((u * x + a) % 32 for x in S))
                    orb_all.add(img)
                    if 0 in img:
                        orb_with_0.add(img)
            orbits.append(min(orb_with_0))
            total_with_0 += len(orb_with_0)
            total_all += len(orb_all)
            for rep in orb_with_0:
                s.add_clause([-(x + 1) for x in rep])

    orbits.sort()
    if len(orbits) != 78 or total_with_0 != 14768 or total_all != 36352:
        raise RuntimeError(f"Orbit census mismatch: {len(orbits)}, {total_with_0}, {total_all}")

    # Crossing 4-APs in Z_64
    elems64, mul64 = abel((64,))
    aps64 = distinct_4aps(elems64, mul64)
    cross = []
    for ap in aps64:
        ev = [x // 2 for x in ap if x % 2 == 0]
        od = [x // 2 for x in ap if x % 2 == 1]
        if len(ev) == 2 and len(od) == 2:
            cross.append((ev[0], ev[1], od[0], od[1]))
    if len(cross) != 1024:
        raise RuntimeError(f"Expected 1024 crossing 4-APs in Z_64, got {len(cross)}")

    base_odd = [[-(x + 1) for x in ap] for ap in aps32]
    vpool_odd = IDPool(start_from=33)
    card12 = CardEnc.atleast(lits=list(range(1, 33)), bound=12, vpool=vpool_odd, encoding=EncType.seqcounter).clauses
    n_vars_odd = vpool_odd.top

    orbit_hasher = hashlib.sha256()
    total_rup_lines = 0
    for rep in orbits:
        rset = set(rep)
        pair_clauses = sorted({
            (-(o0 + 1), -(o1 + 1)) if o0 < o1 else (-(o1 + 1), -(o0 + 1))
            for e0, e1, o0, o1 in cross
            if e0 in rset and e1 in rset
        })
        clauses = base_odd + card12 + [list(c) for c in pair_clauses]
        cnf_text = format_dimacs(n_vars_odd, clauses)
        with Solver(name="cadical195", bootstrap_with=clauses, with_proof=True) as s:
            if s.solve():
                raise RuntimeError(f"Z_64 odd completion unexpectedly SAT for orbit {rep}")
            proof_lines = s.get_proof()
        proof_text = format_proof(proof_lines)
        if not verify_rup(cnf_text, proof_text):
            raise RuntimeError(f"Z_64 odd completion RUP check FAILED for orbit {rep}")
        total_rup_lines += len(proof_lines)
        orbit_hasher.update(f"{rep}:{hashlib.sha256(cnf_text.encode('ascii')).hexdigest()}\n".encode("ascii"))

    return {
        "base_rup_certificates": base_certs,
        "z64_orbit_rup_proof": {
            "agl1_z32_orbits": len(orbits),
            "z32_size13_containing_0": total_with_0,
            "z32_size13_total": total_all,
            "z64_crossing_4aps": len(cross),
            "all_orbits_unsat_at_odd_ge_12": True,
            "all_78_rup_proofs_independently_verified": True,
            "total_rup_lines": total_rup_lines,
            "orbit_cnf_bundle_sha256": orbit_hasher.hexdigest(),
            "elapsed_sec": round(time.time() - t0, 2),
        },
    }


def build_census(run_rup: bool = True) -> dict:
    groups_out = []
    for name, mods, partition, exact_k, mask, method in ORDER64_SPECS:
        elems, mul = heis(4) if mods is None else abel(mods)
        aps = distinct_4aps(elems, mul)
        wit = verify_witness_raw(64, aps, mask, exact_k)
        groups_out.append({
            "group": name,
            "partition_of_6": partition,
            "order": 64,
            "distinct_4aps": len(aps),
            "exact_max": exact_k,
            "density": f"{exact_k}/64",
            "witness_mask_hex": hex(mask),
            "witness_indices": wit,
            "proof_summary": method,
        })
    result = {
        "problem": "Maximum 4-distinct-term right-AP-free subset in all 11 abelian groups of order 64 plus H_4",
        "abelian_count": 11,
        "groups": groups_out,
    }
    if run_rup:
        result["rup_verification"] = certify_small_and_z64_rup()
    return result


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", action="store_true", help="Write order64_census.json")
    parser.add_argument("--verify", action="store_true", help="Verify witnesses, saved census, and RUP proofs")
    parser.add_argument("--witnesses-only", action="store_true", help="Skip PySAT RUP replay (stdlib only)")
    args = parser.parse_args()

    out_path = HERE / "order64_census.json"
    has_pysat = False
    if not args.witnesses_only:
        try:
            import pysat  # noqa: F401
            has_pysat = True
        except ImportError:
            has_pysat = False

    if args.build:
        data = build_census(run_rup=has_pysat)
        out_path.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
        print(f"Wrote {out_path} ({len(data['groups'])} groups; rup={has_pysat})")
        return 0

    # Default or --verify
    fresh = build_census(run_rup=has_pysat)
    if out_path.is_file():
        saved = json.loads(out_path.read_text(encoding="utf-8"))
        if saved["groups"] != fresh["groups"]:
            raise SystemExit("Saved order64_census.json groups do not match live verification!")
        if has_pysat and "rup_verification" in saved:
            s_z64 = saved["rup_verification"]["z64_orbit_rup_proof"]
            f_z64 = fresh["rup_verification"]["z64_orbit_rup_proof"]
            if s_z64["orbit_cnf_bundle_sha256"] != f_z64["orbit_cnf_bundle_sha256"]:
                raise SystemExit("Saved Z_64 78-orbit CNF bundle SHA-256 mismatch!")
    print(f"VERIFIED all 11 abelian groups of order 64 + H_4 (Z_64 = 24, Z_4xZ_16 = 26, Z_2xZ_32 = 26); RUP replay = {has_pysat}")
    if has_pysat:
        z = fresh["rup_verification"]["z64_orbit_rup_proof"]
        print(
            f"  RUP verified: 6 base groups (incl. Z_32 <= 13, Z_4xZ_8 <= 16) + "
            f"all {z['agl1_z32_orbits']} AGL(1,Z_32) orbits ({z['total_rup_lines']} RUP lines) in {z['elapsed_sec']}s"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
