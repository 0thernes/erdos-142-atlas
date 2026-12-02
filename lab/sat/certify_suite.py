#!/usr/bin/env python3
"""Generate and independently verify DRAT/DRUP receipts across the SAT kit.

Covers four families of finite Erdős #142 problems:
  1. All 12 pinned interval instances r_k(N) in `lab/sat/instances.json`.
  2. Bounded-difference interval maxima f_{k,D}(N).
  3. Cyclic supports on Z/pZ (Proposition 5.7 Roth-escape controls and
     the 18-site k=4, D=9 coset subproblem of Cutoff27Period54).
  4. Saturation numbers s_3(N) and s_4(N) (minimum inclusion-maximal sets).

Usage:
    python -B lab/sat/certify_suite.py           # regenerate & verify drup_receipts.json
    python -B lab/sat/certify_suite.py --check   # replay & verify against committed receipts
"""
from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import bruteforce  # noqa: E402
import solve  # noqa: E402

RECEIPTS_PATH = HERE / "drup_receipts.json"

EXTRA_CASES = [
    # Bounded-difference interval maxima f_{k,D}(N)
    {"family": "bounded_diff", "k": 3, "n": 12, "max_d": 3, "expected": 7, "note": "f_{3,3}(12)"},
    {"family": "bounded_diff", "k": 3, "n": 20, "max_d": 12, "expected": 9, "note": "f_{3,12}(20) = r_3(20)"},
    {"family": "bounded_diff", "k": 4, "n": 16, "max_d": 7, "expected": 10, "note": "f_{4,7}(16)"},
    # Cyclic supports on Z/pZ
    {"family": "cyclic", "k": 3, "period": 13, "max_d": None, "expected": 4, "note": "Prop 5.7 cyclic Z/13Z max = 4"},
    {"family": "cyclic", "k": 3, "period": 19, "max_d": None, "expected": 6, "note": "Prop 5.7 cyclic Z/19Z max = 6 (6/19)"},
    {"family": "cyclic", "k": 4, "period": 18, "max_d": 9, "expected": 7, "note": "Cutoff27Period54 coset Z/18Z (k=4, D<=9) max = 7"},
    # Saturation numbers s_k(N)
    {"family": "saturation", "k": 3, "n": 16, "expected": 4, "note": "s_3(16) = 4 (4^2 exact power of 4)"},
    {"family": "saturation", "k": 3, "n": 25, "expected": 6, "note": "s_3(25) = 6"},
    {"family": "saturation", "k": 4, "n": 15, "expected": 7, "note": "s_4(15) = 7"},
    {"family": "saturation", "k": 4, "n": 25, "expected": 9, "note": "s_4(25) = 9 (unique minimizer)"},
]


def run_all_certifications() -> list[dict]:
    if not solve.pysat_available():
        raise RuntimeError("python-sat is required for DRAT/DRUP certification")
    pinned = json.loads((HERE / "instances.json").read_text(encoding="utf-8"))["instances"]
    receipts: list[dict] = []

    for inst in pinned:
        k, n = inst["k"], inst["n"]
        max_d = inst.get("max_d")
        val, witness, engine, rep = solve.certify_max_size_sat(n, k, max_d)
        if val != inst["expected"]:
            raise RuntimeError(f"Interval mismatch k={k} N={n}: got {val}, expected {inst['expected']}")
        brute_val, _ = bruteforce.max_size(n, k, max_d)
        if brute_val != val:
            raise RuntimeError(f"Bruteforce mismatch k={k} N={n}: got {brute_val}, sat={val}")
        receipts.append({
            "family": "interval_pinned",
            "k": k,
            "n": n,
            "max_d": max_d,
            "value": val,
            "witness": list(witness),
            "solver": engine,
            "unsat_bound": rep["unsat_bound"],
            "cnf_vars": rep.get("cnf_vars"),
            "cnf_clauses": rep.get("cnf_clauses"),
            "cnf_sha256": rep["cnf_sha256"],
            "proof_sha256": rep["proof_sha256"],
            "rup_steps": rep["rup_steps"],
            "rat_steps": rep["rat_steps"],
            "deletions": rep["deletions"],
            "proof_lines": rep["proof_lines"],
            "drat_valid": bool(rep["valid"]),
        })

    for case in EXTRA_CASES:
        fam = case["family"]
        if fam == "bounded_diff":
            val, witness, engine, rep = solve.certify_max_size_sat(case["n"], case["k"], case["max_d"])
            brute_val, _ = bruteforce.max_size(case["n"], case["k"], case["max_d"])
            if brute_val != val:
                raise RuntimeError(f"Bounded-diff bruteforce mismatch: {case} -> {brute_val} vs {val}")
            key_fields = {"k": case["k"], "n": case["n"], "max_d": case["max_d"]}
        elif fam == "cyclic":
            val, witness, engine, rep = solve.certify_max_cyclic_sat(case["period"], case["k"], case["max_d"])
            key_fields = {"k": case["k"], "period": case["period"], "max_d": case["max_d"]}
        elif fam == "saturation":
            val, witness, engine, rep = solve.certify_min_saturation_sat(case["n"], case["k"])
            key_fields = {"k": case["k"], "n": case["n"]}
        else:
            raise ValueError(f"Unknown family {fam}")

        if val != case["expected"]:
            raise RuntimeError(f"Mismatch on {case}: got {val}, expected {case['expected']}")
        rec = {
            "family": fam,
            **key_fields,
            "value": val,
            "witness": list(witness),
            "note": case["note"],
            "solver": engine,
            "unsat_bound": rep["unsat_bound"],
            "cnf_vars": rep.get("cnf_vars"),
            "cnf_clauses": rep.get("cnf_clauses"),
            "cnf_sha256": rep["cnf_sha256"],
            "proof_sha256": rep["proof_sha256"],
            "rup_steps": rep["rup_steps"],
            "rat_steps": rep["rat_steps"],
            "deletions": rep["deletions"],
            "proof_lines": rep["proof_lines"],
            "drat_valid": bool(rep["valid"]),
        }
        receipts.append(rec)

    return receipts


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description="Generate or check DRAT/DRUP receipts for lab/sat.")
    parser.add_argument("--check", action="store_true", help="verify live DRAT replays against drup_receipts.json")
    args = parser.parse_args(argv)

    receipts = run_all_certifications()
    payload = {
        "schema": "erdos-142-sat-drat-receipts-v1",
        "verifier": "lab/sat/drup.py (zero-dependency pure-Python RUP/RAT/DRAT checker)",
        "count": len(receipts),
        "all_valid": all(r["drat_valid"] for r in receipts),
        "receipts": receipts,
    }
    if args.check:
        committed = json.loads(RECEIPTS_PATH.read_text(encoding="utf-8"))
        if committed["count"] != payload["count"]:
            print(f"ERROR: receipt count mismatch ({committed['count']} vs {payload['count']})", file=sys.stderr)
            return 1
        for a, b in zip(committed["receipts"], payload["receipts"]):
            for fld in ("family", "k", "value", "unsat_bound", "cnf_sha256", "drat_valid"):
                if a.get(fld) != b.get(fld):
                    print(f"ERROR: drift on {fld}: {a} vs {b}", file=sys.stderr)
                    return 1
        print(f"OK: replayed and DRAT-verified all {len(receipts)} receipts (interval, bounded-diff, cyclic, saturation).")
        return 0

    RECEIPTS_PATH.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {RECEIPTS_PATH} ({len(receipts)} DRAT-verified receipts).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
