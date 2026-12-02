#!/usr/bin/env python3
"""Reproducible suite of certified Erdős #142 SAT/RUP proofs (pure stdlib).

Certifies exact values across all three core finite problem families:
  1. Classical Roth / van der Waerden numbers r_k(N):
     SAT witness of size m  +  RUP-certified UNSAT for size >= m + 1.
  2. Bounded-difference extremal values f_{k,D}(n) (progressions with 1 <= d <= D):
     SAT witness of size m  +  RUP-certified UNSAT for size >= m + 1.
  3. Saturation numbers s_3(N) (minimum inclusion-maximal 3-AP-free subset):
     SAT witness of size m  +  RUP-certified UNSAT for size <= m - 1.

Every witness is verified both against the raw DIMACS CNF (verify_rup.verify_model)
and combinatorially without CNF. Every UNSAT upper/lower bound is emitted as a
pure RUP proof by cdcl_rup.py and independently verified by verify_rup.py.

Usage:
    python -B lab/sat/certified_proofs.py            # generate & verify receipts.jsonl
    python -B lab/sat/certified_proofs.py --verify   # replay & check receipts.jsonl 100%
"""
from __future__ import annotations

import argparse
import json
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import cdcl_rup  # noqa: E402
import encode  # noqa: E402
import verify_rup  # noqa: E402

DEFAULT_RECEIPTS = HERE / "receipts.jsonl"

# Pinned benchmark suite (all values independently cross-checked against
# lab/out/results.json, lab/sat/bruteforce.py, and lab/tsotchke_fit/maximal_spectrum.tsv).
SUITE: list[dict] = [
    # Family 1: Classical Roth / van der Waerden numbers r_k(N)
    {"instance_id": "r3_N9",  "family": "r_k", "k": 3, "n": 9,  "expected": 5},
    {"instance_id": "r3_N14", "family": "r_k", "k": 3, "n": 14, "expected": 8},
    {"instance_id": "r3_N18", "family": "r_k", "k": 3, "n": 18, "expected": 8},
    {"instance_id": "r3_N20", "family": "r_k", "k": 3, "n": 20, "expected": 9},
    {"instance_id": "r3_N24", "family": "r_k", "k": 3, "n": 24, "expected": 10},
    {"instance_id": "r3_N26", "family": "r_k", "k": 3, "n": 26, "expected": 11},
    {"instance_id": "r4_N11", "family": "r_k", "k": 4, "n": 11, "expected": 8},
    {"instance_id": "r4_N14", "family": "r_k", "k": 4, "n": 14, "expected": 9},
    {"instance_id": "r4_N20", "family": "r_k", "k": 4, "n": 20, "expected": 12},
    {"instance_id": "r5_N12", "family": "r_k", "k": 5, "n": 12, "expected": 10},
    {"instance_id": "r5_N16", "family": "r_k", "k": 5, "n": 16, "expected": 13},
    # Family 2: Bounded-difference extremal values f_{k,D}(n)
    {"instance_id": "f3_D3_N12", "family": "f_k_D", "k": 3, "max_d": 3, "n": 12, "expected": 7},
    {"instance_id": "f3_D4_N18", "family": "f_k_D", "k": 3, "max_d": 4, "n": 18, "expected": 9},
    {"instance_id": "f3_D4_N24", "family": "f_k_D", "k": 3, "max_d": 4, "n": 24, "expected": 12},
    {"instance_id": "f4_D3_N12", "family": "f_k_D", "k": 4, "max_d": 3, "n": 12, "expected": 8},
    {"instance_id": "f4_D3_N14", "family": "f_k_D", "k": 4, "max_d": 3, "n": 14, "expected": 10},
    {"instance_id": "f4_D4_N14", "family": "f_k_D", "k": 4, "max_d": 4, "n": 14, "expected": 9},
    # Family 3: Saturation numbers s_3(N) (minimum inclusion-maximal 3-AP-free set)
    {"instance_id": "s3_N9",  "family": "s_3", "n": 9,  "expected": 4},
    {"instance_id": "s3_N14", "family": "s_3", "n": 14, "expected": 4},
    {"instance_id": "s3_N16", "family": "s_3", "n": 16, "expected": 4},
    {"instance_id": "s3_N17", "family": "s_3", "n": 17, "expected": 5},
    {"instance_id": "s3_N18", "family": "s_3", "n": 18, "expected": 6},
    {"instance_id": "s3_N20", "family": "s_3", "n": 20, "expected": 6},
]


def encode_seq_atmost(lits: list[int], bound: int, next_var: int) -> tuple[list[list[int]], int]:
    """Sinz (2005) sequential counter encoding of sum(lits) <= bound."""
    n = len(lits)
    if bound < 0:
        return [[]], next_var
    if bound >= n:
        return [], next_var
    if bound == 0:
        return [[-x] for x in lits], next_var
    s: dict[tuple[int, int], int] = {}
    for i in range(1, n):
        for j in range(1, bound + 1):
            s[(i, j)] = next_var
            next_var += 1
    clauses: list[list[int]] = [[-lits[0], s[(1, 1)]]]
    for j in range(2, bound + 1):
        clauses.append([-s[(1, j)]])
    for i in range(2, n):
        xi = lits[i - 1]
        clauses.append([-xi, s[(i, 1)]])
        clauses.append([-s[(i - 1, 1)], s[(i, 1)]])
        for j in range(2, bound + 1):
            clauses.append([-xi, -s[(i - 1, j - 1)], s[(i, j)]])
            clauses.append([-s[(i - 1, j)], s[(i, j)]])
        clauses.append([-xi, -s[(i - 1, bound)]])
    clauses.append([-lits[n - 1], -s[(n - 1, bound)]])
    return clauses, next_var


def encode_seq_atleast(lits: list[int], bound: int, next_var: int) -> tuple[list[list[int]], int]:
    """Encode sum(lits) >= bound via sum(-lits) <= len(lits) - bound."""
    return encode_seq_atmost([-x for x in lits], len(lits) - bound, next_var)


def build_ap_atleast_cnf(n: int, k: int, bound: int, max_d: int | None = None) -> tuple[int, list[list[int]]]:
    """CNF for: S subseteq {1..n} is k-AP-free (step <= max_d if set) AND |S| >= bound."""
    n_vars, base_clauses, _records = encode.build_cnf(n, k, max_d=max_d)
    card_clauses, next_var = encode_seq_atleast(list(range(1, n + 1)), bound, n_vars + 1)
    return next_var - 1, base_clauses + card_clauses


def build_saturation_atmost_cnf(n: int, max_size: int) -> tuple[int, list[list[int]]]:
    """CNF for: S subseteq {1..n} is inclusion-maximal 3-AP-free AND |S| <= max_size.

    Variables 1..n represent membership x_i <=> i in S.
    For each unordered pair {u, w} participating in a 3-AP inside {1..n}, an
    auxiliary variable z_{u,w} encodes (x_u AND x_w). Maximality requires that
    every site v in {1..n} satisfies: x_v OR OR_{(u,w) completes 3-AP with v} z_{u,w}.
    """
    _nv, clauses, records = encode.build_cnf(n, 3)
    pairs_for: dict[int, list[int]] = {v: [] for v in range(1, n + 1)}
    pair_var: dict[tuple[int, int], int] = {}
    next_var = n + 1
    for (a, b, c), _start, _step in records:
        for target, u, w in ((a, b, c), (b, a, c), (c, a, b)):
            key = (u, w) if u < w else (w, u)
            if key not in pair_var:
                z = next_var
                next_var += 1
                pair_var[key] = z
                clauses.append([-z, key[0]])
                clauses.append([-z, key[1]])
                clauses.append([z, -key[0], -key[1]])
            pairs_for[target].append(pair_var[key])
    for v in range(1, n + 1):
        clauses.append([v] + pairs_for[v])
    card_clauses, next_var = encode_seq_atmost(list(range(1, n + 1)), max_size, next_var)
    clauses.extend(card_clauses)
    return next_var - 1, clauses


def is_ap_free_direct(elements: list[int], n: int, k: int, max_d: int | None = None) -> bool:
    """Direct combinatorial k-AP-free verifier (zero shared code with CNF)."""
    s = set(elements)
    if any(not (1 <= x <= n) for x in s):
        return False
    largest_d = (n - 1) // (k - 1)
    if max_d is not None:
        largest_d = min(largest_d, max_d)
    for d in range(1, largest_d + 1):
        for a in range(1, n - (k - 1) * d + 1):
            if all((a + j * d) in s for j in range(k)):
                return False
    return True


def is_maximal_3ap_free_direct(elements: list[int], n: int) -> bool:
    """Direct combinatorial verifier for inclusion-maximal 3-AP-free subset of {1..n}."""
    if not is_ap_free_direct(elements, n, 3):
        return False
    s = set(elements)
    for v in range(1, n + 1):
        if v in s:
            continue
        # Adding v must complete a non-constant 3-AP with two elements of s
        blocked = False
        for u in s:
            # v as left/right endpoint: (v, u, 2u-v) or (2u-v, u, v)
            w_ext = 2 * u - v
            if w_ext != u and w_ext in s:
                blocked = True
                break
            # v as midpoint: (u, v, 2v-u)
            w_mid = 2 * v - u
            if w_mid != u and w_mid in s:
                blocked = True
                break
        if not blocked:
            return False
    return True


def certify_instance(spec: dict) -> dict:
    """Solve and independently certify one Erdős #142 instance (both SAT and UNSAT sides)."""
    family = spec["family"]
    n = spec["n"]
    m = spec["expected"]

    if family in ("r_k", "f_k_D"):
        k = spec["k"]
        max_d = spec.get("max_d")
        claim = f"r_{k}({n}) = {m}" if family == "r_k" else f"f_{{{k},{max_d}}}({n}) = {m}"
        unsat_bound = f">= {m + 1}"

        # Lower bound: SAT witness at size >= m
        nv_sat, cl_sat = build_ap_atleast_cnf(n, k, m, max_d=max_d)
        cnf_sat = cdcl_rup.format_dimacs(nv_sat, cl_sat)
        res_sat = cdcl_rup.solve_dimacs(cnf_sat, emit_proof=False)
        if not res_sat["sat"]:
            raise RuntimeError(f"{spec['instance_id']}: expected SAT at >= {m}, got UNSAT")
        model_ok, model_info = verify_rup.verify_model(cnf_sat, res_sat["model"])
        if not model_ok:
            raise RuntimeError(f"{spec['instance_id']}: model failed verify_model: {model_info['error']}")
        witness = sorted(lit for lit in res_sat["model"] if 1 <= lit <= n)
        if len(witness) != m or not is_ap_free_direct(witness, n, k, max_d=max_d):
            raise RuntimeError(f"{spec['instance_id']}: witness {witness} failed direct AP-free check")

        # Upper bound: RUP-certified UNSAT at size >= m + 1
        nv_un, cl_un = build_ap_atleast_cnf(n, k, m + 1, max_d=max_d)
        cnf_un = cdcl_rup.format_dimacs(nv_un, cl_un)
        res_un = cdcl_rup.solve_dimacs(cnf_un, emit_proof=True)
        if res_un["sat"]:
            raise RuntimeError(f"{spec['instance_id']}: expected UNSAT at >= {m + 1}, got SAT")
        rup_ok, rup_info = verify_rup.verify_rup(cnf_un, res_un["proof"])
        if not rup_ok:
            raise RuntimeError(f"{spec['instance_id']}: RUP verification failed: {rup_info['error']}")

    elif family == "s_3":
        claim = f"s_3({n}) = {m}"
        unsat_bound = f"<= {m - 1}"

        # Upper bound: SAT witness of inclusion-maximal 3-AP-free set of size <= m
        nv_sat, cl_sat = build_saturation_atmost_cnf(n, m)
        cnf_sat = cdcl_rup.format_dimacs(nv_sat, cl_sat)
        res_sat = cdcl_rup.solve_dimacs(cnf_sat, emit_proof=False)
        if not res_sat["sat"]:
            raise RuntimeError(f"{spec['instance_id']}: expected SAT at <= {m}, got UNSAT")
        model_ok, model_info = verify_rup.verify_model(cnf_sat, res_sat["model"])
        if not model_ok:
            raise RuntimeError(f"{spec['instance_id']}: model failed verify_model: {model_info['error']}")
        witness = sorted(lit for lit in res_sat["model"] if 1 <= lit <= n)
        if len(witness) != m or not is_maximal_3ap_free_direct(witness, n):
            raise RuntimeError(f"{spec['instance_id']}: witness {witness} failed direct saturation check")

        # Lower bound: RUP-certified UNSAT for inclusion-maximal 3-AP-free set of size <= m - 1
        nv_un, cl_un = build_saturation_atmost_cnf(n, m - 1)
        cnf_un = cdcl_rup.format_dimacs(nv_un, cl_un)
        res_un = cdcl_rup.solve_dimacs(cnf_un, emit_proof=True)
        if res_un["sat"]:
            raise RuntimeError(f"{spec['instance_id']}: expected UNSAT at <= {m - 1}, got SAT")
        rup_ok, rup_info = verify_rup.verify_rup(cnf_un, res_un["proof"])
        if not rup_ok:
            raise RuntimeError(f"{spec['instance_id']}: RUP verification failed: {rup_info['error']}")
    else:
        raise ValueError(f"unknown family: {family!r}")

    return {
        "instance_id": spec["instance_id"],
        "family": family,
        "claim": claim,
        "n_vars": rup_info["n_vars"],
        "n_clauses": rup_info["n_clauses"],
        "witness": witness,
        "unsat_bound": unsat_bound,
        "cnf_sha256": rup_info["cnf_sha256"],
        "rup_sha256": rup_info["rup_sha256"],
        "rup_steps": res_un["proof_steps"],
        "verifier_ok": bool(model_ok and rup_ok),
    }


def generate_receipts(receipts_path: Path = DEFAULT_RECEIPTS, suite: list[dict] = SUITE) -> list[dict]:
    """Run the full certification suite and write deterministic JSONL receipts."""
    receipts = [certify_instance(spec) for spec in suite]
    lines = [json.dumps(r, separators=(",", ":")) for r in receipts]
    receipts_path.write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")
    return receipts


def verify_receipts(receipts_path: Path = DEFAULT_RECEIPTS, suite: list[dict] = SUITE) -> tuple[bool, list[str]]:
    """Re-generate CNFs, re-solve, independently RUP-verify, and match receipts.jsonl 100%."""
    errors: list[str] = []
    if not receipts_path.exists():
        return False, [f"receipts file not found: {receipts_path}"]
    raw_lines = [ln for ln in receipts_path.read_text(encoding="utf-8").splitlines() if ln.strip()]
    stored = [json.loads(ln) for ln in raw_lines]
    if len(stored) != len(suite):
        errors.append(f"receipt count mismatch: file has {len(stored)}, suite has {len(suite)}")
        return False, errors

    for expected_rec, spec in zip(stored, suite):
        actual = certify_instance(spec)
        if not actual["verifier_ok"]:
            errors.append(f"{spec['instance_id']}: verifier_ok is False")
        if actual != expected_rec:
            diffs = [k for k in set(actual) | set(expected_rec) if actual.get(k) != expected_rec.get(k)]
            errors.append(f"{spec['instance_id']}: mismatch in fields {diffs}")
    return len(errors) == 0, errors


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Generate or verify certified Erdős #142 SAT/RUP receipts.")
    parser.add_argument("--verify", action="store_true", help="replay suite and verify receipts.jsonl matches 100%")
    parser.add_argument("--receipts", type=Path, default=DEFAULT_RECEIPTS, help="path to receipts.jsonl")
    args = parser.parse_args(argv)

    t0 = time.perf_counter()
    if args.verify:
        ok, errors = verify_receipts(args.receipts)
        dt = time.perf_counter() - t0
        if ok:
            print(f"VERIFIED {len(SUITE)}/{len(SUITE)} certified Erdős #142 SAT/RUP receipts in {dt:.3f}s")
            return 0
        for err in errors:
            print(f"ERROR: {err}", file=sys.stderr)
        return 1

    receipts = generate_receipts(args.receipts)
    dt = time.perf_counter() - t0
    for r in receipts:
        print(f"  [{r['family']:5s}] {r['instance_id']:10s} {r['claim']:16s} "
              f"vars={r['n_vars']:3d} cl={r['n_clauses']:4d} rup_steps={r['rup_steps']:4d} "
              f"ok={r['verifier_ok']} cnf={r['cnf_sha256'][:12]} rup={r['rup_sha256'][:12]}")
    print(f"Wrote {len(receipts)} certified receipts to {args.receipts} in {dt:.3f}s")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
