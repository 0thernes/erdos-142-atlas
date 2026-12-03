#!/usr/bin/env python3
"""Zero-dependency, zero-float integer verifier for Round-2 Sherali-Adams LP certificates on H_3(N).

Uses ONLY Python 3 standard library integer arithmetic (zero SciPy, zero NumPy, zero floats).
Reconstructs every symbolic inequality from scratch from its tag:
  - ("atom", (a,b,c), mask): prod_{i in (a,b,c)} (x_i if bit else 1-x_i) >= 0
  - ("ap0", (a,b,c)): 2 - x_a - x_b - x_c >= 0  (checked that (a,b,c) is a genuine 3-AP)
  - ("ap2", (a,b,c), (u,v), kind): factor(kind, u, v) * (2 - x_a - x_b - x_c) >= 0

Verifies that every weight w > 0 is an integer, expands the exact integer linear combination
sum_k w_k * row_k(y) <= rhs_num, absorbs any nonnegative column residuals over [0, 1] (with
y_T = 0 on genuine 3-APs T), and checks that the proved rational bound matches the recorded
certificate and (when --require-below-half is passed) proves SA_R2(N)/N < 1/2 strictly.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import sys
from fractions import Fraction
from itertools import combinations
from pathlib import Path


def mul_poly_int(p1: dict[tuple[int, ...], int], p2: dict[tuple[int, ...], int]) -> dict[tuple[int, ...], int]:
    out: dict[tuple[int, ...], int] = {}
    for s1, c1 in p1.items():
        for s2, c2 in p2.items():
            u = tuple(sorted(set(s1) | set(s2)))
            out[u] = out.get(u, 0) + c1 * c2
    return {k: v for k, v in out.items() if v != 0}


def is_3ap(t: tuple[int, int, int], n: int) -> bool:
    a, b, c = t
    return 0 <= a < b < c < n and (b - a) == (c - b)


def expand_tag_ge_zero(tag: list, n: int) -> dict[tuple[int, ...], int]:
    kind = tag[0]
    if kind == "atom":
        T = tuple(tag[1])
        mask = int(tag[2])
        if len(T) != 3 or not (0 <= T[0] < T[1] < T[2] < n) or not (0 <= mask < 8):
            raise ValueError(f"Invalid atom tag: {tag}")
        poly = {(): 1}
        for bit, v in enumerate(T):
            factor = {(v,): 1} if (mask >> bit) & 1 else {(): 1, (v,): -1}
            poly = mul_poly_int(poly, factor)
        return poly
    elif kind == "ap0":
        ap = tuple(tag[1])
        if not is_3ap(ap, n):
            raise ValueError(f"Tag ap0 is not a valid 3-AP: {ap}")
        a, b, c = ap
        return {(): 2, (a,): -1, (b,): -1, (c,): -1}
    elif kind == "ap2":
        ap = tuple(tag[1])
        pair = tuple(tag[2])
        fkind = int(tag[3])
        if not is_3ap(ap, n):
            raise ValueError(f"Tag ap2 is not a valid 3-AP: {ap}")
        if len(pair) != 2 or not (0 <= pair[0] < pair[1] < n) or fkind not in (0, 1, 2, 3):
            raise ValueError(f"Invalid ap2 pair/kind: {tag}")
        a, b, c = ap
        u, v = pair
        ap_poly = {(): 2, (a,): -1, (b,): -1, (c,): -1}
        factors = [
            {(u, v): 1},
            {(u,): 1, (u, v): -1},
            {(v,): 1, (u, v): -1},
            {(): 1, (u,): -1, (v,): -1, (u, v): 1},
        ]
        return mul_poly_int(ap_poly, factors[fkind])
    else:
        raise ValueError(f"Unknown tag kind: {kind}")


def verify_cert(path: Path, require_below_half: bool = False) -> dict:
    raw_bytes = path.read_bytes()
    sha256 = hashlib.sha256(raw_bytes).hexdigest()
    cert = json.loads(raw_bytes.decode("utf-8"))

    n = int(cert["n"])
    denom = int(cert["denominator"])
    if denom <= 0:
        raise ValueError("Denominator must be positive")

    col_sum: dict[tuple[int, ...], int] = {}
    rhs_num = 0
    for term in cert["terms"]:
        w = int(term["w"])
        if w <= 0:
            raise ValueError(f"Non-positive multiplier weight: {w}")
        poly = expand_tag_ge_zero(term["tag"], n)
        # poly(y) >= 0  <=>  sum_{S != ()} (-poly[S]) y_S <= poly[()]
        rhs_num += w * poly.get((), 0)
        for s, coeff in poly.items():
            if s == ():
                continue
            if len(s) > 3:
                raise ValueError(f"Degree > 3 monomial encountered: {s}")
            col_sum[s] = col_sum.get(s, 0) - w * coeff

    # Exact integer residual absorption over y_S in [0, 1], with y_T = 0 for every 3-AP T
    slack_num = 0
    for k in (1, 2, 3):
        for s in combinations(range(n), k):
            if k == 3 and is_3ap(s, n):
                continue
            target = denom if k == 1 else 0
            diff = target - col_sum.get(s, 0)
            if diff > 0:
                slack_num += diff

    upper = Fraction(rhs_num + slack_num, denom)
    per_site = upper / n

    if rhs_num != int(cert["rhs_numerator"]) or slack_num != int(cert["slack_numerator"]):
        raise AssertionError(
            f"Numerator mismatch in {path.name}: computed ({rhs_num}, {slack_num}) "
            f"vs recorded ({cert['rhs_numerator']}, {cert['slack_numerator']})"
        )
    if upper != Fraction(int(cert["upper_numerator"]), int(cert["upper_denominator"])):
        raise AssertionError(f"Upper bound fraction mismatch in {path.name}")

    below_half = per_site < Fraction(1, 2)
    if require_below_half and not below_half:
        raise AssertionError(f"N={n}: bound {per_site} is NOT strictly below 1/2!")

    return {
        "file": path.name,
        "sha256": sha256,
        "n": n,
        "active_terms": len(cert["terms"]),
        "upper": f"{upper.numerator}/{upper.denominator}",
        "upper_float": float(upper),
        "per_site": f"{per_site.numerator}/{per_site.denominator}",
        "per_site_float": float(per_site),
        "strictly_below_half": below_half,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Verify Round-2 Sherali-Adams rational dual certificates.")
    ap.add_argument("files", nargs="*", help="Certificate JSON files (defaults to neon4-dossier/lab/results/sa_round2_cert_N*.json)")
    ap.add_argument("--require-below-half", action="store_true", help="Fail unless upper/N < 1/2 strictly")
    args = ap.parse_args()

    if args.files:
        paths = [Path(f) for f in args.files]
    else:
        res_dir = Path(__file__).resolve().parent / "results"
        paths = sorted(
            res_dir.glob("sa_round2_cert_*.json"),
            key=lambda p: (int(json.loads(p.read_text(encoding="utf-8"))["n"]), p.name),
        )

    if not paths:
        print("No certificate files found.", file=sys.stderr)
        return 1

    for p in paths:
        req = args.require_below_half and (int(json.loads(p.read_text(encoding="utf-8"))["n"]) >= 17)
        info = verify_cert(p, require_below_half=req)
        status = "< 1/2 STRICT" if info["strictly_below_half"] else ">= 1/2"
        print(
            f"VERIFIED {info['file']}: N={info['n']:2d} | active={info['active_terms']:4d} | "
            f"SA_R2(N) <= {info['upper']} ({info['upper_float']:.8f}) | "
            f"per_site <= {info['per_site_float']:.8f} [{status}] | sha256={info['sha256'][:16]}..."
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
