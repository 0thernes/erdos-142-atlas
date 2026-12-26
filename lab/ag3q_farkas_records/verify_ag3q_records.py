#!/usr/bin/env python3
"""
Verify the finite and rational certificates for line-free sets in AG(3,q).

The certificate tests use integer and rational arithmetic. The limiting
argument is in the paper. Decimal approximations are for display only.
The finite inputs are the nine certificates in ParityFarkasCerts.lean,
the JSON at order 19 and the residue tables in Order19.lean.

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington
"""

from __future__ import annotations
import json
import math
import pathlib
import re
import sys
from fractions import Fraction
from typing import Dict, List, Tuple

ROOT = pathlib.Path(__file__).resolve().parent


# ==============================================================================
# 1. Exact Trivariate Polynomial Engine (u, r, rp) mirroring Affine3DGeom.lean
# ==============================================================================

Poly = Dict[Tuple[int, int, int], int]


def p_const(c: int) -> Poly:
    return {} if c == 0 else {(0, 0, 0): c}


def p_var(idx: int) -> Poly:
    e = [0, 0, 0]
    e[idx] = 1
    return {tuple(e): 1}


def p_add(a: Poly, b: Poly) -> Poly:
    out = dict(a)
    for k, v in b.items():
        nv = out.get(k, 0) + v
        if nv == 0:
            out.pop(k, None)
        else:
            out[k] = nv
    return out


def p_neg(a: Poly) -> Poly:
    return {k: -v for k, v in a.items()}


def p_sub(a: Poly, b: Poly) -> Poly:
    return p_add(a, p_neg(b))


def p_mul(a: Poly, b: Poly) -> Poly:
    out: Poly = {}
    for (u1, r1, rp1), v1 in a.items():
        for (u2, r2, rp2), v2 in b.items():
            k = (u1 + u2, r1 + r2, rp1 + rp2)
            nv = out.get(k, 0) + v1 * v2
            if nv == 0:
                out.pop(k, None)
            else:
                out[k] = nv
    return out


def p_pow(a: Poly, n: int) -> Poly:
    res = p_const(1)
    for _ in range(n):
        res = p_mul(res, a)
    return res


def homog_r(R: int, d_max: int, poly: Poly) -> Poly:
    r_plus_rp = p_add(p_var(1), p_var(2))
    r_pows = [p_pow(r_plus_rp, k) for k in range(d_max + 1)]
    out: Poly = {}
    for (eu, er, erp), c in poly.items():
        assert er <= d_max, f"r-degree {er} exceeds d_max={d_max}"
        assert erp == 0
        rem = d_max - er
        base = {(eu, er, 0): c * (R ** rem)}
        term = p_mul(base, r_pows[rem])
        out = p_add(out, term)
    return out


def bernstein_nonneg(R: int, d_max: int, poly: Poly) -> bool:
    hp = homog_r(R, d_max, poly)
    return all(v >= 0 for v in hp.values())


def verify_asymp_cert(c_num: int, c_den: int, den: int, D1n: int, dp1n: int, q0: int, d_max: int) -> bool:
    S = p_const(c_den)
    R = c_den - 1
    assert c_den > 0 and den > 0 and R > 0
    U = p_var(0)
    RV = p_var(1)
    Q = p_add(p_const(q0), U)
    deltaS = p_sub(p_mul(p_const(c_num), Q), RV)
    BS = p_add(p_mul(p_const(2 * c_den), p_mul(Q, Q)), deltaS)
    MS = p_add(deltaS, S)
    SmS = p_sub(p_mul(p_const(2 * c_den), Q), S)
    ScS = p_add(p_mul(p_const(2 * c_den), Q), deltaS)
    TwoQS = p_mul(p_const(2 * c_den), Q)
    Q1 = p_add(Q, p_const(1))

    def FplusS3(sS: Poly) -> Poly:
        D = p_sub(p_mul(Q1, sS), BS)
        QS = p_mul(S, Q)
        S2 = p_const(c_den * c_den)
        quad = p_add(p_mul(sS, sS), p_mul(QS, sS))
        tD = p_sub(p_mul(p_mul(D, Q1), p_mul(S, sS)), p_mul(QS, quad))
        t1 = p_mul(p_const(60 * c_den), p_mul(S2, p_mul(p_mul(Q, Q), Q1)))
        t2 = p_mul(p_const(52 * c_den), p_mul(S, p_mul(p_mul(Q, Q1), sS)))
        t3 = p_mul(p_sub(p_mul(p_const(13), QS), D), quad)
        tW = p_add(p_sub(t1, t2), t3)
        return p_mul(p_const(12), p_add(p_mul(p_const(D1n), tD), p_mul(p_const(den), tW)))

    def NumS(sS: Poly) -> Poly:
        D = p_sub(p_mul(Q1, sS), BS)
        QS = p_mul(S, Q)
        c1 = D1n - den - dp1n
        return p_add(p_mul(p_const(c1), p_sub(D, QS)), p_mul(p_const(20 * den), QS))

    def E4S2(sS: Poly) -> Poly:
        S2 = p_const(c_den * c_den)
        e1 = p_mul(sS, p_sub(sS, S))
        e2 = p_mul(p_const(8 * c_den), p_mul(Q1, sS))
        e3 = p_mul(p_const(20), p_mul(S2, p_mul(Q, Q1)))
        return p_add(p_sub(e1, e2), e3)

    def FminusS3(sS: Poly) -> Poly:
        return p_sub(FplusS3(sS), p_mul(NumS(sS), E4S2(sS)))

    DC_S3 = p_sub(FplusS3(SmS), FminusS3(ScS))
    AC_S4 = p_sub(p_mul(p_neg(DC_S3), SmS), p_mul(MS, FplusS3(SmS)))
    NegObjS4 = p_neg(p_add(p_mul(AC_S4, Q), p_mul(DC_S3, BS)))

    def PLoS4(tS: Poly) -> Poly:
        sS = p_add(TwoQS, tS)
        return p_add(p_add(AC_S4, p_mul(DC_S3, sS)), p_mul(MS, FminusS3(sS)))

    def PHiS4(tS: Poly) -> Poly:
        sS = p_add(p_add(ScS, S), tS)
        return p_add(p_add(AC_S4, p_mul(DC_S3, sS)), p_mul(MS, FplusS3(sS)))

    def cubic6(p0: Poly, p1: Poly, p2: Poly, p3: Poly):
        a3 = p_sub(p_add(p_sub(p3, p_mul(p_const(3), p2)), p_mul(p_const(3), p1)), p0)
        a2 = p_add(p_sub(p_add(p_mul(p_const(-3), p3), p_mul(p_const(12), p2)), p_mul(p_const(15), p1)), p_mul(p_const(6), p0))
        a1 = p_sub(p_add(p_sub(p_mul(p_const(2), p3), p_mul(p_const(9), p2)), p_mul(p_const(18), p1)), p_mul(p_const(11), p0))
        return a1, a2, a3

    a1, a2, a3 = cubic6(PLoS4(p_const(0)), PLoS4(S), PLoS4(p_const(2 * c_den)), PLoS4(p_const(3 * c_den)))
    S2 = p_const(c_den * c_den)
    qlo_c0 = p_neg(p_add(p_add(p_mul(S2, a1), p_mul(p_mul(S, a2), deltaS)), p_mul(a3, p_mul(deltaS, deltaS))))
    qlo_c1 = p_neg(p_add(p_mul(S, a2), p_mul(a3, deltaS)))
    qlo_c2 = p_neg(a3)

    _, h2, h3 = cubic6(PHiS4(p_const(0)), PHiS4(S), PHiS4(p_const(2 * c_den)), PHiS4(p_const(3 * c_den)))
    hi0 = PHiS4(p_const(0))
    hiEnd = PHiS4(p_mul(S, p_sub(Q, p_const(2))))

    checks = [
        ("num_sm <= 0", bernstein_nonneg(R, d_max, p_neg(NumS(SmS)))),
        ("num_2q >= 0", bernstein_nonneg(R, d_max, NumS(TwoQS))),
        ("neg_obj >= 1", bernstein_nonneg(R, d_max, p_sub(NegObjS4, p_const(1)))),
        ("qlo_c0 >= 0", bernstein_nonneg(R, d_max, qlo_c0)),
        ("qlo_c1 >= 0", bernstein_nonneg(R, d_max, qlo_c1)),
        ("qlo_c2 >= 0", bernstein_nonneg(R, d_max, qlo_c2)),
        ("hi0 >= 0", bernstein_nonneg(R, d_max, hi0)),
        ("hiEnd >= 0", bernstein_nonneg(R, d_max, hiEnd)),
        ("-h2 >= 0", bernstein_nonneg(R, d_max, p_neg(h2))),
        ("-h3 >= 0", bernstein_nonneg(R, d_max, p_neg(h3))),
    ]
    return all(ok for _, ok in checks)


# ==============================================================================
# 2. Exact Quartic Universal Constant Verification
# ==============================================================================

def verify_universal_quartic() -> float:
    # Q(a) = a^4 - 8 a^3 + 2 a^2 + 35 a - 20
    # Verify exact rational bracket [595901014827307 / 10^15, 595901014827308 / 10^15]
    def Q_frac(x: Fraction) -> Fraction:
        return x**4 - 8*x**3 + 2*x**2 + 35*x - 20

    lo = Fraction(595901014827307, 10**15)
    hi = Fraction(595901014827308, 10**15)
    assert Q_frac(lo) < 0 < Q_frac(hi), "Quartic root bracket failed!"
    # Verify derivative Q'(a) = 4a^3 - 24a^2 + 4a + 35 > 0 on [0, 1]:
    # 4a^3 - 24a^2 + 4a + 35 >= -24 + 35 = 11 > 0 for all a in [0, 1], so root is UNIQUE!
    elsholtz = math.sqrt(2.0) - 1.0
    alpha_star = float(lo)
    gain_pct = (alpha_star / elsholtz - 1.0) * 100.0
    print(f"[PASS] Universal quartic a^4 - 8a^3 + 2a^2 + 35a - 20 = 0:")
    print(f"       alpha* in ({float(lo):.15f}, {float(hi):.15f})  [unique root in (0, 1)]")
    print(f"       Elsholtz et al. (2025): sqrt(2) - 1 = {elsholtz:.15f}")
    print(f"       Improvement in linear coefficient: +{gain_pct:.2f}%")
    return alpha_star


# ==============================================================================
# 3. Exact PA & DP Certificate Verifiers (parsed directly from ParityFarkasCerts.lean)
# ==============================================================================

def exact_dp_min(weights: List[int], cnt: int, rem_max: int) -> int | None:
    prev: List[int | None] = [None] * (rem_max + 1)
    prev[0] = 0
    for _ in range(cnt):
        nxt: List[int | None] = [None] * (rem_max + 1)
        for r in range(rem_max + 1):
            best = None
            for si, w in enumerate(weights):
                if si <= r and prev[r - si] is not None:
                    v = prev[r - si] + w
                    if best is None or v < best:
                        best = v
            nxt[r] = best
        prev = nxt
    return prev[rem_max]


def verify_pa_cert(c: dict) -> Tuple[bool, int]:
    q, b = c["q"], c["b"]
    s_min = 2 * q - 1
    s_hi = b - (q - 1) * s_min
    nS = s_hi - s_min + 1
    Q2 = q * q + q + 1
    if not (q >= 3 and q % 2 == 1 and q * s_min <= b and s_hi <= q * q):
        return False, 0
    for j in range(q):
        i = j + 1
        g = c["gpp"][j]
        if g < 0:
            return False, 0
        if g > 0 and (b + q * i) % 2 != 1:
            return False, 0
        lhs = (q + 1) * c["ap"][j] + (b + q * i) * c["dp"][j] + q * g
        rhs = c["h0"] + i * c["h1"] + i * (i - 1) * c["h2"]
        if lhs > rhs:
            return False, 0
    for si in range(nS):
        s = s_min + si
        a0, a1, a2, b1, b2 = c["inner"][si]
        if b1 < 0 or b2 < 0:
            return False, 0
        for i in range(1, q + 1):
            if b + q * i < s + q * s_min:
                continue
            if s % 2 == 0:
                c1 = 1 if i % 2 == 0 else 0
                c2 = i if i % 2 == 0 else 0
            else:
                c1 = 1 if i % 2 == 1 else 0
                c2 = (q - i) if i % 2 == 0 else 0
            nu = c["ap"][i - 1] + c["dp"][i - 1] * s + (c["gpp"][i - 1] if s % 2 == 1 else 0)
            if a0 + i * a1 + i * (i - 1) * a2 + b1 * c1 + b2 * c2 > nu:
                return False, 0
        rhs2 = s if s % 2 == 0 else q * q - s
        dual_val = a0 * q * (q + 1) + a1 * (q + 1) * s + a2 * s * (s - 1) + b1 * (q + 1) + b2 * rhs2
        if c["ac"] + c["dc"] * s + c["gsq"] * s * (s - 1) + dual_val < 0:
            return False, 0
    exact_rhs = (
        (q * c["ac"] + b * c["dc"]) * Q2
        + c["gsq"] * (q + 1) * b * (b - 1)
        + c["h0"] * q * q * Q2
        + c["h1"] * Q2 * b
        + c["h2"] * b * (b - 1)
    )
    return exact_rhs < 0, exact_rhs


def verify_dp_cert(c: dict) -> Tuple[bool, int]:
    q, b = c["q"], c["b"]
    s_min = 2 * q - 1
    s_hi = b - (q - 1) * s_min
    nS = s_hi - s_min + 1
    Q2 = q * q + q + 1
    if not (q >= 3 and q % 2 == 1 and q * s_min <= b and s_hi <= q * q):
        return False, 0
    cm = exact_dp_min([-x for x in c["mu"]], q, b - q * s_min)
    if cm is not None and c["l0"] + cm < 0:
        return False, 0
    for j in range(q):
        i = j + 1
        pm = exact_dp_min([-x for x in c["nu"][j]], q + 1, b + q * i - (q + 1) * s_min)
        if pm is not None and c["h0"] + i * c["h1"] + i * (i - 1) * c["h2"] + pm < 0:
            return False, 0
    for si in range(nS):
        s = s_min + si
        a0, a1, a2, b1, b2 = c["inner"][si]
        if b1 < 0 or b2 < 0:
            return False, 0
        for i in range(1, q + 1):
            if b + q * i < s + q * s_min:
                continue
            if s % 2 == 0:
                c1 = 1 if i % 2 == 0 else 0
                c2 = i if i % 2 == 0 else 0
            else:
                c1 = 1 if i % 2 == 1 else 0
                c2 = (q - i) if i % 2 == 0 else 0
            if a0 + i * a1 + i * (i - 1) * a2 + b1 * c1 + b2 * c2 > c["nu"][i - 1][si]:
                return False, 0
        rhs2 = s if s % 2 == 0 else q * q - s
        dual_val = a0 * q * (q + 1) + a1 * (q + 1) * s + a2 * s * (s - 1) + b1 * (q + 1) + b2 * rhs2
        if c["mu"][si] + c["gsq"] * s * (s - 1) + dual_val < 0:
            return False, 0
    exact_rhs = (
        c["l0"] * Q2
        + c["gsq"] * (q + 1) * b * (b - 1)
        + c["h0"] * q * q * Q2
        + c["h1"] * Q2 * b
        + c["h2"] * b * (b - 1)
    )
    return exact_rhs < 0, exact_rhs


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"Duplicate certificate field {key!r}")
        result[key] = value
    return result


def check_q19(c: dict) -> Tuple[int, int]:
    """Check the precise claim made in the paper and the full integer dual."""
    scalars = {"q", "b", "s_min", "s_hi", "bound", "exact_rhs", "l0", "gsq", "h0", "h1", "h2"}
    if type(c) is not dict or c.keys() != scalars | {"mu", "nu", "inner_duals"}:
        raise ValueError("Unexpected field set in the q=19 certificate")
    if any(type(c[k]) is not int for k in scalars):
        raise ValueError("Certificate scalars must be integers")
    q, b = c["q"], c["b"]
    if (q, b) != (19, 733):
        raise ValueError("Expected q=19 and blocker size 733")

    # A smaller blocker can be enlarged to size b. Its complement is line-free.
    bound = q**3 - b - 1
    lo = 2 * q - 1
    hi = b - (q - 1) * lo
    if (c["bound"], c["s_min"], c["s_hi"]) != (bound, lo, hi):
        raise ValueError("Incorrect line-free bound or plane-size range")

    def integer_row(row, size):
        return type(row) is list and len(row) == size and all(type(x) is int for x in row)

    width = hi - lo + 1
    if not integer_row(c["mu"], width):
        raise ValueError("Expected one integer mu per plane size")
    for key, count, length in (("nu", q, width), ("inner_duals", width, 5)):
        rows = c[key]
        if type(rows) is not list or len(rows) != count or not all(integer_row(row, length) for row in rows):
            raise ValueError(f"Incorrect shape or non-integer entry in {key}")
    ok, rhs = verify_dp_cert(dict(c, inner=c["inner_duals"]))
    if not ok or rhs != c["exact_rhs"]:
        raise ValueError("Invalid q=19 dual certificate or incorrect reported right-hand side")
    return bound, rhs


def load_q19(path: pathlib.Path) -> dict:
    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique_object)


def verify_residues(c: dict, path: pathlib.Path) -> None:
    """Match the order-19 Lean literals to the JSON and check the compressed DP."""
    text = path.read_text(encoding="utf-8")
    cert = ["def cert19 : DPCert := {"]
    for field in ("q", "b", "l0", "gsq", "h0", "h1", "h2", "mu"):
        cert.append(f"  {field} := {c[field]}")
    for name, rows in (("nu", c["nu"]), ("inner", list(map(tuple, c["inner_duals"])))):
        cert.append(f"  {name} := [")
        cert.append(",\n".join("    " + str(row) for row in rows) + "]")
    cert.append("}")
    if text.count("\n".join(cert)) != 1:
        raise ValueError("Lean certificate differs from the JSON data")

    pattern = r"^def env(\d+) : Envelope := ⟨(-?\d+), (\[[^\n]+\])⟩$"
    entries = re.findall(pattern, text, re.MULTILINE)
    if [int(e[0]) for e in entries] != list(range(20)):
        raise ValueError("Missing or repeated residue table")
    scale = 840
    cells = inequalities = 0
    for (label, slope, offsets), w in zip(entries, [c["mu"], *c["nu"]]):
        j, m, a = int(label), int(slope), json.loads(offsets)
        if not a or a[0] != 0 or any(type(value) is not int for value in a):
            raise ValueError(f"Invalid residue offsets for row {j}")
        k = len(a)
        cells += k
        n = 19 if j == 0 else 20
        d = c["b"] + 19 * j - n * c["s_min"]
        upper = c["l0"] if j == 0 else c["h0"] + j*c["h1"] + j*(j-1)*c["h2"]
        for r in range(k):
            for i, weight in enumerate(w[:d+1]):
                inequalities += 1
                if a[r] + scale * weight > scale * w[0] + i*m + a[(r+i) % k]:
                    raise ValueError(f"Invalid transition at row {j}, residue {r}, index {i}")
        if scale * n * w[0] + d*m + a[d % k] > scale * upper:
            raise ValueError(f"Invalid terminal bound at row {j}")
    print(f"[PASS] 20 residue tables, {cells} entries, {inequalities} transitions.")


def prime_comparison(p: int) -> int | None:
    """Elsholtz et al. (2025), Corollary 1.4 and Theorems 1.5 and 1.6."""
    if p < 3 or any(p % k == 0 for k in range(2, math.isqrt(p) + 1)):
        return None
    # The two separate small-prime theorems give strict integer bounds.
    if p in (5, 7):
        return {5: 73, 7: 242}[p]
    a = 2*p**5 - 4*p**4 + 2*p**3 - p**2 + 4*p - 2
    d = 8*p**6 - 20*p**5 + 17*p**4 - 12*p**3 + 20*p**2 - 16*p + 4
    # For integral a and positive integral m, floor((a - sqrt(d))/m)
    # equals (a - ceil(sqrt(d))) // m. Check the floor by squaring.
    ceiling = math.isqrt(d - 1) + 1
    m = 2*p**2
    bound = (a - ceiling) // m
    assert a - m*bound >= 0 and (a - m*bound)**2 >= d
    assert a - m*(bound + 1) < 0 or (a - m*(bound + 1))**2 < d
    return bound


def parse_lean_certs(lean_path: pathlib.Path) -> Tuple[dict, List[dict]]:
    text = lean_path.read_text(encoding="utf-8")

    def parse_block(header_re: str) -> List[str]:
        blocks = []
        for m in re.finditer(header_re, text):
            start = m.end()
            depth = 1
            i = start
            while i < len(text) and depth > 0:
                if text[i] == "{":
                    depth += 1
                elif text[i] == "}":
                    depth -= 1
                i += 1
            blocks.append(text[start : i - 1])
        return blocks

    def parse_fields(blk: str) -> dict:
        out = {}
        # Match `name := value` up to `,` followed by newline + identifier or end
        for m in re.finditer(r"(\w+)\s*:=\s*(.+?)(?=,\s*\n\s*\w+\s*:=|\Z)", blk, re.S):
            k = m.group(1)
            raw = m.group(2).strip().rstrip(",")
            # Convert Lean tuples (...) to JSON arrays [...]
            js = raw.replace("(", "[").replace(")", "]")
            out[k] = json.loads(js)
        return out

    dp_blocks = parse_block(r"def\s+cert_dp_q\d+\s*:\s*DPCert\s*:=\s*\{")
    pa_blocks = parse_block(r"def\s+cert_pa_q\d+\s*:\s*PACert\s*:=\s*\{")
    assert len(dp_blocks) == 1, f"Expected 1 DP cert in Lean, found {len(dp_blocks)}"
    assert len(pa_blocks) == 8, f"Expected 8 PA certs in Lean, found {len(pa_blocks)}"
    return parse_fields(dp_blocks[0]), [parse_fields(b) for b in pa_blocks]


# ==============================================================================
# 4. Real Geometric Blocking-Set Sanity Checks in AG(3, 3) and AG(3, 5)
# ==============================================================================

def verify_real_geometry(q: int, B: set) -> None:
    """Exhaustively check ALL Affine3DBlocker & OddAffine3DBlocker axioms on a real set B in F_q^3."""
    pts = [(x, y, z) for x in range(q) for y in range(q) for z in range(q)]
    b = len(B)
    # Canonical projective directions (a, b, c) with first nonzero entry = 1
    dirs = []
    for a in range(q):
        for b0 in range(q):
            for c in range(q):
                if (a, b0, c) == (0, 0, 0):
                    continue
                for v in (a, b0, c):
                    if v != 0:
                        if v == 1:
                            dirs.append((a, b0, c))
                        break
    assert len(dirs) == q * q + q + 1

    # Enumerate all planes: (a, b0, c) . (x, y, z) = d (mod q)
    planes = []
    for a, b0, c in dirs:
        par_class = []
        for d in range(q):
            P = {(x, y, z) for (x, y, z) in pts if (a * x + b0 * y + c * z) % q == d}
            s = len(P & B)
            assert 2 * q - 1 <= s <= q * q, f"JBS failed for q={q}: s={s}"
            par_class.append((P, s))
        assert sum(s for _, s in par_class) == b
        planes.extend(par_class)
    assert len(planes) == q * (q * q + q + 1)

    # Enumerate all affine lines
    lines = []
    for dx, dy, dz in dirs:
        seen = set()
        for p in pts:
            if p in seen:
                continue
            L = frozenset(((p[0] + t * dx) % q, (p[1] + t * dy) % q, (p[2] + t * dz) % q) for t in range(q))
            seen.update(L)
            occ = len(L & B)
            assert occ >= 1, f"Missed line in AG(3, {q})!"
            lines.append((L, occ))
    assert len(lines) == q * q * (q * q + q + 1)

    # Check global moments
    assert sum(occ for _, occ in lines) == (q * q + q + 1) * b
    assert sum(occ * (occ - 1) for _, occ in lines) == b * (b - 1)
    assert sum(s * (s - 1) for _, s in planes) == (q + 1) * b * (b - 1)

    # Check parity and low-secant exclusion on EVERY plane
    s_min = 2 * q - 1
    for P, s in planes:
        t = [0] * (q + 1)
        for L, occ in lines:
            if L.issubset(P):
                t[occ] += 1
        assert sum(t[1:]) == q * (q + 1)
        assert sum(i * t[i] for i in range(1, q + 1)) == (q + 1) * s
        assert sum(i * (i - 1) * t[i] for i in range(1, q + 1)) == s * (s - 1)
        for i in range(1, q + 1):
            if b + q * i < s + q * s_min:
                assert t[i] == 0
        if s % 2 == 0:
            assert sum(t[i] for i in range(2, q + 1, 2)) >= q + 1
            assert sum(i * t[i] for i in range(2, q + 1, 2)) >= s
        else:
            assert sum(t[i] for i in range(1, q + 1, 2)) >= q + 1
            assert sum((q - i) * t[i] for i in range(2, q + 1, 2)) >= q * q - s


def main() -> int:
    if not __debug__:
        raise RuntimeError("Run without -O so every assertion is checked")
    print("=" * 78)
    print("Arithmetic checks for affine three-space")
    print("=" * 78)

    # 1. Universal quartic constant
    verify_universal_quartic()

    # 2. All 3 explicit all-q Bernstein certificates (matching AsymptoticBound.lean)
    asymp_cases = [
        ("c = 7/12 (0.58333 q), q >= 300", 7, 12, 3, -30, -136, 300, 8),
        ("c = 59/100 (0.59000 q), q >= 600", 59, 100, 4, -39, -179, 600, 8),
        ("c = 119/200 (0.59500 q), q >= 15000", 119, 200, 20, -191, -884, 15000, 8),
    ]
    for label, cn, cd, den, D1n, dp1n, q0, dm in asymp_cases:
        ok = verify_asymp_cert(cn, cd, den, D1n, dp1n, q0, dm)
        assert ok, f"Asymptotic Bernstein cert FAILED: {label}"
        print(f"[PASS] All-q Bernstein cert: {label}")

    # 3. All 9 Lean-embedded finite certificates (1 DP + 8 Zero-DP PA)
    lean_file = ROOT / "ParityFarkasCerts.lean"
    dp5, pa_list = parse_lean_certs(lean_file)

    expected = {(7, 101), (9, 166), (11, 247), (13, 344),
                (17, 587), (19, 732), (23, 1070), (25, 1263)}
    if (dp5["q"], dp5["b"]) != (5, 52) or {(c["q"], c["b"]) for c in pa_list} != expected:
        raise ValueError("Unexpected targets in ParityFarkasCerts.lean")
    ok5, rhs5 = verify_dp_cert(dp5)
    assert ok5, "q=5 DP cert failed!"
    print(f"[PASS] Lean DP cert  AG(3,  5): b=  52 -> r_5  <=    72  (exact_rhs={rhs5})")

    for c in pa_list:
        ok, rhs = verify_pa_cert(c)
        q, b = c["q"], c["b"]
        assert ok, f"q={q} PA cert failed!"
        bnd = q**3 - b - 1
        comparison = prime_comparison(q)
        note = f", prime comparison={comparison}" if comparison is not None else ""
        print(f"[PASS] Lean PA cert AG(3, {q}): b={b} -> r_{q} <= {bnd} "
              f"(exact_rhs={rhs}{note})")

    c19 = load_q19(ROOT / "dp_cert_q19_b733.json")
    bound19, rhs19 = check_q19(c19)
    verify_residues(c19, ROOT / "Order19.lean")
    print(f"[PASS] Exact DP certificate q=19 b=733 bound={bound19} "
          f"exact_rhs={rhs19} prime comparison={prime_comparison(19)}")

    # 5. Real geometric sanity checks (AG(3, 3) b = 18 paraboloid cap complement, AG(3, 5) b = 61)
    # In F_3^3, cap of size 9: z = x^2 + y^2 (mod 3) has no 3 collinear points! Complement size = 18!
    B3_18 = {(x, y, z) for x in range(3) for y in range(3) for z in range(3) if z != (x*x + y*y) % 3}
    assert len(B3_18) == 18
    verify_real_geometry(3, B3_18)
    # In F_5^3, union of 3 coordinate hyperplanes x=0, y=0, z=0 has size 5^3 - 4^3 = 61!
    B5_61 = {(x, y, z) for x in range(5) for y in range(5) for z in range(5) if x == 0 or y == 0 or z == 0}
    assert len(B5_61) == 61
    verify_real_geometry(5, B5_61)
    print("[PASS] Real geometry sanity: AG(3, 3) b=18 & AG(3, 5) b=61 satisfy ALL incidence/parity axioms.")

    # 6. Negative tamper controls (must REJECT!)
    bad_pa = dict(pa_list[0])
    bad_pa["h0"] = bad_pa["h0"] - 10**9  # breaks pencil bound
    ok_bad1, _ = verify_pa_cert(bad_pa)
    assert not ok_bad1, "Negative control 1 (tampered PA h0) was NOT rejected!"

    ok_bad2 = verify_asymp_cert(6, 10, 20, -191, -884, 15000, 8)  # 0.60 > alpha* = 0.5959!
    assert not ok_bad2, "Negative control 2 (0.60 > alpha*) was NOT rejected!"

    bad_dp = dict(dp5)
    bad_dp["l0"] = bad_dp["l0"] - 10**9
    ok_bad3, _ = verify_dp_cert(bad_dp)
    assert not ok_bad3, "Negative control 3 (tampered DP l0) was NOT rejected!"
    for field in ("q", "b", "bound", "exact_rhs"):
        try:
            check_q19({**c19, field: c19[field] + 1})
        except ValueError:
            continue
        raise AssertionError(f"Accepted a changed q=19 field: {field}")
    print("[PASS] Rejected three invalid certificates and four changed q=19 fields.")
    print("All certificate checks passed.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
