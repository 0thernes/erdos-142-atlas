#!/usr/bin/env python3
"""
Generate ZERO-Mathlib pure-kernel Lean 4 certificate modules for RowMemoryBehrend (n = 24,576):
  - RowMemoryBehrend/CertCore.lean      (NTree, QInt, all exact boolean checkers)
  - RowMemoryBehrend/WitnessW.lean      (depth-15 NTree for w[0..32767])
  - RowMemoryBehrend/WitnessS.lean      (depth-15 NTree for sums[0..32767])
  - RowMemoryBehrend/WitnessS2.lean     (depth-15 NTree for sums2[0..32767])
  - RowMemoryBehrend/WitnessS3.lean     (depth-15 NTree for sums3[0..32767])
  - RowMemoryBehrend/WitnessChecks.lean (prefix sums, table bounds, slopes, affine, chi, S-proxy,
                                         non-grid breakpoints x_* & x_**, and all 21 mark knots)
  - RowMemoryBehrend/Cert00.lean .. Cert15.lean (all 22,641 ordinary nodes split across 16 files)

Every certificate theorem uses pure kernel `decide` (ZERO `native_decide`, ZERO `sorry`,
ZERO custom axioms, ZERO Mathlib imports).
"""
from __future__ import annotations

import json
from fractions import Fraction as Q
from math import lcm
from pathlib import Path

ROOT = Path(r"L:\Erdos 142\04_Research_Campaigns\10_Dec14_Omni_Breakthroughs\07_end_to_end_row_memory_behrend_4c_world_record")
MOD_DIR = ROOT / "RowMemoryBehrend"
WITNESS_JSON = ROOT / "witness_24576_e11.json"


def build_tree_expr(vals: list[int], lo: int, hi: int) -> str:
    if hi - lo == 1:
        v = vals[lo]
        return f"(.leaf ({v}))" if v < 0 else f"(.leaf {v})"
    mid = (lo + hi) // 2
    return f"(.node {build_tree_expr(vals, lo, mid)} {build_tree_expr(vals, mid, hi)})"


def emit_tree_module(mod_name: str, def_name: str, vals: list[int], doc: str) -> None:
    assert len(vals) == 32768
    lines = [
        "import RowMemoryBehrend.CertCore",
        "",
        f"/-! # {doc} (`RowMemoryBehrend.{mod_name}`) -/",
        "",
        "set_option autoImplicit false",
        "set_option relaxedAutoImplicit false",
        "set_option maxRecDepth 200000",
        "",
        "namespace RowMemoryBehrend.Cert",
        "",
    ]
    # 16 chunks of 2048 = 2^11
    for c in range(16):
        lo = c * 2048
        hi = (c + 1) * 2048
        # Further split each 2048 chunk into 8 subchunks of 256 = 2^8 for ultra-fast elaboration
        for s in range(8):
            slo = lo + s * 256
            shi = slo + 256
            expr = build_tree_expr(vals, slo, shi)
            lines.append(f"private def {def_name}_{c}_{s} : NTree :=\n  {expr}")
        lines.append(
            f"private def {def_name}_{c} : NTree :=\n"
            f"  .node (.node (.node {def_name}_{c}_0 {def_name}_{c}_1) (.node {def_name}_{c}_2 {def_name}_{c}_3))\n"
            f"        (.node (.node {def_name}_{c}_4 {def_name}_{c}_5) (.node {def_name}_{c}_6 {def_name}_{c}_7))"
        )
    lines.append(
        f"def {def_name} : NTree :=\n"
        f"  .node (.node (.node (.node {def_name}_0 {def_name}_1) (.node {def_name}_2 {def_name}_3))\n"
        f"               (.node (.node {def_name}_4 {def_name}_5) (.node {def_name}_6 {def_name}_7)))\n"
        f"        (.node (.node (.node {def_name}_8 {def_name}_9) (.node {def_name}_10 {def_name}_11))\n"
        f"               (.node (.node {def_name}_12 {def_name}_13) (.node {def_name}_14 {def_name}_15)))"
    )
    lines.append("")
    lines.append("end RowMemoryBehrend.Cert")
    lines.append("")
    (MOD_DIR / f"{mod_name}.lean").write_text("\n".join(lines), encoding="utf-8")


def main() -> None:
    d = json.loads(WITNESS_JSON.read_text(encoding="utf-8"))
    w: list[int] = d["w"]
    assert len(w) == 32769
    n = d["n"]
    j0 = d["j0"]
    j1 = d["j1"]
    unit = d["unit"]
    pieces = d["pieces"]
    step = d["step"]
    q = pieces * step
    first = n // 2 + j1
    last = 4 * n // 3
    assert n == 24576 and j0 == 9058 and j1 == 10352 and pieces == 20 and step == 11
    assert first == 22640 and last == 32768 and unit == 1100000000000
    assert w[last] == unit and w[last - 1] == unit

    a = Q(n, 4 * j0)
    B = Q(n, 2 * j1)
    g = B - 2 * a
    T = q * B / n
    L, R = -Q(1, 2), Q(5, 6)
    lo, hi = -Q(1, 3), Q(2, 3)
    r = Q(j0, n)
    kappa = Q(*d["kappa"])
    lam = Q(*d["lam"])
    aux = Q(*d["aux"])
    b0, b1 = Q(130, 100), Q(85, 100)
    alpha0, alpha1 = Q(26764, 100000), Q(-15179, 100000)
    eps_m, c_chi = Q(19, 10000), Q(225, 1000)
    g0 = (b0 + b1 * (kappa - Q(1, 3))) / (4 * lam)
    g1 = (b1 * g) / (4 * lam)
    p1 = alpha0 - alpha1 * Q(1, 3)
    p2 = alpha1 * g
    chi_neg = Q(4147, 100000)
    chi_pos = Q(311, 2500)
    m_mix = Q(301, 1000000)
    den = 13587
    den2 = den * den
    M2 = 2 * n * den

    # Build prefix sums
    sums, sums2, sums3 = [0], [0], [0]
    for u_v, v_v in zip(w, w[1:]):
        sums3.append(sums3[-1] + 4 * sums2[-1] + 6 * sums[-1] + 3 * u_v + v_v)
        sums2.append(sums2[-1] + 3 * sums[-1] + 2 * u_v + v_v)
        sums.append(sums[-1] + u_v + v_v)

    # Exact integer multipliers for ordinary nodes
    K_base = Q(1, 8 * n * den2 * unit)
    K_inner = kappa / (8 * lam * g * n * n * den2**2 * unit)
    K_p1 = kappa * kappa * p1 / (8 * lam * n * M2**2)
    K_p2 = kappa * kappa * p2 / (12 * lam * n * M2**3)
    K_q1 = -kappa * kappa * g0 / (2 * n * n * M2)
    K_q2 = -kappa * kappa * g1 / (4 * n * n * M2**2)
    K_chi_neg = -kappa * kappa * chi_neg / (n * n)
    K_chi_pos = -kappa * kappa * chi_pos / (n * n)
    K_mix = -kappa * kappa * m_mix / n
    K_aux = -aux / unit
    all_K = [K_base, K_inner, K_p1, K_p2, K_q1, K_q2, K_chi_neg, K_chi_pos, K_mix, K_aux]
    D_ALL = 1
    for k in all_K:
        D_ALL = lcm(D_ALL, k.denominator)
    C_base, C_inner, C_p1, C_p2, C_q1, C_q2, C_chi_neg, C_chi_pos, C_mix, C_aux = [
        int(k * D_ALL) for k in all_K
    ]

    # Exact integer multipliers for S-proxy grid breakpoints k in [5104, 5773]
    # s_k = ((k - 4096) / 24576) / (-768/4529) = -4529 * (k - 4096) / 18874368
    # Let uK = k - 4096, D_S = 18874368, s_k = (-4529 * uK) / D_S.
    # err(k) = (w[k]/unit + kappa * s_k * (p1 + p2 * s_k)) / (2 * lam) - (alpha0 + alpha1 * s_k)
    #        = A_w * w[k] + A_0 + A_1 * uK + A_2 * uK^2, check |err(k)| <= 8499 / 100000000 (0.00008499)!
    DS = 18874368
    sc = Q(-4529, DS)
    A_w = Q(1, 2 * lam * unit)
    A_0 = -alpha0
    A_1 = kappa * p1 * sc / (2 * lam) - alpha1 * sc
    A_2 = kappa * p2 * sc * sc / (2 * lam)
    S_tol = Q(8499, 100000000)
    D_SP = 1
    for coeff in [A_w, A_0, A_1, A_2, S_tol]:
        D_SP = lcm(D_SP, coeff.denominator)
    SP_w = int(A_w * D_SP)
    SP_0 = int(A_0 * D_SP)
    SP_1 = int(A_1 * D_SP)
    SP_2 = int(A_2 * D_SP)
    SP_tol = int(S_tol * D_SP)

    # Verify S-proxy grid check in Python first
    for k in range(5104, 5774):
        uK = k - 4096
        val = SP_w * w[k] + SP_0 + SP_1 * uK + SP_2 * uK * uK
        assert -SP_tol <= val <= SP_tol, f"S-proxy grid failed at k={k}"

    # Emit CertCore.lean (ZERO Mathlib!)
    cert_core = f'''/-!
# Zero-Mathlib Pure-Kernel Certificate Engine (`RowMemoryBehrend.CertCore`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington, USA
License: Apache-2.0

Self-contained pure-Lean-4 (`Init` only, ZERO Mathlib imports) verification engine for the
`n = 24,576`, `j0 = 9,058`, `j1 = 10,352`, `den = 13,587`, `last = 32,768 = 2^15`
one-row-memory Behrend `4c` witness. All checks execute inside the Lean 4 kernel via `decide`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RowMemoryBehrend.Cert

/-- Complete binary lookup tree of arbitrary-precision integers (depth 15 stores `32,768` entries). -/
inductive NTree where
  | leaf (v : Int)
  | node (l r : NTree)

/-- Lookup `idx < 2^depth` in a depth-`depth` `NTree`. -/
def NTree.get : Nat → NTree → Nat → Int
  | 0, .leaf v, _ => v
  | 0, .node l _, _ => NTree.get 0 l 0
  | _ + 1, .leaf v, _ => v
  | d + 1, .node l r, idx =>
      let half := 1 <<< d
      if idx < half then NTree.get d l idx else NTree.get d r (idx - half)

/-- Balanced depth-`d` universal boolean check over `[base, base + 2^d)`. -/
def checkAllPow2 : Nat → Nat → (Nat → Bool) → Bool
  | 0, base, f => f base
  | d + 1, base, f =>
      checkAllPow2 d base f && checkAllPow2 d (base + (1 <<< d)) f

/-- Structurally recursive balanced check over `[base, base + 2^d) ∩ [lo, hi)` (ZERO Acc.rec!). -/
def checkRangePow2 : Nat → Nat → Nat → Nat → (Nat → Bool) → Bool
  | 0, base, lo, hi, f => if lo ≤ base && base < hi then f base else true
  | d + 1, base, lo, hi, f =>
      let mid := base + (1 <<< d)
      (if lo < mid then checkRangePow2 d base lo hi f else true) &&
      (if mid < hi then checkRangePow2 d mid lo hi f else true)

/-- Balanced structurally-recursive boolean check over `[lo, hi) ⊆ [0, 32768)`. -/
def checkRange (lo hi : Nat) (f : Nat → Bool) : Bool :=
  checkRangePow2 15 0 lo hi f

/-- Fixed integer grid & scaling constants. -/
def nC : Int := {n}
def firstC : Nat := {first}
def lastC : Nat := {last}
def unitC : Int := {unit}
def denC : Int := {den}
def den2C : Int := {den2}
def rPosC : Int := 290028102
def rCentC : Int := {2 * 290028102 - n * den}

/-- Witness entry `w[i]` for `0 ≤ i ≤ 32768` (`w[32768] = unitC`). -/
def wAt (w : NTree) (i : Nat) : Int :=
  if i < lastC then w.get 15 i else unitC

/-- Scaled primitive `d^2 * sums[idx] + 2 * d * rem * w[idx] + rem^2 * (w[idx+1] - w[idx])`
at non-negative integer locator `pos = idx * d + rem`. -/
def primPos (w s : NTree) (pos d : Int) : Int :=
  let idx := (pos / d).toNat
  let rem := pos % d
  let wi := wAt w idx
  let w1 := wAt w (idx + 1)
  let si := s.get 15 idx
  d * d * si + 2 * d * rem * wi + rem * rem * (w1 - wi)

/-! ### Exact Ordinary-Node Integer Multipliers (`D_ALL` = 58-digit common denominator) -/

def D_ORD : Int := {D_ALL}
def C_base : Int := {C_base}
def C_inner : Int := {C_inner}
def C_p1 : Int := {C_p1}
def C_p2 : Int := {C_p2}
def C_q1 : Int := {C_q1}
def C_q2 : Int := {C_q2}
def C_chi_neg : Int := {C_chi_neg}
def C_chi_pos : Int := {C_chi_pos}
def C_mix : Int := {C_mix}
def C_aux : Int := {C_aux}

/-- Pure-`Int` zero-`gcd` check of `D_ORD * (R_B^* W(x_i) - aux * W(x_i)) ≥ 0` at ordinary node `i`. -/
def checkOrdNode (w s : NTree) (i : Nat) : Bool :=
  let xN : Int := (i : Int) - 12288
  let gx_s : Int := -2304 * xN
  let bxm_s : Int := 16128 * xN - 166957056
  let A_pos : Int := max gx_s bxm_s + 55652352
  let bgx_s : Int := 18432 * xN
  let U_pos : Int := A_pos + 333914112 + min 0 bgx_s
  let D_pos : Int := 500871168 - 2 * A_pos
  let E_pos : Int := D_pos - 2 * min 166957056 (max 0 bgx_s)
  let base_int : Int :=
    2 * (primPos w s U_pos denC - primPos w s A_pos denC) +
    primPos w s D_pos denC - primPos w s E_pos denC
  let tp : Int := min rPosC U_pos
  let up : Int := A_pos
  let vp : Int := rPosC
  let yp : Int := min rPosC E_pos
  let inner_int : Int :=
    primPos w s (1140817563648 - 2304 * tp) den2C -
    primPos w s (1140817563648 - 2304 * up) den2C -
    primPos w s (1140817563648 - 2304 * vp) den2C +
    primPos w s (1140817563648 - 2304 * yp) den2C
  let tc : Int := 2 * tp - 333914112
  let uc : Int := 2 * up - 333914112
  let vc : Int := 2 * vp - 333914112
  let yc : Int := 2 * yp - 333914112
  let p2_int : Int := tc * tc - uc * uc - vc * vc + yc * yc
  let p3_int : Int := tc * tc * tc - uc * uc * uc - vc * vc * vc + yc * yc * yc
  let q1_int : Int := (rCentC - uc) + 2 * (rCentC - yc)
  let q2_int : Int := (rCentC * rCentC - uc * uc) + 2 * (rCentC * rCentC - yc * yc)
  let c_chi_t : Int := if xN > 0 then C_chi_pos else C_chi_neg
  let xAbs : Int := if xN ≥ 0 then xN else -xN
  let xSq : Int := xN * xN
  let val : Int :=
    C_base * base_int +
    C_inner * xN * inner_int +
    C_p1 * xN * p2_int +
    C_p2 * xN * p3_int +
    C_q1 * xSq * q1_int +
    C_q2 * xSq * q2_int +
    c_chi_t * xSq +
    C_mix * xAbs +
    C_aux * wAt w i
  decide (0 ≤ val)

/-! ### Prefix-Sum Recurrence, Global Table Bounds, Affine Slope, Chi Box, and S-Proxy -/

/-- Verify prefix sums `s, s2, s3` at cell `i < 32768`. -/
def checkPrefixCell (w s s2 s3 : NTree) (i : Nat) : Bool :=
  if i + 1 < lastC then
    let u := wAt w i
    let v := wAt w (i + 1)
    let si := s.get 15 i
    let s2i := s2.get 15 i
    let s3i := s3.get 15 i
    decide (s.get 15 (i + 1) = si + u + v) &&
    decide (s2.get 15 (i + 1) = s2i + 3 * si + 2 * u + v) &&
    decide (s3.get 15 (i + 1) = s3i + 4 * s2i + 6 * si + 3 * u + v)
  else true

/-- Verify global bounds `3/20 ≤ W ≤ 1`, slope bounds `W' ∈ [-3/1000, 108/100]`,
`W|_{[1/4, 5/6]} ≥ 4/5`, and `W = 1` on `[1/(2B)+T/B, 5/6]` at every cell `i < 32768`. -/
def checkTableCell (w : NTree) (i : Nat) : Bool :=
  let u := wAt w i
  let v := wAt w (i + 1)
  let diff := v - u
  decide (3 * unitC ≤ 20 * u) &&
  decide (u ≤ unitC) &&
  decide (-3 * unitC ≤ 1000 * nC * diff) &&
  decide (100 * nC * diff ≤ 108 * unitC) &&
  (if i ≥ 18432 then decide (4 * unitC ≤ 5 * u) else true) &&
  (if i ≥ 22860 then decide (u = unitC) else true)

/-- Verify affine slope `W'(s) ≤ b0 + b1*s` and `W(s) ≤ 42/100` on cells `2395 .. 6345` covering `[A_lo, A_hi]`. -/
def checkAffineCell (w : NTree) (i : Nat) : Bool :=
  let u := wAt w i
  let v := wAt w (i + 1)
  decide (100 * u ≤ 42 * unitC) &&
  decide (100 * nC * (v - u) ≤ (130 * nC + 85 * ((i : Int) - 12288)) * unitC)

/-- Verify `W ≤ 26/100` on cells `2374 .. 2746` covering `[Ac_lo, Ac_hi]` for the `χ` bound. -/
def checkChiCell (w : NTree) (i : Nat) : Bool :=
  decide (100 * wAt w i ≤ 26 * unitC)

/-- Verify piecewise linearity of `W` on the 20 mark pieces (`22640 .. 22860`) and `H' ≤ 1/16`. -/
def checkMarkPieces (w : NTree) : Bool :=
  checkRange 0 20 fun p =>
    let base := firstC + 11 * p
    let u0 := wAt w base
    let u1 := wAt w (base + 11)
    -- `16 * 20 * (u1 - u0) ≤ T * unit = (55 / 5176) * unit`
    decide (16 * 20 * 5176 * (u1 - u0) ≤ 55 * unitC) &&
    checkRange 1 11 fun r =>
      decide (11 * (wAt w (base + r) - u0) = (r : Int) * (u1 - u0))

/-- Exact integer S-proxy constants for `|S(s_k) - (α0 + α1 * s_k)| ≤ 8499 / 10^8` at grid breakpoints `k ∈ [5104, 5773]`. -/
def D_SP : Int := {D_SP}
def SP_w : Int := {SP_w}
def SP_0 : Int := {SP_0}
def SP_1 : Int := {SP_1}
def SP_2 : Int := {SP_2}
def SP_tol : Int := {SP_tol}

def checkSProxyGridCell (w : NTree) (k : Nat) : Bool :=
  let uK : Int := (k : Int) - 4096
  let val : Int := SP_w * wAt w k + SP_0 + SP_1 * uK + SP_2 * uK * uK
  decide (-SP_tol ≤ val && val ≤ SP_tol)

/-! ### Exact Rational Pair `QInt` (Used ONLY for 2 Breakpoints, 2 S-Proxy Endpoints, and 21 Mark Knots) -/

/-- Exact rational pair `num / den` (invariant `den > 0`). -/
structure QInt where
  num : Int
  den : Int
  deriving DecidableEq

def QInt.red (q : QInt) : QInt :=
  let g : Int := Int.ofNat (Nat.gcd q.num.natAbs q.den.natAbs)
  if g ≤ 1 then q else ⟨q.num / g, q.den / g⟩

def QInt.mk' (a b : Int) : QInt :=
  if b < 0 then QInt.red ⟨-a, -b⟩ else QInt.red ⟨a, b⟩

def QInt.add (x y : QInt) : QInt := QInt.red ⟨x.num * y.den + y.num * x.den, x.den * y.den⟩
def QInt.sub (x y : QInt) : QInt := QInt.red ⟨x.num * y.den - y.num * x.den, x.den * y.den⟩
def QInt.mul (x y : QInt) : QInt := QInt.red ⟨x.num * y.num, x.den * y.den⟩
def QInt.div (x y : QInt) : QInt := QInt.mk' (x.num * y.den) (x.den * y.num)
def QInt.neg (x : QInt) : QInt := ⟨-x.num, x.den⟩
def QInt.abs (x : QInt) : QInt := if x.num < 0 then ⟨-x.num, x.den⟩ else x
def QInt.le (x y : QInt) : Bool := decide (x.num * y.den ≤ y.num * x.den)
def QInt.lt (x y : QInt) : Bool := decide (x.num * y.den < y.num * x.den)
def QInt.min (x y : QInt) : QInt := if QInt.le x y then x else y
def QInt.max (x y : QInt) : QInt := if QInt.le x y then y else x

instance : Add QInt := ⟨QInt.add⟩
instance : Sub QInt := ⟨QInt.sub⟩
instance : Mul QInt := ⟨QInt.mul⟩
instance : Div QInt := ⟨QInt.div⟩
instance : Neg QInt := ⟨QInt.neg⟩

def qOfInt (a : Int) : QInt := ⟨a, 1⟩
def qB : QInt := ⟨768, 647⟩
def qG : QInt := ⟨-768, 4529⟩
def qT : QInt := ⟨55, 5176⟩
def qKappa : QInt := ⟨67, 10000⟩
def qR : QInt := ⟨4529, 12288⟩
def qLo : QInt := ⟨-1, 3⟩
def qHi : QInt := ⟨2, 3⟩
def qHalf : QInt := ⟨1, 2⟩
def qLam : QInt := ⟨116103669, 200000000⟩
def qG0 : QInt := ⟨{g0.numerator}, {g0.denominator}⟩
def qG1 : QInt := ⟨{g1.numerator}, {g1.denominator}⟩
def qP1 : QInt := ⟨{p1.numerator}, {p1.denominator}⟩
def qP2 : QInt := ⟨{p2.numerator}, {p2.denominator}⟩
def qAlpha0 : QInt := ⟨26764, 100000⟩
def qAlpha1 : QInt := ⟨-15179, 100000⟩
def qChiNeg : QInt := ⟨4147, 100000⟩
def qChiPos : QInt := ⟨311, 2500⟩
def qMix : QInt := ⟨301, 1000000⟩

/-- Exact piecewise-linear `W(x)` evaluated at rational `x ∈ [-1/2, 5/6]`. -/
def evalWQ (w : NTree) (x : QInt) : QInt :=
  let qNum := nC * (2 * x.num + x.den)
  let qDen := 2 * x.den
  let idx := (qNum / qDen).toNat
  let rem := qNum % qDen
  let wi := wAt w idx
  let w1 := wAt w (idx + 1)
  QInt.red ⟨qDen * wi + rem * (w1 - wi), unitC * qDen⟩

/-- Exact 1st, 2nd, 3rd primitives `(P(x), H(x), J(x))` at rational `x ∈ [-1/2, 5/6]`. -/
def evalPHJQ (w s s2 s3 : NTree) (x : QInt) : QInt × QInt × QInt :=
  let qNum := nC * (2 * x.num + x.den)
  let qDen := 2 * x.den
  let idx := (qNum / qDen).toNat
  let rem := qNum % qDen
  let wi := wAt w idx
  let del := wAt w (idx + 1) - wi
  let si := s.get 15 idx
  let s2i := s2.get 15 idx
  let s3i := s3.get 15 idx
  let d2 := qDen * qDen
  let d3 := d2 * qDen
  let d4 := d3 * qDen
  let r2 := rem * rem
  let r3 := r2 * rem
  let r4 := r3 * rem
  let pN := d2 * si + 2 * qDen * rem * wi + r2 * del
  let hN := d3 * s2i + 3 * d2 * rem * si + 3 * qDen * r2 * wi + r3 * del
  let jN := d4 * s3i + 4 * d3 * rem * s2i + 6 * d2 * r2 * si + 4 * qDen * r3 * wi + r4 * del
  (QInt.red ⟨pN, 2 * nC * unitC * d2⟩,
   QInt.red ⟨hN, 6 * nC * nC * unitC * d3⟩,
   QInt.red ⟨jN, 24 * nC * nC * nC * unitC * d4⟩)

def evalPQ (w s : NTree) (x : QInt) : QInt :=
  let qNum := nC * (2 * x.num + x.den)
  let qDen := 2 * x.den
  let idx := (qNum / qDen).toNat
  let rem := qNum % qDen
  let wi := wAt w idx
  let del := wAt w (idx + 1) - wi
  let si := s.get 15 idx
  let d2 := qDen * qDen
  QInt.red ⟨d2 * si + 2 * qDen * rem * wi + rem * rem * del, 2 * nC * unitC * d2⟩

/-- Exact edge quadruple `(A, U, D, E)` at `(x, b)`. -/
def edgesQ (x b : QInt) : QInt × QInt × QInt × QInt :=
  let A := QInt.max (qG * x) (b * x - qHalf) + qLo
  let bgx := (b - qG) * x
  let U := A + qOfInt 1 + QInt.min (qOfInt 0) bgx
  let D := (qOfInt (-2)) * A
  let E := D - (qOfInt 2) * QInt.min qHalf (QInt.max (qOfInt 0) bgx)
  (A, U, D, E)

def quadIntQ (u : QInt) : QInt :=
  qG0 * (qR - u) + qG1 * (qR * qR - u * u) / qOfInt 2

/-- Exact `R_B^* W(x)` evaluated at rational `x`. -/
def evalRstarQ (w s : NTree) (x : QInt) : QInt :=
  let (A, U, D, E) := edgesQ x qB
  let E0 := QInt.min qR E
  let tp := QInt.min qR U
  let baseV := ((qOfInt 2) * (evalPQ w s U - evalPQ w s A) + evalPQ w s D - evalPQ w s E) / qOfInt 4
  let pSum := evalPQ w s (qG * tp + qLo) - evalPQ w s (qG * A + qLo) -
              evalPQ w s (qG * qR + qLo) + evalPQ w s (qG * E0 + qLo)
  let polyF := qP1 * (tp * tp - A * A - qR * qR + E0 * E0) / qOfInt 2 +
               qP2 * (tp * tp * tp - A * A * A - qR * qR * qR + E0 * E0 * E0) / qOfInt 3
  let jV := (pSum / qG + qKappa * polyF) / ((qOfInt 2) * qLam)
  let chiC := if QInt.lt (qOfInt 0) x then qChiPos else qChiNeg
  let ch := quadIntQ A / qOfInt 2 + quadIntQ E0 + chiC
  baseV + qKappa * x * jV / qOfInt 2 - qKappa * qKappa * (ch * x * x + qMix * QInt.abs x)

/-- Exact check `R_B^* W(x) ≥ lam * W(x) + curvUB / (8 * n^2)` at a non-grid breakpoint `x`. -/
def checkBreakpointQ (w s : NTree) (x : QInt) : Bool :=
  let margin : QInt := ⟨250, 100 * 8 * nC * nC⟩
  QInt.le (qLam * evalWQ w x + margin) (evalRstarQ w s x)

/-- Exact check `|S(s) - (α0 + α1 * s)| ≤ 8499 / 10^8` at rational endpoint `s`. -/
def checkSProxyEndpointQ (w : NTree) (sv : QInt) : Bool :=
  let sVal := (evalWQ w (qG * sv + qLo) + qKappa * sv * (qP1 + qP2 * sv)) / ((qOfInt 2) * qLam)
  let diff := QInt.abs (sVal - (qAlpha0 + qAlpha1 * sv))
  QInt.le diff ⟨8499, 100000000⟩

/-- Exact average `(H(y) - H(x)) / (y - x)` (or `P(x)` when `x = y`). -/
def averageQ (w s s2 s3 : NTree) (x y : QInt) : QInt :=
  let (px, hx, _) := evalPHJQ w s s2 s3 x
  if x == y then px else
    let (_, hy, _) := evalPHJQ w s s2 s3 y
    (hy - hx) / (y - x)

/-- Exact moment integral on a smooth subinterval `[x, y]` for linear endpoint `p ↦ q_`. -/
def momentQ (w s s2 s3 : NTree) (x y p q_ : QInt) (d2 d3 d4 d5 : QInt) : QInt :=
  let m := (q_ - p) / (y - x)
  let c := p - m * x
  let v := qG * p + qLo
  let mass :=
    if m.num == 0 then
      let (pv, _, _) := evalPHJQ w s s2 s3 v
      d2 * pv
    else
      let (_, hx, jx) := evalPHJQ w s s2 s3 v
      let (_, hy, jy) := evalPHJQ w s s2 s3 (qG * q_ + qLo)
      let sl := qG * m
      (y * hy - x * hx) / sl - (jy - jx) / (sl * sl)
  let poly2 := m * m * d4 + (qOfInt 2) * m * c * d3 + c * c * d2
  let poly3 := m * m * m * d5 + (qOfInt 3) * m * m * c * d4 + (qOfInt 3) * m * c * c * d3 + c * c * c * d2
  (mass / qG + qKappa * (qP1 * poly2 / qOfInt 2 + qP2 * poly3 / qOfInt 3)) / ((qOfInt 2) * qLam)

/-- Exact integral of `x^2 * quad_int(line(x))` on `[x, y]`. -/
def intX2QuadQ (x y p q_ : QInt) (d3 d4 d5 : QInt) : QInt :=
  let m := (q_ - p) / (y - x)
  let c := p - m * x
  (qG0 * qR + qG1 * qR * qR / qOfInt 2) * d3 -
  qG0 * (m * d4 + c * d3) -
  (qG1 / qOfInt 2) * (m * m * d5 + (qOfInt 2) * m * c * d4 + c * c * d3)

/-- Exact mark subinterval contribution on `[x, y]` at slope `b`. -/
def markSubQ (w s s2 s3 : NTree) (x y b : QInt) : QInt :=
  let (Ax, Ux, Dx, Ex) := edgesQ x b
  let (Ay, Uy, Dy, Ey) := edgesQ y b
  let E0x := QInt.min qR Ex
  let E0y := QInt.min qR Ey
  let sidePos : Bool := QInt.le (qOfInt 0) x
  let chiC := if sidePos then qChiPos else qChiNeg
  let x2 := x * x; let x3 := x2 * x; let x4 := x3 * x; let x5 := x4 * x
  let y2 := y * y; let y3 := y2 * y; let y4 := y3 * y; let y5 := y4 * y
  let d2 := (y2 - x2) / qOfInt 2
  let d3 := (y3 - x3) / qOfInt 3
  let d4 := (y4 - x4) / qOfInt 4
  let d5 := (y5 - x5) / qOfInt 5
  let aAvg := averageQ w s s2 s3 Ax Ay
  let uAvg := averageQ w s s2 s3 Ux Uy
  let dAvg := averageQ w s s2 s3 Dx Dy
  let eAvg := averageQ w s s2 s3 Ex Ey
  let main := (y - x) * ((qOfInt 2) * (uAvg - aAvg) + dAvg - eAvg) / qOfInt 4
  let tM := momentQ w s s2 s3 x y (QInt.min qR Ux) (QInt.min qR Uy) d2 d3 d4 d5
  let uM := momentQ w s s2 s3 x y Ax Ay d2 d3 d4 d5
  let vM := momentQ w s s2 s3 x y qR qR d2 d3 d4 d5
  let zM := momentQ w s s2 s3 x y E0x E0y d2 d3 d4 d5
  let chInt := intX2QuadQ x y Ax Ay d3 d4 d5 / qOfInt 2 +
               intX2QuadQ x y E0x E0y d3 d4 d5 + chiC * d3
  let corr := qKappa * (tM - uM - vM + zM) / qOfInt 2 -
              qKappa * qKappa * (chInt + qMix * QInt.abs d2)
  (main + corr) / qLam

/-- Exact mark integral `G_hat(t_m)` at knot `m ∈ 0 .. 20` (`t_m = m * T / 20`). -/
def evalMarkKnotQ (w s s2 s3 : NTree) (m : Nat) : QInt :=
  let tVal : QInt := QInt.red ⟨(m : Int) * 55, 20 * 5176⟩
  let b := qB * (qOfInt 1 - (qOfInt 3) * tVal)
  let cut := (qHi - qR) / b
  let x0 := qLo
  let x1 := -cut
  let x2 := qOfInt 0
  let x3 := cut / qOfInt 2
  let x4 := qHalf / (b - qG)
  let x5 := qHalf / b
  -- Area `∫_0^T H(u) du = (sums[first+q] - sums[first]) * B / (2 * n * unit)`
  let areaSum : Int := s.get 15 (firstC + 220) - s.get 15 firstC
  let areaQ : QInt := QInt.red ⟨areaSum * 768, 2 * nC * unitC * 647⟩
  let mass0 := qHi + (areaQ - qHalf - qT) / b
  let mass := mass0 +
    markSubQ w s s2 s3 x0 x1 b +
    markSubQ w s s2 s3 x1 x2 b +
    markSubQ w s s2 s3 x2 x3 b +
    markSubQ w s s2 s3 x3 x4 b +
    markSubQ w s s2 s3 x4 x5 b
  (qOfInt 3) * mass / qOfInt 4

/-- Exact check `G_hat(t_m) ≥ lam * H(t_m)` at mark knot `m ∈ 0 .. 20`. -/
def checkMarkKnot (w s s2 s3 : NTree) (m : Nat) : Bool :=
  let hKnot : QInt := QInt.red ⟨wAt w (firstC + 11 * m), unitC⟩
  QInt.le (qLam * hKnot) (evalMarkKnotQ w s s2 s3 m)

end RowMemoryBehrend.Cert
'''
    (MOD_DIR / "CertCore.lean").write_text(cert_core, encoding="utf-8")

    # Emit 4 tree modules (parallel build!)
    emit_tree_module("WitnessW", "wTree", w[:32768], "Piecewise-Linear Witness Values `w[0..32767]`")
    emit_tree_module("WitnessS", "sTree", sums[:32768], "First Prefix Sums `sums[0..32767]`")
    emit_tree_module("WitnessS2", "s2Tree", sums2[:32768], "Second Prefix Sums `sums2[0..32767]`")
    emit_tree_module("WitnessS3", "s3Tree", sums3[:32768], "Third Prefix Sums `sums3[0..32767]`")

    # Emit WitnessChecks.lean (all non-ordinary checks, pure kernel `decide`!)
    checks_lean = '''import RowMemoryBehrend.CertCore
import RowMemoryBehrend.WitnessW
import RowMemoryBehrend.WitnessS
import RowMemoryBehrend.WitnessS2
import RowMemoryBehrend.WitnessS3

/-!
# Pure-Kernel Global, Slope, S-Proxy, Breakpoint, and Mark Certificates
(`RowMemoryBehrend.WitnessChecks`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington, USA
License: Apache-2.0

Every theorem in this module is proved by pure Lean 4 kernel reduction (`decide`),
with ZERO Mathlib imports and ZERO `native_decide`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

namespace RowMemoryBehrend.Cert

theorem cert_prefix_base :
    sTree.get 15 0 = 0 ∧ s2Tree.get 15 0 = 0 ∧ s3Tree.get 15 0 = 0 := by decide

theorem cert_prefix_0 : checkAllPow2 13 0 (checkPrefixCell wTree sTree s2Tree s3Tree) = true := by decide
theorem cert_prefix_1 : checkAllPow2 13 8192 (checkPrefixCell wTree sTree s2Tree s3Tree) = true := by decide
theorem cert_prefix_2 : checkAllPow2 13 16384 (checkPrefixCell wTree sTree s2Tree s3Tree) = true := by decide
theorem cert_prefix_3 : checkAllPow2 13 24576 (checkPrefixCell wTree sTree s2Tree s3Tree) = true := by decide

theorem cert_table_0 : checkAllPow2 13 0 (checkTableCell wTree) = true := by decide
theorem cert_table_1 : checkAllPow2 13 8192 (checkTableCell wTree) = true := by decide
theorem cert_table_2 : checkAllPow2 13 16384 (checkTableCell wTree) = true := by decide
theorem cert_table_3 : checkAllPow2 13 24576 (checkTableCell wTree) = true := by decide

theorem cert_affine_all :
    checkRange 2395 6346 (checkAffineCell wTree) = true := by decide

theorem cert_chi_all :
    checkRange 2374 2747 (checkChiCell wTree) = true := by decide

theorem cert_mark_pieces :
    checkMarkPieces wTree = true := by decide

theorem cert_sproxy_grid :
    checkRange 5104 5774 (checkSProxyGridCell wTree) = true := by decide

theorem cert_sproxy_endpoints :
    checkSProxyEndpointQ wTree ⟨-3019, 7500⟩ = true ∧
    checkSProxyEndpointQ wTree ⟨-32859671, 135870000⟩ = true := by decide

theorem cert_two_breakpoints :
    checkBreakpointQ wTree sTree ⟨-263329, 1048576⟩ = true ∧
    checkBreakpointQ wTree sTree ⟨263329, 2097152⟩ = true := by decide

theorem cert_mark_knots_0_6 :
    checkRange 0 7 (checkMarkKnot wTree sTree s2Tree s3Tree) = true := by decide

theorem cert_mark_knots_7_13 :
    checkRange 7 14 (checkMarkKnot wTree sTree s2Tree s3Tree) = true := by decide

theorem cert_mark_knots_14_20 :
    checkRange 14 21 (checkMarkKnot wTree sTree s2Tree s3Tree) = true := by decide

end RowMemoryBehrend.Cert
'''
    (MOD_DIR / "WitnessChecks.lean").write_text(checks_lean, encoding="utf-8")

    # Emit 16 parallel ordinary-node shard modules Cert00..Cert15 covering [0, 22641)
    total_ord = first + 1  # 22641
    n_shards = 16
    shard_bounds = []
    for k in range(n_shards):
        lo_i = (k * total_ord) // n_shards
        hi_i = ((k + 1) * total_ord) // n_shards
        shard_bounds.append((lo_i, hi_i))
        mod_s = f"Cert{k:02d}"
        src = f'''import RowMemoryBehrend.CertCore
import RowMemoryBehrend.WitnessW
import RowMemoryBehrend.WitnessS

/-! # Pure-Kernel Ordinary-Node Certificate Shard {k:02d}: `[{lo_i}, {hi_i})` -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

namespace RowMemoryBehrend.Cert

theorem cert_ord_{k:02d} :
    checkRange {lo_i} {hi_i} (checkOrdNode wTree sTree) = true := by decide

end RowMemoryBehrend.Cert
'''
        (MOD_DIR / f"{mod_s}.lean").write_text(src, encoding="utf-8")

    # Emit CertAll.lean aggregating all 16 shards + WitnessChecks
    imports = "\n".join(
        ["import RowMemoryBehrend.CertCore", "import RowMemoryBehrend.WitnessChecks"]
        + [f"import RowMemoryBehrend.Cert{k:02d}" for k in range(n_shards)]
    )
    conj_lines = [f"    cert_ord_{k:02d}" for k in range(n_shards)]
    # Helper theorem `forall_ord_nodes` proved purely in Init!
    ord_combine = f'''{imports}

/-! # Combined Pure-Kernel Certificate Bundle (`RowMemoryBehrend.CertAll`) -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RowMemoryBehrend.Cert

theorem checkAllPow2_true : ∀ (d base : Nat) (f : Nat → Bool),
    checkAllPow2 d base f = true → ∀ i, base ≤ i → i < base + (1 <<< d) → f i = true
  | 0, base, f, h, i, h1, h2 => by
      have hi : i = base := by omega
      subst hi; exact h
  | d + 1, base, f, h, i, h1, h2 => by
      simp only [checkAllPow2, Bool.and_eq_true] at h
      have hpow : (1 <<< (d + 1)) = (1 <<< d) + (1 <<< d) := by
        simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
      by_cases hlt : i < base + (1 <<< d)
      · exact checkAllPow2_true d base f h.1 i h1 hlt
      · exact checkAllPow2_true d (base + (1 <<< d)) f h.2 i (by omega) (by omega)

theorem checkRangePow2_true : ∀ (d base lo hi : Nat) (f : Nat → Bool),
    checkRangePow2 d base lo hi f = true →
    ∀ i, base ≤ i → i < base + (1 <<< d) → lo ≤ i → i < hi → f i = true
  | 0, base, lo, hi, f, h, i, h1, h2, h3, h4 => by
      have hib : i = base := by omega
      subst hib
      have hcond : (lo ≤ i && i < hi) = true := by simp [h3, h4]
      simp only [checkRangePow2, hcond, ↓reduceIte] at h
      exact h
  | d + 1, base, lo, hi, f, h, i, h1, h2, h3, h4 => by
      simp only [checkRangePow2, Bool.and_eq_true] at h
      have hpow : (1 <<< (d + 1)) = (1 <<< d) + (1 <<< d) := by
        simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
      let mid := base + (1 <<< d)
      by_cases hlt : i < mid
      · have hlm : lo < mid := by omega
        have h1' := h.1
        simp only [mid, hlm, ↓reduceIte] at h1'
        exact checkRangePow2_true d base lo hi f h1' i h1 hlt h3 h4
      · have hmh : mid < hi := by omega
        have h2' := h.2
        simp only [mid, hmh, ↓reduceIte] at h2'
        exact checkRangePow2_true d mid lo hi f h2' i (by omega) (by omega) h3 h4

theorem checkRange_true (lo hi : Nat) (f : Nat → Bool) (h : checkRange lo hi f = true) :
    ∀ i, lo ≤ i → i < hi → i < 32768 → f i = true := by
  intro i h1 h2 h3
  exact checkRangePow2_true 15 0 lo hi f h i (Nat.zero_le i) h3 h1 h2

theorem cert_prefix_all : ∀ i : Nat, i < lastC → checkPrefixCell wTree sTree s2Tree s3Tree i = true := by
  intro i hi
  if h0 : i < 8192 then
    exact checkAllPow2_true 13 0 _ cert_prefix_0 i (by omega) h0
  else if h1 : i < 16384 then
    exact checkAllPow2_true 13 8192 _ cert_prefix_1 i (by omega) h1
  else if h2 : i < 24576 then
    exact checkAllPow2_true 13 16384 _ cert_prefix_2 i (by omega) h2
  else
    exact checkAllPow2_true 13 24576 _ cert_prefix_3 i (by omega) (by unfold lastC at hi; omega)

theorem cert_table_all : ∀ i : Nat, i < lastC → checkTableCell wTree i = true := by
  intro i hi
  if h0 : i < 8192 then
    exact checkAllPow2_true 13 0 _ cert_table_0 i (by omega) h0
  else if h1 : i < 16384 then
    exact checkAllPow2_true 13 8192 _ cert_table_1 i (by omega) h1
  else if h2 : i < 24576 then
    exact checkAllPow2_true 13 16384 _ cert_table_2 i (by omega) h2
  else
    exact checkAllPow2_true 13 24576 _ cert_table_3 i (by omega) (by unfold lastC at hi; omega)

theorem cert_ord_all : ∀ i : Nat, i ≤ firstC → checkOrdNode wTree sTree i = true := by
  intro i hi
'''
    # Build cascading if-then-else across the 16 shards
    for k, (lo_i, hi_i) in enumerate(shard_bounds):
        if k < n_shards - 1:
            ord_combine += (
                f"  if h{k} : i < {hi_i} then\n"
                f"    exact checkRange_true {lo_i} {hi_i} _ cert_ord_{k:02d} i (by omega) h{k} (by omega)\n"
                f"  else\n"
            )
        else:
            ord_combine += (
                f"    exact checkRange_true {lo_i} {hi_i} _ cert_ord_{k:02d} i (by omega) (by unfold firstC at hi; omega) (by unfold firstC at hi; omega)\n"
            )
    ord_combine += "\nend RowMemoryBehrend.Cert\n"
    (MOD_DIR / "CertAll.lean").write_text(ord_combine, encoding="utf-8")

    print(f"Generated CertCore + 4 Witness trees + WitnessChecks + 16 Cert shards + CertAll cleanly!")
    print(f"Shards: {shard_bounds}")


if __name__ == "__main__":
    main()
