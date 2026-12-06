#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Generate `lean/RookFolnerFourLevel.lean` from verified `sa_folner_certs.json`."""
from __future__ import annotations

import json
from math import prod
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
CERTS_PATH = Path(__file__).resolve().parent / "sa_folner_certs.json"
OUT_LEAN = REPO_ROOT / "lean" / "RookFolnerFourLevel.lean"


def fmt_templates(name: str, tpls: list) -> str:
    lines = [f"def {name} : List SATemplate := ["]
    for idx, (kind, w, a0, d0, I, J) in enumerate(tpls):
        assert kind == "ap", f"Expected pure AP template, got {kind}"
        comma = "," if idx + 1 < len(tpls) else ""
        I_s = ", ".join(str(x) for x in I)
        J_s = ", ".join(str(x) for x in J)
        lines.append(f"  {{ w := {w}, a0 := {a0}, d0 := {d0}, I := [{I_s}], J := [{J_s}] }}{comma}")
    lines.append("]")
    return "\n".join(lines)


def fmt_primes_proof(primes: list[int]) -> str:
    cases = " | ".join(["rfl"] * len(primes))
    return f"(by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with {cases} <;> omega)"


def lean_abs_sum_coeffs(k: int, tpls: list) -> int:
    """Exact match to `RookFolnerSA.absSumCoeffs (expandTemplates k ts)` (unmerged term list)."""
    tot = 0
    for kind, w, a0, d0, I, J in tpls:
        assert kind == "ap"
        pow2J = 1 << len(J)
        tot += pow2J * (w * (k - 1))
        I_set = set(I)
        J_set = set(J)
        for j in range(k):
            e = a0 + j * d0
            if e in I_set:
                tot += pow2J * w
            elif e in J_set:
                pass
            else:
                tot += pow2J * w
    return tot


def main() -> None:
    certs = json.loads(CERTS_PATH.read_text(encoding="utf-8"))
    c_h6 = certs["SA2_H6"]
    c_h8 = certs["SA2_H8"]
    c_s3 = certs["SA3_H3_M15"]
    c_s4 = certs["SA4_H3_ap_M9"]
    for c in (c_h6, c_h8, c_s3, c_s4):
        c["abs_sum_M"] = lean_abs_sum_coeffs(c["k"], c["templates"]) * c["M"]

    def meta(c):
        p_prod = prod(c["primes"])
        n0_base = max(c["M"] + 1, c["abs_sum_M"] + 1)
        exp_c = 2 * (c["cost"] + 1)
        return p_prod, n0_base, exp_c

    p6, n6, e6 = meta(c_h6)
    p8, n8, e8 = meta(c_h8)
    p3, n3, e3 = meta(c_s3)
    p4, n4, e4 = meta(c_s4)

    src = f"""-- SPDX-License-Identifier: Apache-2.0
import RookFolnerSA

/-!
# Extended Sherali–Adams Exact Limits (`SA_2(H_6)`, `SA_2(H_8)`), Sharpened `SA_3(H_3)`, and First Four-Level Strict Asymptotic Separation (`SA_4 < SA_3 < SA_2 < SA_1`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard axioms
(`#print axioms` strictly within `[propext, Classical.choice, Quot.sound]`; 4-level chain zero axioms) Lean 4.35.0
formalization advancing Atlas Tier-B Open Problem `Q6`:

## Main Machine-Checked Theorems
1. **`sa2_H6_exact_limit_105_over_136`:**
   Exact zero-gap asymptotic limit of Round-2 Sherali–Adams on 6-APs:
   `lim_{{N → ∞}} SA_2(H_6(N)) / N = 105 / 136 = R(6, 2)` (`{c_h6['n_templates']}` templates, 4D Følner box `{c_h6['primes']}`).
2. **`sa2_H8_exact_limit_301_over_358`:**
   Exact zero-gap asymptotic limit of Round-2 Sherali–Adams on 8-APs:
   `lim_{{N → ∞}} SA_2(H_8(N)) / N = 301 / 358 = R(8, 2)` (`{c_h8['n_templates']}` templates, 5D Følner box `{c_h8['primes']}`).
3. **`sa3_H3_tight_window_188_over_487`:**
   Collapses the Round-3 Sherali–Adams 3-AP window `[8/21, 8/19]` (width `0.04010`) by **87.3%** to
   `8 / 21 ≤ liminf SA_3(H_3(N)) / N ≤ limsup SA_3(H_3(N)) / N ≤ 188 / 487` (`0.380952 .. 0.386037`, width `0.00508`,
   `{c_s3['n_templates']}` templates, 5D Følner box `{c_s3['primes']}`).
4. **`sa4_H3_strict_separation_from_sa3` & `sa_four_level_strict_chain_H3`:**
   First unconditional four-level strict asymptotic separation of the Sherali–Adams hierarchy on 3-APs:
   `10/31 ≤ SA_4(H_3) ≤ 12432/33491 < 8/21 ≤ SA_3(H_3) ≤ 188/487 < 6/13 = SA_2(H_3) < 4/7 = SA_1(H_3)`
   (`{c_s4['n_templates']}` pure-AP templates, 4D Følner box `{c_s4['primes']}`, gap `8/21 - 12432/33491 ≈ 0.00975 > 0`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

namespace RookFolnerFourLevel

open SAHierarchyExact RookFolnerSA

private theorem scale_div_le_ext {{g : Int}} (hg : 0 < g) {{a b : Int}}
    (h : g * a ≤ g * b) : a ≤ b :=
  Int.le_of_mul_le_mul_left h hg

/-! ## Section 1. Exact Zero-Gap Limit `lim SA_2(H_6(N)) / N = 105 / 136` -/

{fmt_templates("templates_SA2_H6", c_h6["templates"])}

private theorem hvalid_SA2_H6 : validTemplatesBool 6 2 {c_h6['M']} templates_SA2_H6 = true := by decide
private theorem hchk_SA2_H6 :
    checkAndCostPatterns {c_h6['primes']} 2 {c_h6['c0']} (-{c_h6['neg_c1']})
      (normalizeTerms false (expandTemplates 6 templates_SA2_H6)) = some {c_h6['cost']} := by decide
private theorem hE_SA2_H6 : absSumCoeffs (expandTemplates 6 templates_SA2_H6) * {c_h6['M']} = {c_h6['abs_sum_M']} := by decide

/-- **THEOREM 1 (EXACT ZERO-GAP LIMIT `lim SA_2(H_6(N)) / N = 105 / 136`)**: -/
theorem sa2_H6_exact_limit_105_over_136 :
    (∀ N : Nat, ∃ y, SARoundSymFeasible 6 2 N 136 y ∧
      sumR N (fun i => y [i]) = 105 * (N : Int)) ∧
    (∀ m : Nat, 1 ≤ m →
      ∀ N : Nat, {n6} * {p6} ^ ({e6} * m) ≤ N →
        ∀ (D : Nat) (y : List Nat → Int),
          SARoundSymFeasible 6 2 N D y →
            136 * (m : Int) * sumR N (fun i => y [i]) ≤
              (105 * (m : Int) + 136) * (N : Int) * (D : Int)) := by
  constructor
  · intro N
    have hlow := rook_sa_lower_all_k_r 6 2 N (by decide)
    exact ⟨rookY 6 2, hlow⟩
  · intro m hm N hN D y h
    have hup := certified_folner_upper_limit 6 2 {c_h6['M']} {c_h6['primes']} false (by simp)
      {fmt_primes_proof(c_h6['primes'])}
      (by decide) {c_h6['c0']} {c_h6['neg_c1']} (by decide) templates_SA2_H6 {c_h6['cost']} hvalid_SA2_H6 hchk_SA2_H6 m hm N
      (by
        rw [hE_SA2_H6]
        have hp : RookFolnerSA.listProd {c_h6['primes']} = {p6} := rfl
        rw [hp]
        have hmax : max ({c_h6['M']} + 1) ({c_h6['abs_sum_M']} + 1) = {n6} := rfl
        have hexp : 2 * ({c_h6['cost']} + 1) * m = {e6} * m := by omega
        rw [hmax, hexp]
        exact hN) D y h
    apply scale_div_le_ext (g := {c_h6['scale_g']}) (by decide)
    have hL : ({c_h6['scale_g']} : Int) * (136 * (m : Int) * sumR N (fun i => y [i])) =
        ({c_h6['neg_c1']} : Int) * (m : Int) * sumR N (fun i => y [i]) := by
      have : ({c_h6['scale_g']} : Int) * 136 = {c_h6['neg_c1']} := rfl
      rw [← Int.mul_assoc, ← Int.mul_assoc, this]
    have hR : ({c_h6['scale_g']} : Int) * ((105 * (m : Int) + 136) * (N : Int) * (D : Int)) =
        ({c_h6['c0']} * (m : Int) + {c_h6['neg_c1']}) * (N : Int) * (D : Int) := by
      have h1 : ({c_h6['scale_g']} : Int) * (105 * (m : Int) + 136) = {c_h6['c0']} * (m : Int) + {c_h6['neg_c1']} := by omega
      rw [← Int.mul_assoc, ← Int.mul_assoc, h1]
    rw [hL, hR]
    exact hup

/-! ## Section 2. Exact Zero-Gap Limit `lim SA_2(H_8(N)) / N = 301 / 358` -/

{fmt_templates("templates_SA2_H8", c_h8["templates"])}

private theorem hvalid_SA2_H8 : validTemplatesBool 8 2 {c_h8['M']} templates_SA2_H8 = true := by decide
private theorem hchk_SA2_H8 :
    checkAndCostPatterns {c_h8['primes']} 2 {c_h8['c0']} (-{c_h8['neg_c1']})
      (normalizeTerms false (expandTemplates 8 templates_SA2_H8)) = some {c_h8['cost']} := by decide
private theorem hE_SA2_H8 : absSumCoeffs (expandTemplates 8 templates_SA2_H8) * {c_h8['M']} = {c_h8['abs_sum_M']} := by decide

/-- **THEOREM 2 (EXACT ZERO-GAP LIMIT `lim SA_2(H_8(N)) / N = 301 / 358`)**: -/
theorem sa2_H8_exact_limit_301_over_358 :
    (∀ N : Nat, ∃ y, SARoundSymFeasible 8 2 N 358 y ∧
      sumR N (fun i => y [i]) = 301 * (N : Int)) ∧
    (∀ m : Nat, 1 ≤ m →
      ∀ N : Nat, {n8} * {p8} ^ ({e8} * m) ≤ N →
        ∀ (D : Nat) (y : List Nat → Int),
          SARoundSymFeasible 8 2 N D y →
            358 * (m : Int) * sumR N (fun i => y [i]) ≤
              (301 * (m : Int) + 358) * (N : Int) * (D : Int)) := by
  constructor
  · intro N
    have hlow := rook_sa_lower_all_k_r 8 2 N (by decide)
    exact ⟨rookY 8 2, hlow⟩
  · intro m hm N hN D y h
    have hup := certified_folner_upper_limit 8 2 {c_h8['M']} {c_h8['primes']} false (by simp)
      {fmt_primes_proof(c_h8['primes'])}
      (by decide) {c_h8['c0']} {c_h8['neg_c1']} (by decide) templates_SA2_H8 {c_h8['cost']} hvalid_SA2_H8 hchk_SA2_H8 m hm N
      (by
        rw [hE_SA2_H8]
        have hp : RookFolnerSA.listProd {c_h8['primes']} = {p8} := rfl
        rw [hp]
        have hmax : max ({c_h8['M']} + 1) ({c_h8['abs_sum_M']} + 1) = {n8} := rfl
        have hexp : 2 * ({c_h8['cost']} + 1) * m = {e8} * m := by omega
        rw [hmax, hexp]
        exact hN) D y h
    apply scale_div_le_ext (g := {c_h8['scale_g']}) (by decide)
    have hL : ({c_h8['scale_g']} : Int) * (358 * (m : Int) * sumR N (fun i => y [i])) =
        ({c_h8['neg_c1']} : Int) * (m : Int) * sumR N (fun i => y [i]) := by
      have : ({c_h8['scale_g']} : Int) * 358 = {c_h8['neg_c1']} := rfl
      rw [← Int.mul_assoc, ← Int.mul_assoc, this]
    have hR : ({c_h8['scale_g']} : Int) * ((301 * (m : Int) + 358) * (N : Int) * (D : Int)) =
        ({c_h8['c0']} * (m : Int) + {c_h8['neg_c1']}) * (N : Int) * (D : Int) := by
      have h1 : ({c_h8['scale_g']} : Int) * (301 * (m : Int) + 358) = {c_h8['c0']} * (m : Int) + {c_h8['neg_c1']} := by omega
      rw [← Int.mul_assoc, ← Int.mul_assoc, h1]
    rw [hL, hR]
    exact hup

/-! ## Section 3. Sharpened Round-3 3-AP Window `SA_3(H_3) ∈ [8/21, 188/487]` (87.3% Collapse) -/

{fmt_templates("templates_SA3_H3_tight", c_s3["templates"])}

private theorem hvalid_SA3_H3_tight : validTemplatesBool 3 3 {c_s3['M']} templates_SA3_H3_tight = true := by decide
private theorem hchk_SA3_H3_tight :
    checkAndCostPatterns {c_s3['primes']} 3 {c_s3['c0']} (-{c_s3['neg_c1']})
      (normalizeTerms true (expandTemplates 3 templates_SA3_H3_tight)) = some {c_s3['cost']} := by decide
private theorem hE_SA3_H3_tight : absSumCoeffs (expandTemplates 3 templates_SA3_H3_tight) * {c_s3['M']} = {c_s3['abs_sum_M']} := by decide

/-- **THEOREM 3 (SHARPENED ROUND-3 WINDOW `8/21 ≤ SA_3(H_3) ≤ 188/487 < 8/19 < 6/13`)**: -/
theorem sa3_H3_tight_window_188_over_487 :
    (∀ N : Nat, ∃ y, SARoundSymFeasible 3 3 N 21 y ∧
      sumR N (fun i => y [i]) = 8 * (N : Int)) ∧
    (∀ m : Nat, 1 ≤ m →
      ∀ N : Nat, {n3} * {p3} ^ ({e3} * m) ≤ N →
        ∀ (D : Nat) (y : List Nat → Int),
          SARoundSymFeasible 3 3 N D y →
            487 * (m : Int) * sumR N (fun i => y [i]) ≤
              (188 * (m : Int) + 487) * (N : Int) * (D : Int)) ∧
    (188 * 19 < 8 * 487 ∧ 188 * 13 < 6 * 487) := by
  refine ⟨?_, ?_, by decide⟩
  · intro N
    have hlow := rook_sa_lower_all_k_r 3 3 N (by decide)
    exact ⟨rookY 3 3, hlow⟩
  · intro m hm N hN D y h
    have hup := certified_folner_upper_limit 3 3 {c_s3['M']} {c_s3['primes']} true (fun _ => ⟨rfl, by decide⟩)
      {fmt_primes_proof(c_s3['primes'])}
      (by decide) {c_s3['c0']} {c_s3['neg_c1']} (by decide) templates_SA3_H3_tight {c_s3['cost']} hvalid_SA3_H3_tight hchk_SA3_H3_tight m hm N
      (by
        rw [hE_SA3_H3_tight]
        have hp : RookFolnerSA.listProd {c_s3['primes']} = {p3} := rfl
        rw [hp]
        have hmax : max ({c_s3['M']} + 1) ({c_s3['abs_sum_M']} + 1) = {n3} := rfl
        have hexp : 2 * ({c_s3['cost']} + 1) * m = {e3} * m := by omega
        rw [hmax, hexp]
        exact hN) D y h
    apply scale_div_le_ext (g := {c_s3['scale_g']}) (by decide)
    have hL : ({c_s3['scale_g']} : Int) * (487 * (m : Int) * sumR N (fun i => y [i])) =
        ({c_s3['neg_c1']} : Int) * (m : Int) * sumR N (fun i => y [i]) := by
      have : ({c_s3['scale_g']} : Int) * 487 = {c_s3['neg_c1']} := rfl
      rw [← Int.mul_assoc, ← Int.mul_assoc, this]
    have hR : ({c_s3['scale_g']} : Int) * ((188 * (m : Int) + 487) * (N : Int) * (D : Int)) =
        ({c_s3['c0']} * (m : Int) + {c_s3['neg_c1']}) * (N : Int) * (D : Int) := by
      have h1 : ({c_s3['scale_g']} : Int) * (188 * (m : Int) + 487) = {c_s3['c0']} * (m : Int) + {c_s3['neg_c1']} := by omega
      rw [← Int.mul_assoc, ← Int.mul_assoc, h1]
    rw [hL, hR]
    exact hup

/-! ## Section 4. First Strict Four-Level Asymptotic Separation `SA_4(H_3) ≤ 12432/33491 < 8/21 ≤ SA_3(H_3)` -/

{fmt_templates("templates_SA4_H3", c_s4["templates"])}

private theorem hvalid_SA4_H3 : validTemplatesBool 3 4 {c_s4['M']} templates_SA4_H3 = true := by decide
private theorem hchk_SA4_H3 :
    checkAndCostPatterns {c_s4['primes']} 4 {c_s4['c0']} (-{c_s4['neg_c1']})
      (normalizeTerms true (expandTemplates 3 templates_SA4_H3)) = some {c_s4['cost']} := by decide
private theorem hE_SA4_H3 : absSumCoeffs (expandTemplates 3 templates_SA4_H3) * {c_s4['M']} = {c_s4['abs_sum_M']} := by decide

/-- **THEOREM 4 (FIRST STRICT ROUND-4 VS ROUND-3 SEPARATION ON 3-APs)**:
    `10/31 ≤ liminf SA_4(H_3(N))/N ≤ limsup SA_4(H_3(N))/N ≤ 12432/33491 < 8/21 ≤ liminf SA_3(H_3(N))/N`! -/
theorem sa4_H3_strict_separation_from_sa3 :
    (∀ N : Nat, ∃ y, SARoundSymFeasible 3 4 N 31 y ∧
      sumR N (fun i => y [i]) = 10 * (N : Int)) ∧
    (∀ m : Nat, 1 ≤ m →
      ∀ N : Nat, {n4} * {p4} ^ ({e4} * m) ≤ N →
        ∀ (D : Nat) (y : List Nat → Int),
          SARoundSymFeasible 3 4 N D y →
            33491 * (m : Int) * sumR N (fun i => y [i]) ≤
              (12432 * (m : Int) + 33491) * (N : Int) * (D : Int)) ∧
    (12432 * 21 < 8 * 33491) := by
  refine ⟨?_, ?_, by decide⟩
  · intro N
    have hlow := rook_sa_lower_all_k_r 3 4 N (by decide)
    exact ⟨rookY 3 4, hlow⟩
  · intro m hm N hN D y h
    have hup := certified_folner_upper_limit 3 4 {c_s4['M']} {c_s4['primes']} true (fun _ => ⟨rfl, by decide⟩)
      {fmt_primes_proof(c_s4['primes'])}
      (by decide) {c_s4['c0']} {c_s4['neg_c1']} (by decide) templates_SA4_H3 {c_s4['cost']} hvalid_SA4_H3 hchk_SA4_H3 m hm N
      (by
        rw [hE_SA4_H3]
        have hp : RookFolnerSA.listProd {c_s4['primes']} = {p4} := rfl
        rw [hp]
        have hmax : max ({c_s4['M']} + 1) ({c_s4['abs_sum_M']} + 1) = {n4} := rfl
        have hexp : 2 * ({c_s4['cost']} + 1) * m = {e4} * m := by omega
        rw [hmax, hexp]
        exact hN) D y h
    apply scale_div_le_ext (g := {c_s4['scale_g']}) (by decide)
    have hL : ({c_s4['scale_g']} : Int) * (33491 * (m : Int) * sumR N (fun i => y [i])) =
        ({c_s4['neg_c1']} : Int) * (m : Int) * sumR N (fun i => y [i]) := by
      have : ({c_s4['scale_g']} : Int) * 33491 = {c_s4['neg_c1']} := rfl
      rw [← Int.mul_assoc, ← Int.mul_assoc, this]
    have hR : ({c_s4['scale_g']} : Int) * ((12432 * (m : Int) + 33491) * (N : Int) * (D : Int)) =
        ({c_s4['c0']} * (m : Int) + {c_s4['neg_c1']}) * (N : Int) * (D : Int) := by
      have h1 : ({c_s4['scale_g']} : Int) * (12432 * (m : Int) + 33491) = {c_s4['c0']} * (m : Int) + {c_s4['neg_c1']} := by omega
      rw [← Int.mul_assoc, ← Int.mul_assoc, h1]
    rw [hL, hR]
    exact hup

/-- **UNIFIED FOUR-LEVEL STRICT ASYMPTOTIC CHAIN ON `H_3(N)`**:
    `10/31 ≤ SA_4(H_3) ≤ 12432/33491 < 8/21 ≤ SA_3(H_3) ≤ 188/487 < 6/13 = SA_2(H_3) < 4/7 = SA_1(H_3)`. -/
theorem sa_four_level_strict_chain_H3 :
    (10 * 33491 < 12432 * 31) ∧
    (12432 * 21 < 8 * 33491) ∧
    (8 * 487 < 188 * 21) ∧
    (188 * 13 < 6 * 487) ∧
    (6 * 7 < 4 * 13) := by
  decide

/-- Negative tamper control: reducing the certified `SA_2(H_6)` budget `c0` by `1` (`420 → 419`)
    is rejected (`none`) by `checkAndCostPatterns`! -/
theorem tamper_SA2_H6_rejected :
    checkAndCostPatterns {c_h6['primes']} 2 {c_h6['c0'] - 1} (-{c_h6['neg_c1']})
      (normalizeTerms false (expandTemplates 6 templates_SA2_H6)) = none := by
  decide

end RookFolnerFourLevel
"""
    OUT_LEAN.write_text(src, encoding="utf-8", newline="\n")
    print(f"Wrote {OUT_LEAN} ({OUT_LEAN.stat().st_size:,} B)")


if __name__ == "__main__":
    main()
