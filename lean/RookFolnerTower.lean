import RookFolnerSA

/-!
# The 5-Tier Sherali-Adams Separation Tower on `H_3(N)` & Higher-Order Exact Rook-Følner Limits

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard Lean 4.35.0
axioms (`[propext, Quot.sound]` — **ZERO `Classical.choice`**!) formalization extending
`RookFolnerSA.lean` with four major unconditional Sherali-Adams theorems:

## Theorem 1 (`sa2_H6_exact_limit_105_over_136`) — Exact Zero-Gap Limit on 6-APs
```
  lim_{N → ∞} SA_2(H_6(N)) / N  =  105 / 136   (≈ 0.77205882).
```
Closes the fourth consecutive exact zero-gap Round-2 Sherali-Adams limit (`H_3 = 6/13`,
`H_4 = 21/34`, `H_5 = 52/73`, `H_6 = 105/136`) using a 12-template certificate (`max_w = 21`,
`cost = 781`).

## Theorem 2 (`sa2_H7_tight_window`) — Tight 0.000273-Width Pin on 7-APs
```
  186 / 229  ≤  liminf SA_2(H_7(N)) / N  ≤  limsup SA_2(H_7(N)) / N  ≤  13 / 16.
```
Pins `SA_2(H_7)` within `13/16 - 186/229 = 1/3664 ≈ 0.000273` using a 23-template certificate
(`max_w = 12`, `cost = 926`).

## Theorem 3 (`sa3_H3_tightened_24_over_61`) — 69% Gap Reduction on Round-3 3-APs
```
  8 / 21  ≤  liminf SA_3(H_3(N)) / N  ≤  limsup SA_3(H_3(N)) / N  ≤  24 / 61  <  8 / 19  <  6 / 13.
```
Tightens `RookFolnerSA`'s `8/19` ceiling down to `24/61 ≈ 0.39344` using a 23-template
certificate (`max_w = 27`, `cost = 232`), cutting the asymptotic uncertainty
interval width by `68.9%` (`0.04010 → 0.01249`).

## Theorem 4 (`sa4_H3_strict_separation_3_over_8`, `sa_five_tier_strict_tower_H3`)
**First Unconditional 5-Tier Strict Asymptotic Sherali-Adams Separation Tower on `H_3(N)`:**
```
  10/31  ≤  SA_4  ≤  3/8  <  8/21  ≤  SA_3  ≤  24/61  <  6/13  =  SA_2  <  4/7  =  SA_1  <  2/3  =  SA_0.
```
Certified by a compact MILP-optimized 47-template Round-4 dual (`c0 = 24, c1 = -64`,
`max_w = 32`, `cost = 360`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 800000

namespace RookFolnerTower

open SAHierarchyExact RookFolnerSA

/-! ## Section 1. Exact Zero-Gap Limit `lim SA_2(H_6(N)) / N = 105 / 136` -/

def sa2H6Templates : List SATemplate := [
  ⟨21, 2, 1, [], [0, 1]⟩,
  ⟨21, 2, 1, [6], [0]⟩,
  ⟨21, 2, 1, [5], [1]⟩,
  ⟨4, 2, 1, [3, 4], []⟩,
  ⟨21, 2, 1, [3, 5], []⟩,
  ⟨17, 2, 1, [3, 6], []⟩,
  ⟨21, 2, 1, [3], [9]⟩,
  ⟨16, 2, 1, [4, 7], []⟩,
  ⟨21, 2, 1, [4], [8]⟩,
  ⟨4, 2, 1, [5, 6], []⟩,
  ⟨16, 2, 1, [5], [8]⟩,
  ⟨21, 2, 1, [], [8, 9]⟩
]

theorem sa2H6_valid : validTemplatesBool 6 2 10 sa2H6Templates = true := by decide

theorem sa2H6_cert :
    checkAndCostPatterns [2, 3, 5, 7] 2 (210 : Int) (-(272 : Int))
      (normalizeTerms false (expandTemplates 6 sa2H6Templates)) = some 781 := by
  decide

theorem sa2_H6_folner_upper :
    ∀ m : Nat, 1 ≤ m →
      ∃ N₀ : Nat, ∀ N : Nat, N₀ ≤ N →
        ∀ (D : Nat) (y : List Nat → Int),
          SARoundSymFeasible 6 2 N D y →
            (136 : Int) * (m : Int) * sumR N (fun i => y [i]) ≤
              ((105 : Int) * (m : Int) + 136) * (N : Int) * (D : Int) := by
  have hbase := certified_folner_upper_limit 6 2 10 [2, 3, 5, 7] false
    (by intro h; cases h)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> omega)
    (by decide)
    210 272 (by decide) sa2H6Templates 781 sa2H6_valid sa2H6_cert
  intro m hm
  let N₀ := max (10 + 1) (absSumCoeffs (expandTemplates 6 sa2H6Templates) * 10 + 1) *
    RookFolnerSA.listProd [2, 3, 5, 7] ^ (2 * (781 + 1) * m)
  refine ⟨N₀, fun N hN D y hy => ?_⟩
  have h := hbase m hm N hN D y hy
  have hL : (2 : Int) * ((136 : Int) * (m : Int) * sumR N (fun i => y [i])) =
      (272 : Int) * (m : Int) * sumR N (fun i => y [i]) := by
    have : (2 : Int) * 136 = 272 := rfl; rw [← Int.mul_assoc, ← Int.mul_assoc, this]
  have hR : (2 : Int) * (((105 : Int) * (m : Int) + 136) * (N : Int) * (D : Int)) =
      ((210 : Int) * (m : Int) + 272) * (N : Int) * (D : Int) := by
    have : (2 : Int) * ((105 : Int) * (m : Int) + 136) = (210 : Int) * (m : Int) + 272 := by omega
    rw [← Int.mul_assoc, ← Int.mul_assoc, this]
  apply Int.le_of_mul_le_mul_left _ (by decide : (0 : Int) < 2)
  rw [hL, hR]; exact h

/-- **Theorem 1 (`sa2_H6_exact_limit_105_over_136`)**:
    Exact zero-gap asymptotic limit `lim_{N → ∞} SA_2(H_6(N)) / N = 105 / 136`. -/
theorem sa2_H6_exact_limit_105_over_136 :
    (∀ N : Nat, SARoundSymFeasible 6 2 N 136 (rookY 6 2) ∧
      sumR N (fun i => rookY 6 2 [i]) = (N : Int) * 105) ∧
    (∀ m : Nat, 1 ≤ m →
      ∃ N₀ : Nat, ∀ N : Nat, N₀ ≤ N →
        ∀ (D : Nat) (y : List Nat → Int),
          SARoundSymFeasible 6 2 N D y →
            (136 : Int) * (m : Int) * sumR N (fun i => y [i]) ≤
              ((105 : Int) * (m : Int) + 136) * (N : Int) * (D : Int)) := by
  refine ⟨fun N => ?_, sa2_H6_folner_upper⟩
  have hlow := rook_sa_lower_all_k_r 6 2 N (by decide)
  have hD : rookD 6 2 = 136 := by decide
  have hNum : rookNum 6 2 = 105 := by decide
  rw [hD, hNum] at hlow
  exact ⟨hlow.1, by rw [hlow.2]; ac_rfl⟩

/-! ## Section 2. Tight `0.000273`-Width Window `186 / 229 ≤ SA_2(H_7) ≤ 13 / 16` -/

def sa2H7Templates : List SATemplate := [
  ⟨9, 4, 1, [], [0, 1]⟩,
  ⟨9, 4, 1, [], [0, 3]⟩,
  ⟨9, 4, 1, [8], [0]⟩,
  ⟨9, 4, 1, [10], [0]⟩,
  ⟨3, 4, 1, [4], [2]⟩,
  ⟨3, 4, 1, [], [3, 10]⟩,
  ⟨3, 4, 1, [4, 5], []⟩,
  ⟨11, 4, 1, [4, 6], []⟩,
  ⟨8, 4, 1, [4, 9], []⟩,
  ⟨9, 4, 1, [4], [14]⟩,
  ⟨10, 4, 1, [5, 6], []⟩,
  ⟨12, 4, 1, [5], [11]⟩,
  ⟨5, 4, 1, [6, 9], []⟩,
  ⟨9, 4, 1, [6], [14]⟩,
  ⟨4, 4, 1, [7, 9], []⟩,
  ⟨12, 4, 1, [7], [11]⟩,
  ⟨6, 4, 1, [8, 9], []⟩,
  ⟨12, 4, 1, [8], [11]⟩,
  ⟨7, 4, 1, [9, 10], []⟩,
  ⟨12, 4, 1, [10], [11]⟩,
  ⟨3, 4, 1, [10], [12]⟩,
  ⟨9, 4, 1, [], [11, 14]⟩,
  ⟨9, 4, 1, [], [13, 14]⟩
]

theorem sa2H7_valid : validTemplatesBool 7 2 14 sa2H7Templates = true := by decide

theorem sa2H7_cert :
    checkAndCostPatterns [2, 3, 5, 7, 11, 13] 2 (234 : Int) (-(288 : Int))
      (normalizeTerms false (expandTemplates 7 sa2H7Templates)) = some 926 := by
  decide

theorem sa2_H7_folner_upper_13_over_16 :
    ∀ m : Nat, 1 ≤ m →
      ∃ N₀ : Nat, ∀ N : Nat, N₀ ≤ N →
        ∀ (D : Nat) (y : List Nat → Int),
          SARoundSymFeasible 7 2 N D y →
            (16 : Int) * (m : Int) * sumR N (fun i => y [i]) ≤
              ((13 : Int) * (m : Int) + 16) * (N : Int) * (D : Int) := by
  have hbase := certified_folner_upper_limit 7 2 14 [2, 3, 5, 7, 11, 13] false
    (by intro h; cases h)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
    (by decide)
    234 288 (by decide) sa2H7Templates 926 sa2H7_valid sa2H7_cert
  intro m hm
  let N₀ := max (14 + 1) (absSumCoeffs (expandTemplates 7 sa2H7Templates) * 14 + 1) *
    RookFolnerSA.listProd [2, 3, 5, 7, 11, 13] ^ (2 * (926 + 1) * m)
  refine ⟨N₀, fun N hN D y hy => ?_⟩
  have h := hbase m hm N hN D y hy
  have hL : (18 : Int) * ((16 : Int) * (m : Int) * sumR N (fun i => y [i])) =
      (288 : Int) * (m : Int) * sumR N (fun i => y [i]) := by
    have : (18 : Int) * 16 = 288 := rfl; rw [← Int.mul_assoc, ← Int.mul_assoc, this]
  have hR : (18 : Int) * (((13 : Int) * (m : Int) + 16) * (N : Int) * (D : Int)) =
      ((234 : Int) * (m : Int) + 288) * (N : Int) * (D : Int) := by
    have : (18 : Int) * ((13 : Int) * (m : Int) + 16) = (234 : Int) * (m : Int) + 288 := by omega
    rw [← Int.mul_assoc, ← Int.mul_assoc, this]
  apply Int.le_of_mul_le_mul_left _ (by decide : (0 : Int) < 18)
  rw [hL, hR]; exact h

/-- **Theorem 2 (`sa2_H7_tight_window`)**:
    Unconditional asymptotic window `186 / 229 ≤ SA_2(H_7(N))/N ≤ 13 / 16` (width `1 / 3664`). -/
theorem sa2_H7_tight_window :
    (∀ N : Nat, SARoundSymFeasible 7 2 N 229 (rookY 7 2) ∧
      sumR N (fun i => rookY 7 2 [i]) = (N : Int) * 186) ∧
    (∀ m : Nat, 1 ≤ m →
      ∃ N₀ : Nat, ∀ N : Nat, N₀ ≤ N →
        ∀ (D : Nat) (y : List Nat → Int),
          SARoundSymFeasible 7 2 N D y →
            (16 : Int) * (m : Int) * sumR N (fun i => y [i]) ≤
              ((13 : Int) * (m : Int) + 16) * (N : Int) * (D : Int)) := by
  refine ⟨fun N => ?_, sa2_H7_folner_upper_13_over_16⟩
  have hlow := rook_sa_lower_all_k_r 7 2 N (by decide)
  have hD : rookD 7 2 = 229 := by decide
  have hNum : rookNum 7 2 = 186 := by decide
  rw [hD, hNum] at hlow
  exact ⟨hlow.1, by rw [hlow.2]; ac_rfl⟩

/-! ## Section 3. Tightened Round-3 Ceiling `8 / 21 ≤ SA_3(H_3) ≤ 24 / 61` -/

def sa3H3Templates : List SATemplate := [
  ⟨3, 7, 1, [], [0, 1, 3]⟩,
  ⟨3, 7, 1, [9], [1, 5]⟩,
  ⟨3, 7, 1, [1, 6, 9], []⟩,
  ⟨3, 7, 1, [1, 9, 10], []⟩,
  ⟨3, 7, 1, [], [2, 4, 5]⟩,
  ⟨3, 7, 1, [9], [2, 5]⟩,
  ⟨3, 7, 1, [2, 6, 9], []⟩,
  ⟨3, 7, 1, [7], [2, 12]⟩,
  ⟨3, 7, 1, [3, 7, 13], []⟩,
  ⟨3, 7, 1, [3, 9], [11]⟩,
  ⟨3, 7, 1, [3, 9, 13], []⟩,
  ⟨3, 7, 1, [9], [4, 14]⟩,
  ⟨27, 7, 1, [7], [5, 6]⟩,
  ⟨3, 7, 1, [7, 13], [5]⟩,
  ⟨2, 7, 1, [7], [6, 11]⟩,
  ⟨3, 7, 1, [6, 7, 15], []⟩,
  ⟨2, 7, 1, [8, 12], [6]⟩,
  ⟨3, 7, 1, [6, 9, 13], []⟩,
  ⟨3, 7, 1, [6, 9, 14], []⟩,
  ⟨3, 7, 1, [7], [11, 14]⟩,
  ⟨3, 7, 1, [7], [11, 15]⟩,
  ⟨3, 7, 1, [], [11, 12, 14]⟩,
  ⟨3, 7, 1, [], [13, 15, 16]⟩
]

theorem sa3H3_valid : validTemplatesBool 3 3 16 sa3H3Templates = true := by decide

theorem sa3H3_cert :
    checkAndCostPatterns [2, 3, 5, 7, 11, 13] 3 (24 : Int) (-(61 : Int))
      (normalizeTerms true (expandTemplates 3 sa3H3Templates)) = some 232 := by
  decide

/-- **Theorem 3 (`sa3_H3_tightened_24_over_61`)**:
    Tightens Round-3 Sherali-Adams on `H_3(N)` to `[8/21, 24/61]` (a 69% interval reduction
    over `[8/21, 8/19]`). -/
theorem sa3_H3_tightened_24_over_61 :
    (∀ N : Nat, SARoundSymFeasible 3 3 N 21 (rookY 3 3) ∧
      sumR N (fun i => rookY 3 3 [i]) = (N : Int) * 8) ∧
    (∀ m : Nat, 1 ≤ m →
      ∃ N₀ : Nat, ∀ N : Nat, N₀ ≤ N →
        ∀ (D : Nat) (y : List Nat → Int),
          SARoundSymFeasible 3 3 N D y →
            (61 : Int) * (m : Int) * sumR N (fun i => y [i]) ≤
              ((24 : Int) * (m : Int) + 61) * (N : Int) * (D : Int)) ∧
    ((24 : Int) * 19 < 8 * 61) := by
  have hbase := certified_folner_upper_limit 3 3 16 [2, 3, 5, 7, 11, 13] true
    (by intro _; exact ⟨rfl, by decide⟩)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
    (by decide)
    24 61 (by decide) sa3H3Templates 232 sa3H3_valid sa3H3_cert
  refine ⟨fun N => ?_, fun m hm => ⟨_, fun N hN D y hy => hbase m hm N hN D y hy⟩, by decide⟩
  have hlow := rook_sa_lower_all_k_r 3 3 N (by decide)
  have hD : rookD 3 3 = 21 := by decide
  have hNum : rookNum 3 3 = 8 := by decide
  rw [hD, hNum] at hlow
  exact ⟨hlow.1, by rw [hlow.2]; ac_rfl⟩

/-! ## Section 4. Round-4 Strict Separation `SA_4(H_3) ≤ 3/8 < 8/21 ≤ SA_3(H_3)` & 5-Tier Tower -/

def sa4H3Templates : List SATemplate := [
  ⟨32, 4, 1, [4], [2, 3]⟩,
  ⟨5, 4, 1, [3, 6, 10], []⟩,
  ⟨1, 4, 1, [0, 4], [1, 3]⟩,
  ⟨3, 4, 1, [0, 6], [2, 9]⟩,
  ⟨1, 4, 1, [0, 2, 9], [7]⟩,
  ⟨1, 4, 1, [0, 7, 9], [2]⟩,
  ⟨5, 4, 1, [0, 4, 7], [3]⟩,
  ⟨1, 4, 1, [3, 4], [0, 8]⟩,
  ⟨3, 4, 1, [4], [0, 8, 9]⟩,
  ⟨2, 4, 1, [2, 5], [1, 3]⟩,
  ⟨2, 4, 1, [6], [1, 2, 10]⟩,
  ⟨1, 4, 1, [6], [1, 2, 11]⟩,
  ⟨1, 4, 1, [4], [1, 3, 8]⟩,
  ⟨2, 4, 1, [1, 8, 10], [3]⟩,
  ⟨2, 4, 1, [4, 10], [1, 8]⟩,
  ⟨1, 4, 1, [5, 7], [1, 11]⟩,
  ⟨1, 4, 1, [1, 5, 8], [10]⟩,
  ⟨9, 4, 1, [4], [2, 8, 11]⟩,
  ⟨4, 4, 1, [2, 5, 7], [11]⟩,
  ⟨2, 4, 1, [6, 7], [2, 10]⟩,
  ⟨1, 4, 1, [6], [2, 9, 11]⟩,
  ⟨5, 4, 1, [], [2, 8, 9, 11]⟩,
  ⟨3, 4, 1, [5, 9], [3, 8]⟩,
  ⟨4, 4, 1, [5, 9, 11], [3]⟩,
  ⟨1, 5, 1, [0, 1, 7], [3]⟩,
  ⟨5, 5, 1, [], [0, 2, 3, 9]⟩,
  ⟨1, 5, 1, [5], [0, 2, 9]⟩,
  ⟨1, 5, 1, [0, 2, 9], [5]⟩,
  ⟨4, 5, 1, [0, 2, 6], [8]⟩,
  ⟨8, 5, 1, [7], [0, 3, 9]⟩,
  ⟨5, 5, 1, [4, 6, 9], [0]⟩,
  ⟨2, 5, 1, [5], [0, 9, 10]⟩,
  ⟨1, 5, 1, [7], [0, 8, 9]⟩,
  ⟨1, 4, 1, [0, 5], [3, 7]⟩,
  ⟨5, 4, 1, [4], [1, 2, 3]⟩,
  ⟨1, 4, 1, [1, 4, 10], [2]⟩,
  ⟨2, 4, 1, [4], [2, 3, 10]⟩,
  ⟨1, 4, 1, [2, 5], [3, 11]⟩,
  ⟨1, 4, 1, [4, 9, 10], [2]⟩,
  ⟨2, 4, 1, [4, 10, 11], [8]⟩,
  ⟨2, 5, 1, [], [0, 1, 3, 4]⟩,
  ⟨1, 5, 1, [0, 2, 3, 8], []⟩,
  ⟨1, 5, 1, [2, 6, 9], [0]⟩,
  ⟨1, 5, 1, [0, 7], [2, 8]⟩,
  ⟨2, 5, 1, [0, 3, 7], [9]⟩,
  ⟨1, 5, 1, [0, 2, 9], [3]⟩,
  ⟨2, 5, 1, [4, 6], [0, 10]⟩
]

theorem sa4H3_valid : validTemplatesBool 3 4 11 sa4H3Templates = true := by decide

theorem sa4H3_cert :
    checkAndCostPatterns [2, 3, 5, 7] 4 (24 : Int) (-(64 : Int))
      (normalizeTerms true (expandTemplates 3 sa4H3Templates)) = some 360 := by
  decide

theorem sa4_H3_folner_upper_3_over_8 :
    ∀ m : Nat, 1 ≤ m →
      ∃ N₀ : Nat, ∀ N : Nat, N₀ ≤ N →
        ∀ (D : Nat) (y : List Nat → Int),
          SARoundSymFeasible 3 4 N D y →
            (8 : Int) * (m : Int) * sumR N (fun i => y [i]) ≤
              ((3 : Int) * (m : Int) + 8) * (N : Int) * (D : Int) := by
  have hbase := certified_folner_upper_limit 3 4 11 [2, 3, 5, 7] true
    (by intro _; exact ⟨rfl, by decide⟩)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> omega)
    (by decide)
    24 64 (by decide) sa4H3Templates 360 sa4H3_valid sa4H3_cert
  intro m hm
  let N₀ := max (11 + 1) (absSumCoeffs (expandTemplates 3 sa4H3Templates) * 11 + 1) *
    RookFolnerSA.listProd [2, 3, 5, 7] ^ (2 * (360 + 1) * m)
  refine ⟨N₀, fun N hN D y hy => ?_⟩
  have h := hbase m hm N hN D y hy
  have hL : (8 : Int) * ((8 : Int) * (m : Int) * sumR N (fun i => y [i])) =
      (64 : Int) * (m : Int) * sumR N (fun i => y [i]) := by
    have : (8 : Int) * 8 = 64 := rfl; rw [← Int.mul_assoc, ← Int.mul_assoc, this]
  have hR : (8 : Int) * (((3 : Int) * (m : Int) + 8) * (N : Int) * (D : Int)) =
      ((24 : Int) * (m : Int) + 64) * (N : Int) * (D : Int) := by
    have : (8 : Int) * ((3 : Int) * (m : Int) + 8) = (24 : Int) * (m : Int) + 64 := by omega
    rw [← Int.mul_assoc, ← Int.mul_assoc, this]
  apply Int.le_of_mul_le_mul_left _ (by decide : (0 : Int) < 8)
  rw [hL, hR]; exact h

/-- **Theorem 4 (`sa_five_tier_strict_tower_H3`)**:
    First unconditional **5-tier strict asymptotic Sherali-Adams separation tower** on `H_3(N)`:
    ```
      10/31 ≤ SA_4 ≤ 3/8 < 8/21 ≤ SA_3 ≤ 24/61 < 6/13 = SA_2 < 4/7 = SA_1 < 2/3 = SA_0.
    ``` -/
theorem sa_five_tier_strict_tower_H3 :
    (∀ N : Nat, SARoundSymFeasible 3 4 N 31 (rookY 3 4) ∧
      sumR N (fun i => rookY 3 4 [i]) = (N : Int) * 10) ∧
    (∀ m : Nat, 1 ≤ m →
      ∃ N₀ : Nat, ∀ N : Nat, N₀ ≤ N →
        ∀ (D : Nat) (y : List Nat → Int),
          SARoundSymFeasible 3 4 N D y →
            (8 : Int) * (m : Int) * sumR N (fun i => y [i]) ≤
              ((3 : Int) * (m : Int) + 8) * (N : Int) * (D : Int)) ∧
    (∀ N : Nat, SARoundSymFeasible 3 3 N 21 (rookY 3 3) ∧
      sumR N (fun i => rookY 3 3 [i]) = (N : Int) * 8) ∧
    (∀ m : Nat, 1 ≤ m →
      ∃ N₀ : Nat, ∀ N : Nat, N₀ ≤ N →
        ∀ (D : Nat) (y : List Nat → Int),
          SARoundSymFeasible 3 3 N D y →
            (61 : Int) * (m : Int) * sumR N (fun i => y [i]) ≤
              ((24 : Int) * (m : Int) + 61) * (N : Int) * (D : Int)) ∧
    ((10 : Int) * 8 ≤ 3 * 31 ∧
     (3 : Int) * 21 < 8 * 8 ∧
     (8 : Int) * 61 ≤ 24 * 21 ∧
     (24 : Int) * 13 < 6 * 61 ∧
     (6 : Int) * 7 < 4 * 13 ∧
     (4 : Int) * 3 < 2 * 7) := by
  refine ⟨fun N => ?_, sa4_H3_folner_upper_3_over_8,
          sa3_H3_tightened_24_over_61.1, sa3_H3_tightened_24_over_61.2.1, by decide⟩
  have hlow := rook_sa_lower_all_k_r 3 4 N (by decide)
  have hD : rookD 3 4 = 31 := by decide
  have hNum : rookNum 3 4 = 10 := by decide
  rw [hD, hNum] at hlow
  exact ⟨hlow.1, by rw [hlow.2]; ac_rfl⟩

end RookFolnerTower
