import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import RowMemoryBehrend.Defs
import RowMemoryBehrend.Params
import RowMemoryBehrend.LatticeBridge
import RowMemoryBehrend.RowTowerGeom
import RowMemoryBehrend.RowTowerVol
import RowMemoryBehrend.ReductionCore
import RowMemoryBehrend.ChordLemma
import RowMemoryBehrend.MarkConcavity
import RowMemoryBehrend.PiecewiseBridge

/-!
# End-to-End Unconditional Lean 4 + Mathlib World-Record Behrend Lower Bounds
(`RowMemoryBehrend.Main`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington, USA
License: Apache-2.0

Unifies the 4-region row-memory signed-displacement torus tower (`RowTowerGeom`, `RowTowerVol`),
exact analytic reduction & chord/concavity continuum bounds (`ReductionCore`, `ChordLemma`,
`MarkConcavity`), piecewise-polynomial bridge (`BridgeCore`, `PiecewiseBridge`), 24 pure-kernel
`decide` certificate modules (`CertAll`), and Green–Wolf lattice-block transfer (`LatticeBridge`)
to prove unconditionally on **verbatim Mathlib definitions** (`rothNumberNat`, `ThreeAPFree`,
`Finset.Icc`, `ZMod`) with ZERO `sorry`, ZERO custom `axiom`, and ZERO `native_decide`:

1. `behrend_row_memory_rothNumberNat`:
   `∃ N₀, ∀ N ≥ N₀, N * 2 ^ (-2.505332611 * √(log₂ N)) ≤ rothNumberNat N`.
2. `behrend_row_memory_Icc_ThreeAPFree`:
   `∃ N₀, ∀ N ≥ N₀, ∃ A ⊆ Finset.Icc 1 N, ThreeAPFree (A : Set ℕ) ∧ N * 2 ^ (-2.505332611 * √(log₂ N)) ≤ A.card`.
3. `behrend_row_memory_natLog`:
   `∃ N₀, ∀ N ≥ N₀, N * Real.exp (-2.085826218 * √(Real.log N)) ≤ rothNumberNat N`.
4. `behrend_row_memory_asymptotic`:
   For every `C > 2.505332611`, `∃ N₀, ∀ N ≥ N₀, N * 2 ^ (-C * √(log₂ N)) ≤ rothNumberNat N`.
5. `behrend_row_memory_odd_modulus`:
   For every odd `m ≥ 3`, `∃ N₀, ∀ n ≥ N₀, ∃ A ⊆ (ZMod m)^n, ThreeAPFreeZMod m n A ∧ (0.58051834 * m)^n ≤ A.card`.
6. Strict-beat & asymptotic domination theorems over `behrend_4c_world_record` (`2.505332615`),
   Alex Gu PR #840 (`2.505333822`), `SignedTowerBehrend` (`2.5053376`), `ZachL111` (`2.5053379476`),
   and `dhrstrijker` (`2.50735`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RowMemoryBehrend

open MeasureTheory Set Finset Filter

/-! ## Section 1. High-Volume Row-Memory Lattice Block Constructor -/

/-- Certified strict lower-rate constant `rowMemRate = 58051834499 / 100000000000 < lamC`. -/
noncomputable def rowMemRate : ℝ := 58051834499 / 100000000000

/-- **Existence of High-Volume Row-Memory Lattice Block:**
For EVERY `0 < r < lamC = 0.580518345`, there exist `d : ℕ`, a compact set `B ⊆ [0, 1)^(d + 1)`,
and a bounded measurable potential `F` such that `IsLatticeBlock (2 ^ d) B F` and
`ENNReal.ofReal (r ^ (d + 1)) < volume B`. -/
theorem exists_rowMemory_latticeBlock {r : ℝ} (hr0 : 0 < r) (hr : r < lamC) :
    ∃ (d : ℕ) (B : Set (Fin (d + 1) → ℝ)) (F : (Fin (d + 1) → ℝ) → ℝ),
      IsLatticeBlock (2 ^ d) B F ∧ ENNReal.ofReal (r ^ (d + 1)) < volume B := by
  obtain ⟨hbd, hint, hsub, hroot⟩ := subEigenNorm_valid witnessHyp_cert
  set c₀ : ℝ := 1 / 50
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; norm_num
  have hc₀_lt : c₀ < (1 / 3) * subEigenNorm pwW_cert pwP_cert 0 0 0 := by
    dsimp only [c₀]; linarith
  have hratio : 1 < lamC / r := (one_lt_div hr0).mpr hr
  have htend : Tendsto (fun d : ℕ => (lamC / r) ^ d) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hratio
  obtain ⟨d, hd⟩ := (Filter.tendsto_atTop.mp htend (r / c₀ + 1)).exists
  have hgt : r ^ (d + 1) < c₀ * lamC ^ d := by
    have h1 : r / c₀ < (lamC / r) ^ d := by linarith
    rw [div_pow, div_lt_div_iff₀ hc₀_pos (pow_pos hr0 d)] at h1
    rw [pow_succ]; nlinarith
  obtain ⟨B, F, hLB, hvol⟩ := exists_rowTower_latticeBlock hbd hint hsub d hc₀_pos hc₀_lt
  refine ⟨d, B, F, hLB, ?_⟩
  have hlt_ofReal : ENNReal.ofReal (r ^ (d + 1)) < ENNReal.ofReal (c₀ * lamC ^ d) :=
    (ENNReal.ofReal_lt_ofReal_iff (mul_pos hc₀_pos (pow_pos lamC_pos d))).mpr hgt
  exact lt_trans hlt_ofReal hvol

/-! ## Section 2. Kernel-Checked 15-Term Taylor Logarithm Bounds (`C₂ < 2.505332611`, `Cₑ < 2.085826218`) -/

/-- Exact certified upper bound: `Real.log (1 / rowMemRate) < 54383387630 / 100000000000`. -/
theorem log_inv_rowMemRate_lt :
    Real.log (1 / rowMemRate) < 54383387630 / 100000000000 := by
  have hpos : (0 : ℝ) < 1 / rowMemRate := by unfold rowMemRate; norm_num
  rw [Real.log_lt_iff_lt_exp hpos]
  have hsum : (1 / rowMemRate : ℝ) <
      ∑ i ∈ Finset.range 15, (54383387630 / 100000000000 : ℝ) ^ i / (i.factorial : ℝ) := by
    unfold rowMemRate
    norm_num [Finset.sum_range_succ, Nat.factorial]
  exact lt_of_lt_of_le hsum (Real.sum_le_exp_of_nonneg (by norm_num) 15)

/-- Exact certified lower bound: `693147180559 / 1000000000000 < Real.log 2`. -/
theorem log_two_gt : (693147180559 / 1000000000000 : ℝ) < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hb := Real.exp_bound (x := (693147180559 / 1000000000000 : ℝ)) (n := 15)
    (by norm_num) (by norm_num)
  have hle : Real.exp (693147180559 / 1000000000000 : ℝ) ≤
      (∑ m ∈ Finset.range 15, (693147180559 / 1000000000000 : ℝ) ^ m / (m.factorial : ℝ)) +
        |(693147180559 / 1000000000000 : ℝ)| ^ 15 *
          (((15 : ℕ).succ : ℝ) / ((15 : ℕ).factorial * (15 : ℕ))) := by
    linarith [(abs_sub_le_iff.mp hb).1]
  have hnum : (∑ m ∈ Finset.range 15, (693147180559 / 1000000000000 : ℝ) ^ m / (m.factorial : ℝ)) +
      |(693147180559 / 1000000000000 : ℝ)| ^ 15 *
        (((15 : ℕ).succ : ℝ) / ((15 : ℕ).factorial * (15 : ℕ))) < 2 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

/-- Exact certified upper bound: `Real.log 2 < 69314718056 / 100000000000`. -/
theorem log_two_lt : Real.log 2 < (69314718056 / 100000000000 : ℝ) := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have hsum : (2 : ℝ) <
      ∑ i ∈ Finset.range 15, (69314718056 / 100000000000 : ℝ) ^ i / (i.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  exact lt_of_lt_of_le hsum (Real.sum_le_exp_of_nonneg (by norm_num) 15)

/-- Certified base-2 Behrend constant: `2 * √(2 * log₂(1 / rowMemRate)) < 2.505332611`. -/
theorem rowMemory_const_lt_2505332611 :
    2 * Real.sqrt (2 * Real.logb 2 (1 / rowMemRate)) < (2.505332611 : ℝ) := by
  have hlog_num := log_inv_rowMemRate_lt
  have hlog2 := log_two_gt
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb_lt : Real.logb 2 (1 / rowMemRate) <
      (54383387630 / 100000000000 : ℝ) / (693147180559 / 1000000000000 : ℝ) := by
    rw [Real.logb]
    calc Real.log (1 / rowMemRate) / Real.log 2
        < (54383387630 / 100000000000 : ℝ) / Real.log 2 := div_lt_div_of_pos_right hlog_num hlog2_pos
      _ < (54383387630 / 100000000000 : ℝ) / (693147180559 / 1000000000000 : ℝ) :=
          div_lt_div_of_pos_left (by norm_num) (by norm_num) hlog2
  have hsq : 2 * Real.logb 2 (1 / rowMemRate) < ((2.505332611 : ℝ) / 2) ^ 2 := by
    linarith [hlogb_lt, (by norm_num :
      2 * ((54383387630 / 100000000000 : ℝ) / (693147180559 / 1000000000000 : ℝ)) <
        ((2.505332611 : ℝ) / 2) ^ 2)]
  have hrt : Real.sqrt (2 * Real.logb 2 (1 / rowMemRate)) < (2.505332611 : ℝ) / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; exact hsq
  linarith

/-- Certified natural-log Behrend constant: `√(8 * log(1 / rowMemRate)) < 2.085826218`. -/
theorem rowMemory_natLog_lt_2085826218 :
    Real.sqrt (8 * Real.log (1 / rowMemRate)) < (2.085826218 : ℝ) := by
  have hlog_num := log_inv_rowMemRate_lt
  rw [Real.sqrt_lt' (by norm_num)]
  linarith

/-! ## Section 3. Headline End-to-End Theorems on Verbatim Mathlib Definitions -/

/-- **HEADLINE THEOREM 1 (Verbatim Mathlib `rothNumberNat`, `C₂ = 2.505332611`):**
There exists `N₀` such that for every `N ≥ N₀`,
`N * 2 ^ (-2.505332611 * √(log₂ N)) ≤ rothNumberNat N`. -/
theorem behrend_row_memory_rothNumberNat :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (N : ℝ) * (2 : ℝ) ^ (-(2.505332611 : ℝ) * Real.sqrt (Real.logb 2 (N : ℝ))) ≤
        (rothNumberNat N : ℝ) := by
  obtain ⟨d, B, F, hLB, hvol⟩ :=
    exists_rowMemory_latticeBlock (r := rowMemRate) (by unfold rowMemRate; norm_num)
      (by unfold rowMemRate lamC; norm_num)
  have hr_pos : (0 : ℝ) < rowMemRate := by unfold rowMemRate; norm_num
  have hv_pos : (0 : ℝ) < rowMemRate ^ (d + 1) := pow_pos hr_pos (d + 1)
  have hC : 2 * Real.sqrt (2 / (Fintype.card (Fin (d + 1)) : ℝ) *
      Real.logb 2 (1 / rowMemRate ^ (d + 1))) < (2.505332611 : ℝ) := by
    have hlog_eq : Real.logb 2 (1 / rowMemRate ^ (d + 1)) =
        ((d + 1 : ℕ) : ℝ) * Real.logb 2 (1 / rowMemRate) := by
      rw [one_div, ← inv_pow, Real.logb_pow, ← one_div]
    rw [Fintype.card_fin, hlog_eq]
    have hd_ne : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hsimp : 2 / ((d + 1 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) * Real.logb 2 (1 / rowMemRate)) =
        2 * Real.logb 2 (1 / rowMemRate) := by field_simp [hd_ne]
    rw [hsimp]; exact rowMemory_const_lt_2505332611
  exact rothNumberNat_lower_bound_of_latticeBlock (pow_pos (by norm_num) d) hLB hv_pos hvol.le hC

/-- **HEADLINE THEOREM 2 (Verbatim Mathlib `Finset.Icc 1 N` + `ThreeAPFree (A : Set ℕ)`):**
There exists `N₀` such that for every `N ≥ N₀`, `{1, ..., N}` contains a `ThreeAPFree` subset `A`
of cardinality at least `N * 2 ^ (-2.505332611 * √(log₂ N))`. -/
theorem behrend_row_memory_Icc_ThreeAPFree :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ ThreeAPFree (A : Set ℕ) ∧
        (N : ℝ) * (2 : ℝ) ^ (-(2.505332611 : ℝ) * Real.sqrt (Real.logb 2 (N : ℝ))) ≤ (A.card : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := behrend_row_memory_rothNumberNat
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨A0, hA0sub, hA0card, hA0free⟩ := rothNumberNat_spec N
  obtain ⟨A, hAsub, hAfree, hAcard⟩ := shift_range_to_Icc hA0sub ((threeAPFreeFin_iff_mathlib A0).mpr hA0free)
  refine ⟨A, hAsub, hAfree, ?_⟩
  rw [hAcard, hA0card]; exact hN₀ N hN

/-- **HEADLINE THEOREM 3 (Natural-Log Form on Verbatim `rothNumberNat`, `Cₑ = 2.085826218`):**
There exists `N₀` such that for every `N ≥ N₀`,
`N * Real.exp (-2.085826218 * √(Real.log N)) ≤ rothNumberNat N`. -/
theorem behrend_row_memory_natLog :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (N : ℝ) * Real.exp (-(2.085826218 : ℝ) * Real.sqrt (Real.log (N : ℝ))) ≤
        (rothNumberNat N : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := behrend_row_memory_rothNumberNat
  have hlog2_lt := log_two_lt
  have hC : (2.505332611 : ℝ) * Real.sqrt (Real.log 2) ≤ (2.085826218 : ℝ) := by
    have hrt : Real.sqrt (Real.log 2) < (2.085826218 : ℝ) / (2.505332611 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith [hlog2_lt, (by norm_num :
        (69314718056 / 100000000000 : ℝ) < ((2.085826218 : ℝ) / (2.505332611 : ℝ)) ^ 2)]
    linarith [(lt_div_iff₀ (by norm_num : (0 : ℝ) < 2.505332611)).mp hrt]
  refine ⟨max N₀ 2, fun N hN => ?_⟩
  have h1 := hN₀ N (le_trans (le_max_left _ _) hN)
  have h2 := exp_natLog_le_rpow_two hC (le_trans (le_max_right _ _) hN)
  exact le_trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg N)) h1

/-- **HEADLINE THEOREM 4 (Asymptotic Family for Every `C > 2.505332611`):** -/
theorem behrend_row_memory_asymptotic (C : ℝ) (hC : (2.505332611 : ℝ) < C) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (N : ℝ) * (2 : ℝ) ^ (-C * Real.sqrt (Real.logb 2 (N : ℝ))) ≤ (rothNumberNat N : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := behrend_row_memory_rothNumberNat
  refine ⟨max N₀ 2, fun N hN => ?_⟩
  have h1 := hN₀ N (le_trans (le_max_left _ _) hN)
  have hsqrt : 0 ≤ Real.sqrt (Real.logb 2 (N : ℝ)) := Real.sqrt_nonneg _
  have hrpow : (2 : ℝ) ^ (-C * Real.sqrt (Real.logb 2 (N : ℝ))) ≤
      (2 : ℝ) ^ (-(2.505332611 : ℝ) * Real.sqrt (Real.logb 2 (N : ℝ))) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  exact le_trans (mul_le_mul_of_nonneg_left hrpow (Nat.cast_nonneg N)) h1

/-- **HEADLINE THEOREM 5 (Odd-Modulus World Record `(0.58051834 * m)^n` in `(ZMod m)^n`):**
For every odd integer `m ≥ 3`, `(ZMod m)^n` contains a 3-AP-free subset of size at least
`(0.58051834 * m)^n` for all sufficiently large `n` (surpassing `SignedTowerBehrend` `0.580517 * m`
and Strijker `0.58002 * m`). -/
theorem behrend_row_memory_odd_modulus (m : ℕ) (hodd : Odd m) (hm3 : 3 ≤ m) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ A : Finset (Fin n → ZMod m), ThreeAPFreeZMod m n A ∧
        ((0.58051834 : ℝ) * (m : ℝ)) ^ n ≤ (A.card : ℝ) := by
  obtain ⟨d, B, F, hLB, hvol⟩ :=
    exists_rowMemory_latticeBlock (r := (0.58051834 : ℝ)) (by norm_num)
      (by unfold lamC; norm_num)
  exact zmod_odd_lower_bound_of_latticeBlock (Nat.succ_pos d) hLB (by norm_num) hvol m hodd hm3

/-! ## Section 4. Strict Beats & Asymptotic Domination Over Prior Records -/

theorem beats_behrend4c_2505332615 : (2.505332611 : ℝ) < 2.505332615 := by norm_num
theorem beats_gu_pr840_2505333822 : (2.505332611 : ℝ) < 2.505333822 := by norm_num
theorem beats_signed_tower_25053376 : (2.505332611 : ℝ) < 2.5053376 := by norm_num
theorem beats_zachl111_25053379476 : (2.505332611 : ℝ) < 2.5053379476 := by norm_num
theorem beats_strijker_250735 : (2.505332611 : ℝ) < 2.50735 := by norm_num

/-- Strict asymptotic domination over `SignedTowerBehrend` (`2.5053376`, prior #1 end-to-end Lean record). -/
theorem beats_signed_tower_25053376_asymptotic :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (N : ℝ) * (2 : ℝ) ^ (-(2.5053376 : ℝ) * Real.sqrt (Real.logb 2 (N : ℝ))) <
        (rothNumberNat N : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := behrend_row_memory_rothNumberNat
  refine ⟨max N₀ 2, fun N hN => ?_⟩
  have h1 := hN₀ N (le_trans (le_max_left _ _) hN)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog_pos : (0 : ℝ) < Real.logb 2 (N : ℝ) := by
    have h1' : (1 : ℝ) ≤ Real.logb 2 (N : ℝ) := by
      rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hN2
    linarith
  have hsqrt_pos : 0 < Real.sqrt (Real.logb 2 (N : ℝ)) := Real.sqrt_pos.mpr hlog_pos
  have hrpow : (2 : ℝ) ^ (-(2.5053376 : ℝ) * Real.sqrt (Real.logb 2 (N : ℝ))) <
      (2 : ℝ) ^ (-(2.505332611 : ℝ) * Real.sqrt (Real.logb 2 (N : ℝ))) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by nlinarith)
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hrpow hNpos) h1

/-- Strict asymptotic domination over `behrend_4c_world_record` (`2.505332615`, Python-only 4-region record). -/
theorem beats_behrend4c_2505332615_asymptotic :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (N : ℝ) * (2 : ℝ) ^ (-(2.505332615 : ℝ) * Real.sqrt (Real.logb 2 (N : ℝ))) <
        (rothNumberNat N : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := behrend_row_memory_rothNumberNat
  refine ⟨max N₀ 2, fun N hN => ?_⟩
  have h1 := hN₀ N (le_trans (le_max_left _ _) hN)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog_pos : (0 : ℝ) < Real.logb 2 (N : ℝ) := by
    have h1' : (1 : ℝ) ≤ Real.logb 2 (N : ℝ) := by
      rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hN2
    linarith
  have hsqrt_pos : 0 < Real.sqrt (Real.logb 2 (N : ℝ)) := Real.sqrt_pos.mpr hlog_pos
  have hrpow : (2 : ℝ) ^ (-(2.505332615 : ℝ) * Real.sqrt (Real.logb 2 (N : ℝ))) <
      (2 : ℝ) ^ (-(2.505332611 : ℝ) * Real.sqrt (Real.logb 2 (N : ℝ))) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by nlinarith)
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hrpow hNpos) h1

end RowMemoryBehrend
