import Mathlib
import SignedTowerBehrend.Defs
import SignedTowerBehrend.LatticeBridge
import SignedTowerBehrend.TowerGeom
import SignedTowerBehrend.PiecewiseLinear
import SignedTowerBehrend.WitnessData
import SignedTowerBehrend.Cert0
import SignedTowerBehrend.Cert1
import SignedTowerBehrend.Cert2
import SignedTowerBehrend.Cert3
import SignedTowerBehrend.Cert4
import SignedTowerBehrend.Cert5

/-!
# End-to-End Unconditional Lean 4 + Mathlib World-Record Behrend Lower Bounds
(`SignedTowerBehrend.Main`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington, USA
License: Apache-2.0

Assembles all 6 parallel pure-kernel certificate modules (`Cert0..Cert5`) with the
measure-theoretic two-state signed-displacement torus tower (`TowerGeom`) and Green–Wolf
dilation transfer (`LatticeBridge`) to prove unconditionally on **verbatim Mathlib definitions**
(`rothNumberNat`, `ThreeAPFree`, `Finset.Icc`, `ZMod`):

1. `behrend_signed_tower_rothNumberNat`:
   `∃ N₀, ∀ N ≥ N₀, N * 2 ^ (-2.5053376 * √(log₂ N)) ≤ rothNumberNat N`.
2. `behrend_signed_tower_Icc_ThreeAPFree`:
   `∃ N₀, ∀ N ≥ N₀, ∃ A ⊆ Finset.Icc 1 N, ThreeAPFree (A : Set ℕ) ∧ N * 2 ^ (-2.5053376 * √(log₂ N)) ≤ A.card`.
3. `behrend_signed_tower_natLog`:
   `∃ N₀, ∀ N ≥ N₀, N * Real.exp (-2.0858304 * √(Real.log N)) ≤ rothNumberNat N`.
4. `behrend_signed_tower_asymptotic`:
   For every `C > 2.5053376`, `∃ N₀, ∀ N ≥ N₀, N * 2 ^ (-C * √(log₂ N)) ≤ rothNumberNat N`.
5. `behrend_signed_tower_odd_modulus`:
   For every odd `m ≥ 3`, `∃ N₀, ∀ n ≥ N₀, ∃ A ⊆ (ZMod m)^n, ThreeAPFreeZMod m n A ∧ (0.580517 * m)^n ≤ A.card`.
6. `beats_strijker_250735_asymptotic` & `beats_zachl111_25053379476`:
   Strict asymptotic domination over `C = 2.50735` (previous #1 end-to-end Lean record) and
   strict exponent improvement over `2.5053379476`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SignedTowerBehrend

open MeasureTheory Set Finset Filter

/-! ## Section 1. Combining All 6 Parallel Pure-Kernel Certificate Modules -/

private theorem cert_inact_all (i : Bool) (j : ℕ) (hj : j ≤ cutIdx i) :
    checkInactRat row0 (if i then row1 else row0) i ((j : ℤ) - 3072) 8192 witnessDmax = true := by
  have hpred : checkInactGridPred i j = true := by
    cases i
    · have hj_lt : j < 11 * 512 := by simp only [cutIdx, Bool.false_eq_true, ite_false] at hj; omega
      have hdiv : j / 512 < 11 := by omega
      match hk : j / 512 with
      | 0 => exact checkAllPow2_sound 9 0 _ cert_inact_f_0 j (by omega) (by norm_num; omega)
      | 1 => exact checkAllPow2_sound 9 512 _ cert_inact_f_1 j (by omega) (by norm_num; omega)
      | 2 => exact checkAllPow2_sound 9 1024 _ cert_inact_f_2 j (by omega) (by norm_num; omega)
      | 3 => exact checkAllPow2_sound 9 1536 _ cert_inact_f_3 j (by omega) (by norm_num; omega)
      | 4 => exact checkAllPow2_sound 9 2048 _ cert_inact_f_4 j (by omega) (by norm_num; omega)
      | 5 => exact checkAllPow2_sound 9 2560 _ cert_inact_f_5 j (by omega) (by norm_num; omega)
      | 6 => exact checkAllPow2_sound 9 3072 _ cert_inact_f_6 j (by omega) (by norm_num; omega)
      | 7 => exact checkAllPow2_sound 9 3584 _ cert_inact_f_7 j (by omega) (by norm_num; omega)
      | 8 => exact checkAllPow2_sound 9 4096 _ cert_inact_f_8 j (by omega) (by norm_num; omega)
      | 9 => exact checkAllPow2_sound 9 4608 _ cert_inact_f_9 j (by omega) (by norm_num; omega)
      | 10 => exact checkAllPow2_sound 9 5120 _ cert_inact_f_10 j (by omega) (by norm_num; omega)
      | k + 11 => omega
    · have hj_lt : j < 11 * 512 := by simp only [cutIdx, ite_true] at hj; omega
      have hdiv : j / 512 < 11 := by omega
      match hk : j / 512 with
      | 0 => exact checkAllPow2_sound 9 0 _ cert_inact_t_0 j (by omega) (by norm_num; omega)
      | 1 => exact checkAllPow2_sound 9 512 _ cert_inact_t_1 j (by omega) (by norm_num; omega)
      | 2 => exact checkAllPow2_sound 9 1024 _ cert_inact_t_2 j (by omega) (by norm_num; omega)
      | 3 => exact checkAllPow2_sound 9 1536 _ cert_inact_t_3 j (by omega) (by norm_num; omega)
      | 4 => exact checkAllPow2_sound 9 2048 _ cert_inact_t_4 j (by omega) (by norm_num; omega)
      | 5 => exact checkAllPow2_sound 9 2560 _ cert_inact_t_5 j (by omega) (by norm_num; omega)
      | 6 => exact checkAllPow2_sound 9 3072 _ cert_inact_t_6 j (by omega) (by norm_num; omega)
      | 7 => exact checkAllPow2_sound 9 3584 _ cert_inact_t_7 j (by omega) (by norm_num; omega)
      | 8 => exact checkAllPow2_sound 9 4096 _ cert_inact_t_8 j (by omega) (by norm_num; omega)
      | 9 => exact checkAllPow2_sound 9 4608 _ cert_inact_t_9 j (by omega) (by norm_num; omega)
      | 10 => exact checkAllPow2_sound 9 5120 _ cert_inact_t_10 j (by omega) (by norm_num; omega)
      | k + 11 => omega
  unfold checkInactGridPred witnessRow at hpred
  simpa [hj] using hpred

private theorem cert_act_all (i : Bool) (j : ℕ) (hlo : cutIdx i ≤ j) (hhi : j ≤ 8192) :
    checkActNode row1 (if i then row1 else row0) j = true := by
  by_cases h8192 : j = 8192
  · subst h8192
    cases i
    · simpa [witnessRow] using cert_act_f_last
    · simpa [witnessRow] using cert_act_t_last
  · have hpred : checkActGridPred i j = true := by
      cases i
      · have hge : 5120 ≤ j := by simp only [cutIdx, Bool.false_eq_true, ite_false] at hlo; omega
        have hlt : j < 8192 := by omega
        match hk : j / 512 with
        | 10 => exact checkAllPow2_sound 9 5120 _ cert_act_f_10 j (by omega) (by norm_num; omega)
        | 11 => exact checkAllPow2_sound 9 5632 _ cert_act_f_11 j (by omega) (by norm_num; omega)
        | 12 => exact checkAllPow2_sound 9 6144 _ cert_act_f_12 j (by omega) (by norm_num; omega)
        | 13 => exact checkAllPow2_sound 9 6656 _ cert_act_f_13 j (by omega) (by norm_num; omega)
        | 14 => exact checkAllPow2_sound 9 7168 _ cert_act_f_14 j (by omega) (by norm_num; omega)
        | 15 => exact checkAllPow2_sound 9 7680 _ cert_act_f_15 j (by omega) (by norm_num; omega)
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => omega
        | k + 16 => omega
      · have hge : 5120 ≤ j := by simp only [cutIdx, ite_true] at hlo; omega
        have hlt : j < 8192 := by omega
        match hk : j / 512 with
        | 10 => exact checkAllPow2_sound 9 5120 _ cert_act_t_10 j (by omega) (by norm_num; omega)
        | 11 => exact checkAllPow2_sound 9 5632 _ cert_act_t_11 j (by omega) (by norm_num; omega)
        | 12 => exact checkAllPow2_sound 9 6144 _ cert_act_t_12 j (by omega) (by norm_num; omega)
        | 13 => exact checkAllPow2_sound 9 6656 _ cert_act_t_13 j (by omega) (by norm_num; omega)
        | 14 => exact checkAllPow2_sound 9 7168 _ cert_act_t_14 j (by omega) (by norm_num; omega)
        | 15 => exact checkAllPow2_sound 9 7680 _ cert_act_t_15 j (by omega) (by norm_num; omega)
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => omega
        | k + 16 => omega
    unfold checkActGridPred witnessRow at hpred
    simpa [hlo] using hpred

/-- The certified continuous two-state sub-eigenvector `witnessF`. -/
noncomputable def witnessF (i : Bool) : ℝ → ℝ :=
  if i then pwLin row1 else pwLin row0

theorem witnessF_subeig (i : Bool) {z : ℝ} (hzl : -(3 / 8 : ℝ) ≤ z) (hzh : z ≤ 5 / 8) :
    certRate * witnessF i z ≤ towerOp witnessF i z :=
  pwLin_subeig_of_checks row0_valid row1_valid cert_inact_all
    (fun b => by cases b <;> [exact cert_bp2_f; exact cert_bp2_t])
    (fun b => by cases b <;> [exact cert_bp3_f; exact cert_bp3_t])
    cert_act_all i z hzl hzh

/-! ## Section 2. Volume Growth Lower Bound for Trimmed Root Towers -/

/-- By monotonicity of `towerOp`, iterating from `1/3 ≥ (1 / (3 * umax)) * witnessF` yields
`iterOp d (1/3) i z ≥ (1 / (3 * umax)) * certRate ^ d * witnessF i z`! -/
theorem iterOp_ge_witnessF :
    ∀ (d : ℕ) (i : Bool) (z : ℝ), -(3 / 8 : ℝ) ≤ z → z ≤ 5 / 8 →
      (1 / (3 * (witnessUmax : ℝ))) * certRate ^ d * witnessF i z ≤
        iterOp d (fun _ _ => (1 / 3 : ℝ)) i z
  | 0, i, z, hzl, hzh => by
      dsimp only [iterOp]
      rw [pow_zero, mul_one]
      have hle : witnessF i z ≤ (witnessUmax : ℝ) := by
        cases i
        · exact (pwLin_pos_le row0_valid hzl hzh).2
        · exact (pwLin_pos_le row1_valid hzl hzh).2
      have hu_pos : (0 : ℝ) < (witnessUmax : ℝ) := by unfold witnessUmax; norm_num
      have h1 : (1 / (3 * (witnessUmax : ℝ))) * witnessF i z ≤ (1 / (3 * (witnessUmax : ℝ))) * (witnessUmax : ℝ) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
      have h2 : (1 / (3 * (witnessUmax : ℝ))) * (witnessUmax : ℝ) = 1 / 3 := by field_simp [hu_pos.ne']
      linarith
  | d + 1, i, z, hzl, hzh => by
      dsimp only [iterOp]
      set c := (1 / (3 * (witnessUmax : ℝ))) * certRate ^ d
      have hc_nn : 0 ≤ c := by dsimp only [c]; unfold certRate witnessUmax; positivity
      have hint_w : ∀ b, IntegrableOn (fun u => c * witnessF b u) (Icc (-(3 / 8 : ℝ)) (5 / 8)) volume := by
        intro b
        have hb : IntegrableOn (witnessF b) (Icc (-(3 / 8 : ℝ)) (5 / 8)) volume := by
          cases b <;> [exact pwLin_integrableOn row0; exact pwLin_integrableOn row1]
        exact hb.const_mul c
      have hint_it : ∀ b, IntegrableOn (iterOp d (fun _ _ => (1 / 3 : ℝ)) b) (Icc (-(3 / 8 : ℝ)) (5 / 8)) volume := by
        intro b
        obtain ⟨hm, hb, _⟩ := volume_inTower_eq d
        refine Integrable.mono' (g := fun _ => (1 : ℝ))
          (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne))
          (hm b).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
        have hbu := hb b u hu.1 hu.2
        rw [Real.norm_eq_abs, abs_of_nonneg hbu.1]; exact hbu.2
      have hmono := towerOp_mono hint_w hint_it
        (fun b u hul huh => iterOp_ge_witnessF d b u hul huh) i hzl hzh
      rw [towerOp_const_mul] at hmono
      have hsub := witnessF_subeig i hzl hzh
      have hstep := mul_le_mul_of_nonneg_left hsub hc_nn
      calc (1 / (3 * (witnessUmax : ℝ))) * certRate ^ (d + 1) * witnessF i z
          = c * (certRate * witnessF i z) := by dsimp only [c]; rw [pow_succ]; ring
        _ ≤ c * towerOp witnessF i z := hstep
        _ ≤ towerOp (iterOp d (fun _ _ => (1 / 3 : ℝ))) i z := hmono

/-- Certified strict lower-rate constant `lambdaStar = 58051709 / 100000000 < certRate`. -/
noncomputable def lambdaStar : ℝ := 58051709 / 100000000

/-- **Existence of High-Volume Trimmed Lattice Block:**
For EVERY `r < certRate` (with `0 < r`), there exist `d : ℕ`, `δ ∈ (0, 1/100)`, and a bounded
measurable potential `f` such that `inTrimTower δ d 0 0` is an `IsLatticeBlock (2 ^ d)` with
strict volume lower bound `ENNReal.ofReal (r ^ (d + 1)) < volume (inTrimTower δ d 0 0)`. -/
theorem exists_signedTower_latticeBlock {r : ℝ} (hr0 : 0 < r) (hr : r < certRate) :
    ∃ (d : ℕ) (δ : ℝ) (f : (Fin (d + 1) → ℝ) → ℝ),
      0 < δ ∧ δ < 1 / 100 ∧
      IsLatticeBlock (2 ^ d) (inTrimTower δ d 0 0) f ∧
      ENNReal.ofReal (r ^ (d + 1)) < volume (inTrimTower δ d 0 0) := by
  have hw0_pos : 0 < witnessF false 0 := (pwLin_pos_le row0_valid (by norm_num) (by norm_num)).1
  set c₀ : ℝ := (1 / (6 * (witnessUmax : ℝ))) * witnessF false 0
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; unfold witnessUmax; positivity
  have hratio : 1 < certRate / r := (one_lt_div hr0).mpr hr
  have htend : Tendsto (fun d : ℕ => (certRate / r) ^ d) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hratio
  obtain ⟨d, hd⟩ := (Filter.tendsto_atTop.mp htend (r / c₀ + 1)).exists
  have hgt : r ^ (d + 1) < c₀ * certRate ^ d := by
    have h1 : r / c₀ < (certRate / r) ^ d := by linarith
    rw [div_pow, div_lt_div_iff₀ hc₀_pos (pow_pos hr0 d)] at h1
    rw [pow_succ]; nlinarith
  -- Choose explicit tiny margin `δ` so `7 * (d + 1) * δ ≤ c₀ * certRate ^ d`!
  set δ : ℝ := min (1 / 200) (c₀ * certRate ^ d / (7 * ((d + 1 : ℕ) : ℝ)))
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos (by unfold certRate; positivity) (by positivity))
  have hδ1 : δ < 1 / 100 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  obtain ⟨f, hLB⟩ := exists_trimTower_isLatticeBlock hδ0 hδ1 d
  refine ⟨d, δ, f, hδ0, hδ1, hLB, ?_⟩
  have hvol_full : volume (inTower d 0 0) = ENNReal.ofReal (iterOp d (fun _ _ => 1 / 3) false 0) :=
    (volume_inTower_eq d).2.2 0 0 (Or.inl rfl) (by norm_num) (by norm_num)
  have hiter_ge : 2 * c₀ * certRate ^ d ≤ iterOp d (fun _ _ => 1 / 3) false 0 := by
    have h := iterOp_ge_witnessF d false 0 (by norm_num) (by norm_num)
    have hrew : 2 * c₀ * certRate ^ d = (1 / (3 * (witnessUmax : ℝ))) * certRate ^ d * witnessF false 0 := by
      dsimp only [c₀]; ring
    linarith
  have hgap0 : δ ≤ |(0 : ℝ) - cutOf (idxOf 0)| := by
    have : cutOf (idxOf 0) = 149 / 512 := rfl
    rw [this]; rw [show |(0 : ℝ) - 149 / 512| = 149 / 512 by norm_num]
    linarith
  have hsdiff := volume_inTower_sdiff_inTrimTower_le hδ0 hδ1 d 0 0 (Or.inl rfl) (by norm_num) (by norm_num) hgap0
  have h7δ : 7 * ((d + 1 : ℕ) : ℝ) * δ ≤ c₀ * certRate ^ d := by
    have hδ_le : δ ≤ c₀ * certRate ^ d / (7 * ((d + 1 : ℕ) : ℝ)) := min_le_right _ _
    have hden : (0 : ℝ) < 7 * ((d + 1 : ℕ) : ℝ) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hδ_le hden.le
    rwa [mul_div_cancel₀ _ hden.ne'] at h1
  have hunion : volume (inTower d 0 0) ≤ volume (inTrimTower δ d 0 0) + volume (inTower d 0 0 \ inTrimTower δ d 0 0) := by
    have hcov : inTower d 0 0 ⊆ inTrimTower δ d 0 0 ∪ (inTower d 0 0 \ inTrimTower δ d 0 0) :=
      fun x hx => by by_cases h : x ∈ inTrimTower δ d 0 0 <;> [exact Or.inl h; exact Or.inr ⟨hx, h⟩]
    exact (measure_mono hcov).trans (measure_union_le _ _)
  have hfin_sdiff : volume (inTower d 0 0 \ inTrimTower δ d 0 0) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsdiff
  have hvol_trim_ge : ENNReal.ofReal (c₀ * certRate ^ d) ≤ volume (inTrimTower δ d 0 0) := by
    have h1 : ENNReal.ofReal (c₀ * certRate ^ d) + ENNReal.ofReal (7 * ((d + 1 : ℕ) : ℝ) * δ) ≤
        ENNReal.ofReal (2 * c₀ * certRate ^ d) := by
      rw [← ENNReal.ofReal_add (by unfold certRate; positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have h2 : ENNReal.ofReal (2 * c₀ * certRate ^ d) ≤ volume (inTower d 0 0) := by
      rw [hvol_full]; exact ENNReal.ofReal_le_ofReal hiter_ge
    have h3 : ENNReal.ofReal (c₀ * certRate ^ d) + volume (inTower d 0 0 \ inTrimTower δ d 0 0) ≤
        volume (inTrimTower δ d 0 0) + volume (inTower d 0 0 \ inTrimTower δ d 0 0) :=
      calc ENNReal.ofReal (c₀ * certRate ^ d) + volume (inTower d 0 0 \ inTrimTower δ d 0 0)
          ≤ ENNReal.ofReal (c₀ * certRate ^ d) + ENNReal.ofReal (7 * ((d + 1 : ℕ) : ℝ) * δ) :=
            add_le_add (le_refl _) hsdiff
        _ ≤ ENNReal.ofReal (2 * c₀ * certRate ^ d) := h1
        _ ≤ volume (inTower d 0 0) := h2
        _ ≤ volume (inTrimTower δ d 0 0) + volume (inTower d 0 0 \ inTrimTower δ d 0 0) := hunion
    exact (ENNReal.add_le_add_iff_right hfin_sdiff).mp h3
  exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by unfold certRate; positivity)).mpr hgt) hvol_trim_ge

/-! ## Section 3. Kernel-Checked Logarithm Bounds (`C₂ < 2.5053376`, `Cₑ < 2.0858304`) -/

/-- Exact certified upper bound: `Real.log (1 / lambdaStar) < 543836039 / 1000000000`. -/
theorem log_inv_lambdaStar_lt : Real.log (1 / lambdaStar) < 543836039 / 1000000000 := by
  have hpos : (0 : ℝ) < 1 / lambdaStar := by unfold lambdaStar; norm_num
  rw [Real.log_lt_iff_lt_exp hpos]
  have hsum : (1 / lambdaStar : ℝ) < ∑ i ∈ Finset.range 15, (543836039 / 1000000000 : ℝ) ^ i / (i.factorial : ℝ) := by
    unfold lambdaStar
    norm_num [Finset.sum_range_succ, Nat.factorial]
  exact lt_of_lt_of_le hsum (Real.sum_le_exp_of_nonneg (by norm_num) 15)

/-- Exact certified lower bound: `6931471805 / 10000000000 < Real.log 2`. -/
theorem log_two_gt : (6931471805 / 10000000000 : ℝ) < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hb := Real.exp_bound (x := (6931471805 / 10000000000 : ℝ)) (n := 15)
    (by norm_num) (by norm_num)
  have hle : Real.exp (6931471805 / 10000000000 : ℝ) ≤
      (∑ m ∈ Finset.range 15, (6931471805 / 10000000000 : ℝ) ^ m / (m.factorial : ℝ)) +
        |(6931471805 / 10000000000 : ℝ)| ^ 15 * (((15 : ℕ).succ : ℝ) / ((15 : ℕ).factorial * (15 : ℕ))) := by
    linarith [(abs_sub_le_iff.mp hb).1]
  have hnum : (∑ m ∈ Finset.range 15, (6931471805 / 10000000000 : ℝ) ^ m / (m.factorial : ℝ)) +
      |(6931471805 / 10000000000 : ℝ)| ^ 15 * (((15 : ℕ).succ : ℝ) / ((15 : ℕ).factorial * (15 : ℕ))) < 2 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

/-- Certified base-2 Behrend constant: `2 * √(2 * log₂(1 / lambdaStar)) < 2.5053376`. -/
theorem signedTower_const_lt_25053376 :
    2 * Real.sqrt (2 * Real.logb 2 (1 / lambdaStar)) < (2.5053376 : ℝ) := by
  have hlog_num := log_inv_lambdaStar_lt
  have hlog2 := log_two_gt
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb_lt : Real.logb 2 (1 / lambdaStar) < (543836039 / 1000000000 : ℝ) / (6931471805 / 10000000000 : ℝ) := by
    rw [Real.logb]
    calc Real.log (1 / lambdaStar) / Real.log 2
        < (543836039 / 1000000000 : ℝ) / Real.log 2 := div_lt_div_of_pos_right hlog_num hlog2_pos
      _ < (543836039 / 1000000000 : ℝ) / (6931471805 / 10000000000 : ℝ) :=
          div_lt_div_of_pos_left (by norm_num) (by norm_num) hlog2
  have hsq : 2 * Real.logb 2 (1 / lambdaStar) < ((2.5053376 : ℝ) / 2) ^ 2 := by
    linarith [hlogb_lt, (by norm_num : 2 * ((543836039 / 1000000000 : ℝ) / (6931471805 / 10000000000 : ℝ)) < ((2.5053376 : ℝ) / 2) ^ 2)]
  have hrt : Real.sqrt (2 * Real.logb 2 (1 / lambdaStar)) < (2.5053376 : ℝ) / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; exact hsq
  linarith

/-- Certified natural-log Behrend constant: `√(8 * log(1 / lambdaStar)) < 2.0858304`. -/
theorem signedTower_natLog_lt_20858304 :
    Real.sqrt (8 * Real.log (1 / lambdaStar)) < (2.0858304 : ℝ) := by
  have hlog_num := log_inv_lambdaStar_lt
  rw [Real.sqrt_lt' (by norm_num)]
  linarith

/-! ## Section 4. Headline End-to-End Theorems on Verbatim Mathlib Definitions -/

/-- **HEADLINE THEOREM 1 (Verbatim Mathlib `rothNumberNat`, `C₂ = 2.5053376`):**
There exists `N₀` such that for every `N ≥ N₀`,
`N * 2 ^ (-2.5053376 * √(log₂ N)) ≤ rothNumberNat N`. -/
theorem behrend_signed_tower_rothNumberNat :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (N : ℝ) * (2 : ℝ) ^ (-(2.5053376 : ℝ) * Real.sqrt (Real.logb 2 (N : ℝ))) ≤
        (rothNumberNat N : ℝ) := by
  obtain ⟨d, δ, f, _, _, hLB, hvol⟩ :=
    exists_signedTower_latticeBlock (r := lambdaStar) (by unfold lambdaStar; norm_num)
      (by unfold lambdaStar certRate; norm_num)
  have hr_pos : (0 : ℝ) < lambdaStar := by unfold lambdaStar; norm_num
  have hv_pos : (0 : ℝ) < lambdaStar ^ (d + 1) := pow_pos hr_pos (d + 1)
  have hC : 2 * Real.sqrt (2 / (Fintype.card (Fin (d + 1)) : ℝ) *
      Real.logb 2 (1 / lambdaStar ^ (d + 1))) < (2.5053376 : ℝ) := by
    have hlog_eq : Real.logb 2 (1 / lambdaStar ^ (d + 1)) =
        ((d + 1 : ℕ) : ℝ) * Real.logb 2 (1 / lambdaStar) := by
      rw [one_div, ← inv_pow, Real.logb_pow, ← one_div]
    rw [Fintype.card_fin, hlog_eq]
    have hd_ne : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hsimp : 2 / ((d + 1 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) * Real.logb 2 (1 / lambdaStar)) =
        2 * Real.logb 2 (1 / lambdaStar) := by field_simp [hd_ne]
    rw [hsimp]; exact signedTower_const_lt_25053376
  exact rothNumberNat_lower_bound_of_latticeBlock (pow_pos (by norm_num) d) hLB hv_pos hvol.le hC

/-- **HEADLINE THEOREM 2 (Verbatim Mathlib `Finset.Icc 1 N` + `ThreeAPFree (A : Set ℕ)`):**
There exists `N₀` such that for every `N ≥ N₀`, `{1, ..., N}` contains a `ThreeAPFree` subset `A`
of cardinality at least `N * 2 ^ (-2.5053376 * √(log₂ N))`. -/
theorem behrend_signed_tower_Icc_ThreeAPFree :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ ThreeAPFree (A : Set ℕ) ∧
        (N : ℝ) * (2 : ℝ) ^ (-(2.5053376 : ℝ) * Real.sqrt (Real.logb 2 (N : ℝ))) ≤ (A.card : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := behrend_signed_tower_rothNumberNat
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨A0, hA0sub, hA0card, hA0free⟩ := rothNumberNat_spec N
  obtain ⟨A, hAsub, hAfree, hAcard⟩ := shift_range_to_Icc hA0sub ((threeAPFreeFin_iff_mathlib A0).mpr hA0free)
  refine ⟨A, hAsub, hAfree, ?_⟩
  rw [hAcard, hA0card]; exact hN₀ N hN

/-- **HEADLINE THEOREM 3 (Natural-Log Form on Verbatim `rothNumberNat`, `Cₑ = 2.0858304`):**
There exists `N₀` such that for every `N ≥ N₀`,
`N * Real.exp (-2.0858304 * √(Real.log N)) ≤ rothNumberNat N`. -/
theorem behrend_signed_tower_natLog :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (N : ℝ) * Real.exp (-(2.0858304 : ℝ) * Real.sqrt (Real.log (N : ℝ))) ≤
        (rothNumberNat N : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := behrend_signed_tower_rothNumberNat
  have hlog2_lt : Real.log 2 < (693147181 / 1000000000 : ℝ) := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hsum : (2 : ℝ) < ∑ i ∈ Finset.range 15, (693147181 / 1000000000 : ℝ) ^ i / (i.factorial : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact lt_of_lt_of_le hsum (Real.sum_le_exp_of_nonneg (by norm_num) 15)
  have hC : (2.5053376 : ℝ) * Real.sqrt (Real.log 2) ≤ (2.0858304 : ℝ) := by
    have hrt : Real.sqrt (Real.log 2) < (2.0858304 : ℝ) / (2.5053376 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith [hlog2_lt, (by norm_num : (693147181 / 1000000000 : ℝ) < ((2.0858304 : ℝ) / (2.5053376 : ℝ)) ^ 2)]
    linarith [(lt_div_iff₀ (by norm_num : (0 : ℝ) < 2.5053376)).mp hrt]
  refine ⟨max N₀ 2, fun N hN => ?_⟩
  have h1 := hN₀ N (le_trans (le_max_left _ _) hN)
  have h2 := exp_natLog_le_rpow_two hC (le_trans (le_max_right _ _) hN)
  exact le_trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg N)) h1

/-- **HEADLINE THEOREM 4 (Asymptotic Family for Every `C > 2.5053376`):** -/
theorem behrend_signed_tower_asymptotic (C : ℝ) (hC : (2.5053376 : ℝ) < C) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (N : ℝ) * (2 : ℝ) ^ (-C * Real.sqrt (Real.logb 2 (N : ℝ))) ≤ (rothNumberNat N : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := behrend_signed_tower_rothNumberNat
  refine ⟨max N₀ 2, fun N hN => ?_⟩
  have h1 := hN₀ N (le_trans (le_max_left _ _) hN)
  have hsqrt : 0 ≤ Real.sqrt (Real.logb 2 (N : ℝ)) := Real.sqrt_nonneg _
  have hrpow : (2 : ℝ) ^ (-C * Real.sqrt (Real.logb 2 (N : ℝ))) ≤
      (2 : ℝ) ^ (-(2.5053376 : ℝ) * Real.sqrt (Real.logb 2 (N : ℝ))) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  exact le_trans (mul_le_mul_of_nonneg_left hrpow (Nat.cast_nonneg N)) h1

/-- **HEADLINE THEOREM 5 (Odd-Modulus World Record `(0.580517 * m)^n` in `(ZMod m)^n`):**
For every odd integer `m ≥ 3`, `(ZMod m)^n` contains a 3-AP-free subset of size at least
`(0.580517 * m)^n` for all sufficiently large `n` (surpassing Strijker's `0.58002 * m`). -/
theorem behrend_signed_tower_odd_modulus (m : ℕ) (hodd : Odd m) (hm3 : 3 ≤ m) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ A : Finset (Fin n → ZMod m), ThreeAPFreeZMod m n A ∧
        ((0.580517 : ℝ) * (m : ℝ)) ^ n ≤ (A.card : ℝ) := by
  obtain ⟨d, δ, f, _, _, hLB, hvol⟩ :=
    exists_signedTower_latticeBlock (r := (0.580517 : ℝ)) (by norm_num)
      (by unfold certRate; norm_num)
  exact zmod_odd_lower_bound_of_latticeBlock (Nat.succ_pos d) hLB (by norm_num) hvol m hodd hm3

/-- **HEADLINE THEOREM 6 (Strict Beats & Asymptotic Domination Over Prior Records):** -/
theorem beats_strijker_250735 : (2.5053376 : ℝ) < 2.50735 := by norm_num
theorem beats_zachl111_25053379476 : (2.5053376 : ℝ) < 2.5053379476 := by norm_num

theorem beats_strijker_250735_asymptotic :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (N : ℝ) * (2 : ℝ) ^ (-(2.50735 : ℝ) * Real.sqrt (Real.logb 2 (N : ℝ))) <
        (rothNumberNat N : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := behrend_signed_tower_rothNumberNat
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
  have hrpow : (2 : ℝ) ^ (-(2.50735 : ℝ) * Real.sqrt (Real.logb 2 (N : ℝ))) <
      (2 : ℝ) ^ (-(2.5053376 : ℝ) * Real.sqrt (Real.logb 2 (N : ℝ))) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by nlinarith)
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hrpow hNpos) h1

end SignedTowerBehrend
