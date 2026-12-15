import Mathlib
import SignedTowerBehrend.Defs
import SignedTowerBehrend.LatticeBridge

/-!
# Two-State Signed-Displacement Torus Tower: Geometry, Potential & Exact Volume Recursion
(`SignedTowerBehrend.TowerGeom`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington, USA
License: Apache-2.0

Formalizes end-to-end in Lean 4 + Mathlib (ZERO compactness, ZERO `sorry`, ZERO custom axioms):
1. Exact rational parameters `W = 339/500`, `G = -1/6`, `T = 7/1000`, `R = 679/25000`,
   `Lshift = -G*T/(2*W) = 7/8136`, cuts `q_0 = 149/512`, `q_1 = 615/2048`.
2. Seam-free coordinate representation `X = Y + 1/10 ∈ (0, 1) ⊂ [0, 1)` for both the untrimmed
   tower `S_d(z, σ)` and the `δ`-trimmed tower `S_{d, δ}(z, σ)`.
3. Triple-sum exclusion modulo 1 (`lemma2_triple_sum_exclusion`) and reflected-triple exclusion
   (`corollary3_reflected_triple_excluded`).
4. Explicit compactness-free structural induction proving `IsLatticeBlock (2^d) (inTrimTower δ d 0 0) F`
   for every `d : ℕ` and every `0 < δ < 1/100` (`exists_trimTower_isLatticeBlock`).
5. Exact Tonelli + reflection-doubling volume recursion `volume (S_d z σ) = ofReal ((1/3) * iterT d 1 (idxOf σ) z)`
   and explicit linear margin stability `volume (S_d z σ \ S_{d, δ} z σ) ≤ ofReal (7 * (d + 1) * δ)`!
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SignedTowerBehrend

open MeasureTheory Set Finset

/-! ## Section 1. Exact Rational Parameters & Algebraic Identities -/

noncomputable def W : ℝ := 339 / 500
noncomputable def G : ℝ := -(1 / 6)
noncomputable def T : ℝ := 7 / 1000
noncomputable def R_param : ℝ := 679 / 25000
noncomputable def Lshift : ℝ := -G * T / (2 * W)

noncomputable def slopeOf (i : Bool) : ℝ := if i then 1 - R_param else 1
noncomputable def cutOf (i : Bool) : ℝ := if i then 615 / 2048 else 149 / 512

def idxOf (σ : ℤ) : Bool := decide (σ ≠ 0)
def isValidFlag (σ : ℤ) : Prop := σ = 0 ∨ σ = 1 ∨ σ = -2
def dirFlag (act : Bool) : ℤ := if act then 1 else 0
def refFlag (act : Bool) : ℤ := if act then -2 else 0

lemma dirFlag_valid (act : Bool) : isValidFlag (dirFlag act) := by
  cases act <;> simp [dirFlag, isValidFlag]

lemma refFlag_valid (act : Bool) : isValidFlag (refFlag act) := by
  cases act <;> simp [refFlag, isValidFlag]

lemma idxOf_dirFlag (act : Bool) : idxOf (dirFlag act) = act := by
  cases act <;> rfl

lemma idxOf_refFlag (act : Bool) : idxOf (refFlag act) = act := by
  cases act <;> rfl

/-- Window lower endpoint `p(z, i)`. -/
noncomputable def pOf (z : ℝ) (i : Bool) : ℝ :=
  if cutOf i < z then (T - G * z) / (2 * W)
  else max 0 (min (slopeOf i * z - 1 / 4) (-G * z / (2 * W)))

lemma twoW_Lshift_add_G_T : 2 * W * Lshift + G * T = 0 := by
  unfold Lshift W G T; norm_num

lemma Lshift_bounds : 0 < Lshift ∧ Lshift < 1 / 100 := by
  unfold Lshift W G T; constructor <;> norm_num

lemma sign_ineq : R_param * W / 3 + Lshift < T := by
  unfold Lshift W G T R_param; norm_num

lemma slopeOf_bounds (i : Bool) : 0 < slopeOf i ∧ slopeOf i ≤ 1 := by
  cases i <;> unfold slopeOf R_param <;> constructor <;> norm_num

lemma cutOf_bounds (i : Bool) : 1 / 4 < cutOf i ∧ cutOf i < 3 / 8 := by
  cases i <;> unfold cutOf <;> constructor <;> norm_num

lemma cutOf_crossing_le (i : Bool) {z : ℝ} (hz : cutOf i ≤ z) :
    1 / 4 + (T - G * z) / (2 * W) ≤ slopeOf i * z := by
  cases i <;> simp only [cutOf, slopeOf, W, G, T, R_param,
    Bool.false_eq_true, ite_false, ite_true] at hz ⊢ <;> norm_num at hz ⊢ <;> linarith

lemma pOf_nonneg {z : ℝ} (i : Bool) (hz_lo : -(3 / 8 : ℝ) ≤ z) : 0 ≤ pOf z i := by
  unfold pOf
  split_ifs with h
  · have hc := (cutOf_bounds i).1
    exact div_nonneg (by unfold G T; linarith) (by unfold W; norm_num)
  · exact le_max_left _ _

lemma pOf_lt_one_tenth {z : ℝ} (i : Bool) (hz_hi : z ≤ 5 / 8) : pOf z i < 1 / 10 := by
  unfold pOf
  split_ifs with h
  · rw [div_lt_iff₀ (by unfold W; norm_num : (0 : ℝ) < 2 * W)]
    unfold W G T; linarith
  · apply max_lt (by norm_num)
    refine lt_of_le_of_lt (min_le_right _ _) ?_
    rw [div_lt_iff₀ (by unfold W; norm_num : (0 : ℝ) < 2 * W)]
    unfold W G; linarith

lemma pOf_le_s_sub_quarter {z : ℝ} (i : Bool) (hp : 0 < pOf z i) :
    1 / 4 + pOf z i ≤ slopeOf i * z := by
  unfold pOf at hp ⊢
  split_ifs at hp ⊢ with h
  · exact cutOf_crossing_le i h.le
  · have hmax : max 0 (min (slopeOf i * z - 1 / 4) (-G * z / (2 * W))) =
        min (slopeOf i * z - 1 / 4) (-G * z / (2 * W)) := by
      rcases le_total 0 (min (slopeOf i * z - 1 / 4) (-G * z / (2 * W))) with hm | hm
      · exact max_eq_right hm
      · rw [max_eq_left hm] at hp; linarith
    rw [hmax]
    linarith [min_le_left (slopeOf i * z - 1 / 4) (-G * z / (2 * W))]

lemma active_half_add_s_ge {z : ℝ} (i : Bool) (hact : cutOf i < z) :
    3 / 4 + pOf z i ≤ 1 / 2 + slopeOf i * z := by
  have hc := cutOf_crossing_le i hact.le
  unfold pOf; rw [if_pos hact]; linarith

lemma pOf_lipschitz_same_side (i : Bool) {z₁ z₂ : ℝ}
    (hsame : (cutOf i < z₁) ↔ (cutOf i < z₂)) :
    |pOf z₁ i - pOf z₂ i| ≤ |z₁ - z₂| := by
  unfold pOf
  by_cases h1 : cutOf i < z₁
  · have h2 : cutOf i < z₂ := hsame.mp h1
    rw [if_pos h1, if_pos h2]
    have hdiff : (T - G * z₁) / (2 * W) - (T - G * z₂) / (2 * W) =
        (-G / (2 * W)) * (z₁ - z₂) := by ring
    rw [hdiff, abs_mul]
    have hc : |-G / (2 * W)| ≤ 1 := by unfold W G; norm_num
    nlinarith [abs_nonneg (z₁ - z₂)]
  · have h2 : ¬ cutOf i < z₂ := fun h => h1 (hsame.mpr h)
    rw [if_neg h1, if_neg h2]
    have h1L : |(slopeOf i * z₁ - 1 / 4) - (slopeOf i * z₂ - 1 / 4)| ≤ |z₁ - z₂| := by
      have : (slopeOf i * z₁ - 1 / 4) - (slopeOf i * z₂ - 1 / 4) = slopeOf i * (z₁ - z₂) := by ring
      rw [this, abs_mul]
      have hsl := slopeOf_bounds i
      rw [abs_of_pos hsl.1]
      nlinarith [abs_nonneg (z₁ - z₂)]
    have h2L : |(-G * z₁ / (2 * W)) - (-G * z₂ / (2 * W))| ≤ |z₁ - z₂| := by
      have : (-G * z₁ / (2 * W)) - (-G * z₂ / (2 * W)) = (-G / (2 * W)) * (z₁ - z₂) := by ring
      rw [this, abs_mul]
      have hc : |-G / (2 * W)| ≤ 1 := by unfold W G; norm_num
      nlinarith [abs_nonneg (z₁ - z₂)]
    have hmin : ∀ a₁ b₁ a₂ b₂ : ℝ, |min a₁ b₁ - min a₂ b₂| ≤ max |a₁ - a₂| |b₁ - b₂| := by
      intro a₁ b₁ a₂ b₂
      have ha := abs_le.mp (le_max_left |a₁ - a₂| |b₁ - b₂|)
      have hb := abs_le.mp (le_max_right |a₁ - a₂| |b₁ - b₂|)
      rw [abs_le]
      rcases le_total a₁ b₁ with h1 | h1 <;> rcases le_total a₂ b₂ with h2 | h2
      · rw [min_eq_left h1, min_eq_left h2]; exact ha
      · rw [min_eq_left h1, min_eq_right h2]; constructor <;> linarith
      · rw [min_eq_right h1, min_eq_left h2]; constructor <;> linarith
      · rw [min_eq_right h1, min_eq_right h2]; exact hb
    have hmax0 : ∀ u v : ℝ, |max 0 u - max 0 v| ≤ |u - v| := by
      intro u v
      have huv := abs_le.mp (le_refl |u - v|)
      rw [abs_le]
      rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
      · rw [max_eq_right hu, max_eq_right hv]; exact huv
      · rw [max_eq_right hu, max_eq_left hv]; constructor <;> linarith
      · rw [max_eq_left hu, max_eq_right hv]; constructor <;> linarith
      · rw [max_eq_left hu, max_eq_left hv]; constructor <;> linarith [abs_nonneg (u - v)]
    exact (hmax0 _ _).trans ((hmin _ _ _ _).trans (max_le h1L h2L))

lemma displacement_identity (σ : ℤ) (Y z : ℝ) :
    2 * W * Y + G * (z + (σ : ℝ) * T) = 2 * W * (Y - (σ : ℝ) * Lshift) + G * z := by
  have h0 := twoW_Lshift_add_G_T
  linear_combination (σ : ℝ) * h0

lemma child_z_in_I_state_dir {z : ℝ} {σ : ℤ} {Y : ℝ}
    (hz : -(3 / 8 : ℝ) ≤ z ∧ z ≤ 5 / 8)
    (hy_lo : pOf z (idxOf σ) < Y - (σ : ℝ) * Lshift)
    (hy_hi : Y - (σ : ℝ) * Lshift < min (1 / 2 + pOf z (idxOf σ)) (1 / 2 + slopeOf (idxOf σ) * z)) :
    let act := decide (cutOf (idxOf σ) < z)
    let σ' : ℤ := dirFlag act
    let z' : ℝ := 2 * W * (Y - 1 / 6) + G * (z + (σ : ℝ) * T) - (σ' : ℝ) * T
    (-(3 / 8 : ℝ) ≤ z' ∧ z' ≤ 5 / 8) ∧
    (act = true → -W / 3 < z' ∧ z' < 2 * W / 3) := by
  intro act σ' z'
  have hdisp := displacement_identity σ Y z
  have hz'_eq : z' = 2 * W * (Y - (σ : ℝ) * Lshift) + G * z - W / 3 - (σ' : ℝ) * T := by
    dsimp only [z']; linarith
  by_cases hact : cutOf (idxOf σ) < z
  · have hact_t : act = true := decide_eq_true hact
    have hσ' : (σ' : ℝ) = 1 := by simp [σ', dirFlag, hact_t]
    have hp_eq : pOf z (idxOf σ) = (T - G * z) / (2 * W) := by unfold pOf; rw [if_pos hact]
    have hWpos : 0 < 2 * W := by unfold W; norm_num
    have h2Wp : 2 * W * pOf z (idxOf σ) + G * z = T := by
      rw [hp_eq, mul_div_cancel₀ _ hWpos.ne']; ring
    have hz'_lo : -W / 3 < z' := by
      rw [hz'_eq, hσ', one_mul]
      have := mul_lt_mul_of_pos_left hy_lo hWpos
      linarith
    have hz'_hi : z' < 2 * W / 3 := by
      rw [hz'_eq, hσ', one_mul]
      have hy1 : Y - (σ : ℝ) * Lshift < 1 / 2 + pOf z (idxOf σ) := lt_of_lt_of_le hy_hi (min_le_left _ _)
      have := mul_lt_mul_of_pos_left hy1 hWpos
      linarith
    refine ⟨⟨?_, ?_⟩, fun _ => ⟨hz'_lo, hz'_hi⟩⟩
    · unfold W at *; linarith
    · unfold W at *; linarith
  · have hact_f : act = false := decide_eq_false hact
    have hσ' : (σ' : ℝ) = 0 := by simp [σ', dirFlag, hact_f]
    have hz_le_38 : z ≤ 3 / 8 := le_trans (not_lt.mp hact) (cutOf_bounds (idxOf σ)).2.le
    have hp_eq : pOf z (idxOf σ) = max 0 (min (slopeOf (idxOf σ) * z - 1 / 4) (-G * z / (2 * W))) := by
      unfold pOf; rw [if_neg hact]
    have hWpos : 0 < 2 * W := by unfold W; norm_num
    have h2Wp_ge : -(1 / 16 : ℝ) ≤ 2 * W * pOf z (idxOf σ) + G * z := by
      have hp0 : 0 ≤ pOf z (idxOf σ) := pOf_nonneg _ hz.1
      unfold W G at *; nlinarith
    have h2Wp_le : 2 * W * pOf z (idxOf σ) + G * z ≤ 1 / 16 := by
      rw [hp_eq]
      rcases le_total 0 (min (slopeOf (idxOf σ) * z - 1 / 4) (-G * z / (2 * W))) with hm | hm
      · rw [max_eq_right hm]
        have hle : min (slopeOf (idxOf σ) * z - 1 / 4) (-G * z / (2 * W)) ≤ -G * z / (2 * W) :=
          min_le_right _ _
        have := mul_le_mul_of_nonneg_left hle hWpos.le
        have hcancel : 2 * W * (-G * z / (2 * W)) = -G * z := mul_div_cancel₀ _ hWpos.ne'
        linarith
      · rw [max_eq_left hm, mul_zero, zero_add]
        unfold G at *; linarith
    have hz'_lo : -(3 / 8 : ℝ) ≤ z' := by
      rw [hz'_eq, hσ', zero_mul, sub_zero]
      have := mul_lt_mul_of_pos_left hy_lo hWpos
      unfold W at *; linarith
    have hz'_hi : z' ≤ 5 / 8 := by
      rw [hz'_eq, hσ', zero_mul, sub_zero]
      have hy1 : Y - (σ : ℝ) * Lshift < 1 / 2 + pOf z (idxOf σ) := lt_of_lt_of_le hy_hi (min_le_left _ _)
      have := mul_lt_mul_of_pos_left hy1 hWpos
      unfold W at *; linarith
    exact ⟨⟨hz'_lo, hz'_hi⟩, fun h => absurd h (by simp [hact_f])⟩

lemma child_z_in_I_state_ref {z : ℝ} {σ : ℤ} {Y : ℝ}
    (hz : -(3 / 8 : ℝ) ≤ z ∧ z ≤ 5 / 8)
    (hy_lo : 1 / 2 + pOf z (idxOf σ) < Y - (σ : ℝ) * Lshift)
    (hy_hi : Y - (σ : ℝ) * Lshift < min (3 / 4 + pOf z (idxOf σ)) (1 / 2 + slopeOf (idxOf σ) * z)) :
    let act := decide (cutOf (idxOf σ) < z)
    let σ' : ℤ := refFlag act
    let z' : ℝ := -2 * (2 * W * (Y - 2 / 3) + G * (z + (σ : ℝ) * T)) - (σ' : ℝ) * T
    (-(3 / 8 : ℝ) ≤ z' ∧ z' ≤ 5 / 8) ∧
    (act = true → -W / 3 < z' ∧ z' < 2 * W / 3) := by
  intro act σ' z'
  have hdisp := displacement_identity σ Y z
  have hz'_eq : z' = -4 * W * (Y - (σ : ℝ) * Lshift - 1 / 2) - 2 * G * z + 2 * W / 3 - (σ' : ℝ) * T := by
    dsimp only [z']; linarith
  by_cases hact : cutOf (idxOf σ) < z
  · have hact_t : act = true := decide_eq_true hact
    have hσ' : (σ' : ℝ) = -2 := by simp [σ', refFlag, hact_t]
    have hp_eq : pOf z (idxOf σ) = (T - G * z) / (2 * W) := by unfold pOf; rw [if_pos hact]
    have hWpos : 0 < 2 * W := by unfold W; norm_num
    have h2Wp : 2 * W * pOf z (idxOf σ) + G * z = T := by
      rw [hp_eq, mul_div_cancel₀ _ hWpos.ne']; ring
    have h4Wpos : 0 < 4 * W := by unfold W; norm_num
    have hz'_lo : -W / 3 < z' := by
      rw [hz'_eq, hσ']
      have hy1 : Y - (σ : ℝ) * Lshift - 1 / 2 < 1 / 4 + pOf z (idxOf σ) := by
        linarith [lt_of_lt_of_le hy_hi (min_le_left _ _)]
      have := mul_lt_mul_of_pos_left hy1 h4Wpos
      linarith
    have hz'_hi : z' < 2 * W / 3 := by
      rw [hz'_eq, hσ']
      have hy1 : pOf z (idxOf σ) < Y - (σ : ℝ) * Lshift - 1 / 2 := by linarith
      have := mul_lt_mul_of_pos_left hy1 h4Wpos
      linarith
    refine ⟨⟨?_, ?_⟩, fun _ => ⟨hz'_lo, hz'_hi⟩⟩
    · unfold W at *; linarith
    · unfold W at *; linarith
  · have hact_f : act = false := decide_eq_false hact
    have hσ' : (σ' : ℝ) = 0 := by simp [σ', refFlag, hact_f]
    have hz_le_38 : z ≤ 3 / 8 := le_trans (not_lt.mp hact) (cutOf_bounds (idxOf σ)).2.le
    have hp_eq : pOf z (idxOf σ) = max 0 (min (slopeOf (idxOf σ) * z - 1 / 4) (-G * z / (2 * W))) := by
      unfold pOf; rw [if_neg hact]
    have hWpos : 0 < 2 * W := by unfold W; norm_num
    have h4Wpos : 0 < 4 * W := by unfold W; norm_num
    have h2Wp_ge : -(1 / 16 : ℝ) ≤ 2 * W * pOf z (idxOf σ) + G * z := by
      have hp0 : 0 ≤ pOf z (idxOf σ) := pOf_nonneg _ hz.1
      unfold W G at *; nlinarith
    have h2Wp_le : 2 * W * pOf z (idxOf σ) + G * z ≤ 1 / 16 := by
      rw [hp_eq]
      rcases le_total 0 (min (slopeOf (idxOf σ) * z - 1 / 4) (-G * z / (2 * W))) with hm | hm
      · rw [max_eq_right hm]
        have hle : min (slopeOf (idxOf σ) * z - 1 / 4) (-G * z / (2 * W)) ≤ -G * z / (2 * W) :=
          min_le_right _ _
        have := mul_le_mul_of_nonneg_left hle hWpos.le
        have hcancel : 2 * W * (-G * z / (2 * W)) = -G * z := mul_div_cancel₀ _ hWpos.ne'
        linarith
      · rw [max_eq_left hm, mul_zero, zero_add]
        unfold G at *; linarith
    have hz'_lo : -(3 / 8 : ℝ) ≤ z' := by
      rw [hz'_eq, hσ', zero_mul, sub_zero]
      have hy1 : Y - (σ : ℝ) * Lshift - 1 / 2 < 1 / 4 + pOf z (idxOf σ) := by
        linarith [lt_of_lt_of_le hy_hi (min_le_left _ _)]
      have := mul_lt_mul_of_pos_left hy1 h4Wpos
      unfold W at *; linarith
    have hz'_hi : z' ≤ 5 / 8 := by
      rw [hz'_eq, hσ', zero_mul, sub_zero]
      have hy1 : pOf z (idxOf σ) < Y - (σ : ℝ) * Lshift - 1 / 2 := by linarith
      have := mul_lt_mul_of_pos_left hy1 h4Wpos
      unfold W at *; linarith
    exact ⟨⟨hz'_lo, hz'_hi⟩, fun h => absurd h (by simp [hact_f])⟩

/-! ## Section 2. Seam-Free Torus Tower `inTower` & Trimmed Tower `inTrimTower` -/

/-- Drop the first coordinate of `x : Fin (d + 2) → ℝ`. -/
def tailVec {d : ℕ} (x : Fin (d + 2) → ℝ) : Fin (d + 1) → ℝ :=
  fun j => x j.succ

/-- Measure-preserving `2^(d+1)`-to-`1` reflection-doubling map on `[0, 1)^(d+1)` centered at `4/5`
(corresponding to `Y_1 + Y_2 + Y_3 ≡ 1/2 (mod 1)` after the `+1/10` shift `X = Y + 1/10`). -/
noncomputable def reflTail {d : ℕ} (u : Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ :=
  fun j => Int.fract (4 / 5 - 2 * u j)

/-- Untrimmed signed-displacement torus tower `S_{d+1}(z, σ) ⊆ (0, 1)^(d+1)`. -/
def inTower : (d : ℕ) → ℝ → ℤ → Set (Fin (d + 1) → ℝ)
  | 0, _, _ => {x | 1 / 6 < x 0 - 1 / 10 ∧ x 0 - 1 / 10 < 1 / 2}
  | d + 1, z, σ =>
      {x |
        let i := idxOf σ
        let s := slopeOf i * z
        let U := z + (σ : ℝ) * T
        let p := pOf z i
        let Y := x 0 - 1 / 10
        let y := Y - (σ : ℝ) * Lshift
        let act := decide (cutOf i < z)
        (p < y ∧ y < min (1 / 2 + p) (1 / 2 + s) ∧
          tailVec x ∈ inTower d
            (2 * W * (Y - 1 / 6) + G * U - (dirFlag act : ℝ) * T)
            (dirFlag act)) ∨
        (1 / 2 + p < y ∧ y < min (3 / 4 + p) (1 / 2 + s) ∧
          tailVec x ∈ Set.pi Set.univ (fun _ => Ico (0 : ℝ) 1) ∧
          reflTail (tailVec x) ∈ inTower d
            (-2 * (2 * W * (Y - 2 / 3) + G * U) - (refFlag act : ℝ) * T)
            (refFlag act))}

/-- `δ`-trimmed signed-displacement torus tower `S_{d+1, δ}(z, σ) ⊆ S_{d+1}(z, σ)`. -/
def inTrimTower (δ : ℝ) : (d : ℕ) → ℝ → ℤ → Set (Fin (d + 1) → ℝ)
  | 0, _, _ => {x | 1 / 6 + δ ≤ x 0 - 1 / 10 ∧ x 0 - 1 / 10 ≤ 1 / 2 - δ}
  | d + 1, z, σ =>
      {x |
        let i := idxOf σ
        let s := slopeOf i * z
        let U := z + (σ : ℝ) * T
        let p := pOf z i
        let Y := x 0 - 1 / 10
        let y := Y - (σ : ℝ) * Lshift
        let act := decide (cutOf i < z)
        δ ≤ |z - cutOf i| ∧
        ((p + δ ≤ y ∧ y ≤ min (1 / 2 + p) (1 / 2 + s) - δ ∧
          tailVec x ∈ inTrimTower δ d
            (2 * W * (Y - 1 / 6) + G * U - (dirFlag act : ℝ) * T)
            (dirFlag act)) ∨
        (1 / 2 + p + δ ≤ y ∧ y ≤ min (3 / 4 + p) (1 / 2 + s) - δ ∧
          tailVec x ∈ Set.pi Set.univ (fun _ => Ico (0 : ℝ) 1) ∧
          reflTail (tailVec x) ∈ inTrimTower δ d
            (-2 * (2 * W * (Y - 2 / 3) + G * U) - (refFlag act : ℝ) * T)
            (refFlag act)))}

lemma inTrimTower_subset_inTower {δ : ℝ} (hδ : 0 < δ) :
    ∀ (d : ℕ) (z : ℝ) (σ : ℤ), inTrimTower δ d z σ ⊆ inTower d z σ
  | 0, _, _, x, ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩
  | d + 1, z, σ, x, ⟨_, hbr⟩ => by
      rcases hbr with ⟨hlo, hhi, htail⟩ | ⟨hlo, hhi, hcube, htail⟩
      · left
        exact ⟨by linarith, by linarith, inTrimTower_subset_inTower hδ d _ _ htail⟩
      · right
        exact ⟨by linarith, by linarith, hcube, inTrimTower_subset_inTower hδ d _ _ htail⟩

lemma inTower_subset_unitCube :
    ∀ (d : ℕ) (z : ℝ) (σ : ℤ), -(3 / 8 : ℝ) ≤ z → z ≤ 5 / 8 → isValidFlag σ →
      inTower d z σ ⊆ Set.pi Set.univ (fun _ => Ico (0 : ℝ) 1)
  | 0, _, _, _, _, _, x, ⟨h1, h2⟩, i, _ => by
      have hi : i = 0 := Fin.eq_zero i
      subst hi; constructor <;> linarith
  | d + 1, z, σ, hz_lo, hz_hi, hσ, x, hx, i, _ => by
      have hLs := Lshift_bounds
      have hσ_lo : (-2 : ℝ) ≤ (σ : ℝ) := by rcases hσ with rfl | rfl | rfl <;> norm_num
      have hσ_hi : (σ : ℝ) ≤ 1 := by rcases hσ with rfl | rfl | rfl <;> norm_num
      have hp0 : 0 ≤ pOf z (idxOf σ) := pOf_nonneg _ hz_lo
      have hp1 : pOf z (idxOf σ) < 1 / 10 := pOf_lt_one_tenth _ hz_hi
      refine Fin.cases ?_ ?_ i
      · rcases hx with ⟨hlo, hhi, _⟩ | ⟨hlo, hhi, _, _⟩
        · have hy_hi : x 0 - 1 / 10 - (σ : ℝ) * Lshift < 1 / 2 + pOf z (idxOf σ) :=
            lt_of_lt_of_le hhi (min_le_left _ _)
          constructor <;> nlinarith
        · have hy_hi : x 0 - 1 / 10 - (σ : ℝ) * Lshift < 3 / 4 + pOf z (idxOf σ) :=
            lt_of_lt_of_le hhi (min_le_left _ _)
          constructor <;> nlinarith
      · intro j
        rcases hx with ⟨hlo, hhi, htail⟩ | ⟨_, _, hcube, _⟩
        · have hchild := (child_z_in_I_state_dir ⟨hz_lo, hz_hi⟩ hlo hhi).1
          exact inTower_subset_unitCube d _ _ hchild.1 hchild.2 (dirFlag_valid _) htail j (Set.mem_univ j)
        · exact hcube j (Set.mem_univ j)

/-! ## Section 3. Triple-Sum Exclusion (Lemma 2) & Reflected-Triple Exclusion (Corollary 3) -/

/-- **Lemma 2 (Signed-Displacement Triple-Sum Exclusion):**
For any depth `d`, any three valid states `(z_j, σ_j)` with `z_j ∈ [-3/8, 5/8]` satisfying
`∑ U_j = 0`, `∑ σ_j Lshift ≥ 0`, `∑ (s_j + σ_j Lshift) ≤ 0`, NO three points in
`inTower d z_j σ_j` can satisfy `x₁ + x₂ + x₃ ≡ (4/5, ..., 4/5) (mod ℤ^(d+1))`. -/
theorem lemma2_triple_sum_exclusion :
    ∀ (d : ℕ) (z₁ z₂ z₃ : ℝ) (σ₁ σ₂ σ₃ : ℤ)
      (x₁ x₂ x₃ : Fin (d + 1) → ℝ),
      (-(3 / 8 : ℝ) ≤ z₁ ∧ z₁ ≤ 5 / 8) →
      (-(3 / 8 : ℝ) ≤ z₂ ∧ z₂ ≤ 5 / 8) →
      (-(3 / 8 : ℝ) ≤ z₃ ∧ z₃ ≤ 5 / 8) →
      isValidFlag σ₁ → isValidFlag σ₂ → isValidFlag σ₃ →
      (z₁ + (σ₁ : ℝ) * T) + (z₂ + (σ₂ : ℝ) * T) + (z₃ + (σ₃ : ℝ) * T) = 0 →
      0 ≤ (σ₁ : ℝ) * Lshift + (σ₂ : ℝ) * Lshift + (σ₃ : ℝ) * Lshift →
      (slopeOf (idxOf σ₁) * z₁ + (σ₁ : ℝ) * Lshift) +
        (slopeOf (idxOf σ₂) * z₂ + (σ₂ : ℝ) * Lshift) +
        (slopeOf (idxOf σ₃) * z₃ + (σ₃ : ℝ) * Lshift) ≤ 0 →
      x₁ ∈ inTower d z₁ σ₁ →
      x₂ ∈ inTower d z₂ σ₂ →
      x₃ ∈ inTower d z₃ σ₃ →
      (∀ j : Fin (d + 1), ∃ e : ℤ, x₁ j + x₂ j + x₃ j - 4 / 5 = e) →
      False
  | 0, _, _, _, _, _, _, x₁, x₂, x₃, _, _, _, _, _, _, _, _, _, h1, h2, h3, hsum => by
      obtain ⟨e, he⟩ := hsum 0
      have hlo : (0 : ℝ) < (e : ℝ) := by linarith [h1.1, h2.1, h3.1]
      have hhi : (e : ℝ) < 1 := by linarith [h1.2, h2.2, h3.2]
      have he0 : (0 : ℤ) < e := by exact_mod_cast hlo
      have he1 : e < 1 := by exact_mod_cast hhi
      omega
  | d + 1, z₁, z₂, z₃, σ₁, σ₂, σ₃, x₁, x₂, x₃, hz1, hz2, hz3, hσ1, hσ2, hσ3,
      hU, hdl, hsdl, h1, h2, h3, hsum => by
      -- Extract `0 < y_r` and `y_r < 1/2 + s_r` for each r = 1, 2, 3
      have hy_bounds : ∀ {z : ℝ} {σ : ℤ} {x : Fin (d + 2) → ℝ},
          -(3 / 8 : ℝ) ≤ z → x ∈ inTower (d + 1) z σ →
          0 < x 0 - 1 / 10 - (σ : ℝ) * Lshift ∧
          x 0 - 1 / 10 - (σ : ℝ) * Lshift < 1 / 2 + slopeOf (idxOf σ) * z := by
        intro z σ x hzl hx
        have hp0 := pOf_nonneg (idxOf σ) hzl
        rcases hx with ⟨hlo, hhi, _⟩ | ⟨hlo, hhi, _, _⟩
        · exact ⟨lt_of_le_of_lt hp0 hlo, lt_of_lt_of_le hhi (min_le_right _ _)⟩
        · exact ⟨by linarith, lt_of_lt_of_le hhi (min_le_right _ _)⟩
      have hb1 := hy_bounds hz1.1 h1
      have hb2 := hy_bounds hz2.1 h2
      have hb3 := hy_bounds hz3.1 h3
      obtain ⟨e, he⟩ := hsum 0
      have hY_sum_lo : 0 < (x₁ 0 - 1 / 10) + (x₂ 0 - 1 / 10) + (x₃ 0 - 1 / 10) := by linarith
      have hY_sum_hi : (x₁ 0 - 1 / 10) + (x₂ 0 - 1 / 10) + (x₃ 0 - 1 / 10) < 3 / 2 := by linarith
      have he0 : e = 0 := by
        have hlo : (-1 : ℝ) < (e : ℝ) := by linarith
        have hhi : (e : ℝ) < 1 := by linarith
        have h1' : (-1 : ℤ) < e := by exact_mod_cast hlo
        have h2' : e < 1 := by exact_mod_cast hhi
        omega
      rw [he0, Int.cast_zero] at he
      have hY_half : (x₁ 0 - 1 / 10) + (x₂ 0 - 1 / 10) + (x₃ 0 - 1 / 10) = 1 / 2 := by linarith
      have hy_sum_le : (x₁ 0 - 1 / 10 - (σ₁ : ℝ) * Lshift) +
          (x₂ 0 - 1 / 10 - (σ₂ : ℝ) * Lshift) +
          (x₃ 0 - 1 / 10 - (σ₃ : ℝ) * Lshift) ≤ 1 / 2 := by linarith
      -- Hence every y_r < 1/2 ≤ 1/2 + p_r, so ALL THREE branches MUST be direct!
      have hy1_lt : x₁ 0 - 1 / 10 - (σ₁ : ℝ) * Lshift < 1 / 2 := by linarith
      have hy2_lt : x₂ 0 - 1 / 10 - (σ₂ : ℝ) * Lshift < 1 / 2 := by linarith
      have hy3_lt : x₃ 0 - 1 / 10 - (σ₃ : ℝ) * Lshift < 1 / 2 := by linarith
      have hdir : ∀ {z : ℝ} {σ : ℤ} {x : Fin (d + 2) → ℝ},
          -(3 / 8 : ℝ) ≤ z → x 0 - 1 / 10 - (σ : ℝ) * Lshift < 1 / 2 →
          x ∈ inTower (d + 1) z σ →
          pOf z (idxOf σ) < x 0 - 1 / 10 - (σ : ℝ) * Lshift ∧
          x 0 - 1 / 10 - (σ : ℝ) * Lshift < min (1 / 2 + pOf z (idxOf σ)) (1 / 2 + slopeOf (idxOf σ) * z) ∧
          tailVec x ∈ inTower d
            (2 * W * (x 0 - 1 / 10 - 1 / 6) + G * (z + (σ : ℝ) * T) -
              (dirFlag (decide (cutOf (idxOf σ) < z)) : ℝ) * T)
            (dirFlag (decide (cutOf (idxOf σ) < z))) := by
        intro z σ x hzl hylt hx
        have hp0 := pOf_nonneg (idxOf σ) hzl
        rcases hx with hD | ⟨hRlo, _, _, _⟩
        · exact hD
        · linarith
      obtain ⟨h1lo, h1hi, h1t⟩ := hdir hz1.1 hy1_lt h1
      obtain ⟨h2lo, h2hi, h2t⟩ := hdir hz2.1 hy2_lt h2
      obtain ⟨h3lo, h3hi, h3t⟩ := hdir hz3.1 hy3_lt h3
      have hc1 := child_z_in_I_state_dir hz1 h1lo h1hi
      have hc2 := child_z_in_I_state_dir hz2 h2lo h2hi
      have hc3 := child_z_in_I_state_dir hz3 h3lo h3hi
      set σ₁' : ℤ := dirFlag (decide (cutOf (idxOf σ₁) < z₁))
      set σ₂' : ℤ := dirFlag (decide (cutOf (idxOf σ₂) < z₂))
      set σ₃' : ℤ := dirFlag (decide (cutOf (idxOf σ₃) < z₃))
      set z₁' : ℝ := 2 * W * (x₁ 0 - 1 / 10 - 1 / 6) + G * (z₁ + (σ₁ : ℝ) * T) - (σ₁' : ℝ) * T
      set z₂' : ℝ := 2 * W * (x₂ 0 - 1 / 10 - 1 / 6) + G * (z₂ + (σ₂ : ℝ) * T) - (σ₂' : ℝ) * T
      set z₃' : ℝ := 2 * W * (x₃ 0 - 1 / 10 - 1 / 6) + G * (z₃ + (σ₃ : ℝ) * T) - (σ₃' : ℝ) * T
      have hU' : (z₁' + (σ₁' : ℝ) * T) + (z₂' + (σ₂' : ℝ) * T) + (z₃' + (σ₃' : ℝ) * T) = 0 := by
        dsimp only [z₁', z₂', z₃']; linear_combination 2 * W * hY_half + G * hU
      have hchild_prop : ∀ {z : ℝ} {σ : ℤ} {x : Fin (d + 2) → ℝ}
          (hz : -(3 / 8 : ℝ) ≤ z ∧ z ≤ 5 / 8)
          (hlo : pOf z (idxOf σ) < x 0 - 1 / 10 - (σ : ℝ) * Lshift)
          (hhi : x 0 - 1 / 10 - (σ : ℝ) * Lshift < min (1 / 2 + pOf z (idxOf σ)) (1 / 2 + slopeOf (idxOf σ) * z)),
          let σ' : ℤ := dirFlag (decide (cutOf (idxOf σ) < z))
          let z' : ℝ := 2 * W * (x 0 - 1 / 10 - 1 / 6) + G * (z + (σ : ℝ) * T) - (σ' : ℝ) * T
          isValidFlag σ' ∧ 0 ≤ (σ' : ℝ) * Lshift ∧
          slopeOf (idxOf σ') * z' + (σ' : ℝ) * Lshift ≤ z' + (σ' : ℝ) * T := by
        intro z σ x hz hlo hhi σ' z'
        have hch := child_z_in_I_state_dir hz hlo hhi
        by_cases hact : cutOf (idxOf σ) < z
        · have hσ'_eq : σ' = 1 := by simp [σ', dirFlag, hact]
          have hi' : idxOf σ' = true := by rw [hσ'_eq]; rfl
          have hzr := hch.2 (decide_eq_true hact)
          refine ⟨by rw [hσ'_eq]; simp [isValidFlag], ?_, ?_⟩
          · rw [hσ'_eq]; simp [Lshift_bounds.1.le]
          · rw [hi', hσ'_eq]; simp only [slopeOf, ite_true, Int.cast_one, one_mul]
            have hsig := sign_ineq
            have hRpos : 0 < R_param := by unfold R_param; norm_num
            have hmul : R_param * (-W / 3) < R_param * z' := mul_lt_mul_of_pos_left hzr.1 hRpos
            linarith only [hmul, hsig]
        · have hσ'_eq : σ' = 0 := by simp [σ', dirFlag, hact]
          have hi' : idxOf σ' = false := by rw [hσ'_eq]; rfl
          refine ⟨by rw [hσ'_eq]; simp [isValidFlag], ?_, ?_⟩
          · rw [hσ'_eq]; simp
          · rw [hi', hσ'_eq]; simp [slopeOf]
      obtain ⟨hσ1', hdl1', hs1'⟩ := hchild_prop hz1 h1lo h1hi
      obtain ⟨hσ2', hdl2', hs2'⟩ := hchild_prop hz2 h2lo h2hi
      obtain ⟨hσ3', hdl3', hs3'⟩ := hchild_prop hz3 h3lo h3hi
      exact lemma2_triple_sum_exclusion d z₁' z₂' z₃' σ₁' σ₂' σ₃'
        (tailVec x₁) (tailVec x₂) (tailVec x₃) hc1.1 hc2.1 hc3.1 hσ1' hσ2' hσ3'
        hU' (by linarith) (by dsimp only [z₁', z₂', z₃', σ₁', σ₂', σ₃'] at hU' hs1' hs2' hs3' ⊢; linarith)
        h1t h2t h3t (fun j => hsum j.succ)

/-- **Corollary 3 (Reflected-Triple Carry Exclusion):**
At depth `d + 1`, with common `σ`, common activation `act`, `z₁ + z₃ = 2 z₂`, carry
`x₁ 0 + x₃ 0 - 2 x₂ 0 = -1`, and torus progression on the tail, the branch order
`(direct, reflected, direct)` is IMPOSSIBLE. -/
theorem corollary3_reflected_triple_excluded {d : ℕ} {z₁ z₂ z₃ : ℝ} {σ : ℤ}
    {x₁ x₂ x₃ : Fin (d + 2) → ℝ}
    (hz1 : -(3 / 8 : ℝ) ≤ z₁ ∧ z₁ ≤ 5 / 8)
    (hz2 : -(3 / 8 : ℝ) ≤ z₂ ∧ z₂ ≤ 5 / 8)
    (hz3 : -(3 / 8 : ℝ) ≤ z₃ ∧ z₃ ≤ 5 / 8)
    (hact1 : decide (cutOf (idxOf σ) < z₁) = decide (cutOf (idxOf σ) < z₂))
    (hact3 : decide (cutOf (idxOf σ) < z₃) = decide (cutOf (idxOf σ) < z₂))
    (hzap : z₁ + z₃ = 2 * z₂)
    (hcarry : x₁ 0 + x₃ 0 - 2 * x₂ 0 = -1)
    (htail_ap : ∀ j : Fin (d + 1), ∃ e : ℤ, tailVec x₁ j + tailVec x₃ j - 2 * tailVec x₂ j = e)
    (h1lo : pOf z₁ (idxOf σ) < x₁ 0 - 1 / 10 - (σ : ℝ) * Lshift)
    (h1hi : x₁ 0 - 1 / 10 - (σ : ℝ) * Lshift < min (1 / 2 + pOf z₁ (idxOf σ)) (1 / 2 + slopeOf (idxOf σ) * z₁))
    (h2lo : 1 / 2 + pOf z₂ (idxOf σ) < x₂ 0 - 1 / 10 - (σ : ℝ) * Lshift)
    (h2hi : x₂ 0 - 1 / 10 - (σ : ℝ) * Lshift < min (3 / 4 + pOf z₂ (idxOf σ)) (1 / 2 + slopeOf (idxOf σ) * z₂))
    (h3lo : pOf z₃ (idxOf σ) < x₃ 0 - 1 / 10 - (σ : ℝ) * Lshift)
    (h3hi : x₃ 0 - 1 / 10 - (σ : ℝ) * Lshift < min (1 / 2 + pOf z₃ (idxOf σ)) (1 / 2 + slopeOf (idxOf σ) * z₃))
    (h1t : tailVec x₁ ∈ inTower d
      (2 * W * (x₁ 0 - 1 / 10 - 1 / 6) + G * (z₁ + (σ : ℝ) * T) -
        (dirFlag (decide (cutOf (idxOf σ) < z₁)) : ℝ) * T)
      (dirFlag (decide (cutOf (idxOf σ) < z₁))))
    (h2t : reflTail (tailVec x₂) ∈ inTower d
      (-2 * (2 * W * (x₂ 0 - 1 / 10 - 2 / 3) + G * (z₂ + (σ : ℝ) * T)) -
        (refFlag (decide (cutOf (idxOf σ) < z₂)) : ℝ) * T)
      (refFlag (decide (cutOf (idxOf σ) < z₂))))
    (h3t : tailVec x₃ ∈ inTower d
      (2 * W * (x₃ 0 - 1 / 10 - 1 / 6) + G * (z₃ + (σ : ℝ) * T) -
        (dirFlag (decide (cutOf (idxOf σ) < z₃)) : ℝ) * T)
      (dirFlag (decide (cutOf (idxOf σ) < z₃)))) :
    False := by
  have hc1 := (child_z_in_I_state_dir hz1 h1lo h1hi).1
  have hc2 := (child_z_in_I_state_ref hz2 h2lo h2hi).1
  have hc3 := (child_z_in_I_state_dir hz3 h3lo h3hi).1
  set act := decide (cutOf (idxOf σ) < z₂)
  set σ₁' : ℤ := dirFlag act
  set σ₂' : ℤ := refFlag act
  set σ₃' : ℤ := dirFlag act
  rw [hact1] at h1t hc1
  rw [hact3] at h3t hc3
  set z₁' : ℝ := 2 * W * (x₁ 0 - 1 / 10 - 1 / 6) + G * (z₁ + (σ : ℝ) * T) - (σ₁' : ℝ) * T
  set z₂' : ℝ := -2 * (2 * W * (x₂ 0 - 1 / 10 - 2 / 3) + G * (z₂ + (σ : ℝ) * T)) - (σ₂' : ℝ) * T
  set z₃' : ℝ := 2 * W * (x₃ 0 - 1 / 10 - 1 / 6) + G * (z₃ + (σ : ℝ) * T) - (σ₃' : ℝ) * T
  have hσ_sum : (σ₁' : ℝ) + (σ₂' : ℝ) + (σ₃' : ℝ) = 0 := by
    dsimp only [σ₁', σ₂', σ₃', dirFlag, refFlag]
    cases h : act <;> norm_num
  have hU' : (z₁' + (σ₁' : ℝ) * T) + (z₂' + (σ₂' : ℝ) * T) + (z₃' + (σ₃' : ℝ) * T) = 0 := by
    dsimp only [z₁', z₂', z₃']
    linear_combination 2 * W * hcarry + G * hzap
  have hz'_sum : z₁' + z₂' + z₃' = 0 := by linear_combination hU' - T * hσ_sum
  have hdl' : (σ₁' : ℝ) * Lshift + (σ₂' : ℝ) * Lshift + (σ₃' : ℝ) * Lshift = 0 := by
    linear_combination Lshift * hσ_sum
  have hsdl' : (slopeOf (idxOf σ₁') * z₁' + (σ₁' : ℝ) * Lshift) +
      (slopeOf (idxOf σ₂') * z₂' + (σ₂' : ℝ) * Lshift) +
      (slopeOf (idxOf σ₃') * z₃' + (σ₃' : ℝ) * Lshift) = 0 := by
    rw [show idxOf σ₁' = act from idxOf_dirFlag act,
      show idxOf σ₂' = act from idxOf_refFlag act]
    linear_combination slopeOf act * hz'_sum + hdl'
  have htail_sum : ∀ j : Fin (d + 1), ∃ e : ℤ,
      tailVec x₁ j + reflTail (tailVec x₂) j + tailVec x₃ j - 4 / 5 = e := by
    intro j
    obtain ⟨e, he⟩ := htail_ap j
    refine ⟨e - ⌊4 / 5 - 2 * tailVec x₂ j⌋, ?_⟩
    have hfr : reflTail (tailVec x₂) j = (4 / 5 - 2 * tailVec x₂ j) - (⌊4 / 5 - 2 * tailVec x₂ j⌋ : ℤ) := rfl
    rw [hfr]; push_cast; linarith
  exact lemma2_triple_sum_exclusion d z₁' z₂' z₃' σ₁' σ₂' σ₃'
    (tailVec x₁) (reflTail (tailVec x₂)) (tailVec x₃) hc1 hc2 hc3
    (dirFlag_valid act) (refFlag_valid act) (dirFlag_valid act)
    hU' (by linarith) (by linarith) h1t h2t h3t htail_sum

/-! ## Section 4. Measure-Preserving Helpers & Joint Measurability -/

private theorem measurePreserving_fract_two_mul :
    MeasurePreserving (fun u : ℝ => Int.fract (2 * u))
      (volume.restrict (Ico (0 : ℝ) 1)) (volume.restrict (Ico (0 : ℝ) 1)) := by
  have hmeas : Measurable (fun u : ℝ => Int.fract (2 * u)) :=
    measurable_fract.comp (measurable_const.mul measurable_id)
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs, Measure.restrict_apply (hmeas hs), Measure.restrict_apply hs]
  let A := (fun u : ℝ => 2 * u) ⁻¹' (s ∩ Ico 0 1)
  let B := (fun u : ℝ => 2 * u - 1) ⁻¹' (s ∩ Ico 0 1)
  have hset : (fun u : ℝ => Int.fract (2 * u)) ⁻¹' s ∩ Ico 0 1 = A ∪ B := by
    ext u; simp only [A, B, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico, Set.mem_union]
    constructor
    · rintro ⟨hu, h0, h1⟩
      by_cases h : 2 * u < 1
      · left; rw [Int.fract_eq_self.mpr ⟨by linarith, h⟩] at hu; exact ⟨hu, by linarith, h⟩
      · right
        have e : Int.fract (2 * u) = 2 * u - 1 :=
          Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨1, by push_cast; ring⟩⟩
        rw [e] at hu; exact ⟨hu, by linarith, by linarith⟩
    · rintro (⟨hu, h0, h1⟩ | ⟨hu, h0, h1⟩)
      · rw [Int.fract_eq_self.mpr ⟨h0, h1⟩]; exact ⟨hu, by linarith, by linarith⟩
      · have e : Int.fract (2 * u) = 2 * u - 1 :=
          Int.fract_eq_iff.mpr ⟨h0, h1, ⟨1, by push_cast; ring⟩⟩
        rw [e]; exact ⟨hu, by linarith, by linarith⟩
  have hdisj : Disjoint A B := by rw [Set.disjoint_left]; rintro u ⟨-, -, h1⟩ ⟨-, h0, -⟩; linarith
  have hmB : MeasurableSet B := ((measurable_const.mul measurable_id).sub_const 1) (hs.inter measurableSet_Ico)
  have hvolA : volume A = ENNReal.ofReal |(2 : ℝ)⁻¹| * volume (s ∩ Ico 0 1) :=
    Real.volume_preimage_mul_left (by norm_num : (2 : ℝ) ≠ 0) (s ∩ Ico 0 1)
  have hB_eq : B = (fun u : ℝ => u + (-(1 / 2 : ℝ))) ⁻¹' A := by
    ext u; simp only [A, B, Set.mem_preimage]; rw [show 2 * (u + -(1 / 2 : ℝ)) = 2 * u - 1 by ring]
  have hvolB : volume B = ENNReal.ofReal |(2 : ℝ)⁻¹| * volume (s ∩ Ico 0 1) := by
    rw [hB_eq, measure_preimage_add_right, hvolA]
  rw [hset, measure_union hdisj hmB, hvolA, hvolB, ← add_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private theorem measurePreserving_fract_neg :
    MeasurePreserving (fun u : ℝ => Int.fract (-u))
      (volume.restrict (Ico (0 : ℝ) 1)) (volume.restrict (Ico (0 : ℝ) 1)) := by
  have hmeas : Measurable (fun u : ℝ => Int.fract (-u)) := measurable_fract.comp measurable_neg
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs, Measure.restrict_apply (hmeas hs), Measure.restrict_apply hs]
  have hIoo_ae : Ioo (0 : ℝ) 1 =ᵐ[volume] Ico (0 : ℝ) 1 := Ioo_ae_eq_Ico
  have h1 : volume ((fun u : ℝ => Int.fract (-u)) ⁻¹' s ∩ Ico 0 1)
      = volume ((fun u : ℝ => Int.fract (-u)) ⁻¹' s ∩ Ioo 0 1) :=
    measure_congr (Filter.EventuallyEq.inter Filter.EventuallyEq.rfl hIoo_ae.symm)
  have h2 : volume (s ∩ Ico 0 1) = volume (s ∩ Ioo 0 1) :=
    measure_congr (Filter.EventuallyEq.inter Filter.EventuallyEq.rfl hIoo_ae.symm)
  have hset : (fun u : ℝ => Int.fract (-u)) ⁻¹' s ∩ Ioo 0 1 =
      (fun u : ℝ => 1 - u) ⁻¹' (s ∩ Ioo 0 1) := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo]
    constructor <;> rintro ⟨hu, h0, h1⟩
    · have e : Int.fract (-u) = 1 - u :=
        Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨-1, by push_cast; ring⟩⟩
      rw [e] at hu; exact ⟨hu, by linarith, by linarith⟩
    · have e : Int.fract (-u) = 1 - u :=
        Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨-1, by push_cast; ring⟩⟩
      rw [e]; exact ⟨hu, by linarith, by linarith⟩
  rw [h1, h2, hset]
  exact (Measure.measurePreserving_sub_left volume (1 : ℝ)).measure_preimage
    (hs.inter measurableSet_Ioo).nullMeasurableSet

theorem measurePreserving_reflTail {d : ℕ} :
    MeasurePreserving (reflTail (d := d))
      (cubeMeasure (Fin (d + 1))) (cubeMeasure (Fin (d + 1))) := by
  have : IsProbabilityMeasure (volume.restrict (Ico (0 : ℝ) 1)) := isProb_unitIco
  unfold cubeMeasure reflTail
  refine measurePreserving_pi
    (f := fun (_ : Fin (d + 1)) (u : ℝ) => Int.fract (4 / 5 - 2 * u))
    (fun _ : Fin (d + 1) => volume.restrict (Ico (0 : ℝ) 1))
    (fun _ : Fin (d + 1) => volume.restrict (Ico (0 : ℝ) 1)) fun _ => ?_
  have hcomp := (measurePreserving_fract_add (4 / 5 : ℝ)).comp
    (measurePreserving_fract_neg.comp measurePreserving_fract_two_mul)
  have heq : (fun u : ℝ => Int.fract (Int.fract (-Int.fract (2 * u)) + 4 / 5))
      = fun u : ℝ => Int.fract (4 / 5 - 2 * u) := by
    funext u
    have h1 : Int.fract (2 * u) = 2 * u - (⌊2 * u⌋ : ℤ) := rfl
    have h2 : Int.fract (-Int.fract (2 * u)) = -Int.fract (2 * u) - (⌊-Int.fract (2 * u)⌋ : ℤ) := rfl
    have h3 : Int.fract (-Int.fract (2 * u)) + 4 / 5
        = (4 / 5 - 2 * u) + (((⌊2 * u⌋ - ⌊-Int.fract (2 * u)⌋ : ℤ) : ℝ)) := by
      rw [h2, h1]; push_cast; ring
    rw [h3, Int.fract_add_intCast]
  have hcomp' : MeasurePreserving (fun u : ℝ => Int.fract (Int.fract (-Int.fract (2 * u)) + 4 / 5))
      (volume.restrict (Ico (0 : ℝ) 1)) (volume.restrict (Ico (0 : ℝ) 1)) := hcomp
  exact heq ▸ hcomp'

theorem measurable_pOf (i : Bool) : Measurable (fun z : ℝ => pOf z i) := by
  unfold pOf
  refine Measurable.ite (measurableSet_lt measurable_const measurable_id) ?_ ?_
  · fun_prop
  · exact measurable_const.max (((measurable_const.mul measurable_id).sub_const _).min
      ((measurable_const.mul measurable_id).div_const _))

lemma measurable_tailVec {d : ℕ} : Measurable (tailVec (d := d)) :=
  measurable_pi_iff.mpr fun j => measurable_pi_apply j.succ

lemma measurable_reflTail {d : ℕ} : Measurable (reflTail (d := d)) :=
  (measurePreserving_reflTail (d := d)).measurable

/-- Joint measurability of `{(z, x) | x ∈ inTower d z σ}` for every `d, σ`. -/
theorem measurableSet_inTower_joint :
    ∀ (d : ℕ) (σ : ℤ), MeasurableSet {p : ℝ × (Fin (d + 1) → ℝ) | p.2 ∈ inTower d p.1 σ}
  | 0, _ => by
      have hm0 : Measurable (fun p : ℝ × (Fin 1 → ℝ) => p.2 0 - 1 / 10) :=
        ((measurable_pi_apply 0).comp measurable_snd).sub_const _
      exact (measurableSet_lt measurable_const hm0).inter (measurableSet_lt hm0 measurable_const)
  | d + 1, σ => by
      have hz : Measurable (fun p : ℝ × (Fin (d + 2) → ℝ) => p.1) := measurable_fst
      have hY : Measurable (fun p : ℝ × (Fin (d + 2) → ℝ) => p.2 0 - 1 / 10) :=
        ((measurable_pi_apply 0).comp measurable_snd).sub_const _
      have hy : Measurable (fun p : ℝ × (Fin (d + 2) → ℝ) => p.2 0 - 1 / 10 - (σ : ℝ) * Lshift) :=
        hY.sub_const _
      have hp : Measurable (fun p : ℝ × (Fin (d + 2) → ℝ) => pOf p.1 (idxOf σ)) :=
        (measurable_pOf (idxOf σ)).comp hz
      have hs : Measurable (fun p : ℝ × (Fin (d + 2) → ℝ) => slopeOf (idxOf σ) * p.1) :=
        measurable_const.mul hz
      have hact : MeasurableSet {p : ℝ × (Fin (d + 2) → ℝ) | cutOf (idxOf σ) < p.1} :=
        measurableSet_lt measurable_const hz
      have hU : Measurable (fun p : ℝ × (Fin (d + 2) → ℝ) => p.1 + (σ : ℝ) * T) := hz.add_const _
      have htail : Measurable (fun p : ℝ × (Fin (d + 2) → ℝ) => tailVec p.2) :=
        measurable_tailVec.comp measurable_snd
      have hrefl : Measurable (fun p : ℝ × (Fin (d + 2) → ℝ) => reflTail (tailVec p.2)) :=
        measurable_reflTail.comp htail
      have hzd_t : Measurable (fun p : ℝ × (Fin (d + 2) → ℝ) =>
          2 * W * (p.2 0 - 1 / 10 - 1 / 6) + G * (p.1 + (σ : ℝ) * T) - (1 : ℝ) * T) :=
        ((measurable_const.mul (hY.sub_const _)).add (measurable_const.mul hU)).sub_const _
      have hzd_f : Measurable (fun p : ℝ × (Fin (d + 2) → ℝ) =>
          2 * W * (p.2 0 - 1 / 10 - 1 / 6) + G * (p.1 + (σ : ℝ) * T) - (0 : ℝ) * T) :=
        ((measurable_const.mul (hY.sub_const _)).add (measurable_const.mul hU)).sub_const _
      have hzr_t : Measurable (fun p : ℝ × (Fin (d + 2) → ℝ) =>
          -2 * (2 * W * (p.2 0 - 1 / 10 - 2 / 3) + G * (p.1 + (σ : ℝ) * T)) - ((-2 : ℤ) : ℝ) * T) :=
        (measurable_const.mul ((measurable_const.mul (hY.sub_const _)).add (measurable_const.mul hU))).sub_const _
      have hzr_f : Measurable (fun p : ℝ × (Fin (d + 2) → ℝ) =>
          -2 * (2 * W * (p.2 0 - 1 / 10 - 2 / 3) + G * (p.1 + (σ : ℝ) * T)) - ((0 : ℤ) : ℝ) * T) :=
        (measurable_const.mul ((measurable_const.mul (hY.sub_const _)).add (measurable_const.mul hU))).sub_const _
      have hdir_tail : MeasurableSet {p : ℝ × (Fin (d + 2) → ℝ) |
          tailVec p.2 ∈ inTower d
            (2 * W * (p.2 0 - 1 / 10 - 1 / 6) + G * (p.1 + (σ : ℝ) * T) -
              (dirFlag (decide (cutOf (idxOf σ) < p.1)) : ℝ) * T)
            (dirFlag (decide (cutOf (idxOf σ) < p.1)))} := by
        have hsplit : {p : ℝ × (Fin (d + 2) → ℝ) |
            tailVec p.2 ∈ inTower d
              (2 * W * (p.2 0 - 1 / 10 - 1 / 6) + G * (p.1 + (σ : ℝ) * T) -
                (dirFlag (decide (cutOf (idxOf σ) < p.1)) : ℝ) * T)
              (dirFlag (decide (cutOf (idxOf σ) < p.1)))} =
            ({p | cutOf (idxOf σ) < p.1} ∩ (fun p => (2 * W * (p.2 0 - 1 / 10 - 1 / 6) + G * (p.1 + (σ : ℝ) * T) - (1 : ℝ) * T, tailVec p.2)) ⁻¹' {q | q.2 ∈ inTower d q.1 1}) ∪
            ({p | cutOf (idxOf σ) < p.1}ᶜ ∩ (fun p => (2 * W * (p.2 0 - 1 / 10 - 1 / 6) + G * (p.1 + (σ : ℝ) * T) - (0 : ℝ) * T, tailVec p.2)) ⁻¹' {q | q.2 ∈ inTower d q.1 0}) := by
          ext p; by_cases h : cutOf (idxOf σ) < p.1 <;> simp [h, dirFlag]
        rw [hsplit]
        exact (hact.inter ((hzd_t.prodMk htail) (measurableSet_inTower_joint d 1))).union
          (hact.compl.inter ((hzd_f.prodMk htail) (measurableSet_inTower_joint d 0)))
      have href_tail : MeasurableSet {p : ℝ × (Fin (d + 2) → ℝ) |
          reflTail (tailVec p.2) ∈ inTower d
            (-2 * (2 * W * (p.2 0 - 1 / 10 - 2 / 3) + G * (p.1 + (σ : ℝ) * T)) -
              (refFlag (decide (cutOf (idxOf σ) < p.1)) : ℝ) * T)
            (refFlag (decide (cutOf (idxOf σ) < p.1)))} := by
        have hsplit : {p : ℝ × (Fin (d + 2) → ℝ) |
            reflTail (tailVec p.2) ∈ inTower d
              (-2 * (2 * W * (p.2 0 - 1 / 10 - 2 / 3) + G * (p.1 + (σ : ℝ) * T)) -
                (refFlag (decide (cutOf (idxOf σ) < p.1)) : ℝ) * T)
              (refFlag (decide (cutOf (idxOf σ) < p.1)))} =
            ({p | cutOf (idxOf σ) < p.1} ∩ (fun p => (-2 * (2 * W * (p.2 0 - 1 / 10 - 2 / 3) + G * (p.1 + (σ : ℝ) * T)) - ((-2 : ℤ) : ℝ) * T, reflTail (tailVec p.2))) ⁻¹' {q | q.2 ∈ inTower d q.1 (-2)}) ∪
            ({p | cutOf (idxOf σ) < p.1}ᶜ ∩ (fun p => (-2 * (2 * W * (p.2 0 - 1 / 10 - 2 / 3) + G * (p.1 + (σ : ℝ) * T)) - ((0 : ℤ) : ℝ) * T, reflTail (tailVec p.2))) ⁻¹' {q | q.2 ∈ inTower d q.1 0}) := by
          ext p; by_cases h : cutOf (idxOf σ) < p.1 <;> simp [h, refFlag]
        rw [hsplit]
        exact (hact.inter ((hzr_t.prodMk hrefl) (measurableSet_inTower_joint d (-2)))).union
          (hact.compl.inter ((hzr_f.prodMk hrefl) (measurableSet_inTower_joint d 0)))
      have hcube : MeasurableSet {p : ℝ × (Fin (d + 2) → ℝ) |
          tailVec p.2 ∈ Set.pi Set.univ (fun _ => Ico (0 : ℝ) 1)} :=
        htail (MeasurableSet.univ_pi fun _ => measurableSet_Ico)
      have hD : MeasurableSet {p : ℝ × (Fin (d + 2) → ℝ) |
          pOf p.1 (idxOf σ) < p.2 0 - 1 / 10 - (σ : ℝ) * Lshift ∧
          p.2 0 - 1 / 10 - (σ : ℝ) * Lshift < min (1 / 2 + pOf p.1 (idxOf σ)) (1 / 2 + slopeOf (idxOf σ) * p.1) ∧
          tailVec p.2 ∈ inTower d
            (2 * W * (p.2 0 - 1 / 10 - 1 / 6) + G * (p.1 + (σ : ℝ) * T) -
              (dirFlag (decide (cutOf (idxOf σ) < p.1)) : ℝ) * T)
            (dirFlag (decide (cutOf (idxOf σ) < p.1)))} :=
        (measurableSet_lt hp hy).inter
          ((measurableSet_lt hy (((measurable_const (a := (1 / 2 : ℝ))).add hp).min
            ((measurable_const (a := (1 / 2 : ℝ))).add hs))).inter hdir_tail)
      have hR : MeasurableSet {p : ℝ × (Fin (d + 2) → ℝ) |
          1 / 2 + pOf p.1 (idxOf σ) < p.2 0 - 1 / 10 - (σ : ℝ) * Lshift ∧
          p.2 0 - 1 / 10 - (σ : ℝ) * Lshift < min (3 / 4 + pOf p.1 (idxOf σ)) (1 / 2 + slopeOf (idxOf σ) * p.1) ∧
          tailVec p.2 ∈ Set.pi Set.univ (fun _ => Ico (0 : ℝ) 1) ∧
          reflTail (tailVec p.2) ∈ inTower d
            (-2 * (2 * W * (p.2 0 - 1 / 10 - 2 / 3) + G * (p.1 + (σ : ℝ) * T)) -
              (refFlag (decide (cutOf (idxOf σ) < p.1)) : ℝ) * T)
            (refFlag (decide (cutOf (idxOf σ) < p.1)))} :=
        (measurableSet_lt ((measurable_const (a := (1 / 2 : ℝ))).add hp) hy).inter
          ((measurableSet_lt hy (((measurable_const (a := (3 / 4 : ℝ))).add hp).min
            ((measurable_const (a := (1 / 2 : ℝ))).add hs))).inter
            (hcube.inter href_tail))
      exact hD.union hR

/-- Joint measurability of `{(z, x) | x ∈ inTrimTower δ d z σ}` for every `δ, d, σ`. -/
theorem measurableSet_inTrimTower_joint (δ : ℝ) :
    ∀ (d : ℕ) (σ : ℤ), MeasurableSet {p : ℝ × (Fin (d + 1) → ℝ) | p.2 ∈ inTrimTower δ d p.1 σ}
  | 0, _ => by
      have hm0 : Measurable (fun p : ℝ × (Fin 1 → ℝ) => p.2 0 - 1 / 10) :=
        ((measurable_pi_apply 0).comp measurable_snd).sub_const _
      exact (measurableSet_le measurable_const hm0).inter (measurableSet_le hm0 measurable_const)
  | d + 1, σ => by
      have hz : Measurable (fun p : ℝ × (Fin (d + 2) → ℝ) => p.1) := measurable_fst
      have hY : Measurable (fun p : ℝ × (Fin (d + 2) → ℝ) => p.2 0 - 1 / 10) :=
        ((measurable_pi_apply 0).comp measurable_snd).sub_const _
      have hy : Measurable (fun p : ℝ × (Fin (d + 2) → ℝ) => p.2 0 - 1 / 10 - (σ : ℝ) * Lshift) :=
        hY.sub_const _
      have hp : Measurable (fun p : ℝ × (Fin (d + 2) → ℝ) => pOf p.1 (idxOf σ)) :=
        (measurable_pOf (idxOf σ)).comp hz
      have hs : Measurable (fun p : ℝ × (Fin (d + 2) → ℝ) => slopeOf (idxOf σ) * p.1) :=
        measurable_const.mul hz
      have hact : MeasurableSet {p : ℝ × (Fin (d + 2) → ℝ) | cutOf (idxOf σ) < p.1} :=
        measurableSet_lt measurable_const hz
      have hU : Measurable (fun p : ℝ × (Fin (d + 2) → ℝ) => p.1 + (σ : ℝ) * T) := hz.add_const _
      have htail : Measurable (fun p : ℝ × (Fin (d + 2) → ℝ) => tailVec p.2) :=
        measurable_tailVec.comp measurable_snd
      have hrefl : Measurable (fun p : ℝ × (Fin (d + 2) → ℝ) => reflTail (tailVec p.2)) :=
        measurable_reflTail.comp htail
      have hzd_t : Measurable (fun p : ℝ × (Fin (d + 2) → ℝ) =>
          2 * W * (p.2 0 - 1 / 10 - 1 / 6) + G * (p.1 + (σ : ℝ) * T) - (1 : ℝ) * T) :=
        ((measurable_const.mul (hY.sub_const _)).add (measurable_const.mul hU)).sub_const _
      have hzd_f : Measurable (fun p : ℝ × (Fin (d + 2) → ℝ) =>
          2 * W * (p.2 0 - 1 / 10 - 1 / 6) + G * (p.1 + (σ : ℝ) * T) - (0 : ℝ) * T) :=
        ((measurable_const.mul (hY.sub_const _)).add (measurable_const.mul hU)).sub_const _
      have hzr_t : Measurable (fun p : ℝ × (Fin (d + 2) → ℝ) =>
          -2 * (2 * W * (p.2 0 - 1 / 10 - 2 / 3) + G * (p.1 + (σ : ℝ) * T)) - ((-2 : ℤ) : ℝ) * T) :=
        (measurable_const.mul ((measurable_const.mul (hY.sub_const _)).add (measurable_const.mul hU))).sub_const _
      have hzr_f : Measurable (fun p : ℝ × (Fin (d + 2) → ℝ) =>
          -2 * (2 * W * (p.2 0 - 1 / 10 - 2 / 3) + G * (p.1 + (σ : ℝ) * T)) - ((0 : ℤ) : ℝ) * T) :=
        (measurable_const.mul ((measurable_const.mul (hY.sub_const _)).add (measurable_const.mul hU))).sub_const _
      have hdir_tail : MeasurableSet {p : ℝ × (Fin (d + 2) → ℝ) |
          tailVec p.2 ∈ inTrimTower δ d
            (2 * W * (p.2 0 - 1 / 10 - 1 / 6) + G * (p.1 + (σ : ℝ) * T) -
              (dirFlag (decide (cutOf (idxOf σ) < p.1)) : ℝ) * T)
            (dirFlag (decide (cutOf (idxOf σ) < p.1)))} := by
        have hsplit : {p : ℝ × (Fin (d + 2) → ℝ) |
            tailVec p.2 ∈ inTrimTower δ d
              (2 * W * (p.2 0 - 1 / 10 - 1 / 6) + G * (p.1 + (σ : ℝ) * T) -
                (dirFlag (decide (cutOf (idxOf σ) < p.1)) : ℝ) * T)
              (dirFlag (decide (cutOf (idxOf σ) < p.1)))} =
            ({p | cutOf (idxOf σ) < p.1} ∩ (fun p => (2 * W * (p.2 0 - 1 / 10 - 1 / 6) + G * (p.1 + (σ : ℝ) * T) - (1 : ℝ) * T, tailVec p.2)) ⁻¹' {q | q.2 ∈ inTrimTower δ d q.1 1}) ∪
            ({p | cutOf (idxOf σ) < p.1}ᶜ ∩ (fun p => (2 * W * (p.2 0 - 1 / 10 - 1 / 6) + G * (p.1 + (σ : ℝ) * T) - (0 : ℝ) * T, tailVec p.2)) ⁻¹' {q | q.2 ∈ inTrimTower δ d q.1 0}) := by
          ext p; by_cases h : cutOf (idxOf σ) < p.1 <;> simp [h, dirFlag]
        rw [hsplit]
        exact (hact.inter ((hzd_t.prodMk htail) (measurableSet_inTrimTower_joint δ d 1))).union
          (hact.compl.inter ((hzd_f.prodMk htail) (measurableSet_inTrimTower_joint δ d 0)))
      have href_tail : MeasurableSet {p : ℝ × (Fin (d + 2) → ℝ) |
          reflTail (tailVec p.2) ∈ inTrimTower δ d
            (-2 * (2 * W * (p.2 0 - 1 / 10 - 2 / 3) + G * (p.1 + (σ : ℝ) * T)) -
              (refFlag (decide (cutOf (idxOf σ) < p.1)) : ℝ) * T)
            (refFlag (decide (cutOf (idxOf σ) < p.1)))} := by
        have hsplit : {p : ℝ × (Fin (d + 2) → ℝ) |
            reflTail (tailVec p.2) ∈ inTrimTower δ d
              (-2 * (2 * W * (p.2 0 - 1 / 10 - 2 / 3) + G * (p.1 + (σ : ℝ) * T)) -
                (refFlag (decide (cutOf (idxOf σ) < p.1)) : ℝ) * T)
              (refFlag (decide (cutOf (idxOf σ) < p.1)))} =
            ({p | cutOf (idxOf σ) < p.1} ∩ (fun p => (-2 * (2 * W * (p.2 0 - 1 / 10 - 2 / 3) + G * (p.1 + (σ : ℝ) * T)) - ((-2 : ℤ) : ℝ) * T, reflTail (tailVec p.2))) ⁻¹' {q | q.2 ∈ inTrimTower δ d q.1 (-2)}) ∪
            ({p | cutOf (idxOf σ) < p.1}ᶜ ∩ (fun p => (-2 * (2 * W * (p.2 0 - 1 / 10 - 2 / 3) + G * (p.1 + (σ : ℝ) * T)) - ((0 : ℤ) : ℝ) * T, reflTail (tailVec p.2))) ⁻¹' {q | q.2 ∈ inTrimTower δ d q.1 0}) := by
          ext p; by_cases h : cutOf (idxOf σ) < p.1 <;> simp [h, refFlag]
        rw [hsplit]
        exact (hact.inter ((hzr_t.prodMk hrefl) (measurableSet_inTrimTower_joint δ d (-2)))).union
          (hact.compl.inter ((hzr_f.prodMk hrefl) (measurableSet_inTrimTower_joint δ d 0)))
      have hcube : MeasurableSet {p : ℝ × (Fin (d + 2) → ℝ) |
          tailVec p.2 ∈ Set.pi Set.univ (fun _ => Ico (0 : ℝ) 1)} :=
        htail (MeasurableSet.univ_pi fun _ => measurableSet_Ico)
      have hgap : MeasurableSet {p : ℝ × (Fin (d + 2) → ℝ) | δ ≤ |p.1 - cutOf (idxOf σ)|} :=
        measurableSet_le measurable_const (continuous_abs.measurable.comp (hz.sub_const _))
      have hD : MeasurableSet {p : ℝ × (Fin (d + 2) → ℝ) |
          pOf p.1 (idxOf σ) + δ ≤ p.2 0 - 1 / 10 - (σ : ℝ) * Lshift ∧
          p.2 0 - 1 / 10 - (σ : ℝ) * Lshift ≤ min (1 / 2 + pOf p.1 (idxOf σ)) (1 / 2 + slopeOf (idxOf σ) * p.1) - δ ∧
          tailVec p.2 ∈ inTrimTower δ d
            (2 * W * (p.2 0 - 1 / 10 - 1 / 6) + G * (p.1 + (σ : ℝ) * T) -
              (dirFlag (decide (cutOf (idxOf σ) < p.1)) : ℝ) * T)
            (dirFlag (decide (cutOf (idxOf σ) < p.1)))} :=
        (measurableSet_le (hp.add_const δ) hy).inter
          ((measurableSet_le hy ((((measurable_const (a := (1 / 2 : ℝ))).add hp).min
            ((measurable_const (a := (1 / 2 : ℝ))).add hs)).sub_const δ)).inter hdir_tail)
      have hR : MeasurableSet {p : ℝ × (Fin (d + 2) → ℝ) |
          1 / 2 + pOf p.1 (idxOf σ) + δ ≤ p.2 0 - 1 / 10 - (σ : ℝ) * Lshift ∧
          p.2 0 - 1 / 10 - (σ : ℝ) * Lshift ≤ min (3 / 4 + pOf p.1 (idxOf σ)) (1 / 2 + slopeOf (idxOf σ) * p.1) - δ ∧
          tailVec p.2 ∈ Set.pi Set.univ (fun _ => Ico (0 : ℝ) 1) ∧
          reflTail (tailVec p.2) ∈ inTrimTower δ d
            (-2 * (2 * W * (p.2 0 - 1 / 10 - 2 / 3) + G * (p.1 + (σ : ℝ) * T)) -
              (refFlag (decide (cutOf (idxOf σ) < p.1)) : ℝ) * T)
            (refFlag (decide (cutOf (idxOf σ) < p.1)))} :=
        (measurableSet_le (((measurable_const (a := (1 / 2 : ℝ))).add hp).add_const δ) hy).inter
          ((measurableSet_le hy ((((measurable_const (a := (3 / 4 : ℝ))).add hp).min
            ((measurable_const (a := (1 / 2 : ℝ))).add hs)).sub_const δ)).inter
            (hcube.inter href_tail))
      exact hgap.inter (hD.union hR)

theorem measurableSet_inTower (d : ℕ) (z : ℝ) (σ : ℤ) : MeasurableSet (inTower d z σ) :=
  (measurable_const.prodMk measurable_id) (measurableSet_inTower_joint d σ)

theorem measurableSet_inTrimTower (δ : ℝ) (d : ℕ) (z : ℝ) (σ : ℤ) :
    MeasurableSet (inTrimTower δ d z σ) :=
  (measurable_const.prodMk measurable_id) (measurableSet_inTrimTower_joint δ d σ)

/-! ## Section 5. Compactness-Free Structural Induction for `IsLatticeBlock (2^d)` (Lemma 4) -/

private theorem sq_torusDist_double_le (u : ℝ) :
    ((2 : ℝ) * u - round ((2 : ℝ) * u)) ^ 2 ≤ 4 * (u - round u) ^ 2 := by
  have h1 : |2 * u - round (2 * u)| ≤ |2 * u - ((2 * round u : ℤ) : ℝ)| :=
    round_le (2 * u) (2 * round u)
  have h2 : |2 * u - ((2 * round u : ℤ) : ℝ)| = 2 * |u - round u| := by
    push_cast; rw [show 2 * u - 2 * (round u : ℝ) = 2 * (u - round u) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [h2] at h1
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs, mul_pow, sq_abs] at hsq; linarith

private theorem sq_torusDist_congr {a b : ℝ} (h : ∃ k : ℤ, a - b = k) :
    (a - round a) ^ 2 = (b - round b) ^ 2 := by
  obtain ⟨k, hk⟩ := h
  have h1 : |a - round a| ≤ |b - round b| := by
    have hr := round_le a (round b + k)
    rwa [show a - ((round b + k : ℤ) : ℝ) = b - round b by push_cast; linarith] at hr
  have h2 : |b - round b| ≤ |a - round a| := by
    have hr := round_le b (round a - k)
    rwa [show b - ((round a - k : ℤ) : ℝ) = a - round a by push_cast; linarith] at hr
  rw [← sq_abs (a - round a), ← sq_abs (b - round b), le_antisymm h1 h2]

private theorem sq_torusDist_neg (a : ℝ) :
    ((-a) - round (-a)) ^ 2 = (a - round a) ^ 2 := by
  have h1 : |-a - round (-a)| ≤ |a - round a| := by
    have hr := round_le (-a) (-round a)
    rwa [show -a - ((-round a : ℤ) : ℝ) = -(a - round a) by push_cast; ring, abs_neg] at hr
  have h2 : |a - round a| ≤ |-a - round (-a)| := by
    have hr := round_le a (-round (-a))
    rwa [show a - ((-round (-a) : ℤ) : ℝ) = -(-a - round (-a)) by push_cast; ring, abs_neg] at hr
  rw [← sq_abs (-a - round (-a)), ← sq_abs (a - round a), le_antisymm h1 h2]

private theorem sq_torusDist_le_one (u : ℝ) : (u - round u) ^ 2 ≤ 1 := by
  have hsq := pow_le_pow_left₀ (abs_nonneg _) (abs_sub_round u) 2
  rw [sq_abs] at hsq; linarith

private theorem sq_torusDist_le_sq (u : ℝ) : (u - round u) ^ 2 ≤ u ^ 2 := by
  have hr := round_le u 0
  rw [Int.cast_zero, sub_zero] at hr
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hr 2
  rwa [sq_abs, sq_abs] at hsq

private theorem sq_torusDist_pow_le {c : ℕ} (u : ℝ) :
    (((c : ℝ) * u) - round ((c : ℝ) * u)) ^ 2 ≤ (c : ℝ) ^ 2 * u ^ 2 := by
  calc (((c : ℝ) * u) - round ((c : ℝ) * u)) ^ 2
      ≤ ((c : ℝ) * u) ^ 2 := sq_torusDist_le_sq _
    _ = (c : ℝ) ^ 2 * u ^ 2 := by ring

set_option maxHeartbeats 800000 in
/-- **Compactness-Free Structural Induction (Lemma 4):**
For every `d : ℕ` and every `0 < δ < 1/100`, there exist `η > 0`, `c > 0`, `M ≥ 0`, and a
jointly measurable potential family `F : ℝ → ℤ → (Fin (d + 1) → ℝ) → ℝ` bounded by `M` such that
whenever `σ` is valid, `z₁, z₂, z₃ ∈ [-3/8, 5/8]` satisfy `z₁ + z₃ = 2 z₂` and `|z₁ - z₃| < η`,
and `x₁, x₂, x₃ ∈ inTrimTower δ d z_r σ` satisfy `x₁ + x₃ - 2 x₂ ∈ ℤ^(d+1)`,
`F z₁ σ x₁ + F z₃ σ x₃ - 2 * F z₂ σ x₂ ≥ c * ∑ j, ‖2^d (x₁ j - x₃ j)‖_𝕋^2`. -/
theorem exists_trimTower_potential_family {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 100) :
    ∀ d : ℕ, ∃ (η c M : ℝ) (F : ℝ → ℤ → (Fin (d + 1) → ℝ) → ℝ),
      0 < η ∧ 0 < c ∧ 0 ≤ M ∧
      (∀ σ : ℤ, Measurable (fun p : ℝ × (Fin (d + 1) → ℝ) => F p.1 σ p.2)) ∧
      (∀ z σ x, -(3 / 8 : ℝ) ≤ z → z ≤ 5 / 8 → isValidFlag σ →
        x ∈ inTrimTower δ d z σ → |F z σ x| ≤ M) ∧
      (∀ z₁ z₂ z₃ σ x₁ x₂ x₃,
        (-(3 / 8 : ℝ) ≤ z₁ ∧ z₁ ≤ 5 / 8) →
        (-(3 / 8 : ℝ) ≤ z₂ ∧ z₂ ≤ 5 / 8) →
        (-(3 / 8 : ℝ) ≤ z₃ ∧ z₃ ≤ 5 / 8) →
        isValidFlag σ →
        z₁ + z₃ = 2 * z₂ →
        |z₁ - z₃| < η →
        x₁ ∈ inTrimTower δ d z₁ σ →
        x₂ ∈ inTrimTower δ d z₂ σ →
        x₃ ∈ inTrimTower δ d z₃ σ →
        (∀ j : Fin (d + 1), ∃ e : ℤ, x₁ j + x₃ j - 2 * x₂ j = e) →
        c * ∑ j : Fin (d + 1),
            (((2 ^ d : ℕ) : ℝ) * (x₁ j - x₃ j) - round (((2 ^ d : ℕ) : ℝ) * (x₁ j - x₃ j))) ^ 2
          ≤ F z₁ σ x₁ + F z₃ σ x₃ - 2 * F z₂ σ x₂)
  | 0 => by
      refine ⟨1, 1 / 2, 1, fun _ _ x => (x 0 - 1 / 10) ^ 2, by norm_num, by norm_num, by norm_num,
        ?_, ?_, ?_⟩
      · intro _; exact (((measurable_pi_apply 0).comp measurable_snd).sub_const _).pow_const 2
      · intro z σ x _ _ _ ⟨h1, h2⟩
        rw [abs_of_nonneg (sq_nonneg _)]
        nlinarith
      · intro z₁ z₂ z₃ σ x₁ x₂ x₃ _ _ _ _ _ _ h1 h2 h3 hint
        obtain ⟨e, he⟩ := hint 0
        have he0 : e = 0 := by
          have hlo : (-1 : ℝ) < (e : ℝ) := by linarith [h1.1, h2.2, h3.1]
          have hhi : (e : ℝ) < 1 := by linarith [h1.2, h2.1, h3.2]
          have h1' : (-1 : ℤ) < e := by exact_mod_cast hlo
          have h2' : e < 1 := by exact_mod_cast hhi
          omega
        rw [he0, Int.cast_zero] at he
        have hid : (x₁ 0 - 1 / 10) ^ 2 + (x₃ 0 - 1 / 10) ^ 2 - 2 * (x₂ 0 - 1 / 10) ^ 2 =
            1 / 2 * (x₁ 0 - x₃ 0) ^ 2 := by
          have hx2 : x₂ 0 = (x₁ 0 + x₃ 0) / 2 := by linarith
          rw [hx2]; ring
        rw [Fin.sum_univ_one, pow_zero, Nat.cast_one, one_mul, hid]
        have hsq := sq_torusDist_le_sq (x₁ 0 - x₃ 0)
        linarith
  | d + 1 => by
      obtain ⟨ηd, cd, Md, Fd, hηd, hcd, hMd, hFmeas, hFbdd, hFineq⟩ :=
        exists_trimTower_potential_family hδ0 hδ1 d
      set η₀ : ℝ := min (δ / 2) (ηd / (8 * W))
      have hη₀ : 0 < η₀ := lt_min (by linarith) (div_pos hηd (by unfold W; norm_num))
      set η : ℝ := min (δ / 2) (ηd / 2)
      have hη : 0 < η := lt_min (by linarith) (by linarith)
      set ρ : ℝ := min (1 / 2) (min (1 / 10) (η₀ ^ 2 / 4) / (4 * Md + 1))
      have hρ : 0 < ρ := by
        apply lt_min (by norm_num)
        exact div_pos (lt_min (by norm_num) (by positivity)) (by linarith)
      have hρ_tail : 4 * ρ * Md ≤ min (1 / 10) (η₀ ^ 2 / 4) := by
        have hρ_le : ρ ≤ min (1 / 10) (η₀ ^ 2 / 4) / (4 * Md + 1) := min_le_right _ _
        have hden : 0 < 4 * Md + 1 := by linarith
        have h1 : ρ * (4 * Md + 1) ≤ min (1 / 10) (η₀ ^ 2 / 4) := (le_div_iff₀ hden).mp hρ_le
        nlinarith [hρ.le]
      set D : ℝ := (d + 2 : ℝ)
      have hDpos : 0 < D := by positivity
      set c_new : ℝ := min (min (3 / 10 / D) (η₀ ^ 2 / (4 * D)))
        (min (1 / (2 * ((2 ^ (d + 1) : ℕ) : ℝ) ^ 2)) (ρ * cd / 4))
      have hc_new : 0 < c_new := by
        refine lt_min (lt_min (div_pos (by norm_num) hDpos) (div_pos (by positivity) (by positivity)))
          (lt_min (by positivity) (by positivity))
      let tailVal : ℝ → ℤ → (Fin (d + 2) → ℝ) → ℝ := fun z σ x =>
        let i := idxOf σ
        let U := z + (σ : ℝ) * T
        let Y := x 0 - 1 / 10
        let y := Y - (σ : ℝ) * Lshift
        let act := decide (cutOf i < z)
        if y < 1 / 2 + pOf z i then
          Fd (2 * W * (Y - 1 / 6) + G * U - (dirFlag act : ℝ) * T) (dirFlag act) (tailVec x)
        else
          Fd (-2 * (2 * W * (Y - 2 / 3) + G * U) - (refFlag act : ℝ) * T) (refFlag act) (reflTail (tailVec x))
      let F_new : ℝ → ℤ → (Fin (d + 2) → ℝ) → ℝ := fun z σ x =>
        (x 0 - 1 / 10) ^ 2 + ρ * tailVal z σ x
      have htail_bdd : ∀ z σ x, -(3 / 8 : ℝ) ≤ z → z ≤ 5 / 8 → isValidFlag σ →
          x ∈ inTrimTower δ (d + 1) z σ → |tailVal z σ x| ≤ Md := by
        intro z σ x hzl hzh hσ ⟨_, hbr⟩
        dsimp only [tailVal]
        rcases hbr with ⟨hlo, hhi, htail⟩ | ⟨hlo, hhi, _, htail⟩
        · have hylt : x 0 - 1 / 10 - (σ : ℝ) * Lshift < 1 / 2 + pOf z (idxOf σ) := by
            linarith [min_le_left (1 / 2 + pOf z (idxOf σ)) (1 / 2 + slopeOf (idxOf σ) * z)]
          rw [if_pos hylt]
          have hch := (child_z_in_I_state_dir (σ := σ) (Y := x 0 - 1 / 10) ⟨hzl, hzh⟩ (by linarith) (by linarith)).1
          exact hFbdd _ _ _ hch.1 hch.2 (dirFlag_valid _) htail
        · have hyge : ¬ (x 0 - 1 / 10 - (σ : ℝ) * Lshift < 1 / 2 + pOf z (idxOf σ)) := by linarith
          rw [if_neg hyge]
          have hch := (child_z_in_I_state_ref (σ := σ) (Y := x 0 - 1 / 10) ⟨hzl, hzh⟩ (by linarith) (by linarith)).1
          exact hFbdd _ _ _ hch.1 hch.2 (refFlag_valid _) htail
      refine ⟨η, c_new, 1 + ρ * Md, F_new, hη, hc_new, by positivity, ?_, ?_, ?_⟩
      · -- Joint measurability of F_new
        intro σ
        have hz : Measurable (fun p : ℝ × (Fin (d + 2) → ℝ) => p.1) := measurable_fst
        have hY : Measurable (fun p : ℝ × (Fin (d + 2) → ℝ) => p.2 0 - 1 / 10) :=
          ((measurable_pi_apply 0).comp measurable_snd).sub_const _
        have hy : Measurable (fun p : ℝ × (Fin (d + 2) → ℝ) => p.2 0 - 1 / 10 - (σ : ℝ) * Lshift) :=
          hY.sub_const _
        have hp : Measurable (fun p : ℝ × (Fin (d + 2) → ℝ) => pOf p.1 (idxOf σ)) :=
          (measurable_pOf (idxOf σ)).comp hz
        have hU : Measurable (fun p : ℝ × (Fin (d + 2) → ℝ) => p.1 + (σ : ℝ) * T) := hz.add_const _
        have htail : Measurable (fun p : ℝ × (Fin (d + 2) → ℝ) => tailVec p.2) :=
          measurable_tailVec.comp measurable_snd
        have hrefl : Measurable (fun p : ℝ × (Fin (d + 2) → ℝ) => reflTail (tailVec p.2)) :=
          measurable_reflTail.comp htail
        have hact : MeasurableSet {p : ℝ × (Fin (d + 2) → ℝ) | cutOf (idxOf σ) < p.1} :=
          measurableSet_lt measurable_const hz
        have hdir_m : Measurable (fun p : ℝ × (Fin (d + 2) → ℝ) =>
            Fd (2 * W * (p.2 0 - 1 / 10 - 1 / 6) + G * (p.1 + (σ : ℝ) * T) -
                (dirFlag (decide (cutOf (idxOf σ) < p.1)) : ℝ) * T)
              (dirFlag (decide (cutOf (idxOf σ) < p.1))) (tailVec p.2)) := by
          have heq : (fun p : ℝ × (Fin (d + 2) → ℝ) =>
              Fd (2 * W * (p.2 0 - 1 / 10 - 1 / 6) + G * (p.1 + (σ : ℝ) * T) -
                  (dirFlag (decide (cutOf (idxOf σ) < p.1)) : ℝ) * T)
                (dirFlag (decide (cutOf (idxOf σ) < p.1))) (tailVec p.2)) =
              fun p => if cutOf (idxOf σ) < p.1 then
                Fd (2 * W * (p.2 0 - 1 / 10 - 1 / 6) + G * (p.1 + (σ : ℝ) * T) - (1 : ℝ) * T) 1 (tailVec p.2)
              else
                Fd (2 * W * (p.2 0 - 1 / 10 - 1 / 6) + G * (p.1 + (σ : ℝ) * T) - (0 : ℝ) * T) 0 (tailVec p.2) := by
            funext p; by_cases h : cutOf (idxOf σ) < p.1 <;> simp [h, dirFlag]
          rw [heq]
          exact Measurable.ite hact
            ((hFmeas 1).comp ((((measurable_const.mul (hY.sub_const _)).add (measurable_const.mul hU)).sub_const _).prodMk htail))
            ((hFmeas 0).comp ((((measurable_const.mul (hY.sub_const _)).add (measurable_const.mul hU)).sub_const _).prodMk htail))
        have href_m : Measurable (fun p : ℝ × (Fin (d + 2) → ℝ) =>
            Fd (-2 * (2 * W * (p.2 0 - 1 / 10 - 2 / 3) + G * (p.1 + (σ : ℝ) * T)) -
                (refFlag (decide (cutOf (idxOf σ) < p.1)) : ℝ) * T)
              (refFlag (decide (cutOf (idxOf σ) < p.1))) (reflTail (tailVec p.2))) := by
          have heq : (fun p : ℝ × (Fin (d + 2) → ℝ) =>
              Fd (-2 * (2 * W * (p.2 0 - 1 / 10 - 2 / 3) + G * (p.1 + (σ : ℝ) * T)) -
                  (refFlag (decide (cutOf (idxOf σ) < p.1)) : ℝ) * T)
                (refFlag (decide (cutOf (idxOf σ) < p.1))) (reflTail (tailVec p.2))) =
              fun p => if cutOf (idxOf σ) < p.1 then
                Fd (-2 * (2 * W * (p.2 0 - 1 / 10 - 2 / 3) + G * (p.1 + (σ : ℝ) * T)) - ((-2 : ℤ) : ℝ) * T) (-2) (reflTail (tailVec p.2))
              else
                Fd (-2 * (2 * W * (p.2 0 - 1 / 10 - 2 / 3) + G * (p.1 + (σ : ℝ) * T)) - ((0 : ℤ) : ℝ) * T) 0 (reflTail (tailVec p.2)) := by
            funext p; by_cases h : cutOf (idxOf σ) < p.1 <;> simp [h, refFlag]
          rw [heq]
          exact Measurable.ite hact
            ((hFmeas (-2)).comp (((measurable_const.mul ((measurable_const.mul (hY.sub_const _)).add (measurable_const.mul hU))).sub_const _).prodMk hrefl))
            ((hFmeas 0).comp (((measurable_const.mul ((measurable_const.mul (hY.sub_const _)).add (measurable_const.mul hU))).sub_const _).prodMk hrefl))
        exact (hY.pow_const 2).add (measurable_const.mul
          (Measurable.ite (measurableSet_lt hy ((measurable_const (a := (1 / 2 : ℝ))).add hp)) hdir_m href_m))
      · -- Boundedness of F_new
        intro z σ x hzl hzh hσ hx
        have hcube := inTower_subset_unitCube (d + 1) z σ hzl hzh hσ
          (inTrimTower_subset_inTower hδ0 (d + 1) z σ hx) 0 (Set.mem_univ 0)
        have hYsq : |(x 0 - 1 / 10) ^ 2| ≤ 1 := by
          rw [abs_of_nonneg (sq_nonneg _)]
          nlinarith [hcube.1, hcube.2]
        have htb := htail_bdd z σ x hzl hzh hσ hx
        dsimp only [F_new]
        calc |(x 0 - 1 / 10) ^ 2 + ρ * tailVal z σ x|
            ≤ |(x 0 - 1 / 10) ^ 2| + |ρ * tailVal z σ x| := abs_add_le _ _
          _ = |(x 0 - 1 / 10) ^ 2| + ρ * |tailVal z σ x| := by rw [abs_mul, abs_of_pos hρ]
          _ ≤ 1 + ρ * Md := by nlinarith [hρ.le]
      · -- Quadratic 3-AP defect induction
        intro z₁ z₂ z₃ σ x₁ x₂ x₃ hz1 hz2 hz3 hσ hzap hzdist h1 h2 h3 hint
        have hsum_le_D : ∑ j : Fin (d + 2),
            (((2 ^ (d + 1) : ℕ) : ℝ) * (x₁ j - x₃ j) -
              round (((2 ^ (d + 1) : ℕ) : ℝ) * (x₁ j - x₃ j))) ^ 2 ≤ D := by
          calc ∑ j : Fin (d + 2),
                (((2 ^ (d + 1) : ℕ) : ℝ) * (x₁ j - x₃ j) -
                  round (((2 ^ (d + 1) : ℕ) : ℝ) * (x₁ j - x₃ j))) ^ 2
              ≤ ∑ _j : Fin (d + 2), (1 : ℝ) := Finset.sum_le_sum fun _ _ => sq_torusDist_le_one _
            _ = D := by simp [D]
        have htail_diff : -(4 * ρ * Md) ≤
            ρ * tailVal z₁ σ x₁ + ρ * tailVal z₃ σ x₃ - 2 * (ρ * tailVal z₂ σ x₂) := by
          have hb1 := abs_le.mp (htail_bdd z₁ σ x₁ hz1.1 hz1.2 hσ h1)
          have hb2 := abs_le.mp (htail_bdd z₂ σ x₂ hz2.1 hz2.2 hσ h2)
          have hb3 := abs_le.mp (htail_bdd z₃ σ x₃ hz3.1 hz3.2 hσ h3)
          nlinarith [hρ.le]
        -- Step 1: Common activation choice because |z₁ - z₃| < δ/2 and |z_r - cutOf i| ≥ δ!
        have hz12 : |z₁ - z₂| < δ / 4 := by
          have heq : z₁ - z₂ = (z₁ - z₃) / 2 := by linarith
          rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith [lt_of_lt_of_le hzdist (min_le_left _ _)]
        have hz32 : |z₃ - z₂| < δ / 4 := by
          have heq : z₃ - z₂ = -(z₁ - z₃) / 2 := by linarith
          rw [heq, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith [lt_of_lt_of_le hzdist (min_le_left _ _)]
        have hsame_side : ∀ {u v : ℝ}, δ ≤ |u - cutOf (idxOf σ)| → δ ≤ |v - cutOf (idxOf σ)| →
            |u - v| < δ / 2 → ((cutOf (idxOf σ) < u) ↔ (cutOf (idxOf σ) < v)) := by
          intro u v hu hv huv
          rw [abs_lt] at huv
          constructor <;> intro h
          · have h1' : δ ≤ u - cutOf (idxOf σ) := by rwa [abs_of_pos (sub_pos.mpr h)] at hu
            linarith
          · have h1' : δ ≤ v - cutOf (idxOf σ) := by rwa [abs_of_pos (sub_pos.mpr h)] at hv
            linarith
        have hside12 := hsame_side h1.1 h2.1 (by linarith)
        have hside32 := hsame_side h3.1 h2.1 (by linarith)
        have hact1 : decide (cutOf (idxOf σ) < z₁) = decide (cutOf (idxOf σ) < z₂) := by
          by_cases h : cutOf (idxOf σ) < z₂
          · simp [h, hside12.mpr h]
          · simp [h, show ¬ cutOf (idxOf σ) < z₁ from fun h' => h (hside12.mp h')]
        have hact3 : decide (cutOf (idxOf σ) < z₃) = decide (cutOf (idxOf σ) < z₂) := by
          by_cases h : cutOf (idxOf σ) < z₂
          · simp [h, hside32.mpr h]
          · simp [h, show ¬ cutOf (idxOf σ) < z₃ from fun h' => h (hside32.mp h')]
        -- Step 2: Carry m = x₁ 0 + x₃ 0 - 2 x₂ 0 ∈ {-1, 0, 1}
        have hc1_0 := inTower_subset_unitCube (d + 1) z₁ σ hz1.1 hz1.2 hσ
          (inTrimTower_subset_inTower hδ0 (d + 1) z₁ σ h1) 0 (Set.mem_univ 0)
        have hc2_0 := inTower_subset_unitCube (d + 1) z₂ σ hz2.1 hz2.2 hσ
          (inTrimTower_subset_inTower hδ0 (d + 1) z₂ σ h2) 0 (Set.mem_univ 0)
        have hc3_0 := inTower_subset_unitCube (d + 1) z₃ σ hz3.1 hz3.2 hσ
          (inTrimTower_subset_inTower hδ0 (d + 1) z₃ σ h3) 0 (Set.mem_univ 0)
        obtain ⟨m, hm⟩ := hint 0
        have hm_cases : m = -1 ∨ m = 0 ∨ m = 1 := by
          have hlo : (-2 : ℝ) < (m : ℝ) := by linarith [hc1_0.1, hc2_0.2, hc3_0.1]
          have hhi : (m : ℝ) < 2 := by linarith [hc1_0.2, hc2_0.1, hc3_0.2]
          have h1' : (-2 : ℤ) < m := by exact_mod_cast hlo
          have h2' : m < 2 := by exact_mod_cast hhi
          omega
        set Y₁ := x₁ 0 - 1 / 10
        set Y₂ := x₂ 0 - 1 / 10
        set Y₃ := x₃ 0 - 1 / 10
        have hY_carry : Y₁ + Y₃ - 2 * Y₂ = (m : ℝ) := by dsimp only [Y₁, Y₂, Y₃]; linarith
        have hsq_id : Y₁ ^ 2 + Y₃ ^ 2 - 2 * Y₂ ^ 2 =
            1 / 2 * (Y₁ - Y₃) ^ 2 + 2 * (m : ℝ) * Y₂ + 1 / 2 * (m : ℝ) ^ 2 := by
          linear_combination ((Y₁ + Y₃ + 2 * Y₂ + (m : ℝ)) / 2) * hY_carry
        rcases hm_cases with rfl | rfl | rfl
        · -- Case m = -1: Impossible by Corollary 3!
          exfalso
          have hcarry1 : x₁ 0 + x₃ 0 - 2 * x₂ 0 = -1 := by push_cast at hm; linarith
          have hp12 : |pOf z₁ (idxOf σ) - pOf z₂ (idxOf σ)| < δ / 4 :=
            lt_of_le_of_lt (pOf_lipschitz_same_side (idxOf σ) hside12) hz12
          have hp32 : |pOf z₃ (idxOf σ) - pOf z₂ (idxOf σ)| < δ / 4 :=
            lt_of_le_of_lt (pOf_lipschitz_same_side (idxOf σ) hside32) hz32
          rw [abs_lt] at hp12 hp32
          have hy_lo_hi : ∀ {z : ℝ} {x : Fin (d + 2) → ℝ}, x ∈ inTrimTower δ (d + 1) z σ →
              pOf z (idxOf σ) + δ ≤ x 0 - 1 / 10 - (σ : ℝ) * Lshift ∧
              x 0 - 1 / 10 - (σ : ℝ) * Lshift ≤ 3 / 4 + pOf z (idxOf σ) - δ := by
            intro z x ⟨_, hbr⟩
            rcases hbr with ⟨hlo, hhi, _⟩ | ⟨hlo, hhi, _, _⟩
            · exact ⟨hlo, by linarith [min_le_left (1 / 2 + pOf z (idxOf σ)) (1 / 2 + slopeOf (idxOf σ) * z)]⟩
            · exact ⟨by linarith, by linarith [min_le_left (3 / 4 + pOf z (idxOf σ)) (1 / 2 + slopeOf (idxOf σ) * z)]⟩
          have hb1 := hy_lo_hi h1
          have hb2 := hy_lo_hi h2
          have hb3 := hy_lo_hi h3
          have hy_carry : (x₁ 0 - 1 / 10 - (σ : ℝ) * Lshift) + (x₃ 0 - 1 / 10 - (σ : ℝ) * Lshift) =
              2 * (x₂ 0 - 1 / 10 - (σ : ℝ) * Lshift) - 1 := by linarith
          have hy2_gt : 1 / 2 + pOf z₂ (idxOf σ) < x₂ 0 - 1 / 10 - (σ : ℝ) * Lshift := by linarith
          have hy1_lt : x₁ 0 - 1 / 10 - (σ : ℝ) * Lshift < 1 / 2 + pOf z₁ (idxOf σ) := by linarith
          have hy3_lt : x₃ 0 - 1 / 10 - (σ : ℝ) * Lshift < 1 / 2 + pOf z₃ (idxOf σ) := by linarith
          have h1D : pOf z₁ (idxOf σ) < x₁ 0 - 1 / 10 - (σ : ℝ) * Lshift ∧
              x₁ 0 - 1 / 10 - (σ : ℝ) * Lshift < min (1 / 2 + pOf z₁ (idxOf σ)) (1 / 2 + slopeOf (idxOf σ) * z₁) ∧
              tailVec x₁ ∈ inTower d
                (2 * W * (x₁ 0 - 1 / 10 - 1 / 6) + G * (z₁ + (σ : ℝ) * T) -
                  (dirFlag (decide (cutOf (idxOf σ) < z₁)) : ℝ) * T)
                (dirFlag (decide (cutOf (idxOf σ) < z₁))) := by
            rcases h1.2 with ⟨hlo, hhi, ht⟩ | ⟨hlo, _, _, _⟩
            · exact ⟨by linarith, by linarith, inTrimTower_subset_inTower hδ0 d _ _ ht⟩
            · linarith
          have h2R : 1 / 2 + pOf z₂ (idxOf σ) < x₂ 0 - 1 / 10 - (σ : ℝ) * Lshift ∧
              x₂ 0 - 1 / 10 - (σ : ℝ) * Lshift < min (3 / 4 + pOf z₂ (idxOf σ)) (1 / 2 + slopeOf (idxOf σ) * z₂) ∧
              reflTail (tailVec x₂) ∈ inTower d
                (-2 * (2 * W * (x₂ 0 - 1 / 10 - 2 / 3) + G * (z₂ + (σ : ℝ) * T)) -
                  (refFlag (decide (cutOf (idxOf σ) < z₂)) : ℝ) * T)
                (refFlag (decide (cutOf (idxOf σ) < z₂))) := by
            rcases h2.2 with ⟨_, hhi, _⟩ | ⟨hlo, hhi, _, ht⟩
            · linarith [min_le_left (1 / 2 + pOf z₂ (idxOf σ)) (1 / 2 + slopeOf (idxOf σ) * z₂)]
            · exact ⟨by linarith, by linarith, inTrimTower_subset_inTower hδ0 d _ _ ht⟩
          have h3D : pOf z₃ (idxOf σ) < x₃ 0 - 1 / 10 - (σ : ℝ) * Lshift ∧
              x₃ 0 - 1 / 10 - (σ : ℝ) * Lshift < min (1 / 2 + pOf z₃ (idxOf σ)) (1 / 2 + slopeOf (idxOf σ) * z₃) ∧
              tailVec x₃ ∈ inTower d
                (2 * W * (x₃ 0 - 1 / 10 - 1 / 6) + G * (z₃ + (σ : ℝ) * T) -
                  (dirFlag (decide (cutOf (idxOf σ) < z₃)) : ℝ) * T)
                (dirFlag (decide (cutOf (idxOf σ) < z₃))) := by
            rcases h3.2 with ⟨hlo, hhi, ht⟩ | ⟨hlo, _, _, _⟩
            · exact ⟨by linarith, by linarith, inTrimTower_subset_inTower hδ0 d _ _ ht⟩
            · linarith
          exact corollary3_reflected_triple_excluded hz1 hz2 hz3 hact1 hact3 hzap hcarry1
            (fun j => hint j.succ) h1D.1 h1D.2.1 h2R.1 h2R.2.1 h3D.1 h3D.2.1 h1D.2.2 h2R.2.2 h3D.2.2
        · -- Case m = 0: split on |Y₁ - Y₃| ≥ η₀ vs |Y₁ - Y₃| < η₀!
          rw [Int.cast_zero] at hsq_id hY_carry
          have hY_def : Y₁ ^ 2 + Y₃ ^ 2 - 2 * Y₂ ^ 2 = 1 / 2 * (Y₁ - Y₃) ^ 2 := by linarith
          by_cases hsep : η₀ ≤ |Y₁ - Y₃|
          · -- Subcase A: Large first-coordinate separation pays for entire tail!
            have hYsq_ge : η₀ ^ 2 / 2 ≤ Y₁ ^ 2 + Y₃ ^ 2 - 2 * Y₂ ^ 2 := by
              have h1' : η₀ ^ 2 ≤ |Y₁ - Y₃| ^ 2 := pow_le_pow_left₀ hη₀.le hsep 2
              rw [sq_abs] at h1'; linarith
            have htail_ge : -(η₀ ^ 2 / 4) ≤
                ρ * tailVal z₁ σ x₁ + ρ * tailVal z₃ σ x₃ - 2 * (ρ * tailVal z₂ σ x₂) := by
              linarith [le_trans hρ_tail (min_le_right _ _)]
            have hc_le : c_new ≤ η₀ ^ 2 / (4 * D) :=
              le_trans (min_le_left _ _) (min_le_right _ _)
            have hbound : c_new * D ≤ η₀ ^ 2 / 4 := by
              have h1' := mul_le_mul_of_nonneg_right hc_le hDpos.le
              have h2' : η₀ ^ 2 / (4 * D) * D = η₀ ^ 2 / 4 := by field_simp [hDpos.ne']
              linarith
            have hgoal_le : c_new * ∑ j : Fin (d + 2),
                (((2 ^ (d + 1) : ℕ) : ℝ) * (x₁ j - x₃ j) -
                  round (((2 ^ (d + 1) : ℕ) : ℝ) * (x₁ j - x₃ j))) ^ 2 ≤ c_new * D :=
              mul_le_mul_of_nonneg_left hsum_le_D hc_new.le
            change _ ≤ (Y₁ ^ 2 + ρ * tailVal z₁ σ x₁) + (Y₃ ^ 2 + ρ * tailVal z₃ σ x₃) -
              2 * (Y₂ ^ 2 + ρ * tailVal z₂ σ x₂)
            linarith
          · -- Subcase B: |Y₁ - Y₃| < η₀ ⇒ same branch AND |z₁' - z₃'| < ηd ⇒ apply IH!
            have hYlt : |Y₁ - Y₃| < η₀ := not_le.mp hsep
            have hYδ : |Y₁ - Y₃| < δ / 2 := lt_of_lt_of_le hYlt (min_le_left (δ / 2) (ηd / (8 * W)))
            have hY12 : |Y₁ - Y₂| < δ / 4 := by
              have heq : Y₁ - Y₂ = (Y₁ - Y₃) / 2 := by linarith only [hY_carry]
              rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              linarith only [hYδ]
            have hY32 : |Y₃ - Y₂| < δ / 4 := by
              have heq : Y₃ - Y₂ = -(Y₁ - Y₃) / 2 := by linarith only [hY_carry]
              rw [heq, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              linarith only [hYδ]
            have hp12 : |pOf z₁ (idxOf σ) - pOf z₂ (idxOf σ)| < δ / 4 :=
              lt_of_le_of_lt (pOf_lipschitz_same_side (idxOf σ) hside12) hz12
            have hp32 : |pOf z₃ (idxOf σ) - pOf z₂ (idxOf σ)| < δ / 4 :=
              lt_of_le_of_lt (pOf_lipschitz_same_side (idxOf σ) hside32) hz32
            rw [abs_lt] at hY12 hY32 hp12 hp32
            -- Coordinate 0 contribution:
            have hcoord0 : c_new * (((2 ^ (d + 1) : ℕ) : ℝ) * (x₁ 0 - x₃ 0) -
                round (((2 ^ (d + 1) : ℕ) : ℝ) * (x₁ 0 - x₃ 0))) ^ 2 ≤ 1 / 2 * (Y₁ - Y₃) ^ 2 := by
              have hc0 : c_new ≤ 1 / (2 * ((2 ^ (d + 1) : ℕ) : ℝ) ^ 2) :=
                le_trans (min_le_right _ _) (min_le_left _ _)
              have hsq := sq_torusDist_pow_le (c := 2 ^ (d + 1)) (x₁ 0 - x₃ 0)
              have hYeq : x₁ 0 - x₃ 0 = Y₁ - Y₃ := by dsimp only [Y₁, Y₃]; ring
              rw [hYeq] at hsq
              have hmul := mul_le_mul_of_nonneg_left hsq hc_new.le
              have hpos2 : (0 : ℝ) < ((2 ^ (d + 1) : ℕ) : ℝ) ^ 2 := by positivity
              have hc_mul : c_new * ((2 ^ (d + 1) : ℕ) : ℝ) ^ 2 ≤ 1 / 2 := by
                have := mul_le_mul_of_nonneg_right hc0 hpos2.le
                have hsimp : 1 / (2 * ((2 ^ (d + 1) : ℕ) : ℝ) ^ 2) * ((2 ^ (d + 1) : ℕ) : ℝ) ^ 2 = 1 / 2 := by
                  field_simp [hpos2.ne']
                linarith only [this, hsimp]
              rw [hYeq]
              calc c_new * (((2 ^ (d + 1) : ℕ) : ℝ) * (Y₁ - Y₃) -
                    round (((2 ^ (d + 1) : ℕ) : ℝ) * (Y₁ - Y₃))) ^ 2
                  ≤ c_new * (((2 ^ (d + 1) : ℕ) : ℝ) ^ 2 * (Y₁ - Y₃) ^ 2) := hmul
                _ = (c_new * ((2 ^ (d + 1) : ℕ) : ℝ) ^ 2) * (Y₁ - Y₃) ^ 2 := by ring
                _ ≤ (1 / 2) * (Y₁ - Y₃) ^ 2 := mul_le_mul_of_nonneg_right hc_mul (sq_nonneg _)
            -- Split on branch of x₂ (which forces x₁ and x₃ to take the exact same branch!)
            rcases h2.2 with ⟨h2lo, h2hi, h2t⟩ | ⟨h2lo, h2hi, _, h2t⟩
            · -- All three DIRECT!
              have h2loY : pOf z₂ (idxOf σ) + δ ≤ Y₂ - (σ : ℝ) * Lshift := h2lo
              have h2hiY : Y₂ - (σ : ℝ) * Lshift ≤ min (1 / 2 + pOf z₂ (idxOf σ)) (1 / 2 + slopeOf (idxOf σ) * z₂) - δ := h2hi
              have hy2_le : Y₂ - (σ : ℝ) * Lshift ≤ 1 / 2 + pOf z₂ (idxOf σ) - δ :=
                le_trans h2hiY (sub_le_sub_right (min_le_left _ _) δ)
              have hy1_lt : Y₁ - (σ : ℝ) * Lshift < 1 / 2 + pOf z₁ (idxOf σ) := by
                linarith only [hy2_le, hY12.2, hp12.1, hδ0]
              have hy3_lt : Y₃ - (σ : ℝ) * Lshift < 1 / 2 + pOf z₃ (idxOf σ) := by
                linarith only [hy2_le, hY32.2, hp32.1, hδ0]
              have h1D : pOf z₁ (idxOf σ) + δ ≤ Y₁ - (σ : ℝ) * Lshift ∧
                  Y₁ - (σ : ℝ) * Lshift ≤ min (1 / 2 + pOf z₁ (idxOf σ)) (1 / 2 + slopeOf (idxOf σ) * z₁) - δ ∧
                  tailVec x₁ ∈ inTrimTower δ d
                    (2 * W * (Y₁ - 1 / 6) + G * (z₁ + (σ : ℝ) * T) -
                      (dirFlag (decide (cutOf (idxOf σ) < z₁)) : ℝ) * T)
                    (dirFlag (decide (cutOf (idxOf σ) < z₁))) := by
                rcases h1.2 with hD | ⟨hRlo, _, _, _⟩
                · exact hD
                · change 1 / 2 + pOf z₁ (idxOf σ) + δ ≤ Y₁ - (σ : ℝ) * Lshift at hRlo
                  linarith only [hRlo, hy1_lt, hδ0]
              have h3D : pOf z₃ (idxOf σ) + δ ≤ Y₃ - (σ : ℝ) * Lshift ∧
                  Y₃ - (σ : ℝ) * Lshift ≤ min (1 / 2 + pOf z₃ (idxOf σ)) (1 / 2 + slopeOf (idxOf σ) * z₃) - δ ∧
                  tailVec x₃ ∈ inTrimTower δ d
                    (2 * W * (Y₃ - 1 / 6) + G * (z₃ + (σ : ℝ) * T) -
                      (dirFlag (decide (cutOf (idxOf σ) < z₃)) : ℝ) * T)
                    (dirFlag (decide (cutOf (idxOf σ) < z₃))) := by
                rcases h3.2 with hD | ⟨hRlo, _, _, _⟩
                · exact hD
                · change 1 / 2 + pOf z₃ (idxOf σ) + δ ≤ Y₃ - (σ : ℝ) * Lshift at hRlo
                  linarith only [hRlo, hy3_lt, hδ0]
              have hc1' := (child_z_in_I_state_dir (σ := σ) (Y := Y₁) hz1 (by linarith only [h1D.1, hδ0]) (by linarith only [h1D.2.1, hδ0])).1
              have hc2' := (child_z_in_I_state_dir (σ := σ) (Y := Y₂) hz2 (by linarith only [h2loY, hδ0]) (by linarith only [h2hiY, hδ0])).1
              have hc3' := (child_z_in_I_state_dir (σ := σ) (Y := Y₃) hz3 (by linarith only [h3D.1, hδ0]) (by linarith only [h3D.2.1, hδ0])).1
              set σ' : ℤ := dirFlag (decide (cutOf (idxOf σ) < z₂))
              have hσ' : isValidFlag σ' := dirFlag_valid _
              set z₁' := 2 * W * (Y₁ - 1 / 6) + G * (z₁ + (σ : ℝ) * T) - (σ' : ℝ) * T
              set z₂' := 2 * W * (Y₂ - 1 / 6) + G * (z₂ + (σ : ℝ) * T) - (σ' : ℝ) * T
              set z₃' := 2 * W * (Y₃ - 1 / 6) + G * (z₃ + (σ : ℝ) * T) - (σ' : ℝ) * T
              have h1t' : tailVec x₁ ∈ inTrimTower δ d z₁' σ' := by
                have := h1D.2.2; rwa [hact1] at this
              have h3t' : tailVec x₃ ∈ inTrimTower δ d z₃' σ' := by
                have := h3D.2.2; rwa [hact3] at this
              have hz1'_in : -(3 / 8 : ℝ) ≤ z₁' ∧ z₁' ≤ 5 / 8 := by rwa [hact1] at hc1'
              have hz3'_in : -(3 / 8 : ℝ) ≤ z₃' ∧ z₃' ≤ 5 / 8 := by rwa [hact3] at hc3'
              have hzap' : z₁' + z₃' = 2 * z₂' := by
                dsimp only [z₁', z₂', z₃']; linear_combination 2 * W * hY_carry + G * hzap
              have hzdist' : |z₁' - z₃'| < ηd := by
                have hdiff : z₁' - z₃' = 2 * W * (Y₁ - Y₃) + G * (z₁ - z₃) := by
                  dsimp only [z₁', z₃']; ring
                rw [hdiff]
                have hWpos : 0 < 2 * W := by unfold W; norm_num
                have hWne : W ≠ 0 := by unfold W; norm_num
                have h1' : |2 * W * (Y₁ - Y₃)| < ηd / 4 := by
                  rw [abs_mul, abs_of_pos hWpos]
                  have hYle : |Y₁ - Y₃| < ηd / (8 * W) := lt_of_lt_of_le hYlt (min_le_right _ _)
                  have hmul := mul_lt_mul_of_pos_left hYle hWpos
                  have hsimp : 2 * W * (ηd / (8 * W)) = ηd / 4 := by field_simp [hWne]; ring
                  linarith only [hmul, hsimp]
                have h2' : |G * (z₁ - z₃)| < ηd / 4 := by
                  rw [abs_mul, show |G| = 1 / 6 by unfold G; norm_num]
                  have hzle : |z₁ - z₃| < ηd / 2 := lt_of_lt_of_le hzdist (min_le_right _ _)
                  linarith only [hzle, hηd]
                linarith only [h1', h2', hηd, abs_add_le (2 * W * (Y₁ - Y₃)) (G * (z₁ - z₃))]
              have hIH := hFineq z₁' z₂' z₃' σ' (tailVec x₁) (tailVec x₂) (tailVec x₃)
                hz1'_in hc2' hz3'_in hσ' hzap' hzdist' h1t' h2t h3t' (fun j => hint j.succ)
              have hy2_lt : Y₂ - (σ : ℝ) * Lshift < 1 / 2 + pOf z₂ (idxOf σ) := by linarith only [hy2_le, hδ0]
              have htv1 : tailVal z₁ σ x₁ = Fd z₁' σ' (tailVec x₁) := by
                dsimp only [tailVal, z₁', σ']; rw [if_pos hy1_lt, hact1]
              have htv2 : tailVal z₂ σ x₂ = Fd z₂' σ' (tailVec x₂) := by
                dsimp only [tailVal, z₂', σ']; rw [if_pos hy2_lt]
              have htv3 : tailVal z₃ σ x₃ = Fd z₃' σ' (tailVec x₃) := by
                dsimp only [tailVal, z₃', σ']; rw [if_pos hy3_lt, hact3]
              have htail_sum :
                  c_new * ∑ j : Fin (d + 1),
                    (((2 ^ (d + 1) : ℕ) : ℝ) * (x₁ j.succ - x₃ j.succ) -
                      round (((2 ^ (d + 1) : ℕ) : ℝ) * (x₁ j.succ - x₃ j.succ))) ^ 2
                  ≤ ρ * (Fd z₁' σ' (tailVec x₁) + Fd z₃' σ' (tailVec x₃) - 2 * Fd z₂' σ' (tailVec x₂)) := by
                have hstep : ∑ j : Fin (d + 1),
                    (((2 ^ (d + 1) : ℕ) : ℝ) * (x₁ j.succ - x₃ j.succ) -
                      round (((2 ^ (d + 1) : ℕ) : ℝ) * (x₁ j.succ - x₃ j.succ))) ^ 2
                    ≤ 4 * ∑ j : Fin (d + 1),
                    (((2 ^ d : ℕ) : ℝ) * (tailVec x₁ j - tailVec x₃ j) -
                      round (((2 ^ d : ℕ) : ℝ) * (tailVec x₁ j - tailVec x₃ j))) ^ 2 := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_le_sum fun j _ => ?_
                  have heq : ((2 ^ (d + 1) : ℕ) : ℝ) * (x₁ j.succ - x₃ j.succ) =
                      2 * (((2 ^ d : ℕ) : ℝ) * (tailVec x₁ j - tailVec x₃ j)) := by
                    rw [pow_succ]; push_cast; simp only [tailVec]; ring
                  rw [heq]; exact sq_torusDist_double_le _
                have hmul1 := mul_le_mul_of_nonneg_left hstep hc_new.le
                have hc4 : 4 * c_new ≤ ρ * cd := by
                  have hle : c_new ≤ ρ * cd / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
                  linarith only [hle]
                have hsnn : 0 ≤ ∑ j : Fin (d + 1),
                    (((2 ^ d : ℕ) : ℝ) * (tailVec x₁ j - tailVec x₃ j) -
                      round (((2 ^ d : ℕ) : ℝ) * (tailVec x₁ j - tailVec x₃ j))) ^ 2 :=
                  Finset.sum_nonneg fun _ _ => sq_nonneg _
                have hmul2 := mul_le_mul_of_nonneg_left hIH hρ.le
                calc c_new * ∑ j : Fin (d + 1),
                      (((2 ^ (d + 1) : ℕ) : ℝ) * (x₁ j.succ - x₃ j.succ) -
                        round (((2 ^ (d + 1) : ℕ) : ℝ) * (x₁ j.succ - x₃ j.succ))) ^ 2
                    ≤ c_new * (4 * ∑ j : Fin (d + 1),
                        (((2 ^ d : ℕ) : ℝ) * (tailVec x₁ j - tailVec x₃ j) -
                          round (((2 ^ d : ℕ) : ℝ) * (tailVec x₁ j - tailVec x₃ j))) ^ 2) := hmul1
                  _ = (4 * c_new) * ∑ j : Fin (d + 1),
                        (((2 ^ d : ℕ) : ℝ) * (tailVec x₁ j - tailVec x₃ j) -
                          round (((2 ^ d : ℕ) : ℝ) * (tailVec x₁ j - tailVec x₃ j))) ^ 2 := by ring
                  _ ≤ (ρ * cd) * ∑ j : Fin (d + 1),
                        (((2 ^ d : ℕ) : ℝ) * (tailVec x₁ j - tailVec x₃ j) -
                          round (((2 ^ d : ℕ) : ℝ) * (tailVec x₁ j - tailVec x₃ j))) ^ 2 :=
                        mul_le_mul_of_nonneg_right hc4 hsnn
                  _ = ρ * (cd * ∑ j : Fin (d + 1),
                        (((2 ^ d : ℕ) : ℝ) * (tailVec x₁ j - tailVec x₃ j) -
                          round (((2 ^ d : ℕ) : ℝ) * (tailVec x₁ j - tailVec x₃ j))) ^ 2) := by ring
                  _ ≤ ρ * (Fd z₁' σ' (tailVec x₁) + Fd z₃' σ' (tailVec x₃) - 2 * Fd z₂' σ' (tailVec x₂)) := hmul2
              rw [Fin.sum_univ_succ, mul_add]
              change _ ≤ (Y₁ ^ 2 + ρ * tailVal z₁ σ x₁) + (Y₃ ^ 2 + ρ * tailVal z₃ σ x₃) -
                2 * (Y₂ ^ 2 + ρ * tailVal z₂ σ x₂)
              rw [htv1, htv2, htv3]
              linarith only [hcoord0, htail_sum, hY_def]
            · -- All three REFLECTED!
              have h2loY : 1 / 2 + pOf z₂ (idxOf σ) + δ ≤ Y₂ - (σ : ℝ) * Lshift := h2lo
              have h2hiY : Y₂ - (σ : ℝ) * Lshift ≤ min (3 / 4 + pOf z₂ (idxOf σ)) (1 / 2 + slopeOf (idxOf σ) * z₂) - δ := h2hi
              have hy1_gt : 1 / 2 + pOf z₁ (idxOf σ) < Y₁ - (σ : ℝ) * Lshift := by
                linarith only [h2loY, hY12.1, hp12.2, hδ0]
              have hy3_gt : 1 / 2 + pOf z₃ (idxOf σ) < Y₃ - (σ : ℝ) * Lshift := by
                linarith only [h2loY, hY32.1, hp32.2, hδ0]
              have h1R : 1 / 2 + pOf z₁ (idxOf σ) + δ ≤ Y₁ - (σ : ℝ) * Lshift ∧
                  Y₁ - (σ : ℝ) * Lshift ≤ min (3 / 4 + pOf z₁ (idxOf σ)) (1 / 2 + slopeOf (idxOf σ) * z₁) - δ ∧
                  reflTail (tailVec x₁) ∈ inTrimTower δ d
                    (-2 * (2 * W * (Y₁ - 2 / 3) + G * (z₁ + (σ : ℝ) * T)) -
                      (refFlag (decide (cutOf (idxOf σ) < z₁)) : ℝ) * T)
                    (refFlag (decide (cutOf (idxOf σ) < z₁))) := by
                rcases h1.2 with ⟨_, hDhi, _⟩ | ⟨hlo, hhi, _, ht⟩
                · change Y₁ - (σ : ℝ) * Lshift ≤ min (1 / 2 + pOf z₁ (idxOf σ)) (1 / 2 + slopeOf (idxOf σ) * z₁) - δ at hDhi
                  linarith only [hDhi, hy1_gt, hδ0, min_le_left (1 / 2 + pOf z₁ (idxOf σ)) (1 / 2 + slopeOf (idxOf σ) * z₁)]
                · exact ⟨hlo, hhi, ht⟩
              have h3R : 1 / 2 + pOf z₃ (idxOf σ) + δ ≤ Y₃ - (σ : ℝ) * Lshift ∧
                  Y₃ - (σ : ℝ) * Lshift ≤ min (3 / 4 + pOf z₃ (idxOf σ)) (1 / 2 + slopeOf (idxOf σ) * z₃) - δ ∧
                  reflTail (tailVec x₃) ∈ inTrimTower δ d
                    (-2 * (2 * W * (Y₃ - 2 / 3) + G * (z₃ + (σ : ℝ) * T)) -
                      (refFlag (decide (cutOf (idxOf σ) < z₃)) : ℝ) * T)
                    (refFlag (decide (cutOf (idxOf σ) < z₃))) := by
                rcases h3.2 with ⟨_, hDhi, _⟩ | ⟨hlo, hhi, _, ht⟩
                · change Y₃ - (σ : ℝ) * Lshift ≤ min (1 / 2 + pOf z₃ (idxOf σ)) (1 / 2 + slopeOf (idxOf σ) * z₃) - δ at hDhi
                  linarith only [hDhi, hy3_gt, hδ0, min_le_left (1 / 2 + pOf z₃ (idxOf σ)) (1 / 2 + slopeOf (idxOf σ) * z₃)]
                · exact ⟨hlo, hhi, ht⟩
              have hc1' := (child_z_in_I_state_ref (σ := σ) (Y := Y₁) hz1 (by linarith only [h1R.1, hδ0]) (by linarith only [h1R.2.1, hδ0])).1
              have hc2' := (child_z_in_I_state_ref (σ := σ) (Y := Y₂) hz2 (by linarith only [h2loY, hδ0]) (by linarith only [h2hiY, hδ0])).1
              have hc3' := (child_z_in_I_state_ref (σ := σ) (Y := Y₃) hz3 (by linarith only [h3R.1, hδ0]) (by linarith only [h3R.2.1, hδ0])).1
              set σ' : ℤ := refFlag (decide (cutOf (idxOf σ) < z₂))
              have hσ' : isValidFlag σ' := refFlag_valid _
              set z₁' := -2 * (2 * W * (Y₁ - 2 / 3) + G * (z₁ + (σ : ℝ) * T)) - (σ' : ℝ) * T
              set z₂' := -2 * (2 * W * (Y₂ - 2 / 3) + G * (z₂ + (σ : ℝ) * T)) - (σ' : ℝ) * T
              set z₃' := -2 * (2 * W * (Y₃ - 2 / 3) + G * (z₃ + (σ : ℝ) * T)) - (σ' : ℝ) * T
              have h1t' : reflTail (tailVec x₁) ∈ inTrimTower δ d z₁' σ' := by
                have := h1R.2.2; rwa [hact1] at this
              have h3t' : reflTail (tailVec x₃) ∈ inTrimTower δ d z₃' σ' := by
                have := h3R.2.2; rwa [hact3] at this
              have hz1'_in : -(3 / 8 : ℝ) ≤ z₁' ∧ z₁' ≤ 5 / 8 := by rwa [hact1] at hc1'
              have hz3'_in : -(3 / 8 : ℝ) ≤ z₃' ∧ z₃' ≤ 5 / 8 := by rwa [hact3] at hc3'
              have hzap' : z₁' + z₃' = 2 * z₂' := by
                dsimp only [z₁', z₂', z₃']; linear_combination (-4 * W) * hY_carry + (-2 * G) * hzap
              have hzdist' : |z₁' - z₃'| < ηd := by
                have hdiff : z₁' - z₃' = (-4 * W) * (Y₁ - Y₃) + (-2 * G) * (z₁ - z₃) := by
                  dsimp only [z₁', z₃']; ring
                rw [hdiff]
                have h4Wpos : 0 < 4 * W := by unfold W; norm_num
                have hWne : W ≠ 0 := by unfold W; norm_num
                have h1' : |(-4 * W) * (Y₁ - Y₃)| < ηd / 2 := by
                  rw [abs_mul, show |(-4 : ℝ) * W| = 4 * W by
                    rw [show (-4 : ℝ) * W = -(4 * W) by ring, abs_neg, abs_of_pos h4Wpos]]
                  have hYle : |Y₁ - Y₃| < ηd / (8 * W) := lt_of_lt_of_le hYlt (min_le_right _ _)
                  have hmul := mul_lt_mul_of_pos_left hYle h4Wpos
                  have hsimp : 4 * W * (ηd / (8 * W)) = ηd / 2 := by field_simp [hWne]; ring
                  linarith only [hmul, hsimp]
                have h2' : |(-2 * G) * (z₁ - z₃)| < ηd / 2 := by
                  rw [abs_mul, show |-2 * G| = 1 / 3 by unfold G; norm_num]
                  have hzle : |z₁ - z₃| < ηd / 2 := lt_of_lt_of_le hzdist (min_le_right _ _)
                  linarith only [hzle, hηd]
                linarith only [h1', h2', abs_add_le ((-4 * W) * (Y₁ - Y₃)) ((-2 * G) * (z₁ - z₃))]
              have href_ap : ∀ j : Fin (d + 1), ∃ e : ℤ,
                  reflTail (tailVec x₁) j + reflTail (tailVec x₃) j - 2 * reflTail (tailVec x₂) j = e := by
                intro j
                obtain ⟨e, he⟩ := hint j.succ
                refine ⟨-2 * e - ⌊4 / 5 - 2 * tailVec x₁ j⌋ - ⌊4 / 5 - 2 * tailVec x₃ j⌋ +
                  2 * ⌊4 / 5 - 2 * tailVec x₂ j⌋, ?_⟩
                change (4 / 5 - 2 * x₁ j.succ - (⌊4 / 5 - 2 * x₁ j.succ⌋ : ℤ)) +
                  (4 / 5 - 2 * x₃ j.succ - (⌊4 / 5 - 2 * x₃ j.succ⌋ : ℤ)) -
                  2 * (4 / 5 - 2 * x₂ j.succ - (⌊4 / 5 - 2 * x₂ j.succ⌋ : ℤ)) = _
                simp only [tailVec]; push_cast; linarith only [he]
              have hIH := hFineq z₁' z₂' z₃' σ' (reflTail (tailVec x₁)) (reflTail (tailVec x₂))
                (reflTail (tailVec x₃)) hz1'_in hc2' hz3'_in hσ' hzap' hzdist' h1t' h2t h3t' href_ap
              have hy2_ge : ¬ (Y₂ - (σ : ℝ) * Lshift < 1 / 2 + pOf z₂ (idxOf σ)) := by linarith only [h2loY, hδ0]
              have htv1 : tailVal z₁ σ x₁ = Fd z₁' σ' (reflTail (tailVec x₁)) := by
                dsimp only [tailVal, z₁', σ']; rw [if_neg (not_lt.mpr hy1_gt.le), hact1]
              have htv2 : tailVal z₂ σ x₂ = Fd z₂' σ' (reflTail (tailVec x₂)) := by
                dsimp only [tailVal, z₂', σ']; rw [if_neg hy2_ge]
              have htv3 : tailVal z₃ σ x₃ = Fd z₃' σ' (reflTail (tailVec x₃)) := by
                dsimp only [tailVal, z₃', σ']; rw [if_neg (not_lt.mpr hy3_gt.le), hact3]
              have htail_sum :
                  c_new * ∑ j : Fin (d + 1),
                    (((2 ^ (d + 1) : ℕ) : ℝ) * (x₁ j.succ - x₃ j.succ) -
                      round (((2 ^ (d + 1) : ℕ) : ℝ) * (x₁ j.succ - x₃ j.succ))) ^ 2
                  ≤ ρ * (Fd z₁' σ' (reflTail (tailVec x₁)) + Fd z₃' σ' (reflTail (tailVec x₃)) -
                      2 * Fd z₂' σ' (reflTail (tailVec x₂))) := by
                have hstep : ∑ j : Fin (d + 1),
                    (((2 ^ (d + 1) : ℕ) : ℝ) * (x₁ j.succ - x₃ j.succ) -
                      round (((2 ^ (d + 1) : ℕ) : ℝ) * (x₁ j.succ - x₃ j.succ))) ^ 2
                    = ∑ j : Fin (d + 1),
                    (((2 ^ d : ℕ) : ℝ) * (reflTail (tailVec x₁) j - reflTail (tailVec x₃) j) -
                      round (((2 ^ d : ℕ) : ℝ) * (reflTail (tailVec x₁) j - reflTail (tailVec x₃) j))) ^ 2 := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [← sq_torusDist_neg (((2 ^ (d + 1) : ℕ) : ℝ) * (x₁ j.succ - x₃ j.succ))]
                  apply sq_torusDist_congr
                  refine ⟨((2 ^ d : ℕ) : ℤ) * (⌊4 / 5 - 2 * tailVec x₁ j⌋ - ⌊4 / 5 - 2 * tailVec x₃ j⌋), ?_⟩
                  change -(((2 ^ (d + 1) : ℕ) : ℝ) * (x₁ j.succ - x₃ j.succ)) -
                    ((2 ^ d : ℕ) : ℝ) * ((4 / 5 - 2 * x₁ j.succ - (⌊4 / 5 - 2 * x₁ j.succ⌋ : ℤ)) -
                      (4 / 5 - 2 * x₃ j.succ - (⌊4 / 5 - 2 * x₃ j.succ⌋ : ℤ))) = _
                  rw [pow_succ]; push_cast; simp only [tailVec]; ring
                rw [hstep]
                have hc1 : c_new ≤ ρ * cd := by
                  have hle : c_new ≤ ρ * cd / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
                  have hpos : 0 < ρ * cd := mul_pos hρ hcd
                  linarith only [hle, hpos]
                have hsnn : 0 ≤ ∑ j : Fin (d + 1),
                    (((2 ^ d : ℕ) : ℝ) * (reflTail (tailVec x₁) j - reflTail (tailVec x₃) j) -
                      round (((2 ^ d : ℕ) : ℝ) * (reflTail (tailVec x₁) j - reflTail (tailVec x₃) j))) ^ 2 :=
                  Finset.sum_nonneg fun _ _ => sq_nonneg _
                have hmul2 := mul_le_mul_of_nonneg_left hIH hρ.le
                calc c_new * ∑ j : Fin (d + 1),
                      (((2 ^ d : ℕ) : ℝ) * (reflTail (tailVec x₁) j - reflTail (tailVec x₃) j) -
                        round (((2 ^ d : ℕ) : ℝ) * (reflTail (tailVec x₁) j - reflTail (tailVec x₃) j))) ^ 2
                    ≤ (ρ * cd) * ∑ j : Fin (d + 1),
                        (((2 ^ d : ℕ) : ℝ) * (reflTail (tailVec x₁) j - reflTail (tailVec x₃) j) -
                          round (((2 ^ d : ℕ) : ℝ) * (reflTail (tailVec x₁) j - reflTail (tailVec x₃) j))) ^ 2 :=
                      mul_le_mul_of_nonneg_right hc1 hsnn
                  _ = ρ * (cd * ∑ j : Fin (d + 1),
                        (((2 ^ d : ℕ) : ℝ) * (reflTail (tailVec x₁) j - reflTail (tailVec x₃) j) -
                          round (((2 ^ d : ℕ) : ℝ) * (reflTail (tailVec x₁) j - reflTail (tailVec x₃) j))) ^ 2) := by ring
                  _ ≤ ρ * (Fd z₁' σ' (reflTail (tailVec x₁)) + Fd z₃' σ' (reflTail (tailVec x₃)) -
                        2 * Fd z₂' σ' (reflTail (tailVec x₂))) := hmul2
              rw [Fin.sum_univ_succ, mul_add]
              change _ ≤ (Y₁ ^ 2 + ρ * tailVal z₁ σ x₁) + (Y₃ ^ 2 + ρ * tailVal z₃ σ x₃) -
                2 * (Y₂ ^ 2 + ρ * tailVal z₂ σ x₂)
              rw [htv1, htv2, htv3]
              linarith only [hcoord0, htail_sum, hY_def]
        · -- Case m = +1: Y₁² + Y₃² - 2 Y₂² ≥ 46/100, easily beats 4 ρ Md ≤ 1/10!
          rw [Int.cast_one] at hsq_id
          have hY2_gt : -(2 : ℝ) * Lshift < Y₂ := by
            have hp0 := pOf_nonneg (idxOf σ) hz2.1
            have hσ_lo : (-2 : ℝ) ≤ (σ : ℝ) := by rcases hσ with rfl | rfl | rfl <;> norm_num
            have hLs := Lshift_bounds.1
            dsimp only [Y₂]
            rcases h2.2 with ⟨hlo, _, _⟩ | ⟨hlo, _, _, _⟩ <;> nlinarith
          have hY_def : 46 / 100 < Y₁ ^ 2 + Y₃ ^ 2 - 2 * Y₂ ^ 2 := by
            have hLs := Lshift_bounds.2
            have hsq0 : 0 ≤ (Y₁ - Y₃) ^ 2 := sq_nonneg _
            nlinarith
          have htail_ge : -(1 / 10 : ℝ) ≤
              ρ * tailVal z₁ σ x₁ + ρ * tailVal z₃ σ x₃ - 2 * (ρ * tailVal z₂ σ x₂) := by
            linarith [le_trans hρ_tail (min_le_left _ _)]
          have hc_le : c_new ≤ 3 / 10 / D :=
            le_trans (min_le_left _ _) (min_le_left _ _)
          have hbound : c_new * D ≤ 3 / 10 := by
            have := mul_le_mul_of_nonneg_right hc_le hDpos.le
            rwa [div_mul_cancel₀ _ hDpos.ne'] at this
          have hgoal_le : c_new * ∑ j : Fin (d + 2),
              (((2 ^ (d + 1) : ℕ) : ℝ) * (x₁ j - x₃ j) -
                round (((2 ^ (d + 1) : ℕ) : ℝ) * (x₁ j - x₃ j))) ^ 2 ≤ c_new * D :=
            mul_le_mul_of_nonneg_left hsum_le_D hc_new.le
          change _ ≤ (Y₁ ^ 2 + ρ * tailVal z₁ σ x₁) + (Y₃ ^ 2 + ρ * tailVal z₃ σ x₃) -
            2 * (Y₂ ^ 2 + ρ * tailVal z₂ σ x₂)
          linarith

/-- **Root Corollary:** For every `d : ℕ` and every `0 < δ < 1/100`, the trimmed root tower
`inTrimTower δ d 0 0 ⊆ [0, 1)^(d + 1)` admits an explicit bounded measurable potential making it
an `IsLatticeBlock (2 ^ d)`. -/
theorem exists_trimTower_isLatticeBlock {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 100) (d : ℕ) :
    ∃ f : (Fin (d + 1) → ℝ) → ℝ, IsLatticeBlock (2 ^ d) (inTrimTower δ d 0 0) f := by
  obtain ⟨η, c, M, F, hη, hc, hM, hmeas, hbdd, hineq⟩ :=
    exists_trimTower_potential_family hδ0 hδ1 d
  refine ⟨fun x => F 0 0 x / c, ?_⟩
  refine {
    subset := (inTrimTower_subset_inTower hδ0 d 0 0).trans
      (inTower_subset_unitCube d 0 0 (by norm_num) (by norm_num) (Or.inl rfl))
    meas := measurableSet_inTrimTower δ d 0 0
    fmeas := ((hmeas 0).comp (measurable_const.prodMk measurable_id)).div_const c
    bdd := ⟨M / c, fun x hx => by
      rw [abs_div, abs_of_pos hc]
      exact div_le_div_of_nonneg_right (hbdd 0 0 x (by norm_num) (by norm_num) (Or.inl rfl) hx) hc.le⟩
    ineq := fun x hx y hy z hz hint => by
      have h := hineq 0 0 0 0 x y z (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl)
        (by norm_num) (by simpa using hη) hx hy hz hint
      have hdiv := div_le_div_of_nonneg_right h hc.le
      rw [mul_div_cancel_left₀ _ hc.ne'] at hdiv
      have heq : (F 0 0 x + F 0 0 z - 2 * F 0 0 y) / c = F 0 0 x / c + F 0 0 z / c - 2 * (F 0 0 y / c) := by
        ring
      linarith
  }

/-! ## Section 6. Exact Volume Operator Recursion & Linear Margin Stability -/

/-- Exact two-state positive linear integral operator `(T f)_i(z)` on `[-3/8, 5/8]` (zero outside). -/
noncomputable def towerOp (f : Bool → ℝ → ℝ) (i : Bool) (z : ℝ) : ℝ :=
  if -(3 / 8 : ℝ) ≤ z ∧ z ≤ 5 / 8 then
    if cutOf i < z then
      3 / (4 * W) * ∫ u in Ioo (-W / 3) (2 * W / 3), f true u
    else
      let s := slopeOf i * z
      let p := max 0 (min (s - 1 / 4) (-G * z / (2 * W)))
      let A := G * z + 2 * W * p - W / 3
      let B := A + W + 2 * W * min 0 s
      let E := -2 * A
      let D := E - 4 * W * max 0 (min (1 / 4) s)
      (1 / (2 * W)) * (∫ u in Ioo A B, f false u) + (1 / (4 * W)) * (∫ u in Ioo D E, f false u)
  else 0

/-- Iterate `towerOp` `d` times starting from `f`. -/
noncomputable def iterOp : ℕ → (Bool → ℝ → ℝ) → Bool → ℝ → ℝ
  | 0, f => f
  | d + 1, f => towerOp (iterOp d f)

lemma volume_eq_lintegral_headSlice {d : ℕ} {S : Set (Fin (d + 2) → ℝ)} (hS : MeasurableSet S) :
    volume S = ∫⁻ t : ℝ, volume {u : Fin (d + 1) → ℝ | Fin.cons t u ∈ S} := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 2) => ℝ) (0 : Fin (d + 2))
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (d + 2) => ℝ) (0 : Fin (d + 2))
  have hmp_symm : MeasurePreserving e.symm volume volume := hmp.symm e
  have hpre : volume (e.symm ⁻¹' S) = volume S := hmp_symm.measure_preimage hS.nullMeasurableSet
  rw [← hpre, Measure.volume_eq_prod, Measure.prod_apply (e.symm.measurable hS)]
  refine lintegral_congr fun t => ?_
  congr 1; ext u
  change e.symm (t, u) ∈ S ↔ Fin.cons t u ∈ S
  have hcons : e.symm (t, u) = Fin.cons t u := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [e]
    · intro j; simp [e]
  rw [hcons]

private theorem lintegral_affine_subst_pos {a b α β : ℝ} (hα : 0 < α) (hab : a ≤ b)
    (g : ℝ → ENNReal) (hg : Measurable g) :
    ∫⁻ t in Ioo a b, g (α * t + β) = ENNReal.ofReal (1 / α) * ∫⁻ u in Ioo (α * a + β) (α * b + β), g u := by
  let φ : ℝ → ℝ := fun t => α * t + β
  have hφ_meas : Measurable φ := (measurable_const.mul measurable_id).add_const β
  have hφ_eq : Measure.map φ (volume.restrict (Ioo a b)) =
      ENNReal.ofReal (1 / α) • volume.restrict (Ioo (α * a + β) (α * b + β)) := by
    ext s hs
    rw [Measure.map_apply hφ_meas hs, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply (hφ_meas hs), Measure.restrict_apply hs]
    have hpre : φ ⁻¹' s ∩ Ioo a b = φ ⁻¹' (s ∩ Ioo (α * a + β) (α * b + β)) := by
      ext t; simp only [φ, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo]
      constructor
      · rintro ⟨hs', h1, h2⟩; exact ⟨hs', by nlinarith, by nlinarith⟩
      · rintro ⟨hs', h1, h2⟩; exact ⟨hs', by nlinarith, by nlinarith⟩
    rw [hpre]
    have hcomp : φ ⁻¹' (s ∩ Ioo (α * a + β) (α * b + β)) =
        (fun t => α * t) ⁻¹' ((fun u => u + β) ⁻¹' (s ∩ Ioo (α * a + β) (α * b + β))) := rfl
    rw [hcomp, Real.volume_preimage_mul_left hα.ne', measure_preimage_add_right,
      abs_of_pos (inv_pos.mpr hα), one_div]
  have h1 := lintegral_map hg hφ_meas (μ := volume.restrict (Ioo a b))
  rw [hφ_eq, lintegral_smul_measure, smul_eq_mul] at h1
  exact h1.symm

private theorem lintegral_affine_subst_neg {a b α β : ℝ} (hα : 0 < α) (hab : a ≤ b)
    (g : ℝ → ENNReal) (hg : Measurable g) :
    ∫⁻ t in Ioo a b, g (-α * t + β) = ENNReal.ofReal (1 / α) * ∫⁻ u in Ioo (-α * b + β) (-α * a + β), g u := by
  let φ : ℝ → ℝ := fun t => -α * t + β
  have hφ_meas : Measurable φ := (measurable_const.mul measurable_id).add_const β
  have hφ_eq : Measure.map φ (volume.restrict (Ioo a b)) =
      ENNReal.ofReal (1 / α) • volume.restrict (Ioo (-α * b + β) (-α * a + β)) := by
    ext s hs
    rw [Measure.map_apply hφ_meas hs, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply (hφ_meas hs), Measure.restrict_apply hs]
    have hpre : φ ⁻¹' s ∩ Ioo a b = φ ⁻¹' (s ∩ Ioo (-α * b + β) (-α * a + β)) := by
      ext t; simp only [φ, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo]
      constructor
      · rintro ⟨hs', h1, h2⟩; exact ⟨hs', by nlinarith, by nlinarith⟩
      · rintro ⟨hs', h1, h2⟩; exact ⟨hs', by nlinarith, by nlinarith⟩
    rw [hpre]
    have hcomp : φ ⁻¹' (s ∩ Ioo (-α * b + β) (-α * a + β)) =
        (fun t => (-α) * t) ⁻¹' ((fun u => u + β) ⁻¹' (s ∩ Ioo (-α * b + β) (-α * a + β))) := rfl
    rw [hcomp, Real.volume_preimage_mul_left (neg_ne_zero.mpr hα.ne'), measure_preimage_add_right,
      inv_neg, abs_neg, abs_of_pos (inv_pos.mpr hα), one_div]
  have h1 := lintegral_map hg hφ_meas (μ := volume.restrict (Ioo a b))
  rw [hφ_eq, lintegral_smul_measure, smul_eq_mul] at h1
  exact h1.symm

/-- Measurability of `z ↦ (volume (inTower d z σ)).toReal` and `z ↦ volume (inTower d z σ)`. -/
theorem measurable_volume_inTower (d : ℕ) (σ : ℤ) :
    Measurable (fun z : ℝ => volume (inTower d z σ)) := by
  have hm := measurableSet_inTower_joint d σ
  have h := measurable_measure_prodMk_left (ν := volume) hm
  simpa using h

/-- **Exact Volume Recursion:** For every `d : ℕ`, `σ` valid, and `z ∈ [-3/8, 5/8]`:
1. `0 ≤ iterOp d (fun _ _ => 1 / 3) (idxOf σ) z ≤ 1`,
2. `volume (inTower d z σ) = ENNReal.ofReal (iterOp d (fun _ _ => 1 / 3) (idxOf σ) z)`,
3. `iterOp d (fun _ _ => 1 / 3) i` is measurable on `ℝ`. -/
theorem volume_inTower_eq :
    ∀ (d : ℕ),
      (∀ i : Bool, Measurable (iterOp d (fun _ _ => (1 / 3 : ℝ)) i)) ∧
      (∀ i : Bool, ∀ z : ℝ, -(3 / 8 : ℝ) ≤ z → z ≤ 5 / 8 →
        0 ≤ iterOp d (fun _ _ => (1 / 3 : ℝ)) i z ∧ iterOp d (fun _ _ => (1 / 3 : ℝ)) i z ≤ 1) ∧
      (∀ (σ : ℤ) (z : ℝ), isValidFlag σ → -(3 / 8 : ℝ) ≤ z → z ≤ 5 / 8 →
        volume (inTower d z σ) = ENNReal.ofReal (iterOp d (fun _ _ => (1 / 3 : ℝ)) (idxOf σ) z))
  | 0 => by
      dsimp only [iterOp]
      refine ⟨fun _ => measurable_const, fun _ _ _ _ => ⟨by norm_num, by norm_num⟩, ?_⟩
      intro σ z _ _ _
      let e := MeasurableEquiv.funUnique (Fin 1) ℝ
      have hmp : MeasurePreserving e volume volume := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
      have hset : inTower 0 z σ = e ⁻¹' Ioo (4 / 15 : ℝ) (3 / 5) := by
        ext x
        change 1 / 6 < x 0 - 1 / 10 ∧ x 0 - 1 / 10 < 1 / 2 ↔ 4 / 15 < x (default : Fin 1) ∧ x (default : Fin 1) < 3 / 5
        have h0 : (default : Fin 1) = 0 := rfl
        rw [h0]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      rw [hset, hmp.measure_preimage measurableSet_Ioo.nullMeasurableSet, Real.volume_Ioo]
      norm_num
  | d + 1 => by
      obtain ⟨hmeas_d, hbnd_d, hvol_d⟩ := volume_inTower_eq d
      have hvol_step : ∀ (σ : ℤ) (z : ℝ), isValidFlag σ → -(3 / 8 : ℝ) ≤ z → z ≤ 5 / 8 →
          volume (inTower (d + 1) z σ) =
            ENNReal.ofReal (towerOp (iterOp d (fun _ _ => (1 / 3 : ℝ))) (idxOf σ) z) := by
        intro σ z hσ hzl hzh
        rw [volume_eq_lintegral_headSlice (measurableSet_inTower (d + 1) z σ)]
        set i := idxOf σ
        set s := slopeOf i * z
        set U := z + (σ : ℝ) * T
        set p := pOf z i
        set act := decide (cutOf i < z)
        set shift := 1 / 10 + (σ : ℝ) * Lshift
        set aD := p + shift
        set bD := min (1 / 2 + p) (1 / 2 + s) + shift
        set aR := 1 / 2 + p + shift
        set bR := min (3 / 4 + p) (1 / 2 + s) + shift
        have htail_cons : ∀ (t : ℝ) (u : Fin (d + 1) → ℝ), tailVec (Fin.cons t u) = u := by
          intro t u; funext j; simp [tailVec]
        -- Disjoint direct and reflected slices!
        have hslice_eq : ∀ t : ℝ,
            volume {u : Fin (d + 1) → ℝ | Fin.cons t u ∈ inTower (d + 1) z σ} =
            (Ioo aD bD).indicator (fun t => volume (inTower d
              (2 * W * (t - 1 / 10 - 1 / 6) + G * U - (dirFlag act : ℝ) * T)
              (dirFlag act))) t +
            (Ioo aR bR).indicator (fun t => volume (inTower d
              (-2 * (2 * W * (t - 1 / 10 - 2 / 3) + G * U) - (refFlag act : ℝ) * T)
              (refFlag act))) t := by
          intro t
          have hdisj : ¬ (t ∈ Ioo aD bD ∧ t ∈ Ioo aR bR) := by
            rintro ⟨⟨_, h1⟩, ⟨h2, _⟩⟩
            have : bD ≤ aR := by
              dsimp only [bD, aR]; linarith [min_le_left (1 / 2 + p) (1 / 2 + s)]
            linarith
          by_cases hD : t ∈ Ioo aD bD
          · have hR : t ∉ Ioo aR bR := fun h => hdisj ⟨hD, h⟩
            rw [Set.indicator_of_mem hD, Set.indicator_of_notMem hR, add_zero]
            congr 1; ext u
            simp only [Set.mem_setOf_eq, inTower, Fin.cons_zero, htail_cons]
            constructor
            · rintro (⟨_, _, hu⟩ | ⟨hRlo, _, _, _⟩)
              · exact hu
              · dsimp only [aD, bD, shift, p, i, s] at hD
                linarith [hD.2, min_le_left (1 / 2 + pOf z (idxOf σ)) (1 / 2 + slopeOf (idxOf σ) * z)]
            · intro hu; left
              dsimp only [aD, bD, shift, p, i, s] at hD
              exact ⟨by linarith [hD.1], by linarith [hD.2], hu⟩
          · rw [Set.indicator_of_notMem hD, zero_add]
            by_cases hR : t ∈ Ioo aR bR
            · rw [Set.indicator_of_mem hR]
              have hsetR : {u : Fin (d + 1) → ℝ | Fin.cons t u ∈ inTower (d + 1) z σ} =
                  (Set.pi Set.univ fun _ => Ico (0 : ℝ) 1) ∩
                    reflTail ⁻¹' inTower d
                      (-2 * (2 * W * (t - 1 / 10 - 2 / 3) + G * U) - (refFlag act : ℝ) * T)
                      (refFlag act) := by
                ext u
                simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage, inTower,
                  Fin.cons_zero, htail_cons]
                constructor
                · rintro (⟨hDlo, hDhi, _⟩ | ⟨_, _, hcube, hu⟩)
                  · exfalso; apply hD; dsimp only [aD, bD, shift, p, i, s]; exact ⟨by linarith, by linarith⟩
                  · exact ⟨hcube, hu⟩
                · rintro ⟨hcube, hu⟩; right
                  dsimp only [aR, bR, shift, p, i, s] at hR
                  exact ⟨by linarith [hR.1], by linarith [hR.2], hcube, hu⟩
              rw [hsetR]
              have hch := (child_z_in_I_state_ref (σ := σ) (Y := t - 1 / 10) ⟨hzl, hzh⟩
                (by dsimp only [aR, shift, p, i, s] at hR; linarith [hR.1])
                (by dsimp only [bR, shift, p, i, s] at hR; linarith [hR.2])).1
              set zr : ℝ := -2 * (2 * W * (t - 1 / 10 - 2 / 3) + G * U) - (refFlag act : ℝ) * T
              have hmeas_t : MeasurableSet (inTower d zr (refFlag act)) :=
                measurableSet_inTower d zr (refFlag act)
              have hsub_t : inTower d zr (refFlag act) ⊆ Set.pi Set.univ (fun _ => Ico (0 : ℝ) 1) :=
                inTower_subset_unitCube d zr (refFlag act) hch.1 hch.2 (refFlag_valid act)
              have hcube_eq : volume ((Set.pi Set.univ fun _ : Fin (d + 1) => Ico (0 : ℝ) 1) ∩
                    reflTail ⁻¹' inTower d zr (refFlag act)) =
                  cubeMeasure (Fin (d + 1)) (reflTail ⁻¹' inTower d zr (refFlag act)) := by
                rw [cubeMeasure_eq_restrict, Measure.restrict_apply (measurable_reflTail hmeas_t), Set.inter_comm]
              rw [hcube_eq, measurePreserving_reflTail.measure_preimage hmeas_t.nullMeasurableSet,
                cubeMeasure_apply_of_subset hsub_t]
            · rw [Set.indicator_of_notMem hR]
              have hempty : {u : Fin (d + 1) → ℝ | Fin.cons t u ∈ inTower (d + 1) z σ} = ∅ := by
                ext u; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, inTower, Fin.cons_zero]
                rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _, _⟩)
                · apply hD; dsimp only [aD, bD, shift, p, i, s]; exact ⟨by linarith, by linarith⟩
                · apply hR; dsimp only [aR, bR, shift, p, i, s]; exact ⟨by linarith, by linarith⟩
              rw [hempty, measure_empty]
        simp_rw [hslice_eq]
        have hmD : Measurable (fun t : ℝ => volume (inTower d
            (2 * W * (t - 1 / 10 - 1 / 6) + G * U - (dirFlag act : ℝ) * T)
            (dirFlag act))) :=
          (measurable_volume_inTower d _).comp
            (((measurable_const.mul ((measurable_id.sub_const _).sub_const _)).add_const _).sub_const _)
        have hmR : Measurable (fun t : ℝ => volume (inTower d
            (-2 * (2 * W * (t - 1 / 10 - 2 / 3) + G * U) - (refFlag act : ℝ) * T)
            (refFlag act))) :=
          (measurable_volume_inTower d _).comp
            ((measurable_const.mul ((measurable_const.mul ((measurable_id.sub_const _).sub_const _)).add_const _)).sub_const _)
        rw [lintegral_add_left (hmD.indicator measurableSet_Ioo),
          lintegral_indicator measurableSet_Ioo, lintegral_indicator measurableSet_Ioo]
        -- Replace volume(inTower d ...) on Ioo aD bD / Ioo aR bR by ENNReal.ofReal (iterOp d ...)
        have hcongrD : ∫⁻ t in Ioo aD bD, volume (inTower d
              (2 * W * (t - 1 / 10 - 1 / 6) + G * U - (dirFlag act : ℝ) * T)
              (dirFlag act)) =
            ∫⁻ t in Ioo aD bD, ENNReal.ofReal (iterOp d (fun _ _ => 1 / 3) act
              (2 * W * t + (2 * W * (-1 / 10 - 1 / 6) + G * U - (dirFlag act : ℝ) * T))) := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
          have hch := (child_z_in_I_state_dir (σ := σ) (Y := t - 1 / 10) ⟨hzl, hzh⟩
            (by dsimp only [aD, shift, p, i, s] at ht; linarith [ht.1])
            (by dsimp only [bD, shift, p, i, s] at ht; linarith [ht.2])).1
          rw [hvol_d _ _ (dirFlag_valid act) hch.1 hch.2, idxOf_dirFlag act]
          congr 2; ring
        have hcongrR : ∫⁻ t in Ioo aR bR, volume (inTower d
              (-2 * (2 * W * (t - 1 / 10 - 2 / 3) + G * U) - (refFlag act : ℝ) * T)
              (refFlag act)) =
            ∫⁻ t in Ioo aR bR, ENNReal.ofReal (iterOp d (fun _ _ => 1 / 3) act
              (-(4 * W) * t + (-2 * (2 * W * (-1 / 10 - 2 / 3) + G * U) - (refFlag act : ℝ) * T))) := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
          have hch := (child_z_in_I_state_ref (σ := σ) (Y := t - 1 / 10) ⟨hzl, hzh⟩
            (by dsimp only [aR, shift, p, i, s] at ht; linarith [ht.1])
            (by dsimp only [bR, shift, p, i, s] at ht; linarith [ht.2])).1
          rw [hvol_d _ _ (refFlag_valid act) hch.1 hch.2, idxOf_refFlag act]
          congr 2; ring
        rw [hcongrD, hcongrR]
        have h2Wpos : 0 < 2 * W := by unfold W; norm_num
        have h4Wpos : 0 < 4 * W := by unfold W; norm_num
        have hofReal_meas : Measurable (fun u => ENNReal.ofReal (iterOp d (fun _ _ => 1 / 3) act u)) :=
          ENNReal.measurable_ofReal.comp (hmeas_d act)
        have hdisp_eq : ∀ u : ℝ, 2 * W * (u + shift) + (2 * W * (-1 / 10 - 1 / 6) + G * U) =
            2 * W * u + G * z - W / 3 := by
          intro u; dsimp only [shift, U]; have := twoW_Lshift_add_G_T; linear_combination (σ : ℝ) * this
        have hdisp_ref : ∀ u : ℝ, -(4 * W) * (u + shift) + (-2 * (2 * W * (-1 / 10 - 2 / 3) + G * U)) =
            -4 * W * (u - 1 / 2) - 2 * G * z + 2 * W / 3 := by
          intro u; dsimp only [shift, U]; have := twoW_Lshift_add_G_T; linear_combination (-2 * (σ : ℝ)) * this
        -- Helper converting `∫⁻ u in Ioo lo hi, ofReal g` to `ofReal (∫ u in Ioo lo hi, g)` when `lo, hi ∈ [-3/8, 5/8]`
        have hlint_to_int : ∀ (lo hi : ℝ), -(3 / 8 : ℝ) ≤ lo → hi ≤ 5 / 8 →
            ∫⁻ u in Ioo lo hi, ENNReal.ofReal (iterOp d (fun _ _ => 1 / 3) act u) =
            ENNReal.ofReal (∫ u in Ioo lo hi, iterOp d (fun _ _ => 1 / 3) act u) := by
          intro lo hi hlo hhi
          have hnn : ∀ u ∈ Ioo lo hi, 0 ≤ iterOp d (fun _ _ => 1 / 3) act u := fun u hu =>
            (hbnd_d act u (by linarith [hu.1]) (by linarith [hu.2])).1
          have hint : IntegrableOn (iterOp d (fun _ _ => 1 / 3) act) (Ioo lo hi) volume := by
            refine Integrable.mono' (g := fun _ => (1 : ℝ)) (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))
              (hmeas_d act).aestronglyMeasurable ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
            have hb := hbnd_d act u (by linarith [hu.1]) (by linarith [hu.2])
            rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2
          rw [ofReal_integral_eq_lintegral_ofReal hint]
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          exact hnn u hu
        -- Now split on active vs inactive!
        by_cases hact : cutOf i < z
        · have hact_t : act = true := decide_eq_true hact
          have hp_eq : p = (T - G * z) / (2 * W) := by dsimp only [p]; unfold pOf; rw [if_pos hact]
          have h2Wp : 2 * W * p + G * z = T := by rw [hp_eq, mul_div_cancel₀ _ h2Wpos.ne']; ring
          have hs_ge : 3 / 4 + p ≤ 1 / 2 + s := active_half_add_s_ge i hact
          have hbD_eq : bD = 1 / 2 + p + shift := by
            dsimp only [bD]; rw [min_eq_left (by linarith)]
          have hbR_eq : bR = 3 / 4 + p + shift := by
            dsimp only [bR]; rw [min_eq_left hs_ge]
          rw [lintegral_affine_subst_pos h2Wpos (by rw [hbD_eq]; dsimp only [aD]; linarith) _ hofReal_meas,
            lintegral_affine_subst_neg h4Wpos (by rw [hbR_eq]; dsimp only [aR]; linarith) _ hofReal_meas]
          have hloD : 2 * W * aD + (2 * W * (-1 / 10 - 1 / 6) + G * U - (dirFlag act : ℝ) * T) = -W / 3 := by
            rw [hact_t]; dsimp only [aD, dirFlag]; simp only [ite_true, Int.cast_one, one_mul]
            linear_combination hdisp_eq p + h2Wp
          have hhiD : 2 * W * bD + (2 * W * (-1 / 10 - 1 / 6) + G * U - (dirFlag act : ℝ) * T) = 2 * W / 3 := by
            rw [hbD_eq, hact_t]; dsimp only [dirFlag]; simp only [ite_true, Int.cast_one, one_mul]
            linear_combination hdisp_eq (1 / 2 + p) + h2Wp
          have hloR : -(4 * W) * bR + (-2 * (2 * W * (-1 / 10 - 2 / 3) + G * U) - (refFlag act : ℝ) * T) = -W / 3 := by
            rw [hbR_eq, hact_t]; dsimp only [refFlag]; simp only [ite_true, Int.cast_neg, Int.cast_ofNat]
            linear_combination hdisp_ref (3 / 4 + p) - 2 * h2Wp
          have hhiR : -(4 * W) * aR + (-2 * (2 * W * (-1 / 10 - 2 / 3) + G * U) - (refFlag act : ℝ) * T) = 2 * W / 3 := by
            rw [hact_t]; dsimp only [aR, refFlag]; simp only [ite_true, Int.cast_neg, Int.cast_ofNat]
            linear_combination hdisp_ref (1 / 2 + p) - 2 * h2Wp
          rw [hloD, hhiD, hloR, hhiR, hlint_to_int (-W / 3) (2 * W / 3) (by unfold W; norm_num) (by unfold W; norm_num),
            ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          unfold towerOp; rw [if_pos ⟨hzl, hzh⟩, if_pos hact, hact_t]
          congr 1; ring
        · have hact_f : act = false := decide_eq_false hact
          have hz38 : z ≤ 3 / 8 := le_trans (not_lt.mp hact) (cutOf_bounds i).2.le
          have hp_eq : p = max 0 (min (s - 1 / 4) (-G * z / (2 * W))) := by
            dsimp only [p]; unfold pOf; rw [if_neg hact]
          set A := G * z + 2 * W * p - W / 3
          set B := A + W + 2 * W * min 0 s
          set E := -2 * A
          set D := E - 4 * W * max 0 (min (1 / 4) s)
          have hbD_eq : bD = p + (1 / 2 + min 0 s) + shift := by
            dsimp only [bD]
            by_cases hp0 : p = 0
            · rw [hp0, add_zero, zero_add]
              rcases le_total 0 s with hs0 | hs0
              · rw [min_eq_left hs0, min_eq_left (by linarith)]; ring
              · rw [min_eq_right hs0, min_eq_right (by linarith)]
            · have hp_pos : 0 < p := lt_of_le_of_ne (pOf_nonneg i hzl) (Ne.symm hp0)
              have hs_ge := pOf_le_s_sub_quarter i hp_pos
              rw [min_eq_left (by linarith : (0 : ℝ) ≤ s), min_eq_left (by linarith)]; ring
          have haD_le_bD : aD ≤ bD := by
            rw [hbD_eq]; dsimp only [aD]
            have hs_ge : -(3 / 8 : ℝ) ≤ s := by
              have hsl := slopeOf_bounds i; nlinarith
            linarith [le_min (by norm_num : -(3 / 8 : ℝ) ≤ 0) hs_ge]
          have hloD : 2 * W * aD + (2 * W * (-1 / 10 - 1 / 6) + G * U - (dirFlag act : ℝ) * T) = A := by
            rw [hact_f]; dsimp only [aD, A, dirFlag]; simp only [Bool.false_eq_true, ite_false, Int.cast_zero, zero_mul, sub_zero]
            linear_combination hdisp_eq p
          have hhiD : 2 * W * bD + (2 * W * (-1 / 10 - 1 / 6) + G * U - (dirFlag act : ℝ) * T) = B := by
            rw [hbD_eq, hact_f]; dsimp only [B, A, dirFlag]; simp only [Bool.false_eq_true, ite_false, Int.cast_zero, zero_mul, sub_zero]
            linear_combination hdisp_eq (p + (1 / 2 + min 0 s))
          have h2Wp_le : 2 * W * p + G * z ≤ 1 / 16 := by
            rw [hp_eq]
            rcases le_total 0 (min (s - 1 / 4) (-G * z / (2 * W))) with hm | hm
            · rw [max_eq_right hm]
              have hle := mul_le_mul_of_nonneg_left (min_le_right (s - 1 / 4) (-G * z / (2 * W))) h2Wpos.le
              have hcancel : 2 * W * (-G * z / (2 * W)) = -G * z := mul_div_cancel₀ _ h2Wpos.ne'
              linarith
            · rw [max_eq_left hm, mul_zero, zero_add]
              unfold G at *; linarith
          have hA_lo : -(3 / 8 : ℝ) ≤ A := by
            have hp0 := pOf_nonneg i hzl
            dsimp only [A]; unfold W G at *; nlinarith
          have hB_hi : B ≤ 5 / 8 := by
            dsimp only [B, A]; unfold W at *; linarith [min_le_left (0 : ℝ) s]
          have hD_lo : -(3 / 8 : ℝ) ≤ D := by
            have hmax_le : max (0 : ℝ) (min (1 / 4) s) ≤ 1 / 4 := max_le (by norm_num) (min_le_left _ _)
            dsimp only [D, E, A]; unfold W at *; nlinarith
          have hE_hi : E ≤ 5 / 8 := by
            have hp0 := pOf_nonneg i hzl
            dsimp only [E, A]; unfold W G at *; nlinarith
          rw [lintegral_affine_subst_pos h2Wpos haD_le_bD _ hofReal_meas, hloD, hhiD,
            hlint_to_int A B hA_lo hB_hi]
          -- Reflected piece: split on whether aR ≤ bR!
          have hR_int : ∫⁻ t in Ioo aR bR, ENNReal.ofReal (iterOp d (fun _ _ => 1 / 3) act
                (-(4 * W) * t + (-2 * (2 * W * (-1 / 10 - 2 / 3) + G * U) - (refFlag act : ℝ) * T))) =
              ENNReal.ofReal (1 / (4 * W)) * ENNReal.ofReal (∫ u in Ioo D E, iterOp d (fun _ _ => 1 / 3) false u) := by
            by_cases hs0 : s ≤ 0
            · have hle : bR ≤ aR := by
                dsimp only [aR, bR]; linarith [min_le_right (3 / 4 + p) (1 / 2 + s), pOf_nonneg i hzl]
              have hD_eq_E : D = E := by
                dsimp only [D]; rw [min_eq_right (by linarith), max_eq_left hs0]; ring
              rw [Set.Ioo_eq_empty (not_lt.mpr hle), hD_eq_E, Set.Ioo_self,
                setLIntegral_empty, setIntegral_empty, ENNReal.ofReal_zero, mul_zero]
            · have hs_pos : 0 < s := not_le.mp hs0
              have hbR_eq : bR = aR + max 0 (min (1 / 4) s) := by
                dsimp only [aR, bR]
                by_cases hp0 : p = 0
                · rw [hp0, add_zero, add_zero, max_eq_right (le_min (by norm_num) hs_pos.le)]
                  rcases le_total (1 / 4 : ℝ) s with hq | hq
                  · rw [min_eq_left hq, min_eq_left (by linarith)]; ring
                  · rw [min_eq_right hq, min_eq_right (by linarith)]; ring
                · have hp_pos : 0 < p := lt_of_le_of_ne (pOf_nonneg i hzl) (Ne.symm hp0)
                  have hs_ge := pOf_le_s_sub_quarter i hp_pos
                  rw [min_eq_left (by linarith : (1 / 4 : ℝ) ≤ s), max_eq_right (by norm_num),
                    min_eq_left (by linarith)]; ring
              have haR_le : aR ≤ bR := by rw [hbR_eq]; linarith [le_max_left (0 : ℝ) (min (1 / 4) s)]
              rw [lintegral_affine_subst_neg h4Wpos haR_le _ hofReal_meas]
              have hloR : -(4 * W) * bR + (-2 * (2 * W * (-1 / 10 - 2 / 3) + G * U) - (refFlag act : ℝ) * T) = D := by
                rw [hbR_eq, hact_f]; dsimp only [aR, D, E, A, refFlag]
                simp only [Bool.false_eq_true, ite_false, Int.cast_zero, zero_mul, sub_zero]
                linear_combination hdisp_ref (1 / 2 + p + max 0 (min (1 / 4) s))
              have hhiR : -(4 * W) * aR + (-2 * (2 * W * (-1 / 10 - 2 / 3) + G * U) - (refFlag act : ℝ) * T) = E := by
                rw [hact_f]; dsimp only [aR, E, A, refFlag]
                simp only [Bool.false_eq_true, ite_false, Int.cast_zero, zero_mul, sub_zero]
                linear_combination hdisp_ref (1 / 2 + p)
              rw [hloR, hhiR, hlint_to_int D E hD_lo hE_hi, hact_f]
          rw [hR_int, hact_f]
          have hintD_nn : 0 ≤ ∫ u in Ioo A B, iterOp d (fun _ _ => 1 / 3) false u :=
            setIntegral_nonneg measurableSet_Ioo fun u hu =>
              (hbnd_d false u (by linarith [hu.1]) (by linarith [hu.2])).1
          have hintR_nn : 0 ≤ ∫ u in Ioo D E, iterOp d (fun _ _ => 1 / 3) false u :=
            setIntegral_nonneg measurableSet_Ioo fun u hu =>
              (hbnd_d false u (by linarith [hu.1]) (by linarith [hu.2])).1
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          unfold towerOp; rw [if_pos ⟨hzl, hzh⟩, if_neg hact]
          congr 1; dsimp only [A, B, D, E, s]; rw [hp_eq]
      have hnn_step : ∀ (i : Bool) (z : ℝ), -(3 / 8 : ℝ) ≤ z → z ≤ 5 / 8 →
          0 ≤ towerOp (iterOp d (fun _ _ => 1 / 3)) i z := by
        intro i z hzl hzh
        unfold towerOp; rw [if_pos ⟨hzl, hzh⟩]
        split_ifs with hact
        · exact mul_nonneg (by unfold W; norm_num) (setIntegral_nonneg measurableSet_Ioo fun u hu =>
            (hbnd_d true u (by unfold W at *; linarith [hu.1]) (by unfold W at *; linarith [hu.2])).1)
        · dsimp only
          have h2W : 0 < 2 * W := by unfold W; norm_num
          have h4W : 0 < 4 * W := by unfold W; norm_num
          have hz38 : z ≤ 3 / 8 := le_trans (not_lt.mp hact) (cutOf_bounds i).2.le
          have hp0 : 0 ≤ max 0 (min (slopeOf i * z - 1 / 4) (-G * z / (2 * W))) := le_max_left _ _
          have h2Wp_le : 2 * W * max 0 (min (slopeOf i * z - 1 / 4) (-G * z / (2 * W))) + G * z ≤ 1 / 16 := by
            rcases le_total 0 (min (slopeOf i * z - 1 / 4) (-G * z / (2 * W))) with hm | hm
            · rw [max_eq_right hm]
              have hle := mul_le_mul_of_nonneg_left (min_le_right (slopeOf i * z - 1 / 4) (-G * z / (2 * W))) h2W.le
              have hc : 2 * W * (-G * z / (2 * W)) = -G * z := mul_div_cancel₀ _ h2W.ne'
              linarith
            · rw [max_eq_left hm, mul_zero, zero_add]
              unfold G at *; linarith
          have hI1 : 0 ≤ ∫ u in Ioo (G * z + 2 * W * max 0 (min (slopeOf i * z - 1 / 4) (-G * z / (2 * W))) - W / 3)
              (G * z + 2 * W * max 0 (min (slopeOf i * z - 1 / 4) (-G * z / (2 * W))) - W / 3 + W + 2 * W * min 0 (slopeOf i * z)),
              iterOp d (fun _ _ => 1 / 3) false u :=
            setIntegral_nonneg measurableSet_Ioo fun u hu =>
              (hbnd_d false u (by unfold W G at *; nlinarith [hu.1])
                (by unfold W at *; linarith [hu.2, min_le_left (0 : ℝ) (slopeOf i * z)])).1
          have hI2 : 0 ≤ ∫ u in Ioo (-2 * (G * z + 2 * W * max 0 (min (slopeOf i * z - 1 / 4) (-G * z / (2 * W))) - W / 3) -
                4 * W * max 0 (min (1 / 4) (slopeOf i * z)))
              (-2 * (G * z + 2 * W * max 0 (min (slopeOf i * z - 1 / 4) (-G * z / (2 * W))) - W / 3)),
              iterOp d (fun _ _ => 1 / 3) false u :=
            setIntegral_nonneg measurableSet_Ioo fun u hu =>
              (hbnd_d false u
                (by unfold W at *; have := max_le (by norm_num : (0 : ℝ) ≤ 1 / 4) (min_le_left (1 / 4) (slopeOf i * z)); nlinarith [hu.1])
                (by unfold W G at *; nlinarith [hu.2])).1
          exact add_nonneg (mul_nonneg (one_div_nonneg.mpr h2W.le) hI1)
            (mul_nonneg (one_div_nonneg.mpr h4W.le) hI2)
      refine ⟨?_, ?_, hvol_step⟩
      · -- Measurability of iterOp (d + 1) via `volume (inTower (d + 1) z σ).toReal` on `[-3/8, 5/8]`!
        intro i
        dsimp only [iterOp]
        have heq : towerOp (iterOp d (fun _ _ => 1 / 3)) i =
            fun z => if -(3 / 8 : ℝ) ≤ z ∧ z ≤ 5 / 8 then
              (volume (inTower (d + 1) z (if i then 1 else 0))).toReal
            else 0 := by
          funext z
          by_cases hz : -(3 / 8 : ℝ) ≤ z ∧ z ≤ 5 / 8
          · rw [if_pos hz]
            have hσ : isValidFlag (if i then (1 : ℤ) else 0) := by cases i <;> simp [isValidFlag]
            have hidx : idxOf (if i then (1 : ℤ) else 0) = i := by cases i <;> rfl
            have hv := hvol_step (if i then 1 else 0) z hσ hz.1 hz.2
            rw [hidx] at hv
            rw [hv, ENNReal.toReal_ofReal (hnn_step i z hz.1 hz.2)]
          · rw [if_neg hz]; unfold towerOp; rw [if_neg hz]
        rw [heq]
        exact Measurable.ite
          ((measurableSet_le measurable_const measurable_id).inter
            (measurableSet_le measurable_id measurable_const))
          ((measurable_volume_inTower (d + 1) _).ennreal_toReal)
          measurable_const
      · -- Bounds 0 ≤ iterOp (d + 1) ≤ 1 on [-3/8, 5/8]
        intro i z hzl hzh
        have hσ : isValidFlag (if i then (1 : ℤ) else 0) := by cases i <;> simp [isValidFlag]
        have hidx : idxOf (if i then (1 : ℤ) else 0) = i := by cases i <;> rfl
        have hv := hvol_step (if i then 1 else 0) z hσ hzl hzh
        rw [hidx] at hv
        have hle1 : volume (inTower (d + 1) z (if i then 1 else 0)) ≤ 1 := by
          have : IsProbabilityMeasure (cubeMeasure (Fin (d + 2))) := isProb_cubeMeasure _
          rw [← cubeMeasure_apply_of_subset (inTower_subset_unitCube (d + 1) z _ hzl hzh hσ)]
          exact prob_le_one
        rw [hv] at hle1
        refine ⟨hnn_step i z hzl hzh, ?_⟩
        rw [← ENNReal.ofReal_one] at hle1
        exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hle1

/-- Monotonicity of `towerOp` on nonnegative integrable functions over `[-3/8, 5/8]`. -/
theorem towerOp_mono {f g : Bool → ℝ → ℝ}
    (hf : ∀ i, IntegrableOn (f i) (Icc (-(3 / 8 : ℝ)) (5 / 8)) volume)
    (hg : ∀ i, IntegrableOn (g i) (Icc (-(3 / 8 : ℝ)) (5 / 8)) volume)
    (hle : ∀ i z, -(3 / 8 : ℝ) ≤ z → z ≤ 5 / 8 → f i z ≤ g i z)
    (i : Bool) {z : ℝ} (hzl : -(3 / 8 : ℝ) ≤ z) (hzh : z ≤ 5 / 8) :
    towerOp f i z ≤ towerOp g i z := by
  have hint_mono : ∀ (j : Bool) (lo hi : ℝ), -(3 / 8 : ℝ) ≤ lo → hi ≤ 5 / 8 →
      ∫ u in Ioo lo hi, f j u ≤ ∫ u in Ioo lo hi, g j u := by
    intro j lo hi hlo hhi
    have hsub : Ioo lo hi ⊆ Icc (-(3 / 8 : ℝ)) (5 / 8) := fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact setIntegral_mono_on ((hf j).mono_set hsub) ((hg j).mono_set hsub) measurableSet_Ioo
      (fun u hu => hle j u (by linarith [hu.1]) (by linarith [hu.2]))
  simp only [towerOp, if_pos (And.intro hzl hzh)]
  split_ifs with hact
  · exact mul_le_mul_of_nonneg_left (hint_mono true (-W / 3) (2 * W / 3) (by unfold W; norm_num) (by unfold W; norm_num))
      (by unfold W; norm_num)
  · have h2W : 0 < 2 * W := by unfold W; norm_num
    have h4W : 0 < 4 * W := by unfold W; norm_num
    have hz38 : z ≤ 3 / 8 := le_trans (not_lt.mp hact) (cutOf_bounds i).2.le
    set p := max 0 (min (slopeOf i * z - 1 / 4) (-G * z / (2 * W)))
    have hp0 : 0 ≤ p := le_max_left _ _
    have h2Wp_le : 2 * W * p + G * z ≤ 1 / 16 := by
      rcases le_total 0 (min (slopeOf i * z - 1 / 4) (-G * z / (2 * W))) with hm | hm
      · dsimp only [p]; rw [max_eq_right hm]
        have h1 := mul_le_mul_of_nonneg_left (min_le_right (slopeOf i * z - 1 / 4) (-G * z / (2 * W))) h2W.le
        have hc : 2 * W * (-G * z / (2 * W)) = -G * z := mul_div_cancel₀ _ h2W.ne'
        linarith
      · dsimp only [p]; rw [max_eq_left hm, mul_zero, zero_add]
        unfold G at *; linarith
    have hD_le := hint_mono false (G * z + 2 * W * p - W / 3)
      (G * z + 2 * W * p - W / 3 + W + 2 * W * min 0 (slopeOf i * z))
      (by unfold W G at *; nlinarith) (by unfold W at *; linarith [min_le_left (0 : ℝ) (slopeOf i * z)])
    have hR_le := hint_mono false
      (-2 * (G * z + 2 * W * p - W / 3) - 4 * W * max 0 (min (1 / 4) (slopeOf i * z)))
      (-2 * (G * z + 2 * W * p - W / 3))
      (by unfold W at *; have := max_le (by norm_num : (0 : ℝ) ≤ 1 / 4) (min_le_left (1 / 4) (slopeOf i * z)); nlinarith)
      (by unfold W G at *; nlinarith)
    exact add_le_add (mul_le_mul_of_nonneg_left hD_le (one_div_nonneg.mpr h2W.le))
      (mul_le_mul_of_nonneg_left hR_le (one_div_nonneg.mpr h4W.le))

/-- Linearity / scaling of `towerOp`: `towerOp (fun i u => c * f i u) i z = c * towerOp f i z`. -/
theorem towerOp_const_mul (c : ℝ) (f : Bool → ℝ → ℝ) (i : Bool) (z : ℝ) :
    towerOp (fun j u => c * f j u) i z = c * towerOp f i z := by
  unfold towerOp
  split_ifs <;> simp only [integral_const_mul, mul_zero] <;> ring

/-- **Explicit Linear Margin Stability (NO dominated convergence needed!):**
For every `0 < δ < 1/100`, every depth `d : ℕ`, every valid `σ`, and every `z ∈ [-3/8, 5/8]`
satisfying `δ ≤ |z - cutOf (idxOf σ)|`:
`volume (inTower d z σ \ inTrimTower δ d z σ) ≤ ENNReal.ofReal (7 * (d + 1) * δ)`. -/
theorem volume_inTower_sdiff_inTrimTower_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 100) :
    ∀ (d : ℕ) (σ : ℤ) (z : ℝ), isValidFlag σ → -(3 / 8 : ℝ) ≤ z → z ≤ 5 / 8 →
      δ ≤ |z - cutOf (idxOf σ)| →
      volume (inTower d z σ \ inTrimTower δ d z σ) ≤ ENNReal.ofReal (7 * ((d + 1 : ℕ) : ℝ) * δ)
  | 0, σ, z, _, _, _, _ => by
      let e := MeasurableEquiv.funUnique (Fin 1) ℝ
      have hmp : MeasurePreserving e volume volume := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
      have hsub : inTower 0 z σ \ inTrimTower δ 0 z σ ⊆
          e ⁻¹' (Ioo (4 / 15 : ℝ) (4 / 15 + δ) ∪ Ioo (3 / 5 - δ) (3 / 5)) := by
        intro x ⟨⟨h1, h2⟩, hnt⟩
        simp only [Set.mem_preimage, Set.mem_union, Set.mem_Ioo, e, MeasurableEquiv.funUnique_apply]
        by_contra hnot
        push_neg at hnot
        have h0 : (default : Fin 1) = 0 := rfl
        rw [h0] at hnot
        apply hnt
        refine ⟨by linarith [hnot.1 (by linarith)], ?_⟩
        by_contra hlt; have := hnot.2 (by linarith); linarith
      calc volume (inTower 0 z σ \ inTrimTower δ 0 z σ)
          ≤ volume (e ⁻¹' (Ioo (4 / 15 : ℝ) (4 / 15 + δ) ∪ Ioo (3 / 5 - δ) (3 / 5))) := measure_mono hsub
        _ = volume (Ioo (4 / 15 : ℝ) (4 / 15 + δ) ∪ Ioo (3 / 5 - δ) (3 / 5)) :=
            hmp.measure_preimage (measurableSet_Ioo.union measurableSet_Ioo).nullMeasurableSet
        _ ≤ volume (Ioo (4 / 15 : ℝ) (4 / 15 + δ)) + volume (Ioo (3 / 5 - δ) (3 / 5)) :=
            measure_union_le _ _
        _ = ENNReal.ofReal δ + ENNReal.ofReal δ := by rw [Real.volume_Ioo, Real.volume_Ioo]; ring_nf
        _ ≤ ENNReal.ofReal (7 * ((0 + 1 : ℕ) : ℝ) * δ) := by
            rw [← ENNReal.ofReal_add hδ0.le hδ0.le]
            exact ENNReal.ofReal_le_ofReal (by push_cast; linarith)
  | d + 1, σ, z, hσ, hzl, hzh, hgap => by
      set i := idxOf σ
      set s := slopeOf i * z
      set U := z + (σ : ℝ) * T
      set p := pOf z i
      set act := decide (cutOf i < z)
      set shift := 1 / 10 + (σ : ℝ) * Lshift
      set aD := p + shift
      set bD := min (1 / 2 + p) (1 / 2 + s) + shift
      set aR := 1 / 2 + p + shift
      set bR := min (3 / 4 + p) (1 / 2 + s) + shift
      set σD : ℤ := dirFlag act
      set σR : ℤ := refFlag act
      set zD : ℝ → ℝ := fun t => 2 * W * (t - 1 / 10 - 1 / 6) + G * U - (σD : ℝ) * T
      set zR : ℝ → ℝ := fun t => -2 * (2 * W * (t - 1 / 10 - 2 / 3) + G * U) - (σR : ℝ) * T
      -- Bad t-sets: boundary strips of width δ + preimages of |z'(t) - cutOf act| < δ!
      let badBdry : Set ℝ :=
        Ioo aD (aD + δ) ∪ Ioo (bD - δ) bD ∪ Ioo aR (aR + δ) ∪ Ioo (bR - δ) bR
      let badCutD : Set ℝ := {t : ℝ | |zD t - cutOf act| < δ}
      let badCutR : Set ℝ := {t : ℝ | |zR t - cutOf act| < δ}
      let badT : Set ℝ := badBdry ∪ badCutD ∪ badCutR
      have hm_badBdry : MeasurableSet badBdry :=
        ((measurableSet_Ioo.union measurableSet_Ioo).union measurableSet_Ioo).union measurableSet_Ioo
      have hm_badCutD : MeasurableSet badCutD :=
        measurableSet_lt (continuous_abs.measurable.comp
          ((((measurable_const.mul ((measurable_id.sub_const _).sub_const _)).add_const _).sub_const _).sub_const _))
          measurable_const
      have hm_badCutR : MeasurableSet badCutR :=
        measurableSet_lt (continuous_abs.measurable.comp
          (((measurable_const.mul ((measurable_const.mul ((measurable_id.sub_const _).sub_const _)).add_const _)).sub_const _).sub_const _))
          measurable_const
      have hm_badT : MeasurableSet badT := (hm_badBdry.union hm_badCutD).union hm_badCutR
      -- Bound volume(badT) ≤ 7 * δ!
      have hvol_badBdry : volume badBdry ≤ ENNReal.ofReal (4 * δ) := by
        calc volume badBdry
            ≤ volume (Ioo aD (aD + δ)) + volume (Ioo (bD - δ) bD) +
              volume (Ioo aR (aR + δ)) + volume (Ioo (bR - δ) bR) := by
                dsimp only [badBdry]
                have h1 : volume ((Ioo aD (aD + δ) ∪ Ioo (bD - δ) bD ∪ Ioo aR (aR + δ)) ∪ Ioo (bR - δ) bR) ≤
                    volume (Ioo aD (aD + δ) ∪ Ioo (bD - δ) bD ∪ Ioo aR (aR + δ)) + volume (Ioo (bR - δ) bR) :=
                  measure_union_le _ _
                have h2 : volume ((Ioo aD (aD + δ) ∪ Ioo (bD - δ) bD) ∪ Ioo aR (aR + δ)) ≤
                    volume (Ioo aD (aD + δ) ∪ Ioo (bD - δ) bD) + volume (Ioo aR (aR + δ)) :=
                  measure_union_le _ _
                have h3 : volume (Ioo aD (aD + δ) ∪ Ioo (bD - δ) bD) ≤
                    volume (Ioo aD (aD + δ)) + volume (Ioo (bD - δ) bD) :=
                  measure_union_le _ _
                exact h1.trans (add_le_add (h2.trans (add_le_add h3 (le_refl _))) (le_refl _))
          _ = ENNReal.ofReal (4 * δ) := by
              rw [Real.volume_Ioo, Real.volume_Ioo, Real.volume_Ioo, Real.volume_Ioo]
              simp only [add_sub_cancel_left, sub_sub_cancel]
              rw [← ENNReal.ofReal_add hδ0.le hδ0.le, ← ENNReal.ofReal_add (by linarith) hδ0.le,
                ← ENNReal.ofReal_add (by linarith) hδ0.le]
              congr 1; ring
      have hvol_badCutD : volume badCutD ≤ ENNReal.ofReal (2 * δ) := by
        have hW : 0 < 2 * W := by unfold W; norm_num
        have hsub : badCutD = Ioo ((cutOf act - δ - (2 * W * (-1 / 10 - 1 / 6) + G * U - (σD : ℝ) * T)) / (2 * W))
            ((cutOf act + δ - (2 * W * (-1 / 10 - 1 / 6) + G * U - (σD : ℝ) * T)) / (2 * W)) := by
          ext t; simp only [badCutD, zD, Set.mem_setOf_eq, Set.mem_Ioo, abs_lt]
          rw [div_lt_iff₀ hW, lt_div_iff₀ hW]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
        rw [hsub, Real.volume_Ioo]
        apply ENNReal.ofReal_le_ofReal
        have hlen : (cutOf act + δ - (2 * W * (-1 / 10 - 1 / 6) + G * U - (σD : ℝ) * T)) / (2 * W) -
            (cutOf act - δ - (2 * W * (-1 / 10 - 1 / 6) + G * U - (σD : ℝ) * T)) / (2 * W) = δ / W := by
          field_simp [hW.ne']; ring
        rw [hlen, div_le_iff₀ (by unfold W; norm_num : (0 : ℝ) < W)]; unfold W; linarith
      have hvol_badCutR : volume badCutR ≤ ENNReal.ofReal δ := by
        have h4W : 0 < 4 * W := by unfold W; norm_num
        have hsub : badCutR = Ioo (((-2 * (2 * W * (-1 / 10 - 2 / 3) + G * U) - (σR : ℝ) * T) - cutOf act - δ) / (4 * W))
            (((-2 * (2 * W * (-1 / 10 - 2 / 3) + G * U) - (σR : ℝ) * T) - cutOf act + δ) / (4 * W)) := by
          ext t; simp only [badCutR, zR, Set.mem_setOf_eq, Set.mem_Ioo, abs_lt]
          rw [div_lt_iff₀ h4W, lt_div_iff₀ h4W]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
        rw [hsub, Real.volume_Ioo]
        apply ENNReal.ofReal_le_ofReal
        have hlen : ((-2 * (2 * W * (-1 / 10 - 2 / 3) + G * U) - (σR : ℝ) * T) - cutOf act + δ) / (4 * W) -
            ((-2 * (2 * W * (-1 / 10 - 2 / 3) + G * U) - (σR : ℝ) * T) - cutOf act - δ) / (4 * W) = δ / (2 * W) := by
          field_simp [h4W.ne']; ring
        rw [hlen, div_le_iff₀ (by unfold W; norm_num : (0 : ℝ) < 2 * W)]; unfold W; linarith
      have hvol_badT : volume badT ≤ ENNReal.ofReal (7 * δ) := by
        calc volume badT
            ≤ volume badBdry + volume badCutD + volume badCutR := by
              have h1 : volume ((badBdry ∪ badCutD) ∪ badCutR) ≤ volume (badBdry ∪ badCutD) + volume badCutR :=
                measure_union_le _ _
              have h2 : volume (badBdry ∪ badCutD) ≤ volume badBdry + volume badCutD :=
                measure_union_le _ _
              exact h1.trans (add_le_add h2 (le_refl _))
          _ ≤ ENNReal.ofReal (4 * δ) + ENNReal.ofReal (2 * δ) + ENNReal.ofReal δ :=
              add_le_add (add_le_add hvol_badBdry hvol_badCutD) hvol_badCutR
          _ = ENNReal.ofReal (7 * δ) := by
              rw [← ENNReal.ofReal_add (by linarith) (by linarith),
                ← ENNReal.ofReal_add (by linarith) hδ0.le]; congr 1; ring
      -- Slice the difference by head coordinate `t`:
      rw [volume_eq_lintegral_headSlice
        ((measurableSet_inTower (d + 1) z σ).diff (measurableSet_inTrimTower δ (d + 1) z σ))]
      have hslice_le : ∀ t : ℝ,
          volume {u : Fin (d + 1) → ℝ | Fin.cons t u ∈ inTower (d + 1) z σ \ inTrimTower δ (d + 1) z σ} ≤
          badT.indicator (fun _ => (1 : ENNReal)) t +
          (Ioo aD bD ∪ Ioo aR bR).indicator (fun _ => ENNReal.ofReal (7 * ((d + 1 : ℕ) : ℝ) * δ)) t := by
        intro t
        have hslice_le1 : volume {u : Fin (d + 1) → ℝ | Fin.cons t u ∈ inTower (d + 1) z σ \ inTrimTower δ (d + 1) z σ} ≤ 1 := by
          have hsub : {u : Fin (d + 1) → ℝ | Fin.cons t u ∈ inTower (d + 1) z σ \ inTrimTower δ (d + 1) z σ} ⊆
              Set.pi Set.univ (fun _ => Ico (0 : ℝ) 1) := by
            intro u hu j _
            exact inTower_subset_unitCube (d + 1) z σ hzl hzh hσ hu.1 j.succ (Set.mem_univ _)
          have : IsProbabilityMeasure (cubeMeasure (Fin (d + 1))) := isProb_cubeMeasure _
          rw [← cubeMeasure_apply_of_subset hsub]; exact prob_le_one
        by_cases hbad : t ∈ badT
        · rw [Set.indicator_of_mem hbad]; exact le_trans hslice_le1 (le_self_add)
        · rw [Set.indicator_of_notMem hbad, zero_add]
          have hnbB : t ∉ badBdry := fun h => hbad (Or.inl (Or.inl h))
          have hnbD : t ∉ badCutD := fun h => hbad (Or.inl (Or.inr h))
          have hnbR : t ∉ badCutR := fun h => hbad (Or.inr h)
          by_cases hD : t ∈ Ioo aD bD
          · rw [Set.indicator_of_mem (Set.mem_union_left _ hD)]
            have hDlo : p + δ ≤ t - 1 / 10 - (σ : ℝ) * Lshift := by
              by_contra hlt; apply hnbB; left; left; left
              dsimp only [aD, shift] at hD ⊢; exact ⟨hD.1, by linarith⟩
            have hDhi : t - 1 / 10 - (σ : ℝ) * Lshift ≤ min (1 / 2 + p) (1 / 2 + s) - δ := by
              by_contra hlt; apply hnbB; left; left; right
              dsimp only [bD, shift] at hD ⊢; exact ⟨by linarith, hD.2⟩
            have hsub : {u : Fin (d + 1) → ℝ | Fin.cons t u ∈ inTower (d + 1) z σ \ inTrimTower δ (d + 1) z σ} ⊆
                inTower d (zD t) σD \ inTrimTower δ d (zD t) σD := by
              intro u ⟨hmem, hnt⟩
              rcases hmem with ⟨_, _, hu⟩ | ⟨hRlo, _, _, _⟩
              · refine ⟨hu, fun huT => hnt ⟨hgap, Or.inl ⟨hDlo, hDhi, huT⟩⟩⟩
              · dsimp only [bD, shift, p, i, s] at hD
                simp only [Fin.cons_zero] at hRlo
                linarith [hD.2, min_le_left (1 / 2 + pOf z (idxOf σ)) (1 / 2 + slopeOf (idxOf σ) * z)]
            have hch := (child_z_in_I_state_dir (σ := σ) (Y := t - 1 / 10) ⟨hzl, hzh⟩
              (by dsimp only [aD, shift, p, i, s] at hD; linarith [hD.1])
              (by dsimp only [bD, shift, p, i, s] at hD; linarith [hD.2])).1
            have hσD : isValidFlag σD := dirFlag_valid act
            have hidxD : idxOf σD = act := idxOf_dirFlag act
            have hgapD : δ ≤ |zD t - cutOf (idxOf σD)| := by
              rw [hidxD]; exact not_lt.mp hnbD
            exact (measure_mono hsub).trans
              (volume_inTower_sdiff_inTrimTower_le hδ0 hδ1 d σD (zD t) hσD hch.1 hch.2 hgapD)
          · by_cases hR : t ∈ Ioo aR bR
            · rw [Set.indicator_of_mem (Set.mem_union_right _ hR)]
              have hRlo : 1 / 2 + p + δ ≤ t - 1 / 10 - (σ : ℝ) * Lshift := by
                by_contra hlt; apply hnbB; left; right
                dsimp only [aR, shift] at hR ⊢; exact ⟨hR.1, by linarith⟩
              have hRhi : t - 1 / 10 - (σ : ℝ) * Lshift ≤ min (3 / 4 + p) (1 / 2 + s) - δ := by
                by_contra hlt; apply hnbB; right
                dsimp only [bR, shift] at hR ⊢; exact ⟨by linarith, hR.2⟩
              have hsub : {u : Fin (d + 1) → ℝ | Fin.cons t u ∈ inTower (d + 1) z σ \ inTrimTower δ (d + 1) z σ} ⊆
                  (Set.pi Set.univ fun _ => Ico (0 : ℝ) 1) ∩
                    reflTail ⁻¹' (inTower d (zR t) σR \ inTrimTower δ d (zR t) σR) := by
                intro u ⟨hmem, hnt⟩
                rcases hmem with ⟨hDlo, hDhi, _⟩ | ⟨_, _, hcube, hu⟩
                · exfalso; apply hD
                  simp only [Fin.cons_zero] at hDlo hDhi
                  dsimp only [aD, bD, shift, p, i, s]; exact ⟨by linarith, by linarith⟩
                · exact ⟨hcube, hu, fun huT => hnt ⟨hgap, Or.inr ⟨hRlo, hRhi, hcube, huT⟩⟩⟩
              have hch := (child_z_in_I_state_ref (σ := σ) (Y := t - 1 / 10) ⟨hzl, hzh⟩
                (by dsimp only [aR, shift, p, i, s] at hR; linarith [hR.1])
                (by dsimp only [bR, shift, p, i, s] at hR; linarith [hR.2])).1
              have hσR : isValidFlag σR := refFlag_valid act
              have hidxR : idxOf σR = act := idxOf_refFlag act
              have hgapR : δ ≤ |zR t - cutOf (idxOf σR)| := by
                rw [hidxR]; exact not_lt.mp hnbR
              have hmd : MeasurableSet (inTower d (zR t) σR \ inTrimTower δ d (zR t) σR) :=
                (measurableSet_inTower d _ _).diff (measurableSet_inTrimTower δ d _ _)
              have hsub_cube : inTower d (zR t) σR \ inTrimTower δ d (zR t) σR ⊆
                  Set.pi Set.univ (fun _ => Ico (0 : ℝ) 1) :=
                Set.diff_subset.trans (inTower_subset_unitCube d _ _ hch.1 hch.2 hσR)
              calc volume {u : Fin (d + 1) → ℝ | Fin.cons t u ∈ inTower (d + 1) z σ \ inTrimTower δ (d + 1) z σ}
                  ≤ volume ((Set.pi Set.univ fun _ : Fin (d + 1) => Ico (0 : ℝ) 1) ∩
                      reflTail ⁻¹' (inTower d (zR t) σR \ inTrimTower δ d (zR t) σR)) := measure_mono hsub
                _ = cubeMeasure (Fin (d + 1)) (reflTail ⁻¹' (inTower d (zR t) σR \ inTrimTower δ d (zR t) σR)) := by
                      rw [cubeMeasure_eq_restrict, Measure.restrict_apply (measurable_reflTail hmd), Set.inter_comm]
                _ = volume (inTower d (zR t) σR \ inTrimTower δ d (zR t) σR) := by
                      rw [measurePreserving_reflTail.measure_preimage hmd.nullMeasurableSet,
                        cubeMeasure_apply_of_subset hsub_cube]
                _ ≤ ENNReal.ofReal (7 * ((d + 1 : ℕ) : ℝ) * δ) :=
                      volume_inTower_sdiff_inTrimTower_le hδ0 hδ1 d σR (zR t) hσR hch.1 hch.2 hgapR
            · have hempty : {u : Fin (d + 1) → ℝ | Fin.cons t u ∈ inTower (d + 1) z σ \ inTrimTower δ (d + 1) z σ} = ∅ := by
                ext u; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
                rintro ⟨hmem, _⟩
                rcases hmem with ⟨h1, h2, _⟩ | ⟨h1, h2, _, _⟩
                · simp only [Fin.cons_zero] at h1 h2
                  apply hD; dsimp only [aD, bD, shift, p, i, s]; exact ⟨by linarith, by linarith⟩
                · simp only [Fin.cons_zero] at h1 h2
                  apply hR; dsimp only [aR, bR, shift, p, i, s]; exact ⟨by linarith, by linarith⟩
              rw [hempty, measure_empty]; exact bot_le
      have hvol_union_le1 : volume (Ioo aD bD ∪ Ioo aR bR) ≤ 1 := by
        have hsub : Ioo aD bD ∪ Ioo aR bR ⊆ Ioo aD (aD + 3 / 4) := by
          intro t ht
          rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨h1, by dsimp only [aD, bD] at h1 h2 ⊢; linarith [min_le_left (1 / 2 + p) (1 / 2 + s)]⟩
          · exact ⟨by dsimp only [aD, aR] at h1 ⊢; linarith,
              by dsimp only [aD, bR] at h2 ⊢; linarith [min_le_left (3 / 4 + p) (1 / 2 + s)]⟩
        calc volume (Ioo aD bD ∪ Ioo aR bR)
            ≤ volume (Ioo aD (aD + 3 / 4)) := measure_mono hsub
          _ = ENNReal.ofReal (3 / 4) := by rw [Real.volume_Ioo]; ring_nf
          _ ≤ 1 := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
      calc ∫⁻ t : ℝ, volume {u : Fin (d + 1) → ℝ | Fin.cons t u ∈ inTower (d + 1) z σ \ inTrimTower δ (d + 1) z σ}
          ≤ ∫⁻ t : ℝ, (badT.indicator (fun _ => (1 : ENNReal)) t +
              (Ioo aD bD ∪ Ioo aR bR).indicator (fun _ => ENNReal.ofReal (7 * ((d + 1 : ℕ) : ℝ) * δ)) t) :=
            lintegral_mono hslice_le
        _ = volume badT + ENNReal.ofReal (7 * ((d + 1 : ℕ) : ℝ) * δ) * volume (Ioo aD bD ∪ Ioo aR bR) := by
            rw [lintegral_add_left (measurable_const.indicator hm_badT),
              lintegral_indicator hm_badT, setLIntegral_const, one_mul,
              lintegral_indicator (measurableSet_Ioo.union measurableSet_Ioo),
              setLIntegral_const]
        _ ≤ ENNReal.ofReal (7 * δ) + ENNReal.ofReal (7 * ((d + 1 : ℕ) : ℝ) * δ) * 1 :=
            add_le_add hvol_badT (mul_le_mul_of_nonneg_left hvol_union_le1 bot_le)
        _ = ENNReal.ofReal (7 * ((d + 2 : ℕ) : ℝ) * δ) := by
            rw [mul_one, ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; push_cast; ring

end SignedTowerBehrend
