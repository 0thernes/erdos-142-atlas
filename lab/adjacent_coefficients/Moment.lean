-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Alexander Stephen Donahue, 2026
import Steps
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Exponential moments of the deficit in legal one-site extensions. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Finset Real
namespace Bulk
variable {α β : Type}

theorem expMean (W : Finset α) (f : α → ℝ) (a : ℝ)
    (h : W.card * a ≤ ∑ i ∈ W, f i) :
    (W.card : ℝ) * exp a ≤ ∑ i ∈ W, exp (f i) := by
  have lin (i : α) : (f i - a + 1) * exp a ≤ exp (f i) := by
    apply (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (f i-a)) (exp_pos a).le).trans
    rw [← Real.exp_add,sub_add_cancel]
  have lo : (W.card : ℝ) ≤ ∑ i ∈ W, (f i-a+1) := by
    rw [sum_add_distrib,sum_sub_distrib,sum_const,sum_const]
    simp only [nsmul_eq_mul,mul_one]
    linarith
  apply (mul_le_mul_of_nonneg_right lo (exp_pos a).le).trans
  rw [sum_mul]
  exact sum_le_sum fun i _ => lin i

variable [DecidableEq α] (P : Finset α → Prop) [DecidablePred P]

theorem meanBlocked {A C : Finset α} {k j : ℕ} (hk : 0 < k)
    (hA : A.card = k) (hj : 3 * (k-j) ≤ k) (hp : P A)
    (pair : ∀ {Z : Finset α} {x}, P Z → x ∉ Z → ¬ P (insert x Z) →
      ∃ y ∈ Z, ∃ z ∈ Z, y ≠ z ∧ ∀ Y : Finset α, y ∈ Y → z ∈ Y → ¬ P (insert x Y)) :
    (A.powersetCard j).card * (blocked P C A).card ≤
      3 * ∑ Y ∈ A.powersetCard j, (blocked P C Y).card := by
  let W := A.powersetCard j
  let D := blocked P C A
  have col : D.card * W.card ≤
      3 * ∑ x ∈ D, (W.filter fun Y => x ∈ blocked P C Y).card := by
    rw [mul_sum]
    calc
      _ = ∑ _x ∈ D, W.card := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro x hx
        obtain ⟨hxa,hn⟩ := mem_filter.mp hx
        obtain ⟨xc,xa⟩ := mem_sdiff.mp hxa
        obtain ⟨y,hy,z,hz,_,hw⟩ := pair hp xa hn
        let f (Y : Finset α) := Y ⊆ A → x ∈ blocked P C Y
        have e : W.filter f = W.filter fun Y => x ∈ blocked P C Y := by
          apply filter_congr
          exact fun Y hY => ⟨fun h => h (mem_powersetCard.mp hY).1, fun h _ => h⟩
        rw [← e, show W.card = k.choose j by simp [W,hA]]
        apply survivePair hk hA hj hy hz f
        exact fun Y yy zy sub => mem_filter.mpr
          ⟨mem_sdiff.mpr ⟨xc,fun t => xa (sub t)⟩,hw Y yy zy⟩
  rw [Nat.mul_comm, switchCount D W (fun x Y => x ∈ blocked P C Y)] at col
  apply col.trans
  apply Nat.mul_le_mul_left
  apply sum_le_sum
  intro Y _
  exact card_le_card (fun _ hx => (mem_filter.mp hx).2)

noncomputable def score (U : Finset α) (k R : ℕ) (q : ℝ) (A : Finset α) : ℝ :=
  exp (q/3 * ((R:ℝ) - k - (addable U P A).card))

theorem scoreBound {A C U : Finset α} {k R j : ℕ} {q : ℝ}
    (hq : 0 ≤ q) (hk : 0 < k) (hc : C ⊆ U) (hR : C.card = R)
    (hs : A ⊆ C) (hA : A.card = k) (hj : 3 * (k-j) ≤ k) (hp : P A)
    (pair : ∀ {Z : Finset α} {x}, P Z → x ∉ Z → ¬ P (insert x Z) →
      ∃ y ∈ Z, ∃ z ∈ Z, y ≠ z ∧ ∀ Y : Finset α, y ∈ Y → z ∈ Y → ¬ P (insert x Y)) :
    ((k.choose j : ℕ) : ℝ) * score P U k R q A ≤
      ∑ Y ∈ A.powersetCard j, exp (q * (blocked P C Y).card) := by
  let W := A.powersetCard j
  have e : W.card = k.choose j := by simp [W,hA]
  rw [← e]
  apply expMean W (fun Y => q * (blocked P C Y).card)
  rw [← mul_sum]
  have sub : addable C P A ⊆ addable U P A := by
    intro x hx
    obtain ⟨hxa,hpa⟩ := mem_filter.mp hx
    obtain ⟨xc,xa⟩ := mem_sdiff.mp hxa
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hc xc,xa⟩,hpa⟩
  have eq := splitCount P C A hs
  have kR := card_le_card hs
  rw [hR,hA] at eq
  rw [hR,hA] at kR
  have hle : R ≤ k + (addable U P A).card + (blocked P C A).card := by
    have := card_le_card sub
    omega
  have hle' : (R:ℝ) ≤ k + (addable U P A).card + (blocked P C A).card := by
    exact_mod_cast hle
  have h₁ : (W.card:ℝ) * (blocked P C A).card ≤
      3 * ∑ Y ∈ W, ((blocked P C Y).card:ℝ) := by
    exact_mod_cast meanBlocked P (C:=C) hk hA hj hp pair
  have h₂ := mul_le_mul_of_nonneg_left
    (show (R:ℝ) - k - (addable U P A).card ≤ (blocked P C A).card by linarith)
    (Nat.cast_nonneg (α:=ℝ) W.card)
  linarith only [mul_le_mul_of_nonneg_left (h₂.trans h₁) hq]

#print axioms expMean
#print axioms meanBlocked
#print axioms scoreBound
end Bulk
