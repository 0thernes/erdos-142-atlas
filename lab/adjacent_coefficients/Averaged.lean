-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Alexander Stephen Donahue, 2026
import Moment
import Cancel

/-! Sum the loss over the full level, allowing arbitrary overlapping containers. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Finset Real
namespace Bulk

variable {α : Type} [DecidableEq α]
variable (P : Finset α → Prop) [DecidablePred P]

theorem scoreContainer {C U : Finset α} {k R j : ℕ} {q : ℝ}
    (hq : 0 ≤ q) (hk : 0 < k) (hc : C ⊆ U) (hR : C.card = R)
    (hjk : j ≤ k) (hj : 3 * (k-j) ≤ k)
    (down : ∀ A B, A ⊆ B → P B → P A)
    (pair : ∀ {Z : Finset α} {x}, P Z → x ∉ Z → ¬ P (insert x Z) →
      ∃ y ∈ Z, ∃ z ∈ Z, y ≠ z ∧ ∀ Y : Finset α, y ∈ Y → z ∈ Y → ¬ P (insert x Y))
    (cancel : ∀ b : ℕ, ((R-j-b).choose (k-j) : ℝ) * exp (q*b) ≤
      ((R-j).choose (k-j) : ℝ)) :
    (∑ A ∈ level C P k, score P U k R q A) ≤ (R.choose k : ℝ) := by
  let F := level C P k
  let W := C.powersetCard j
  let g (Y : Finset α) := exp (q * (blocked P C Y).card)
  have row (A) (ha : A ∈ F) :
      (k.choose j : ℝ) * score P U k R q A ≤
      ∑ Y ∈ W, if Y ⊆ A then g Y else 0 := by
    obtain ⟨ha,hp⟩ := mem_filter.mp ha
    obtain ⟨hs,hlen⟩ := mem_powersetCard.mp ha
    have eq : W.filter (fun Y => Y ⊆ A) = A.powersetCard j := by
      ext Y
      simp only [W,mem_filter,mem_powersetCard]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans hs,h.2⟩,h.1⟩⟩
    rw [← sum_filter,eq]
    exact scoreBound P hq hk hc hR hs hlen hj hp pair
  have col (Y) (hy : Y ∈ W) :
      (∑ A ∈ F, if Y ⊆ A then g Y else 0) ≤ ((R-j).choose (k-j) : ℝ) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have h := completions P (k:=k) hR hy (le_refl _) down
    have e : ((F.filter fun A => Y ⊆ A).card : ℝ) ≤
        ((R-j-(blocked P C Y).card).choose (k-j) : ℝ) := by exact_mod_cast h
    exact (mul_le_mul_of_nonneg_right e (exp_pos _).le).trans (cancel _)
  have a := sum_le_sum row
  have b := sum_le_sum col
  rw [← mul_sum,sum_comm] at a
  have e : W.card = R.choose j := by simp [W,hR]
  rw [sum_const,nsmul_eq_mul,e,← Nat.cast_mul,← Nat.choose_mul hjk,Nat.cast_mul,mul_comm] at b
  have pos : (0:ℝ) < k.choose j := by exact_mod_cast Nat.choose_pos hjk
  exact le_of_mul_le_mul_left (a.trans b) pos

theorem scoreCover {U : Finset α} {k R j : ℕ} {q : ℝ} (Cs : Finset (Finset α))
    (sizes : ∀ C ∈ Cs, C ⊆ U ∧ C.card = R)
    (cover : ∀ A ∈ level U P k, ∃ C ∈ Cs, A ⊆ C)
    (hq : 0 ≤ q) (hk : 0 < k) (hjk : j ≤ k) (hj : 3 * (k-j) ≤ k)
    (down : ∀ A B, A ⊆ B → P B → P A)
    (pair : ∀ {Z : Finset α} {x}, P Z → x ∉ Z → ¬ P (insert x Z) →
      ∃ y ∈ Z, ∃ z ∈ Z, y ≠ z ∧ ∀ Y : Finset α, y ∈ Y → z ∈ Y → ¬ P (insert x Y))
    (cancel : ∀ b : ℕ, ((R-j-b).choose (k-j) : ℝ) * exp (q*b) ≤
      ((R-j).choose (k-j) : ℝ)) :
    (∑ A ∈ level U P k, score P U k R q A) ≤ (Cs.card : ℝ) * (R.choose k : ℝ) := by
  let F := level U P k
  let f := score P U k R q
  have low (A) (ha : A ∈ F) :
      f A ≤ ∑ C ∈ Cs, if A ⊆ C then f A else 0 := by
    obtain ⟨C,hc,ac⟩ := cover A ha
    rw [← sum_filter]
    exact single_le_sum (f := fun _ => f A) (fun _ _ => (exp_pos _).le) (mem_filter.mpr ⟨hc,ac⟩)
  have high (C) (hc : C ∈ Cs) :
      (∑ A ∈ F, if A ⊆ C then f A else 0) ≤ (R.choose k : ℝ) := by
    obtain ⟨sub,len⟩ := sizes C hc
    rw [← sum_filter]
    refine le_trans ?_ (scoreContainer P hq hk sub len hjk hj down pair cancel)
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => (exp_pos _).le)
    intro A ha
    obtain ⟨hl,hs⟩ := mem_filter.mp ha
    obtain ⟨hw,hp⟩ := mem_filter.mp hl
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hs,(mem_powersetCard.mp hw).2⟩,hp⟩
  have h := sum_le_sum low
  have g := sum_le_sum high
  rw [sum_comm] at h
  rw [sum_const,nsmul_eq_mul] at g
  exact h.trans g

/-- An exponential upper bound for the deficit of the average number of extensions. -/
theorem moment {U : Finset α} {k R j : ℕ} {q : ℝ} (Cs : Finset (Finset α))
    (sizes : ∀ C ∈ Cs, C ⊆ U ∧ C.card = R)
    (cover : ∀ A ∈ level U P k, ∃ C ∈ Cs, A ⊆ C)
    (hq : 0 ≤ q) (hk : 0 < k) (hjk : j ≤ k) (hj : 3 * (k-j) ≤ k)
    (pos : 0 < (level U P k).card)
    (down : ∀ A B, A ⊆ B → P B → P A)
    (pair : ∀ {Z : Finset α} {x}, P Z → x ∉ Z → ¬ P (insert x Z) →
      ∃ y ∈ Z, ∃ z ∈ Z, y ≠ z ∧ ∀ Y : Finset α, y ∈ Y → z ∈ Y → ¬ P (insert x Y))
    (cancel : ∀ b : ℕ, ((R-j-b).choose (k-j) : ℝ) * exp (q*b) ≤
      ((R-j).choose (k-j) : ℝ)) :
    ((level U P k).card : ℝ) * exp (q/3 * ((R:ℝ)-k -
      ((k:ℝ)+1) * (level U P (k+1)).card / (level U P k).card)) ≤
      (Cs.card : ℝ) * (R.choose k : ℝ) := by
  refine le_trans ?_ (scoreCover P Cs sizes cover hq hk hjk hj down pair cancel)
  apply expMean _ (fun A => q/3 * ((R:ℝ) - k - (addable U P A).card))
  have ne : ((level U P k).card : ℝ) ≠ 0 := by positivity
  rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, ← Nat.cast_sum,
    extensions U P k down,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  apply le_of_eq
  field_simp

#print axioms scoreContainer
#print axioms scoreCover
#print axioms moment

/-- Harmonic loss from the final k-j choices of an ordered k-set. -/
noncomputable def rate (R k j : ℕ) : ℝ :=
  ∑ i ∈ range (k-j), (1:ℝ) / ((R-j-i : ℕ) : ℝ)

theorem rate_pos {R k j : ℕ} (h : j < k) (hR : k ≤ R) : 0 < rate R k j := by
  apply sum_pos
  · intro i hi
    have v := mem_range.mp hi
    have e : 0 < R-j-i := by omega
    positivity
  · exact nonempty_range_iff.mpr (by omega)

def count3 (n k : ℕ) := (level (range n) Free3 k).card

noncomputable def avg3 (n k : ℕ) : ℝ :=
  ((k:ℝ)+1) * (count3 n (k+1):ℝ) / (count3 n k:ℝ)

/-- Exponential inequality with all cover hypotheses explicit. -/
theorem tripleMoment {n k R j : ℕ} (Cs : Finset (Finset ℕ))
    (sizes : ∀ C ∈ Cs, C ⊆ range n ∧ C.card = R)
    (cover : ∀ A ∈ level (range n) Free3 k, ∃ C ∈ Cs, A ⊆ C)
    (hj : j < k) (hk : k ≤ R) (band : 3*(k-j) ≤ k) (pos : 0 < count3 n k) :
    (count3 n k : ℝ) * exp (rate R k j / 3 * ((R:ℝ) - k - avg3 n k)) ≤
      (Cs.card : ℝ) * (R.choose k : ℝ) := by
  exact moment Free3 Cs sizes cover (rate_pos hj hk).le (by omega) hj.le band pos
    free3_down pair_witness (fun b => harmonicCancellation (R-j) b (k-j) (by omega) (by omega))

/-- The adjacent-ratio lower bound for triples, including the full harmonic rate.
    Positive t_k and j < k ≤ R exclude empty-level or zero-rate division. -/
theorem tripleLower {n k R j : ℕ} (Cs : Finset (Finset ℕ))
    (sizes : ∀ C ∈ Cs, C ⊆ range n ∧ C.card = R)
    (cover : ∀ A ∈ level (range n) Free3 k, ∃ C ∈ Cs, A ⊆ C)
    (hj : j < k) (hk : k ≤ R) (band : 3*(k-j) ≤ k) (pos : 0 < count3 n k) :
    (R:ℝ) - k - 3 / rate R k j * log ((Cs.card : ℝ) * R.choose k / count3 n k)
      ≤ avg3 n k := by
  have h := tripleMoment Cs sizes cover hj hk band pos
  have hp : (0:ℝ) < count3 n k := by exact_mod_cast pos
  have e := (le_div_iff₀ hp).mpr ((mul_comm _ _).le.trans h)
  have hlog := Real.log_le_log (exp_pos _) e
  rw [Real.log_exp] at hlog
  have ht := rate_pos hj hk
  rw [div_mul_eq_mul_div, sub_le_comm, le_div_iff₀ ht]
  linarith only [hlog]

#print axioms rate_pos
#print axioms tripleMoment
#print axioms tripleLower
end Bulk
