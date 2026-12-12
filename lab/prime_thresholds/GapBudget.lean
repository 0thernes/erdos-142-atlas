-- SPDX-License-Identifier: MIT OR Apache-2.0
-- Alexander Stephen Donahue, 2026
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Find

/-!
A local-to-global deficit bound. Windows [a,a+D] include both endpoints.
Only the interior slots 1,...,q-1 are charged. No disjointness of the
initial witnesses is assumed.
-/

namespace Grid142
open Finset

private theorem good_piece {w : ℕ → ℕ} {j l p b : ℕ} (hlp : l ≤ p)
    (good : ∀ x, p ≤ x → x < b → j ≤ w x) :
    (b-p)*j ≤ ∑ x ∈ Ico l b, w x := by
  calc
    (b-p)*j = ∑ _x ∈ Ico p b, j := by
      rw [sum_const_nat (fun _ _ => rfl : ∀ _x ∈ Ico p b, j = j), Nat.card_Ico]
    _ ≤ ∑ x ∈ Ico p b, w x := by
      exact sum_le_sum fun x hx => good x (mem_Ico.mp hx).1 (mem_Ico.mp hx).2
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
      intro x hx
      exact mem_Ico.mpr ⟨hlp.trans (mem_Ico.mp hx).1,(mem_Ico.mp hx).2⟩

/-- A deficient slot needs only one high window whose interior contains it.
For the first deficient slot choose that window, pay for up to 2D slots,
and keep the uncovered suffix of the sum. Any later deficient slot still
requiring payment has a witness disjoint from the one just used. -/
theorem gap_budget_of_witness {q D j h : ℕ} (w : ℕ → ℕ)
    (hh : 2*D*j ≤ h)
    (hw : ∀ b, 1 ≤ b → b < q → w b < j →
      ∃ a, a < b ∧ b < a+D ∧ a+D ≤ q ∧ h ≤ ∑ x ∈ Icc a (a+D), w x) :
    (q-1)*j ≤ ∑ x ∈ Icc 0 q, w x := by
  classical
  have aux : ∀ fuel l p : ℕ, q+1 ≤ l+fuel → l ≤ q+1 → l ≤ p → 1 ≤ p →
      (∀ b, p ≤ b → b < q → w b < j →
        ∃ a, l ≤ a ∧ a < b ∧ b < a+D ∧ a+D ≤ q ∧ h ≤ ∑ x ∈ Icc a (a+D), w x) →
      (q-p)*j ≤ ∑ x ∈ Ico l (q+1), w x := by
    intro fuel
    induction fuel with
    | zero =>
      intro l p hf hl hlp _ _
      rw [show q-p = 0 by omega, Nat.zero_mul]
      exact Nat.zero_le _
    | succ t ih =>
      intro l p hf hl hlp hp wit
      by_cases bad : ∃ b, p ≤ b ∧ b < q ∧ w b < j
      · let b := Nat.find bad
        have spec : p ≤ b ∧ b < q ∧ w b < j := Nat.find_spec bad
        obtain ⟨a,hla,hab,hba,ha,cost⟩ := wit b spec.1 spec.2.1 spec.2.2
        have left : (a-p)*j ≤ ∑ x ∈ Ico l a, w x := by
          refine good_piece hlp ?_
          intro x hx hxa
          by_contra hm
          have minb : b ≤ x := Nat.find_min' bad ⟨hx,by omega,by omega⟩
          omega
        have right : (q-(a+2*D))*j ≤ ∑ x ∈ Ico (a+D+1) (q+1), w x := by
          refine ih (a+D+1) (a+2*D) (by omega) (by omega) (by omega) (by omega) ?_
          intro y hy hyq hyw
          obtain ⟨s,_,hsy,hys,hs,cs⟩ := wit y (by omega) hyq hyw
          exact ⟨s,by omega,hsy,hys,hs,cs⟩
        have count : q-p ≤ a-p + 2*D + (q-(a+2*D)) := by omega
        have val := Nat.mul_le_mul_right j count
        rw [Nat.add_mul, Nat.add_mul] at val
        rw [← Ico_add_one_right_eq_Icc] at cost
        rw [← sum_Ico_consecutive w hla (show a ≤ q+1 by omega),
          ← sum_Ico_consecutive w (show a ≤ a+D+1 by omega) (show a+D+1 ≤ q+1 by omega)]
        omega
      · refine le_trans (good_piece (w := w) (b := q) (j := j) hlp ?_) ?_
        · intro x hx hxq
          by_contra hm
          exact bad ⟨x,hx,hxq,by omega⟩
        · refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
          intro x hx
          exact mem_Ico.mpr ⟨(mem_Ico.mp hx).1, Nat.lt_succ_of_lt (mem_Ico.mp hx).2⟩
  rw [← Ico_add_one_right_eq_Icc]
  refine aux (q+1) 0 1 (by omega) (by omega) (by omega) (by omega) ?_
  intro b hb hbq hbj
  obtain ⟨a,hw'⟩ := hw b hb hbq hbj
  exact ⟨a,Nat.zero_le _,hw'⟩

/-- Each bad internal gap forces a deficit h in every length-D+1
window containing it strictly between the endpoints. -/
theorem gap_budget {q D j h : ℕ} (w : ℕ → ℕ)
    (hD : 2 ≤ D) (hDq : D ≤ q) (hh : 2*D*j ≤ h)
    (hw : ∀ b a, 1 ≤ b → b < q → w b < j → a < b → b < a+D → a+D ≤ q →
      h ≤ ∑ x ∈ Icc a (a+D), w x) :
    (q-1)*j ≤ ∑ x ∈ Icc 0 q, w x := by
  apply gap_budget_of_witness w hh
  intro b hb hbq hbj
  let a := min (b-1) (q-D)
  have h₁ : a < b := by unfold a; omega
  have h₂ : b < a+D := by unfold a; omega
  have h₃ : a+D ≤ q := by unfold a; omega
  exact ⟨a,h₁,h₂,h₃,hw b a hb hbq hbj h₁ h₂ h₃⟩

/-- If the global target is cheaper than paying 2D slots, even a single
witness window suffices. This gives a uniform minimum condition. -/
theorem gap_budget_min {q D j h : ℕ} (w : ℕ → ℕ)
    (hh : min (q-1) (2*D) * j ≤ h)
    (hw : ∀ b, 1 ≤ b → b < q → w b < j →
      ∃ a, a < b ∧ b < a+D ∧ a+D ≤ q ∧ h ≤ ∑ x ∈ Icc a (a+D), w x) :
    (q-1)*j ≤ ∑ x ∈ Icc 0 q, w x := by
  by_cases hs : q-1 ≤ 2*D
  · rw [min_eq_left hs] at hh
    by_cases bad : ∃ b, 1 ≤ b ∧ b < q ∧ w b < j
    · obtain ⟨b,hb,hbq,hbj⟩ := bad
      obtain ⟨a,_,_,ha,hw'⟩ := hw b hb hbq hbj
      refine le_trans (hh.trans hw') (sum_le_sum_of_subset_of_nonneg ?_
        (fun _ _ _ => Nat.zero_le _))
      intro x hx
      exact mem_Icc.mpr ⟨Nat.zero_le _,(mem_Icc.mp hx).2.trans ha⟩
    · refine le_trans (good_piece (w := w) (l := 0) (p := 1) (b := q)
        (j := j) (by omega) ?_) ?_
      · intro x hx hxq
        by_contra hm
        exact bad ⟨x,hx,hxq,by omega⟩
      · refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
        intro x hx
        exact mem_Icc.mpr ⟨Nat.zero_le _,(mem_Ico.mp hx).2.le⟩
  · rw [min_eq_right (by omega : 2*D ≤ q-1)] at hh
    exact gap_budget_of_witness w hh hw

#print axioms gap_budget_min
#print axioms gap_budget_of_witness
#print axioms gap_budget
end Grid142
