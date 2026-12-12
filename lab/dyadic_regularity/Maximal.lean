import Dyadic

/-! One-sided maximal estimates on arbitrary blocks including the initial balance. -/
namespace Backward
noncomputable section

variable (x : ℕ → ℝ) (s : ℝ)

def total (a h : ℕ) := ∑ i ∈ Finset.range h, x (a+i)

theorem extend (a h : ℕ) : total x a (h+1) = total x a h + x (a+h) :=
  Finset.sum_range_succ _ _

def debt : ℕ → ℝ
  | 0 => 0
  | j+1 => max 0 (debt j + x j - s)

theorem nonneg (j : ℕ) : 0 ≤ debt x s j := by
  cases j
  · exact le_rfl
  · rw [debt]; exact le_max_left _ _

theorem dominates (a h : ℕ) :
    total x a h ≤ debt x s (a+h) + (h:ℝ)*s := by
  induction h with
  | zero => simpa [total] using nonneg x s a
  | succ h ih =>
    rw [extend, ← Nat.add_assoc, debt, Nat.cast_succ]
    linarith [le_max_right (0:ℝ) (debt x s (a+h) + x (a+h) - s)]

variable (hx : ∀ j, 0 ≤ x j) (hs : 0 ≤ s)

include hx hs in
theorem carry (a h : ℕ) :
    debt x s (a+h) ≤ total x a h + max 0 (debt x s a - (h:ℝ)*s) := by
  induction h with
  | zero => simp [total]
  | succ h ih =>
    rw [extend, ← Nat.add_assoc, debt, Nat.cast_succ]
    have hp : 0 ≤ total x a h := Finset.sum_nonneg (fun _ _ => hx _)
    have hm := le_max_left (0:ℝ) (debt x s a - (h+1:ℝ)*s)
    have hn := le_max_right (0:ℝ) (debt x s a - (h+1:ℝ)*s)
    apply max_le
    · linarith [hx (a+h)]
    rcases max_choice (0:ℝ) (debt x s a - h*s) with eq|eq <;>
      rw [eq] at ih <;> linarith

variable {H : ℕ} {C : ℝ} (hH : 0 < H) (hc : ∀ a, total x a H ≤ C)
include hx hs hH hc in
theorem bounded (rate : C ≤ H*s) (j : ℕ) : debt x s j ≤ C := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hi : H ≤ j
    · let a := j-H
      have ha : a+H=j := by unfold a; omega
      have hu := carry x s hx hs a H
      rw [ha, max_eq_left (sub_nonpos.mpr ((ih a (by omega)).trans rate)), add_zero] at hu
      exact hu.trans (hc a)
    have hu := carry x s hx hs 0 j
    have hm : total x 0 j ≤ total x 0 H := by
      unfold total
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      exact fun i _ _ => hx _
    rw [zero_add, debt, max_eq_left (sub_nonpos.mpr (by positivity)), add_zero] at hu
    exact hu.trans (hm.trans (hc 0))

def bad (a h : ℕ) :=
  (Finset.range h).filter (fun i => 0 < debt x s (a+i+1))

include hx in
theorem charge (a h : ℕ) :
    ((bad x s a h).card:ℝ)*s + debt x s (a+h) ≤ debt x s a + total x a h := by
  induction h with
  | zero => simp [bad,total]
  | succ h ih =>
    rw [extend, ← Nat.add_assoc]
    have ha : h ∉ bad x s a h := by simp [bad]
    have he : bad x s a (h+1) =
        if 0 < debt x s (a+h+1) then insert h (bad x s a h) else bad x s a h := by
      unfold bad
      rw [Finset.range_add_one, Finset.filter_insert]
    rw [he]
    split
    next hd =>
      rw [Finset.card_insert_of_notMem ha, Nat.cast_succ]
      have hp : 0 ≤ debt x s (a+h) + x (a+h) - s := by
        rw [debt] at hd
        by_contra! h
        rw [max_eq_left h.le] at hd
        exact lt_irrefl _ hd
      rw [debt, max_eq_right hp]
      linarith
    next hd =>
      linarith [nonneg x s (a+h), hx (a+h)]

include hx hs hH hc in
theorem weak (a : ℕ) : ((bad x s a H).card:ℝ)*s ≤ 2*C := by
  by_cases rate : C ≤ H*s
  · linarith [charge x s hx a H, bounded x s hx hs hH hc rate a, hc a, nonneg x s (a+H)]
  have hh : (bad x s a H).card ≤ H := by
    exact (Finset.card_filter_le _ _).trans (by simp)
  have hu := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh : ((bad x s a H).card:ℝ) ≤ H) hs
  have hp : 0 ≤ (H:ℝ)*s := by positivity
  linarith

end
end Backward
#print axioms Backward.weak
