-- SPDX-License-Identifier: Apache-2.0
import Std

/-!
Sequential at-most-k counters in the finite AG(3,5) calculation.

The inputs x i are truth values of the signed literals. In particular, a
negative input in the holes counter means the complement of a point bit.
The clauses below are given in implication form. Auxiliary row i represents
the prefix ending at input i, and column j has threshold j+1. The last
allocated row is unused, as in add_at_most_k_seq in lrat_certify_70.py.

This file proves the semantics of the mathematical clause family. Its
variables are abstract. Byte serialization, variable allocation across
counters, and proof checking are separate questions.
-/

namespace AG35Counter

def ones (x : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i+1 => ones x i + if x i then 1 else 0

theorem ones_eq_countP (x : Nat → Bool) (n : Nat) :
    ones x n = (List.range n).countP x := by
  induction n with
  | zero => rfl
  | succ i ih =>
    cases h : x i <;> simp [ones, ih, List.range_succ, List.countP_append, h]

/-- An internal row is i+1, with predecessor i. The last input only
    contributes the closing overflow clause. -/
structure Clauses (x : Nat → Bool) (s : Nat → Nat → Bool) (n k : Nat) : Prop where
  first : x 0 = true → s 0 0 = true
  higher : ∀ j, j+1 < k → s 0 (j+1) = false
  input : ∀ i, i+2 < n → x (i+1) = true → s (i+1) 0 = true
  carryZero : ∀ i, i+2 < n → s i 0 = true → s (i+1) 0 = true
  step : ∀ i j, i+2 < n → j+1 < k →
    x (i+1) = true → s i j = true → s (i+1) (j+1) = true
  carry : ∀ i j, i+2 < n → j+1 < k →
    s i (j+1) = true → s (i+1) (j+1) = true
  overflow : ∀ i, i+2 < n → x (i+1) = true → s i (k-1) = false
  last : x (n-1) = true → s (n-2) (k-1) = false

variable {x : Nat → Bool} {s : Nat → Nat → Bool} {n k : Nat}

/-- Every reached threshold must be true. The reverse implication need
    not hold for arbitrary satisfying auxiliary assignments. -/
theorem forced (h : Clauses x s n k) (i : Nat) (hi : i+1 < n) :
    ∀ j, j < k → j < ones x (i+1) → s i j = true := by
  induction i with
  | zero =>
    intro j _ hj
    simp only [ones] at hj
    cases hx : x 0 with
    | false => simp [hx] at hj
    | true =>
      simp [hx] at hj
      have : j = 0 := by omega
      subst j
      exact h.first hx
  | succ i ih =>
    intro j hj hc
    have prev := ih (by omega)
    cases hx : x (i+1) with
    | false =>
      rw [ones, hx] at hc
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc
      cases j with
      | zero => exact h.carryZero i hi (prev 0 hj hc)
      | succ j => exact h.carry i j hi hj (prev _ hj hc)
    | true =>
      rw [ones, hx] at hc
      simp only [↓reduceIte] at hc
      cases j with
      | zero => exact h.input i hi hx
      | succ j => exact h.step i j hi hj hx (prev j (by omega) (by omega))

theorem sound (hn : 2 ≤ n) (hk : 1 ≤ k) (h : Clauses x s n k) :
    ones x n ≤ k := by
  suffices aux : ∀ m, m ≤ n → ones x m ≤ k from aux n (Nat.le_refl _)
  intro m
  induction m with
  | zero => intro _; simp [ones]
  | succ i ih =>
    intro hi
    have prev := ih (by omega)
    rw [ones]
    cases hx : x i with
    | false => simpa using prev
    | true =>
      simp only [↓reduceIte]
      by_cases hw : ones x i < k
      · omega
      cases i with
      | zero => simp [ones] at hw; omega
      | succ r =>
        have top := forced h r (by omega) (k-1) (by omega) (by omega)
        have off : s r (k-1) = false := by
          by_cases ht : r+2 < n
          · exact h.overflow r ht hx
          have en : n = r+2 := by omega
          subst n
          exact h.last hx
        simp [off] at top

def exactRows (x : Nat → Bool) (i j : Nat) : Bool :=
  decide (j < ones x (i+1))

theorem complete (hn : 2 ≤ n) (hk : 1 ≤ k) (hb : ones x n ≤ k) :
    Clauses x (exactRows x) n k := by
  have bound (m : Nat) (hm : m ≤ n) : ones x m ≤ k := by
    have mono : ∀ a b, a ≤ b → ones x a ≤ ones x b := by
      intro a b hab
      induction hab with
      | refl => exact Nat.le_refl _
      | step _ ih => rw [ones]; exact Nat.le_trans ih (Nat.le_add_right _ _)
    exact Nat.le_trans (mono m n hm) hb
  have off (i : Nat) (hi : i+2 ≤ n) (hx : x (i+1) = true) :
      exactRows x i (k-1) = false := by
    have b := bound (i+2) hi
    rw [ones, hx] at b
    simp only [↓reduceIte] at b
    simp only [exactRows, decide_eq_false_iff_not]
    omega
  constructor
  · intro hx
    simp [exactRows, ones, hx]
  · intro j _
    cases hx : x 0 <;> simp [exactRows, ones, hx]
  · intro i _ hx
    simp only [exactRows, decide_eq_true_eq]
    rw [ones, hx]
    simp
  · intro i _ hp
    simp only [exactRows, decide_eq_true_eq] at hp ⊢
    rw [ones]
    exact Nat.lt_of_lt_of_le hp (Nat.le_add_right _ _)
  · intro i j _ _ hx hp
    simp only [exactRows, decide_eq_true_eq] at hp ⊢
    rw [ones, hx]
    simp [hp]
  · intro i j _ _ hp
    simp only [exactRows, decide_eq_true_eq] at hp ⊢
    rw [ones]
    exact Nat.lt_of_lt_of_le hp (Nat.le_add_right _ _)
  · intro i hi hx
    exact off i (by omega) hx
  · intro hx
    apply off (n-2) (by omega)
    rw [show n-2+1 = n-1 by omega]
    exact hx

/-- The general nontrivial branch. All AG(3,5) counters have n = 25
    and k between 9 and 18, inclusive. -/
theorem counter_iff (hn : 2 ≤ n) (hk : 1 ≤ k) (x : Nat → Bool) :
    (∃ s, Clauses x s n k) ↔ (List.range n).countP x ≤ k := by
  rw [← ones_eq_countP]
  exact ⟨fun ⟨_, h⟩ => sound hn hk h, fun hb => ⟨_, complete hn hk hb⟩⟩

#print axioms ones_eq_countP
#print axioms forced
#print axioms sound
#print axioms complete
#print axioms counter_iff

end AG35Counter
