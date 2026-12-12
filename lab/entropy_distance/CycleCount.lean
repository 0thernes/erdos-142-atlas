-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Rat.Cast.Order

/-! Count independent subsets of the five-window incidence pattern.
    A bit records each corner and a finite set records each side interior.
    No assumptions of probabilistic independence are needed. -/

namespace E1.CycleCount
open Finset

abbrev Sides (k : ℕ) := Finset (Fin (k-1)) × Finset (Fin (k-1)) × Finset (Fin (k-2))
abbrev Choice (k : ℕ) := Bool × Bool × Bool × Sides k

/-- The edges are AH, BH, BV, CV, ACD where H, V, D are the three
    interiors. A selection is legal if no edge is present in full. -/
abbrev legal (k : ℕ) (a b c : Bool) (s : Sides k) : Prop :=
  ((a || b) = true → s.1 ≠ univ) ∧
  ((b || c) = true → s.2.1 ≠ univ) ∧
  ((a && c) = true → s.2.2 ≠ univ)

def independent (k : ℕ) : Finset (Choice k) :=
  univ.filter fun w => legal k w.1 w.2.1 w.2.2.1 w.2.2.2

private def options (n : ℕ) (blocked : Bool) : Finset (Finset (Fin n)) :=
  if blocked then univ.erase univ else univ

private theorem mem_options (n : ℕ) (blocked : Bool) (s : Finset (Fin n)) :
    s ∈ options n blocked ↔ (blocked = true → s ≠ univ) := by
  cases blocked <;> simp [options]

private theorem fibres (k : ℕ) (a b c : Bool) :
    (∑ s : Sides k, if legal k a b c s then 1 else 0 : ℕ) =
    (options (k-1) (a || b)).card * ((options (k-1) (b || c)).card *
      (options (k-2) (a && c)).card) := by
  rw [← card_filter, ← card_product, ← card_product]
  congr 1
  ext s
  simp only [mem_filter, mem_univ, true_and, legal, mem_product, mem_options]

theorem count (k : ℕ) :
    (independent k).card =
    ∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
      (options (k-1) (a || b)).card * ((options (k-1) (b || c)).card *
        (options (k-2) (a && c)).card) := by
  unfold independent
  rw [card_filter, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro b _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro c _
  exact fibres k a b c

private theorem num_options (n : ℕ) (blocked : Bool) :
    ((options n blocked).card : ℚ) = (2:ℚ)^n - (if blocked then 1 else 0) := by
  have h : 1 ≤ (2:ℕ)^n := Nat.two_pow_pos n
  cases blocked <;> simp [options, card_erase_of_mem, Fintype.card_finset, Nat.cast_sub h]

theorem total (k : ℕ) (hk : 3 ≤ k) :
    Fintype.card (Choice k) = 2^(3*k-1) := by
  simp only [Choice, Sides, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin,
    Fintype.card_bool]
  rw [show 3*k-1 = 1 + (1 + (1 + ((k-1) + ((k-1) + (k-2))))) by omega]
  simp only [pow_add, pow_one]

theorem avoidance (k : ℕ) (hk : 3 ≤ k) :
    ((independent k).card : ℚ) / Fintype.card (Choice k) =
      ((1-(1/2:ℚ)^k)^2 + (1-2*(1/2:ℚ)^k)^3)/2 := by
  have he : 3*k-1 = (k-2)*3+5 := by omega
  have hs : k-1 = (k-2)+1 := by omega
  have ht : (1/2:ℚ)^k = 1/((2:ℚ)^(k-2)*4) := by
    rw [div_pow, one_pow, show (2:ℚ)^k = (2:ℚ)^(k-2)*4 by
      conv => lhs; rw [show k = (k-2)+2 by omega, pow_add]
      norm_num]
  rw [ht, total k hk, he, count]
  simp only [Fintype.sum_bool, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, num_options, Bool.true_or, Bool.false_or, Bool.true_and, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, hs, pow_add, pow_mul]
  field_simp
  ring

#print axioms total
#print axioms avoidance
end E1.CycleCount
