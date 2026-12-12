-- SPDX-License-Identifier: MIT OR Apache-2.0
-- Alexander Stephen Donahue, 2026
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
An elementary lower bound for any positive common multiple of the integers
from 1 to B. The divisibility induction clears denominators in a difference
of reciprocals, so no division on the natural numbers is required.
-/

namespace Grid142

open Finset

/-- Every entry in the binomial row of index n, multiplied by n + 1,
divides every common multiple of the first n + 1 positive integers. -/
theorem scaled_choose_dvd {B M : ℕ}
    (hm : ∀ d : ℕ, 1 ≤ d → d ≤ B → d ∣ M)
    {n i : ℕ} (hn : n + 1 ≤ B) (hi : i ≤ n) :
    (n + 1) * n.choose i ∣ M := by
  induction i generalizing n with
  | zero =>
    rw [Nat.choose_zero_right, Nat.mul_one]
    exact hm _ (Nat.succ_pos _) hn
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      let D := (n + 1 + 1) * (n + 1).choose (i + 1)
      have h₁ : (i + 1) * D ∣ (n + 1 + 1) * M := by
        unfold D
        rw [Nat.mul_left_comm, Nat.mul_comm (i + 1), ← Nat.add_one_mul_choose_eq]
        exact Nat.mul_dvd_mul_left _ (ih (n := n) (by omega) (by omega))
      have h₂ : (i + 1) * D ∣ (n + 1 - i) * M := by
        unfold D
        rw [Nat.mul_left_comm, Nat.mul_comm (i + 1), Nat.choose_succ_right_eq,
          Nat.mul_comm ((n + 1).choose i), ← Nat.mul_left_comm]
        exact Nat.mul_dvd_mul_left _ (ih (n := n + 1) hn (by omega))
      have h := Nat.dvd_sub h₁ h₂
      rw [← Nat.sub_mul, show n + 1 + 1 - (n + 1 - i) = i + 1 by omega] at h
      exact Nat.dvd_of_mul_dvd_mul_left (Nat.succ_pos i) h

/-- The least common multiple of 1 through B is at least 2^(B−1).
The statement also applies directly to any positive common multiple. -/
theorem lower_lcm {B M : ℕ} (hB : 1 ≤ B) (hM : 0 < M)
    (hm : ∀ d : ℕ, 1 ≤ d → d ≤ B → d ∣ M) :
    2 ^ (B - 1) ≤ M := by
  cases B with
  | zero => omega
  | succ n =>
    change 2 ^ n ≤ M
    calc
      2 ^ n = ∑ i ∈ range (n + 1), n.choose i := (Nat.sum_range_choose n).symm
      _ ≤ ∑ _i ∈ range (n + 1), n.choose (n / 2) :=
        sum_le_sum fun i _ => Nat.choose_le_middle i n
      _ = (n + 1) * n.choose (n / 2) := by
        rw [sum_const_nat (m := n.choose (n / 2)) (fun _ _ => rfl), card_range]
      _ ≤ M := Nat.le_of_dvd hM (scaled_choose_dvd hm le_rfl (by omega))

#print axioms scaled_choose_dvd
#print axioms lower_lcm

end Grid142
