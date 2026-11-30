/-
Copyright (c) 2026 Alexander Stephen Donahue (Independent Researcher, 0thernes).
Licensed under Apache-2.0.
Kernel-Checked Problem Reductions, NonVacuity Witnesses, and AdversarialTests
(0thernes-research-publishing §4.3 — REDUCTION_ONLY; Erdős #142 remains OPEN).
Zero-Mathlib, zero-Classical.choice Lean 4.35.0!
-/

import Neon4Erdos142.Core

namespace Neon4Erdos142

/-! ### 1. Exact Dyadic Telescoping Product Identity (in `Nat`, exact!) -/

/-- Product `∏_{j < J} f j`. -/
def natProd (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | J + 1 => natProd f J * f J

/-- **Exact Dyadic Telescoping Identity**:
    For ANY sequence `r : Nat → Nat` and any `J : Nat`,
      `r (2^J) * ∏_{j < J} (2 * r (2^j)) = (2^J * r 1) * ∏_{j < J} r (2^(j+1))`.
    Dividing both sides by `r (2^J) * r 1 * ∏ r(2^(j+1))` recovers
    `∏_{j < J} (2 * r(2^j) / r(2^(j+1))) = 2^J / r(2^J)` with ZERO reals or division! -/
theorem dyadic_telescoping_identity (r : Nat → Nat) (J : Nat) :
    r (2 ^ J) * natProd (fun j => 2 * r (2 ^ j)) J =
    (2 ^ J * r 1) * natProd (fun j => r (2 ^ (j + 1))) J := by
  induction J with
  | zero =>
    simp [natProd]
  | succ n ih =>
    simp only [natProd, Nat.pow_succ]
    -- Rearrange purely by Nat.mul_comm and Nat.mul_assoc!
    calc
      r (2 ^ n * 2) * (natProd (fun j => 2 * r (2 ^ j)) n * (2 * r (2 ^ n)))
          = (r (2 ^ n) * natProd (fun j => 2 * r (2 ^ j)) n) * (2 * r (2 ^ n * 2)) := by
            ac_rfl
      _ = ((2 ^ n * r 1) * natProd (fun j => r (2 ^ (j + 1))) n) * (2 * r (2 ^ n * 2)) := by
            rw [ih]
      _ = (2 ^ n * 2 * r 1) * (natProd (fun j => r (2 ^ (j + 1))) n * r (2 ^ n * 2)) := by
            ac_rfl

/-! ### 2. Pigeonhole Adjacent-Ratio Min-Factor Theorem (Engine of `r_3/r_65 → 0`) -/

/-- **Pigeonhole Adjacent-Ratio Reduction Theorem**:
    Given any sequence `a : Nat → Nat` of positive integers (`∀ i ≤ m, 0 < a i`) and positive
    `p, q : Nat`, if the global separation holds:
      `q ^ m * a 0 < p ^ m * a m`
    then there MUST exist an adjacent index `j < m` such that
      `q * a j < p * a (j + 1)`.
    (Instantiating `a j = r_{3+j}(N)` with `m = 62` is the exact kernel glue extracting
    an adjacent pair `r_j(N) / r_{j+1}(N) < p/q` from `r_3(N) / r_{65}(N) < (p/q)^62`!) -/
theorem pigeonhole_adjacent_ratio (a : Nat → Nat) (p q m : Nat)
    (hpos : ∀ i, i ≤ m → 0 < a i)
    (hsep : q ^ m * a 0 < p ^ m * a m) :
    ∃ j : Nat, j < m ∧ q * a j < p * a (j + 1) := by
  induction m with
  | zero =>
    simp at hsep
  | succ n ih =>
    by_cases hlast : q * a n < p * a (n + 1)
    · exact ⟨n, by omega, hlast⟩
    · have hge : p * a (n + 1) ≤ q * a n := by omega
      -- Deduce q^n * a 0 < p^n * a n!
      have hsub : q ^ n * a 0 < p ^ n * a n := by
        by_cases hcontra : p ^ n * a n ≤ q ^ n * a 0
        · -- Multiply `p^n * a n ≤ q^n * a 0` by `q`, and use `p * a (n+1) ≤ q * a n`:
          -- Wait: multiply `p * a (n+1) ≤ q * a n` by `p^n` -> `p^(n+1) * a (n+1) ≤ q * (p^n * a n) ≤ q^(n+1) * a 0`, contradiction!
          have h1 : p ^ n * (p * a (n + 1)) ≤ p ^ n * (q * a n) := Nat.mul_le_mul_left (p ^ n) hge
          have h2 : q * (p ^ n * a n) ≤ q * (q ^ n * a 0) := Nat.mul_le_mul_left q hcontra
          have heq1 : p ^ n * (p * a (n + 1)) = p ^ (n + 1) * a (n + 1) := by
            rw [Nat.pow_succ]; ac_rfl
          have heq2 : p ^ n * (q * a n) = q * (p ^ n * a n) := by ac_rfl
          have heq3 : q * (q ^ n * a 0) = q ^ (n + 1) * a 0 := by
            rw [Nat.pow_succ]; ac_rfl
          rw [heq1, heq2] at h1
          rw [heq3] at h2
          have h3 := Nat.le_trans h1 h2
          omega
        · omega
      obtain ⟨j, hj, hrat⟩ := ih (fun i hi => hpos i (by omega)) hsub
      exact ⟨j, by omega, hrat⟩

/-! ### 3. Monotone Subsequence Interpolation Reduction (Dense Grid → All-Scale Asymptotic) -/

/-- **Monotone Grid Squeeze Theorem**:
    If `r` and `f` are nondecreasing, `n0 ≤ N ≤ n1`, and at endpoints `r` approximates `f` within
    rational factors `(A / B) * f ≤ r ≤ (C / D) * f` while the grid step satisfies `f n1 * Q ≤ f n0 * P`,
    then at EVERY intermediate integer `N ∈ [n0, n1]`,
      `A * Q * f N ≤ B * P * r N` and `D * Q * r N ≤ C * P * f N`! -/
theorem monotone_grid_squeeze {r f : Nat → Nat} {n0 N n1 A B C D P Q : Nat}
    (hr_mono : ∀ x y, x ≤ y → r x ≤ r y)
    (hf_mono : ∀ x y, x ≤ y → f x ≤ f y)
    (hlo : n0 ≤ N) (hhi : N ≤ n1)
    (hlb0 : A * f n0 ≤ B * r n0)
    (hub1 : D * r n1 ≤ C * f n1)
    (hgrid : Q * f n1 ≤ P * f n0) :
    A * Q * f N ≤ B * P * r N ∧ D * Q * r N ≤ C * P * f N := by
  have hfn0_N : f n0 ≤ f N := hf_mono n0 N hlo
  have hfN_n1 : f N ≤ f n1 := hf_mono N n1 hhi
  have hrn0_N : r n0 ≤ r N := hr_mono n0 N hlo
  have hrN_n1 : r N ≤ r n1 := hr_mono N n1 hhi
  constructor
  · calc
      A * Q * f N ≤ A * Q * f n1 := Nat.mul_le_mul_left (A * Q) hfN_n1
      _ = A * (Q * f n1) := by ac_rfl
      _ ≤ A * (P * f n0) := Nat.mul_le_mul_left A hgrid
      _ = P * (A * f n0) := by ac_rfl
      _ ≤ P * (B * r n0) := Nat.mul_le_mul_left P hlb0
      _ ≤ P * (B * r N) := Nat.mul_le_mul_left P (Nat.mul_le_mul_left B hrn0_N)
      _ = B * P * r N := by ac_rfl
  · calc
      D * Q * r N ≤ D * Q * r n1 := Nat.mul_le_mul_left (D * Q) hrN_n1
      _ = Q * (D * r n1) := by ac_rfl
      _ ≤ Q * (C * f n1) := Nat.mul_le_mul_left Q hub1
      _ = C * (Q * f n1) := by ac_rfl
      _ ≤ C * (P * f n0) := Nat.mul_le_mul_left C hgrid
      _ ≤ C * (P * f N) := Nat.mul_le_mul_left C (Nat.mul_le_mul_left P hfn0_N)
      _ = C * P * f N := by ac_rfl

/-! ### 4. NonVacuity Witnesses & Adversarial Strictness Tests -/

/-- NonVacuity witness for `pigeonhole_adjacent_ratio`: `a = [1, 2, 4]`, `p/q = 3/4`, `m = 2`. -/
theorem nonvacuity_pigeonhole :
    ∃ j : Nat, j < 2 ∧ 4 * (2 ^ j) < 3 * (2 ^ (j + 1)) :=
  pigeonhole_adjacent_ratio (fun i => 2 ^ i) 3 4 2
    (fun i _ => Nat.pow_pos (by omega)) (by decide)

/-- Adversarial witness: removing the `0 < a i` hypothesis breaks `pigeonhole_adjacent_ratio`?
    Actually with `a = [0, 0, 1]`, `q^2 * 0 < p^2 * 1` holds and `j = 1` has `q * 0 < p * 1`,
    whereas reversing the inequality (strict `<` vs `≤`) is NOT satisfied when `q * a_j = p * a_{j+1}`
    for all `j`, e.g. `a i = 2^i`, `p = 1`, `q = 2`! -/
theorem adversarial_pigeonhole_equality_fails :
    ¬ (∃ j : Nat, j < 2 ∧ 2 * (2 ^ j) < 1 * (2 ^ (j + 1))) := by
  rintro ⟨j, hj, hlt⟩
  have h1 : j = 0 ∨ j = 1 := by omega
  rcases h1 with rfl | rfl <;> omega

end Neon4Erdos142
