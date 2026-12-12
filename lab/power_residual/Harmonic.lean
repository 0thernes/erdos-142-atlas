import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounded harmonic functions for two commuting powers

The difference of the two child values is harmonic by commutation.
Its square is subharmonic. Averaging the square of the parent function
therefore gives an energy increase that can be iterated.
-/

namespace Defect142

/-- A bounded function harmonic under fourth and ninth powers is invariant
under taking fourth powers. This conclusion is orbitwise. -/
theorem harmonic_constant (h : ℕ → ℝ) (hb : ∃ B : ℝ, ∀ n, |h n| ≤ B)
    (hav : ∀ n, h n = (h (n ^ 4) + h (n ^ 9)) / 2) (n : ℕ) :
    h (n ^ 4) = h n := by
  obtain ⟨B, bound⟩ := hb
  let d : ℕ → ℝ := fun x => h (x ^ 4) - h (x ^ 9)
  have hd (x : ℕ) : 2 * d x = d (x ^ 4) + d (x ^ 9) := by
    have hc : (x ^ 4) ^ 9 = (x ^ 9) ^ 4 := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm 4 9]
    have e := hav (x ^ 4)
    rw [hc] at e
    unfold d
    rw [hc]
    linarith only [e, hav (x ^ 9)]
  have growth (k : ℕ) (x : ℕ) :
      4 * h x ^ 2 + (k : ℝ) * d x ^ 2 ≤ 4 * B ^ 2 := by
    induction k generalizing x with
    | zero =>
      have hsq := pow_le_pow_left₀ (abs_nonneg (h x)) (bound x) 2
      rw [sq_abs] at hsq
      rw [Nat.cast_zero]
      linarith only [hsq]
    | succ k ih =>
      have gain : 4 * h x ^ 2 + d x ^ 2 =
          2 * h (x ^ 4) ^ 2 + 2 * h (x ^ 9) ^ 2 := by
        rw [hav x]
        unfold d
        ring
      have convex : 4 * d x ^ 2 ≤ 2 * d (x ^ 4) ^ 2 + 2 * d (x ^ 9) ^ 2 := by
        calc
          4 * d x ^ 2 = (2 * d x) ^ 2 := by ring
          _ = (d (x ^ 4) + d (x ^ 9)) ^ 2 := by rw [hd x]
          _ ≤ _ := by linarith only [sq_nonneg (d (x ^ 4) - d (x ^ 9))]
      have weighted := mul_le_mul_of_nonneg_left convex (Nat.cast_nonneg (α := ℝ) k)
      rw [Nat.cast_succ]
      linarith only [gain, weighted, ih (x ^ 4), ih (x ^ 9)]
  have zero : d n = 0 := by
    by_contra hn
    have hp := sq_pos_of_ne_zero hn
    obtain ⟨k, hk⟩ := exists_nat_gt (4 * B ^ 2 / d n ^ 2)
    have large := (div_lt_iff₀ hp).mp hk
    linarith only [large, growth k n, sq_nonneg (h n)]
  unfold d at zero
  linarith only [zero, hav n]

#print axioms harmonic_constant

end Defect142
