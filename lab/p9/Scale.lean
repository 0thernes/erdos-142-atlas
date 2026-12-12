-- SPDX-License-Identifier: Apache-2.0
/-!
Arithmetic certificate for the P9 comparison at length 65.

At N = 2^(2^(7*m)), log₂ N = (2^m)^7 and log₂ log₂ N = 7*m.
The sixth powers of the two candidate defect scales can therefore be
compared using only natural numbers, after clearing denominators.

The proof has no analytic inputs. The interpretation as a statement
about progression-free sets requires separate upper or lower estimates,
including their thresholds and the choice of logarithm base.
-/

set_option autoImplicit false

namespace P9Scale

/-- The comparison becomes strict by m = 7*u + 6 whenever the ratio of
the coefficients is at most 2^u. -/
theorem dyadicGap (u m : Nat) (hm : 7 * u + 6 ≤ m) :
    (7 * m) * (2 ^ u) ^ 6 < 2 ^ m := by
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hlin : 7 * (7 * u + 6 + v) < 64 * 2 ^ (u + v) := by
    have h := Nat.lt_two_pow_self (n := u + v)
    omega
  have hexp : 7 * u + 6 + v = 6 + (u + v) + u * 6 := by omega
  calc
    _ < 64 * 2 ^ (u + v) * (2 ^ u) ^ 6 :=
      Nat.mul_lt_mul_of_pos_right hlin (Nat.pow_pos (Nat.pow_pos (by decide)))
    _ = 2 ^ (7 * u + 6 + v) := by
      rw [hexp, Nat.pow_add 2 (6 + (u + v)) (u * 6), Nat.pow_add 2 6 (u + v), Nat.pow_mul 2 u 6]

/-- Strict comparison of the sixth powers. A common denominator for
the positive lower coefficient a and the upper coefficient b cancels. -/
theorem separateScales (a b u m : Nat) (ha : 0 < a)
    (hb : b ≤ a * 2 ^ u) (hm : 7 * u + 6 ≤ m) :
    (7 * m) * (b * 2 ^ m) ^ 6 < a ^ 6 * (2 ^ m) ^ 7 := by
  have hpos : 0 < a ^ 6 * (2 ^ m) ^ 6 :=
    Nat.mul_pos (Nat.pow_pos ha) (Nat.pow_pos (Nat.pow_pos (by decide)))
  calc
    _ ≤ (7 * m) * (a * 2 ^ u * 2 ^ m) ^ 6 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hb) _)
    _ = ((7 * m) * (2 ^ u) ^ 6) * (a ^ 6 * (2 ^ m) ^ 6) := by
      rw [Nat.mul_pow, Nat.mul_pow]
      ac_rfl
    _ < 2 ^ m * (a ^ 6 * (2 ^ m) ^ 6) :=
      Nat.mul_lt_mul_of_pos_right (dyadicGap u m hm) hpos
    _ = a ^ 6 * (2 ^ m) ^ 7 := by
      rw [Nat.pow_succ (2 ^ m) 6]
      ac_rfl

/-- If w and z encode defect numerators in the same units, a
Raghavan-shaped lower estimate for w and a Rankin-shaped upper
estimate for z force z < w. No existence of either estimate is assumed
outside the two displayed hypotheses. -/
theorem separateDefects (a b u m w z : Nat) (ha : 0 < a)
    (hb : b ≤ a * 2 ^ u) (hm : 7 * u + 6 ≤ m)
    (lower : a ^ 6 * (2 ^ m) ^ 7 ≤ (7 * m) * w ^ 6)
    (upper : z ≤ b * 2 ^ m) : z < w := by
  apply Nat.lt_of_not_ge
  intro h
  have hw := Nat.le_trans h upper
  have hc := Nat.mul_le_mul_left (7 * m) (Nat.pow_le_pow_left hw 6)
  exact Nat.not_lt_of_ge (Nat.le_trans lower hc) (separateScales a b u m ha hb hm)

#print axioms dyadicGap
#print axioms separateScales
#print axioms separateDefects

end P9Scale
