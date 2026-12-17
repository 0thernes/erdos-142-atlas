-- SPDX-License-Identifier: Apache-2.0
-- Alexander Stephen Donahue, 2026
import HalfPrime
import Mathlib.NumberTheory.Bertrand

/-!
The only prime supply used below is Mathlib's proof of Bertrand's postulate.
-/
set_option autoImplicit false
namespace HalfPrime
open IntervalGrowth

theorem uniform {k : Nat} (hk : 4 ≤ k) (n : Nat) :
    (2*(k/2)-3)*r k n ≤ (k/2-1)*r k (2*n) := by
  obtain ⟨p,hp,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul (k/2) (by omega)
  have prime : IntervalGrowth.IsPrime p :=
    ⟨hp.two_le, fun _ _ h => hp.dvd_mul.mp h⟩
  exact localBound (by omega) (by omega) prime (by omega) (by omega) n

/-- The earlier three-prime estimate, now free of the Ternary argument. -/
theorem recover {k : Nat} (hk : 9 ≤ k) (n : Nat) :
    2*(k-6)*r k n ≤ (k-5)*r k (2*n) := by
  have h := uniform (k:=k) (by omega) n
  have h' := Nat.mul_le_mul_left 2 h
  rw [← Nat.mul_assoc, ← Nat.mul_assoc] at h'
  have upper := sub k n n
  rw [← Nat.two_mul, ← Nat.two_mul] at upper
  let u := 2*(k/2-1) - (k-5)
  have pay := Nat.mul_le_mul_left u upper
  rw [← Nat.mul_assoc] at pay
  have e1 : 2*(k-6)*r k n + u*2*r k n = 2*(2*(k/2)-3)*r k n := by
    rw [← Nat.add_mul, show 2*(k-6)+u*2=2*(2*(k/2)-3) by unfold u; omega]
  have e2 : (k-5)*r k (2*n)+u*r k (2*n) = 2*(k/2-1)*r k (2*n) := by
    rw [← Nat.add_mul, show k-5+u=2*(k/2-1) by unfold u; omega]
  omega

#print axioms uniform
#print axioms recover
end HalfPrime
