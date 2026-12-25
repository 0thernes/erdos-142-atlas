import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Order.Ring.Nat

namespace ExactScaleTransfer

/-- Every positive integer lies between consecutive powers of an integer q >= 2. -/
theorem power_bracket (q N : Nat) (hq : 2 <= q) (hN : 1 <= N) :
    ∃ k : Nat, q^k <= N ∧ N < q^(k+1) := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases h0 : N = 0
    · subst N
      exact ⟨0, by simp, by simp; omega⟩
    · obtain ⟨k, hlow, hhigh⟩ := ih (by omega)
      by_cases hs : N+1 < q^(k+1)
      · exact ⟨k, by omega, hs⟩
      · refine ⟨k+1, by omega, ?_⟩
        have heq : N+1 = q^(k+1) := by omega
        have hp : 0 < q^(k+1) := Nat.pow_pos (by omega)
        rw [heq]
        calc
          q^(k+1) = q^(k+1)*1 := by simp
          _ < q^(k+1)*q := Nat.mul_lt_mul_of_pos_left (by omega) hp
          _ = q^(k+1+1) := (Nat.pow_succ _ _).symm

/-- Fixed-base upper certificates extend to every positive integer, with an exact factor q^a. -/
theorem allN_upper (r : Nat → Nat) (q a b N : Nat)
    (hq : 2 <= q) (hN : 1 <= N) (mono : Monotone r)
    (hbound : ∀ k : Nat, (r (q^k))^b <= (q^k)^a) :
    (r N)^b <= q^a * N^a := by
  obtain ⟨k, hlo, hhi⟩ := power_bracket q N hq hN
  calc
    (r N)^b <= (r (q^(k+1)))^b := Nat.pow_le_pow_left (mono (Nat.le_of_lt hhi)) b
    _ <= (q^(k+1))^a := hbound (k+1)
    _ = (q^k)^a * q^a := by rw [Nat.pow_succ, Nat.mul_pow]
    _ <= N^a * q^a := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hlo a)
    _ = q^a * N^a := Nat.mul_comm _ _

/-- Cross-multiplied form of N/r(N) <= q*(K/r(K)).
Positive denominator conditions are required when interpreting this inequality as ratios. -/
theorem loss_ratio_scale (r : Nat → Nat) (q K N : Nat)
    (mono : Monotone r) (hKN : K <= N) (hN : N <= q*K) :
    N * r K <= (q*K) * r N := by
  exact Nat.mul_le_mul hN (mono hKN)

#print axioms power_bracket
#print axioms allN_upper
#print axioms loss_ratio_scale
end ExactScaleTransfer

