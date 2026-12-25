import LinearFrontier.P1LinearReverseRank3Tensor

namespace B19RankRounding
open LinearFrontier.P1LinearReverseRank

def ceilRatio (a q : Nat) : Nat := a / q + if a % q = 0 then 0 else 1

theorem le_mul_ceilRatio (a q : Nat) (hq : 0 < q) : a ≤ q * ceilRatio a q := by
  unfold ceilRatio
  have h := Nat.div_add_mod a q
  have hmod := Nat.mod_lt a hq
  split
  · rename_i hz
    simp only [Nat.add_zero]
    omega
  · rw [Nat.mul_add, Nat.mul_one]
    omega

theorem ceilRatio_le_iff (a q r : Nat) (hq : 0 < q) : ceilRatio a q ≤ r ↔ a ≤ q * r := by
  constructor
  · intro h
    exact Nat.le_trans (le_mul_ceilRatio a q hq) (Nat.mul_le_mul_left q h)
  · intro h
    unfold ceilRatio
    have hd : a / q ≤ r := Nat.div_le_of_le_mul h
    have hdiv := Nat.div_add_mod a q
    split
    · simpa using hd
    · rename_i hz
      by_cases heq : a / q = r
      · rw [heq] at hdiv
        omega
      · omega

/-- The rational claim arank ≤ a/q is encoded without floating point by
  `(p^n)^q ≤ p^a*z^q`, where z is the contraction-zero-set cardinality. -/
theorem powered_witness_rounding {p n z a q : Nat} (hp : 0 < p) (hq : 0 < q)
    (h : (p ^ n) ^ q ≤ p ^ a * z ^ q) :
    p ^ n ≤ p ^ ceilRatio a q * z := by
  apply (Nat.pow_le_pow_iff_left (Nat.ne_of_gt hq)).mp
  calc
    (p ^ n) ^ q ≤ p ^ a * z ^ q := h
    _ ≤ p ^ (q * ceilRatio a q) * z ^ q :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp (le_mul_ceilRatio a q hq))
    _ = (p ^ ceilRatio a q * z) ^ q := by rw [Nat.mul_comm q (ceilRatio a q), Nat.pow_mul, Nat.mul_pow]

/-- Direct, unconditionally checked composition with the exact upstream tensor theorem.
  No Real/log imported; q must be positive and the rational witness is explicit. -/
theorem reverse_rank_of_powered_witness
    {p n1 n2 n3 a q : Nat} (hp : IsPrime p) (T : Tensor3 p n1 n2 n3)
    (hq : 0 < q)
    (h : (p ^ (n1 + n2)) ^ q ≤ p ^ a * (zeroSetCard (by have := hp.1; omega) T) ^ q) :
    HasSliceRankLe (by have := hp.1; omega) T
      (if 3 ≤ p then 9 * ceilRatio a q + 8 else 9 * ceilRatio a q + 16) :=
  linear_reverse_analytic_to_partition_rank_all_primes hp T
    (powered_witness_rounding (by have := hp.1; omega) hq h)

/-- Concrete non-integral input; floor is not a valid integer witness. -/
theorem floor_counterexample :
    (3 ^ (4 : Nat)) ^ (2 : Nat) ≤ 3 ^ (3 : Nat) * 25 ^ (2 : Nat) ∧
    ¬ (3 ^ (4 : Nat) ≤ 3 ^ (1 : Nat) * 25) ∧
    3 ^ (4 : Nat) ≤ 3 ^ ceilRatio 3 2 * 25 := by decide

theorem diag_strengthened : HasSliceRankLe (by decide : 0 < 3) diagT3_F3 26 := by
  have hz := nonvacuity_diagT3_F3.1
  have h : (3 ^ (2 + 2)) ^ (2 : Nat) ≤ 3 ^ (3 : Nat) * (zeroSetCard (by decide : 0 < 3) diagT3_F3) ^ (2 : Nat) := by rw [hz]; decide
  exact reverse_rank_of_powered_witness isPrime_3 diagT3_F3 (by decide) h

#print axioms le_mul_ceilRatio
#print axioms ceilRatio_le_iff
#print axioms powered_witness_rounding
#print axioms reverse_rank_of_powered_witness
#print axioms floor_counterexample
#print axioms diag_strengthened
end B19RankRounding
