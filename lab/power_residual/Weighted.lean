import Envelope

namespace Defect142

private noncomputable def weight (t : ℝ) (n : ℕ) := Real.log (n : ℝ) ^ t

private theorem weight_pos (t : ℝ) {n : ℕ} (hn : 2 ≤ n) : 0 < weight t n :=
  Real.rpow_pos_of_pos (Real.log_pos (by exact_mod_cast (show 1 < n from hn))) t

private theorem weight_pow (t : ℝ) {n : ℕ} (hn : 2 ≤ n) (j : ℕ) :
    weight t (n ^ j) = (j : ℝ) ^ t * weight t n := by
  unfold weight
  rw [Nat.cast_pow, Real.log_pow, Real.mul_rpow (Nat.cast_nonneg _)
    (Real.log_pos (by exact_mod_cast (show 1 < n from hn))).le]

/-- A power majorant on the tail forces a relative lower bound on the defect
on every fourth/ninth-power orbit starting at a positive value. -/
theorem weighted_defect (f : ℕ → ℝ) (t C : ℝ) (n : ℕ) (hn : 2 ≤ n)
    (hpos : 0 < f n) (hbound : ∀ m : ℕ, n ≤ m → f m ≤ C * Real.log (m : ℝ) ^ t)
    (ε : ℝ) (he : 0 < ε) :
    ∃ m : ℕ, n ≤ m ∧ (∃ a b : ℕ, m = n ^ (4^a * 9^b)) ∧ 0 < f m ∧
      (12 - 3 * (4 : ℝ) ^ t - 2 * (9 : ℝ) ^ t - ε) * f m ≤ defectOp f m := by
  let P (m : ℕ) := n ≤ m ∧ ∃ a b : ℕ, m = n ^ (4^a * 9^b)
  let q (m : ℕ) := f m / weight t m
  let A := (4 : ℝ) ^ t
  let B := (9 : ℝ) ^ t
  let D := 3 * A + 2 * B
  have Dp : 0 < D := by unfold D A B; positivity
  have qp : 0 < q n := div_pos hpos (weight_pos t hn)
  let δ := ε * q n / D
  have dp : 0 < δ := div_pos (mul_pos he qp) Dp
  have eq : D * δ = ε * q n := mul_div_cancel₀ _ Dp.ne'
  by_contra fail
  have advance (m : ℕ) (hm : P m) (hq : q n ≤ q m) :
      ∃ r : ℕ, P r ∧ q m + δ ≤ q r := by
    have hm2 := hn.trans hm.1
    have wp := weight_pos t hm2
    have id (r : ℕ) (hr : 2 ≤ r) : f r = q r * weight t r :=
      (div_mul_cancel₀ _ (weight_pos t hr).ne').symm
    have mp : 0 < f m := (id m hm2).symm ▸ mul_pos (qp.trans_le hq) wp
    have st : defectOp f m < (12 - 3 * A - 2 * B - ε) * f m :=
      lt_of_not_ge fun h => fail ⟨m,hm.1,hm.2,mp,h⟩
    have hm4 : m ≤ m^4 := Nat.le_self_pow (by decide) _
    have hm9 : m ≤ m^9 := Nat.le_self_pow (by decide) _
    have rise : D * (q m + δ) < 3 * A * q (m ^ 4) + 2 * B * q (m ^ 9) := by
      unfold defectOp at st
      rw [id m hm2, id (m^4) (hm2.trans hm4), id (m^9) (hm2.trans hm9),
        weight_pow t hm2 4, weight_pow t hm2 9] at st
      norm_num only [Nat.cast_ofNat] at st
      rw [mul_add, eq]
      apply lt_of_mul_lt_mul_right _ wp.le
      unfold D A B at *
      linarith only [st, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq he.le) wp.le]
    obtain ⟨a,b,e⟩ := hm.2
    by_cases h4 : q m + δ ≤ q (m^4)
    · refine ⟨m^4,⟨hm.1.trans hm4,a+1,b,?_⟩,h4⟩
      rw [e, ← pow_mul, pow_succ]
      congr 1
      ring
    · refine ⟨m^9,⟨hm.1.trans hm9,a,b+1,?_⟩,?_⟩
      · rw [e, ← pow_mul, pow_succ]
        congr 1
        ring
      · by_contra! h9
        have a0 : 0 < 3 * A := by unfold A; positivity
        have b0 : 0 < 2 * B := by unfold B; positivity
        unfold D at rise
        linarith only [rise, mul_lt_mul_of_pos_left (lt_of_not_ge h4) a0,
          mul_lt_mul_of_pos_left h9 b0]
  have walk (i : ℕ) : ∃ m : ℕ, P m ∧ q n + (i : ℝ) * δ ≤ q m := by
    induction i with
    | zero => exact ⟨n,⟨le_rfl,0,0,by simp⟩,by simp⟩
    | succ i ih =>
      obtain ⟨m,hm,hq⟩ := ih
      obtain ⟨r,hr,hg⟩ := advance m hm (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) dp.le])
      exact ⟨r,hr,by rw [Nat.cast_succ]; linarith⟩
  obtain ⟨i,hi⟩ := exists_nat_gt (C / δ)
  obtain ⟨m,hm,hq⟩ := walk i
  have cap : q m ≤ C := (div_le_iff₀ (weight_pos t (hn.trans hm.1))).mpr (hbound m hm.1)
  linarith only [(div_lt_iff₀ dp).mp hi, hq, qp, cap]

#print axioms weighted_defect

end Defect142
