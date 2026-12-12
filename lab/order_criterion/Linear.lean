import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter Topology
noncomputable section
namespace Order142

private def iter (f : ℕ → ℝ) (p : ℕ) (A : ℝ) : ℕ → ℕ → ℝ
  | 0 => f
  | j+1 => fun n => iter f p A j (n^p) / A

private lemma iter_bound {f : ℕ → ℝ} {p : ℕ} (hp : 2 ≤ p)
    {A : ℝ} (hA : 1 < A) {N : ℕ} {e : ℝ} (he : 0 ≤ e)
    (h : ∀ n, N ≤ n → |f (n^p) - A * f n| ≤ e * (A - 1))
    (j n : ℕ) (hn : N ≤ n) : |iter f p A j n - f n| ≤ e := by
  induction j generalizing n with
  | zero => simpa only [iter, sub_self, abs_zero] using he
  | succ j ih =>
    have hpos : 0 < A := by linarith
    have a := abs_le.mp (ih (n^p) (hn.trans (Nat.le_self_pow (by omega) _)))
    have b := abs_le.mp (h n hn)
    rw [iter, abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hpos, div_le_iff₀ hpos]
    constructor <;> linarith

private lemma iter_step {f : ℕ → ℝ} {p : ℕ} {A : ℝ} (hA : 1 < A)
    {e : ℝ} (h : ∀ n, |f (n^p) - A * f n| ≤ e)
    (j n : ℕ) : |iter f p A (j+1) n - iter f p A j n| ≤ (A⁻¹)^j * (e/A) := by
  have hpos : 0 < A := by linarith
  induction j generalizing n with
  | zero =>
    rw [iter, iter, iter, pow_zero, one_mul, div_sub' hpos.ne', abs_div, abs_of_pos hpos]
    exact div_le_div_of_nonneg_right (h n) hpos.le
  | succ j ih =>
    change |iter f p A (j+1) (n^p) / A - iter f p A j (n^p) / A| ≤ _
    rw [← sub_div, abs_div, abs_of_pos hpos, pow_succ]
    exact (div_le_div_of_nonneg_right (ih (n^p)) hpos.le).trans (by
      apply le_of_eq
      simp only [div_eq_mul_inv]
      ring)

/-- A vanishing additive scaling error has a monotone exact representative. -/
theorem linear (f : ℕ → ℝ) (p : ℕ) (hp : 2 ≤ p) (A : ℝ) (hA : 1 < A)
    (ha : ∃ b : ℝ, ∀ m n : ℕ, 2 ≤ m → m ≤ n → f m ≤ f n + b)
    (he : Tendsto (fun n => f (n^p) - A * f n) atTop (𝓝 0)) :
    ∃ v : ℕ → ℝ, Monotone v ∧ (∀ n, v (n^p) = A * v n) ∧
      Tendsto (fun n => f n - v n) atTop (𝓝 0) := by
  have hpos : 0 < A := by linarith
  have hi : A⁻¹ < 1 := inv_lt_one_of_one_lt₀ hA
  have hp0 : p ≠ 0 := by omega
  obtain ⟨e,be⟩ := he.abs.bddAbove_range
  have bound : ∀ n, |f (n^p) - A * f n| ≤ e := fun n => be ⟨n,rfl⟩
  have conv (n : ℕ) : ∃ l, Tendsto (fun j => iter f p A j n) atTop (𝓝 l) := by
    apply cauchySeq_tendsto_of_complete
    apply cauchySeq_of_le_geometric (A⁻¹) (e/A) hi
    intro j
    rw [dist_comm, Real.dist_eq, mul_comm]
    exact iter_step hA bound j n
  choose v hv using conv
  have fix (n : ℕ) : v (n^p) = A * v n := by
    have h := (hv n).comp (tendsto_add_atTop_nat 1)
    have eq : v n = v (n^p) / A :=
      tendsto_nhds_unique h ((hv (n^p)).div_const A)
    exact (div_eq_iff hpos.ne').mp eq.symm |>.trans (mul_comm _ _)
  have mono2 (m n : ℕ) (h2 : 2 ≤ m) (hmn : m ≤ n) : v m ≤ v n := by
    obtain ⟨b,hb⟩ := ha
    have aux (j a c : ℕ) (hl : 2 ≤ a) (hac : a ≤ c) :
        iter f p A j a - iter f p A j c ≤ (A⁻¹)^j * b := by
      induction j generalizing a c with
      | zero => simp only [iter, pow_zero, one_mul]; linarith [hb a c hl hac]
      | succ j ih =>
        have k := ih (a^p) (c^p) (hl.trans (Nat.le_self_pow hp0 _)) (Nat.pow_le_pow_left hac _)
        rw [iter, ← sub_div, pow_succ]
        exact (div_le_div_of_nonneg_right k hpos.le).trans (by
          apply le_of_eq
          simp only [div_eq_mul_inv]
          ring)
    have hz : Tendsto (fun j : ℕ => (A⁻¹)^j * b) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hpos.le) hi).mul_const b
    exact sub_nonpos.mp (le_of_tendsto_of_tendsto' ((hv m).sub (hv n)) hz
      (fun j => aux j m n h2 hmn))
  have small (m : ℕ) (hm : m < 2) : v m = 0 := by
    have h := fix m
    have eq : m^p = m := by
      rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl <;> simp [hp0]
    rw [eq] at h
    exact (mul_eq_zero.mp (show (A-1)*v m = 0 by linarith)).resolve_left (by linarith)
  refine ⟨v,?_,fix,Metric.tendsto_atTop.mpr ?_⟩
  · intro m n h
    by_cases hm : 2 ≤ m
    · exact mono2 m n hm h
    rw [small m (by omega)]
    by_cases hn : 2 ≤ n
    · have hle := mono2 n (n^p) hn (Nat.le_self_pow hp0 _)
      rw [fix] at hle
      exact nonneg_of_mul_nonneg_right (show 0 ≤ (A-1)*v n by linarith) (by linarith)
    · rw [small n (by omega)]
  · intro ε hε
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp he (ε/2 * (A-1)) (by positivity)
    have st (n : ℕ) (hn : N ≤ n) : |f (n^p) - A * f n| ≤ ε/2 * (A-1) := by
      simpa only [Real.dist_eq,sub_zero] using (hN n hn).le
    refine ⟨N,fun n hn => ?_⟩
    rw [Real.dist_eq,sub_zero,abs_sub_comm]
    have h := le_of_tendsto (((hv n).sub_const (f n)).abs)
      (Eventually.of_forall fun j => iter_bound hp hA (by positivity) st j n hn)
    exact lt_of_le_of_lt h (by linarith)

/-- A bounded error for a commuting dilation vanishes under exact expansive scaling. -/
theorem exact_second (v : ℕ → ℝ) (A B : ℝ) (hA : 1 < A)
    (h : ∀ n, v (n^2) = A * v n)
    (he : Tendsto (fun n => v (n^3) - B * v n) atTop (𝓝 0)) :
    ∀ n, v (n^3) = B * v n := by
  let d (n : ℕ) := v (n^3) - B * v n
  have hpos : 0 < A := by linarith
  have hs (n : ℕ) : d (n^2) = A * d n := by
    unfold d
    rw [← pow_mul, Nat.mul_comm 2 3, pow_mul, h, h]
    ring
  obtain ⟨C,hC⟩ := he.abs.bddAbove_range
  have aux (j n : ℕ) : |d n| ≤ (A⁻¹)^j * C := by
    induction j generalizing n with
    | zero => rw [pow_zero,one_mul]; exact hC ⟨n,rfl⟩
    | succ j ih =>
      have h' := ih (n^2)
      rw [hs, abs_mul, abs_of_pos hpos] at h'
      rw [pow_succ, mul_comm ((A⁻¹)^j), mul_assoc, inv_mul_eq_div, le_div_iff₀ hpos]
      rwa [mul_comm]
  have hz : Tendsto (fun j : ℕ => (A⁻¹)^j * C) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hpos.le)
      (inv_lt_one_of_one_lt₀ hA)).mul_const C
  intro n
  exact sub_eq_zero.mp (abs_nonpos_iff.mp
    (ge_of_tendsto hz (Eventually.of_forall fun j => aux j n)))

#print axioms linear
#print axioms exact_second
end Order142
