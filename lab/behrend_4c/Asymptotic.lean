import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open Filter
namespace Behrend

/-!
Passing from a finite product bound to an eventual Behrend inequality.
The input is supplied as an explicit hypothesis. The optimization includes
integer rounding and the complete polynomial factor. The exponent at the
limiting coefficient itself is not claimed.
-/

/-- The spare exponential factor absorbs a linear cost and a constant loss. -/
private theorem absorb {A c D x : ℝ} (hc : 0 < c) (hx : 1 ≤ x)
    (hA : 2 * A / c ≤ x) (hD : 16 * D / c^2 ≤ x) :
    D * x ≤ Real.exp (c * x - A) := by
  have hx0 : 0 ≤ x := by linarith
  have ht : 0 ≤ c * x / 4 := by positivity
  have ht' : c * x / 4 ≤ Real.exp (c * x / 4) := by
    linarith [Real.add_one_le_exp (c * x / 4)]
  have he : 2 * A ≤ x * c := (div_le_iff₀ hc).mp hA
  have hp : 16 * D ≤ x * c^2 := (div_le_iff₀ (by positivity : 0 < c^2)).mp hD
  calc
    D * x ≤ (c * x / 4) * (c * x / 4) := by
      linarith only [mul_le_mul_of_nonneg_right hp hx0]
    _ ≤ Real.exp (c * x / 4) * Real.exp (c * x / 4) :=
      mul_le_mul ht' ht' ht (Real.exp_pos _).le
    _ ≤ Real.exp (c * x - A) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith only [he]

/-- Choose an integer repetition count. For x = √(log N) the two
leading costs are at most Bx + A and Bx, respectively. -/
private theorem choose_count {A B d x : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hd : 0 < d) (heq : B^2 * d = 2 * A) (hx : 1 ≤ x) :
    ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) ≤ (B/A + 1) * x ∧
      (k : ℝ) * A ≤ B * x + A ∧ 2 * x^2 / (k * d) ≤ B * x := by
  have hx0 : 0 < x := by linarith
  have hy : 0 < B*x/A := by positivity
  let k := ⌈B*x/A⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr hy
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hlo : B*x ≤ (k : ℝ) * A := (div_le_iff₀ hA).mp (Nat.le_ceil _)
  have hhi : (k : ℝ) < B*x/A + 1 := Nat.ceil_lt_add_one hy.le
  refine ⟨k, hk, ?_, ?_, ?_⟩
  · calc
      (k : ℝ) ≤ B*x/A + 1 := hhi.le
      _ ≤ B*x/A + x := add_le_add_right hx _
      _ = (B/A + 1)*x := by ring
  · calc
      (k : ℝ) * A ≤ (B*x/A + 1)*A := mul_le_mul_of_nonneg_right hhi.le hA.le
      _ = B*x + A := by field_simp
  · apply (div_le_iff₀ (show 0 < (k : ℝ) * d by positivity)).mpr
    apply le_of_mul_le_mul_right _ hA
    calc
      2 * x^2 * A = B*x * (B*x*d) := by
        rw [show 2 * x^2 * A = x^2 * (2 * A) by ring, ← heq]
        ring
      _ ≤ (k : ℝ)*A * (B*x*d) := mul_le_mul_of_nonneg_right hlo (by positivity)
      _ = B*x*((k : ℝ)*d)*A := by ring

/-- The coefficient is strict. The finite bound need only hold for positive k
and for integers N at least 2. -/
theorem asymptotic {v K C : ℝ} {d : ℕ} {r : ℕ → ℝ}
    (hv : 0 < v) (hv1 : v < 1) (hd : 0 < d) (hK : 0 ≤ K)
    (hf : ∀ N k : ℕ, 2 ≤ N → 1 ≤ k →
      (N : ℝ) * v^k * Real.exp (-2 * Real.log N / (k * (d : ℝ))) /
        (16 * (2 * (k : ℝ) * K + 1)) ≤ r N)
    (hC : 2 * Real.sqrt (2 * Real.log (1 / v) / d) < C) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) * Real.exp (-C * Real.sqrt (Real.log N)) ≤ r N := by
  let A := Real.log (1 / v)
  have hAv : A = -Real.log v := by
    unfold A
    rw [one_div, Real.log_inv]
  have hA : 0 < A := by
    rw [hAv]
    exact neg_pos.mpr (Real.log_neg hv hv1)
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  let B := Real.sqrt (2 * A / d)
  have ht : 0 < 2 * A / d := by positivity
  have hB : 0 < B := Real.sqrt_pos_of_pos ht
  have heq : B^2 * d = 2*A := by
    unfold B
    rw [Real.sq_sqrt ht.le, div_mul_cancel₀ _ hd'.ne']
  let c := C - 2 * B
  have hc : 0 < c := sub_pos.mpr hC
  let D := 16 * (2 * (B/A + 1) * K + 1)
  have htend : Tendsto (fun n : ℕ => Real.sqrt (Real.log n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 2, htend.eventually (eventually_ge_atTop 1),
    htend.eventually (eventually_ge_atTop (2*A/c)),
    htend.eventually (eventually_ge_atTop (16*D/c^2))] with N hN hx h1 h2
  let x := Real.sqrt (Real.log N)
  have hsq : x^2 = Real.log N := Real.sq_sqrt (Real.log_nonneg (by
    exact_mod_cast (show 1 ≤ N by omega)))
  obtain ⟨k, hk, hlin, hround, hcost⟩ := choose_count hA hB hd' heq (show 1 ≤ x from hx)
  have hden : 16 * (2 * (k : ℝ) * K + 1) ≤ Real.exp (c * x - A) := by
    apply le_trans _ (absorb hc hx h1 h2)
    change 16 * (2 * (k : ℝ) * K + 1) ≤ D * x
    unfold D
    linarith only [mul_le_mul_of_nonneg_right hlin hK, show 1 ≤ x from hx]
  have hmain : -C * x + (c * x - A) ≤
      (k : ℝ) * Real.log v + (-2 * Real.log N / (k * (d : ℝ))) := by
    rw [show Real.log v = -A by rw [hAv, neg_neg], neg_mul 2, neg_div, ← hsq]
    unfold c
    linarith only [hround, hcost]
  apply le_trans _ (hf N k hN hk)
  apply (le_div_iff₀ (by positivity : 0 < 16 * (2 * (k : ℝ) * K + 1))).mpr
  rw [mul_assoc (N : ℝ) (Real.exp _), mul_assoc (N : ℝ) (v^k)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
  calc
    Real.exp (-C * x) * (16 * (2 * (k : ℝ) * K + 1))
        ≤ Real.exp (-C * x) * Real.exp (c * x - A) :=
      mul_le_mul_of_nonneg_left hden (Real.exp_pos _).le
    _ ≤ v^k * Real.exp (-2 * Real.log N / (k * (d : ℝ))) := by
      rw [← Real.exp_add]
      have h := Real.exp_le_exp.mpr hmain
      rw [Real.exp_add ((k : ℝ) * Real.log v), Real.exp_nat_mul, Real.exp_log hv] at h
      exact h

#print axioms asymptotic

end Behrend
