import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Ceiling transfer on the positive integers. All inequalities include rounding. -/
noncomputable section
open Real
namespace P8

def raw (p : ℝ → ℝ) (n : ℕ) : ℝ := (n : ℝ) * exp (-p (log n))
def count (p : ℝ → ℝ) (n : ℕ) : ℕ := ⌈raw p n⌉₊

structure Profile (p : ℝ → ℝ) : Prop where
  zero : p 0 = 0
  inc : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → 0 ≤ p t - p s ∧ p t - p s ≤ t - s

variable {p : ℝ → ℝ} {m n : ℕ}

theorem log_nn (hn : 0 < n) : 0 ≤ log (n : ℝ) :=
  log_nonneg (by exact_mod_cast hn)

theorem raw_exp (p : ℝ → ℝ) (hn : 0 < n) :
    raw p n = exp (log n - p (log n)) := by
  rw [sub_eq_add_neg, exp_add, exp_log (by positivity : 0 < (n : ℝ))]
  rfl

theorem raw_ge_one (hp : Profile p) (hn : 0 < n) : 1 ≤ raw p n := by
  rw [raw_exp p hn, Real.one_le_exp_iff]
  have h := (hp.inc (le_refl _) (log_nn hn)).2
  rw [hp.zero] at h
  linarith

theorem raw_mono (hp : Profile p) : Monotone (raw p) := by
  intro m n h
  by_cases hz : m = 0
  · subst m
    simp only [raw, Nat.cast_zero, zero_mul]
    positivity
  have hm : 0 < m := Nat.pos_of_ne_zero hz
  have hn := hm.trans_le h
  rw [raw_exp _ hm, raw_exp _ hn, exp_le_exp]
  have hlog := log_le_log (by positivity : 0 < (m : ℝ)) (by exact_mod_cast h : (m : ℝ) ≤ n)
  linarith [(hp.inc (log_nn hm) hlog).2]

theorem raw_subadd (hp : Profile p) (m n : ℕ) :
    raw p (m+n) ≤ raw p m + raw p n := by
  by_cases h : m = 0
  · simp [h, raw]
  by_cases k : n = 0
  · simp [k, raw]
  have hm := Nat.pos_of_ne_zero h
  have hn := Nat.pos_of_ne_zero k
  have aux : ∀ i : ℕ, 0 < i → i ≤ m+n →
      exp (-p (log ↑(m+n : ℕ))) ≤ exp (-p (log i)) := by
    intro i hi hi'
    rw [exp_le_exp, neg_le_neg_iff]
    exact sub_nonneg.mp (hp.inc (log_nn hi)
      (log_le_log (by positivity) (by exact_mod_cast hi'))).1
  unfold raw
  conv_lhs => lhs; rw [Nat.cast_add]
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (aux m hm (by omega)) (by positivity))
    (mul_le_mul_of_nonneg_left (aux n hn (by omega)) (by positivity))

theorem count_mono (hp : Profile p) : Monotone (count p) :=
  fun _ _ h => Nat.ceil_mono (raw_mono hp h)

theorem count_subadd (hp : Profile p) (m n : ℕ) :
    count p (m+n) ≤ count p m + count p n := by
  apply Nat.ceil_le.mpr
  rw [Nat.cast_add]
  exact (raw_subadd hp m n).trans (add_le_add (Nat.le_ceil _) (Nat.le_ceil _))

theorem count_one (hp : Profile p) : count p 1 = 1 := by
  simp [count, raw, hp.zero]

theorem count_step (hp : Profile p) (n : ℕ) :
    count p n ≤ count p (n+1) ∧ count p (n+1) ≤ count p n + 1 :=
  ⟨count_mono hp (Nat.le_succ n), by simpa [count_one hp] using count_subadd hp n 1⟩

theorem count_bounds (hp : Profile p) (hn : 0 < n) :
    raw p n ≤ (count p n : ℝ) ∧ (count p n : ℝ) < raw p n + 1 :=
  ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (by linarith [raw_ge_one hp hn])⟩

theorem count_product (hp : Profile p) (C : ℝ)
    (h : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → p (s+t) ≤ p s + p t + C)
    (hm : 0 < m) (hn : 0 < n) :
    (count p m : ℝ) * count p n ≤ 4 * exp C * count p (m*n) := by
  have hraw : raw p m * raw p n ≤ exp C * raw p (m*n) := by
    rw [raw_exp _ hm, raw_exp _ hn, raw_exp _ (Nat.mul_pos hm hn),
      ← exp_add, ← exp_add, exp_le_exp, Nat.cast_mul,
      log_mul (by positivity : (m : ℝ) ≠ 0) (by positivity : (n : ℝ) ≠ 0)]
    linarith [h _ _ (log_nn hm) (log_nn hn)]
  calc
    _ ≤ (2 * raw p m) * (2 * raw p n) := by
      apply mul_le_mul _ _ (by positivity) (by linarith [raw_ge_one hp hm])
      · linarith [(count_bounds hp hm).2, raw_ge_one hp hm]
      · linarith [(count_bounds hp hn).2, raw_ge_one hp hn]
    _ = 4 * (raw p m * raw p n) := by ring
    _ ≤ 4 * (exp C * count p (m*n)) := by
      exact mul_le_mul_of_nonneg_left (hraw.trans
        (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (exp_pos C).le)) (by norm_num)
    _ = _ := by ring

end P8
