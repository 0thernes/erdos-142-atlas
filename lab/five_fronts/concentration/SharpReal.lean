import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import SharpShell

/- Adapted from the interval lift in lab/five_uniform/Asymptotic.lean at Atlas 3d84b66a.
   Here the shell contributes (u + 1), so the real rounding factor is 128. -/
namespace SharpReal
open Real

noncomputable def binLog (x : ℝ) : ℝ := log x / log 2
noncomputable def alpha := binLog (5 / 3)
noncomputable def K : ℕ := SharpShell.K

private theorem log2pos : 0 < log 2 := Real.log_pos (by norm_num)
private theorem alpha_pos : 0 < alpha :=
  div_pos (Real.log_pos (by norm_num : (1:ℝ) < 5/3)) log2pos

private theorem cube {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((1:ℝ)/3))^3 = x := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

private theorem logBase (k N : ℕ) (hn : 0 < N) :
    (2^k ≤ N ↔ (k:ℝ) ≤ binLog N) ∧ (N ≤ 2^k ↔ binLog N ≤ (k:ℝ)) := by
  have a : (0:ℝ) < 2^k := by positivity
  have b : (0:ℝ) < N := by positivity
  unfold binLog
  rw [le_div_iff₀ log2pos, div_le_iff₀ log2pos, ← Real.log_pow,
      Real.log_le_log_iff a b, Real.log_le_log_iff b a]
  constructor <;> norm_cast

private theorem test (u j : ℕ) :
    5^(u^3) ≤ 3^(u^3)*2^(j^3) ↔ (u:ℝ)^3 * alpha ≤ (j:ℝ)^3 := by
  have e : 5^(u^3) ≤ 3^(u^3)*2^(j^3) ↔
      (5:ℝ)^(u^3) ≤ 3^(u^3)*2^(j^3) := by norm_cast
  rw [e, ← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul
      (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  unfold alpha binLog
  rw [Real.log_div (by norm_num) (by norm_num), ← mul_div_assoc, div_le_iff₀ log2pos]
  push_cast
  constructor <;> intro h <;> linarith

private theorem rounding {u t : ℕ} {x : ℝ} (hx : (u:ℝ) ≤ x)
    (minimal : ∀ j : ℕ, j < t → ¬ 5^(u^3) ≤ 3^(u^3)*2^(j^3)) :
    (t:ℝ) ≤ alpha ^ ((1:ℝ)/3) * x + 1 := by
  have hp := Real.rpow_pos_of_pos alpha_pos ((1:ℝ)/3)
  have hx0 : 0 ≤ x := le_trans (by positivity : (0:ℝ) ≤ u) hx
  cases t with
  | zero => simp only [Nat.cast_zero]; positivity
  | succ t =>
    have ne := mt (test u t).mpr (minimal t (by omega))
    have e : (t:ℝ)^3 < (alpha ^ ((1:ℝ)/3) * (u:ℝ))^3 := by
      rw [mul_pow, cube alpha_pos.le, mul_comm]
      exact lt_of_not_ge ne
    have lt : (t:ℝ) < alpha ^ ((1:ℝ)/3) * (u:ℝ) := by
      by_contra! h
      exact (not_le_of_gt e) (pow_le_pow_left₀ (by positivity) h 3)
    rw [Nat.cast_succ]
    linarith [mul_le_mul_of_nonneg_left hx hp.le]

/-- The numerical input is lossless in the binary leading coefficient.
The only parameter rounding here is to the next integer cube. -/
theorem to_real (r : ℕ → ℕ)
    (uniform : ∀ {u N : ℕ}, 16 ≤ u → 2^(u^3) ≤ N → N ≤ 2^((u+1)^3) →
      ∃ t : ℕ, t ≤ u ∧ 5^(u^3) ≤ 3^(u^3)*2^(t^3) ∧
      (∀ j : ℕ, j < t → ¬ 5^(u^3) ≤ 3^(u^3)*2^(j^3)) ∧
      N ≤ K * (u+1) * 2^(6*t) * r N)
    (N : ℕ) (big : 2^(16^3 : ℕ) ≤ N) :
    ((K:ℝ)*128)⁻¹ * (N:ℝ) * (binLog N) ^ (-(1/3:ℝ)) *
      (2:ℝ) ^ (-(6 * alpha ^ ((1:ℝ)/3) * (binLog N) ^ ((1:ℝ)/3))) ≤ (r N:ℝ) := by
  have hn : 0 < N := lt_of_lt_of_le (by positivity) big
  have large := (logBase (16^3) N hn).1.mp big
  push_cast at large
  have hl : 0 < binLog N := by linarith
  let x := (binLog N) ^ ((1:ℝ)/3)
  have hp : 0 < x := Real.rpow_pos_of_pos hl _
  have hcube : x^3 = binLog N := cube hl.le
  have hx16 : (16:ℝ) ≤ x := (pow_le_pow_iff_left₀ (by norm_num) hp.le
    (by decide : (3:ℕ) ≠ 0)).mp (by rw [hcube]; norm_num; exact large)
  let u := ⌊x⌋₊
  have hu : 16 ≤ u := Nat.le_floor (by push_cast; exact hx16)
  have hx : (u:ℝ) ≤ x := Nat.floor_le hp.le
  have hx' : x < (u:ℝ)+1 := Nat.lt_floor_add_one _
  have lo : 2^(u^3) ≤ N := by
    apply (logBase (u^3) N hn).1.mpr
    rw [← hcube, Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) hx 3
  have hi : N ≤ 2^((u+1)^3) := by
    apply (logBase ((u+1)^3) N hn).2.mpr
    rw [← hcube, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    exact pow_le_pow_left₀ hp.le hx'.le 3
  obtain ⟨t,_,_,minimal,card⟩ := uniform hu lo hi
  have round := rounding hx minimal
  let e := 6 * alpha ^ ((1:ℝ)/3) * x
  have expBound : (2:ℝ)^(6*t) ≤ (2:ℝ)^e * 64 := by
    calc
      (2:ℝ)^(6*t) = (2:ℝ)^((↑(6*t:ℕ)):ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (2:ℝ)^(e+(↑(6:ℕ):ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        unfold e
        push_cast
        linarith
      _ = _ := by rw [Real.rpow_add (by norm_num), Real.rpow_natCast]; norm_num
  have poly : ((u:ℝ)+1) ≤ (2*x) :=
    by linarith
  have lifted : (N:ℝ) ≤ (K:ℝ)*((u:ℝ)+1)*(2:ℝ)^(6*t)*(r N:ℝ) := by
    exact_mod_cast card
  have main : (N:ℝ) ≤ (r N:ℝ) * ((K:ℝ)*128 * x * (2:ℝ)^e) := by
    calc
      _ ≤ _ := lifted
      _ ≤ (K:ℝ)*(2*x)*((2:ℝ)^e * 64)*(r N:ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left poly (by positivity))
            expBound (by positivity) (by positivity)) (by positivity)
      _ = _ := by ring
  have ke : 0 < (K:ℝ) := by unfold K SharpShell.K; norm_num
  change ((K:ℝ)*128)⁻¹ * (N:ℝ) * (binLog N)^(-(1/3:ℝ)) * (2:ℝ)^(-e) ≤ _
  rw [Real.rpow_neg hl.le, Real.rpow_neg (by norm_num)]
  calc
    _ = (N:ℝ) / ((K:ℝ)*128 * x * (2:ℝ)^e) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      unfold x
      ring
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr main

#print axioms to_real
end SharpReal

namespace SharpReal

/-- Exact coefficient, uniform for all integers N at and above 2^4096. -/
theorem five_bound_real (N : ℕ) (big : 2^(16^3 : ℕ) ≤ N) :
    ((K:ℝ)*128)⁻¹ * (N:ℝ) * (binLog N) ^ (-(1/3:ℝ)) *
      (2:ℝ) ^ (-(6 * alpha ^ ((1:ℝ)/3) * (binLog N) ^ ((1:ℝ)/3))) ≤
      (Interval.r 5 N : ℝ) :=
  to_real (Interval.r 5) (fun h a b => SharpShell.shell h a b) N big

theorem five_asymptotic :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
       c * (N:ℝ) * (binLog N) ^ (-(1/3:ℝ)) *
        (2:ℝ) ^ (-(6 * alpha ^ ((1:ℝ)/3) * (binLog N) ^ ((1:ℝ)/3))) ≤
        (Interval.r 5 N : ℝ) := by
  refine ⟨((K:ℝ)*128)⁻¹, by unfold K SharpShell.K; positivity, 2^(16^3 : ℕ), ?_, five_bound_real⟩
  exact Nat.le_self_pow (by decide) 2
#print axioms five_bound_real
#print axioms five_asymptotic
end SharpReal
