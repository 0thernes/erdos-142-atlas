import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith

namespace B19RealCalibration

noncomputable def arankCount (p n z : Nat) : ℝ := Real.log ((p : ℝ)^n / z) / Real.log p

theorem arank_le_iff_integer_witness (p n z r : Nat) (hp : 1 < p) (hz : 0 < z) :
    arankCount p n z ≤ (r : ℝ) ↔ p^n ≤ p^r*z := by
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp
  have hp0 : 0 < (p : ℝ) := by linarith
  have hz0 : 0 < (z : ℝ) := by exact_mod_cast hz
  have hlog := Real.log_le_log_iff (pow_pos hp0 n) (mul_pos (pow_pos hp0 r) hz0)
  rw [Real.log_pow, Real.log_mul (pow_ne_zero _ hp0.ne') hz0.ne', Real.log_pow] at hlog
  rw [arankCount, Real.log_div (pow_ne_zero _ hp0.ne') hz0.ne', Real.log_pow,
    div_le_iff₀ (Real.log_pos hp1), sub_le_iff_le_add]
  exact hlog.trans (by exact_mod_cast (Iff.rfl : (p^n ≤ p^r*z) ↔ (p^n ≤ p^r*z)))

theorem arank_le_iff_powered_witness (p n z a q : Nat) (hp : 1 < p) (hz : 0 < z) (hq : 0 < q) :
    arankCount p n z ≤ (a : ℝ) / q ↔ (p^n)^q ≤ p^a*z^q := by
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp
  have hp0 : 0 < (p : ℝ) := by linarith
  have hz0 : 0 < (z : ℝ) := by exact_mod_cast hz
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq
  have hl := Real.log_le_log_iff (pow_pos (pow_pos hp0 n) q) (mul_pos (pow_pos hp0 a) (pow_pos hz0 q))
  rw [Real.log_pow, Real.log_pow, Real.log_mul (pow_ne_zero _ hp0.ne') (pow_ne_zero _ hz0.ne'),
    Real.log_pow, Real.log_pow] at hl
  rw [arankCount, div_le_div_iff₀ (Real.log_pos hp1) hq0, Real.log_div (pow_ne_zero _ hp0.ne') hz0.ne', Real.log_pow]
  have hcast : ((p : ℝ)^n)^q ≤ (p : ℝ)^a * (z : ℝ)^q ↔ (p^n)^q ≤ p^a*z^q := by exact_mod_cast (Iff.rfl : (p^n)^q ≤ p^a*z^q ↔ (p^n)^q ≤ p^a*z^q)
  rw [←hcast, ←hl]
  constructor <;> intro h <;> nlinarith only [h]

theorem arank_ceil_is_least (p n z r : Nat) (hp : 1 < p) (hz : 0 < z) :
    ⌈arankCount p n z⌉₊ ≤ r ↔ p^n ≤ p^r*z :=
  Nat.ceil_le.trans (arank_le_iff_integer_witness p n z r hp hz)

theorem arank_nonnegative (p n z : Nat) (hp : 1 < p) (hz : 0 < z) (hzd : z ≤ p^n) :
    0 ≤ arankCount p n z := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp
  have hp0 : 0 < (p:ℝ) := by linarith
  have hz0 : 0 < (z:ℝ) := by exact_mod_cast hz
  have hd : (z:ℝ) ≤ (p:ℝ)^n := by exact_mod_cast hzd
  have hratio : 1 ≤ (p:ℝ)^n / z := (le_div_iff₀ hz0).mpr (by simpa using hd)
  exact div_nonneg (Real.log_nonneg hratio) (Real.log_pos hp1).le

theorem ceiling_overhead (p n z : Nat) (hp : 1 < p) (hz : 0 < z) (hzd : z ≤ p^n) :
    9 * (⌈arankCount p n z⌉₊ : ℝ) + 8 < 9 * arankCount p n z + 17 ∧
    9 * (⌈arankCount p n z⌉₊ : ℝ) + 16 < 9 * arankCount p n z + 25 := by
  have hc := Nat.ceil_lt_add_one (arank_nonnegative p n z hp hz hzd)
  constructor <;> linarith

#print axioms arank_le_iff_integer_witness
#print axioms arank_le_iff_powered_witness
#print axioms arank_ceil_is_least
#print axioms arank_nonnegative
#print axioms ceiling_overhead
end B19RealCalibration
