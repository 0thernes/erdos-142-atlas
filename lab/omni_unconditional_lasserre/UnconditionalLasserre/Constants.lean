import Mathlib.Data.Rat.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace UnconditionalLasserre

/-!
# Explicit Uniform Constants for the All-Order Lasserre Barrier

All constants depend solely on the Lasserre order `r ≥ 1`, completely independent
of the ambient group size `q^n`, subset size `|V|`, or interval length `N`.
-/

def B_const (r : ℕ) : ℕ := (2 * r) ^ 3

def U_const (r : ℕ) : ℕ := (B_const r + 1) ^ (2 * r)

def A_const (r : ℕ) : ℕ := (2 * r + 1) ^ r * U_const r

def L_const (r : ℕ) : ℕ := (r + 1) * (4 * r) ^ r

def D_const (r : ℕ) : ℕ := r.factorial * 4 ^ r * (L_const r) ^ 2 * (8 * r) ^ (2 * r)

def C_const (r : ℕ) : ℕ :=
  (r + 1) ^ 3 * U_const r * 2 ^ (3 * r) * (2 * A_const r) * D_const r

def p_rat (r : ℕ) : ℚ := 1 / (4 * (C_const r : ℚ) ^ 2)

def c_rat (r : ℕ) : ℚ := 3 * p_rat r / 4

def eps_rat (r : ℕ) : ℚ := 1 / (8 * (r : ℚ))

lemma B_const_pos {r : ℕ} (hr : 1 ≤ r) : 0 < B_const r := by
  unfold B_const; positivity

lemma U_const_pos {r : ℕ} (_hr : 1 ≤ r) : 0 < U_const r := by
  unfold U_const; positivity

lemma A_const_pos {r : ℕ} (hr : 1 ≤ r) : 0 < A_const r := by
  unfold A_const; have := U_const_pos hr; positivity

lemma L_const_pos {r : ℕ} (hr : 1 ≤ r) : 0 < L_const r := by
  unfold L_const; positivity

lemma D_const_pos {r : ℕ} (hr : 1 ≤ r) : 0 < D_const r := by
  unfold D_const
  have h1 : 0 < r.factorial := Nat.factorial_pos r
  have h2 := L_const_pos hr
  positivity

lemma C_const_ge_two {r : ℕ} (hr : 1 ≤ r) : 2 ≤ C_const r := by
  unfold C_const
  have hU : 1 ≤ U_const r := U_const_pos hr
  have hA : 1 ≤ A_const r := A_const_pos hr
  have hD : 1 ≤ D_const r := D_const_pos hr
  have h1 : 2 ≤ (r + 1) ^ 3 := by
    have : 2 ≤ r + 1 := by omega
    calc 2 ≤ 2 ^ 3 := by norm_num
      _ ≤ (r + 1) ^ 3 := Nat.pow_le_pow_left this 3
  have h2 : 1 ≤ 2 ^ (3 * r) := Nat.one_le_pow _ _ (by norm_num)
  have h3 : 1 ≤ 2 * A_const r := by omega
  calc 2 ≤ (r + 1) ^ 3 := h1
    _ = (r + 1) ^ 3 * 1 * 1 * 1 * 1 := by ring
    _ ≤ (r + 1) ^ 3 * U_const r * 2 ^ (3 * r) * (2 * A_const r) * D_const r := by
        gcongr

lemma C_const_pos {r : ℕ} (hr : 1 ≤ r) : 0 < C_const r :=
  lt_of_lt_of_le (by norm_num) (C_const_ge_two hr)

lemma p_rat_pos {r : ℕ} (hr : 1 ≤ r) : 0 < p_rat r := by
  unfold p_rat
  have hC : (0 : ℚ) < C_const r := Nat.cast_pos.mpr (C_const_pos hr)
  positivity

lemma p_rat_le_one_eighth {r : ℕ} (hr : 1 ≤ r) : p_rat r ≤ 1 / 8 := by
  unfold p_rat
  have hC : (2 : ℚ) ≤ C_const r := by exact_mod_cast C_const_ge_two hr
  have hsq : (16 : ℚ) ≤ 4 * (C_const r : ℚ) ^ 2 := by nlinarith
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

lemma c_rat_pos {r : ℕ} (hr : 1 ≤ r) : 0 < c_rat r := by
  unfold c_rat
  have := p_rat_pos hr
  positivity

lemma eps_rat_pos {r : ℕ} (hr : 1 ≤ r) : 0 < eps_rat r := by
  unfold eps_rat
  have : (0 : ℚ) < r := Nat.cast_pos.mpr (by omega)
  positivity

lemma p_rat_real_eq (r : ℕ) :
    (p_rat r : ℝ) = 1 / (4 * ((C_const r : ℝ) ^ 2)) := by
  unfold p_rat
  push_cast
  rfl

lemma c_rat_real_eq (r : ℕ) :
    (c_rat r : ℝ) = 3 * (p_rat r : ℝ) / 4 := by
  unfold c_rat
  push_cast
  rfl

lemma C_mul_sqrt_p {r : ℕ} (hr : 1 ≤ r) :
    (C_const r : ℝ) * Real.sqrt (p_rat r : ℝ) = 1 / 2 := by
  rw [p_rat_real_eq]
  have hC : (0 : ℝ) < C_const r := Nat.cast_pos.mpr (C_const_pos hr)
  have hrew : (1 : ℝ) / (4 * (C_const r : ℝ) ^ 2) = (1 / (2 * (C_const r : ℝ))) ^ 2 := by
    field_simp
    ring
  rw [hrew, Real.sqrt_sq (by positivity)]
  field_simp

private lemma nat_factorial_le_pow (r : ℕ) : r.factorial ≤ r ^ r := by
  rcases r with _ | r
  · norm_num
  · exact Nat.factorial_le_pow (r + 1)

lemma sixteen_C_sq_le_pow {r : ℕ} (hr : 1 ≤ r) :
    16 * (C_const r) ^ 2 ≤ (2 * r) ^ (84 * r) := by
  set t := 2 * r
  have ht2 : 2 ≤ t := by omega
  have hr1 : r + 1 ≤ t := by omega
  have h2r1 : 2 * r + 1 ≤ t ^ 2 := by nlinarith
  have h4r : 4 * r ≤ t ^ 2 := by nlinarith
  have h8r : 8 * r ≤ t ^ 3 := by nlinarith
  have hB : B_const r + 1 ≤ t ^ 4 := by
    unfold B_const
    show t ^ 3 + 1 ≤ t ^ 4
    have h1 : 1 ≤ t ^ 3 := Nat.one_le_pow _ _ (by omega)
    have hpow : t ^ 4 = t ^ 3 * t := by ring
    nlinarith
  have hU : U_const r ≤ t ^ (8 * r) := by
    unfold U_const
    calc (B_const r + 1) ^ (2 * r) ≤ (t ^ 4) ^ (2 * r) := Nat.pow_le_pow_left hB _
      _ = t ^ (8 * r) := by rw [← pow_mul]; congr 1; ring
  have hA : A_const r ≤ t ^ (10 * r) := by
    unfold A_const
    calc (2 * r + 1) ^ r * U_const r ≤ (t ^ 2) ^ r * t ^ (8 * r) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left h2r1 r) hU
      _ = t ^ (10 * r) := by rw [← pow_mul, ← pow_add]; congr 1; ring
  have hL : L_const r ≤ t ^ (2 * r + 1) := by
    unfold L_const
    calc (r + 1) * (4 * r) ^ r ≤ t * (t ^ 2) ^ r :=
          Nat.mul_le_mul hr1 (Nat.pow_le_pow_left h4r r)
      _ = t ^ (2 * r + 1) := by rw [← pow_mul, ← pow_succ']
  have hfac : r.factorial ≤ t ^ r := by
    calc r.factorial ≤ r ^ r := nat_factorial_le_pow r
      _ ≤ t ^ r := Nat.pow_le_pow_left (by omega) r
  have h4pow : 4 ^ r ≤ t ^ (2 * r) := by
    calc 4 ^ r = (2 ^ 2) ^ r := by norm_num
      _ ≤ (t ^ 2) ^ r := Nat.pow_le_pow_left (Nat.pow_le_pow_left ht2 2) r
      _ = t ^ (2 * r) := by rw [← pow_mul]
  have hD : D_const r ≤ t ^ (13 * r + 2) := by
    unfold D_const
    have hL2 : (L_const r) ^ 2 ≤ t ^ (4 * r + 2) := by
      calc (L_const r) ^ 2 ≤ (t ^ (2 * r + 1)) ^ 2 := Nat.pow_le_pow_left hL 2
        _ = t ^ (4 * r + 2) := by rw [← pow_mul]; congr 1; ring
    have h8p : (8 * r) ^ (2 * r) ≤ t ^ (6 * r) := by
      calc (8 * r) ^ (2 * r) ≤ (t ^ 3) ^ (2 * r) := Nat.pow_le_pow_left h8r _
        _ = t ^ (6 * r) := by rw [← pow_mul]; congr 1; ring
    calc r.factorial * 4 ^ r * (L_const r) ^ 2 * (8 * r) ^ (2 * r)
        ≤ t ^ r * t ^ (2 * r) * t ^ (4 * r + 2) * t ^ (6 * r) := by gcongr
      _ = t ^ (13 * r + 2) := by simp only [← pow_add]; congr 1; ring
  have hC : C_const r ≤ t ^ (34 * r + 6) := by
    unfold C_const
    have h2_3r : 2 ^ (3 * r) ≤ t ^ (3 * r) := Nat.pow_le_pow_left ht2 _
    have h2A : 2 * A_const r ≤ t ^ (10 * r + 1) := by
      calc 2 * A_const r ≤ t * t ^ (10 * r) := Nat.mul_le_mul ht2 hA
        _ = t ^ (10 * r + 1) := by rw [← pow_succ']
    have hr3 : (r + 1) ^ 3 ≤ t ^ 3 := Nat.pow_le_pow_left hr1 3
    calc (r + 1) ^ 3 * U_const r * 2 ^ (3 * r) * (2 * A_const r) * D_const r
        ≤ t ^ 3 * t ^ (8 * r) * t ^ (3 * r) * t ^ (10 * r + 1) * t ^ (13 * r + 2) := by gcongr
      _ = t ^ (34 * r + 6) := by simp only [← pow_add]; congr 1; ring
  have h16 : 16 ≤ t ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ t ^ 4 := Nat.pow_le_pow_left ht2 4
  calc 16 * (C_const r) ^ 2 ≤ t ^ 4 * (t ^ (34 * r + 6)) ^ 2 :=
        Nat.mul_le_mul h16 (Nat.pow_le_pow_left hC 2)
    _ = t ^ (68 * r + 16) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    _ ≤ t ^ (84 * r) := Nat.pow_le_pow_right (by omega) (by omega)

lemma inv_c_rat_le {r : ℕ} (hr : 1 ≤ r) :
    (1 : ℝ) / (c_rat r : ℝ) ≤ (2 * (r : ℝ)) ^ (84 * r) := by
  have hc_eq : (1 : ℝ) / (c_rat r : ℝ) = (16 * (C_const r : ℝ) ^ 2) / 3 := by
    rw [c_rat_real_eq, p_rat_real_eq]
    have hC : (C_const r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (C_const_pos hr))
    field_simp
    ring
  rw [hc_eq]
  have h1 : (16 * (C_const r : ℝ) ^ 2) / 3 ≤ 16 * (C_const r : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ 16 * (C_const r : ℝ) ^ 2 := by positivity
    linarith
  have h2 : (16 * (C_const r : ℝ) ^ 2) ≤ (2 * (r : ℝ)) ^ (84 * r) := by
    have hnat := sixteen_C_sq_le_pow hr
    have hcast : ((16 * (C_const r) ^ 2 : ℕ) : ℝ) ≤ (((2 * r) ^ (84 * r) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa [Nat.cast_mul, Nat.cast_pow] using hcast
  exact le_trans h1 h2

lemma log_inv_c_rat_le {r : ℕ} (hr : 1 ≤ r) :
    Real.log (1 / (c_rat r : ℝ)) ≤ 84 * (r : ℝ) * Real.log (2 * (r : ℝ)) := by
  have hc_pos : (0 : ℝ) < c_rat r := by exact_mod_cast c_rat_pos hr
  have h1 : Real.log (1 / (c_rat r : ℝ)) ≤ Real.log ((2 * (r : ℝ)) ^ (84 * r)) :=
    Real.log_le_log (by positivity) (inv_c_rat_le hr)
  rw [Real.log_pow] at h1
  simpa [Nat.cast_mul, mul_assoc] using h1

end UnconditionalLasserre
