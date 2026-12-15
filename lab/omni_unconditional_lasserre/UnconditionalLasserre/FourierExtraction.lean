import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic
import UnconditionalLasserre.Constants
import UnconditionalLasserre.DominatingLaw
import UnconditionalLasserre.CharacterAndOverlap

namespace UnconditionalLasserre

open scoped BigOperators
open Polynomial

/-!
# Profile Construction, Lagrange Coefficient Bound, 4th-Root Phase Extraction,
# Lemma 2 (`lemma_extract`), and Lemma 3 (`lemma_gain`)
-/

section ProfileAndExpectation

def gridT (r : ℕ) (j : Fin (r + 1)) : ℚ :=
  1 / 2 + (j.1 : ℚ) / (2 * (r : ℚ))

def zeta4 (z : Fin 4) : ℂ :=
  Complex.I ^ z.1

lemma norm_zeta4 (z : Fin 4) : ‖zeta4 z‖ = 1 := by
  unfold zeta4
  rw [norm_pow, Complex.norm_I, one_pow]

lemma star_zeta4_eq_cube (z : Fin 4) : star (zeta4 z) = (zeta4 z) ^ 3 := by
  unfold zeta4
  fin_cases z <;> simp [pow_succ]

lemma avg_zeta4_pow (a b : ℕ) :
    (4 : ℂ)⁻¹ * ∑ z : Fin 4, (zeta4 z) ^ a * (star (zeta4 z)) ^ b =
      if (a + 3 * b) % 4 = 0 then 1 else 0 := by
  have hterm : ∀ z : Fin 4, (zeta4 z) ^ a * (star (zeta4 z)) ^ b =
      (Complex.I ^ ((a + 3 * b) % 4)) ^ z.1 := by
    intro z
    rw [star_zeta4_eq_cube, ← pow_mul, ← pow_add]
    unfold zeta4
    rw [← pow_mul, mul_comm z.1, pow_mul]
    have hmod : Complex.I ^ (a + 3 * b) = Complex.I ^ ((a + 3 * b) % 4) := by
      have hdiv := (Nat.mod_add_div (a + 3 * b) 4).symm
      conv_lhs => rw [hdiv, pow_add, pow_mul, Complex.I_pow_four, one_pow, mul_one]
    rw [hmod]
  simp_rw [hterm]
  have hsum : ∀ w : ℂ, ∑ z : Fin 4, w ^ z.1 = 1 + w + w ^ 2 + w ^ 3 := fun w => by
    rw [Fin.sum_univ_four]
    simp [pow_zero, pow_one, add_assoc]
  rw [hsum]
  have hlt : (a + 3 * b) % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases h : (a + 3 * b) % 4
  · norm_num
  · simp [pow_succ]
  · simp [pow_succ]
  · simp [pow_succ]

lemma gridT_bounds {r : ℕ} (hr : 1 ≤ r) (j : Fin (r + 1)) :
    (1 / 2 : ℚ) ≤ gridT r j ∧ gridT r j ≤ 1 := by
  unfold gridT
  have hrpos : (0 : ℚ) < r := Nat.cast_pos.mpr (by omega)
  have hjle : (j.1 : ℚ) ≤ (r : ℚ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  constructor
  · have : (0 : ℚ) ≤ (j.1 : ℚ) / (2 * (r : ℚ)) := by positivity
    linarith
  · have : (j.1 : ℚ) / (2 * (r : ℚ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith

lemma gridT_avg {r : ℕ} (hr : 1 ≤ r) :
    ((r + 1 : ℚ))⁻¹ * ∑ j : Fin (r + 1), gridT r j = 3 / 4 := by
  unfold gridT
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.sum_div]
  have hsum : ∑ j : Fin (r + 1), (j.1 : ℚ) = (r : ℚ) * ((r : ℚ) + 1) / 2 := by
    have hnat : ∑ j ∈ Finset.range (r + 1), j = r * (r + 1) / 2 := by
      have h1 := Finset.sum_range_id (r + 1)
      simp only [Nat.add_sub_cancel] at h1
      rw [h1, Nat.mul_comm]
    have heq : ∑ j : Fin (r + 1), (j.1 : ℚ) = ((∑ j ∈ Finset.range (r + 1), j : ℕ) : ℚ) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => (k : ℚ)) (r + 1), Nat.cast_sum]
    rw [heq, hnat]
    have hdvd : 2 ∣ r * (r + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self r)
    rw [Nat.cast_div hdvd (by norm_num)]
    push_cast
    rfl
  rw [hsum]
  have hrne : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr1ne : (r : ℚ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp [hrne, hr1ne]
  ring

noncomputable def gProfile {q n : ℕ} (r : ℕ)
    (ζ : Fin r → Fin 4) (ω : Fin r → (Fin n → ZMod q)) (v : Fin n → ZMod q) : ℝ :=
  1 + (eps_rat r : ℝ) * ∑ j : Fin r, 2 * (zeta4 (ζ j) * charG (ω j) v).re

noncomputable def fProfile {q n : ℕ} (r : ℕ)
    (tIdx : Fin (r + 1)) (ζ : Fin r → Fin 4) (ω : Fin r → (Fin n → ZMod q)) (v : Fin n → ZMod q) : ℝ :=
  (gridT r tIdx : ℝ) * gProfile r ζ ω v

noncomputable def uProfile {q n : ℕ} (r : ℕ)
    (tIdx : Fin (r + 1)) (ζ : Fin r → Fin 4) (ω : Fin r → (Fin n → ZMod q)) (v : Fin n → ZMod q) : ℝ :=
  (p_rat r : ℝ) * fProfile r tIdx ζ ω v

lemma gProfile_complex_eq {q n : ℕ} [NeZero q] (r : ℕ)
    (ζ : Fin r → Fin 4) (ω : Fin r → (Fin n → ZMod q)) (v : Fin n → ZMod q) :
    (gProfile r ζ ω v : ℂ) =
      1 + (eps_rat r : ℂ) *
        ∑ j : Fin r,
          (zeta4 (ζ j) * charG (ω j) v + star (zeta4 (ζ j)) * charG (-ω j) v) := by
  unfold gProfile
  push_cast
  congr 1
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [charG_neg_left, ← star_mul']
  have hre : ∀ z : ℂ, z + star z = 2 * (z.re : ℂ) := fun z => by
    rw [Complex.star_def, Complex.add_conj]
    push_cast
    ring
  rw [hre]

lemma gProfile_eq_sum_initSlot {q n : ℕ} [NeZero q] (r : ℕ)
    (ζ : Fin r → Fin 4) (ω : Fin r → (Fin n → ZMod q)) (v : Fin n → ZMod q) :
    (gProfile r ζ ω v : ℂ) = ∑ ch : InitSlot r,
      match ch with
      | none => (1 : ℂ)
      | some (false, j) => (eps_rat r : ℂ) * zeta4 (ζ j) * charG (ω j) v
      | some (true, j) => (eps_rat r : ℂ) * star (zeta4 (ζ j)) * charG (-ω j) v := by
  rw [gProfile_complex_eq]
  unfold InitSlot
  rw [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool, Finset.mul_sum]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => by ring)

lemma gProfile_bounds {q n : ℕ} {r : ℕ} (hr : 1 ≤ r)
    (ζ : Fin r → Fin 4) (ω : Fin r → (Fin n → ZMod q)) (v : Fin n → ZMod q) :
    (3 / 4 : ℝ) ≤ gProfile r ζ ω v ∧ gProfile r ζ ω v ≤ 5 / 4 := by
  unfold gProfile
  have hterm : ∀ j : Fin r, |2 * (zeta4 (ζ j) * charG (ω j) v).re| ≤ 2 := fun j => by
    have hre : |(zeta4 (ζ j) * charG (ω j) v).re| ≤ ‖zeta4 (ζ j) * charG (ω j) v‖ :=
      Complex.abs_re_le_norm _
    rw [norm_mul, norm_zeta4, norm_charG, mul_one] at hre
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hsum : |∑ j : Fin r, 2 * (zeta4 (ζ j) * charG (ω j) v).re| ≤ 2 * (r : ℝ) := by
    calc |∑ j : Fin r, 2 * (zeta4 (ζ j) * charG (ω j) v).re|
        ≤ ∑ j : Fin r, |2 * (zeta4 (ζ j) * charG (ω j) v).re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin r, (2 : ℝ) := Finset.sum_le_sum (fun j _ => hterm j)
      _ = 2 * (r : ℝ) := by simp [mul_comm]
  have heps : (eps_rat r : ℝ) = 1 / (8 * (r : ℝ)) := by unfold eps_rat; push_cast; rfl
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hprod : |(eps_rat r : ℝ) * ∑ j : Fin r, 2 * (zeta4 (ζ j) * charG (ω j) v).re| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_pos (by rw [heps]; positivity)]
    calc (eps_rat r : ℝ) * |∑ j : Fin r, 2 * (zeta4 (ζ j) * charG (ω j) v).re|
        ≤ (eps_rat r : ℝ) * (2 * (r : ℝ)) := mul_le_mul_of_nonneg_left hsum (by rw [heps]; positivity)
      _ = 1 / 4 := by rw [heps]; field_simp; ring
  have habs := abs_le.mp hprod
  constructor <;> linarith

lemma fProfile_bounds {q n : ℕ} {r : ℕ} (hr : 1 ≤ r)
    (tIdx : Fin (r + 1)) (ζ : Fin r → Fin 4) (ω : Fin r → (Fin n → ZMod q)) (v : Fin n → ZMod q) :
    (3 / 8 : ℝ) ≤ fProfile r tIdx ζ ω v ∧ fProfile r tIdx ζ ω v ≤ 5 / 4 := by
  unfold fProfile
  have ht := gridT_bounds hr tIdx
  have ht1 : (1 / 2 : ℝ) ≤ (gridT r tIdx : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr ht.1
    simpa using this
  have ht2 : (gridT r tIdx : ℝ) ≤ 1 := by
    have := (Rat.cast_le (K := ℝ)).mpr ht.2
    simpa using this
  have hg := gProfile_bounds hr ζ ω v
  constructor <;> nlinarith

lemma fProfile_mul_one_sub_bounds {q n : ℕ} {r : ℕ} (hr : 1 ≤ r)
    (tIdx : Fin (r + 1)) (ζ : Fin r → Fin 4) (ω : Fin r → (Fin n → ZMod q)) (v : Fin n → ZMod q) :
    (1 / 4 : ℝ) ≤ fProfile r tIdx ζ ω v * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω v) ∧
    fProfile r tIdx ζ ω v * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω v) ≤ 2 := by
  have hf := fProfile_bounds hr tIdx ζ ω v
  have hp1 : (0 : ℝ) < p_rat r := by exact_mod_cast p_rat_pos hr
  have hp2 : (p_rat r : ℝ) ≤ 1 / 8 := by
    have := (Rat.cast_le (K := ℝ)).mpr (p_rat_le_one_eighth hr)
    simpa using this
  have hpf_le : (p_rat r : ℝ) * fProfile r tIdx ζ ω v ≤ 5 / 32 := by nlinarith
  have hpf_nn : 0 ≤ (p_rat r : ℝ) * fProfile r tIdx ζ ω v := by nlinarith
  constructor <;> nlinarith

noncomputable def expectAll {q n : ℕ} [NeZero q] (r : ℕ)
    (F : Fin (r + 1) → (Fin r → Fin 4) → (Fin r → (Fin n → ZMod q)) → ℝ) : ℝ :=
  ((r + 1 : ℝ)⁻¹ * (4 ^ r : ℝ)⁻¹) *
    ∑ tIdx : Fin (r + 1),
      ∑ ζ : Fin r → Fin 4,
        ∑ ω : Fin r → (Fin n → ZMod q),
          (domLaw r (Fin n → ZMod q) ω : ℝ) * F tIdx ζ ω

lemma expectAll_add {q n : ℕ} [NeZero q] (r : ℕ)
    (F G : Fin (r + 1) → (Fin r → Fin 4) → (Fin r → (Fin n → ZMod q)) → ℝ) :
    expectAll r (fun t ζ ω => F t ζ ω + G t ζ ω) = expectAll r F + expectAll r G := by
  unfold expectAll
  simp_rw [mul_add, Finset.sum_add_distrib]
  ring

lemma expectAll_sub {q n : ℕ} [NeZero q] (r : ℕ)
    (F G : Fin (r + 1) → (Fin r → Fin 4) → (Fin r → (Fin n → ZMod q)) → ℝ) :
    expectAll r (fun t ζ ω => F t ζ ω - G t ζ ω) = expectAll r F - expectAll r G := by
  unfold expectAll
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  ring

lemma expectAll_const_mul {q n : ℕ} [NeZero q] (r : ℕ) (c : ℝ)
    (F : Fin (r + 1) → (Fin r → Fin 4) → (Fin r → (Fin n → ZMod q)) → ℝ) :
    expectAll r (fun t ζ ω => c * F t ζ ω) = c * expectAll r F := by
  unfold expectAll
  have h : ∀ t ζ ω, (domLaw r (Fin n → ZMod q) ω : ℝ) * (c * F t ζ ω) =
      c * ((domLaw r (Fin n → ZMod q) ω : ℝ) * F t ζ ω) := fun _ _ _ => by ring
  simp_rw [h, ← Finset.mul_sum]
  ring

lemma expectAll_nonneg {q n : ℕ} [Fact q.Prime] (r : ℕ)
    (F : Fin (r + 1) → (Fin r → Fin 4) → (Fin r → (Fin n → ZMod q)) → ℝ)
    (hF : ∀ t ζ ω, 0 ≤ F t ζ ω) :
    0 ≤ expectAll r F := by
  unfold expectAll
  refine mul_nonneg (by positivity) ?_
  refine Finset.sum_nonneg (fun t _ => Finset.sum_nonneg (fun ζ _ => Finset.sum_nonneg (fun ω _ => ?_)))
  have hd : (0 : ℝ) ≤ domLaw r (Fin n → ZMod q) ω := by exact_mod_cast domLaw_nonneg r ω
  exact mul_nonneg hd (hF t ζ ω)

lemma expectAll_const {q n : ℕ} [Fact q.Prime] (r : ℕ) (c : ℝ) :
    expectAll (q := q) (n := n) r (fun _ _ _ => c) = c := by
  unfold expectAll
  have hd : ∑ ω : Fin r → (Fin n → ZMod q), (domLaw r (Fin n → ZMod q) ω : ℝ) = 1 := by
    exact_mod_cast domLaw_sum_one (G := Fin n → ZMod q) r
  have hω : ∑ ω : Fin r → (Fin n → ZMod q), (domLaw r (Fin n → ZMod q) ω : ℝ) * c = c := by
    rw [← Finset.sum_mul, hd, one_mul]
  simp_rw [hω]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
             Finset.prod_const, nsmul_eq_mul]
  have h1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2 : ((4 ^ r : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

lemma expectAll_uProfile {q n : ℕ} [Fact q.Prime] {r : ℕ} (hr : 1 ≤ r)
    (v : Fin n → ZMod q) :
    expectAll r (fun t ζ ω => uProfile r t ζ ω v) = (c_rat r : ℝ) := by
  have hC : ((expectAll r (fun t ζ ω => uProfile r t ζ ω v) : ℝ) : ℂ) = ((c_rat r : ℝ) : ℂ) := by
    unfold expectAll uProfile fProfile
    push_cast
    simp_rw [gProfile_complex_eq]
    have hinner_z : ∀ (t : Fin (r + 1)) (ω : Fin r → (Fin n → ZMod q)),
        ∑ ζ : Fin r → Fin 4,
          (1 + (eps_rat r : ℂ) *
            ∑ j : Fin r, (zeta4 (ζ j) * charG (ω j) v + star (zeta4 (ζ j)) * charG (-ω j) v)) =
        (4 ^ r : ℂ) := by
      intro t ω
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_pi]
      simp only [Fintype.card_fin, Finset.prod_const, Finset.card_univ, nsmul_eq_mul, mul_one,
                 Nat.cast_pow, Nat.cast_ofNat]
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hzero : ∀ j : Fin r,
          ∑ ζ : Fin r → Fin 4,
            (zeta4 (ζ j) * charG (ω j) v + star (zeta4 (ζ j)) * charG (-ω j) v) = 0 := by
        intro j
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
        have hz1 : ∑ ζ : Fin r → Fin 4, zeta4 (ζ j) = 0 := by
          have hprod : ∑ ζ : Fin r → Fin 4, ∏ k : Fin r, (if k = j then zeta4 (ζ k) else (1 : ℂ)) =
              ∏ k : Fin r, ∑ z : Fin 4, (if k = j then zeta4 z else (1 : ℂ)) :=
            (Fintype.prod_sum (fun (k : Fin r) (z : Fin 4) => if k = j then zeta4 z else (1 : ℂ))).symm
          have hlhs : ∑ ζ : Fin r → Fin 4, ∏ k : Fin r, (if k = j then zeta4 (ζ k) else (1 : ℂ)) =
              ∑ ζ : Fin r → Fin 4, zeta4 (ζ j) := by
            refine Finset.sum_congr rfl (fun ζ _ => by simp)
          rw [← hlhs, hprod]
          refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
          simp only [↓reduceIte]
          have h10 := avg_zeta4_pow 1 0
          simp only [pow_one, pow_zero, mul_one] at h10
          have : (4 : ℂ)⁻¹ * ∑ z : Fin 4, zeta4 z = 0 := by simpa using h10
          exact (mul_eq_zero.mp this).resolve_left (by norm_num)
        have hz2 : ∑ ζ : Fin r → Fin 4, star (zeta4 (ζ j)) = 0 := by
          have h := congrArg star hz1
          simpa [map_sum] using h
        rw [hz1, hz2]; ring
      simp only [hzero, Finset.sum_const_zero, mul_zero, add_zero]
    have hswap :
        ∑ t : Fin (r + 1), ∑ ζ : Fin r → Fin 4, ∑ ω : Fin r → (Fin n → ZMod q),
          (domLaw r (Fin n → ZMod q) ω : ℂ) *
            ((p_rat r : ℂ) * ((gridT r t : ℂ) *
              (1 + (eps_rat r : ℂ) *
                ∑ j : Fin r, (zeta4 (ζ j) * charG (ω j) v + star (zeta4 (ζ j)) * charG (-ω j) v)))) =
        (p_rat r : ℂ) * (4 ^ r : ℂ) * (∑ t : Fin (r + 1), (gridT r t : ℂ)) := by
      have hd : ∑ ω : Fin r → (Fin n → ZMod q), (domLaw r (Fin n → ZMod q) ω : ℂ) = 1 := by
        exact_mod_cast domLaw_sum_one (G := Fin n → ZMod q) r
      calc ∑ t : Fin (r + 1), ∑ ζ : Fin r → Fin 4, ∑ ω : Fin r → (Fin n → ZMod q),
              (domLaw r (Fin n → ZMod q) ω : ℂ) *
                ((p_rat r : ℂ) * ((gridT r t : ℂ) *
                  (1 + (eps_rat r : ℂ) *
                    ∑ j : Fin r, (zeta4 (ζ j) * charG (ω j) v + star (zeta4 (ζ j)) * charG (-ω j) v))))
          = ∑ t : Fin (r + 1), (p_rat r : ℂ) * (gridT r t : ℂ) *
              ∑ ω : Fin r → (Fin n → ZMod q), (domLaw r (Fin n → ZMod q) ω : ℂ) *
                ∑ ζ : Fin r → Fin 4,
                  (1 + (eps_rat r : ℂ) *
                    ∑ j : Fin r, (zeta4 (ζ j) * charG (ω j) v + star (zeta4 (ζ j)) * charG (-ω j) v)) := by
              refine Finset.sum_congr rfl (fun t _ => ?_)
              rw [Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl (fun ω _ => ?_)
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl (fun ζ _ => by ring)
        _ = ∑ t : Fin (r + 1), (p_rat r : ℂ) * (gridT r t : ℂ) * ((4 ^ r : ℂ) * 1) := by
              refine Finset.sum_congr rfl (fun t _ => ?_)
              simp_rw [hinner_z t, ← Finset.sum_mul, hd, one_mul, mul_one]
        _ = (p_rat r : ℂ) * (4 ^ r : ℂ) * ∑ t : Fin (r + 1), (gridT r t : ℂ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun t _ => by ring)
    rw [hswap]
    have htavg : ((r + 1 : ℂ))⁻¹ * ∑ t : Fin (r + 1), (gridT r t : ℂ) = 3 / 4 := by
      have hq := congrArg (fun x : ℚ => (x : ℂ)) (gridT_avg hr)
      simpa using hq
    have hcC : (c_rat r : ℂ) = 3 * (p_rat r : ℂ) / 4 := by
      unfold c_rat; push_cast; ring
    rw [hcC]
    have h4ne : (4 ^ r : ℂ) ≠ 0 := pow_ne_zero r (by norm_num)
    calc (((r : ℂ) + 1)⁻¹ * (4 ^ r : ℂ)⁻¹) * ((p_rat r : ℂ) * (4 ^ r : ℂ) * ∑ t : Fin (r + 1), (gridT r t : ℂ))
        = (p_rat r : ℂ) * (((r + 1 : ℂ))⁻¹ * ∑ t : Fin (r + 1), (gridT r t : ℂ)) * ((4 ^ r : ℂ)⁻¹ * (4 ^ r : ℂ)) := by ring
      _ = (p_rat r : ℂ) * (3 / 4) * 1 := by rw [htavg, inv_mul_cancel₀ h4ne]
      _ = 3 * (p_rat r : ℂ) / 4 := by ring
  exact Complex.ofReal_injective hC

/-- Every product moment `𝔼[∏_{v ∈ S} uProfile v]` is a rational number. -/
lemma expectAll_prod_uProfile_rat {q n : ℕ} [Fact q.Prime] (r : ℕ)
    (S : Finset (Fin n → ZMod q)) :
    ∃ yQ : ℚ, expectAll r (fun t ζ ω => ∏ v ∈ S, uProfile r t ζ ω v) = (yQ : ℝ) := by
  classical
  -- Expand gProfile over choices `InitSlot r` (= none | some (false, j) | some (true, j))!
  let termC (ζ : Fin r → Fin 4) (ω : Fin r → (Fin n → ZMod q)) (v : Fin n → ZMod q)
      (ch : InitSlot r) : ℂ :=
    match ch with
    | none => 1
    | some (false, j) => (eps_rat r : ℂ) * zeta4 (ζ j) * charG (ω j) v
    | some (true, j) => (eps_rat r : ℂ) * star (zeta4 (ζ j)) * charG (-ω j) v
  have hg_sum : ∀ ζ ω v, (gProfile r ζ ω v : ℂ) = ∑ ch : InitSlot r, termC ζ ω v ch := fun ζ ω v =>
    gProfile_eq_sum_initSlot r ζ ω v
  -- For each fixed choice function `φ : S → InitSlot r`, the (ζ, ω)-average is rational!
  have hphi_rat : ∀ φ : S → InitSlot r,
      ∃ qval : ℚ,
        (4 ^ r : ℂ)⁻¹ *
          ∑ ζ : Fin r → Fin 4,
            ∑ ω : Fin r → (Fin n → ZMod q),
              (domLaw r (Fin n → ZMod q) ω : ℂ) * ∏ v : S, termC ζ ω v.1 (φ v) = (qval : ℂ) := by
    intro φ
    -- Separate eps powers, ζ-factors, and ω-character factors
    let epsC (ch : InitSlot r) : ℚ := match ch with | none => 1 | some _ => eps_rat r
    let posCnt (j : Fin r) : ℕ := (Finset.univ.filter (fun v : S => φ v = some (false, j))).card
    let negCnt (j : Fin r) : ℕ := (Finset.univ.filter (fun v : S => φ v = some (true, j))).card
    let uVec (j : Fin r) : Fin n → ZMod q :=
      ∑ v : S,
        match φ v with
        | some (false, k) => if k = j then v.1 else 0
        | some (true, k) => if k = j then -v.1 else 0
        | none => 0
    have hprod_split : ∀ ζ ω,
        ∏ v : S, termC ζ ω v.1 (φ v) =
        ((∏ v : S, epsC (φ v) : ℚ) : ℂ) *
          (∏ j : Fin r, (zeta4 (ζ j)) ^ posCnt j * (star (zeta4 (ζ j))) ^ negCnt j) *
          charProd uVec ω := by
      intro ζ ω
      -- Verify each of the three factors matches pointwise on v : S
      have hterm_split : ∀ v : S,
          termC ζ ω v.1 (φ v) =
          (epsC (φ v) : ℂ) *
            (∏ j : Fin r,
              match φ v with
              | some (false, k) => if k = j then zeta4 (ζ j) else 1
              | some (true, k) => if k = j then star (zeta4 (ζ j)) else 1
              | none => 1) *
            (∏ j : Fin r,
              charG (ω j) (match φ v with
                | some (false, k) => if k = j then v.1 else 0
                | some (true, k) => if k = j then -v.1 else 0
                | none => 0)) := by
        intro v
        cases h : φ v with
        | none => simp [termC, epsC, charG_zero_right]
        | some p =>
          rcases p with ⟨sgn, k⟩
          cases sgn with
          | false =>
            have hp1 : ∏ j : Fin r, (if k = j then zeta4 (ζ j) else (1 : ℂ)) = zeta4 (ζ k) := by
              rw [Finset.prod_eq_single k]
              · simp
              · intro j _ hjk; simp [Ne.symm hjk]
              · intro hk; exact absurd (Finset.mem_univ k) hk
            have hp2 : ∏ j : Fin r, charG (ω j) (if k = j then v.1 else 0) = charG (ω k) v.1 := by
              rw [Finset.prod_eq_single k]
              · simp
              · intro j _ hjk; simp [Ne.symm hjk, charG_zero_right]
              · intro hk; exact absurd (Finset.mem_univ k) hk
            simp only [termC, epsC, hp1, hp2]
          | true =>
            have hp1 : ∏ j : Fin r, (if k = j then star (zeta4 (ζ j)) else (1 : ℂ)) = star (zeta4 (ζ k)) := by
              rw [Finset.prod_eq_single k]
              · simp
              · intro j _ hjk; simp [Ne.symm hjk]
              · intro hk; exact absurd (Finset.mem_univ k) hk
            have hp2 : ∏ j : Fin r, charG (ω j) (if k = j then -v.1 else 0) = charG (-ω k) v.1 := by
              rw [Finset.prod_eq_single k]
              · simp [charG_neg_left, charG_neg_right]
              · intro j _ hjk; simp [Ne.symm hjk, charG_zero_right]
              · intro hk; exact absurd (Finset.mem_univ k) hk
            simp only [termC, epsC, hp1, hp2]
      simp_rw [hterm_split, Finset.prod_mul_distrib, Rat.cast_prod]
      congr 1
      · congr 1
        rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl (fun j _ => ?_)
        have hsplit_j : ∀ v : S,
            (match φ v with
              | some (false, k) => if k = j then zeta4 (ζ j) else (1 : ℂ)
              | some (true, k) => if k = j then star (zeta4 (ζ j)) else 1
              | none => 1) =
            (if φ v = some (false, j) then zeta4 (ζ j) else 1) *
            (if φ v = some (true, j) then star (zeta4 (ζ j)) else 1) := by
          intro v
          cases h : φ v with
          | none => simp
          | some p =>
            rcases p with ⟨sgn, k⟩
            cases sgn <;> by_cases hkj : k = j <;> simp [hkj]
        simp_rw [hsplit_j, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
                 Finset.prod_const]
        rfl
      · unfold charProd uVec
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl (fun j _ => (charG_sum_right _ _ _).symm)
    simp_rw [hprod_split]
    rcases domLaw_charProd_rat (q := q) (n := n) (r := r) uVec with ⟨qω, hqω⟩
    let qζ : ℚ := ∏ j : Fin r, if (posCnt j + 3 * negCnt j) % 4 = 0 then (1 : ℚ) else 0
    refine ⟨(∏ v : S, epsC (φ v)) * qζ * qω, ?_⟩
    have hpull :
        (4 ^ r : ℂ)⁻¹ *
          ∑ ζ : Fin r → Fin 4,
            ∑ ω : Fin r → (Fin n → ZMod q),
              (domLaw r (Fin n → ZMod q) ω : ℂ) *
                (((∏ v : S, epsC (φ v) : ℚ) : ℂ) *
                  (∏ j : Fin r, (zeta4 (ζ j)) ^ posCnt j * (star (zeta4 (ζ j))) ^ negCnt j) *
                  charProd uVec ω) =
        ((∏ v : S, epsC (φ v) : ℚ) : ℂ) *
          ((4 ^ r : ℂ)⁻¹ * ∑ ζ : Fin r → Fin 4,
            ∏ j : Fin r, (zeta4 (ζ j)) ^ posCnt j * (star (zeta4 (ζ j))) ^ negCnt j) *
          (∑ ω : Fin r → (Fin n → ZMod q),
            (domLaw r (Fin n → ZMod q) ω : ℂ) * charProd uVec ω) := by
      have h1 : ∀ (ζ : Fin r → Fin 4),
          ∑ ω : Fin r → (Fin n → ZMod q),
            (domLaw r (Fin n → ZMod q) ω : ℂ) *
              (((∏ v : S, epsC (φ v) : ℚ) : ℂ) *
                (∏ j : Fin r, (zeta4 (ζ j)) ^ posCnt j * (star (zeta4 (ζ j))) ^ negCnt j) *
                charProd uVec ω) =
          ((∏ v : S, epsC (φ v) : ℚ) : ℂ) *
            (∏ j : Fin r, (zeta4 (ζ j)) ^ posCnt j * (star (zeta4 (ζ j))) ^ negCnt j) *
            (∑ ω : Fin r → (Fin n → ZMod q),
              (domLaw r (Fin n → ZMod q) ω : ℂ) * charProd uVec ω) := fun ζ => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun ω _ => by ring)
      simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    rw [hpull, hqω]
    have hζ_avg :
        (4 ^ r : ℂ)⁻¹ * ∑ ζ : Fin r → Fin 4,
          ∏ j : Fin r, (zeta4 (ζ j)) ^ posCnt j * (star (zeta4 (ζ j))) ^ negCnt j =
        (qζ : ℂ) := by
      rw [(Fintype.prod_sum (fun (j : Fin r) (z : Fin 4) => (zeta4 z) ^ posCnt j * (star (zeta4 z)) ^ negCnt j)).symm]
      have h4 : (4 ^ r : ℂ)⁻¹ = ∏ _j : Fin r, (4 : ℂ)⁻¹ := by simp [inv_pow]
      rw [h4, ← Finset.prod_mul_distrib]
      simp_rw [avg_zeta4_pow]
      unfold qζ
      push_cast
      refine Finset.prod_congr rfl (fun j _ => by split_ifs <;> simp)
    rw [hζ_avg]
    push_cast
    rfl
  choose qphi hqphi using hphi_rat
  let qt : ℚ := (p_rat r) ^ S.card * ((r + 1 : ℚ)⁻¹ * ∑ tIdx : Fin (r + 1), (gridT r tIdx) ^ S.card)
  refine ⟨qt * ∑ φ : S → InitSlot r, qphi φ, ?_⟩
  apply Complex.ofReal_injective
  unfold expectAll uProfile fProfile
  push_cast
  have hprod_t : ∀ tIdx ζ ω,
      ∏ v ∈ S, ((p_rat r : ℂ) * ((gridT r tIdx : ℂ) * (gProfile r ζ ω v : ℂ))) =
      ((p_rat r : ℂ) ^ S.card * (gridT r tIdx : ℂ) ^ S.card) *
        ∑ φ : S → InitSlot r, ∏ v : S, termC ζ ω v.1 (φ v) := by
    intro tIdx ζ ω
    simp_rw [Finset.prod_mul_distrib, Finset.prod_const, hg_sum]
    rw [mul_assoc]
    congr 1; congr 1
    rw [← Finset.prod_coe_sort S]
    exact Fintype.prod_sum (fun (v : S) (ch : InitSlot r) => termC ζ ω v.1 ch)
  simp_rw [hprod_t]
  have hstep :
      (((r : ℂ) + 1)⁻¹ * (4 ^ r : ℂ)⁻¹) *
        ∑ tIdx : Fin (r + 1), ∑ ζ : Fin r → Fin 4, ∑ ω : Fin r → (Fin n → ZMod q),
          (domLaw r (Fin n → ZMod q) ω : ℂ) *
            (((p_rat r : ℂ) ^ S.card * (gridT r tIdx : ℂ) ^ S.card) *
              ∑ φ : S → InitSlot r, ∏ v : S, termC ζ ω v.1 (φ v)) =
      (qt : ℂ) * ∑ φ : S → InitSlot r,
        (4 ^ r : ℂ)⁻¹ *
          ∑ ζ : Fin r → Fin 4, ∑ ω : Fin r → (Fin n → ZMod q),
            (domLaw r (Fin n → ZMod q) ω : ℂ) * ∏ v : S, termC ζ ω v.1 (φ v) := by
    have hinner : ∀ tIdx,
        ∑ ζ : Fin r → Fin 4, ∑ ω : Fin r → (Fin n → ZMod q),
          (domLaw r (Fin n → ZMod q) ω : ℂ) *
            (((p_rat r : ℂ) ^ S.card * (gridT r tIdx : ℂ) ^ S.card) *
              ∑ φ : S → InitSlot r, ∏ v : S, termC ζ ω v.1 (φ v)) =
        ((p_rat r : ℂ) ^ S.card * (gridT r tIdx : ℂ) ^ S.card) *
          ∑ φ : S → InitSlot r,
            ∑ ζ : Fin r → Fin 4, ∑ ω : Fin r → (Fin n → ZMod q),
              (domLaw r (Fin n → ZMod q) ω : ℂ) * ∏ v : S, termC ζ ω v.1 (φ v) := by
      intro tIdx
      have h1 : ∀ ζ ω,
          (domLaw r (Fin n → ZMod q) ω : ℂ) *
            (((p_rat r : ℂ) ^ S.card * (gridT r tIdx : ℂ) ^ S.card) *
              ∑ φ : S → InitSlot r, ∏ v : S, termC ζ ω v.1 (φ v)) =
          ((p_rat r : ℂ) ^ S.card * (gridT r tIdx : ℂ) ^ S.card) *
            ∑ φ : S → InitSlot r,
              (domLaw r (Fin n → ZMod q) ω : ℂ) * ∏ v : S, termC ζ ω v.1 (φ v) := fun ζ ω => by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun φ _ => by ring)
      simp_rw [h1]
      calc ∑ ζ : Fin r → Fin 4, ∑ ω : Fin r → (Fin n → ZMod q),
              ((p_rat r : ℂ) ^ S.card * (gridT r tIdx : ℂ) ^ S.card) *
                ∑ φ : S → InitSlot r, (domLaw r (Fin n → ZMod q) ω : ℂ) * ∏ v : S, termC ζ ω v.1 (φ v)
          = ((p_rat r : ℂ) ^ S.card * (gridT r tIdx : ℂ) ^ S.card) *
              ∑ ζ : Fin r → Fin 4, ∑ ω : Fin r → (Fin n → ZMod q), ∑ φ : S → InitSlot r,
                (domLaw r (Fin n → ZMod q) ω : ℂ) * ∏ v : S, termC ζ ω v.1 (φ v) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun ζ _ => (Finset.mul_sum _ _ _).symm)
        _ = ((p_rat r : ℂ) ^ S.card * (gridT r tIdx : ℂ) ^ S.card) *
              ∑ ζ : Fin r → Fin 4, ∑ φ : S → InitSlot r, ∑ ω : Fin r → (Fin n → ZMod q),
                (domLaw r (Fin n → ZMod q) ω : ℂ) * ∏ v : S, termC ζ ω v.1 (φ v) := by
              congr 1; exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = _ := by congr 1; exact Finset.sum_comm
    simp_rw [hinner, ← Finset.sum_mul, ← Finset.mul_sum]
    unfold qt
    push_cast
    ring
  rw [hstep]
  congr 1
  refine Finset.sum_congr rfl (fun φ _ => hqphi φ)

end ProfileAndExpectation

/-!
## Lagrange Polynomial Coefficient Bound (`L_const r`)
-/

section LagrangeBound

noncomputable def polyL1 (P : ℂ[X]) : ℝ :=
  ∑ k ∈ P.support, ‖P.coeff k‖

lemma coeff_norm_le_polyL1 (P : ℂ[X]) (m : ℕ) :
    ‖P.coeff m‖ ≤ polyL1 P := by
  unfold polyL1
  by_cases hm : m ∈ P.support
  · exact Finset.single_le_sum (fun k _ => norm_nonneg _) hm
  · have h0 : P.coeff m = 0 := by simpa [Polynomial.mem_support_iff] using hm
    rw [h0, norm_zero]
    exact Finset.sum_nonneg (fun k _ => norm_nonneg _)

lemma polyL1_eq_sum_range (P : ℂ[X]) {N : ℕ} (hN : P.natDegree < N) :
    polyL1 P = ∑ k ∈ Finset.range N, ‖P.coeff k‖ := by
  unfold polyL1
  refine Finset.sum_subset ?_ ?_
  · intro k hk
    exact Finset.mem_range.mpr (lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp k hk) hN)
  · intro k _ hk
    have h0 : P.coeff k = 0 := by simpa [Polynomial.mem_support_iff] using hk
    simp [h0]

lemma polyL1_one : polyL1 (1 : ℂ[X]) = 1 := by
  rw [polyL1_eq_sum_range 1 (N := 1) (by simp)]
  simp

lemma polyL1_mul_le (P Q : ℂ[X]) :
    polyL1 (P * Q) ≤ polyL1 P * polyL1 Q := by
  set M := P.natDegree + Q.natDegree + 2
  have hPQ : (P * Q).natDegree < M := by
    have := Polynomial.natDegree_mul_le (p := P) (q := Q)
    omega
  rw [polyL1_eq_sum_range (P * Q) hPQ,
      polyL1_eq_sum_range P (N := M) (by omega),
      polyL1_eq_sum_range Q (N := M) (by omega)]
  have hstep : ∀ k ∈ Finset.range M,
      ‖(P * Q).coeff k‖ ≤ ∑ a ∈ Finset.antidiagonal k, ‖P.coeff a.1‖ * ‖Q.coeff a.2‖ := by
    intro k _
    rw [Polynomial.coeff_mul]
    calc ‖∑ a ∈ Finset.antidiagonal k, P.coeff a.1 * Q.coeff a.2‖
        ≤ ∑ a ∈ Finset.antidiagonal k, ‖P.coeff a.1 * Q.coeff a.2‖ := norm_sum_le _ _
      _ = ∑ a ∈ Finset.antidiagonal k, ‖P.coeff a.1‖ * ‖Q.coeff a.2‖ := by
          refine Finset.sum_congr rfl (fun a _ => norm_mul _ _)
  calc ∑ k ∈ Finset.range M, ‖(P * Q).coeff k‖
      ≤ ∑ k ∈ Finset.range M, ∑ a ∈ Finset.antidiagonal k, ‖P.coeff a.1‖ * ‖Q.coeff a.2‖ :=
        Finset.sum_le_sum hstep
    _ ≤ ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, ‖P.coeff i‖ * ‖Q.coeff j‖ := by
        rw [← Finset.sum_product']
        have hbi : ∑ k ∈ Finset.range M, ∑ a ∈ Finset.antidiagonal k, ‖P.coeff a.1‖ * ‖Q.coeff a.2‖ =
            ∑ a ∈ (Finset.range M).biUnion Finset.antidiagonal, ‖P.coeff a.1‖ * ‖Q.coeff a.2‖ := by
          rw [Finset.sum_biUnion]
          intro k1 _ k2 _ hne
          simp only [Function.onFun, Finset.disjoint_left]
          intro a h1 h2
          have e1 := Finset.mem_antidiagonal.mp h1
          have e2 := Finset.mem_antidiagonal.mp h2
          exact hne (e1.symm.trans e2)
        rw [hbi]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro a ha
        rcases Finset.mem_biUnion.mp ha with ⟨k, hk, hka⟩
        have hkm : k < M := Finset.mem_range.mp hk
        have hsum := Finset.mem_antidiagonal.mp hka
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    _ = (∑ i ∈ Finset.range M, ‖P.coeff i‖) * (∑ j ∈ Finset.range M, ‖Q.coeff j‖) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)

lemma polyL1_prod_le {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) :
    polyL1 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, polyL1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyL1_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hnonneg : 0 ≤ polyL1 (f a) := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    exact (polyL1_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih hnonneg)

lemma polyL1_basisDivisor_le {x y : ℂ} (_hxy : x ≠ y) :
    polyL1 (Lagrange.basisDivisor x y) ≤ ‖x - y‖⁻¹ * (1 + ‖y‖) := by
  unfold Lagrange.basisDivisor
  have hdeg : (C (x - y)⁻¹ * (X - C y)).natDegree < 2 := by
    have h1 := Polynomial.natDegree_mul_le (p := C (x - y)⁻¹) (q := X - C y)
    have h2 : (C (x - y)⁻¹).natDegree = 0 := Polynomial.natDegree_C _
    have h3 : (X - C y).natDegree = 1 := Polynomial.natDegree_X_sub_C y
    omega
  rw [polyL1_eq_sum_range _ hdeg]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C,
             Nat.one_ne_zero, ↓reduceIte, zero_sub, sub_zero, norm_mul, norm_neg, norm_inv, norm_one]
  ring_nf
  rfl

lemma gridT_injective {r : ℕ} (hr : 1 ≤ r) :
    Function.Injective (fun k : Fin (r + 1) => (gridT r k : ℂ)) := by
  intro i j hij
  have hq : gridT r i = gridT r j := Rat.cast_injective (α := ℂ) hij
  unfold gridT at hq
  have hne : (2 * (r : ℚ)) ≠ 0 := by positivity
  have h1 : (i.1 : ℚ) / (2 * (r : ℚ)) = (j.1 : ℚ) / (2 * (r : ℚ)) := by linarith
  have h2 : (i.1 : ℚ) = (j.1 : ℚ) := (div_left_inj' hne).mp h1
  exact Fin.ext (by exact_mod_cast h2)

private lemma prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hprod_nn : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hih hprod_nn (le_trans hfa hga)

lemma lagrange_basis_coeff_le {r : ℕ} (hr : 1 ≤ r) (i : Fin (r + 1)) (m : ℕ) :
    ‖(Lagrange.basis Finset.univ (fun k : Fin (r + 1) => (gridT r k : ℂ)) i).coeff m‖ ≤
      (4 * (r : ℝ)) ^ r := by
  refine (coeff_norm_le_polyL1 _ m).trans ?_
  unfold Lagrange.basis
  refine (polyL1_prod_le _ _).trans ?_
  have hcard : (Finset.univ.erase i : Finset (Fin (r + 1))).card = r := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  have hbound : ∀ j ∈ Finset.univ.erase i,
      polyL1 (Lagrange.basisDivisor (gridT r i : ℂ) (gridT r j : ℂ)) ≤ 4 * (r : ℝ) := by
    intro j hj
    have hij : i ≠ j := Ne.symm (Finset.mem_erase.mp hj).1
    have hne : (gridT r i : ℂ) ≠ (gridT r j : ℂ) := fun h => hij (gridT_injective hr h)
    refine (polyL1_basisDivisor_le hne).trans ?_
    have hj_le : ‖(gridT r j : ℂ)‖ ≤ 1 := by
      have hb := gridT_bounds hr j
      have h1 : (0 : ℝ) ≤ (gridT r j : ℝ) := by
        have h12 : (1 / 2 : ℝ) ≤ (gridT r j : ℝ) := by simpa using (Rat.cast_le (K := ℝ)).mpr hb.1
        linarith
      have h2 : (gridT r j : ℝ) ≤ 1 := by simpa using (Rat.cast_le (K := ℝ)).mpr hb.2
      rw [show (gridT r j : ℂ) = ((gridT r j : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1]
      exact h2
    have hdiff_ge : (1 : ℝ) / (2 * (r : ℝ)) ≤ ‖(gridT r i : ℂ) - (gridT r j : ℂ)‖ := by
      have hreal : (gridT r i : ℂ) - (gridT r j : ℂ) = (((gridT r i : ℝ) - (gridT r j : ℝ) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hreal, Complex.norm_real, Real.norm_eq_abs]
      have hsub : (gridT r i : ℝ) - (gridT r j : ℝ) = ((i.1 : ℝ) - (j.1 : ℝ)) / (2 * (r : ℝ)) := by
        unfold gridT; push_cast; ring
      rw [hsub, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (r : ℝ))]
      have hne_nat : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
      have h1le : (1 : ℝ) ≤ |(i.1 : ℝ) - (j.1 : ℝ)| := by
        rcases Nat.lt_or_gt_of_ne hne_nat with hlt | hgt
        · have : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]; linarith
      exact div_le_div_of_nonneg_right h1le (by positivity)
    have hinv_le : ‖(gridT r i : ℂ) - (gridT r j : ℂ)‖⁻¹ ≤ 2 * (r : ℝ) := by
      have hpos : (0 : ℝ) < 1 / (2 * (r : ℝ)) := by positivity
      calc ‖(gridT r i : ℂ) - (gridT r j : ℂ)‖⁻¹
          ≤ (1 / (2 * (r : ℝ)))⁻¹ := inv_anti₀ hpos hdiff_ge
        _ = 2 * (r : ℝ) := by field_simp
    have hnonneg : 0 ≤ ‖(gridT r i : ℂ) - (gridT r j : ℂ)‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
    nlinarith
  have hL1_nn : ∀ P : ℂ[X], 0 ≤ polyL1 P := fun P =>
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  calc ∏ j ∈ Finset.univ.erase i, polyL1 (Lagrange.basisDivisor (gridT r i : ℂ) (gridT r j : ℂ))
      ≤ ∏ _j ∈ Finset.univ.erase i, (4 * (r : ℝ)) :=
        prod_le_prod_real _ _ _ (fun j _ => hL1_nn _) hbound
    _ = (4 * (r : ℝ)) ^ r := by rw [Finset.prod_const, hcard]

private lemma sq_sum_le_card_mul_sum_sq_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  simpa [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul] using h

theorem lagrange_coeff_sq_le {r : ℕ} (hr : 1 ≤ r) (P : ℂ[X]) (hdeg : P.natDegree ≤ r) (m : ℕ) :
    ‖P.coeff m‖ ^ 2 ≤
      (L_const r : ℝ) ^ 2 *
        ((r + 1 : ℝ)⁻¹ * ∑ k : Fin (r + 1), ‖P.eval (gridT r k : ℂ)‖ ^ 2) := by
  let v : Fin (r + 1) → ℂ := fun k => (gridT r k : ℂ)
  have hvinj : Set.InjOn v (Finset.univ : Finset (Fin (r + 1))) :=
    (gridT_injective hr).injOn
  have hPeq : P = Lagrange.interpolate Finset.univ v (fun k => P.eval (v k)) := by
    apply Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hvinj
    · have hlt : P.degree < ((r + 1 : ℕ) : WithBot ℕ) := by
        rcases eq_or_ne P 0 with rfl | hne
        · simp
        · rw [Polynomial.degree_eq_natDegree hne]
          exact_mod_cast Nat.lt_succ_of_le hdeg
      simpa using hlt
    · exact Lagrange.degree_interpolate_lt _ hvinj
    · intro k hk
      exact (Lagrange.eval_interpolate_at_node (fun j => P.eval (v j)) hvinj hk).symm
  have hcoeff : P.coeff m =
      ∑ k : Fin (r + 1), P.eval (v k) * (Lagrange.basis Finset.univ v k).coeff m := by
    conv_lhs => rw [hPeq]
    rw [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl (fun k _ => by simp)
  rw [hcoeff]
  have hnorm_le :
      ‖∑ k : Fin (r + 1), P.eval (v k) * (Lagrange.basis Finset.univ v k).coeff m‖ ≤
      (4 * (r : ℝ)) ^ r * ∑ k : Fin (r + 1), ‖P.eval (v k)‖ := by
    calc ‖∑ k : Fin (r + 1), P.eval (v k) * (Lagrange.basis Finset.univ v k).coeff m‖
        ≤ ∑ k : Fin (r + 1), ‖P.eval (v k) * (Lagrange.basis Finset.univ v k).coeff m‖ :=
          norm_sum_le _ _
      _ = ∑ k : Fin (r + 1), ‖P.eval (v k)‖ * ‖(Lagrange.basis Finset.univ v k).coeff m‖ := by
          refine Finset.sum_congr rfl (fun k _ => norm_mul _ _)
      _ ≤ ∑ k : Fin (r + 1), ‖P.eval (v k)‖ * (4 * (r : ℝ)) ^ r :=
          Finset.sum_le_sum (fun k _ =>
            mul_le_mul_of_nonneg_left (lagrange_basis_coeff_le hr k m) (norm_nonneg _))
      _ = (4 * (r : ℝ)) ^ r * ∑ k : Fin (r + 1), ‖P.eval (v k)‖ := by
          rw [← Finset.sum_mul, mul_comm]
  have hcs : (∑ k : Fin (r + 1), ‖P.eval (v k)‖) ^ 2 ≤
      (r + 1 : ℝ) * ∑ k : Fin (r + 1), ‖P.eval (v k)‖ ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq_real (Finset.univ : Finset (Fin (r + 1)))
      (fun k => ‖P.eval (v k)‖)
    simpa [Fintype.card_fin] using h
  have hsq : ‖∑ k : Fin (r + 1), P.eval (v k) * (Lagrange.basis Finset.univ v k).coeff m‖ ^ 2 ≤
      ((4 * (r : ℝ)) ^ r) ^ 2 * ((r + 1 : ℝ) * ∑ k : Fin (r + 1), ‖P.eval (v k)‖ ^ 2) := by
    have h1 : ‖∑ k : Fin (r + 1), P.eval (v k) * (Lagrange.basis Finset.univ v k).coeff m‖ ^ 2 ≤
        ((4 * (r : ℝ)) ^ r * ∑ k : Fin (r + 1), ‖P.eval (v k)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    rw [mul_pow] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hcs (by positivity))
  have hL : (L_const r : ℝ) = (r + 1 : ℝ) * (4 * (r : ℝ)) ^ r := by
    unfold L_const; push_cast; rfl
  rw [hL]
  have hr1 : (r + 1 : ℝ) ≠ 0 := by positivity
  calc ‖∑ k : Fin (r + 1), P.eval (v k) * (Lagrange.basis Finset.univ v k).coeff m‖ ^ 2
      ≤ ((4 * (r : ℝ)) ^ r) ^ 2 * ((r + 1 : ℝ) * ∑ k : Fin (r + 1), ‖P.eval (v k)‖ ^ 2) := hsq
    _ = ((r + 1 : ℝ) * (4 * (r : ℝ)) ^ r) ^ 2 *
          ((r + 1 : ℝ)⁻¹ * ∑ k : Fin (r + 1), ‖P.eval (v k)‖ ^ 2) := by
        field_simp [hr1]

end LagrangeBound

/-!
## Fourier Sums `T_{s, m}`, Lemma 2 (`lemma_extract`), and Lemma 3 (`lemma_gain`)
-/

section FourierSums

variable {q n : ℕ}

noncomputable def Tsum {V : Finset (Fin n → ZMod q)} (a : Finset (Fin n → ZMod q) → ℝ)
    (r : ℕ) {s m : ℕ} (hm : m ≤ r)
    (h : Fin s → V) (lam : Fin r → (Fin n → ZMod q)) : ℂ :=
  ∑ x : Fin m → V,
    (bTuple a (p_rat r : ℝ) r h x : ℂ) *
      ∏ j : Fin m, charG (lam ⟨j.1, lt_of_lt_of_le j.isLt hm⟩) (x j).1

/-- Exact 4th-root phase extraction identity:
    averaging `(∑_{I ⊇ H, |I|=s+m} b_I ∏_{u ∈ I\H} g_u(ζ, ω)) * ∏_{j<m} star(ζ_j)` over `ζ`
    produces `ε^m * T_{s, m}(h; ω)`. -/
lemma phase_extract_T [Fact q.Prime] {V : Finset (Fin n → ZMod q)}
    (a : Finset (Fin n → ZMod q) → ℝ) {r s m : ℕ} (hsm : s + m ≤ r)
    (h : Fin s → V) (hh : Function.Injective h)
    (ω : Fin r → (Fin n → ZMod q)) :
    (4 ^ r : ℂ)⁻¹ *
      ∑ ζ : Fin r → Fin 4,
        (∑ I ∈ V.powerset.filter (fun I => tupleSet h ⊆ I ∧ I.card = s + m),
          ((p_rat r : ℝ) ^ I.card * a I : ℂ) * ∏ v ∈ I \ tupleSet h, (gProfile r ζ ω v : ℂ)) *
          ∏ j : Fin m, star (zeta4 (ζ ⟨j.1, by omega⟩)) =
      (eps_rat r : ℂ) ^ m * Tsum (m := m) a r (by omega) h ω := by
  classical
  -- First, for any set S ⊆ V of size m, compute the ζ-average of (∏_{v ∈ S} gProfile v) * (∏_{j<m} star(ζ_j))
  have hsingle : ∀ (S : Finset (Fin n → ZMod q)), S ⊆ V → S.card = m →
      (4 ^ r : ℂ)⁻¹ *
        ∑ ζ : Fin r → Fin 4,
          (∏ v ∈ S, (gProfile r ζ ω v : ℂ)) * ∏ j : Fin m, star (zeta4 (ζ ⟨j.1, by omega⟩)) =
      (eps_rat r : ℂ) ^ m *
        ∑ x ∈ Finset.univ.filter (fun x : Fin m → V => Function.Injective x ∧ tupleSet x = S),
          ∏ j : Fin m, charG (ω ⟨j.1, by omega⟩) (x j).1 := by
    intro S hSV hSm
    let termC (ζ : Fin r → Fin 4) (v : Fin n → ZMod q) (ch : InitSlot r) : ℂ :=
      match ch with
      | none => 1
      | some (false, j) => (eps_rat r : ℂ) * zeta4 (ζ j) * charG (ω j) v
      | some (true, j) => (eps_rat r : ℂ) * star (zeta4 (ζ j)) * charG (-ω j) v
    have hg_sum : ∀ ζ v, (gProfile r ζ ω v : ℂ) = ∑ ch : InitSlot r, termC ζ v ch := fun ζ v =>
      gProfile_eq_sum_initSlot r ζ ω v
    have hprod_expand : ∀ ζ,
        ∏ v ∈ S, (gProfile r ζ ω v : ℂ) = ∑ φ : S → InitSlot r, ∏ v : S, termC ζ v.1 (φ v) := fun ζ => by
      simp_rw [hg_sum]
      rw [← Finset.prod_coe_sort S]
      exact Fintype.prod_sum (fun (v : S) (ch : InitSlot r) => termC ζ v.1 ch)
    simp_rw [hprod_expand, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    -- Compute the ζ-average for each φ : S → InitSlot r
    have hphi_avg : ∀ φ : S → InitSlot r,
        (4 ^ r : ℂ)⁻¹ *
          ∑ ζ : Fin r → Fin 4,
            (∏ v : S, termC ζ v.1 (φ v)) * ∏ j : Fin m, star (zeta4 (ζ ⟨j.1, by omega⟩)) =
        if ∀ j : Fin m, ∃! v : S, φ v = some (false, ⟨j.1, by omega⟩) then
          (eps_rat r : ℂ) ^ m *
            ∏ v : S,
              match φ v with
              | some (false, k) => charG (ω k) v.1
              | _ => 1
        else 0 := by
      intro φ
      let posCnt (k : Fin r) : ℕ := (Finset.univ.filter (fun v : S => φ v = some (false, k))).card
      let negCnt (k : Fin r) : ℕ := (Finset.univ.filter (fun v : S => φ v = some (true, k))).card
      let extraNeg (k : Fin r) : ℕ := if k.1 < m then 1 else 0
      let scalarPart : ℂ :=
        ∏ v : S,
          match φ v with
          | none => 1
          | some (false, k) => (eps_rat r : ℂ) * charG (ω k) v.1
          | some (true, k) => (eps_rat r : ℂ) * charG (-ω k) v.1
      have hfactor_ζ : ∀ ζ : Fin r → Fin 4,
          (∏ v : S, termC ζ v.1 (φ v)) * ∏ j : Fin m, star (zeta4 (ζ ⟨j.1, by omega⟩)) =
          scalarPart *
            ∏ k : Fin r, (zeta4 (ζ k)) ^ posCnt k * (star (zeta4 (ζ k))) ^ (negCnt k + extraNeg k) := by
        intro ζ
        have h1 : ∏ v : S, termC ζ v.1 (φ v) =
            scalarPart *
              ∏ k : Fin r, (zeta4 (ζ k)) ^ posCnt k * (star (zeta4 (ζ k))) ^ negCnt k := by
          have hsplit_v : ∀ v : S,
              termC ζ v.1 (φ v) =
              (match φ v with
                | none => 1
                | some (false, k) => (eps_rat r : ℂ) * charG (ω k) v.1
                | some (true, k) => (eps_rat r : ℂ) * charG (-ω k) v.1) *
              (∏ k : Fin r,
                (if φ v = some (false, k) then zeta4 (ζ k) else 1) *
                (if φ v = some (true, k) then star (zeta4 (ζ k)) else 1)) := by
            intro v
            cases hφ : φ v with
            | none => simp [termC]
            | some p =>
              rcases p with ⟨sgn, k0⟩
              cases sgn with
              | false =>
                have hp : ∏ k : Fin r, ((if some (false, k0) = some (false, k) then zeta4 (ζ k) else (1 : ℂ)) *
                    (if some (false, k0) = some (true, k) then star (zeta4 (ζ k)) else 1)) = zeta4 (ζ k0) := by
                  rw [Finset.prod_eq_single k0]
                  · simp
                  · intro k _ hkk0; simp [Ne.symm hkk0]
                  · intro hk0; exact absurd (Finset.mem_univ k0) hk0
                simp only [termC, hp]; ring
              | true =>
                have hp : ∏ k : Fin r, ((if some (true, k0) = some (false, k) then zeta4 (ζ k) else (1 : ℂ)) *
                    (if some (true, k0) = some (true, k) then star (zeta4 (ζ k)) else 1)) = star (zeta4 (ζ k0)) := by
                  rw [Finset.prod_eq_single k0]
                  · simp
                  · intro k _ hkk0; simp [Ne.symm hkk0]
                  · intro hk0; exact absurd (Finset.mem_univ k0) hk0
                simp only [termC, hp]; ring
          simp_rw [hsplit_v]
          rw [Finset.prod_mul_distrib]
          congr 1
          rw [Finset.prod_comm]
          refine Finset.prod_congr rfl (fun k _ => ?_)
          rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_ite,
              Finset.prod_const_one, Finset.prod_const_one, mul_one, mul_one,
              Finset.prod_const, Finset.prod_const]
        have h2 : ∏ j : Fin m, star (zeta4 (ζ ⟨j.1, by omega⟩)) =
            ∏ k : Fin r, (star (zeta4 (ζ k))) ^ extraNeg k := by
          have hsub : ∏ k : Fin r, (star (zeta4 (ζ k))) ^ extraNeg k =
              ∏ k ∈ Finset.univ.filter (fun k : Fin r => k.1 < m), star (zeta4 (ζ k)) := by
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin r => k.1 < m)]
            have h1' : ∏ k ∈ Finset.univ.filter (fun k : Fin r => k.1 < m), (star (zeta4 (ζ k))) ^ extraNeg k =
                ∏ k ∈ Finset.univ.filter (fun k : Fin r => k.1 < m), star (zeta4 (ζ k)) := by
              refine Finset.prod_congr rfl (fun k hk => ?_)
              have hlt := (Finset.mem_filter.mp hk).2
              simp [extraNeg, hlt]
            have h2' : ∏ k ∈ Finset.univ.filter (fun k : Fin r => ¬ k.1 < m), (star (zeta4 (ζ k))) ^ extraNeg k = 1 := by
              refine Finset.prod_eq_one (fun k hk => ?_)
              have hlt := (Finset.mem_filter.mp hk).2
              simp [extraNeg, hlt]
            rw [h1', h2', mul_one]
          rw [hsub]
          refine Finset.prod_bij (fun (j : Fin m) _ => (⟨j.1, by omega⟩ : Fin r)) ?_ ?_ ?_ ?_
          · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
          · intro j1 _ j2 _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
          · intro k hk
            have hlt := (Finset.mem_filter.mp hk).2
            exact ⟨⟨k.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
          · intro j _; rfl
        rw [h1, h2, mul_assoc, ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl (fun k _ => by rw [pow_add]; ring)
      simp_rw [hfactor_ζ, ← Finset.mul_sum]
      rw [mul_left_comm, (Fintype.prod_sum (fun (k : Fin r) (z : Fin 4) =>
        (zeta4 z) ^ posCnt k * (star (zeta4 z)) ^ (negCnt k + extraNeg k))).symm]
      have h4 : (4 ^ r : ℂ)⁻¹ = ∏ _k : Fin r, (4 : ℂ)⁻¹ := by simp
      rw [h4, ← Finset.prod_mul_distrib]
      simp_rw [avg_zeta4_pow]
      -- Key counting fact: ∑_{k : Fin r} (posCnt k + negCnt k) ≤ |S| = m
      have hsum_cnt : ∑ k : Fin r, (posCnt k + negCnt k) ≤ m := by
        have hsum_eq : ∑ k : Fin r, (posCnt k + negCnt k) =
            (Finset.univ.filter (fun v : S => (φ v).isSome)).card := by
          have hpart : Finset.univ.filter (fun v : S => (φ v).isSome) =
              Finset.univ.biUnion (fun k : Fin r =>
                Finset.univ.filter (fun v : S => φ v = some (false, k)) ∪
                Finset.univ.filter (fun v : S => φ v = some (true, k))) := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_union]
            cases hφ : φ v with
            | none => simp
            | some p =>
              rcases p with ⟨sgn, k⟩
              cases sgn
              · simp only [Option.isSome_some, true_iff]; exact ⟨k, Or.inl rfl⟩
              · simp only [Option.isSome_some, true_iff]; exact ⟨k, Or.inr rfl⟩
          rw [hpart, Finset.card_biUnion]
          · refine Finset.sum_congr rfl (fun k _ => ?_)
            rw [Finset.card_union_of_disjoint]
            rw [Finset.disjoint_left]
            intro v h1 h2
            have e1 := (Finset.mem_filter.mp h1).2
            have e2 := (Finset.mem_filter.mp h2).2
            rw [e1] at e2; cases e2
          · intro k1 _ k2 _ hne
            simp only [Function.onFun, Finset.disjoint_left]
            intro v h1 h2
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            rcases h1 with e1 | e1 <;> rcases h2 with e2 | e2 <;>
              (rw [e1] at e2; cases e2; try exact hne rfl)
        rw [hsum_eq]
        calc (Finset.univ.filter (fun v : S => (φ v).isSome)).card
            ≤ (Finset.univ : Finset S).card := Finset.card_filter_le _ _
          _ = m := by rw [Finset.card_univ, Fintype.card_coe, hSm]
      by_cases hall : ∀ k : Fin r, (posCnt k + 3 * (negCnt k + extraNeg k)) % 4 = 0
      · -- Every k < m has posCnt k + negCnt k ≥ 1 (otherwise (0 + 3*1)%4 = 3 ≠ 0)!
        have hge1 : ∀ j : Fin m, 1 ≤ posCnt ⟨j.1, by omega⟩ + negCnt ⟨j.1, by omega⟩ := by
          intro j
          by_contra h0
          have hz : posCnt ⟨j.1, by omega⟩ = 0 ∧ negCnt ⟨j.1, by omega⟩ = 0 := by omega
          have hmod := hall ⟨j.1, by omega⟩
          simp [hz.1, hz.2, extraNeg, j.isLt] at hmod
        -- Since ∑_{k < m} (posCnt k + negCnt k) ≥ m and total sum ≤ m,
        -- every k < m has posCnt k + negCnt k = 1, and every k ≥ m has posCnt k + negCnt k = 0!
        let emb : Fin m → Fin r := fun j => ⟨j.1, by omega⟩
        have hemb : Function.Injective emb := fun j1 j2 h =>
          Fin.ext (by simpa [emb] using congrArg Fin.val h)
        have hcard_lt : (Finset.univ.filter (fun k : Fin r => k.1 < m)).card = m := by
          have heq : Finset.univ.filter (fun k : Fin r => k.1 < m) = Finset.univ.image emb := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
            constructor
            · intro hlt; exact ⟨⟨k.1, hlt⟩, Fin.ext rfl⟩
            · rintro ⟨j, rfl⟩; exact j.isLt
          rw [heq, Finset.card_image_of_injective _ hemb, Finset.card_univ, Fintype.card_fin]
        have hsum_lt_m : ∑ k ∈ Finset.univ.filter (fun k : Fin r => k.1 < m), (posCnt k + negCnt k) ≥ m := by
          calc m = ∑ _k ∈ Finset.univ.filter (fun k : Fin r => k.1 < m), 1 := by simp [hcard_lt]
            _ ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin r => k.1 < m), (posCnt k + negCnt k) :=
                Finset.sum_le_sum (fun k hk => hge1 ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
        have hsplit_sum := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin r))
          (fun k : Fin r => k.1 < m) (fun k => posCnt k + negCnt k)
        have hsum_eq_m : ∑ k ∈ Finset.univ.filter (fun k : Fin r => k.1 < m), (posCnt k + negCnt k) = m := by omega
        have hrest_zero : ∑ k ∈ Finset.univ.filter (fun k : Fin r => ¬ k.1 < m), (posCnt k + negCnt k) = 0 := by omega
        have heq1 : ∀ j : Fin m, posCnt ⟨j.1, by omega⟩ + negCnt ⟨j.1, by omega⟩ = 1 := by
          intro j
          by_contra hne1
          have hge2 : 2 ≤ posCnt ⟨j.1, by omega⟩ + negCnt ⟨j.1, by omega⟩ := by
            have := hge1 j; omega
          have hmem : (⟨j.1, by omega⟩ : Fin r) ∈ Finset.univ.filter (fun k : Fin r => k.1 < m) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
          have hlt := Finset.add_sum_erase (Finset.univ.filter (fun k : Fin r => k.1 < m))
            (fun k => posCnt k + negCnt k) hmem
          have herase_ge : m - 1 ≤ ∑ k ∈ (Finset.univ.filter (fun k : Fin r => k.1 < m)).erase ⟨j.1, by omega⟩,
              (posCnt k + negCnt k) := by
            have hcard_e : ((Finset.univ.filter (fun k : Fin r => k.1 < m)).erase ⟨j.1, by omega⟩).card = m - 1 := by
              rw [Finset.card_erase_of_mem hmem, hcard_lt]
            calc m - 1 = ∑ _k ∈ (Finset.univ.filter (fun k : Fin r => k.1 < m)).erase ⟨j.1, by omega⟩, 1 := by
                  simp [hcard_e]
              _ ≤ _ := Finset.sum_le_sum (fun k hk =>
                  hge1 ⟨k.1, (Finset.mem_filter.mp (Finset.mem_of_mem_erase hk)).2⟩)
          omega
        -- Moreover for each j < m, since posCnt + negCnt = 1 and (posCnt + 3*(negCnt + 1)) % 4 = 0,
        -- we MUST have posCnt = 1 and negCnt = 0!
        have hpos1 : ∀ j : Fin m, posCnt ⟨j.1, by omega⟩ = 1 ∧ negCnt ⟨j.1, by omega⟩ = 0 := by
          intro j
          have h1 := heq1 j
          have hmod := hall ⟨j.1, by omega⟩
          simp only [extraNeg, j.isLt, ↓reduceIte] at hmod
          omega
        have hbij : ∀ j : Fin m, ∃! v : S, φ v = some (false, ⟨j.1, by omega⟩) := by
          intro j
          have hc : (Finset.univ.filter (fun v : S => φ v = some (false, ⟨j.1, by omega⟩))).card = 1 :=
            (hpos1 j).1
          rcases Finset.card_eq_one.mp hc with ⟨v, hv⟩
          refine ⟨v, ?_, ?_⟩
          · have hvmem : v ∈ Finset.univ.filter (fun v : S => φ v = some (false, ⟨j.1, by omega⟩)) := by
              rw [hv]; exact Finset.mem_singleton_self v
            exact (Finset.mem_filter.mp hvmem).2
          · intro w hw
            have hwmem : w ∈ Finset.univ.filter (fun v : S => φ v = some (false, ⟨j.1, by omega⟩)) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩
            rw [hv] at hwmem
            exact Finset.mem_singleton.mp hwmem
        -- Therefore every v : S has φ v = some (false, k) for some k < m!
        have hall_pos : ∀ v : S, ∃ j : Fin m, φ v = some (false, ⟨j.1, by omega⟩) := by
          have htot_pos : ∑ j : Fin m, (Finset.univ.filter (fun v : S => φ v = some (false, ⟨j.1, by omega⟩))).card = m := by
            calc ∑ j : Fin m, (Finset.univ.filter (fun v : S => φ v = some (false, ⟨j.1, by omega⟩))).card
                = ∑ j : Fin m, posCnt ⟨j.1, by omega⟩ := rfl
              _ = ∑ _j : Fin m, 1 := Finset.sum_congr rfl (fun j _ => (hpos1 j).1)
              _ = m := by simp
          have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m)) : Set (Fin m))
              (fun j => Finset.univ.filter (fun v : S => φ v = some (false, ⟨j.1, by omega⟩))) := by
            intro j1 _ j2 _ hne
            simp only [Function.onFun, Finset.disjoint_left]
            intro v h1 h2
            have e1 := (Finset.mem_filter.mp h1).2
            have e2 := (Finset.mem_filter.mp h2).2
            rw [e1] at e2
            injection e2 with h3
            injection h3 with _ h4
            exact hne (Fin.ext (by simpa using congrArg Fin.val h4))
          have hbi_card : (Finset.univ.biUnion
              (fun j : Fin m => Finset.univ.filter (fun v : S => φ v = some (false, ⟨j.1, by omega⟩)))).card = m := by
            rw [Finset.card_biUnion hdisj, htot_pos]
          have hbi_eq : Finset.univ.biUnion
              (fun j : Fin m => Finset.univ.filter (fun v : S => φ v = some (false, ⟨j.1, by omega⟩))) = Finset.univ := by
            apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
            rw [hbi_card, Finset.card_univ, Fintype.card_coe, hSm]
          intro v
          have hv : v ∈ Finset.univ.biUnion
              (fun j : Fin m => Finset.univ.filter (fun v : S => φ v = some (false, ⟨j.1, by omega⟩))) := by
            rw [hbi_eq]; exact Finset.mem_univ v
          rcases Finset.mem_biUnion.mp hv with ⟨j, _, hj⟩
          exact ⟨j, (Finset.mem_filter.mp hj).2⟩
        simp only [hall, ↓reduceIte, Finset.prod_const_one, mul_one]
        split_ifs with h
        · unfold scalarPart
          have hrew : ∀ v : S,
              (match φ v with
                | none => (1 : ℂ)
                | some (false, k) => (eps_rat r : ℂ) * charG (ω k) v.1
                | some (true, k) => (eps_rat r : ℂ) * charG (-ω k) v.1) =
              (eps_rat r : ℂ) *
                (match φ v with
                  | some (false, k) => charG (ω k) v.1
                  | _ => 1) := by
            intro v
            rcases hall_pos v with ⟨j, hj⟩
            simp [hj]
          simp_rw [hrew, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hSm]
        · exact absurd hbij h
      · -- Some k violates the mod 4 condition -> product is 0, AND hbij must be false!
        have hprod0 : ∏ k : Fin r, (if (posCnt k + 3 * (negCnt k + extraNeg k)) % 4 = 0 then (1 : ℂ) else 0) = 0 := by
          push Not at hall
          rcases hall with ⟨k, hk⟩
          exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
        rw [hprod0, mul_zero]
        have hnotbij : ¬ (∀ j : Fin m, ∃! v : S, φ v = some (false, ⟨j.1, by omega⟩)) := by
          intro hbij
          apply hall
          have hpos_m : ∀ j : Fin m, posCnt ⟨j.1, by omega⟩ = 1 := by
            intro j
            rcases hbij j with ⟨v, hv, huniq⟩
            have hset : Finset.univ.filter (fun w : S => φ w = some (false, ⟨j.1, by omega⟩)) = {v} := by
              ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              exact ⟨huniq w, fun h => h ▸ hv⟩
            unfold posCnt; rw [hset, Finset.card_singleton]
          have hsum_pos : ∑ k ∈ Finset.univ.filter (fun k : Fin r => k.1 < m), posCnt k = m := by
            let emb : Fin m → Fin r := fun j => ⟨j.1, by omega⟩
            have hemb : Set.InjOn emb ↑(Finset.univ : Finset (Fin m)) := fun j1 _ j2 _ h =>
              Fin.ext (by simpa [emb] using congrArg Fin.val h)
            have heq : Finset.univ.filter (fun k : Fin r => k.1 < m) = Finset.univ.image emb := by
              ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
              constructor
              · intro hlt; exact ⟨⟨k.1, hlt⟩, Fin.ext rfl⟩
              · rintro ⟨j, rfl⟩; exact j.isLt
            rw [heq, Finset.sum_image hemb]
            calc ∑ j : Fin m, posCnt (emb j)
                = ∑ _j : Fin m, 1 := Finset.sum_congr rfl (fun j _ => hpos_m j)
              _ = m := by simp
          have hsplit_sum := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin r))
            (fun k : Fin r => k.1 < m) (fun k => posCnt k + negCnt k)
          have hneg_lt : ∑ k ∈ Finset.univ.filter (fun k : Fin r => k.1 < m), negCnt k = 0 := by
            have hadd : ∑ k ∈ Finset.univ.filter (fun k : Fin r => k.1 < m), (posCnt k + negCnt k) =
                m + ∑ k ∈ Finset.univ.filter (fun k : Fin r => k.1 < m), negCnt k := by
              rw [Finset.sum_add_distrib, hsum_pos]
            omega
          have hrest_zero : ∑ k ∈ Finset.univ.filter (fun k : Fin r => ¬ k.1 < m), (posCnt k + negCnt k) = 0 := by
            have hadd : ∑ k ∈ Finset.univ.filter (fun k : Fin r => k.1 < m), (posCnt k + negCnt k) =
                m + ∑ k ∈ Finset.univ.filter (fun k : Fin r => k.1 < m), negCnt k := by
              rw [Finset.sum_add_distrib, hsum_pos]
            omega
          intro k
          by_cases hkm : k.1 < m
          · have hpk : posCnt k = 1 := hpos_m ⟨k.1, hkm⟩
            have hnk : negCnt k = 0 := by
              have hle := Finset.single_le_sum (s := Finset.univ.filter (fun k : Fin r => k.1 < m))
                (f := negCnt) (fun _ _ => Nat.zero_le _)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkm⟩)
              omega
            simp [hpk, hnk, extraNeg, hkm]
          · have hboth : posCnt k + negCnt k = 0 := by
              have hle := Finset.single_le_sum (s := Finset.univ.filter (fun k : Fin r => ¬ k.1 < m))
                (f := fun k => posCnt k + negCnt k) (fun _ _ => Nat.zero_le _)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkm⟩)
              omega
            have hpk : posCnt k = 0 := by omega
            have hnk : negCnt k = 0 := by omega
            simp [hpk, hnk, extraNeg, hkm]
        simp [hnotbij]
    simp_rw [hphi_avg]
    rw [← Finset.sum_filter, Finset.mul_sum]
    -- Biject the surviving φ's with injective tuples x : Fin m → V having tupleSet x = S!
    let invX (x : Fin m → V) (hx : tupleSet x = S) (v : S) : Fin m :=
      Classical.choose (show ∃ j : Fin m, (x j).1 = v.1 from by
        have hmem : v.1 ∈ tupleSet x := by rw [hx]; exact v.2
        rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
        exact ⟨j, hj⟩)
    have hinvX_spec : ∀ (x : Fin m → V) (hx : tupleSet x = S) (v : S),
        (x (invX x hx v)).1 = v.1 := fun x hx v =>
      Classical.choose_spec (show ∃ j : Fin m, (x j).1 = v.1 from by
        have hmem : v.1 ∈ tupleSet x := by rw [hx]; exact v.2
        rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
        exact ⟨j, hj⟩)
    have hinvX_apply : ∀ (x : Fin m → V) (hxinj : Function.Injective x) (hx : tupleSet x = S)
        (j : Fin m) (hjS : (x j).1 ∈ S), invX x hx ⟨(x j).1, hjS⟩ = j := fun x hxinj hx j hjS =>
      hxinj (Subtype.ext (hinvX_spec x hx ⟨(x j).1, hjS⟩))
    refine (Finset.sum_bij (fun (x : Fin m → V) hx =>
      fun (v : S) => some (false, (⟨(invX x (Finset.mem_filter.mp hx).2.2 v).1, by omega⟩ : Fin r))) ?_ ?_ ?_ ?_).symm
    · intro x hx
      have hxinj : Function.Injective x := (Finset.mem_filter.mp hx).2.1
      have hximg : tupleSet x = S := (Finset.mem_filter.mp hx).2.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
      have hxjS : (x j).1 ∈ S := by
        rw [← hximg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
      refine ⟨⟨(x j).1, hxjS⟩, ?_, ?_⟩
      · have hjeq := hinvX_apply x hxinj hximg j hxjS
        simp only [hjeq]
      · intro w hw
        injection hw with hw1
        injection hw1 with _ hw2
        have hval : (invX x hximg w).1 = j.1 := by simpa using congrArg Fin.val hw2
        have hjeq : invX x hximg w = j := Fin.ext hval
        have hspec := hinvX_spec x hximg w
        rw [hjeq] at hspec
        exact Subtype.ext hspec.symm
    · intro x1 hx1 x2 hx2 heq
      have hx1inj := (Finset.mem_filter.mp hx1).2.1
      have hx1img := (Finset.mem_filter.mp hx1).2.2
      have hx2img := (Finset.mem_filter.mp hx2).2.2
      funext j
      have hxjS : (x1 j).1 ∈ S := by rw [← hx1img]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
      have hv := congrFun heq ⟨(x1 j).1, hxjS⟩
      injection hv with hv1
      injection hv1 with _ hv2
      have hval : (invX x1 hx1img ⟨(x1 j).1, hxjS⟩).1 = (invX x2 hx2img ⟨(x1 j).1, hxjS⟩).1 := by
        simpa using congrArg Fin.val hv2
      have hj1 := hinvX_apply x1 hx1inj hx1img j hxjS
      rw [hj1] at hval
      have hj2 : invX x2 hx2img ⟨(x1 j).1, hxjS⟩ = j := Fin.ext hval.symm
      have hspec2 := hinvX_spec x2 hx2img ⟨(x1 j).1, hxjS⟩
      rw [hj2] at hspec2
      exact Subtype.ext hspec2.symm
    · intro φ hφ
      have hbij := (Finset.mem_filter.mp hφ).2
      let x : Fin m → V := fun j =>
        let v := Classical.choose (hbij j)
        ⟨v.1, hSV v.2⟩
      have hx_spec : ∀ j : Fin m, φ (Classical.choose (hbij j)) = some (false, ⟨j.1, by omega⟩) :=
        fun j => (Classical.choose_spec (hbij j)).1
      have hxinj : Function.Injective x := by
        intro j1 j2 hjeq
        have hv : Classical.choose (hbij j1) = Classical.choose (hbij j2) :=
          Subtype.ext (by simpa [x] using congrArg Subtype.val hjeq)
        have h1 := hx_spec j1
        rw [hv, hx_spec j2] at h1
        injection h1 with h2
        injection h2 with _ h3
        exact Fin.ext (by simpa using (congrArg Fin.val h3).symm)
      have hximg : tupleSet x = S := by
        apply Finset.eq_of_subset_of_card_le
        · intro v hv
          rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
          exact (Classical.choose (hbij j)).2
        · rw [tupleSet_card_of_inj hxinj, hSm]
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxinj, hximg⟩, ?_⟩
      funext v
      have hv_eq : Classical.choose (hbij (invX x hximg v)) = v :=
        Subtype.ext (hinvX_spec x hximg v)
      have h1 := hx_spec (invX x hximg v)
      rw [hv_eq] at h1
      exact h1.symm
    · intro x hx
      have hxinj := (Finset.mem_filter.mp hx).2.1
      have hximg := (Finset.mem_filter.mp hx).2.2
      congr 1
      refine Finset.prod_bij (fun (j : Fin m) _ =>
        (⟨(x j).1, by rw [← hximg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩ : S)) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_univ _
      · intro j1 _ j2 _ heq
        exact hxinj (Subtype.ext (by simpa using congrArg Subtype.val heq))
      · intro v _
        have hmem : v.1 ∈ tupleSet x := by rw [hximg]; exact v.2
        rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
        exact ⟨j, Finset.mem_univ _, Subtype.ext hj⟩
      · intro j _
        have hjeq := hinvX_apply x hxinj hximg j (by rw [← hximg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j))
        simp only [hjeq]
  -- Now sum hsingle over I ⊇ tupleSet h with |I| = s + m!
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hstep :
      ∑ I ∈ V.powerset.filter (fun I => tupleSet h ⊆ I ∧ I.card = s + m),
        (4 ^ r : ℂ)⁻¹ *
          ∑ ζ : Fin r → Fin 4,
            ((p_rat r : ℝ) ^ I.card * a I : ℂ) *
              (∏ v ∈ I \ tupleSet h, (gProfile r ζ ω v : ℂ)) *
              ∏ j : Fin m, star (zeta4 (ζ ⟨j.1, by omega⟩)) =
      (eps_rat r : ℂ) ^ m *
        ∑ I ∈ V.powerset.filter (fun I => tupleSet h ⊆ I ∧ I.card = s + m),
          ((p_rat r : ℝ) ^ (s + m) * a I : ℂ) *
            ∑ x ∈ Finset.univ.filter (fun x : Fin m → V => Function.Injective x ∧ tupleSet x = I \ tupleSet h),
              ∏ j : Fin m, charG (ω ⟨j.1, by omega⟩) (x j).1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun I hI => ?_)
    have hIV : I ⊆ V := Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1
    have hHI : tupleSet h ⊆ I := (Finset.mem_filter.mp hI).2.1
    have hIcard : I.card = s + m := (Finset.mem_filter.mp hI).2.2
    have hScard : (I \ tupleSet h).card = m := by
      rw [Finset.card_sdiff_of_subset hHI, hIcard, tupleSet_card_of_inj hh]; omega
    have hSV : I \ tupleSet h ⊆ V := Finset.sdiff_subset.trans hIV
    have hpull :
        (4 ^ r : ℂ)⁻¹ *
          ∑ ζ : Fin r → Fin 4,
            ((p_rat r : ℝ) ^ I.card * a I : ℂ) *
              (∏ v ∈ I \ tupleSet h, (gProfile r ζ ω v : ℂ)) *
              ∏ j : Fin m, star (zeta4 (ζ ⟨j.1, by omega⟩)) =
        ((p_rat r : ℝ) ^ (s + m) * a I : ℂ) *
          ((4 ^ r : ℂ)⁻¹ *
            ∑ ζ : Fin r → Fin 4,
              (∏ v ∈ I \ tupleSet h, (gProfile r ζ ω v : ℂ)) *
                ∏ j : Fin m, star (zeta4 (ζ ⟨j.1, by omega⟩))) := by
      rw [hIcard, mul_left_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun ζ _ => by ring)
    rw [hpull, hsingle (I \ tupleSet h) hSV hScard]
    ring
  rw [hstep]
  congr 1
  unfold Tsum bTuple
  -- Partition {x : Fin m → V | Function.Injective (Fin.append h x)} by I = tupleSet h ∪ tupleSet x
  have hpart :
      ∑ I ∈ V.powerset.filter (fun I => tupleSet h ⊆ I ∧ I.card = s + m),
        ((p_rat r : ℝ) ^ (s + m) * a I : ℂ) *
          ∑ x ∈ Finset.univ.filter (fun x : Fin m → V => Function.Injective x ∧ tupleSet x = I \ tupleSet h),
            ∏ j : Fin m, charG (ω ⟨j.1, by omega⟩) (x j).1 =
      ∑ x ∈ Finset.univ.filter (fun x : Fin m → V => Function.Injective (Fin.append h x)),
        ((p_rat r : ℝ) ^ (s + m) * a (tupleSet h ∪ tupleSet x) : ℂ) *
          ∏ j : Fin m, charG (ω ⟨j.1, by omega⟩) (x j).1 := by
    have hrew : ∀ I ∈ V.powerset.filter (fun I => tupleSet h ⊆ I ∧ I.card = s + m),
        ((p_rat r : ℝ) ^ (s + m) * a I : ℂ) *
          ∑ x ∈ Finset.univ.filter (fun x : Fin m → V => Function.Injective x ∧ tupleSet x = I \ tupleSet h),
            ∏ j : Fin m, charG (ω ⟨j.1, by omega⟩) (x j).1 =
        ∑ x ∈ Finset.univ.filter (fun x : Fin m → V => Function.Injective x ∧ tupleSet x = I \ tupleSet h),
          ((p_rat r : ℝ) ^ (s + m) * a (tupleSet h ∪ tupleSet x) : ℂ) *
            ∏ j : Fin m, charG (ω ⟨j.1, by omega⟩) (x j).1 := by
      intro I hI
      have hHI : tupleSet h ⊆ I := (Finset.mem_filter.mp hI).2.1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      have hximg : tupleSet x = I \ tupleSet h := (Finset.mem_filter.mp hx).2.2
      rw [hximg, Finset.union_sdiff_of_subset hHI]
    rw [Finset.sum_congr rfl hrew, ← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset, Finset.mem_univ,
                 true_and, injective_append_iff]
      constructor
      · rintro ⟨I, ⟨_, hHI, _⟩, hxinj, hximg⟩
        refine ⟨hh, hxinj, ?_⟩
        rw [hximg]
        exact disjoint_sdiff_self_right
      · rintro ⟨_, hxinj, hdisj⟩
        refine ⟨tupleSet h ∪ tupleSet x, ⟨Finset.union_subset (tupleSet_subset h) (tupleSet_subset x),
          Finset.subset_union_left, ?_⟩, hxinj, ?_⟩
        · rw [Finset.card_union_of_disjoint hdisj, tupleSet_card_of_inj hh, tupleSet_card_of_inj hxinj]
        · exact (Finset.union_sdiff_cancel_left hdisj).symm
    · intro I1 hI1 I2 hI2 hne
      have hH1 : tupleSet h ⊆ I1 := (Finset.mem_filter.mp hI1).2.1
      have hH2 : tupleSet h ⊆ I2 := (Finset.mem_filter.mp hI2).2.1
      simp only [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      have e1 : tupleSet x = I1 \ tupleSet h := (Finset.mem_filter.mp hx1).2.2
      have e2 : tupleSet x = I2 \ tupleSet h := (Finset.mem_filter.mp hx2).2.2
      apply hne
      rw [← Finset.union_sdiff_of_subset hH1, ← Finset.union_sdiff_of_subset hH2, ← e1, ← e2]
  rw [hpart, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hax : Function.Injective (Fin.append h x)
  · simp [hsm, hax]
  · simp [hax]

set_option maxHeartbeats 800000 in
/-- **Lemma 2 (`lem:extract`)**: Unconditional recovery of `𝔼_ω ∑_h ‖T_{s, m}(h; ω)‖^2 ≤ D * p^s * Q`
    from the unmasked quadratic energy `Q`. -/
theorem lemma_extract [Fact q.Prime] {V : Finset (Fin n → ZMod q)}
    (a : Finset (Fin n → ZMod q) → ℝ) {r s m : ℕ} (hr : 1 ≤ r) (hsm : s + m ≤ r) :
    let idx := V.powerset.filter (fun I => I.card ≤ r)
    let Q := expectAll r (fun t ζ ω =>
      ∑ I ∈ idx, ∑ J ∈ idx, a I * a J * ∏ v ∈ I ∪ J, uProfile r t ζ ω v)
    ∑ ω : Fin r → (Fin n → ZMod q),
      (domLaw r (Fin n → ZMod q) ω : ℝ) *
        ∑ h : Fin s → V, ‖Tsum (m := m) a r (by omega) h ω‖ ^ 2 ≤
      (D_const r : ℝ) * (p_rat r : ℝ) ^ s * Q := by
  intro idx Q
  have hp_pos : (0 : ℝ) < p_rat r := by exact_mod_cast p_rat_pos hr
  have hp_ne : (p_rat r : ℝ) ≠ 0 := ne_of_gt hp_pos
  -- Step 1: Pointwise bound for each ω and each injective h : Fin s → V
  have hpoint : ∀ (ω : Fin r → (Fin n → ZMod q)) (h : Fin s → V),
      Function.Injective h →
      ‖Tsum (m := m) a r (by omega) h ω‖ ^ 2 ≤
        ((8 * (r : ℝ)) ^ (2 * r)) * (L_const r : ℝ) ^ 2 *
          ((r + 1 : ℝ)⁻¹ * (4 ^ r : ℝ)⁻¹ *
            ∑ tIdx : Fin (r + 1), ∑ ζ : Fin r → Fin 4,
              (∑ I ∈ idx.filter (fun I => tupleSet h ⊆ I),
                ((p_rat r : ℝ) ^ I.card * a I) * ∏ v ∈ I \ tupleSet h, fProfile r tIdx ζ ω v) ^ 2) := by
    intro ω h hh
    -- Define the complex polynomial P_ζ(X) = ∑_{k=0}^{r-s} c_k(ζ) X^k
    let cPoly (ζ : Fin r → Fin 4) (k : ℕ) : ℂ :=
      ∑ I ∈ V.powerset.filter (fun I => tupleSet h ⊆ I ∧ I.card = s + k),
        ((p_rat r : ℝ) ^ I.card * a I : ℂ) * ∏ v ∈ I \ tupleSet h, (gProfile r ζ ω v : ℂ)
    let P (ζ : Fin r → Fin 4) : ℂ[X] :=
      ∑ k ∈ Finset.range (r + 1 - s), Polynomial.C (cPoly ζ k) * Polynomial.X ^ k
    have hP_deg : ∀ ζ, (P ζ).natDegree ≤ r := fun ζ => by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le r, fun k hk => ?_⟩
      have hklt : k < r + 1 - s := Finset.mem_range.mp hk
      calc (Polynomial.C (cPoly ζ k) * Polynomial.X ^ k).natDegree
          ≤ (Polynomial.C (cPoly ζ k)).natDegree + (Polynomial.X ^ k).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 0 + k := by simp [Polynomial.natDegree_C]
        _ ≤ r := by omega
    have hP_coeff_m : ∀ ζ, (P ζ).coeff m = cPoly ζ m := fun ζ => by
      unfold P
      rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single m]
      · simp
      · intro k _ hkm; simp [Ne.symm hkm]
      · intro hm_not; exfalso; exact hm_not (Finset.mem_range.mpr (by omega))
    have hP_eval : ∀ ζ (tIdx : Fin (r + 1)),
        (P ζ).eval (gridT r tIdx : ℂ) =
        ((∑ I ∈ idx.filter (fun I => tupleSet h ⊆ I),
          ((p_rat r : ℝ) ^ I.card * a I) * ∏ v ∈ I \ tupleSet h, fProfile r tIdx ζ ω v : ℝ) : ℂ) := by
      intro ζ tIdx
      unfold P
      rw [Polynomial.eval_finsetSum]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      -- Partition idx.filter (tupleSet h ⊆ ·) by k = I.card - s
      have hpart : idx.filter (fun I => tupleSet h ⊆ I) =
          (Finset.range (r + 1 - s)).biUnion (fun k => V.powerset.filter (fun I => tupleSet h ⊆ I ∧ I.card = s + k)) := by
        ext I
        simp only [idx, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range]
        constructor
        · intro ⟨⟨hIV, hIr⟩, hHI⟩
          have hle : s ≤ I.card := (tupleSet_card_of_inj hh) ▸ Finset.card_le_card hHI
          exact ⟨I.card - s, by omega, hIV, hHI, by omega⟩
        · rintro ⟨k, hk, hIV, hHI, hcard⟩
          exact ⟨⟨hIV, by omega⟩, hHI⟩
      rw [hpart, Finset.sum_biUnion]
      · push_cast
        refine Finset.sum_congr rfl (fun k _ => ?_)
        unfold cPoly
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun I hI => ?_)
        have hHI : tupleSet h ⊆ I := (Finset.mem_filter.mp hI).2.1
        have hIcard : I.card = s + k := (Finset.mem_filter.mp hI).2.2
        have hdiff : (I \ tupleSet h).card = k := by
          rw [Finset.card_sdiff_of_subset hHI, hIcard, tupleSet_card_of_inj hh]; omega
        unfold fProfile
        push_cast
        rw [Finset.prod_mul_distrib, Finset.prod_const, hdiff]
        ring
      · intro k1 _ k2 _ hne
        simp only [Function.onFun, Finset.disjoint_left]
        intro I h1 h2
        have e1 := (Finset.mem_filter.mp h1).2.2
        have e2 := (Finset.mem_filter.mp h2).2.2
        exact hne (by omega)
    -- Apply phase extraction + Cauchy-Schwarz over ζ + Lagrange over tIdx!
    have hextr := phase_extract_T a hsm h hh ω
    have heps_norm : ‖(eps_rat r : ℂ) ^ m‖ = ((8 * (r : ℝ)) ^ m)⁻¹ := by
      unfold eps_rat
      push_cast
      rw [norm_pow, one_div, norm_inv]
      have hpos : (0 : ℝ) < 8 * (r : ℝ) := by positivity
      have hnorm : ‖(8 * (r : ℂ))‖ = 8 * (r : ℝ) := by
        have : (8 * (r : ℂ)) = (((8 * (r : ℝ) : ℝ) : ℂ)) := by push_cast; rfl
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
      rw [hnorm, inv_pow]
    have hnorm_T :
        ((8 * (r : ℝ)) ^ m)⁻¹ * ‖Tsum (m := m) a r (by omega) h ω‖ ≤
        (4 ^ r : ℝ)⁻¹ * ∑ ζ : Fin r → Fin 4, ‖(P ζ).coeff m‖ := by
      rw [← heps_norm, ← norm_mul, ← hextr]
      have h4pos : (0 : ℝ) < 4 ^ r := by positivity
      have hnorm4 : ‖(4 ^ r : ℂ)⁻¹‖ = (4 ^ r : ℝ)⁻¹ := by
        rw [norm_inv, norm_pow]
        simp
      rw [norm_mul, hnorm4]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ‖∑ ζ : Fin r → Fin 4, cPoly ζ m * ∏ j : Fin m, star (zeta4 (ζ ⟨j.1, by omega⟩))‖
          ≤ ∑ ζ : Fin r → Fin 4, ‖cPoly ζ m * ∏ j : Fin m, star (zeta4 (ζ ⟨j.1, by omega⟩))‖ :=
            norm_sum_le _ _
        _ = ∑ ζ : Fin r → Fin 4, ‖(P ζ).coeff m‖ := by
            refine Finset.sum_congr rfl (fun ζ _ => ?_)
            rw [hP_coeff_m ζ, norm_mul, norm_prod]
            have hp1 : ∏ j : Fin m, ‖star (zeta4 (ζ ⟨j.1, by omega⟩))‖ = 1 := by
              refine Finset.prod_eq_one (fun j _ => by rw [norm_star, norm_zeta4])
            rw [hp1, mul_one]
    have hcs_ζ : ((4 ^ r : ℝ)⁻¹ * ∑ ζ : Fin r → Fin 4, ‖(P ζ).coeff m‖) ^ 2 ≤
        (4 ^ r : ℝ)⁻¹ * ∑ ζ : Fin r → Fin 4, ‖(P ζ).coeff m‖ ^ 2 := by
      have hcs := sq_sum_le_card_mul_sum_sq_real (Finset.univ : Finset (Fin r → Fin 4))
        (fun ζ => ‖(P ζ).coeff m‖)
      have hcard : ((Finset.univ : Finset (Fin r → Fin 4)).card : ℝ) = (4 ^ r : ℝ) := by
        simp [Fintype.card_pi, Fintype.card_fin]
      rw [hcard] at hcs
      rw [mul_pow]
      have h4ne : (4 ^ r : ℝ) ≠ 0 := by positivity
      calc ((4 ^ r : ℝ)⁻¹) ^ 2 * (∑ ζ : Fin r → Fin 4, ‖(P ζ).coeff m‖) ^ 2
          ≤ ((4 ^ r : ℝ)⁻¹) ^ 2 * ((4 ^ r : ℝ) * ∑ ζ : Fin r → Fin 4, ‖(P ζ).coeff m‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = (4 ^ r : ℝ)⁻¹ * ∑ ζ : Fin r → Fin 4, ‖(P ζ).coeff m‖ ^ 2 := by
            field_simp [h4ne]
    have hsq_T : (((8 * (r : ℝ)) ^ m)⁻¹) ^ 2 * ‖Tsum (m := m) a r (by omega) h ω‖ ^ 2 ≤
        (L_const r : ℝ) ^ 2 *
          ((r + 1 : ℝ)⁻¹ * (4 ^ r : ℝ)⁻¹ *
            ∑ tIdx : Fin (r + 1), ∑ ζ : Fin r → Fin 4,
              (∑ I ∈ idx.filter (fun I => tupleSet h ⊆ I),
                ((p_rat r : ℝ) ^ I.card * a I) * ∏ v ∈ I \ tupleSet h, fProfile r tIdx ζ ω v) ^ 2) := by
      have h1 : (((8 * (r : ℝ)) ^ m)⁻¹ * ‖Tsum (m := m) a r (by omega) h ω‖) ^ 2 ≤
          ((4 ^ r : ℝ)⁻¹ * ∑ ζ : Fin r → Fin 4, ‖(P ζ).coeff m‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hnorm_T 2
      rw [mul_pow] at h1
      refine h1.trans (hcs_ζ.trans ?_)
      have hlag : ∀ ζ, ‖(P ζ).coeff m‖ ^ 2 ≤
          (L_const r : ℝ) ^ 2 *
            ((r + 1 : ℝ)⁻¹ * ∑ tIdx : Fin (r + 1),
              (∑ I ∈ idx.filter (fun I => tupleSet h ⊆ I),
                ((p_rat r : ℝ) ^ I.card * a I) * ∏ v ∈ I \ tupleSet h, fProfile r tIdx ζ ω v) ^ 2) := by
        intro ζ
        have hl := lagrange_coeff_sq_le hr (P ζ) (hP_deg ζ) m
        refine hl.trans_eq ?_
        congr 2
        refine Finset.sum_congr rfl (fun tIdx _ => ?_)
        rw [hP_eval ζ tIdx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      calc (4 ^ r : ℝ)⁻¹ * ∑ ζ : Fin r → Fin 4, ‖(P ζ).coeff m‖ ^ 2
          ≤ (4 ^ r : ℝ)⁻¹ * ∑ ζ : Fin r → Fin 4,
              (L_const r : ℝ) ^ 2 *
                ((r + 1 : ℝ)⁻¹ * ∑ tIdx : Fin (r + 1),
                  (∑ I ∈ idx.filter (fun I => tupleSet h ⊆ I),
                    ((p_rat r : ℝ) ^ I.card * a I) * ∏ v ∈ I \ tupleSet h, fProfile r tIdx ζ ω v) ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun ζ _ => hlag ζ)) (by positivity)
        _ = (L_const r : ℝ) ^ 2 *
              ((r + 1 : ℝ)⁻¹ * (4 ^ r : ℝ)⁻¹ *
                ∑ tIdx : Fin (r + 1), ∑ ζ : Fin r → Fin 4,
                  (∑ I ∈ idx.filter (fun I => tupleSet h ⊆ I),
                    ((p_rat r : ℝ) ^ I.card * a I) * ∏ v ∈ I \ tupleSet h, fProfile r tIdx ζ ω v) ^ 2) := by
            simp_rw [← Finset.mul_sum]
            rw [Finset.sum_comm]
            ring
    have h8pos : (0 : ℝ) < (8 * (r : ℝ)) ^ (2 * m) := by positivity
    have hmul8 : ‖Tsum (m := m) a r (by omega) h ω‖ ^ 2 =
        (8 * (r : ℝ)) ^ (2 * m) * ((((8 * (r : ℝ)) ^ m)⁻¹) ^ 2 * ‖Tsum (m := m) a r (by omega) h ω‖ ^ 2) := by
      have hne : (8 * (r : ℝ)) ^ m ≠ 0 := by positivity
      rw [show (8 * (r : ℝ)) ^ (2 * m) = ((8 * (r : ℝ)) ^ m) ^ 2 by rw [← pow_mul]; congr 1; ring]
      field_simp [hne]
    rw [hmul8]
    have hpow_le : (8 * (r : ℝ)) ^ (2 * m) ≤ (8 * (r : ℝ)) ^ (2 * r) := by
      have h1le : (1 : ℝ) ≤ 8 * (r : ℝ) := by
        have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        linarith
      exact pow_le_pow_right₀ h1le (by omega)
    calc (8 * (r : ℝ)) ^ (2 * m) * ((((8 * (r : ℝ)) ^ m)⁻¹) ^ 2 * ‖Tsum (m := m) a r (by omega) h ω‖ ^ 2)
        ≤ (8 * (r : ℝ)) ^ (2 * r) *
            ((L_const r : ℝ) ^ 2 *
              ((r + 1 : ℝ)⁻¹ * (4 ^ r : ℝ)⁻¹ *
                ∑ tIdx : Fin (r + 1), ∑ ζ : Fin r → Fin 4,
                  (∑ I ∈ idx.filter (fun I => tupleSet h ⊆ I),
                    ((p_rat r : ℝ) ^ I.card * a I) * ∏ v ∈ I \ tupleSet h, fProfile r tIdx ζ ω v) ^ 2)) :=
          mul_le_mul hpow_le hsq_T (by positivity) (by positivity)
      _ = _ := by ring
  -- Step 2: Non-injective h gives Tsum = 0; sum over h and apply Gram overlap bound (4p)^s Q!
  have hsum_h : ∀ ω : Fin r → (Fin n → ZMod q),
      ∑ h : Fin s → V, ‖Tsum (m := m) a r (by omega) h ω‖ ^ 2 ≤
      (s.factorial : ℝ) * (8 * (r : ℝ)) ^ (2 * r) * (L_const r : ℝ) ^ 2 *
        ((r + 1 : ℝ)⁻¹ * (4 ^ r : ℝ)⁻¹ *
          ∑ tIdx : Fin (r + 1), ∑ ζ : Fin r → Fin 4,
            ∑ H ∈ V.powerset.filter (fun H => H.card = s),
              (∑ I ∈ idx.filter (fun I => H ⊆ I),
                ((p_rat r : ℝ) ^ I.card * a I) * ∏ v ∈ I \ H, fProfile r tIdx ζ ω v) ^ 2) := by
    intro ω
    have hzero_noninj : ∀ h : Fin s → V, ¬ Function.Injective h → ‖Tsum (m := m) a r (by omega) h ω‖ ^ 2 = 0 := by
      intro h hni
      have hT0 : Tsum (m := m) a r (by omega) h ω = 0 := by
        unfold Tsum bTuple
        refine Finset.sum_eq_zero (fun x _ => ?_)
        have hax : ¬ Function.Injective (Fin.append h x) := fun h1 =>
          hni ((injective_append_iff h x).mp h1).1
        simp [hax]
      rw [hT0, norm_zero, zero_pow (by norm_num)]
    calc ∑ h : Fin s → V, ‖Tsum (m := m) a r (by omega) h ω‖ ^ 2
        ≤ ∑ h : Fin s → V,
            if Function.Injective h then
              ((8 * (r : ℝ)) ^ (2 * r)) * (L_const r : ℝ) ^ 2 *
                ((r + 1 : ℝ)⁻¹ * (4 ^ r : ℝ)⁻¹ *
                  ∑ tIdx : Fin (r + 1), ∑ ζ : Fin r → Fin 4,
                    (∑ I ∈ idx.filter (fun I => tupleSet h ⊆ I),
                      ((p_rat r : ℝ) ^ I.card * a I) * ∏ v ∈ I \ tupleSet h, fProfile r tIdx ζ ω v) ^ 2)
            else 0 := by
          refine Finset.sum_le_sum (fun h _ => ?_)
          by_cases hh : Function.Injective h
          · simp only [hh, ↓reduceIte]; exact hpoint ω h hh
          · simp only [hh, ↓reduceIte]; rw [hzero_noninj h hh]
      _ = (s.factorial : ℝ) * ∑ H ∈ V.powerset.filter (fun H => H.card = s),
            ((8 * (r : ℝ)) ^ (2 * r)) * (L_const r : ℝ) ^ 2 *
              ((r + 1 : ℝ)⁻¹ * (4 ^ r : ℝ)⁻¹ *
                ∑ tIdx : Fin (r + 1), ∑ ζ : Fin r → Fin 4,
                  (∑ I ∈ idx.filter (fun I => H ⊆ I),
                    ((p_rat r : ℝ) ^ I.card * a I) * ∏ v ∈ I \ H, fProfile r tIdx ζ ω v) ^ 2) :=
          sum_injective_tuples_eq_factorial_mul V s (fun H =>
            ((8 * (r : ℝ)) ^ (2 * r)) * (L_const r : ℝ) ^ 2 *
              ((r + 1 : ℝ)⁻¹ * (4 ^ r : ℝ)⁻¹ *
                ∑ tIdx : Fin (r + 1), ∑ ζ : Fin r → Fin 4,
                  (∑ I ∈ idx.filter (fun I => H ⊆ I),
                    ((p_rat r : ℝ) ^ I.card * a I) * ∏ v ∈ I \ H, fProfile r tIdx ζ ω v) ^ 2))
      _ = _ := by
          simp_rw [← Finset.mul_sum]
          have hsw :
              ∑ H ∈ V.powerset.filter (fun H => H.card = s), ∑ tIdx : Fin (r + 1), ∑ ζ : Fin r → Fin 4,
                (∑ I ∈ idx.filter (fun I => H ⊆ I),
                  ((p_rat r : ℝ) ^ I.card * a I) * ∏ v ∈ I \ H, fProfile r tIdx ζ ω v) ^ 2 =
              ∑ tIdx : Fin (r + 1), ∑ ζ : Fin r → Fin 4, ∑ H ∈ V.powerset.filter (fun H => H.card = s),
                (∑ I ∈ idx.filter (fun I => H ⊆ I),
                  ((p_rat r : ℝ) ^ I.card * a I) * ∏ v ∈ I \ H, fProfile r tIdx ζ ω v) ^ 2 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun tIdx _ => Finset.sum_comm)
          rw [hsw]
          ring
  -- Step 3: Average over ω using domLaw and compare with Q via gram_overlap_identity!
  have hgram_slice : ∀ tIdx ζ ω,
      ∑ H ∈ V.powerset.filter (fun H => H.card = s),
        (∑ I ∈ idx.filter (fun I => H ⊆ I),
          ((p_rat r : ℝ) ^ I.card * a I) * ∏ v ∈ I \ H, fProfile r tIdx ζ ω v) ^ 2 ≤
      (4 * (p_rat r : ℝ)) ^ s *
        ∑ I ∈ idx, ∑ J ∈ idx, a I * a J * ∏ v ∈ I ∪ J, uProfile r tIdx ζ ω v := by
    intro tIdx ζ ω
    have hf_ne : ∀ v ∈ V, fProfile r tIdx ζ ω v ≠ 0 := fun v _ => by
      have := (fProfile_bounds hr tIdx ζ ω v).1; linarith
    have hgram := gram_overlap_identity V r hp_ne (fProfile r tIdx ζ ω) hf_ne a
    dsimp only at hgram
    unfold uProfile
    rw [hgram]
    have hsub : V.powerset.filter (fun H => H.card = s) ⊆ idx := by
      intro H hH
      simp only [idx, Finset.mem_filter, Finset.mem_powerset] at hH ⊢
      exact ⟨hH.1, by omega⟩
    have hnonneg_H : ∀ H ∈ idx,
        0 ≤ ((p_rat r : ℝ) ^ H.card)⁻¹ *
          (∏ h ∈ H, (fProfile r tIdx ζ ω h * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω h))) *
          (∑ I ∈ idx.filter (fun I => H ⊆ I),
            ((p_rat r : ℝ) ^ I.card * a I) * ∏ v ∈ I \ H, fProfile r tIdx ζ ω v) ^ 2 := by
      intro H _
      have hprod_pos : 0 ≤ ∏ h ∈ H, (fProfile r tIdx ζ ω h * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω h)) :=
        Finset.prod_nonneg (fun h _ => by linarith [(fProfile_mul_one_sub_bounds hr tIdx ζ ω h).1])
      positivity
    have hge_sub := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun H hH _ => hnonneg_H H hH)
    have hterm_le : ∀ H ∈ V.powerset.filter (fun H => H.card = s),
        (∑ I ∈ idx.filter (fun I => H ⊆ I),
          ((p_rat r : ℝ) ^ I.card * a I) * ∏ v ∈ I \ H, fProfile r tIdx ζ ω v) ^ 2 ≤
        (4 * (p_rat r : ℝ)) ^ s *
          (((p_rat r : ℝ) ^ H.card)⁻¹ *
            (∏ h ∈ H, (fProfile r tIdx ζ ω h * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω h))) *
            (∑ I ∈ idx.filter (fun I => H ⊆ I),
              ((p_rat r : ℝ) ^ I.card * a I) * ∏ v ∈ I \ H, fProfile r tIdx ζ ω v) ^ 2) := by
      intro H hH
      have hHs : H.card = s := (Finset.mem_filter.mp hH).2
      have hprod_ge : (1 / 4 : ℝ) ^ s ≤
          ∏ h ∈ H, (fProfile r tIdx ζ ω h * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω h)) := by
        calc (1 / 4 : ℝ) ^ s = ∏ _h ∈ H, (1 / 4 : ℝ) := by rw [Finset.prod_const, hHs]
          _ ≤ _ := prod_le_prod_real _ _ _ (fun _ _ => by norm_num)
              (fun h _ => (fProfile_mul_one_sub_bounds hr tIdx ζ ω h).1)
      have h1le : (1 : ℝ) ≤ (4 * (p_rat r : ℝ)) ^ s * (((p_rat r : ℝ) ^ H.card)⁻¹ *
          ∏ h ∈ H, (fProfile r tIdx ζ ω h * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω h))) := by
        rw [hHs]
        have heq1 : (4 * (p_rat r : ℝ)) ^ s * (((p_rat r : ℝ) ^ s)⁻¹ * (1 / 4 : ℝ) ^ s) = 1 := by
          rw [mul_pow]
          have hps : (p_rat r : ℝ) ^ s ≠ 0 := pow_ne_zero s hp_ne
          have h4 : (4 : ℝ) ^ s * (1 / 4 : ℝ) ^ s = 1 := by rw [← mul_pow]; norm_num
          calc (4 : ℝ) ^ s * (p_rat r : ℝ) ^ s * (((p_rat r : ℝ) ^ s)⁻¹ * (1 / 4 : ℝ) ^ s)
              = ((4 : ℝ) ^ s * (1 / 4 : ℝ) ^ s) * ((p_rat r : ℝ) ^ s * ((p_rat r : ℝ) ^ s)⁻¹) := by ring
            _ = 1 * 1 := by rw [h4, mul_inv_cancel₀ hps]
            _ = 1 := mul_one 1
        calc (1 : ℝ) = (4 * (p_rat r : ℝ)) ^ s * (((p_rat r : ℝ) ^ s)⁻¹ * (1 / 4 : ℝ) ^ s) := heq1.symm
          _ ≤ _ := by gcongr
      have hsq_nn : 0 ≤ (∑ I ∈ idx.filter (fun I => H ⊆ I),
          ((p_rat r : ℝ) ^ I.card * a I) * ∏ v ∈ I \ H, fProfile r tIdx ζ ω v) ^ 2 := sq_nonneg _
      nlinarith
    calc ∑ H ∈ V.powerset.filter (fun H => H.card = s),
            (∑ I ∈ idx.filter (fun I => H ⊆ I),
              ((p_rat r : ℝ) ^ I.card * a I) * ∏ v ∈ I \ H, fProfile r tIdx ζ ω v) ^ 2
        ≤ (4 * (p_rat r : ℝ)) ^ s *
            ∑ H ∈ V.powerset.filter (fun H => H.card = s),
              ((p_rat r : ℝ) ^ H.card)⁻¹ *
                (∏ h ∈ H, (fProfile r tIdx ζ ω h * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω h))) *
                (∑ I ∈ idx.filter (fun I => H ⊆ I),
                  ((p_rat r : ℝ) ^ I.card * a I) * ∏ v ∈ I \ H, fProfile r tIdx ζ ω v) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm_le
      _ ≤ _ := mul_le_mul_of_nonneg_left hge_sub (by positivity)
  have hQ_nonneg : 0 ≤ Q := by
    refine expectAll_nonneg r _ (fun tIdx ζ ω => ?_)
    have hf_ne : ∀ v ∈ V, fProfile r tIdx ζ ω v ≠ 0 := fun v _ => by
      have := (fProfile_bounds hr tIdx ζ ω v).1; linarith
    unfold uProfile
    rw [gram_overlap_identity V r hp_ne (fProfile r tIdx ζ ω) hf_ne a]
    refine Finset.sum_nonneg (fun H _ => ?_)
    have hprod_pos : 0 ≤ ∏ h ∈ H, (fProfile r tIdx ζ ω h * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω h)) :=
      Finset.prod_nonneg (fun h _ => by linarith [(fProfile_mul_one_sub_bounds hr tIdx ζ ω h).1])
    positivity
  calc ∑ ω : Fin r → (Fin n → ZMod q),
          (domLaw r (Fin n → ZMod q) ω : ℝ) *
            ∑ h : Fin s → V, ‖Tsum (m := m) a r (by omega) h ω‖ ^ 2
      ≤ ∑ ω : Fin r → (Fin n → ZMod q),
          (domLaw r (Fin n → ZMod q) ω : ℝ) *
            ((s.factorial : ℝ) * (8 * (r : ℝ)) ^ (2 * r) * (L_const r : ℝ) ^ 2 *
              ((r + 1 : ℝ)⁻¹ * (4 ^ r : ℝ)⁻¹ *
                ∑ tIdx : Fin (r + 1), ∑ ζ : Fin r → Fin 4,
                  (4 * (p_rat r : ℝ)) ^ s *
                    ∑ I ∈ idx, ∑ J ∈ idx, a I * a J * ∏ v ∈ I ∪ J, uProfile r tIdx ζ ω v)) := by
        refine Finset.sum_le_sum (fun ω _ => ?_)
        have hd : (0 : ℝ) ≤ domLaw r (Fin n → ZMod q) ω := by exact_mod_cast domLaw_nonneg r ω
        refine mul_le_mul_of_nonneg_left ((hsum_h ω).trans ?_) hd
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_le_sum (fun tIdx _ => Finset.sum_le_sum (fun ζ _ => hgram_slice tIdx ζ ω))
    _ = ((s.factorial : ℝ) * 4 ^ s * (L_const r : ℝ) ^ 2 * (8 * (r : ℝ)) ^ (2 * r)) *
          (p_rat r : ℝ) ^ s * Q := by
        unfold Q expectAll
        let Fsum (tIdx : Fin (r + 1)) (ζ : Fin r → Fin 4) (ω : Fin r → (Fin n → ZMod q)) : ℝ :=
          ∑ I ∈ idx, ∑ J ∈ idx, a I * a J * ∏ v ∈ I ∪ J, uProfile r tIdx ζ ω v
        change ∑ ω : Fin r → (Fin n → ZMod q),
            (domLaw r (Fin n → ZMod q) ω : ℝ) *
              ((s.factorial : ℝ) * (8 * (r : ℝ)) ^ (2 * r) * (L_const r : ℝ) ^ 2 *
                ((r + 1 : ℝ)⁻¹ * (4 ^ r : ℝ)⁻¹ *
                  ∑ tIdx : Fin (r + 1), ∑ ζ : Fin r → Fin 4,
                    (4 * (p_rat r : ℝ)) ^ s * Fsum tIdx ζ ω)) =
          ((s.factorial : ℝ) * 4 ^ s * (L_const r : ℝ) ^ 2 * (8 * (r : ℝ)) ^ (2 * r)) *
            (p_rat r : ℝ) ^ s *
            (((r + 1 : ℝ)⁻¹ * (4 ^ r : ℝ)⁻¹) *
              ∑ tIdx : Fin (r + 1), ∑ ζ : Fin r → Fin 4, ∑ ω : Fin r → (Fin n → ZMod q),
                (domLaw r (Fin n → ZMod q) ω : ℝ) * Fsum tIdx ζ ω)
        let Kconst : ℝ :=
          ((s.factorial : ℝ) * 4 ^ s * (L_const r : ℝ) ^ 2 * (8 * (r : ℝ)) ^ (2 * r)) *
            (p_rat r : ℝ) ^ s * ((r + 1 : ℝ)⁻¹ * (4 ^ r : ℝ)⁻¹)
        have h1 : ∀ ω,
            (domLaw r (Fin n → ZMod q) ω : ℝ) *
              ((s.factorial : ℝ) * (8 * (r : ℝ)) ^ (2 * r) * (L_const r : ℝ) ^ 2 *
                ((r + 1 : ℝ)⁻¹ * (4 ^ r : ℝ)⁻¹ *
                  ∑ tIdx : Fin (r + 1), ∑ ζ : Fin r → Fin 4,
                    (4 * (p_rat r : ℝ)) ^ s * Fsum tIdx ζ ω)) =
            Kconst *
              ∑ tIdx : Fin (r + 1), ∑ ζ : Fin r → Fin 4,
                (domLaw r (Fin n → ZMod q) ω : ℝ) * Fsum tIdx ζ ω := by
          intro ω
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun tIdx _ => ?_)
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun ζ _ => ?_)
          unfold Kconst
          rw [mul_pow]
          ring
        calc ∑ ω : Fin r → (Fin n → ZMod q),
                (domLaw r (Fin n → ZMod q) ω : ℝ) *
                  ((s.factorial : ℝ) * (8 * (r : ℝ)) ^ (2 * r) * (L_const r : ℝ) ^ 2 *
                    ((r + 1 : ℝ)⁻¹ * (4 ^ r : ℝ)⁻¹ *
                      ∑ tIdx : Fin (r + 1), ∑ ζ : Fin r → Fin 4,
                        (4 * (p_rat r : ℝ)) ^ s * Fsum tIdx ζ ω))
            = ∑ ω : Fin r → (Fin n → ZMod q),
                Kconst * ∑ tIdx : Fin (r + 1), ∑ ζ : Fin r → Fin 4,
                  (domLaw r (Fin n → ZMod q) ω : ℝ) * Fsum tIdx ζ ω :=
                Finset.sum_congr rfl (fun ω _ => h1 ω)
          _ = Kconst * ∑ ω : Fin r → (Fin n → ZMod q),
                ∑ tIdx : Fin (r + 1), ∑ ζ : Fin r → Fin 4,
                  (domLaw r (Fin n → ZMod q) ω : ℝ) * Fsum tIdx ζ ω := (Finset.mul_sum _ _ _).symm
          _ = Kconst * ∑ tIdx : Fin (r + 1), ∑ ω : Fin r → (Fin n → ZMod q),
                ∑ ζ : Fin r → Fin 4,
                  (domLaw r (Fin n → ZMod q) ω : ℝ) * Fsum tIdx ζ ω := by rw [Finset.sum_comm]
          _ = Kconst * ∑ tIdx : Fin (r + 1), ∑ ζ : Fin r → Fin 4,
                ∑ ω : Fin r → (Fin n → ZMod q),
                  (domLaw r (Fin n → ZMod q) ω : ℝ) * Fsum tIdx ζ ω := by
                congr 1; exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
          _ = _ := by unfold Kconst; ring
    _ ≤ (D_const r : ℝ) * (p_rat r : ℝ) ^ s * Q := by
        have hD : (s.factorial : ℝ) * 4 ^ s * (L_const r : ℝ) ^ 2 * (8 * (r : ℝ)) ^ (2 * r) ≤
            (D_const r : ℝ) := by
          unfold D_const
          push_cast
          have hfac : (s.factorial : ℝ) ≤ (r.factorial : ℝ) := by
            exact_mod_cast Nat.factorial_le (by omega : s ≤ r)
          have h4 : (4 : ℝ) ^ s ≤ (4 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) (by omega)
          gcongr
        have hpQ : 0 ≤ (p_rat r : ℝ) ^ s * Q := mul_nonneg (by positivity) hQ_nonneg
        nlinarith

/-- Corollary of Lemma 2 + Lemma 1 (`domLaw_expect_le`): replacing `ω` by any allowed kernel
    `evalKernel spec ω η` multiplies the bound by at most `2 * A_const r`. -/
theorem lemma_extract_kernel [Fact q.Prime] {V : Finset (Fin n → ZMod q)}
    (a : Finset (Fin n → ZMod q) → ℝ) {r s m : ℕ} (hr : 1 ≤ r) (hsm : s + m ≤ r)
    (spec : KernelSpec r) :
    let idx := V.powerset.filter (fun I => I.card ≤ r)
    let Q := expectAll r (fun t ζ ω =>
      ∑ I ∈ idx, ∑ J ∈ idx, a I * a J * ∏ v ∈ I ∪ J, uProfile r t ζ ω v)
    ∑ ω : Fin r → (Fin n → ZMod q),
      (domLaw r (Fin n → ZMod q) ω : ℝ) *
        ((Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℝ)⁻¹ *
          ∑ η : Fin (2 * r) → (Fin n → ZMod q),
            ∑ h : Fin s → V, ‖Tsum (m := m) a r (by omega) h (evalKernel spec ω η)‖ ^ 2) ≤
      2 * (A_const r : ℝ) * (D_const r : ℝ) * (p_rat r : ℝ) ^ s * Q := by
  intro idx Q
  have hdom := domLaw_expect_le (G := Fin n → ZMod q) hr spec
    (fun ω => ∑ h : Fin s → V, ‖Tsum (m := m) a r (by omega) h ω‖ ^ 2)
    (fun ω => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hextr := lemma_extract (V := V) a hr hsm
  dsimp only at hextr
  calc ∑ ω : Fin r → (Fin n → ZMod q),
          (domLaw r (Fin n → ZMod q) ω : ℝ) *
            ((Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℝ)⁻¹ *
              ∑ η : Fin (2 * r) → (Fin n → ZMod q),
                ∑ h : Fin s → V, ‖Tsum (m := m) a r (by omega) h (evalKernel spec ω η)‖ ^ 2)
      ≤ 2 * (A_const r : ℝ) *
          ∑ ω : Fin r → (Fin n → ZMod q),
            (domLaw r (Fin n → ZMod q) ω : ℝ) *
              ∑ h : Fin s → V, ‖Tsum (m := m) a r (by omega) h ω‖ ^ 2 := hdom
    _ ≤ 2 * (A_const r : ℝ) * ((D_const r : ℝ) * (p_rat r : ℝ) ^ s * Q) :=
        mul_le_mul_of_nonneg_left hextr (by positivity)
    _ = 2 * (A_const r : ℝ) * (D_const r : ℝ) * (p_rat r : ℝ) ^ s * Q := by ring

/-!
## Lemma 3 (`lem:gain`): Single-Slot Parseval Gain Saving a Factor of `p`
-/

/-- Helper: restrict and reorder a `ColSpec r` along an injection `φ : Fin (m - 1) ↪ Fin r`
    mapping the remaining `m - 1` slots to positions `0 .. m - 2` (and zeroing slots `≥ m - 1`). -/
def remapOpt {r m : ℕ} (j0 : Fin (m + 1)) (hm : m + 1 ≤ r) (o : Option (Fin r)) : Option (Fin r) :=
  match o with
  | none => none
  | some idx =>
    if hlt : idx.1 < m + 1 then
      let j : Fin (m + 1) := ⟨idx.1, hlt⟩
      if hne : j = j0 then none
      else
        if hgt : j0.1 < j.1 then some ⟨j.1 - 1, by omega⟩
        else some ⟨j.1, by omega⟩
    else none

def remapCol {r m : ℕ} (j0 : Fin (m + 1)) (hm : m + 1 ≤ r) (c : ColSpec r) : ColSpec r :=
  (remapOpt j0 hm c.1, remapOpt j0 hm c.2.1, remapOpt j0 hm c.2.2)

lemma remapOpt_eq_some_iff {r m : ℕ} (j0 : Fin (m + 1)) (hm : m + 1 ≤ r)
    (o : Option (Fin r)) (k : Fin m) :
    remapOpt j0 hm o = some ⟨k.1, by omega⟩ ↔
      o = some ⟨(j0.succAbove k).1, lt_of_lt_of_le (j0.succAbove k).isLt hm⟩ := by
  have hsucc_val : (j0.succAbove k).1 = if k.1 < j0.1 then k.1 else k.1 + 1 := by
    by_cases hkj : k.1 < j0.1
    · simp only [hkj, ↓reduceIte]
      have hlt : k.castSucc < j0 := hkj
      rw [Fin.succAbove_of_castSucc_lt j0 k hlt]; rfl
    · simp only [hkj, ↓reduceIte]
      have hle : j0 ≤ k.castSucc := by show j0.1 ≤ k.1; omega
      rw [Fin.succAbove_of_le_castSucc j0 k hle]; rfl
  unfold remapOpt
  cases o with
  | none => simp
  | some idx =>
    dsimp only
    by_cases hlt : idx.1 < m + 1
    · simp only [hlt, ↓reduceDIte]
      by_cases hne : (⟨idx.1, hlt⟩ : Fin (m + 1)) = j0
      · simp only [hne, ↓reduceDIte, reduceCtorEq, false_iff, Option.some.injEq]
        intro heq
        have hv : idx.1 = (j0.succAbove k).1 := congrArg Fin.val heq
        have hj0 : idx.1 = j0.1 := congrArg Fin.val hne
        rw [hsucc_val] at hv
        split_ifs at hv <;> omega
      · have hne_v : idx.1 ≠ j0.1 := fun h => hne (Fin.ext h)
        simp only [hne, ↓reduceDIte]
        by_cases hgt : j0.1 < idx.1
        · simp only [hgt, ↓reduceDIte, Option.some.injEq]
          constructor
          · intro h1
            have hk : idx.1 - 1 = k.1 := congrArg Fin.val h1
            apply Fin.ext
            show idx.1 = (j0.succAbove k).1
            rw [hsucc_val]
            split_ifs <;> omega
          · intro h1
            have hv : idx.1 = (j0.succAbove k).1 := congrArg Fin.val h1
            rw [hsucc_val] at hv
            apply Fin.ext
            show idx.1 - 1 = k.1
            split_ifs at hv <;> omega
        · simp only [hgt, ↓reduceDIte, Option.some.injEq]
          constructor
          · intro h1
            have hk : idx.1 = k.1 := congrArg Fin.val h1
            apply Fin.ext
            show idx.1 = (j0.succAbove k).1
            rw [hsucc_val]
            split_ifs <;> omega
          · intro h1
            have hv : idx.1 = (j0.succAbove k).1 := congrArg Fin.val h1
            rw [hsucc_val] at hv
            apply Fin.ext
            show idx.1 = k.1
            split_ifs at hv <;> omega
    · simp only [hlt, ↓reduceDIte, reduceCtorEq, false_iff, Option.some.injEq]
      intro heq
      have hval : idx.1 = (j0.succAbove k).1 := congrArg Fin.val heq
      have := (j0.succAbove k).isLt
      omega

lemma colCoeff_remapCol {r m : ℕ} (j0 : Fin (m + 1)) (hm : m + 1 ≤ r)
    (c : ColSpec r) (k : Fin m) :
    colCoeff (remapCol j0 hm c) ⟨k.1, by omega⟩ =
      colCoeff c ⟨(j0.succAbove k).1, lt_of_lt_of_le (j0.succAbove k).isLt hm⟩ := by
  unfold colCoeff remapCol
  simp only [remapOpt_eq_some_iff]

set_option maxHeartbeats 800000 in
/-- **Lemma 3 (`lem:gain`)**: When column `e0` of `spec` is supported among the first `m + 1` slots
    solely at slot `j0 : Fin (m + 1)` with nonzero coefficient `(colCoeff (spec.2 e0) j0 : ZMod q) ≠ 0`,
    Parseval orthogonality in `η e0` adds one fixed coordinate and saves a full factor of `p_rat r`! -/
theorem lemma_gain [Fact q.Prime] {V : Finset (Fin n → ZMod q)}
    (a : Finset (Fin n → ZMod q) → ℝ) {r s m : ℕ} (hr : 1 ≤ r) (hsm : s + (m + 1) ≤ r)
    (spec : KernelSpec r) (e0 : Fin (2 * r)) (j0 : Fin (m + 1))
    (hcoeff_ne : (colCoeff (spec.2 e0) ⟨j0.1, by omega⟩ : ZMod q) ≠ 0)
    (hother_zero : ∀ j : Fin (m + 1), j ≠ j0 → colCoeff (spec.2 e0) ⟨j.1, by omega⟩ = 0) :
    let idx := V.powerset.filter (fun I => I.card ≤ r)
    let Q := expectAll r (fun t ζ ω =>
      ∑ I ∈ idx, ∑ J ∈ idx, a I * a J * ∏ v ∈ I ∪ J, uProfile r t ζ ω v)
    ∑ ω : Fin r → (Fin n → ZMod q),
      (domLaw r (Fin n → ZMod q) ω : ℝ) *
        ((Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℝ)⁻¹ *
          ∑ η : Fin (2 * r) → (Fin n → ZMod q),
            ∑ h : Fin s → V, ‖Tsum (m := m + 1) a r (by omega) h (evalKernel spec ω η)‖ ^ 2) ≤
      2 * (A_const r : ℝ) * (D_const r : ℝ) * (p_rat r : ℝ) ^ (s + 1) * Q := by
  intro idx Q
  -- Build the reduced kernel spec' with slots 0..m-1 = succAbove j0, slots ≥ m zeroed, column e0 zeroed!
  let spec' : KernelSpec r :=
    (fun i =>
      if hi : i.1 < m then spec.1 ⟨(j0.succAbove ⟨i.1, hi⟩).1, by omega⟩ else none,
     fun e =>
      if e = e0 then (none, none, none) else remapCol j0 (by omega) (spec.2 e))
  -- Step 1: For fixed ω and η' (all columns except e0), average ‖Tsum‖^2 over τ = η e0 via Parseval!
  have hparseval_step : ∀ (ω : Fin r → (Fin n → ZMod q)),
      (Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℝ)⁻¹ *
        ∑ η : Fin (2 * r) → (Fin n → ZMod q),
          ∑ h : Fin s → V, ‖Tsum (m := m + 1) a r (by omega) h (evalKernel spec ω η)‖ ^ 2 =
      (Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℝ)⁻¹ *
        ∑ η : Fin (2 * r) → (Fin n → ZMod q),
          ∑ h' : Fin (s + 1) → V, ‖Tsum (m := m) a r (by omega) h' (evalKernel spec' ω η)‖ ^ 2 := by
    intro ω
    -- Express η = Function.update η0 e0 τ; first split the sum over η via Finset.sum_bij / Fintype.sum_equiv
    let eSplit : (Fin (2 * r) → (Fin n → ZMod q)) ≃
        ((Fin n → ZMod q) × ({e : Fin (2 * r) // e ≠ e0} → (Fin n → ZMod q))) :=
      { toFun := fun η => (η e0, fun e => η e.1)
        invFun := fun p e => if he : e = e0 then p.1 else p.2 ⟨e, he⟩
        left_inv := fun η => by funext e; by_cases he : e = e0 <;> simp [he]
        right_inv := fun ⟨τ, rest⟩ => Prod.ext (by simp) (funext fun e => by simp [e.2]) }
    have hcard_split :
        (Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℝ) =
        (Fintype.card (Fin n → ZMod q) : ℝ) *
          (Fintype.card ({e : Fin (2 * r) // e ≠ e0} → (Fin n → ZMod q)) : ℝ) := by
      rw [Fintype.card_congr eSplit, Fintype.card_prod, Nat.cast_mul]
    rw [Fintype.sum_equiv eSplit _ (fun p => ∑ h : Fin s → V, ‖Tsum (m := m + 1) a r (by omega) h (evalKernel spec ω (eSplit.symm p))‖ ^ 2)
          (fun η => by simp)]
    rw [Fintype.sum_equiv eSplit _ (fun p => ∑ h' : Fin (s + 1) → V, ‖Tsum (m := m) a r (by omega) h' (evalKernel spec' ω (eSplit.symm p))‖ ^ 2)
          (fun η => by simp)]
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, hcard_split,
        mul_comm (Fintype.card (Fin n → ZMod q) : ℝ), mul_inv, mul_assoc, mul_assoc]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun rest _ => ?_)
    -- For fixed `rest`, spec' does not depend on τ at all!
    have hspec'_indep : ∀ τ1 τ2 : Fin n → ZMod q,
        evalKernel spec' ω (eSplit.symm (τ1, rest)) = evalKernel spec' ω (eSplit.symm (τ2, rest)) := by
      intro τ1 τ2
      funext i
      unfold evalKernel evalCol
      congr 1
      refine Finset.sum_congr rfl (fun e _ => ?_)
      by_cases he : e = e0
      · subst he; simp [spec', colCoeff]
      · simp [eSplit, he]
    -- And on the LHS, for each h : Fin s → V, factor Tsum by v = x j0!
    have hfactor_T : ∀ (h : Fin s → V) (τ : Fin n → ZMod q),
        let lam0 : Fin n → ZMod q :=
          evalInit spec.1 ω ⟨j0.1, by omega⟩ +
            ∑ e ∈ Finset.univ.erase e0, evalCol (spec.2 e) (eSplit.symm (0, rest) e) ⟨j0.1, by omega⟩
        Tsum (m := m + 1) a r (by omega) h (evalKernel spec ω (eSplit.symm (τ, rest))) =
        ∑ v ∈ V,
          charG (lam0 + (colCoeff (spec.2 e0) ⟨j0.1, by omega⟩ : ZMod q) • τ) v *
            (if hv : v ∈ V then
              Tsum (m := m) a r (by omega) (Fin.snoc h ⟨v, hv⟩) (evalKernel spec' ω (eSplit.symm (0, rest)))
            else 0) := by
      intro h τ lam0
      conv_lhs => unfold Tsum
      -- Split x : Fin (m + 1) → V into (x j0, x ∘ j0.succAbove)
      let eX : (Fin (m + 1) → V) ≃ (V × (Fin m → V)) :=
        { toFun := fun x => (x j0, fun k => x (j0.succAbove k))
          invFun := fun p => j0.insertNth p.1 p.2
          left_inv := fun x => by
            funext j
            exact j0.succAboveCases (α := fun j => (j0.insertNth (α := fun _ => V) (x j0) (fun k => x (j0.succAbove k)) j) = x j)
              (by simp) (fun k => by simp) j
          right_inv := fun ⟨v, x'⟩ => Prod.ext (by simp) (funext fun k => by simp) }
      rw [Fintype.sum_equiv eX
            (fun x => (bTuple a (p_rat r : ℝ) r h x : ℂ) *
              ∏ j : Fin (m + 1), charG (evalKernel spec ω (eSplit.symm (τ, rest)) ⟨j.1, by omega⟩) (x j).1)
            (fun p =>
              (bTuple a (p_rat r : ℝ) r h (eX.symm p) : ℂ) *
                ∏ j : Fin (m + 1), charG (evalKernel spec ω (eSplit.symm (τ, rest)) ⟨j.1, by omega⟩) (eX.symm p j).1)
            (fun x => by simp)]
      rw [Fintype.sum_prod_type]
      -- Match sum over v : V with sum over v ∈ V
      rw [← Finset.sum_coe_sort V (fun v =>
        charG (lam0 + (colCoeff (spec.2 e0) ⟨j0.1, by omega⟩ : ZMod q) • τ) v *
          (if hv : v ∈ V then
            Tsum (m := m) a r (by omega) (Fin.snoc h ⟨v, hv⟩) (evalKernel spec' ω (eSplit.symm (0, rest)))
          else 0))]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      simp only [v.2, ↓reduceDIte, Tsum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x' _ => ?_)
      let vxIns : Fin (m + 1) → V := j0.insertNth (α := fun _ => V) v x'
      let hvSnoc : Fin (s + 1) → V := Fin.snoc (α := fun _ => V) h v
      change (bTuple a (p_rat r : ℝ) r h vxIns : ℂ) *
          (∏ j : Fin (m + 1), charG (evalKernel spec ω (eSplit.symm (τ, rest)) ⟨j.1, by omega⟩) (vxIns j).1) =
        charG (lam0 + (colCoeff (spec.2 e0) ⟨j0.1, by omega⟩ : ZMod q) • τ) v.1 *
          ((bTuple a (p_rat r : ℝ) r hvSnoc x' : ℂ) *
            ∏ k : Fin m, charG (evalKernel spec' ω (eSplit.symm (0, rest)) ⟨k.1, by omega⟩) (x' k).1)
      -- Compare bTuple (h, vxIns) with bTuple (hvSnoc, x')!
      have hb_eq : bTuple a (p_rat r : ℝ) r h vxIns =
          bTuple a (p_rat r : ℝ) r hvSnoc x' := by
        unfold bTuple
        have hlen : s + (m + 1) = (s + 1) + m := by omega
        have hset_eq : tupleSet h ∪ tupleSet vxIns =
            tupleSet hvSnoc ∪ tupleSet x' := by
          ext u
          simp only [tupleSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
            · left; exact ⟨Fin.castSucc i, by simp [hvSnoc, Fin.snoc_castSucc]⟩
            · refine j0.succAboveCases (α := fun j =>
                (∃ i : Fin (s + 1), (hvSnoc i).1 = (vxIns j).1) ∨
                (∃ k : Fin m, (x' k).1 = (vxIns j).1)) ?_ ?_ j
              · left; exact ⟨Fin.last s, by simp [hvSnoc, vxIns]⟩
              · intro k; right; exact ⟨k, by simp [vxIns]⟩
          · rintro (⟨i, rfl⟩ | ⟨k, rfl⟩)
            · refine Fin.lastCases ?_ ?_ i
              · right; exact ⟨j0, by simp [hvSnoc, vxIns]⟩
              · intro i0; left; exact ⟨i0, by simp [hvSnoc, Fin.snoc_castSucc]⟩
            · right; exact ⟨j0.succAbove k, by simp [vxIns]⟩
        have hinj_iff : Function.Injective (Fin.append h vxIns) ↔
            Function.Injective (Fin.append hvSnoc x') := by
          rw [injective_append_iff, injective_append_iff]
          have hsnoc_inj : Function.Injective hvSnoc ↔
              Function.Injective h ∧ v.1 ∉ tupleSet h := by
            constructor
            · intro h1
              refine ⟨fun i1 i2 heq => ?_, fun hv => ?_⟩
              · have hcast : hvSnoc (Fin.castSucc i1) = hvSnoc (Fin.castSucc i2) := by
                  simpa [hvSnoc, Fin.snoc_castSucc] using heq
                exact Fin.castSucc_injective s (h1 hcast)
              · rcases Finset.mem_image.mp hv with ⟨i, _, hi⟩
                have hcast : hvSnoc (Fin.castSucc i) = hvSnoc (Fin.last s) := by
                  simp only [hvSnoc, Fin.snoc_castSucc, Fin.snoc_last]
                  exact Subtype.ext hi
                exact Fin.castSucc_ne_last i (h1 hcast)
            · rintro ⟨hh, hvn⟩ i1 i2 heq
              revert heq
              refine Fin.lastCases ?_ (fun a1 => ?_) i1
              · refine Fin.lastCases ?_ (fun a2 => ?_) i2
                · intro _; rfl
                · intro h1; exfalso; simp only [hvSnoc, Fin.snoc_last, Fin.snoc_castSucc] at h1
                  exact hvn (by rw [h1]; exact Finset.mem_image_of_mem _ (Finset.mem_univ a2))
              · refine Fin.lastCases ?_ (fun a2 => ?_) i2
                · intro h1; exfalso; simp only [hvSnoc, Fin.snoc_last, Fin.snoc_castSucc] at h1
                  exact hvn (by rw [← h1]; exact Finset.mem_image_of_mem _ (Finset.mem_univ a1))
                · intro h1; simp only [hvSnoc, Fin.snoc_castSucc] at h1; rw [hh h1]
          have hins_inj : Function.Injective vxIns ↔
              Function.Injective x' ∧ v.1 ∉ tupleSet x' := by
            constructor
            · intro h1
              refine ⟨fun k1 k2 heq => ?_, fun hv => ?_⟩
              · have hcast : vxIns (j0.succAbove k1) = vxIns (j0.succAbove k2) := by
                  simpa [vxIns] using heq
                exact Fin.succAbove_right_injective (h1 hcast)
              · rcases Finset.mem_image.mp hv with ⟨k, _, hk⟩
                have hcast : vxIns (j0.succAbove k) = vxIns j0 := by
                  simp only [vxIns, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
                  exact Subtype.ext hk
                exact Fin.succAbove_ne j0 k (h1 hcast)
            · rintro ⟨hx', hvn⟩ a1 a2 heq
              refine j0.succAboveCases (α := fun a1 => vxIns a1 = vxIns a2 → a1 = a2) ?_ ?_ a1 heq
              · refine j0.succAboveCases (α := fun a2 => vxIns j0 = vxIns a2 → j0 = a2) ?_ ?_ a2
                · intro _; rfl
                · intro k2 h1; exfalso; simp only [vxIns, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at h1
                  exact hvn (by rw [h1]; exact Finset.mem_image_of_mem _ (Finset.mem_univ k2))
              · intro k1
                refine j0.succAboveCases (α := fun a2 => vxIns (j0.succAbove k1) = vxIns a2 → j0.succAbove k1 = a2) ?_ ?_ a2
                · intro h1; exfalso; simp only [vxIns, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at h1
                  exact hvn (by rw [← h1]; exact Finset.mem_image_of_mem _ (Finset.mem_univ k1))
                · intro k2 h1; simp only [vxIns, Fin.insertNth_apply_succAbove] at h1; rw [hx' h1]
          have hset_snoc : tupleSet hvSnoc = insert v.1 (tupleSet h) := by
            ext u; simp only [tupleSet, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨i, rfl⟩
              refine Fin.lastCases (Or.inl (by simp [hvSnoc])) (fun i0 => Or.inr ⟨i0, by simp [hvSnoc, Fin.snoc_castSucc]⟩) i
            · rintro (rfl | ⟨i0, rfl⟩)
              · exact ⟨Fin.last s, by simp [hvSnoc]⟩
              · exact ⟨Fin.castSucc i0, by simp [hvSnoc, Fin.snoc_castSucc]⟩
          have hset_ins : tupleSet vxIns = insert v.1 (tupleSet x') := by
            ext u; simp only [tupleSet, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨j, rfl⟩
              refine j0.succAboveCases (α := fun j => (vxIns j).1 = v.1 ∨ ∃ k, (x' k).1 = (vxIns j).1)
                (Or.inl (by simp [vxIns])) (fun k => Or.inr ⟨k, by simp [vxIns]⟩) j
            · rintro (rfl | ⟨k, rfl⟩)
              · exact ⟨j0, by simp [vxIns]⟩
              · exact ⟨j0.succAbove k, by simp [vxIns]⟩
          rw [hsnoc_inj, hins_inj, hset_snoc, hset_ins, Finset.disjoint_insert_right, Finset.disjoint_insert_left]
          tauto
        by_cases hc : s + (m + 1) ≤ r ∧ Function.Injective (Fin.append h vxIns)
        · have hc' : (s + 1) + m ≤ r ∧ Function.Injective (Fin.append hvSnoc x') :=
            ⟨by omega, hinj_iff.mp hc.2⟩
          simp only [hc, hc', hset_eq, hlen]
        · have hc' : ¬ ((s + 1) + m ≤ r ∧ Function.Injective (Fin.append hvSnoc x')) := by
            intro h2; exact hc ⟨by omega, hinj_iff.mpr h2.2⟩
          simp only [hc, hc', ↓reduceIte]
      -- Compare the character products on j0 and on j0.succAbove k!
      have hprod_char :
          ∏ j : Fin (m + 1),
            charG (evalKernel spec ω (eSplit.symm (τ, rest)) ⟨j.1, by omega⟩) (vxIns j).1 =
          charG (lam0 + (colCoeff (spec.2 e0) ⟨j0.1, by omega⟩ : ZMod q) • τ) v.1 *
            ∏ k : Fin m,
              charG (evalKernel spec' ω (eSplit.symm (0, rest)) ⟨k.1, by omega⟩) (x' k).1 := by
        rw [Fin.prod_univ_succAbove _ j0]
        simp only [vxIns, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        congr 1
        · -- Slot j0: evalKernel = lam0 + c • τ
          congr 1
          unfold evalKernel evalCol lam0
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e0)]
          have he0 : eSplit.symm (τ, rest) e0 = τ := by simp [eSplit]
          have hrest : ∀ e ∈ Finset.univ.erase e0, eSplit.symm (τ, rest) e = eSplit.symm (0, rest) e := by
            intro e he
            have hne : e ≠ e0 := (Finset.mem_erase.mp he).1
            simp [eSplit, hne]
          rw [he0, Finset.sum_congr rfl (fun e he => by rw [hrest e he])]
          have hzsmul : (colCoeff (spec.2 e0) ⟨j0.1, by omega⟩) • τ =
              (colCoeff (spec.2 e0) ⟨j0.1, by omega⟩ : ZMod q) • τ := by
            ext i; simp [zsmul_eq_mul]
          rw [hzsmul]
          abel
        · -- Other slots k : Fin m: column e0 has coefficient 0, and spec' matches spec!
          refine Finset.prod_congr rfl (fun k _ => ?_)
          congr 1
          unfold evalKernel evalCol
          have hinit : evalInit spec'.1 ω ⟨k.1, by omega⟩ =
              evalInit spec.1 ω ⟨(j0.succAbove k).1, by omega⟩ := by
            unfold evalInit; simp [spec', k.isLt]
          rw [hinit]
          congr 1
          refine Finset.sum_congr rfl (fun e _ => ?_)
          by_cases he : e = e0
          · subst he
            have hzero := hother_zero (j0.succAbove k) (Fin.succAbove_ne j0 k)
            simp only [spec', ↓reduceIte, hzero, zero_zsmul]
            simp [colCoeff]
          · have hrest : eSplit.symm (τ, rest) e = eSplit.symm (0, rest) e := by simp [eSplit, he]
            simp only [spec', he, ↓reduceIte, colCoeff_remapCol, hrest]
      rw [hb_eq, hprod_char]
      ring
    -- Apply Parseval for each h : Fin s → V and swap sum over h with sum over τ!
    rw [Finset.sum_comm]
    have hparseval_h : ∀ h : Fin s → V,
        (Fintype.card (Fin n → ZMod q) : ℝ)⁻¹ *
          ∑ τ : Fin n → ZMod q,
            ‖Tsum (m := m + 1) a r (by omega) h (evalKernel spec ω (eSplit.symm (τ, rest)))‖ ^ 2 =
        ∑ v : V,
          ‖Tsum (m := m) a r (by omega) (Fin.snoc h v) (evalKernel spec' ω (eSplit.symm (0, rest)))‖ ^ 2 := by
      intro h
      simp_rw [hfactor_T h]
      rw [parseval_single_slot hcoeff_ne V]
      rw [← Finset.sum_coe_sort V]
      refine Finset.sum_congr rfl (fun v _ => by simp [v.2])
    rw [Finset.mul_sum]
    simp_rw [hparseval_h]
    -- Reassemble (h, v) as h' : Fin (s + 1) → V, and note RHS is constant in τ!
    have hrhs_const :
        (Fintype.card (Fin n → ZMod q) : ℝ)⁻¹ *
          ∑ τ : Fin n → ZMod q,
            ∑ h' : Fin (s + 1) → V,
              ‖Tsum (m := m) a r (by omega) h' (evalKernel spec' ω (eSplit.symm (τ, rest)))‖ ^ 2 =
        ∑ h' : Fin (s + 1) → V,
          ‖Tsum (m := m) a r (by omega) h' (evalKernel spec' ω (eSplit.symm (0, rest)))‖ ^ 2 := by
      simp_rw [fun τ => hspec'_indep τ 0]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]
    rw [hrhs_const]
    let eH : (Fin s → V) × V ≃ (Fin (s + 1) → V) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun h' => (Fin.init h', h' (Fin.last s))
        left_inv := fun ⟨h, v⟩ => Prod.ext (by simp) (by simp)
        right_inv := fun h' => Fin.snoc_init_self h' }
    calc ∑ x : Fin s → V, ∑ v : V,
            ‖Tsum (m := m) a r (by omega) (Fin.snoc x v) (evalKernel spec' ω (eSplit.symm (0, rest)))‖ ^ 2
        = ∑ p : (Fin s → V) × V,
            ‖Tsum (m := m) a r (by omega) (eH p) (evalKernel spec' ω (eSplit.symm (0, rest)))‖ ^ 2 :=
          (Fintype.sum_prod_type (fun p : (Fin s → V) × V =>
            ‖Tsum (m := m) a r (by omega) (eH p) (evalKernel spec' ω (eSplit.symm (0, rest)))‖ ^ 2)).symm
      _ = _ := Fintype.sum_equiv eH _ _ (fun _ => rfl)
  simp_rw [hparseval_step]
  exact lemma_extract_kernel (V := V) a hr (by omega : (s + 1) + m ≤ r) spec'

end FourierSums

end UnconditionalLasserre
