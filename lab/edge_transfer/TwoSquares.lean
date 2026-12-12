/-
Copyright (c) 2026 Alexander Stephen Donahue and contributors.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Ring

open Polynomial Filter Topology
namespace EdgeTransfer

/-! A degree-controlled two-square factorization over the real numbers. -/

/-- A real zero of a nonnegative polynomial has multiplicity at least two. -/
private theorem real_double (p : ℝ[X]) (h : ∀ x : ℝ, 0 ≤ p.eval x)
    (u : ℝ) (hu : p.eval u = 0) : (X - C u)^2 ∣ p := by
  have hmin : IsLocalMin (fun x : ℝ => p.eval x) u :=
    Filter.Eventually.of_forall fun x => hu.le.trans (h x)
  have hd : (derivative p).eval u = 0 := (p.hasDerivAt u).deriv.symm.trans hmin.deriv_eq_zero
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr (show p.IsRoot u from hu)
  have hq' : q.eval u = 0 := by
    simpa [hq, derivative_mul] using hd
  obtain ⟨r, hr⟩ := dvd_iff_isRoot.mpr (show q.IsRoot u from hq')
  exact ⟨r, by rw [hq, hr, sq, mul_assoc]⟩

/-- Each nonconstant nonnegative polynomial has a monic quadratic divisor
written as the sum of a squared linear polynomial and a squared constant. -/
private theorem quadratic_factor (p : ℝ[X]) (h : ∀ x : ℝ, 0 ≤ p.eval x)
    (hp : 0 < p.natDegree) : ∃ u v : ℝ, (X - C u)^2 + (C v)^2 ∣ p := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ p
    (natDegree_pos_iff_degree_pos.mp hp).ne'
  by_cases hi : z.im = 0
  · have he : (z.re : ℂ) = z := by
      apply Complex.ext
      · rfl
      · exact hi.symm
    have hr : p.eval z.re = 0 := by
      apply Complex.ofReal_injective
      have hz' : aeval (z.re : ℂ) p = ((p.eval z.re : ℝ) : ℂ) :=
        Polynomial.aeval_ofReal (K := ℂ) p z.re
      rw [← hz', he, hz, Complex.ofReal_zero]
    refine ⟨z.re, 0, ?_⟩
    simpa using real_double p h z.re hr
  · refine ⟨z.re, z.im, ?_⟩
    have hh : (X - C z.re)^2 + (C z.im)^2 =
        X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [map_add, map_mul, map_ofNat]
      ring
    rw [hh]
    exact p.quadratic_dvd_of_aeval_eq_zero_im_ne_zero hz hi

/-- Dividing by the quadratic preserves nonnegativity even at a double root. -/
private theorem quotient_nonneg (q : ℝ[X]) (u v : ℝ)
    (h : ∀ x : ℝ, 0 ≤ ((X - C u)^2 + (C v)^2 : ℝ[X]).eval x * q.eval x) :
    ∀ x : ℝ, 0 ≤ q.eval x := by
  have haway (y : ℝ) (hy : y ≠ u) : 0 ≤ q.eval y := by
    apply nonneg_of_mul_nonneg_right (h y)
    simp only [eval_add, eval_pow, eval_sub, eval_X, eval_C]
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hy)) (sq_nonneg _)
  intro x
  by_cases hx : x = u
  · subst x
    apply ge_of_tendsto (q.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] u ≤ 𝓝 u))
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact haway y hy
  · exact haway x hx

/-- A real polynomial of degree at most twice d that is nonnegative on
the real line is a sum of squares of two polynomials of degree at most d. -/
theorem two_squares (p : ℝ[X]) (h : ∀ x : ℝ, 0 ≤ p.eval x)
    (d : ℕ) (hd : p.natDegree ≤ 2*d) :
    ∃ a b : ℝ[X], a.natDegree ≤ d ∧ b.natDegree ≤ d ∧ p = a^2 + b^2 := by
  induction d generalizing p with
  | zero =>
    have he : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
    have hc : 0 ≤ p.coeff 0 := by
      specialize h 0
      rw [he, eval_C] at h
      exact h
    refine ⟨C √(p.coeff 0), 0, by simp, by simp, ?_⟩
    rw [← map_pow, Real.sq_sqrt hc]
    simpa using he
  | succ d ih =>
    by_cases hc : p.natDegree = 0
    · obtain ⟨a, b, ha, hb, he⟩ := ih p h (by omega)
      exact ⟨a, b, by omega, by omega, he⟩
    obtain ⟨u, v, q, he⟩ := quadratic_factor p h (Nat.pos_of_ne_zero hc)
    have hq : ∀ x : ℝ, 0 ≤ q.eval x := by
      apply quotient_nonneg q u v
      intro x
      simpa only [he, eval_mul] using h x
    have hn : ((X - C u)^2 + (C v)^2 : ℝ[X]).natDegree = 2 := by
      rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_pow, natDegree_X_sub_C]
      · simp [natDegree_pow]
    have hp : p ≠ 0 := fun h0 => hc (by rw [h0, natDegree_zero])
    have hnq : q.natDegree ≤ 2*d := by
      rw [he] at hp hd
      rw [natDegree_mul (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp), hn] at hd
      omega
    obtain ⟨a, b, ha, hb, hab⟩ := ih q hq hnq
    have hm (r : ℝ[X]) (hr : r.natDegree ≤ d) :
        ((X - C u) * r).natDegree ≤ d+1 ∧ (C v * r).natDegree ≤ d+1 := by
      constructor <;> refine natDegree_mul_le.trans ?_ <;> simp only
        [natDegree_X_sub_C, natDegree_C] <;> omega
    exact ⟨(X - C u)*a - C v*b, (X - C u)*b + C v*a,
      (natDegree_sub_le _ _).trans (max_le (hm a ha).1 (hm b hb).2),
      (natDegree_add_le _ _).trans (max_le (hm b hb).1 (hm a ha).2),
      by rw [he, hab]; ring⟩

#print axioms two_squares
end EdgeTransfer
