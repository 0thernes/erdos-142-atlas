-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scalar estimates for the direct Fourier application

The masked and unmasked quadratic forms and the deletion error enter as real
numbers. The Fourier and Parseval estimates giving their bounds are hypotheses.
This module does not assert the existence of a Fourier witness.
-/

set_option autoImplicit false
namespace FourierBound

/-- The choice of the density parameter controls both order and error. -/
theorem parameters (C U R p : ℝ) (hc : 1 ≤ C) (hu : U ≤ C) (hr : R ≤ C)
    (hp : 0 < p) (he : 4*p*C^2 = 1) :
    R ≤ 1/(4*p) ∧ U*C ≤ 1/(4*p) := by
  have hcp : 0 < 4*p := by linarith
  have hc2 : C^2 = 1/(4*p) := by
    apply (eq_div_iff hcp.ne').mpr
    linarith only [he]
  rw [← hc2]
  constructor
  · nlinarith only [hc, hr]
  · nlinarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ C by linarith)]

/-- The loss from removing a vector is bounded by its squared norm.
Here X is a cross term and A and E are squared norms. -/
theorem deletion (A E X : ℝ) (ha : 0 ≤ A) (he : 0 ≤ E) (h : X^2 ≤ A*E) :
    A/2 - E ≤ A - 2*X + E := by
  by_contra! hn
  have hx : 0 < 4*X - (A + 4*E) := by linarith
  have hy : 0 < 4*X + (A + 4*E) := by linarith
  nlinarith only [mul_pos hx hy, sq_nonneg (A - 4*E), h]

/-- Combine the unmasked size bound with the squared deletion error and
the lower comparison for the masked form. Here d is the test degree. -/
theorem masked (p N d R K Q unmasked kept maskedX : ℝ)
    (hp : p ≤ 1/8) (hd : 0 ≤ d) (hdr : d ≤ R) (hq : 0 ≤ Q)
    (hu : (3*p/16*(N-d)-d)*Q ≤ unmasked)
    (hk : unmasked/2 - K*Q ≤ kept) (hm : kept/2 ≤ maskedX) :
    (3*p*N/64 - R/2 - K/2)*Q ≤ maskedX := by
  have he : 3*p*d/64 + d/4 ≤ R/2 := by
    linarith only [mul_le_mul_of_nonneg_right hp hd, hd, hdr]
  linarith only [hu, hk, hm, mul_le_mul_of_nonneg_right he hq]

/-- The large-interval threshold leaves enough slack for the shift. -/
theorem allowance (p N m R K : ℝ) (hp : 0 < p) (hn : 64/p^2 ≤ N)
    (hm : m ≤ p*N/64) (hr : R ≤ 1/(4*p)) (hk : K ≤ 1/(4*p)) :
    (m+R)*3/2 ≤ 3*p*N/64 - R/2 - K/2 := by
  have hpn : 64 ≤ N*p^2 := (div_le_iff₀ (sq_pos_of_pos hp)).mp hn
  have he : 1/(4*p) ≤ p*N/256 := by
    apply (div_le_iff₀ (show 0 < 4*p by linarith)).mpr
    linarith only [hpn]
  have hn0 : 0 ≤ 1/(4*p) := div_nonneg zero_le_one (by linarith)
  linarith only [he, hn0, hm, hr, hk]

/-- The linear localizer at m + 2r, conditional on the two analytic bounds. -/
theorem localized (p N m r K Q maskedQ maskedX : ℝ)
    (hp : 0 < p) (hn : 64/p^2 ≤ N)
    (hm0 : 0 ≤ m) (hr0 : 0 ≤ r) (hm : m ≤ p*N/64)
    (hr : 2*r ≤ 1/(4*p)) (hk : K ≤ 1/(4*p))
    (hq : 0 ≤ Q) (hqu : maskedQ ≤ 3*Q/2)
    (hx : (3*p*N/64 - (2*r)/2 - K/2)*Q ≤ maskedX) :
    0 ≤ maskedX - (m + 2*r)*maskedQ := by
  have ha := mul_le_mul_of_nonneg_right (allowance p N m (2*r) K hp hn hm hr hk) hq
  have hb := mul_le_mul_of_nonneg_left hqu (show 0 ≤ m + 2*r by linarith)
  linarith only [ha, hb, hx]

#print axioms parameters
#print axioms deletion
#print axioms masked
#print axioms allowance
#print axioms localized
end FourierBound
