-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two complementary quadratic forms and a sharp uniform copy budget. -/
set_option autoImplicit false
open Finset
namespace SharpCopies

/-- The compression of a normalized Boolean count and its complement.
On the span of a constant part and a centered part the Gram matrix
has diagonal a,b and cross term zero. -/
structure Pair (p a b T C : ℝ) : Prop where
  left : ∀ x y : ℝ, 0 ≤ p*a*x^2 + 2*T*x*y + C*y^2
  right : ∀ x y : ℝ, 0 ≤ (1-p)*a*x^2 - 2*T*x*y + (b-C)*y^2

theorem two_squares (p a b T C u : ℝ) :
    (1+u)*(p*a*(1-p)^2 + 2*T*(1-p)*(1-p+u) + C*(1-p+u)^2) +
      u*((1-p)*a*p^2 - 2*T*p*(-(1-p+u)) + (b-C)*(-(1-p+u))^2)
    = (1-p+u) * ((1-p+u)*(p*a + 2*T + C + u*b) - p*u*a) := by
  ring

theorem dual {p a b T C : ℝ} (h : Pair p a b T C) (hp : p ≤ 1)
    (u : ℝ) (hu : 0 < u) :
    p*u*a ≤ (1-p+u)*(p*a + 2*T + C + u*b) := by
  have v : 0 < 1-p+u := by linarith
  have h₁ := mul_nonneg (show 0 ≤ 1+u by linarith) (h.left (1-p) (1-p+u))
  have h₂ := mul_nonneg hu.le (h.right p (-(1-p+u)))
  have hx := add_nonneg h₁ h₂
  rw [two_squares] at hx
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hx v)

/-- One polynomial inequality works up to and including p = 1. -/
theorem local_bound {p a b T C : ℝ} (h : Pair p a b T C)
    (_hp : 0 ≤ p) (hp' : p ≤ 1) (ha : 0 ≤ a) :
    (5/8)*p*(a+b) - (5/3)*b ≤ p*a + 2*T + C := by
  let u := (5/3:ℝ) - (5/8)*p
  have hu : 0 < u := by unfold u; linarith
  have hq : 0 < 1-p+u := by linarith
  have h₁ := dual h hp' u hu
  have h₂ : (5/8)*p*a*(1-p+u) ≤ p*u*a := by
    unfold u
    nlinarith only [mul_nonneg (sq_nonneg p) ha]
  apply le_of_mul_le_mul_left _ hq
  unfold u at *
  linarith only [h₁,h₂]

theorem combined {ι : Type*} (s : Finset ι) (p Q d : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1)
    (a b T C : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hQ : ∀ i ∈ s, a i + b i = Q)
    (h : ∀ i ∈ s, Pair p (a i) (b i) (T i) (C i))
    (degree : ∑ i ∈ s, b i ≤ d*Q) :
    ((5/8)*s.card*p - (5/3)*d)*Q ≤ ∑ i ∈ s, (p*a i+2*T i+C i) := by
  have h₀ : ∀ i ∈ s, (5/8)*p*Q-(5/3)*b i ≤ p*a i + 2*T i + C i := by
    intro i hi
    have t := local_bound (h i hi) hp hp' (ha i hi)
    rw [hQ i hi] at t
    exact t
  have ht := sum_le_sum h₀
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at ht
  linarith only [degree, ht]

/-- The integer-factor budget 9Bp ≥ 128r suffices for all n ≥ 1. -/
theorem quarter {ι : Type*} (s : Finset ι) (p Q r n m : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ Q) (hr : 1 ≤ r) (hn : 1 ≤ n)
    (budget : 128*r ≤ 9*s.card*p) (size : m ≤ s.card*p*n/4)
    (a b T C : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hQ : ∀ i ∈ s, a i + b i = Q)
    (h : ∀ i ∈ s, Pair p (a i) (b i) (T i) (C i))
    (degree : ∑ i ∈ s, b i ≤ (2*r-1)*Q) :
    (m+2*r)*Q ≤ n * ∑ i ∈ s, (p*a i+2*T i+C i) := by
  have hn' : 0 ≤ n := by linarith
  have h₁ := combined s p Q (2*r-1) hp hp' a b T C ha hQ h degree
  have h₂ : m+2*r ≤ n*((5/8)*s.card*p-(5/3)*(2*r-1)) := by
    have hrn := mul_nonneg (show 0 ≤ r by linarith) (sub_nonneg.mpr hn)
    linarith only [mul_le_mul_of_nonneg_right budget hn',size,hrn,hn']
  exact (mul_le_mul_of_nonneg_right h₂ hq).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h₁ hn')

/-- A finite Rayleigh test on k consecutive orthonormal layers. The
k-1 internal couplings have been indexed by an arbitrary finset. -/
theorem window {ι : Type*} (s edges : Finset ι) (D H : ι → ℝ)
    (c r t : ℝ) (k : ℕ) (hs : s.card = k) (he : edges.card + 1 = k)
    (hD : ∀ j ∈ s, D j ≤ (c+2)*r) (hH : ∀ j ∈ edges, t*r ≤ H j)
    (gap : (3*c/4)*k*r + k < 2*((k : ℝ)-1)*t*r) :
    (∑ j ∈ s, D j) - 2*(∑ j ∈ edges, H j) < k*(c*r/4 - 1 + 2*r) := by
  have a := sum_le_sum hD
  have b := sum_le_sum hH
  rw [sum_const,nsmul_eq_mul,hs] at a
  rw [sum_const,nsmul_eq_mul] at b
  have hk : (edges.card : ℝ) + 1 = k := by exact_mod_cast he
  rw [show (edges.card : ℝ) = k-1 by linarith only [hk]] at b
  linarith only [a,b,gap]

/-- The weighted inequality used after deleting the inactive summands. -/
theorem absorb (x y : ℝ) : 31/32*x^2 - 31*y^2 ≤ (x-y)^2 := by
  linarith only [sq_nonneg (x-32*y)]

/-- Singleton block comparison. The actual bit mean w can vary from
coordinate to coordinate and is bounded below by 3p/8. -/
theorem singleton {p w a b T C : ℝ} (h : Pair w a b T C)
    (hl : 3*p/8 ≤ w) (hw : w ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    93/256*p*(a+b) - 32*b ≤ w*a+2*T+C := by
  have ht := dual h hw 31 (by norm_num)
  have h₁ : (31/32)*w*a*(1-w+31) ≤ w*31*a := by
    nlinarith only [mul_nonneg (sq_nonneg w) ha]
  have h₂ : 31/32*w*a ≤ w*a+2*T+C+31*b :=
    le_of_mul_le_mul_right (by linarith only [ht,h₁]) (show 0 < 1-w+31 by linarith)
  have hc := mul_le_mul_of_nonneg_right hl ha
  have hv := mul_le_mul_of_nonneg_right (show 93/256*p ≤ 1 by linarith) hb
  linarith only [h₂,hc,hv]

/-- Combine the two energy estimates. x = pN, g is the unmasked
cardinality form and z its masked counterpart. -/
theorem direct {x R K m Q Qstar g z : ℝ}
    (hq : 0 ≤ Q) (hm : 0 ≤ m) (hr : 0 ≤ R)
    (hrx : 5120*R ≤ x) (hkx : 5120*K ≤ x)
    (size : 9*m ≤ x) (compare : Qstar ≤ 3/2*Q)
    (first : (93/256*x - 32*R)*Q ≤ g)
    (second : (31/32*g - 31*K*Q)/2 ≤ z) :
    (m+R)*Qstar ≤ z := by
  have loss : (m+R)*(3/2) ≤ (31/32*(93/256*x - 32*R)-31*K)/2 := by
    linarith only [hrx,hkx,size,hr]
  linarith only [mul_le_mul_of_nonneg_left compare (add_nonneg hm hr),
    mul_le_mul_of_nonneg_right loss hq, first, second]

#print axioms absorb
#print axioms singleton
#print axioms direct
#print axioms two_squares
#print axioms dual
#print axioms local_bound
#print axioms combined
#print axioms quarter
#print axioms window
end SharpCopies
