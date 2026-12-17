import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
This file proves scalar statements over the reals. The analytic inequalities
and the interval transfer are hypotheses outside this formalization.
-/
namespace Matching
set_option maxHeartbeats 2000000

noncomputable section

def A : ℝ := 1.712826
def s : ℝ := 0.57434814
def t : ℝ := 1.00000001
def q : ℝ := 3.983
def pivot := 3 * A / 2
def b : ℝ := 2.95761
def m : ℝ := 2.42565198
def w : ℝ := 0.676414
def y : ℝ := 0.08996
def u := 2*s / b
def K : ℝ := 0.70689
def z := 0.999999*s / 0.85641298
def bigL := 2*(1-K)+(1-y)*u+y*z
def bigG := 3*(1-K)+2*y*z
def alpha := bigL+K-1
def l := 2*s / pivot
def C := (q+1)*(1-1/(2*q))
def T := l^2 / ((C+l)*(2-l))
def a := l-(2-l)*T
def high := A+s/2
def target := 2*t + 0.00000004

theorem params : A+s < q*s ∧ 1/q < l ∧ l < 1/2 ∧ C < 35/8 ∧
    0 < bigG ∧ bigG < bigL ∧ bigL < 1 ∧ 0 < T ∧ 0 < a ∧
    1/(2+A) = 500000/1856413 ∧ 20000/74257 < 1/(2+A) := by
  norm_num [A, s, q, C, l, pivot, bigG, bigL, K, y, z, u, b, a, T]

theorem kernelStep (r f : ℝ) (hf : 0 ≤ f) :
    (1/q)*(((A+s)-s)*f-r)/2 + (1-1/q)*(-s*f/2) ≤ -r/(2*q) := by
  norm_num [A, s, q] at *
  linarith

theorem bandStep (v r : ℝ) (hv : v ≤ r/(q+1)) :
    ((q*l-1)/(q-1))*v + (q*(1-l)/(q-1))*(r/q-v) ≥ l*r/(q+1) := by
  norm_num [l, pivot, A, s, q] at *
  linarith

theorem balance (d : ℝ) :
    let r := l*d/(1-1/(2*q)+l/(q+1))
    l*r/(q+1) = l*d - (1-1/(2*q))*r ∧ l*r/(q+1) = T*(2-l)*d := by
  dsimp
  unfold T C l pivot A s q
  constructor <;> ring

def low (B g : ℝ) :=
  (1+w*T/3)*B - (1+w*T)*s - (w*(1+T)+(1-w)*K)*g
  + (w*a+(1-w)*alpha)*max (3*A+3*g-2*B) 0
  - w*(1+T)*l*max (B-pivot) 0 - (1-w)*(1-y)*u*max (B-b) 0

theorem lowBound (B g : ℝ) (hB : m ≤ B) (hg : 0 ≤ g)
    (hcap : g ≤ 0.14358702+0.50000001*(B-m)) : target < low B g := by
  unfold low target t alpha
  norm_num [a, T, C, q, l, pivot, s, A, w, b, y, u, K, bigL, z, m] at *
  simp only [max_def]
  split_ifs <;> linarith

def highAv (d : ℝ) :=
  w*(high+(if 2 ≤ d then 1 else 0)) +
    (1-w)*((1-bigL)*d + max (high - (1-bigL+bigG)*max (d-(A+s)) 0) 0)

theorem highBound (d : ℝ) (hd : 0 ≤ d) : target < highAv d := by
  norm_num [highAv, high, target, t, s, A, bigG, bigL, K, y, z, u, b, w] at *
  simp only [max_def]
  split_ifs <;> linarith

end
end Matching

#print axioms Matching.params
#print axioms Matching.kernelStep
#print axioms Matching.bandStep
#print axioms Matching.balance
#print axioms Matching.lowBound
#print axioms Matching.highBound
