import Degree
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Composition with an affine function on the Boolean cube. -/

set_option autoImplicit false
namespace EdgeTransfer
open Polynomial

/-- Evaluating a polynomial of degree at most d on an affine function
produces a function of multilinear degree at most d. -/
theorem eval_deg {p : ℝ[X]} {f : Fn} {d : ℕ} (hp : p.natDegree ≤ d) (hf : Deg 1 f) :
    Deg d (fun S => p.eval (f S)) := by
  have powers (i : ℕ) : Deg i (fun S => f S ^ i) := by
    induction i with
    | zero => simpa only [pow_zero] using Deg.const 0 1
    | succ i ih => simpa only [pow_succ] using ih.mul hf
  simp_rw [eval_eq_sum_range]
  refine deg_sum _ (fun i S => p.coeff i * f S ^ i) ?_
  intro i hi
  have hi' : i < p.natDegree + 1 := Finset.mem_range.mp hi
  exact ((Deg.const 0 (p.coeff i)).mul (powers i)).mono (by omega)

#print axioms eval_deg

end EdgeTransfer
