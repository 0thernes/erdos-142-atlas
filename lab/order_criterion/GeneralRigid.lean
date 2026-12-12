import Rigidity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Order142

/-- A monotone function scaling by the same positive exponent at the square
and cube maps must be a constant multiple of that power of the logarithm. -/
theorem rigid (t : ℝ) (ht : 0 < t) (v : ℕ → ℝ) (hm : Monotone v)
    (hp : ∀ n, v (n^2) = (2 : ℝ)^t * v n)
    (hq : ∀ n, v (n^3) = (3 : ℝ)^t * v n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → v n = C * Real.log (n : ℝ) ^ t := by
  have h0 : v 0 = 0 := by
    have h := hp 0
    rw [show (0 : ℕ)^2 = 0 by decide] at h
    have hpos : 0 < (2 : ℝ)^t - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) ht)
    exact (mul_eq_zero.mp (show ((2 : ℝ)^t - 1) * v 0 = 0 by linarith)).resolve_left hpos.ne'
  have hv (n : ℕ) : 0 ≤ v n := h0 ▸ hm (Nat.zero_le n)
  let w (n : ℕ) := v n ^ (t+t)⁻¹
  have hw : Monotone w := by
    intro a b hab
    exact Real.rpow_le_rpow (hv a) (hm hab) (by positivity)
  have law (a : ℕ) (ha : 0 < (a : ℝ)) (h : ∀ n, v (n^a) = (a : ℝ)^t * v n)
      (n : ℕ) : w (n^(a*a)) = (a : ℝ) * w n := by
    unfold w
    rw [pow_mul, h, h, ← mul_assoc, ← Real.rpow_add ha,
      Real.mul_rpow (by positivity) (hv n), ← Real.rpow_mul ha.le,
      mul_inv_cancel₀ (by positivity : t+t ≠ 0), Real.rpow_one]
  have h4 (n : ℕ) : w (n^4) = 2 * w n := by
    simpa using law 2 (by norm_num) (by simpa using hp) n
  have h9 (n : ℕ) : w (n^9) = 3 * w n := by
    simpa using law 3 (by norm_num) (by simpa using hq) n
  obtain ⟨c,hc,eq⟩ := Defect142.rigid w hw h4 h9
  refine ⟨c^(t+t), Real.rpow_nonneg hc _, ?_⟩
  intro n hn
  have hl : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have e := congrArg (fun x : ℝ => x^(t+t)) (eq n hn)
  dsimp only [w] at e
  rw [← Real.rpow_mul (hv n), inv_mul_cancel₀ (by positivity : t+t ≠ 0), Real.rpow_one,
    Real.mul_rpow hc (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hl,
    show 1/(2 : ℝ)*(t+t) = t by ring] at e
  exact e

#print axioms rigid

end Order142
