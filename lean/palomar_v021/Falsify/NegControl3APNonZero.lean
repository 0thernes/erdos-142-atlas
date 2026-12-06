import Challenge

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarV021.Falsify

/-- Semantic negative control: the constant-1 pseudo-distribution assigns `μ([0, 1, 2]) = 1 ≠ 0`
    on the 3-AP `[0, 1, 2]` and is therefore strictly REJECTED by `FeasibleLasserre 3 3 3 1`. -/
theorem tampered_3ap_nonzero_rejected :
    ¬ FeasibleLasserre 3 3 3 1 (fun _ => 1) := by
  intro hf
  have hpw : ([0, 1, 2] : List Nat).Pairwise (· < ·) := by decide
  have hlt : ∀ x ∈ ([0, 1, 2] : List Nat), x < 3 := by decide
  have hlen : ([0, 1, 2] : List Nat).length ≤ 2 * 3 := by decide
  have hkap : hasKAP 3 [0, 1, 2] = true := by decide
  have hz := hf.kap_zero [0, 1, 2] hpw hlt hlen hkap
  exact absurd hz (by decide)

/-- Semantic negative control 2: a moment functional with negative diagonal `μ([0]) = -1`
    violates PSD on the indicator vector `v = 1_{[0]}` and is strictly REJECTED by `FeasibleLasserrePos 3 3 2 1`. -/
theorem tampered_negative_moment_rejected :
    ¬ FeasibleLasserrePos 3 3 2 1 (fun U => if U == [] then 1 else -1) := by
  intro hf
  have hnn := hf.nonneg [0]
  exact absurd hnn (by decide)

end PalomarV021.Falsify
