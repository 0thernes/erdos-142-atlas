import Criterion
import Scaling
import Rigidity

open Filter Topology
noncomputable section
namespace Defect142

theorem classify (v : ℕ → ℝ) (hm : Monotone v) (h : ∀ n, v n = step v n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → v n = C * scale n := by
  obtain ⟨p, q⟩ := scaling v hm h
  exact rigid v hm p q

/-- The same coefficient controls the relative asymptotic and every tail error. -/
theorem power_stability (k : ℕ) (hk : 3 ≤ k) (d L : ℝ) (hd : 0 ≤ d)
    (h : Tendsto (defectOp (shifted k d)) atTop (𝓝 L)) :
    ∃ C : ℝ, 0 ≤ C ∧ UniformError (shifted k d) L C ∧
      Tendsto (fun n => (rk k n : ℝ) / prediction d L C n) atTop (𝓝 1) := by
  obtain ⟨C, hC, he, hc⟩ := stability classify (shifted k d) L (shifted_almost k hk d hd) h
  exact ⟨C, hC, he, (relative_iff k hk d L C).mpr hc⟩

/-- A two-power test for a square-root logarithmic asymptotic with relative error o(1). -/
theorem power_criterion (k : ℕ) (hk : 3 ≤ k) (d L : ℝ) (hd : 0 ≤ d) :
    Tendsto (defectOp (shifted k d)) atTop (𝓝 L) ↔
    ∃ C : ℝ, 0 ≤ C ∧
      Tendsto (fun n => (rk k n : ℝ) / prediction d L C n) atTop (𝓝 1) := by
  constructor
  · intro h
    obtain ⟨C, hC, _, hc⟩ := power_stability k hk d L hd h
    exact ⟨C, hC, hc⟩
  · rintro ⟨C, _, hc⟩
    exact converse ((relative_iff k hk d L C).mp hc)

#print axioms classify
#print axioms power_stability
#print axioms power_criterion
end Defect142
