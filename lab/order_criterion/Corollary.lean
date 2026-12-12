import Signed
import Lower

open Filter Topology
namespace Order142

/-- External input restricted to a power lower bound on the shifted log loss.
For triples this hypothesis follows in the paper from Kelley and Meka. -/
theorem two_means (k : ℕ) (hk : 3 ≤ k) (d B : ℝ) (hd : 0 ≤ d)
    (hl : ∃ c a : ℝ, 0 < c ∧ 0 < a ∧ ∀ᶠ n : ℕ in atTop,
      c * Real.log (n : ℝ) ^ a ≤ loss k d B n) :
    (Tendsto (Defect142.means (curvature (loss k d B) 2)) atTop (𝓝 0) ∧
      Tendsto (Defect142.means (curvature (loss k d B) 3)) atTop (𝓝 0)) ↔
    ∃ C t : ℝ, 0 < C ∧ 0 < t ∧
      Tendsto (fun n => (Defect142.rk k n : ℝ) / model d B C t n) atTop (𝓝 1) := by
  obtain ⟨h,g⟩ := of_lower (loss k d B) hl
  rw [← signed_criterion k hk d B hd]
  exact ⟨fun q => ⟨h,g,q⟩, fun q => q.2.2⟩

#print axioms two_means
end Order142
