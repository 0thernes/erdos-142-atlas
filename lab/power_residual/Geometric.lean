import Main
import Exact
import Cesaro
import MeanCriterion

open Filter Topology
noncomputable section
namespace Defect142

def ratio (k n : ℕ) : ℝ :=
  ((rk k (n^4) : ℝ)^3 * (rk k (n^9) : ℝ)^2) / ((n : ℝ)^18 * (rk k n : ℝ)^12)

/-- A geometric mean of the integer ratios determines the relative asymptotic.
The first factor has index two, where both numerator and denominator are positive. -/
theorem geometric_criterion (k : ℕ) (hk : 3 ≤ k) (L : ℝ) :
    Tendsto (fun n : ℕ => (∏ i ∈ Finset.range n, ratio k (i+2)) ^ (1/(n : ℝ)))
      atTop (𝓝 (Real.exp L)) ↔
    ∃ C : ℝ, 0 ≤ C ∧
      Tendsto (fun n => (rk k n : ℝ) / prediction 0 L C n) atTop (𝓝 1) := by
  let f (i : ℕ) := defectOp (shifted k 0) (i+2)
  have link (i : ℕ) : ratio k (i+2) = Real.exp (f i) := by
    have h0 : shifted k 0 = G k := by funext j; simp [shifted]
    unfold f
    rw [h0]
    exact (exact_ratio k hk (i+2) (by omega)).symm
  have eq : (fun n : ℕ => (∏ i ∈ Finset.range n, ratio k (i+2)) ^ (1/(n : ℝ))) =
      (fun n : ℕ => Real.exp (means f n)) := by
    funext n
    simp only [link, ← Real.exp_sum, ← Real.exp_mul, means, div_eq_mul_inv, one_mul]
  have slow : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ m n : ℕ, 2 ≤ m → m ≤ n →
      (n : ℝ) ≤ (1+δ)*m → |f n - f m| ≤ ε := by
    intro ε he
    obtain ⟨δ,hd,osc⟩ := slow_residual _ (slow_shift k hk 0 le_rfl) ε he
    refine ⟨δ,hd,?_⟩
    intro m n _ hmn h
    apply osc (m+2) (n+2) (by omega) (by omega)
    push_cast
    linarith
  rw [eq, ← power_criterion k hk 0 L le_rfl,
    ← tendsto_add_atTop_iff_nat (f := defectOp (shifted k 0)) 2, ← cesaro_iff f L slow]
  constructor
  · intro h
    simpa only [Real.log_exp] using h.log (Real.exp_pos L).ne'
  · intro h
    exact h.rexp

#print axioms geometric_criterion

end Defect142
