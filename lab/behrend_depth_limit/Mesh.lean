-- SPDX-License-Identifier: MIT
import Contraction

/-! Error propagation for mesh rounding. D is the maximum displacement of
a cut in the sum metric. The input hypotheses are the one-step error bounds
from the moving integration limits in the manuscript. -/
namespace Tower
noncomputable section

def stepCost : ℝ := (25/28)*(625/168+25/28+10)
def lastCost : ℝ := (25/28)*(1+(625/168+25/28)/2)+(25/28)^2/4

theorem roundBudget (e : ℕ → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (init : e 0 = 0) (k : ℕ)
    (step : ∀ i < k, e (i+1) ≤ 25/28*e i + stepCost*D) :
    e k ≤ 122*D := by
  induction k with
  | zero => rw [init]; linarith
  | succ k ih =>
    have a := ih (fun i hi => step i (Nat.lt_succ_of_lt hi))
    have b := step k (Nat.lt_succ_self k)
    unfold stepCost at b
    linarith

theorem meshError (e : ℕ → ℝ) {D S T : ℝ} (hD : 0 ≤ D)
    (init : e 0 = 0) (k : ℕ)
    (step : ∀ i < k, e (i+1) ≤ 25/28*e i + stepCost*D)
    (last : |S - T| ≤ 25/56 * e k + lastCost*D) :
    |S - T| ≤ 58*D := by
  unfold lastCost at last
  linarith [roundBudget e hD init k step]

/-- A sampled crossing bounds the all-depth rate using both error sources. -/
theorem gridBracket {r y E D : ℝ} (hr : 0 < r)
    (h : y*y ≤ r*(r + 58*D + E)) :
    y-r ≤ E/2 + 29*D := by
  have h' : y*y ≤ r*(r+(58*D+E)) := by rwa [← add_assoc]
  linarith [crossingError hr h']
end
end Tower
