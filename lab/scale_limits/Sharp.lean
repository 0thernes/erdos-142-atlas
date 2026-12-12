import Limits
import Deliver

/-!
# Uniform sharp density variation

The proofs combine the supply of primes from the prime number theorem
with the two-modulus comparison for the actual extremal function.
All limits are along positive integers tending to infinity. Restricting
the index to k ≥ 3 is automatic for these filters.
-/

open Filter Topology
namespace ScaleGrowth

theorem sharp_windows {C : ℝ} (hC : 1 < C) :
    Tendsto (fun k : ℕ => (k : ℝ) * W k C) atTop (𝓝 1) :=
  tendsto_W supply hC

theorem sharp_doubling :
    Tendsto (fun k : ℕ => (k : ℝ) * D k) atTop (𝓝 1) :=
  tendsto_D supply

theorem sharp_infimum :
    Tendsto (fun k : ℕ => (k : ℝ) * (2 - infRatio k) / 2) atTop (𝓝 1) :=
  tendsto_infRatio supply

#print axioms sharp_windows
#print axioms sharp_doubling
#print axioms sharp_infimum
end ScaleGrowth
