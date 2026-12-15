-- SPDX-License-Identifier: Apache-2.0
import PlanarNotch.UniformGap
import PlanarNotch.FiniteGrid

/-!
# Palomar Solution Surface for `erdos-142-planar-notch-obstruction`

Discharges all four theorems of `PalomarChallenge.lean` under identical fully-qualified
names (`PlanarNotch.Palomar.*`) without importing `PalomarChallenge.lean`.
Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms
(audits strictly within `[propext, Classical.choice, Quot.sound]`).
-/

namespace PlanarNotch.Palomar

open MeasureTheory
open PlanarNotch.UniformGap
open PlanarNotch.FiniteGrid

theorem all_beta_uniform_gap_exponential
    (β g lam η K : ℝ) (f : Pt → ℝ)
    (hβ_lo : 1 / 12 < β) (hβ_hi : β ≤ 1 / 8)
    (hg0 : 0 ≤ g) (hβg : β + g ≤ 1 / 8)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hη0 : 0 < η) (hη_ge : g + (1 - lam) ≤ η)
    (hη_le : η ≤ (12 * β - 1) / 5120)
    (hLaw : MidpointLaw (UniformRetained β g lam) f)
    (hOsc : OscBounded (UniformRetained β g lam) f K) :
    ((2 : ℝ) ^ chainLen β η - 1) / 36 ≤ K :=
  all_beta_uniform_gap_exponential_proof β g lam η K f hβ_lo hβ_hi hg0 hβg hlam0 hlam1
    hη0 hη_ge hη_le hLaw hOsc

theorem all_beta_full_domain_impossibility
    (β : ℝ) (hβ_lo : 1 / 12 < β) (hβ_hi : β ≤ 1 / 8) :
    ¬ ∃ (f : Pt → ℝ) (K : ℝ), MidpointLaw (R β) f ∧ OscBounded (R β) f K :=
  all_beta_full_domain_impossibility_proof β hβ_lo hβ_hi

theorem all_beta_finite_grid_obstruction
    (β : ℝ) (L0 : ℕ)
    (hβ_lo : 1 / 12 < β) (hβ_hi : β ≤ 1 / 8)
    (hη_le : (2 : ℝ) ^ (-(L0 : ℤ)) ≤ (12 * β - 1) / 5120) :
    let η : ℝ := (2 : ℝ) ^ (-(L0 : ℤ))
    ∃ F : Finset Pt,
      (∀ v ∈ F, ∀ u ∈ TransTri η, (v.1 + u.1, v.2 + u.2) ∈ R β) ∧
      (∀ v ∈ F, ∀ w ∈ F, v ≠ w →
        Disjoint ((fun u : Pt => (v.1 + u.1, v.2 + u.2)) '' TransTri η)
                 ((fun u : Pt => (w.1 + u.1, w.2 + u.2)) '' TransTri η)) ∧
      (∀ S : Set Pt, S ⊆ R β →
        (∃ u ∈ TransTri η, ∀ v ∈ F, (v.1 + u.1, v.2 + u.2) ∈ S) →
        ∀ (f : Pt → ℝ) (K : ℝ), MidpointLaw S f → OscBounded S f K →
          ((2 : ℝ) ^ chainLen β η - 1) / 36 ≤ K) :=
  all_beta_finite_grid_obstruction_proof β L0 hβ_lo hβ_hi hη_le

theorem all_beta_arbitrary_measurable_deletion_exponential
    (β : ℝ) (L0 : ℕ) (S : Set Pt) (f : Pt → ℝ) (K : ℝ)
    (hβ_lo : 1 / 12 < β) (hβ_hi : β ≤ 1 / 8)
    (hη_le : (2 : ℝ) ^ (-(L0 : ℤ)) ≤ (12 * β - 1) / 5120)
    (hS : S ⊆ R β)
    (hDel : volume (R β \ S) < ENNReal.ofReal (((2 : ℝ) ^ (-(L0 : ℤ))) ^ 2 / (2 * 1024 ^ 2)))
    (hLaw : MidpointLaw S f)
    (hOsc : OscBounded S f K) :
    ((2 : ℝ) ^ chainLen β ((2 : ℝ) ^ (-(L0 : ℤ))) - 1) / 36 ≤ K :=
  all_beta_arbitrary_measurable_deletion_exponential_proof β L0 S f K hβ_lo hβ_hi hη_le hS hDel hLaw hOsc

end PlanarNotch.Palomar
