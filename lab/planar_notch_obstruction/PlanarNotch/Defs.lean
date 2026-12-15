-- SPDX-License-Identifier: Apache-2.0
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Shared Core Definitions for `erdos-142-planar-notch-obstruction`

Character-for-character identical to the definitions in `PalomarChallenge.lean`, separated
so `PalomarSolution.lean` has zero `sorry` anywhere in its transitive import closure.

Implements the exact planar notched domain `R β = L β ∪ H β ∪ N β` of Elsholtz and Roth
(arXiv:2611.40206v1, Definition 5.1) across the entire continuous parameter regime
`β ∈ (1/12, 1/8]`, together with midpoint-potential law (1), uniform gap/notch retention,
and the translation triangle `TransTri η`.
-/

namespace PlanarNotch.Palomar

open MeasureTheory

/-- A point `(s, t)` in the unit representative square `[0, 1)²`. -/
abbrev Pt := ℝ × ℝ

/-- The Elsholtz–Roth notch boundary function `G_β(τ) = (β - τ)(1 - 8τ) / (1 + 8τ)`. -/
noncomputable def G (β τ : ℝ) : ℝ :=
  (β - τ) * (1 - 8 * τ) / (1 + 8 * τ)

/-- Low strip `L_β = {0 ≤ t < 1/4, 0 ≤ s < 1, max(0, t - 1/4 + β) ≤ σ < t + β}`
where `σ = s mod 1/2`. -/
def inL (β : ℝ) (p : Pt) : Prop :=
  0 ≤ p.2 ∧ p.2 < 1 / 4 ∧ 0 ≤ p.1 ∧ p.1 < 1 ∧
  let σ := if p.1 < 1 / 2 then p.1 else p.1 - 1 / 2
  max 0 (p.2 - 1 / 4 + β) ≤ σ ∧ σ < p.2 + β

/-- High strip `H_β = {1/4 ≤ t < 3/4, max(0, t - 1/2 + β) ≤ s < 1/2}`. -/
def inH (β : ℝ) (p : Pt) : Prop :=
  1 / 4 ≤ p.2 ∧ p.2 < 3 / 4 ∧ max 0 (p.2 - 1 / 2 + β) ≤ p.1 ∧ p.1 < 1 / 2

/-- Planar notch `N_β = {1/2 ≤ t < 1/2 + β, 0 ≤ s < G_β(t - 1/2)}`. -/
def inN (β : ℝ) (p : Pt) : Prop :=
  1 / 2 ≤ p.2 ∧ p.2 < 1 / 2 + β ∧ 0 ≤ p.1 ∧ p.1 < G β (p.2 - 1 / 2)

/-- Full notched domain `R_β = L_β ∪ H_β ∪ N_β`. -/
def R (β : ℝ) : Set Pt :=
  {p | inL β p ∨ inH β p ∨ inN β p}

/-- Midpoint-potential law (1) on a retained subset `S ⊆ ℝ²` (including repeated endpoints):
whenever `x, y, z ∈ S` satisfy `x + z = 2y mod ℤ²`,
`2 f(y) + ‖x - z‖₂² ≤ f(x) + f(z)`. -/
def MidpointLaw (S : Set Pt) (f : Pt → ℝ) : Prop :=
  ∀ x y z : Pt, x ∈ S → y ∈ S → z ∈ S →
    ∀ i j : ℤ, x.1 + z.1 = 2 * y.1 + (i : ℝ) → x.2 + z.2 = 2 * y.2 + (j : ℝ) →
    2 * f y + ((x.1 - z.1) ^ 2 + (x.2 - z.2) ^ 2) ≤ f x + f z

/-- Oscillation upper bound `sup_S f - inf_S f ≤ K` (no measurability of `f` assumed). -/
def OscBounded (S : Set Pt) (f : Pt → ℝ) (K : ℝ) : Prop :=
  ∀ x y : Pt, x ∈ S → y ∈ S → f x - f y ≤ K

/-- Retained domain under uniform high gap `g ≥ 0` and multiplicative notch reduction `λ ∈ (0, 1]`. -/
def UniformRetained (β g lam : ℝ) : Set Pt :=
  {p | inL β p ∨
       (inH β p ∧ 1 / 4 + g ≤ p.2) ∨
       (1 / 2 ≤ p.2 ∧ p.2 < 1 / 2 + β ∧ 0 ≤ p.1 ∧ p.1 < lam * G β (p.2 - 1 / 2))}

/-- Translation triangle `U_η = {(p, q) ∈ ℝ² : 0 ≤ q ≤ p ≤ η / 1024}` of Lebesgue area
`η² / (2 · 1024²)`. -/
def TransTri (η : ℝ) : Set Pt :=
  {u | 0 ≤ u.2 ∧ u.2 ≤ u.1 ∧ u.1 ≤ η / 1024}

/-- Stage count `n(β, η) = ⌊(12β - 1) / (800 η)⌋` across the universal anchor window
`[(9/10) M(β), (19/20) M(β)]` where `M(β) = (12β - 1) / 20`. -/
noncomputable def chainLen (β η : ℝ) : ℕ :=
  Nat.floor ((12 * β - 1) / (800 * η))

end PlanarNotch.Palomar
