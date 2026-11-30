/-
Opus dossier, round 2: a NON-VACUOUS statement library for Erdős #142.

The upstream `Erdos142.erdos_142` is tautological once `answer := r` (see
`Opus142Vacuity.lean`). Below are well-posed refinements, stated against the same
verbatim upstream definitions (namespace `Opus142R`, copied from formal-conjectures,
Apache-2.0, commit b33be91e8e889f85f7de0506442871927212ab35). These are `Prop`
definitions only, with NO `sorry`: they are targets, not claims. Status labels:

* `RatioQuestion`          Erdős [Er80] remark: OPEN.
* `SomeAdjacentLiminfZero` follows from Raghavan 2026 + O'Bryant 2011 (paper proof, FRONTIER.md;
                           strengthened in DOSSIER_ROUND2 O6): TRUE in the literature, NOT formalized.
* `ExponentExists`         rung L3: OPEN (k = 3 window [1/6, 1/2]).
* `LogAsymptotic`          rung L4: OPEN.
* `OrderOfMagnitudeBehrendType` rung L5 restricted to a parametric class: OPEN.
* `ParametricAsymptotic`   a non-vacuous version of #142 (rung L6 in a 4-parameter class): OPEN;
                           could also be FALSE (oscillation), which would itself be a theorem.
* `RegularVariation`       H1 (DOSSIER O2): OPEN; necessary for any regularly varying answer.
-/
import Mathlib

open Asymptotics Filter Topology

namespace Opus142R

variable {α : Type*} [AddCommMonoid α]

def IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

def IsAPOfLength (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, IsAPOfLengthWith s l a d

def IsAPOfLengthFree (s : Set α) (l : ℕ∞) : Prop :=
  ∀ t ⊆ s, IsAPOfLength t l → l ≤ 1

noncomputable def maxCard (k : ℕ) (N : ℕ) : ℕ :=
  sSup {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N) (_ : IsAPOfLengthFree (S : Set ℕ) k)}

noncomputable abbrev r (k N : ℕ) : ℝ := (maxCard k N : ℝ)

/-- Erdős [Er80]: does `r_k(N)/r_{k+1}(N) → 0` for some `k ≥ 3`? -/
def RatioQuestion : Prop :=
  ∃ k ≥ 3, Tendsto (fun N => r k N / r (k + 1) N) atTop (𝓝 0)

/-- Known-true weakening (Raghavan + O'Bryant, pigeonhole): some adjacent ratio with
`3 ≤ j ≤ 64` has `liminf = 0`. Stated with `∃ᶠ` (frequently) to avoid `liminf` API. -/
def SomeAdjacentLiminfZero : Prop :=
  ∃ j ∈ Finset.Icc 3 64, ∀ ε > (0 : ℝ), ∃ᶠ N in atTop, r j N / r (j + 1) N < ε

/-- Rung L3: the defect exponent `lim log log(N/r_k(N)) / log log N` exists. -/
def ExponentExists (k : ℕ) : Prop :=
  ∃ β : ℝ, Tendsto (fun N : ℕ => Real.log (Real.log (N / r k N)) / Real.log (Real.log N))
    atTop (𝓝 β)

/-- Rung L4: `log(N/r_k(N)) ~ c (log N)^β` with explicit `c > 0`, `0 < β < 1`. -/
def LogAsymptotic (k : ℕ) : Prop :=
  ∃ c β : ℝ, 0 < c ∧ 0 < β ∧ β < 1 ∧
    (fun N : ℕ => Real.log (N / r k N)) ~[atTop] (fun N : ℕ => c * Real.log N ^ β)

/-- The four-parameter Behrend-type class `C N exp(-c (log N)^β) (log N)^a`. -/
noncomputable def behrendType (C c β a : ℝ) (N : ℕ) : ℝ :=
  C * N * Real.exp (-c * Real.log N ^ β) * Real.log N ^ a

/-- Rung L5 inside the class: `r_k ≍ behrendType`. -/
def OrderOfMagnitudeBehrendType (k : ℕ) : Prop :=
  ∃ C c β a : ℝ, 0 < C ∧ 0 < c ∧ 0 < β ∧ β < 1 ∧
    (fun N => r k N) =Θ[atTop] behrendType C c β a

/-- A non-vacuous #142: `r_k ~ C N exp(-c (log N)^β) (log N)^a` for explicit parameters. -/
def ParametricAsymptotic (k : ℕ) : Prop :=
  ∃ C c β a : ℝ, 0 < C ∧ 0 < c ∧ 0 < β ∧ β < 1 ∧
    (fun N => r k N) ~[atTop] behrendType C c β a

/-- H1: regular variation of index one, `r_k(⌊t N⌋)/r_k(N) → t` for every `t > 0`. -/
def RegularVariation (k : ℕ) : Prop :=
  ∀ t : ℝ, 0 < t → Tendsto (fun N : ℕ => r k ⌊t * N⌋₊ / r k N) atTop (𝓝 t)

/-- Sanity: the parametric version implies the (vacuous) upstream existential shape. -/
theorem ParametricAsymptotic.exists_answer {k : ℕ} (h : ParametricAsymptotic k) :
    ∃ f : ℕ → ℝ, (fun N => r k N) ~[atTop] f := by
  obtain ⟨C, c, β, a, -, -, -, -, h⟩ := h
  exact ⟨_, h⟩

/-- Sanity: asymptotic equivalence implies `Θ`, so L6 (in-class) implies L5 (in-class). -/
theorem ParametricAsymptotic.orderOfMagnitude {k : ℕ} (h : ParametricAsymptotic k) :
    OrderOfMagnitudeBehrendType k := by
  obtain ⟨C, c, β, a, hC, hc, hβ, hβ1, h⟩ := h
  exact ⟨C, c, β, a, hC, hc, hβ, hβ1, h.isTheta⟩

end Opus142R

#print axioms Opus142R.ParametricAsymptotic.exists_answer
#print axioms Opus142R.ParametricAsymptotic.orderOfMagnitude
