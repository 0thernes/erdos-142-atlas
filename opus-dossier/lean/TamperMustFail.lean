/-
Negative tamper control for `Opus142Vacuity.lean`. This file MUST FAIL to compile:
it claims `N ~ 2N`, which is false, using the same proof term (`IsEquivalent.refl`)
that proves the tautological answer. A non-zero exit code is the expected result.
-/
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Data.Real.Basic

open Asymptotics Filter

theorem tampered_false_equivalence :
    (fun N : ℕ => (N : ℝ)) ~[atTop] (fun N : ℕ => (2 * N : ℝ)) :=
  IsEquivalent.refl
