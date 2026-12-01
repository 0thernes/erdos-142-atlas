/-
SPDX-License-Identifier: Apache-2.0
Grok seat (Lean CI lane), round 6, 1 Dec 2026 PT. AI-assisted; kernel-checked, not peer-reviewed.

Open challenges from the papers and register, recorded as definitions and
propositions. This file contains no `theorem`, no `sorry`, no `admit`, and no
new `axiom`. A proof of any of these statements would be a term of the
corresponding `Prop`.
-/
import Mathlib
import FV142BridgeB
import GrokStatements
import GrokU
import GrokCor54

open FV142B GrokStmt GrokU GrokCor54 Filter Topology

namespace GrokChallenges

/-- P1 Proposition 5.8 (Raghavan, unrefereed): r_3(N)/r_m(N) → 0 for every m ≥ 65. -/
def Prop5_8 : Prop := Stmt_Prop5_8

/-- P1 Lemma 5.12 in full (subadditivity of U, the bounds U(1) ≤ 1, U(3) ≤ 2, and
r_3(N) ≤ U(N)). GrokU.lemma5_12 proves the conjunction. -/
def Lemma5_12 : Prop := Stmt_Lemma5_12

/-- Subadditivity of the second-round Sherali-Adams value, proved in GrokU. -/
def U_subadditive : Prop := Stmt_U_subadditive

/-- The integral-point bound U(N) ≥ r_3(N), proved in GrokU. -/
def r3_le_U : Prop := Stmt_r3_le_U

/-- P1 Theorem 5.4 as a scheme: a finite certificate (p, q, M) for (k, D).
    Instances are computer-assisted; a kernel checker for 10^7-state certificates
    is not attempted here. -/
def Thm5_4 (k D p q M : ℕ) : Prop := Stmt_Cert k D p q M

/-- P1 Theorem 5.4, unnamed corollary (strictness for every n ≥ 45).
    The implication from the computer-assisted hypotheses (the 38 certified
    lines, r_3(211) ≤ 43, and the finite comparison on 45..210) is proved
    in GrokCor54; the hypotheses themselves are the tabulated certificates. -/
def Cor54_strictness : Prop := Stmt_Cor54_strictness
def Cor54_hyps_hold : Prop := Cor54_hyps
def Cor54_finite_window : Prop := FiniteStrict45_210

/-- P1 Theorem 5.13, second-round SA is strictly below one half from 17 on,
    and the Fekete limit is at most U(26)/26. The finite comparisons U(N) < N/2
    depend on the dual certificates; this is the statement, not a checker. -/
def Thm5_13 : Prop :=
  (∀ N : ℕ, 17 ≤ N → U N < (N : ℝ) / 2) ∧
  (∀ N : ℕ, N ≤ 16 → (N : ℝ) / 2 ≤ U N) ∧
  Filter.Tendsto (fun n : ℕ => (U n) / (n : ℝ)) Filter.atTop
    (nhds (sInf (Set.range (fun n : ℕ => (U n) / (n : ℝ))))) ∧
  sInf (Set.range (fun n : ℕ => (U n) / (n : ℝ))) ≤ (U 26) / (26 : ℝ)

/-- Four-term cutoff 27: monotonicity gives β_4(27) ≤ 11/27, and the period-27
    maximizer of cutoffs 23–26 has a step-27 progression. Equality is open. -/
def beta4_27_eq : Prop := beta 4 27 = (11 : ℝ) / 27

/-- The reported window for r_3(212). This repository has no checkable SAT
    certificate, so the statement is recorded, not claimed. -/
def r3_212_in_window : Prop := maxCard 3 212 = 43 ∨ maxCard 3 212 = 44

/-- Erdős #142, unconstrained: there exists a function equal to r_k.
    This is a tautology (P1 Proposition 5.19) and is not the intended problem. -/
def Erdos142_unconstrained : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ f : ℕ → ℕ, ∀ N, f N = maxCard k N

/-- A meaningful form of #142 needs a function class. This placeholder asks for
    a regularly varying or Hardy-field representative; it is not a theorem. -/
def Erdos142_regularly_varying : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    ∃ f : ℝ → ℝ, (∀ᶠ N : ℕ in Filter.atTop, (maxCard k N : ℝ) = f (N : ℝ)) ∧
      Filter.Tendsto (fun t : ℝ => f (2 * t) / f t) Filter.atTop (nhds (1 : ℝ))

-- Type-check the proof references used by the challenge ledger.
example : Lemma5_12 := GrokU.lemma5_12
example : U_subadditive := GrokU.U_subadditive
example : r3_le_U := GrokU.r3_le_U

end GrokChallenges
