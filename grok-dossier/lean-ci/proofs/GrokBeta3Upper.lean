/-
SPDX-License-Identifier: Apache-2.0
Grok seat (Lean CI lane), 2 Dec 2026 PT. AI-assisted; kernel-checked, not peer-reviewed.

β₃ upper bounds at the period-27 (8/27) and period-52 (3/13) rungs.

The matching lower words are kernel-checked in GrokBeta3.lean.  The published
upper certificates are computer-assisted transfer-matrix / positive-prefix
replays, not kernel-decided:

* cutoff 19 (slope 8/27, intercept 104): overlap graph with 14,273,328
  vertices and 19,925,242 edges, 38-bit histories, 129 relaxation rounds
  (`lab/neon_plateau_replay`).  Combined with the period-27 word this gives
  β₃(D) = 8/27 for 19 ≤ D ≤ 26.
* cutoff 39 (slope 3/13, intercept 85): 11,481,450 positive-prefix histories
  and 11,503,082 checked transitions (`lab/astra_prefix_crosscheck/cutoff39.md`).
  Combined with the period-52 word this gives β₃(D) = 3/13 for 39 ≤ D ≤ 51.

This module records those claims as propositions and proves a compact,
decide-scale *schema*: if a Nat-valued potential decreases along every legal
bit-append by at least the affine slope, every finite word obeys the
corresponding occupancy bound.  Inhabiting the schema at width 38 or at
11.5 million histories is not kernel-decide scale, and no smaller automaton
or transfer-matrix certificate for either rung was found in this pass.
The implication `Cutoff19Plateau.Upper 19 104 → threshold equalities` is
already proved in `lean/Cutoff19Plateau.lean`; that `Upper` hypothesis
remains an external replay.  No `sorry`, no `native_decide`, no new axiom.
-/
import Init

namespace GrokBeta3Upper

/-- Abstract legal bit-append: from history `s`, append bit `b` (true = occupied)
    and arrive at history `s'`. -/
def LegalStep (Legal : Nat → Bool → Nat → Prop) (s : Nat) (b : Bool) (s' : Nat) : Prop :=
  Legal s b s'

/-- Potential certificate for slope `p/q` with intercept `c` at the empty history. -/
def PotentialCert (p q c : Nat) (Legal : Nat → Bool → Nat → Prop) (h : Nat → Nat) : Prop :=
  h 0 = c ∧
    ∀ s b s', Legal s b s' → q * h s' + q * (if b then 1 else 0) ≤ q * h s + p

/-- A finite walk: starting history, then a list of (bit, next history) steps. -/
def Walk (Legal : Nat → Bool → Nat → Prop) : Nat → List (Bool × Nat) → Prop
  | _, [] => True
  | s, (b, s') :: rest => Legal s b s' ∧ Walk Legal s' rest

def ones : List (Bool × Nat) → Nat
  | [] => 0
  | (b, _) :: rest => (if b then 1 else 0) + ones rest

def lastHist (s0 : Nat) : List (Bool × Nat) → Nat
  | [] => s0
  | (_, s') :: rest => lastHist s' rest

theorem ones_cons (b : Bool) (s' : Nat) (rest : List (Bool × Nat)) :
    ones ((b, s') :: rest) = (if b then 1 else 0) + ones rest := rfl

/-- Telescoping: a sound potential bounds occupancy along any legal walk. -/
theorem potential_telescopes {p q c : Nat} {Legal : Nat → Bool → Nat → Prop}
    {h : Nat → Nat} (cert : PotentialCert p q c Legal h) :
    ∀ s0 steps, Walk Legal s0 steps →
      q * h (lastHist s0 steps) + q * ones steps ≤ q * h s0 + steps.length * p := by
  intro s0 steps
  induction steps generalizing s0 with
  | nil =>
    intro _
    simp [lastHist, ones]
  | cons head rest ih =>
    intro hw
    cases head with
    | mk b s' =>
      rcases hw with ⟨hstep, hrest⟩
      have hind := ih s' hrest
      have htrans : q * h s' + q * (if b then 1 else 0) ≤ q * h s0 + p :=
        cert.2 s0 b s' hstep
      have hlen : ((b, s') :: rest).length = rest.length + 1 := rfl
      have hlast : lastHist s0 ((b, s') :: rest) = lastHist s' rest := rfl
      have hones : ones ((b, s') :: rest) = (if b then 1 else 0) + ones rest := rfl
      have hdist : q * ((if b then 1 else 0) + ones rest) =
          q * (if b then 1 else 0) + q * ones rest := Nat.mul_add _ _ _
      have hlp : (rest.length + 1) * p = rest.length * p + p := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hlast, hones, hlen, hdist, hlp]
      omega

/-- Occupancy bound for walks starting at the empty history, using `h ≥ 0`. -/
theorem occupancy_of_potential {p q c : Nat} {Legal : Nat → Bool → Nat → Prop}
    {h : Nat → Nat} (cert : PotentialCert p q c Legal h)
    (steps : List (Bool × Nat)) (hw : Walk Legal 0 steps) :
    q * ones steps ≤ q * c + steps.length * p := by
  have ht := potential_telescopes cert 0 steps hw
  have h0 : h 0 = c := cert.1
  rw [h0] at ht
  have hnonneg : 0 ≤ q * h (lastHist 0 steps) := Nat.zero_le _
  omega

/-! ### Recorded claims (propositions, not theorems)

These are the published plateau equalities.  A term of either `Prop` would
require a compact, kernel-checkable inhabitant of `PotentialCert` (or an
equivalent automaton), which this pass did not find. -/

/-- Claim: β₃(D) = 8/27 for every cutoff 19 ≤ D ≤ 26, i.e. the cutoff-19
    affine bound `27 f(n) ≤ 8 n + 104` together with the period-27 lower word. -/
def Plateau_8_27 : Prop :=
  ∃ (Legal : Nat → Bool → Nat → Prop) (h : Nat → Nat),
    PotentialCert 8 27 104 Legal h

/-- Claim: β₃(D) = 3/13 for every cutoff 39 ≤ D ≤ 51, i.e. the cutoff-39
    affine bound `13 f(n) ≤ 3 n + 85` together with the period-52 lower word. -/
def Plateau_3_13 : Prop :=
  ∃ (Legal : Nat → Bool → Nat → Prop) (h : Nat → Nat),
    PotentialCert 3 13 85 Legal h

#print axioms potential_telescopes
#print axioms occupancy_of_potential

end GrokBeta3Upper
