/-
Copyright (c) 2026 Alexander Stephen Donahue (Independent Researcher, 0thernes).
Licensed under Apache-2.0.
Machine-Checked Red-Team Formal Audit of Erdős #142 Specifications:
  1. Tautological Triviality Exploit of unconstrained `∃ f, r_k ~ f` (FormalConjectures/142.lean)
  2. Exact equivalence for `k ≥ 2` and explicit divergence at `k = 0, 1` between
     `OAI.Erdos3.APFree` and `FormalConjectures.Set.IsAPOfLengthFree`
  3. Cyclic Z/NZ even-modulus definition split (Def A `d ≠ 0` vs Def B `3 distinct elements`).
Zero-Mathlib, zero-Classical.choice Lean 4.35.0 kernel proofs!
-/

import Neon4Erdos142.Core

namespace Neon4Erdos142

/-! ### 1. Tautological Triviality Exploit (`FormalConjectures/ErdosProblems/142.lean`) -/

/-- Rational-free asymptotic equivalence relation on positive sequences `Nat → Nat`:
    `f ~ g` means for every `ε = 1/q`, eventually `(q-1)*g(N) ≤ q*f(N)` and `(q-1)*f(N) ≤ q*g(N)`. -/
def AsympEquiv (f g : Nat → Nat) : Prop :=
  ∀ q : Nat, 0 < q → ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N →
    (q - 1) * g N ≤ q * f N ∧ (q - 1) * f N ≤ q * g N

theorem asympEquiv_refl (f : Nat → Nat) : AsympEquiv f f := by
  intro q hq
  refine ⟨0, fun N _ => ⟨?_, ?_⟩⟩ <;> exact Nat.mul_le_mul_right (f N) (by omega)

/-- **Red-Team Proof of Specification Hole (`FormalConjectures/142.lean`)**:
    ANY function `r : Nat → Nat → Nat` — including the unsolved extremal function `r_k(N)` —
    trivially satisfies `∃ answer : Nat → Nat → Nat, ∀ k, AsympEquiv (r k) (answer k)`
    by setting `answer := r`. Thus an unconstrained existential formalization of Erdős #142
    does NOT capture the open problem; a syntactic/complexity restriction on `answer` is required. -/
theorem tautology_exploit_unconstrained_asymptotic (r : Nat → Nat → Nat) :
    ∃ answer : Nat → Nat → Nat, ∀ k : Nat, AsympEquiv (r k) (answer k) :=
  ⟨r, fun k => asympEquiv_refl (r k)⟩

/-! ### 2. `OAI.Erdos3.APFree` vs `FormalConjectures.IsAPOfLengthFree` Boundary Audit -/

/-- Exact faithful mirror of `OAI.Erdos3.HasAP` (`openai/math/.../Model.lean`). -/
def OAI_HasAP (A : Nat → Prop) (k : Nat) : Prop :=
  ∃ a d : Nat, 0 < d ∧ ∀ i : Nat, i < k → A (a + i * d)

def OAI_APFree (A : Nat → Prop) (k : Nat) : Prop :=
  ¬ OAI_HasAP A k

/-- Exact faithful mirror of `FormalConjectures.Set.IsAPOfLengthFree` (`Basic.lean:198`):
    `∀ t ⊆ A, t.IsAPOfLength k → k ≤ 1` (so `k ≤ 1` is ALWAYS vacuously AP-free!). -/
def FC_HasNontrivialAP (A : Nat → Prop) (k : Nat) : Prop :=
  1 < k ∧ ∃ a d : Nat, 0 < d ∧ ∀ i : Nat, i < k → A (a + i * d)

def FC_APFree (A : Nat → Prop) (k : Nat) : Prop :=
  ¬ FC_HasNontrivialAP A k

/-- For all `k ≥ 2`, the OpenAI and FormalConjectures definitions are logically identical. -/
theorem oai_eq_fc_of_ge_two (A : Nat → Prop) {k : Nat} (hk : 2 ≤ k) :
    OAI_APFree A k ↔ FC_APFree A k := by
  unfold OAI_APFree FC_APFree OAI_HasAP FC_HasNontrivialAP
  constructor
  · intro h ⟨_, hAP⟩; exact h hAP
  · intro h hAP; exact h ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hk, hAP⟩

/-- **Boundary Divergence at `k = 0`**: Even the EMPTY set fails `OAI_APFree _ 0`,
    whereas every set satisfies `FC_APFree _ 0`! -/
theorem oai_vs_fc_diverge_k0 :
    ¬ OAI_APFree (fun _ => False) 0 ∧ FC_APFree (fun _ => False) 0 := by
  constructor
  · intro h
    exact h ⟨0, 1, by omega, fun i hi => by omega⟩
  · intro ⟨h1, _⟩
    omega

/-- **Boundary Divergence at `k = 1`**: The singleton `{0}` fails `OAI_APFree _ 1`,
    whereas `{0}` satisfies `FC_APFree _ 1`! -/
theorem oai_vs_fc_diverge_k1 :
    ¬ OAI_APFree (fun x => x = 0) 1 ∧ FC_APFree (fun x => x = 0) 1 := by
  constructor
  · intro h
    refine h ⟨0, 1, by omega, fun i hi => ?_⟩
    have hi0 : i = 0 := by omega
    subst hi0
    simp
  · intro ⟨h1, _⟩
    omega

/-! ### 3. Cyclic `Z/NZ` Even-Modulus Definition Split (`Def A` vs `Def B`) -/

/-- Cyclic 3-AP under Definition A: `∃ a d, 0 < d < N` with `a, (a+d)%N, (a+2d)%N ∈ A`. -/
def CycHasAP3_DefA (N : Nat) (A : Nat → Prop) : Prop :=
  ∃ a d : Nat, a < N ∧ 0 < d ∧ d < N ∧
    A a ∧ A ((a + d) % N) ∧ A ((a + 2 * d) % N)

/-- Cyclic 3-AP under Definition B: additionally requires the 3 residues to be pairwise distinct! -/
def CycHasAP3_DefB (N : Nat) (A : Nat → Prop) : Prop :=
  ∃ a d : Nat, a < N ∧ 0 < d ∧ d < N ∧
    a ≠ (a + d) % N ∧ a ≠ (a + 2 * d) % N ∧ (a + d) % N ≠ (a + 2 * d) % N ∧
    A a ∧ A ((a + d) % N) ∧ A ((a + 2 * d) % N)

/-- **Even-Modulus Definition Split on `Z/2Z`**: The full set `{0, 1}` in `Z/2Z` has a 3-AP
    under Definition A (`a=0, d=1 -> 0, 1, 0`) but is 3-AP-free under Definition B! -/
theorem cyclic_defA_vs_defB_diverge_mod2 :
    CycHasAP3_DefA 2 (fun x => x < 2) ∧ ¬ CycHasAP3_DefB 2 (fun x => x < 2) := by
  constructor
  · exact ⟨0, 1, by omega, by omega, by omega, by omega, by decide, by decide⟩
  · rintro ⟨a, d, ha, hd0, hd2, _, hne2, _, _, _, _⟩
    have hd1 : d = 1 := by omega
    subst hd1
    have hwrap : (a + 2 * 1) % 2 = a := by omega
    exact hne2 hwrap.symm

end Neon4Erdos142
