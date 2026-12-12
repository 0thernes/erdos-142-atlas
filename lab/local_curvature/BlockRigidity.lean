-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Alexander Stephen Donahue, 2026
/- Rigidity of the first p-2 complete single-hit blocks.
   The bound and separation assumptions use 1-based indexing.
   The proof uses only Lean's standard initialization modules. -/
namespace BlockRigidity

/-- Within any d consecutive blocks, two hits in different blocks have
different residues modulo d. For i < j the gap is (j-i)*p + f j - f i. -/
def Separated (p : Nat) (f : Nat → Nat) : Prop :=
  ∀ i j d : Nat, 1 ≤ i → i < j → j ≤ p-2 → j-i < d → d ≤ p-2 →
    ¬ d ∣ ((j-i)*p + f j - f i)

/-- In the absence of zero offsets, a strict drop at a pair of adjacent
blocks would have to be the complete drop p to 1. -/
theorem full_drop {p : Nat} {f : Nat → Nat}
    (hp : 7 ≤ p) (odd : p % 2 = 1)
    (bounds : ∀ i, 1 ≤ i → i ≤ p-2 → 1 ≤ f i ∧ f i ≤ p)
    (sep : Separated p f)
    {i : Nat} (hi : 1 ≤ i) (hi' : i+1 ≤ p-2) (h : f (i+1) < f i) :
    f i = p ∧ f (i+1) = 1 := by
  have u := bounds i hi (by omega)
  have v := bounds (i+1) (by omega) hi'
  let g := p + f (i+1) - f i
  have hgap : ∀ d : Nat, 2 ≤ d → d ≤ p-2 → ¬ d ∣ g := by
    intro d hd hd'
    have hn := sep i (i+1) d hi (by omega) hi' (by omega) hd'
    rw [show i+1-i = 1 by omega, Nat.one_mul] at hn
    exact hn
  have hex : ¬ (2 ≤ g ∧ g ≤ p-2) := by
    intro hg
    exact hgap g hg.1 hg.2 (Nat.dvd_refl g)
  have heven : ¬ 2 ∣ g := hgap 2 (by omega) (by omega)
  omega

/-- For odd p ≥ 7, positive nonincreasing offsets on p-2 complete blocks
with the residue window property are constant. -/
theorem prefix_rigidity {p : Nat} {f : Nat → Nat}
    (hp : 7 ≤ p) (odd : p % 2 = 1)
    (bounds : ∀ i, 1 ≤ i → i ≤ p-2 → 1 ≤ f i ∧ f i ≤ p)
    (mono : ∀ i j, 1 ≤ i → i ≤ j → j ≤ p-2 → f j ≤ f i)
    (sep : Separated p f) :
    ∀ i, 1 ≤ i → i ≤ p-2 → f i = f 1 := by
  have adjacent : ∀ i, 1 ≤ i → i+1 ≤ p-2 → f (i+1) = f i := by
    intro i hi hi'
    have hle := mono i (i+1) hi (by omega) hi'
    by_cases h : f (i+1) < f i
    · obtain ⟨hfirst, hlast⟩ := full_drop hp odd bounds sep hi hi' h
      -- A pair at distance m across the drop collides modulo p-2.
      let m := p / 2
      let a := max 1 (i+1-m)
      have ha : 1 ≤ a := by omega
      have hb : a+m ≤ p-2 := by omega
      have ha' : f a = p := by
        have hlo := mono a i ha (by omega) (by omega)
        have hhi := bounds a ha (by omega)
        omega
      have hb' : f (a+m) = 1 := by
        have hhi := mono (i+1) (a+m) (by omega) (by omega) hb
        have hlo := bounds (a+m) (by omega) hb
        omega
      have clash := sep a (a+m) (p-2) ha (by omega) hb (by omega) (by omega)
      rw [show a+m-a = m by omega, ha', hb'] at clash
      exfalso
      apply clash
      refine ⟨m, ?_⟩
      rw [Nat.mul_comm (p-2) m, Nat.mul_sub, Nat.mul_two]
      omega
    · omega
  intro i
  induction i with
  | zero => omega
  | succ i ih =>
    intro hi hi'
    by_cases hz : i = 0
    · subst i
      rfl
    · exact (adjacent i (by omega) hi').trans (ih (by omega) (by omega))

#print axioms full_drop
#print axioms prefix_rigidity
end BlockRigidity
