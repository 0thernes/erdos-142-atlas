-- SPDX-License-Identifier: MIT OR Apache-2.0
-- Alexander Stephen Donahue, 2026
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

/-! Steps that force a progression to meet the zero class modulo its length. -/
namespace Grid142

/-- Every positive step feasible in [1,n] is invertible modulo h. -/
def StepOK (h n : ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → 1 + (h - 1)*d ≤ n → Nat.Coprime h d

/-- The residues of the progression permute all h classes. -/
theorem step_permutation {h d : ℕ} (hh : 0 < h) (hc : Nat.Coprime h d) (a : ℕ) :
    Function.Bijective (fun i : Fin h => (⟨(a + i.val*d)%h, Nat.mod_lt _ hh⟩ : Fin h)) := by
  let f : Fin h → Fin h := fun i => ⟨(a + i.val*d)%h, Nat.mod_lt _ hh⟩
  have inj : Function.Injective f := by
    intro i j he
    have hmod : Nat.ModEq h (a+i.val*d) (a+j.val*d) := congrArg Fin.val he
    have hmul := Nat.ModEq.add_left_cancel' a hmod
    exact Fin.ext ((Nat.ModEq.cancel_right_of_coprime hc hmul).eq_of_lt_of_lt i.isLt j.isLt)
  exact ⟨inj, Finite.surjective_of_injective inj⟩

/-- Being forced through the zero class for all starts is equivalent to StepOK.
For necessity it is enough to test a progression starting at one. -/
theorem step_iff {h n : ℕ} (hh : 2 ≤ h) :
    StepOK h n ↔ ∀ a d : ℕ, 1 ≤ a → 0 < d → a+(h-1)*d ≤ n →
      ∃ i : ℕ, i < h ∧ h ∣ a+i*d := by
  constructor
  · intro ok a d ha hd hend
    have hp : 0 < h := by omega
    obtain ⟨i, hi⟩ := (step_permutation hp (ok d hd (by omega)) a).2 ⟨0,hp⟩
    exact ⟨i.val, i.isLt, Nat.dvd_of_mod_eq_zero (congrArg Fin.val hi)⟩
  · intro hits d hd hend
    obtain ⟨i, _, hi⟩ := hits 1 d (by omega) hd hend
    have he : h.gcd d ∣ 1 + i*d := (Nat.gcd_dvd_left h d).trans hi
    have hm : h.gcd d ∣ i*d := dvd_mul_of_dvd_right (Nat.gcd_dvd_right h d) i
    exact Nat.dvd_one.mp ((Nat.dvd_add_iff_left hm).mpr he)

/-- The first bad step is exactly the least prime factor of h. -/
theorem step_threshold {h n : ℕ} (hh : 2 ≤ h) :
    StepOK h n ↔ n ≤ (h-1)*h.minFac := by
  constructor
  · intro ok
    by_contra hn
    have hp := Nat.minFac_prime (show h ≠ 1 by omega)
    have hc := ok h.minFac hp.pos (by omega)
    exact hp.coprime_iff_not_dvd.mp hc.symm (Nat.minFac_dvd h)
  · intro hn d hd hend
    apply Nat.coprime_of_lt_minFac hd.ne'
    by_contra! hl
    have he := Nat.mul_le_mul_left (h-1) hl
    omega

theorem prime_step {p n : ℕ} (hp : Nat.Prime p) (hn : n ≤ (p-1)*p) : StepOK p n := by
  rw [step_threshold hp.two_le, hp.minFac_eq]
  exact hn

#print axioms step_permutation
#print axioms step_iff
#print axioms step_threshold
#print axioms prime_step
end Grid142
