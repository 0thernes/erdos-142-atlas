import FormulaAudit
import GrokFV142Variants

/-! Statement-level audit for findings S03, S06, S13, S19, S20 and GR129.
Imports use the pinned Mathlib proof harness and the original upstream
interval maximum. None of these results uses a conjectural bound on it. -/
namespace HistoricalFindings

open Asymptotics Filter

theorem equivalent_candidate_eventually_positive (k : ℕ) (f : ℕ → ℝ)
    (h : (fun n => (Set.IsAPOfLengthFree.maxCard k n : ℝ)) ~[atTop] f) :
    ∀ᶠ n in atTop, 0 < f n := by
  apply h.symm.eventually_pos
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact_mod_cast Erdos142FormulaAudit.maxCard_pos hn k

/-- A natural-number progression with at least two distinct members has
positive common difference, even when zero belongs to the ground set. -/
theorem natural_step_positive {s : Set ℕ} {k a d : ℕ} (hk : 2 ≤ k)
    (h : s.IsAPOfLengthWith k a d) : 0 < d := by
  by_contra! zero
  have hd : d = 0 := by omega
  subst d
  have sub : s ⊆ {a} := by
    rw [h.2]
    rintro _ ⟨i, _, rfl⟩
    simp
  have card : (k : ℕ∞) ≤ 1 := by
    rw [← h.1]
    exact (Set.encard_mono sub).trans (by simp)
  have : k ≤ 1 := by exact_mod_cast card
  omega

/-- Reversing an integer progression preserves its occupied set and negates
its step. This also applies when its sites include negative integers. -/
theorem integer_step_reversal (a d : ℤ) (k : ℕ) :
    Set.range (fun i : Fin (k+1) => a+(i.val : ℤ)*d) =
    Set.range (fun i : Fin (k+1) => a+(k : ℤ)*d+(i.val : ℤ)*(-d)) := by
  ext x
  constructor <;> rintro ⟨i, rfl⟩ <;>
    refine ⟨⟨k-i.val, by omega⟩, ?_⟩ <;>
    dsimp <;> rw [Nat.cast_sub (by omega : i.val ≤ k)] <;> ring

/-- Exact identification, including N=0, of the actual formal-conjectures
extremal function on [1,N] and Mathlib's Roth number on [0,N). -/
theorem maxCard_three_eq_rothNumberNat (N : ℕ) :
    Set.IsAPOfLengthFree.maxCard 3 N = rothNumberNat N := by
  change FV142B.maxCard 3 N = _
  rw [FV142B.maxCard_eq_extremalNumber (by decide : 2 ≤ 3)]
  apply le_antisymm _ (GrokFV.le_extremalNumber_three N)
  classical
  unfold FV142B.OAI.extremalNumber
  apply Finset.sup_le
  intro S hS
  rw [Finset.mem_filter, Finset.mem_powerset] at hS
  have inside : S ⊆ Finset.Ico 1 (N+1) := fun x hx => by
    have h := Finset.mem_Icc.mp (hS.1 hx)
    exact Finset.mem_Ico.mpr ⟨h.1, by omega⟩
  have bound := (GrokFV.threeAPFree_of_apFree hS.2).le_addRothNumber inside
  simpa [addRothNumber_Ico] using bound

#print axioms equivalent_candidate_eventually_positive
#print axioms natural_step_positive
#print axioms integer_step_reversal
#print axioms maxCard_three_eq_rothNumberNat

end HistoricalFindings
