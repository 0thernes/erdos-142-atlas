import Cap27

namespace Cap27
open Cutoff27Period35

def witness : List Nat := [0,1,3,5,6,8,12,16,22,23,25]

theorem witness_attains : CyclicAt 27 26 witness ∧ witness.length = 11 := by
  have h : ∀ a : Fin 27, ∀ d : Fin 26,
      ¬ ∀ i : Fin 4, (a.val + i.val*(d.val+1))%27 ∈ witness := by decide +kernel
  refine ⟨⟨by decide, by decide, ?_⟩, rfl⟩
  intro a d hd hle
  simpa only [show d - 1 + 1 = d by omega] using h a ⟨d-1, by omega⟩

theorem exact27 {D : Nat} (lo : 13 ≤ D) (hi : D ≤ 26) :
    (∀ s, CyclicAt 27 D s → s.length ≤ 11) ∧
    CyclicAt 27 D witness ∧ witness.length = 11 := by
  obtain ⟨w, card⟩ := witness_attains
  exact ⟨fun s h => bound s ⟨h.1, h.2.1,
    fun a d hd le => h.2.2 a d hd (Nat.le_trans le lo)⟩, ⟨w.1, w.2.1,
    fun a d hd le => w.2.2 a d hd (Nat.le_trans le hi)⟩, card⟩

#print axioms witness_attains
#print axioms exact27
end Cap27
