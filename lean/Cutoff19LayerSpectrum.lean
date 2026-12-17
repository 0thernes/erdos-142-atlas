import Cutoff19LayerSites
import Cutoff19LayerUpper
import Cutoff19LayerLower
import Cutoff19Steps

/-! Exact spectrum of progression steps for each possible extended gap. -/
namespace Cutoff19Layer
open Cutoff19Steps

/-- Every positive step of a three-term progression in the word, and conversely. -/
theorem spectrum (i j d : Nat) (hd : 0 < d) :
    (∃ n, ∀ k : Fin 3, (middle i j)[n + k.val*d]? = some true) ↔
      Spec (i+j+1) i d := by
  constructor
  · rintro ⟨n, hits⟩
    apply spec_upper (i+j+1) i n d (by omega) hd
    · apply (middle_at _ _ _).mp
      simpa using hits 0
    · apply (middle_at _ _ _).mp
      simpa using hits 1
    · exact (middle_at _ _ _).mp (hits 2)
  · intro h
    obtain ⟨n, x, y, z⟩ := spec_lower (i+j+1) i d (by omega) h
    refine ⟨n, ?_⟩
    intro k
    apply (middle_at _ _ _).mpr
    match k with
    | ⟨0, _⟩ => simpa using x
    | ⟨1, _⟩ => simpa using y
    | ⟨2, _⟩ => exact z

theorem avoids_middle_iff (S : Nat → Prop) (i j : Nat) :
    Avoids S (middle i j) ↔
      ∀ d, 0 < d → S d → ¬ Spec (i+j+1) i d := by
  constructor
  · intro h d hd hs bad
    obtain ⟨n, hits⟩ := (spectrum i j d hd).mpr bad
    exact h n d hd hs hits
  · intro h n d hd hs hits
    exact h d hd hs ((spectrum i j d hd).mp ⟨n, hits⟩)

#print axioms spectrum
#print axioms avoids_middle_iff
end Cutoff19Layer
