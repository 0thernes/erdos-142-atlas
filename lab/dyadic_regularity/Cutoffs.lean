import Dyadic

/-! Finite form of the direction of monotonicity for bounded differences. -/
namespace BoundedSteps
open Shell

def Permitted (k D : ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ i, f i ≤ 1) ∧ ∀ a d : ℕ, 0 < d → d ≤ D → ∃ j < k, f (a+j*d) = 0

def attainable (k D n m : ℕ) := ∃ f, Permitted k D f ∧ count f n = m

theorem antitone {k D T n m : ℕ} (h : D ≤ T) (ht : attainable k T n m) :
    attainable k D n m := by
  obtain ⟨f,⟨hf,hap⟩,he⟩ := ht
  exact ⟨f,⟨hf,fun a d hd hD => hap a d hd (hD.trans h)⟩,he⟩

theorem five_26 {n m : ℕ} (h : attainable 5 26 n m) : attainable 5 25 n m :=
  antitone (by decide) h

end BoundedSteps
#print axioms BoundedSteps.five_26
