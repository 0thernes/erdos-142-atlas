import IntervalEightUpper
import IntervalEightLower

/-!
A separation across levels on the shortest ordinary interval.
All inequalities are stated after clearing denominators. The upper bound
allows signed moments. The lower witness satisfies even the positive model.
-/
set_option autoImplicit false
open Lasserre3CyclicSOS

namespace Angle16

def objective (p : Nat) (μ : Nat → Int) : Int :=
  sumList (List.range p) (fun x => μ (1 <<< x))

structure IntervalPlus (p r : Nat) (D : Int) (μ : Nat → Int) : Prop
    extends IntervalLasserre p r D μ where
  bounds : ∀ S, isSubP p S → popcountP p S ≤ 2*r → 0 ≤ μ S ∧ μ S ≤ D

theorem strict_interval_eight :
    (∃ μ, IntervalPlus 8 3 1 μ ∧ objective 8 μ = 4) ∧
    (∀ D μ, IntervalLasserre 8 3 D μ → objective 8 μ ≤ 4 * D) ∧
    (∃ μ, IntervalPlus 8 2 50000 μ ∧ objective 8 μ = 200152) ∧
    (4 : Int) * 50000 < 200152 := by
  have ht := l3_attained_interval8 3
  refine ⟨⟨indicator 27, ⟨ht.1, ?_⟩, ht.2⟩, l3_upper_interval8,
    ⟨I8.mu, ⟨⟨by decide, rfl, I8.zero, I8.sos⟩, fun s _ _ => I8.bounds s⟩,
    I8.objective⟩, by decide⟩
  intro S _ _
  unfold indicator
  split <;> omega

/-- No shorter interval admits even a gap between unrestricted level two
    and positive level three. -/
theorem minimal_interval (n : Nat) (hn : n < 8) :
    ∃ ν, IntervalPlus n 3 1 ν ∧
      ∀ D μ, IntervalLasserre n 2 D μ → objective n μ ≤ objective n ν * D := by
  obtain ⟨hv, hb, hu⟩ := no_separation_before_eight n hn
  exact ⟨_, ⟨hv, fun s _ _ => hb s⟩, hu⟩

end Angle16

#print axioms Angle16.strict_interval_eight
#print axioms Angle16.minimal_interval
#print axioms Angle16.I8.bad_normalization_rejected
