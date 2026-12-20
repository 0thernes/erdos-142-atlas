/-
  The six-term progression convention in the correction to P1 and P3.
  Lean 4.35.0, core only. All starts and steps are residues modulo 8.
-/
namespace PeriodEight

def chosen : List Nat := [1, 2, 3, 5, 6, 7]

def terms (a d : Fin 8) : List Nat :=
  (List.range 6).map fun i => (a.val + i * d.val) % 8

def inside (a d : Fin 8) : Bool := (terms a d).all chosen.contains

theorem cardinality : chosen.eraseDups.length = 6 ∧ chosen.all (· < 8) = true := by
  decide

theorem above_two_thirds : 3 * chosen.eraseDups.length > 2 * 8 := by
  decide

/-- Each contained progression repeats a residue, even when the step is nonzero. -/
theorem no_distinct_six :
    ∀ a d : Fin 8, inside a d = true → (terms a d).eraseDups.length < 6 := by
  decide

/-- The stronger nonzero-step rule excludes this same set. -/
theorem nonzero_step_six :
    inside ⟨1, by decide⟩ ⟨4, by decide⟩ = true ∧
    terms ⟨1, by decide⟩ ⟨4, by decide⟩ = [1, 5, 1, 5, 1, 5] := by
  decide

#print axioms cardinality
#print axioms above_two_thirds
#print axioms no_distinct_six
#print axioms nonzero_step_six

end PeriodEight
