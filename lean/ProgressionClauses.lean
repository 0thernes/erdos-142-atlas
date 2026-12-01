import Erdos142Patched

namespace Erdos142Sat

open Erdos142Patched

/-- A row lists the DIMACS numbers of literals that will all be negated.
The start is zero-based; variable v+1 selects site v. -/
def row (k a d : Nat) : List Nat :=
  (List.range k).map fun i => a + i * d + 1

/-- Enumerate the progression clauses in difference then start order.
Each start keeps the final site inside the interval [0,n). -/
def rows (k n : Nat) : List (List Nat) :=
  (List.range n).flatMap fun step =>
    let d := step + 1
    (List.range (n - (k - 1) * d)).map fun a => row k a d

/-- A clause of negative literals holds when at least one named site is absent. -/
def satisfies (S : List Nat) (clauses : List (List Nat)) : Prop :=
  ∀ C ∈ clauses, ∃ v ∈ C, v - 1 ∉ S

/-- For every interval and k≥2, the enumerated negative clauses hold precisely
on the subsets containing no nonconstant k-term progression. -/
theorem satisfies_rows_iff_apFree {k n : Nat} (hk : 2 ≤ k) (S : List Nat)
    (hbound : ∀ x ∈ S, x < n) :
    satisfies S (rows k n) ↔ APFreeList k S := by
  classical
  constructor
  · intro h a d hd hterms
    have hlast := hbound _ (hterms (k-1) (by omega))
    have h1 := hbound _ (hterms 1 (by omega))
    simp only [Nat.one_mul] at h1
    have hrow : row k a d ∈ rows k n := by
      apply List.mem_flatMap.mpr
      refine ⟨d-1, List.mem_range.mpr (by omega), ?_⟩
      have hstep : d-1+1=d := by omega
      simp only [hstep]
      exact List.mem_map.mpr ⟨a, List.mem_range.mpr (by omega), rfl⟩
    obtain ⟨v, hmem, hmissing⟩ := h _ hrow
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hmem
    exact hmissing (by simpa using hterms i (List.mem_range.mp hi))
  · intro h C hC
    obtain ⟨step, _, hmap⟩ := List.mem_flatMap.mp hC
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hmap
    by_cases hx : ∃ v ∈ row k a (step+1), v - 1 ∉ S
    · exact hx
    · exfalso
      apply h a (step+1) (by omega)
      intro i hi
      have hmem : a + i * (step+1) + 1 ∈ row k a (step+1) :=
        List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
      exact Classical.byContradiction fun hm => hx ⟨_, hmem, by simpa using hm⟩

/-- Without the domain hypothesis an empty interval misses progressions outside it. -/
theorem outside_interval_counterexample :
    satisfies [0, 1] (rows 2 0) ∧ ¬ APFreeList 2 [0,1] := by
  constructor
  · simp [satisfies, rows]
  · intro h
    apply h 0 1 (by decide)
    intro i hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> decide

#print axioms outside_interval_counterexample
#print axioms satisfies_rows_iff_apFree

end Erdos142Sat
