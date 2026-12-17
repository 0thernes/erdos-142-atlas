import LeanLRAT

/-!
A rooted SAT problem on the 54-cycle. Each site is its own Boolean variable.
Steps of smaller order are included even when the same site occurs twice.
-/
namespace Cycle54
open LeanLRAT

def base (t : Nat) : List Nat := [0, 1, 2, 4, 5, 7, t]

def anchors (t : Nat) : List Clause :=
  (base t).map fun x => [posLit (3*x)]

def forbidden : List Clause :=
  (List.range 54).flatMap fun a =>
    (List.range 27).map fun k =>
      (List.range 4).map fun i => negLit ((a+i*(k+1))%54)

def rootCNF (t : Nat) : List Clause :=
  anchors t ++ forbidden ++ sinzAtLeastVars (List.range 54) 19 54

/-- The site assignment extends to the sequential counter. -/
theorem model_of_rooted {t : Nat} (α : Nat → Bool)
    (rooted : ∀ x ∈ base t, 3*x < 54 ∧ α (3*x) = true)
    (free : ∀ a < 54, ∀ d, 1 ≤ d → d ≤ 27 →
      ¬ ∀ i : Fin 4, α ((a+i.val*d)%54) = true)
    (large : 19 ≤ countTrue α 54) :
    ∃ β, evalCNF β (rootCNF t) = true := by
  obtain ⟨β, same, counter⟩ := sinz_at_least_sound α 54 19 large
  refine ⟨β, ?_⟩
  rw [rootCNF, evalCNF_append, evalCNF_append, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, counter⟩
  · rw [evalCNF_iff]
    intro clause hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    obtain ⟨bound, present⟩ := rooted x hx
    rw [evalClause_iff]
    exact ⟨_, List.mem_singleton_self _, by rw [evalLit_posLit, same _ bound, present]⟩
  · rw [evalCNF_iff]
    intro clause hc
    obtain ⟨a, ha, hk⟩ := List.mem_flatMap.mp hc
    obtain ⟨k, hstep, rfl⟩ := List.mem_map.mp hk
    have small := List.mem_range.mp hstep
    have miss := free a (List.mem_range.mp ha) (k+1) (by omega) (by omega)
    rw [evalClause_iff]
    apply Classical.byContradiction
    intro none
    apply miss
    intro i
    have hm := List.mem_map_of_mem
      (f := fun j => negLit ((a+j*(k+1))%54)) (List.mem_range.mpr i.isLt)
    cases chosen : α ((a+i.val*(k+1))%54) with
    | true => rfl
    | false =>
      apply False.elim
      exact none ⟨_, hm, by
        rw [evalLit_negLit, same _ (Nat.mod_lt _ (by decide)), chosen]
        rfl⟩

#print axioms model_of_rooted
end Cycle54
