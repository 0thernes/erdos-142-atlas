import Cycle54Bridge
import Cycle54Tail8
import Cycle54Tail12
import Cycle54Tail15

/-! Exact cardinality for the period-54, four-term problem. -/
namespace Cycle54
open Cutoff27Period35 Cutoff27Period54

/-- At cutoff 27 or larger up to 53, no legal support contains 19 sites. -/
theorem cap54 {D : Nat} (lo : 27 ≤ D) (hi : D ≤ 53) {s : List Nat}
    (h : CyclicAt 54 D s) : s.length ≤ 18 := by
  apply Nat.le_of_not_gt
  intro many
  obtain ⟨t, ht, β, hβ⟩ := rooted_model ((period54_cutoff_equiv lo hi s).mp h) many
  simp only [orbitTails, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact exclude8 β hβ
  · exact exclude12 β hβ
  · exact exclude15 β hβ

/-- The maximum is attained. The cutoff does not range over multiples of 54. -/
theorem exact54 {D : Nat} (lo : 27 ≤ D) (hi : D ≤ 53) :
    (∀ s, CyclicAt 54 D s → s.length ≤ 18) ∧
    (∃ s, CyclicAt 54 D s ∧ s.length = 18) := by
  have legal := (period54_cutoff_equiv (D := 53) (by decide) (by decide) witness54).mp
    witness54_attains.1
  exact ⟨fun _ h => cap54 lo hi h,
    witness54, (period54_cutoff_equiv lo hi witness54).mpr legal, witness54_attains.2⟩

#print axioms exact54
end Cycle54
