-- SPDX-License-Identifier: Apache-2.0
import Collinear
import Triangle

namespace R7

open scoped Classical

/-- Every reducible subset of the affine plane of order seven has at most
nineteen points, including subsets specified by arbitrary predicates. -/
theorem upper (A : Pt → Prop) (hA : Reducible A) :
    (Finset.univ.filter A).card ≤ 19 := by
  by_contra h
  have high : 20 ≤ (Finset.univ.filter A).card := by omega
  obtain ⟨B, he, hr, h0, h1, f0, f1, p, hp, pos, fp⟩ := normalize A hA high
  have bound : (Finset.univ.filter B).card ≤ 19 := by
    rcases pos with rfl | ⟨c, hc, hc', rfl⟩
    · exact triangle B hr h0 h1 hp f0 f1 fp
    · exact collinear B hr h0 h1 f0 f1 c hc hc' hp fp
  exact h (he ▸ bound)

/-- The exact value M(7,2) combines a universal bound with an attaining set. -/
theorem maximumCardinality :
    (∀ A : Finset Pt, Reducible (fun x => x ∈ A) → A.card ≤ 19) ∧
    (∃ A : Finset Pt, A.card = 19 ∧ Reducible (fun x => x ∈ A)) := by
  refine ⟨?_, witness⟩
  intro A hA
  simpa using upper (fun x => x ∈ A) hA

end R7

#print axioms R7.upper
#print axioms R7.maximumCardinality
