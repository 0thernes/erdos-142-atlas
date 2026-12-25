import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.SDiff
import Mathlib.Tactic

namespace GlobalShiftBarrier

def Avoids (D A : Finset Nat) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x < y → y-x ∉ D

/-- Any finite collection of tested positive shifts admits a large witness.
Select the least remaining point, removing it and at most one forward neighbor per shift. -/
theorem greedy_shift_bound (D S : Finset Nat) :
    ∃ A : Finset Nat, A ⊆ S ∧ Avoids D A ∧ S.card <= (D.card+1)*A.card := by
  classical
  refine S.strongInductionOn ?_
  intro S ih
  by_cases hs : S.Nonempty
  · let a := S.min' hs
    let R := insert a (D.image (fun d => a+d))
    let T := S \ R
    have ha : a ∈ S := Finset.min'_mem _ _
    have hRa : a ∈ R := Finset.mem_insert_self _ _
    have hTsub : T ⊆ S := Finset.sdiff_subset
    have haT : a ∉ T := fun h => (Finset.mem_sdiff.mp h).2 hRa
    have hTstrict : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hTsub,fun h => haT (h ▸ ha)⟩
    obtain ⟨A,hAs,havoid,hcard⟩ := ih T hTstrict
    have haA : a ∉ A := fun h => haT (hAs h)
    have hRcard : R.card <= D.card+1 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
    have hScard : S.card <= T.card+R.card := Finset.card_le_card_sdiff_add_card
    refine ⟨insert a A, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ha
      · exact hTsub (hAs hx)
    · intro x hx y hy hxy hbad
      rcases Finset.mem_insert.mp hx with rfl | hx
      · rcases Finset.mem_insert.mp hy with rfl | hy
        · omega
        · have hyR : y ∈ R := Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨y-a,hbad,by omega⟩)
          exact (Finset.mem_sdiff.mp (hAs hy)).2 hyR
      · rcases Finset.mem_insert.mp hy with rfl | hy
        · have hmin : a <= x := Finset.min'_le _ _ (hTsub (hAs hx))
          omega
        · exact havoid x hx y hy hxy hbad
    · rw [Finset.card_insert_of_notMem haA, Nat.mul_add, Nat.mul_one]
      omega
  · have h : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    subst S
    exact ⟨∅,by simp,by simp [Avoids],by simp⟩

/-- A bounded collection of tested shifts cannot force a cardinality smaller than this ratio. -/
theorem interval_shift_bound (D : Finset Nat) (N : Nat) :
    ∃ A : Finset Nat, A ⊆ Finset.range N ∧ Avoids D A ∧ N <= (D.card+1)*A.card := by
  obtain ⟨A,hA,havoid,hcard⟩ := greedy_shift_bound D (Finset.range N)
  exact ⟨A,hA,havoid,by simpa using hcard⟩

/-- The exact integer obstruction to a proposed universal upper bound M. -/
theorem required_shift_count (D : Finset Nat) (N M : Nat)
    (h : ∀ A : Finset Nat, A ⊆ Finset.range N → Avoids D A → A.card <= M) :
    N <= (D.card+1)*M := by
  obtain ⟨A,hA,havoid,hcard⟩ := interval_shift_bound D N
  exact hcard.trans (Nat.mul_le_mul_left _ (h A hA havoid))

#print axioms greedy_shift_bound
#print axioms interval_shift_bound
#print axioms required_shift_count
end GlobalShiftBarrier

