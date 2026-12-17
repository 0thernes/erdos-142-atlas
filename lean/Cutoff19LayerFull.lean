import Cutoff19LayerGeneral
import Cutoff19LayerSparse
import Cutoff19LayerPersistent
import Cutoff19LayerSpectrum
import Cutoff19LayerExceptional

/-! The full multiplicity whenever the weight survives, for any set of steps. -/
namespace Cutoff19Layer
open CutoffDensity Cutoff19Steps

private theorem singleton_safe (S : Nat → Prop) : Avoids S C := by
  have legal : Family 26 0 C := .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
  intro n d hd _ hits
  have h : C[n+2*d]? = some true := hits 2
  have fit : n+2*d < C.length := by
    apply Nat.lt_of_not_ge
    intro outside
    rw [List.getElem?_eq_none outside] at h
    contradiction
  rw [c_len] at fit
  exact class_legal (Nat.le_refl 26) legal n d hd (by omega) hits

/-- The admissible words can be read off from the intersection with the step
spectrum. The three persistent words and the exceptional short word are explicit. -/
theorem all_iff (S : Nat → Prop) (core : ∀ d, 0 < d → d ≤ 19 → S d) (q : Nat)
    (clean : ∀ t, 0 < t → 2*t ≤ q → ¬ S (27*t)) (w : List Bool) :
    SparseMaximizer S q w ↔ w = leftWord q ∨ w = rightWord q ∨ w = echo q ∨
      (q = 0 ∧ w = C) ∨ ∃ i j, q = i+j+1 ∧ w = middle i j ∧
        (Clear S q ∨ (OnlyCenter S q ∧ q = 2*i+1)) := by
  have base : ∀ v, Avoids S v → Admissible 3 19 v :=
    fun _ h a d hd le => h a d hd (core d hd le)
  obtain ⟨ll, rr, ee⟩ := persistent S q clean
  constructor
  · rintro ⟨len, ha, best⟩
    have ok : Family 19 q (leftWord q) := .inl rfl
    obtain ⟨l,c⟩ := dimensions ok
    have low := best _ l ll
    have high := optimal (Nat.le_refl 19) q w len (base w ha)
    have fam := classify (Nat.le_refl 19) (by decide) (start (Nat.le_refl 19))
      (peel (Nat.le_refl 19)) q w (base w ha) len (by omega)
    rcases fam with h | h | h | h | ⟨i,j,rfl,_,rfl⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr ⟨i,j,rfl,rfl,
        (exceptional S _ i).mp ((avoids_middle_iff S i j).mp ha)⟩)))
  · intro h
    have pair : Family 19 q w ∧ Avoids S w := by
      rcases h with rfl | rfl | rfl | ⟨rfl,rfl⟩ | ⟨i,j,rfl,rfl,allowed⟩
      · exact ⟨.inl rfl, ll⟩
      · exact ⟨.inr (.inl rfl), rr⟩
      · exact ⟨.inr (.inr (.inl rfl)), ee⟩
      · exact ⟨.inr (.inr (.inr (.inl ⟨rfl,rfl⟩))), singleton_safe S⟩
      · exact ⟨.inr (.inr (.inr (.inr ⟨i,j,rfl,.inl (by decide),rfl⟩))),
          (avoids_middle_iff S i j).mpr ((exceptional S _ i).mpr allowed)⟩
    obtain ⟨len,cnt⟩ := dimensions pair.1
    refine ⟨len,pair.2,?_⟩
    intro u lu au
    rw [cnt]
    exact optimal (Nat.le_refl 19) q u lu (base u au)

open Classical in
/-- Count labelled maximizers without requiring decidability or finiteness of S.
The first case handles both short lengths. The four-word case at longer
lengths occurs precisely when the central gap alone escapes exclusion. -/
theorem full_multiplicity (S : Nat → Prop) (core : ∀ d, 0 < d → d ≤ 19 → S d)
    (q : Nat) (clean : ∀ t, 0 < t → 2*t ≤ q → ¬ S (27*t)) :
    ∃ xs : List (List Bool), xs.Nodup ∧ (∀ w, w ∈ xs ↔ SparseMaximizer S q w) ∧
      xs.length = (if q ≤ 1 then 4 else if Clear S q then q+3
                   else if OnlyCenter S q then 4 else 3) := by
  by_cases clear : Clear S q
  · refine ⟨candidates 19 q, candidates_nodup _ _, ?_, ?_⟩
    · intro w
      rw [mem_candidates, all_iff S core q clean]
      simp [Family, clear]
    · rw [candidates_length]
      simp [clear]
  have long : ¬q ≤ 1 := by
    intro small
    apply clear
    intro d _ hit
    rcases hit with ⟨t,hp,hf,_⟩ | ⟨t,hp,hf,_⟩ <;> omega
  by_cases one : OnlyCenter S q
  · have saved := one
    obtain ⟨t, _, hq, _, _⟩ := saved
    refine ⟨[leftWord q, rightWord q, echo q, middle t t], center_nodup q t hq, ?_, ?_⟩
    · intro w
      rw [all_iff S core q clean]
      have nz : q ≠ 0 := by omega
      simp only [List.mem_cons, List.not_mem_nil, or_false, nz, false_and, false_or,
        clear, one, true_and]
      apply or_congr_right
      apply or_congr_right
      apply or_congr_right
      constructor
      · intro e
        exact ⟨t,t,by omega,e,hq⟩
      · rintro ⟨i,j,l,e,h⟩
        rw [show i=t by omega, show j=t by omega] at e
        exact e
    · simp [long, clear, one]
  · refine ⟨candidates 26 q, candidates_nodup _ _, ?_, ?_⟩
    · intro w
      rw [mem_candidates, all_iff S core q clean]
      simp [Family, clear, one, show q ≠ 1 by omega]
    · rw [candidates_length]
      simp [long, clear, one]

#print axioms all_iff
#print axioms full_multiplicity
end Cutoff19Layer
