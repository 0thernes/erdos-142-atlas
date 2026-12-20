-- SPDX-License-Identifier: Apache-2.0
-- Alexander Stephen Donahue, 2026.
import Universal

namespace MRST.Middle

/-- Color zero avoids p-APs. Every other color occurs at most once. -/
def ValidColoring (p k n : Nat) (f : Nat → Nat) : Prop :=
  (∀ x, 1 ≤ x → x ≤ n → f x ≤ k) ∧
  (∀ x y, 1 ≤ x → x ≤ n → 1 ≤ y → y ≤ n → f x ≠ 0 → f x = f y → x = y) ∧
  IsAPFree p n (fun x => decide (f x = 0))

def hits (n : Nat) (H : Nat → Bool) :=
  (List.range n).filter (fun i => H (i+1))

private theorem hits_len (n : Nat) (H : Nat → Bool) :
    (hits n H).length = countIcc n H := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold hits countIcc at *
    rw [listSum_range_succ,List.range_succ,List.filter_append,List.length_append,ih]
    cases h : H (n+1) <;> simp [h]

private theorem hits_mem (n : Nat) (H : Nat → Bool) (i : Nat) :
    i ∈ hits n H ↔ i < n ∧ H (i+1) = true := by
  simp [hits]

private theorem injective_labels {f : Nat → Nat} (l : List Nat) (h : l.Nodup)
    (hf : ∀ i ∈ l, ∀ j ∈ l, f i = f j → i = j) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons,List.nodup_cons]
    constructor
    · intro hit
      obtain ⟨j,hj,heq⟩ := List.mem_map.mp hit
      exact h.1 (hf j (by simp [hj]) i (by simp) heq ▸ hj)
    · exact ih h.2 (fun a ha b hb => hf a (by simp [ha]) b (by simp [hb]))

theorem coloring_iff {p k n : Nat} :
    (∃ f, ValidColoring p k n f) ↔
    (∃ H, IsAPTransversal p n H ∧ countIcc n H ≤ k) := by
  constructor
  · rintro ⟨f,hl,hi,hz⟩
    let H := fun x => !decide (f x = 0)
    refine ⟨H,(isAPFree_iff_compl_transversal p n _).mp hz,?_⟩
    let label := fun i => f (i+1) - 1
    have label_info (i) (h : i ∈ hits n H) : i+1 ≤ n ∧ 0 < f (i+1) ∧ f (i+1) ≤ k := by
      obtain ⟨h₀,h₁⟩ := (hits_mem _ _ _).mp h
      simp [H] at h₁
      exact ⟨by omega,by omega,hl _ (by omega) (by omega)⟩
    have hn : (hits n H).Nodup := List.Pairwise.filter _ List.nodup_range
    have hd : ((hits n H).map label).Nodup := by
      apply injective_labels _ hn
      intro i hii j hj heq
      have ai := label_info _ hii
      have aj := label_info _ hj
      unfold label at heq
      have := hi (i+1) (j+1) (by omega) ai.1 (by omega) aj.1 (by omega) (by omega)
      omega
    have hs : (hits n H).map label ⊆ List.range k := by
      intro a ha
      obtain ⟨i,hii,rfl⟩ := List.mem_map.mp ha
      have := label_info i hii
      unfold label
      exact List.mem_range.mpr (by omega)
    simpa only [List.length_map,List.length_range,hits_len] using hd.length_le_of_subset hs
  · rintro ⟨H,htr,hc⟩
    let l := hits n H
    let f := fun x => if H x then l.idxOf (x-1)+1 else 0
    have idx (x) (h1 : 1 ≤ x) (hn : x ≤ n) (hx : H x = true) :
        l.idxOf (x-1) < l.length :=
      List.idxOf_lt_length_iff.mpr ((hits_mem _ _ _).mpr ⟨by omega,by rwa [Nat.sub_add_cancel h1]⟩)
    refine ⟨f,?_,?_,?_⟩
    · intro x h1 hn
      unfold f
      cases hx : H x
      · simp
      · have := idx x h1 hn hx
        have hl : l.length = countIcc n H := hits_len _ _
        simp only [↓reduceIte]
        omega
    · intro x y hx hxn hy hyn hx0 eq
      have ax : H x = true := by cases h : H x <;> simp_all [f]
      have ay : H y = true := by cases h : H y <;> simp_all [f]
      simp only [f,ax,ay,↓reduceIte,Nat.add_right_cancel_iff] at eq
      have a := List.getElem_idxOf (idx x hx hxn ax)
      have b := List.getElem_idxOf (idx y hy hyn ay)
      have ab : x-1 = y-1 := by rw [← a,← b]; congr 1
      omega
    · intro a d hd ha he
      obtain ⟨i,hi,hit⟩ := htr a d hd ha he
      exact ⟨i,hi,by simp [f,hit]⟩

theorem mixedOfBounds {p n : Nat}
    (lower : ∃ H, IsAPTransversal p (p*(p-1)+2) H ∧ countIcc (p*(p-1)+2) H = p+1)
    (upperBound : ∀ H, IsAPTransversal p (p*(p-1)+3) H → p+2 ≤ countIcc (p*(p-1)+3) H) :
    (∃ f, ValidColoring p (p+1) n f) ↔ n < p*(p-1)+3 := by
  constructor
  · intro h
    obtain ⟨H,ht,hs⟩ := coloring_iff.mp h
    apply Classical.byContradiction
    intro hbad
    have hle : p*(p-1)+3 ≤ n := by omega
    have hh := upperBound H (fun a d hd ha he =>
      ht a d hd ha (Nat.le_trans he hle))
    have hmono : countIcc (p*(p-1)+3) H ≤ countIcc n H := by
      clear h ht hs hbad
      induction hle with
      | refl => exact Nat.le_refl _
      | @step m h ih =>
        unfold countIcc at *
        rw [listSum_range_succ m]
        exact Nat.le_trans ih (Nat.le_add_right _ _)
    omega
  · intro hlt
    obtain ⟨H,ht,hs⟩ := lower
    obtain ⟨f,hl,hi,hz⟩ := coloring_iff.mpr ⟨H,ht,Nat.le_of_eq hs⟩
    exact ⟨f,fun x ha hb => hl x ha (by omega),
      fun x y ha hb hc hd => hi x y ha (by omega) hc (by omega),
      fun a d hd ha he => hz a d hd ha (by omega)⟩

theorem mixedEleven (n : Nat) : (∃ f, ValidColoring 11 12 n f) ↔ n < 113 :=
  mixedOfBounds (p:=11) Eleven.threshold.1 Eleven.upper

#print axioms mixedEleven
#print axioms coloring_iff
#print axioms mixedOfBounds
end MRST.Middle
