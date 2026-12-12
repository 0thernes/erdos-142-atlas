-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Alexander Stephen Donahue, 2026. Based on the collaborative SlotBound library.
import Six
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
namespace SlotBound.Lift

variable {α β : Type}

private theorem keys (xs : List α) (f : α → Int) :
    ∃ ks : List Int, ks.Nodup ∧ (∀ x ∈ xs, f x ∈ ks) ∧ ∀ z ∈ ks, ∃ x ∈ xs, f x = z := by
  induction xs with
  | nil => exact ⟨[], by simp⟩
  | cons x xs ih =>
    obtain ⟨ks,nd,all,used⟩ := ih
    by_cases e : f x ∈ ks
    · refine ⟨ks,nd,?_,?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | h
        · exact e
        exact all y h
      · intro z hz
        obtain ⟨y,hy,ey⟩ := used z hz
        exact ⟨y, List.mem_cons_of_mem x hy, ey⟩
    · refine ⟨f x :: ks, List.nodup_cons.mpr ⟨e,nd⟩,?_,?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | h
        · simp
        exact List.mem_cons_of_mem _ (all y h)
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | h
        · exact ⟨x,by simp,rfl⟩
        obtain ⟨y,hy,ey⟩ := used z h
        exact ⟨y, List.mem_cons_of_mem x hy, ey⟩

private theorem weighted (xs : List α) (ys : List β) (f : α → Int) (g : β → Int)
    (p q : Nat) (ks : List Int)
    (h : ∀ z ∈ ks, p * (part xs f z).length < q * (part ys g z).length) :
    p * (glue ks xs id f).length + ks.length ≤ q * (glue ks ys id g).length := by
  have one {δ : Type} (a : Int) (l : List Int) (s : List δ) (u : δ → Int) :
      (glue (a::l) s id u).length = (part s u a).length + (glue l s id u).length := by
    have e : glue (a::l) s id u = ((part s u a).map fun y => (a,y)) ++ glue l s id u := by
      simp [glue, box, part, List.filter_map, Function.comp_def, eq_comm]
    rw [e, List.length_append, List.length_map]
  induction ks with
  | nil => simp [glue,box]
  | cons a l ih =>
    have first := h a (by simp)
    have rest := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    rw [one,one,List.length_cons,Nat.mul_add,Nat.mul_add]
    omega

/-- At least one occupied slice has no greater relative supply of tokens
    than the entire family. The tokens need not all index occupied slices. -/
theorem goodSlice {xs : List α} {ys : List β} (nx : xs.Nodup) (ny : ys.Nodup)
    (f : α → Int) (g : β → Int) (pos : 0 < xs.length) :
    ∃ z, 0 < (part xs f z).length ∧
      xs.length * (part ys g z).length ≤ ys.length * (part xs f z).length := by
  obtain ⟨ks,nd,cov,used⟩ := keys xs f
  obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos pos
  have kp := List.length_pos_of_mem (cov x hx)
  have low : xs.length ≤ (glue ks xs id f).length := by
    apply coding nx _ (fun x => (f x,x))
    · exact fun a ha => memGlue.mpr ⟨⟨cov a ha,ha⟩,rfl⟩
    · exact fun a _ b _ eq => (Prod.mk.inj eq).2
  have high : (glue ks ys id g).length ≤ ys.length := by
    apply coding (ndGlue nd ny id g) _ Prod.snd
    · exact fun p hp => (memGlue.mp hp).1.2
    · rintro ⟨a,b⟩ h ⟨c,d⟩ k eq
      change b = d at eq
      subst d
      exact Prod.ext ((memGlue.mp h).2.trans (memGlue.mp k).2.symm) rfl
  apply Classical.byContradiction
  intro no
  have bad (z) (hz : z ∈ ks) :
      ys.length * (part xs f z).length < xs.length * (part ys g z).length := by
    obtain ⟨u,hu,eu⟩ := used z hz
    exact Nat.lt_of_not_le fun e => no ⟨z,List.length_pos_of_mem (memPart.mpr ⟨hu,eu⟩),e⟩
  have w := weighted xs ys f g ys.length xs.length ks bad
  have a := Nat.mul_le_mul_left ys.length low
  have b := Nat.mul_le_mul_left xs.length high
  rw [Nat.mul_comm ys.length xs.length] at a
  omega

theorem nodupImage {xs : List α} (nd : xs.Nodup) (f : α → β)
    (one : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x=y) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.nodup_cons] at nd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih nd.2 (fun u hu v hv => one u (by simp [hu]) v (by simp [hv]))⟩
    intro e
    obtain ⟨y,hy,he⟩ := List.mem_map.mp e
    have eq := one y (by simp [hy]) a (by simp) he
    exact nd.1 (eq ▸ hy)

#print axioms goodSlice
end SlotBound.Lift
