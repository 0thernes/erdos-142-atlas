-- SPDX-License-Identifier: Apache-2.0 OR MIT
import PathBound

set_option autoImplicit false
namespace SlotBound

/-- Retain exactly one representative of every value on a list. -/
private theorem representatives {α : Type} (u : α → Int) (ys : List α) :
    ∃ t : List α, t.Sublist ys ∧ (∀ y ∈ ys, u y ∈ t.map u) ∧
      ∀ x ∈ t, ∀ y ∈ t, u x = u y → x = y := by
  induction ys with
  | nil => exact ⟨[], List.Sublist.refl _, by simp, by simp⟩
  | cons a ys ih =>
    obtain ⟨t,st,cover,uniq⟩ := ih
    by_cases h : u a ∈ t.map u
    · refine ⟨t, st.cons a, ?_, uniq⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact h
      · exact cover y hy
    · refine ⟨a::t, st.cons_cons a, ?_, ?_⟩
      · intro y hy
        rw [List.map_cons, List.mem_cons]
        rcases List.mem_cons.mp hy with rfl|hy
        · exact .inl rfl
        · exact .inr (cover y hy)
      · intro x hx y hy eq
        rcases List.mem_cons.mp hx with rfl|hx1 <;> rcases List.mem_cons.mp hy with rfl|hy1
        · rfl
        · exact (h (List.mem_map.mpr ⟨y,hy1,eq.symm⟩)).elim
        · exact (h (List.mem_map.mpr ⟨x,hx1,eq⟩)).elim
        · exact uniq x hx1 y hy1 eq

/-- A shared scalar takes few values after restricting to a dense sublist.
    The left and right labels jointly determine the original row. -/
theorem compress {α β γ : Type} [DecidableEq β] (xs : List α) (nd : xs.Nodup)
    (L : List β) (R : List γ) (f : α → β) (g : α → γ) (u : α → Int)
    (pos : 0 < xs.length) (hf : ∀ x ∈ xs, f x ∈ L) (hg : ∀ x ∈ xs, g x ∈ R)
    (fl : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → u x = u y)
    (gr : ∀ x ∈ xs, ∀ y ∈ xs, g x = g y → u x = u y)
    (inj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → g x = g y → x = y) :
    ∃ (ys : List α) (U : List Int), ys.Sublist xs ∧ xs.length ≤ 2 * ys.length ∧
      xs.length * U.length ≤ 4 * L.length * R.length ∧ ∀ y ∈ ys, u y ∈ U := by
  have hL : 0 < L.length := by
    cases xs with
    | nil => simp at pos
    | cons x ys => exact List.length_pos_of_mem (hf x (by simp))
  obtain ⟨ys,sy,ly,dy⟩ := heavy f f L L L.length hL rfl rfl xs hf hf
  obtain ⟨t,st,cover,uniq⟩ := representatives u ys
  refine ⟨ys,t.map u,sy,ly,?_,cover⟩
  rw [List.length_map]
  apply Nat.le_trans (grow t ys f f xs.length (4*L.length) (fun x hx => (dy x (st.subset hx)).1))
  apply Nat.mul_le_mul_left
  have ny := nd.sublist sy
  apply coding (ndGlue (ny.sublist st) ny f f) R (fun z => g z.2)
  · intro p hp
    exact hg _ (sy.subset (memGlue.mp hp).1.2)
  · rintro ⟨x,y⟩ h ⟨z,w⟩ k e
    obtain ⟨⟨hx,hy⟩,ex⟩ := memGlue.mp h
    obtain ⟨⟨hz,hw⟩,ez⟩ := memGlue.mp k
    have xy := fl _ (sy.subset (st.subset hx)) _ (sy.subset hy) ex
    have zw := fl _ (sy.subset (st.subset hz)) _ (sy.subset hw) ez
    have yw := gr _ (sy.subset hy) _ (sy.subset hw) e
    have xz := uniq x hx z hz (xy.trans (yw.trans zw.symm))
    subst z
    exact Prod.ext rfl (inj _ (sy.subset hy) _ (sy.subset hw) (ex.symm.trans ez) e)

#print axioms compress
end SlotBound
