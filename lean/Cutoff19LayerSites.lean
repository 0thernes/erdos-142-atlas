import Cutoff19LayerSpecBase

/-! Occupied sites of the words with one stretched gap. -/
namespace Cutoff19Layer

private theorem app_sites (v w : List Bool) (n : Nat) :
    (v ++ w)[n]? = some true ↔
      v[n]? = some true ∨ ∃ k, n = v.length + k ∧ w[k]? = some true := by
  by_cases h : n < v.length
  · rw [List.getElem?_append_left h]
    exact ⟨Or.inl, fun e => e.elim id (by rintro ⟨k,hk,_⟩; omega)⟩
  rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (by omega : v.length ≤ n)]
  constructor
  · exact fun e => Or.inr ⟨n-v.length, by omega, e⟩
  · rintro (bad | ⟨k,hk,e⟩)
    · contradiction
    rwa [show n - v.length = k by omega]

private theorem t_at (n : Nat) : T[n]? = some true ↔ Residue n := by
  rw [Erdos142Patched.CutoffWindow.periodic_at]
  by_cases hn : n < 14
  · simp [Cutoff19Plateau.residues, Nat.mod_eq_of_lt (by omega : n < 27), hn, Residue]
  · unfold Residue
    omega

private theorem x_at (n : Nat) :
    X[n]? = some true ↔ ∃ x, n = 13+x ∧ Residue x := by
  rw [app_sites]
  have absent : (Z 13)[n]? ≠ some true := by
    by_cases h : n < (Z 13).length
    · rw [List.getElem?_eq_getElem h]
      unfold Z at h ⊢
      rw [List.getElem_replicate]
      simp
    · rw [List.getElem?_eq_none (by omega)]
      simp
  simp only [absent, false_or, t_at, show (Z 13).length = 13 by decide]

private theorem stack_at (v : List Bool) (q n : Nat) :
    (v ++ copies X q)[n]? = some true ↔
      v[n]? = some true ∨ ∃ a x : Nat, a < q ∧ Residue x ∧ n = v.length + 27*a + 13 + x := by
  induction q with
  | zero => simp [copies]
  | succ q ih =>
    rw [copies, ← List.append_assoc, app_sites, ih, List.length_append, copies_length, x_len]
    constructor
    · rintro ((h | ⟨a,x,ha,hx,hn⟩) | ⟨k,hk,e⟩)
      · exact Or.inl h
      · exact Or.inr ⟨a,x,by omega,hx,hn⟩
      obtain ⟨x,ex,hx⟩ := (x_at k).mp e
      exact Or.inr ⟨q,x,by omega,hx,by omega⟩
    · rintro (h | ⟨a,x,ha,hx,hn⟩)
      · exact Or.inl (Or.inl h)
      by_cases he : a < q
      · exact Or.inl (Or.inr ⟨a,x,he,hx,hn⟩)
      exact Or.inr ⟨13+x, by omega, (x_at _).mpr ⟨x,rfl,hx⟩⟩

theorem standard_at (i n : Nat) :
    (standard i)[n]? = some true ↔ ∃ a x : Nat, a ≤ i ∧ Residue x ∧ n = 27*a+x := by
  rw [standard, stack_at, t_at, t_len]
  constructor
  · rintro (h | ⟨a,x,ha,hx,hn⟩)
    · exact ⟨0,n,by omega,h,by omega⟩
    exact ⟨a+1,x,by omega,hx,by omega⟩
  · rintro ⟨a,x,ha,hx,hn⟩
    cases a with
    | zero => exact Or.inl (by rwa [show n = x by omega])
    | succ a => exact Or.inr ⟨a,x,by omega,hx,by omega⟩

/-- The single extra zero shifts all blocks strictly after block i by one site. -/
theorem middle_at (i j n : Nat) :
    (middle i j)[n]? = some true ↔ Hit (i+j+1) i n := by
  unfold Hit
  have len : (rightWord i).length = 27*i+15 := by simp [rightWord, standard, Z]; omega
  have right : (rightWord i)[n]? = some true ↔ (standard i)[n]? = some true := by
    rw [rightWord, app_sites]
    have no : ∀ k : Nat, [false][k]? ≠ some true := by intro k; cases k <;> simp
    simp [no]
  rw [middle, stack_at, len, right, standard_at]
  constructor
  · rintro (⟨a,x,ha,hx,hn⟩ | ⟨a,x,ha,hx,hn⟩)
    · exact ⟨a,x,by omega,hx,by rw [ite_eq_right (by omega)]; omega⟩
    exact ⟨i+a+1,x,by omega,hx,by rw [ite_eq_left (by omega)]; omega⟩
  · rintro ⟨a,x,ha,hx,hn⟩
    split at hn
    · exact Or.inr ⟨a-i-1,x,by omega,hx,by omega⟩
    exact Or.inl ⟨a,x,by omega,hx,by omega⟩

#print axioms middle_at

end Cutoff19Layer
