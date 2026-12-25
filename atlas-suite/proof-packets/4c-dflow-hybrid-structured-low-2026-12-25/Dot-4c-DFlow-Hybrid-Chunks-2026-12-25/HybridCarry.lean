import Lean
namespace HybridCarry
theorem offset_gate (L D e : Int) (hL : 4 ≤ L)
    (he0 : -2 ≤ e) (he1 : e ≤ 2) :
    (-2*(L-1) ≤ L*D+e ∧ L*D+e ≤ 2*(L-1)) ↔
    ((-1 ≤ D ∧ D ≤ 1) ∨ (D=2 ∧ e = -2) ∨ (D = -2 ∧ e=2)) := by
  constructor
  · intro h
    have hlo : -2 ≤ D := by
      by_cases hd : -2 ≤ D
      · exact hd
      · have hh : D ≤ -3 := by omega
        have hm := Int.mul_le_mul_of_nonneg_left hh (by omega : 0 ≤ L)
        have hm' : L*D ≤ -3*L := by simpa only [Int.mul_comm L (-3)] using hm
        omega
    have hhi : D ≤ 2 := by
      by_cases hd : D ≤ 2
      · exact hd
      · have hh : 3 ≤ D := by omega
        have hm := Int.mul_le_mul_of_nonneg_left hh (by omega : 0 ≤ L)
        have hm' : 3*L ≤ L*D := by simpa only [Int.mul_comm L 3] using hm
        omega
    by_cases hmid : -1 ≤ D ∧ D ≤ 1
    · exact Or.inl hmid
    · have hd : D=2 ∨ D = -2 := by omega
      rcases hd with hd | hd
      · subst D
        simp only [Int.mul_comm L 2] at h
        exact Or.inr (Or.inl ⟨rfl,by omega⟩)
      · subst D
        simp only [Int.mul_comm L (-2)] at h
        exact Or.inr (Or.inr ⟨rfl,by omega⟩)
  · intro h
    rcases h with hmid | ⟨hd,he⟩ | ⟨hd,he⟩
    · have hd : D = -1 ∨ D=0 ∨ D=1 := by omega
      rcases hd with hd | hd | hd <;> subst D <;> simp <;> omega
    · subst D; subst e
      simp only [Int.mul_comm L 2]
      omega
    · subst D; subst e
      simp only [Int.mul_comm L (-2)]
      omega
#print axioms offset_gate
end HybridCarry
