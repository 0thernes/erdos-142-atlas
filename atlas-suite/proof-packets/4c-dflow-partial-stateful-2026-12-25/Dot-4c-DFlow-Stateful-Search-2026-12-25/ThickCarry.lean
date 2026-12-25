import Lean

namespace ThickCarry

theorem fine_residual_range (L t : Int) (hL : 2 ≤ L) :
    (∃ x y z : Int, 0 ≤ x ∧ x < L ∧ 0 ≤ y ∧ y < L ∧ 0 ≤ z ∧ z < L ∧
      x + z - 2*y = t) ↔ -2*(L-1) ≤ t ∧ t ≤ 2*(L-1) := by
  constructor
  · intro h
    rcases h with ⟨x,y,z,hx,hx',hy,hy',hz,hz',ht⟩
    omega
  · intro h
    by_cases ht : 0 ≤ t
    · by_cases hsmall : t < L
      · exact ⟨t,0,0,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
      · exact ⟨L-1,0,t-(L-1),by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
    · let y := (-t+1)/2
      let x := t+2*y
      refine ⟨x,y,0,?_,?_,?_,?_,?_,?_,?_⟩ <;> (try dsimp [x,y]) <;> omega

theorem coarse_interval_large (L d c : Int) (hL : 3 ≤ L)
    (hc0 : -1 ≤ c) (hc1 : c ≤ 1) :
    (-2*(L-1) ≤ L*d-c ∧ L*d-c ≤ 2*(L-1)) ↔ -1 ≤ d ∧ d ≤ 1 := by
  constructor
  · intro h
    constructor
    · by_cases hh : -1 ≤ d
      · exact hh
      · have hh2 : d ≤ -2 := by omega
        have hp := Int.mul_le_mul_of_nonneg_left hh2 (by omega : 0 ≤ L)
        have hp' : L*d ≤ -2*L := by simpa only [Int.mul_comm L (-2)] using hp
        omega
    · by_cases hh : d ≤ 1
      · exact hh
      · have hh2 : 2 ≤ d := by omega
        have hp := Int.mul_le_mul_of_nonneg_left hh2 (by omega : 0 ≤ L)
        have hp' : 2*L ≤ L*d := by simpa only [Int.mul_comm L 2] using hp
        omega
  · intro h
    have hh : d = -1 ∨ d = 0 ∨ d = 1 := by omega
    rcases hh with hh | hh | hh <;> subst d <;> simp <;> omega

theorem robust_adjustment (B w v c cp e : Int)
    (hc0 : -1 ≤ c) (hc1 : c ≤ 1)
    (he0 : -1 ≤ e) (he1 : e ≤ 1)
    (h : 2*(w-v)=B*cp+e) :
    -2 ≤ (w-c-e)-w ∧ (w-c-e)-w ≤ 2 ∧
    c + (w-c-e) + w - 2*v = B*cp := by omega

theorem l2_counterexample :
    ¬ (-2*(2-1 : Int) ≤ 2*1-(-1) ∧ 2*1-(-1) ≤ 2*(2-1)) := by decide

theorem binary_root_lower : 15213^3 < 15213*10000^2+2*10000^3 := by decide
theorem binary_root_upper : 15214*10000^2+2*10000^3 < 15214^3 := by decide
theorem binary_root_above_sqrt2 : 2*10000^2 < 15213^2 := by decide

#print axioms fine_residual_range
#print axioms coarse_interval_large
#print axioms robust_adjustment
#print axioms l2_counterexample
#print axioms binary_root_lower
#print axioms binary_root_upper
#print axioms binary_root_above_sqrt2
end ThickCarry
