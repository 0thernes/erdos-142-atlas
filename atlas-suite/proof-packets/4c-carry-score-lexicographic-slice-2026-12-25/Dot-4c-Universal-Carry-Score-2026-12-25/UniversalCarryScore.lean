import Lean
set_option autoImplicit false
namespace UniversalCarryScore

def val4 (B x y z w : Int) : Int := x+B*y+B*B*z+B*B*B*w

theorem even_trade (k a u : Int) :
    val4 (2*k) (a+k) u a (u+1) + val4 (2*k) (a+k) (u+1) a u =
      2*val4 (2*k) a (u+1) (a+k) u := by
  unfold val4
  grind

theorem odd_adjacent_trade (k a : Int) :
    val4 (2*k+1) (a+k) a (a+1) (a+k+1) +
    val4 (2*k+1) (a+k+1) (a+1) a (a+k) =
      2*val4 (2*k+1) a (a+1) (a+k+1) (a+k) := by
  unfold val4
  grind

theorem carry_return_pos (B : Int) : B+B*(-1)=0 := by omega
theorem carry_return_neg (B : Int) : -B+B*1=0 := by omega

theorem adjacent_balance (fu fv : Int) :
    (fu+fv-2*fv)+(fv+fu-2*fu)=0 := by omega

theorem swap_closes (hx hy hz : Int) (h : hx+hz=2*hy) :
    hx+hz=hy+hy ∧ hz+hx=hy+hy := by omega

theorem narrow_delta (B x y z : Int)
    (hx0 : 0 ≤ x) (hx1 : 2*x < B)
    (hy0 : 0 ≤ y) (hy1 : 2*y < B)
    (hz0 : 0 ≤ z) (hz1 : 2*z < B) :
    -B < x+z-2*y ∧ x+z-2*y < B := by omega

theorem zero_carry (B d c : Int) (hB : 0 < B)
    (hdlo : -B < d) (hdhi : d < B) (h : d = B*c) : c=0 ∧ d=0 := by
  have hc : c=0 := by
    by_cases he : c=0
    · exact he
    · have hcases : c ≤ -1 ∨ 1 ≤ c := by omega
      rcases hcases with hneg | hpos
      · have hn := Int.mul_le_mul_of_nonneg_left hneg (by omega : 0 ≤ B)
        rw [Int.mul_neg_one] at hn
        omega
      · have hp := Int.mul_le_mul_of_nonneg_left hpos (by omega : 0 ≤ B)
        rw [Int.mul_one] at hp
        omega
  exact ⟨hc, by simpa [hc] using h⟩
theorem norm_delta (x y z : Int) (h : x+z=2*y) :
    2*(x*x+z*z-2*y*y)=(x-z)*(x-z) := by grind

#print axioms even_trade
#print axioms odd_adjacent_trade
#print axioms carry_return_pos
#print axioms carry_return_neg
#print axioms adjacent_balance
#print axioms swap_closes
#print axioms narrow_delta
#print axioms zero_carry
#print axioms norm_delta
end UniversalCarryScore
