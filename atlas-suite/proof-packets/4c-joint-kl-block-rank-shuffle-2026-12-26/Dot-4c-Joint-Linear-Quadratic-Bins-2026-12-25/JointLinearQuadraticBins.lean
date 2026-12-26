import Lean
set_option autoImplicit false
namespace JointLinearQuadraticBins

theorem parity (d : Nat) : d*d%2=d%2 := by
  rw [Nat.mul_mod]
  have h : d%2=0 ∨ d%2=1 := by omega
  rcases h with h | h <;> simp [h]

theorem mod_three_shift (d r : Int) (h : (d-r)%3≠0) :
    ((d-r)*(d-r))%3=1 := by
  rw [Int.mul_emod]
  have hcases : (d-r)%3=1 ∨ (d-r)%3=2 := by omega
  rcases hcases with h | h <;> simp [h]

theorem mod_four_fibre : ∀ a b c : Fin 4, a.val%2=1 →
    ((List.range 4).filter (fun x => (a.val*x*x+b.val*x)%4==c.val)).length ≤ 2 := by decide

theorem mod_nine_fibre : ∀ a b c : Fin 9, a.val%3≠0 →
    ((List.range 9).filter (fun x => (a.val*x*x+b.val*x)%9==c.val)).length ≤ 3 := by decide

theorem three_score_identity (x y z : Int) :
    (x+y-2*z)*(x+y-2*z)+3*(x-y)*(x-y)=
     6*(x*x+y*y+z*z)-2*(x+y+z)*(x+y+z) := by grind

theorem threshold_69 : (69:Nat)^5>100^2*31^3 := by decide

theorem threshold_59 : (59:Nat)^5>100^2*41^3 := by decide

theorem threshold_58 : (58:Nat)^5<100^2*42^3 := by decide

#print axioms parity
#print axioms mod_three_shift
#print axioms mod_four_fibre
#print axioms mod_nine_fibre
#print axioms three_score_identity
#print axioms threshold_69
#print axioms threshold_59
#print axioms threshold_58
end JointLinearQuadraticBins
