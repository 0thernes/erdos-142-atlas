import Lean
set_option autoImplicit false
namespace ScatteredNormLargestBin

theorem square_parity (x : Nat) : x*x%2=x%2 := by
  rw [Nat.mul_mod]
  have h : x%2=0 ∨ x%2=1 := by omega
  rcases h with h | h <;> simp [h]

theorem mod_nine_fibre : ∀ r : Fin 9,
    ((List.range 9).filter (fun d => d*d%9 == r.val)).length ≤ 3 := by decide

theorem density_threshold_58 : (58:Nat)^3>100*42^2 := by decide

theorem density_threshold_57 : (57:Nat)^3>100*43^2 := by decide

theorem density_threshold_56 : (56:Nat)^3<100*44^2 := by decide

theorem even_four_trade (b a u : Int) :
    let B := 2*b
    let d := a+b
    let v := u+1
    d+d-2*a=B ∧ u+v-2*v= -1 ∧ a+a-2*d= -B ∧ v+u-2*u=1 := by
  dsimp
  omega

theorem padded_affine (x y z p t : Int) (h : x+z=2*y) :
    (x+p*t)+(z+p*t)=2*(y+p*t) := by grind

#print axioms square_parity
#print axioms mod_nine_fibre
#print axioms density_threshold_58
#print axioms density_threshold_57
#print axioms density_threshold_56
#print axioms even_four_trade
#print axioms padded_affine
end ScatteredNormLargestBin
