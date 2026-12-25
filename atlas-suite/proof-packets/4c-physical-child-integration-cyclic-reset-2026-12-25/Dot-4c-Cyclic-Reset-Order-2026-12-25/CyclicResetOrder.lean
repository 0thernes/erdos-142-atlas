import Lean
set_option autoImplicit false
namespace CyclicResetOrder

def val2 (B x y : Int) : Int := x+B*y
def val3 (Q x y z : Int) : Int := x+Q*y+Q*Q*z

theorem segment_relations (m : Int) :
    let B := 24*m+4
    let A := val2 B (16*m+3) (14*m+3)
    let V := val2 B (8*m+2) (6*m+2)
    let W := val2 B 1 (22*m+5)
    3*(A-V)=B*B-1 ∧ W=A+(A-V)+1 := by
  dsimp [val2]
  constructor <;> grind

theorem rotation_identity (Q A V W R : Int)
    (hV : V=A-R) (hW : W=A+R+1) (hR : 3*R=Q-1) :
    val3 Q A V W + val3 Q W A V = 2*val3 Q V W A := by
  dsimp [val3]
  have h : Q=3*R+1 := by omega
  subst Q
  subst V
  subst W
  grind

theorem segment_digits (m : Int) (hm : 1 ≤ m) :
    let B := 24*m+4
    (0≤16*m+3 ∧ 16*m+3<B) ∧ (0≤14*m+3 ∧ 14*m+3<B) ∧
    (B<4*(8*m+2) ∧ 4*(8*m+2)<3*B) ∧
    (B<4*(6*m+2) ∧ 4*(6*m+2)<3*B) ∧
    (0≤1 ∧ 1<B) ∧ (0≤22*m+5 ∧ 22*m+5<B) := by
  dsimp
  omega

theorem segment_parities (m : Int) :
    (16*m+3)%2=1 ∧ (14*m+3)%2=1 ∧
    (8*m+2)%2=0 ∧ (6*m+2)%2=0 ∧ (1:Int)%2=1 ∧ (22*m+5)%2=1 := by
  omega

theorem repeat_preserves (x y z P : Int) (h : x+z=2*y) :
    P*x+P*z=2*(P*y) := by grind

#print axioms segment_relations
#print axioms rotation_identity
#print axioms segment_digits
#print axioms segment_parities
#print axioms repeat_preserves
end CyclicResetOrder
