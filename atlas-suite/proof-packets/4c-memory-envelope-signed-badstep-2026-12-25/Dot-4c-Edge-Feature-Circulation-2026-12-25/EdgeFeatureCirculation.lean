import Lean
set_option autoImplicit false
namespace EdgeFeatureCirculation

def val3 (B a b c : Int) : Int := a+B*b+B*B*c
def val5 (B a b c d e : Int) : Int := a+B*b+B*B*c+B*B*B*d+B*B*B*B*e

theorem isolated_trade (k : Int) :
    let B := 20+36*k
    let a := 6+10*k
    let b := 10+18*k
    let h := 14+26*k
    let z := 12+22*k
    let t := 19+34*k
    let v := 1+2*k
    val3 B a b b + val3 B z t h = 2*val3 B t h z ∧
    val3 B b b a + val3 B z v a = 2*val3 B v a a ∧
    val3 B t h a + val3 B v a a = 2*val3 B b b a := by
  dsimp [val3]
  constructor
  · grind
  · constructor <;> grind

theorem even_run_trade (k : Int) :
    let B := 20+44*k
    let a := 8+18*k
    let b := 10+22*k
    let c := 6+14*k
    let t := 19+42*k
    let u := 13+30*k
    val5 B a a t u c + val5 B b t u c b = 2*val5 B t u c b a := by
  dsimp [val5]
  grind

theorem isolated_bounds (k : Int) (hk : 0 ≤ k) :
    let B := 20+36*k
    let a := 6+10*k
    let b := 10+18*k
    let h := 14+26*k
    let z := 12+22*k
    let t := 19+34*k
    let v := 1+2*k
    (B<4*a ∧ 4*a<3*B) ∧ (B<4*b ∧ 4*b<3*B) ∧
    (B<4*h ∧ 4*h<3*B) ∧ (B<4*z ∧ 4*z<3*B) ∧
    (0≤t ∧ t<B) ∧ (0≤v ∧ v<B) := by
  dsimp
  omega

theorem even_run_bounds (k : Int) (hk : 0 ≤ k) :
    let B := 20+44*k
    let a := 8+18*k
    let b := 10+22*k
    let c := 6+14*k
    let t := 19+42*k
    let u := 13+30*k
    (B<4*a ∧ 4*a<3*B) ∧ (B<4*b ∧ 4*b<3*B) ∧
    (B<4*c ∧ 4*c<3*B) ∧ (0≤t ∧ t<B) ∧ (0≤u ∧ u<B) := by
  dsimp
  omega

theorem isolated_carry (k : Int) :
    let B := 20+36*k
    let a := 6+10*k
    let b := 10+18*k
    let h := 14+26*k
    let z := 12+22*k
    let t := 19+34*k
    let v := 1+2*k
    a+z-2*t= -B ∧ b+t-2*h=1 ∧ b+h-2*z=0 ∧
    b+z-2*v=B ∧ b+v-2*a= -1 := by dsimp; omega

theorem even_run_carry (k : Int) :
    let B := 20+44*k
    let a := 8+18*k
    let b := 10+22*k
    let c := 6+14*k
    let t := 19+42*k
    let u := 13+30*k
    a+b-2*t= -B ∧ a+t-2*u=1 ∧ t+u-2*c=B ∧
    u+c-2*b= -1 ∧ c+b-2*a=0 := by dsimp; omega

theorem block_swap (x y z : Int) (h : x+z=2*y) :
    x+z=y+y ∧ z+x=y+y := by omega

theorem concat (p x y z u v w : Int) (h : x+z=2*y) (h2 : u+w=2*v) :
    (x+p*u)+(z+p*w)=2*(y+p*v) := by grind

#print axioms isolated_trade
#print axioms even_run_trade
#print axioms isolated_bounds
#print axioms even_run_bounds
#print axioms isolated_carry
#print axioms even_run_carry
#print axioms block_swap
#print axioms concat
end EdgeFeatureCirculation
