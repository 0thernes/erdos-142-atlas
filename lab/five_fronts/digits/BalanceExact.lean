import Cut
namespace Sharp
open Geometry Prefix
variable {q L U H V : Nat}
set_option maxHeartbeats 1600000

theorem balance (hq : 0 < q) (hu : 2*U ≤ q) (hh : q ≤ 2*H) (pass : Pass q L U H V)
    {w v a b : Nat → Nat}
    (pos : Ach q L U H V w) (neg : Ach q L U H V v)
    (alt : Ach q L U H V a) (anti : Ach q L U H V b)
    (hpos : 2*w 2 < w 0 + w 4) (hneg : v 0 + v 4 < 2*v 2)
    (ha : ∀ i ≤ 4, a i = a 0 + i%2)
    (hb : ∀ i ≤ 4, b i + i%2 = b 0) : False := by
  let x := 2*v 2 - (v 0 + v 4)
  let y := w 0 + w 4 - 2*w 2
  have hx : 2*v 2 = v 0 + v 4 + x := by unfold x; omega
  have hy : w 0 + w 4 = 2*w 2 + y := by unfold y; omega
  have xp : x = (x-1)+1 := by omega
  let t := fun i => x*(w i + w (4-i)) + y*(v i + v (4-i))
  have h4 : t 4 = t 0 := by simp [t,Nat.add_comm]
  have h3 : t 3 = t 1 := by simp [t,Nat.add_comm]
  have h2 : t 2 = t 0 := by
    unfold t
    simp only [Nat.reduceSub,Nat.sub_zero]
    rw [hy,← Nat.two_mul (v 2),hx]
    grind
  have eq (i : Nat) (hi : i ≤ 4) :
      t i + t 0*a i + t 1*b i = t 0 + t 0*a 0 + t 1*b 0 := by
    have aa := ha i hi
    have bb := hb i hi
    have key : t i + t 0*(i%2) = t 0 + t 1*(i%2) := by
      rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
        simp [h2,h3,h4,Nat.add_comm]
    have mul := congrArg (t 1 * ·) bb
    rw [aa,Nat.mul_add]
    rw [Nat.mul_add] at mul
    omega
  have comp := (((pos.rev.sum ((pos.sum pos.rev hq).scale hq (x-1)) hq).sum
    ((neg.sum neg.rev hq).scale hq y) hq).sum (alt.scale hq (t 0)) hq).sum (anti.scale hq (t 1)) hq
  have z := cut_eq hq hu hh pass pos comp (by
    intro i hi
    have e := eq i hi
    have id (j : Nat) : t j = w j + (w (4-j) + (x-1)*(w j+w (4-j)) +
        y*(v j+v (4-j))) := by
      unfold t
      conv => lhs; rw [xp,Nat.add_mul,Nat.one_mul]
      omega
    conv at e => lhs; lhs; lhs; rw [id i]
    conv at e => rhs; lhs; lhs; rw [id 0]
    omega)
  omega
#print axioms balance
end Sharp
