import Seed
import BalanceExact
namespace Sharp
open Geometry Prefix
variable {q L U H V : Nat}
set_option maxHeartbeats 1800000

theorem realize (D : Dense q L U H V) (r : Grid q L U H V) :
    ∃ c : Nat, Ach q L U H V
      (fun i => c + r.h i%2 + (r.a%2 + i*(r.b%2))%2) := by
  obtain ⟨a,b,h⟩ := seed D (r.a%2) (r.b%2) (by omega) (by omega)
  obtain ⟨t,c,ht⟩ := cushion D
  have hq : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 6) D.size
  let f := fun i => a+i*b+(r.a/2+i*(r.b/2)+t*q)*q
  have part (i : Nat) (hi : i ≤ 4) :
      f i < q^3 ∧ Word q L U H V 3 (f i) ∧
      weight q (f i) 3 = c + r.h i%2 + (r.a%2+i*(r.b%2))%2 := by
    obtain ⟨m,l,e⟩ := splitCell D (h i hi)
    have hh := r.hit i hi
    have g : InPlace q L U H V ((r.a+i*r.b)/2) (r.h i) := by
      unfold InPlace
      omega
    obtain ⟨m',l',e'⟩ := splitCell D g
    obtain ⟨z,s,y⟩ := ht (r.h i/2) (by omega)
    have decomp : r.a/2+i*(r.b/2)+(r.a%2+i*(r.b%2))/2 = (r.a+i*r.b)/2 := by
      have a' := Nat.mod_add_div r.a 2
      have b' := congrArg (i * ·) (Nat.mod_add_div r.b 2)
      rw [Nat.mul_add,Nat.mul_left_comm i 2] at b'
      omega
    have div : f i/q = (r.a+i*r.b)/2 + t*q := by
      unfold f
      rw [Nat.add_mul_div_right _ _ hq,e,← decomp]
      omega
    have top : f i / q^2 = t+r.h i/2 := by
      rw [Nat.pow_two,← Nat.div_div_eq_div_mul,div,Nat.add_mul_div_right _ _ hq,e',Nat.add_comm]
    have d0 : digit q (f i) 0 = (a+i*b)%q := by simp [digit,f]
    have d1 : digit q (f i) 1 = (r.a+i*r.b)/2%q := by
      rw [digit,Nat.pow_one,div,Nat.add_mul_mod_self_right]
    have d2 : digit q (f i) 2 = t+r.h i/2 := by
      rw [digit,top,Nat.mod_eq_of_lt z]
    refine ⟨?_,?_,?_⟩
    · rw [Nat.pow_succ,Nat.mul_comm (q^2),← Nat.div_lt_iff_lt_mul (Nat.pow_pos hq),top]
      exact z
    · intro j hj
      rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl
      · rw [d0]; exact m
      · rw [d1]; exact m'
      · rw [d2]; exact s
    · simp [weight,d0,d1,d2,l,l',y,Nat.add_assoc]
  refine ⟨c,3,f,?_,fun i hi => (part i hi).1,fun i hi => (part i hi).2.1,
    fun i hi => (part i hi).2.2⟩
  intro i _
  unfold f
  grind

theorem impossible (D : Dense q L U H V) : ¬ Pass q L U H V := by
  intro pass
  obtain ⟨r,pr⟩ := gridUp D
  obtain ⟨s,ns⟩ := gridDown D
  obtain ⟨_,w⟩ := realize D r
  obtain ⟨_,v⟩ := realize D s
  obtain ⟨_,a⟩ := altBlock D 0 (by decide)
  obtain ⟨_,b⟩ := altBlock D 1 (by decide)
  refine balance (Nat.lt_of_lt_of_le (by decide : 0<6) D.size) D.left D.right pass
    w v a b ?_ ?_ ?_ ?_
  · omega
  · omega
  · intro i _; omega
  · intro i _; omega
#print axioms realize
#print axioms impossible
end Sharp
