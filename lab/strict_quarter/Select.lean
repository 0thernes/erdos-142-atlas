import Shift
import State
set_option autoImplicit false
namespace Strict
open Uniform Burst
variable {m v : Nat} {S B : List Nat}

private theorem heaviest (p : Nat → Nat) (m v : Nat) (t : Nat) :
    ∃ j ≤ t, p (v+(t+1)*m)-p v ≤ (t+1)*(p (v+j*m+m)-p (v+j*m)) := by
  induction t with
  | zero => exact ⟨0,by decide,by simp⟩
  | succ t ih =>
    obtain ⟨j,hj,h⟩ := ih
    let x := p (v+j*m+m)-p (v+j*m)
    let y := p (v+(t+1)*m+m)-p (v+(t+1)*m)
    have a : p (v+(t+1)*m)-p v ≤ (t+1)*x := h
    have e : p (v+(t+1+1)*m)-p v ≤ (t+1)*x + y := by
      rw [Nat.succ_mul (t+1), ← Nat.add_assoc]
      unfold y
      omega
    by_cases hy : y ≤ x
    · refine ⟨j,by omega,?_⟩
      change _ ≤ (t+1+1)*x
      rw [Nat.succ_mul (t+1) x]; omega
    · refine ⟨t+1,by omega,?_⟩
      change _ ≤ (t+1+1)*y
      rw [Nat.succ_mul (t+1) y]
      have := Nat.mul_le_mul_left (t+1) (show x ≤ y by omega)
      omega

theorem selection (vs : Valid m S) (vb : Good B (18*m)) (opt : B.length = r (18*m))
    (hv : v<m) :
    ∃ (rev : Bool) (a : Nat), a+9*m ≤ 18*m ∧
      (if rev then 18*m-a else a)%m=v ∧
      17*(r m-(P m B rev (a+m)-P m B rev a)) ≤
        (18*r m-r (18*m))+gamma m S.length/2 := by
  obtain ⟨j,hj,e⟩ := heaviest (P m B false) m v 16
  rw [show 16+1=17 by decide] at e
  have ep := P_upper vb false (v+17*m) (18*m)
  rw [P_end vb false,opt,show 18*m-(v+17*m)=m-v by omega] at ep
  have z := P_upper vb false 0 v
  rw [P_zero,Nat.sub_zero] at z
  have a := vs.strong v (by omega)
  have u := vs.plus
  let b := v+j*m
  have w : 17*(r m-(P m B false (b+m)-P m B false b)) ≤
      (18*r m-r (18*m))+gamma m S.length/2 := by
    unfold b gamma at *
    omega
  have bm : b%m=v := by
    unfold b
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]
  by_cases h : j ≤ 8
  · have lt : j*m ≤ 8*m := Nat.mul_le_mul_right _ h
    exact ⟨false,b,by unfold b; omega,bm,w⟩
  · have lo : 9*m ≤ j*m := Nat.mul_le_mul_right m (by omega)
    have hi := Nat.mul_le_mul_right m hj
    let c := 18*m-(b+m)
    have cm : 18*m-c=b+m := by unfold c b; omega
    have cu : c+9*m≤18*m := by unfold c b;omega
    refine ⟨true,c,cu,?_,?_⟩
    · change (18*m-c)%m=v
      rw [cm,Nat.add_mod_right,bm]
    · rw [P_reverse vb (by omega : c ≤ c+m) (by omega),cm,
        show 18*m-(c+m)=b by omega]
      exact w

#print axioms selection
end Strict
