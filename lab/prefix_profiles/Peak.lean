import Shifts
import Uniform

set_option autoImplicit false
namespace Peak

open Uniform (r)

theorem amplify (q w : Nat) : 2^q * r w ≤ r (3^q * w) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_comm (2^q), Nat.mul_comm (3^q),
        Nat.mul_assoc, Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left 2 ih) (Uniform.double _)

theorem grows (q n : Nat) (hn : 3^q ≤ n) : q ≤ r n := by
  have d := amplify q 1
  rw [Nat.mul_one] at d
  have e := Nat.mul_le_mul_left (2^q) (Uniform.r_pos 1 (by decide))
  have q2 := Nat.lt_two_pow_self (n := q)
  have h := Uniform.mono hn
  omega

theorem prune (S : List Nat) (M N a t : Nat) (hS : Good S M) (ht : 0 < t)
    (hcost : 2*a*S.length*r N ≤ t)
    (hroom : 3^(2*a) * (2*M+t) ≤ N) :
    ∃ U, Good U N ∧ (∀ x, x < M → (x ∈ U ↔ x ∈ S)) ∧
        a * r N ≤ a * U.length + r N := by
  let w := 2*M+t
  let l := N-w
  have hw : w ≤ N := Nat.le_trans (Nat.le_mul_of_pos_left w (Nat.pow_pos (by decide : 0 < 3))) hroom
  have en : l + (2*M+t) = N := Nat.sub_add_cancel hw
  obtain ⟨T, hT, er⟩ := Uniform.attained l
  obtain ⟨U, hU, he, hb⟩ := shift S T M l t hS hT ht
  rw [en] at hU
  refine ⟨U, hU, he, ?_⟩
  have le : T.length ≤ r N := er ▸ Uniform.mono (Nat.sub_le N w)
  have loss : 2*a * (S.length * T.length * T.length) ≤ t * r N := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.le_trans (Nat.mul_le_mul_left _ le) hcost) le
  have pr := Nat.mul_le_mul_left (2*a) hb
  rw [Nat.mul_add, Nat.mul_left_comm (2*a) t, Nat.mul_left_comm (2*a) t] at pr
  have safe : 2*a*T.length ≤ 2*a*U.length + r N := by
    apply Nat.le_of_mul_le_mul_left _ ht
    rw [Nat.mul_add]
    omega
  have bound : 2*a*r w ≤ r N :=
    Nat.le_trans (Nat.mul_le_mul_right (r w) (Nat.le_of_lt (Nat.lt_two_pow_self ..)))
      (Nat.le_trans (amplify (2*a) w) (Uniform.mono hroom))
  have split := Uniform.subadd l w
  rw [show l+w=N from en, ← er] at split
  have tmp := Nat.mul_le_mul_left (2*a) split
  rw [Nat.mul_add] at tmp
  simp only [Nat.mul_assoc] at safe bound tmp
  omega

def Sparse : Prop := ∀ a : Nat, ∃ n₀, ∀ n ≥ n₀, a * r n ≤ n

theorem extend (hs : Sparse) (S : List Nat) (M a : Nat) (hS : Good S M) :
    ∃ n₀, ∀ N ≥ n₀, ∃ U, Good U N ∧ (∀ x, x < M → (x ∈ U ↔ x ∈ S)) ∧
        a * r N ≤ a * U.length + r N := by
  let b := 3^(2*a)
  let c := 2*a*S.length
  obtain ⟨n₀, hh⟩ := hs (2*b*c)
  refine ⟨n₀+2*b*(2*M+1), ?_⟩
  intro N hN
  apply prune S M N a (c*r N + 1) hS (by omega) (Nat.le_succ _)
  change b * (2*M+(c*r N + 1)) ≤ N
  rw [show 2*M+(c*r N + 1) = (2*M+1) + c*r N by omega, Nat.mul_add]
  have hb := hh N (by omega)
  simp only [Nat.mul_assoc] at hb hN
  omega

end Peak
