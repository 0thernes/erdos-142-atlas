import Infinite
set_option autoImplicit false
namespace Burst
open Uniform

variable {P : Nat → Prop}

theorem locate (_ok : Safe P) (n : Nat) (hn : 1 ≤ n) :
    ∃ i, (walk P 1 i).1 ≤ n ∧ n < (walk P 1 (i+1)).1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : n = 0
    · refine ⟨0,by simp [walk,hz],?_⟩
      have h := factor P 1 0
      rw [show (walk P 1 0).1 = 1 by rfl] at h
      omega
    obtain ⟨i,a,b⟩ := ih (by omega)
    by_cases t : n+1 < (walk P 1 (i+1)).1
    · exact ⟨i,by omega,t⟩
    have := factor P 1 (i+1)
    exact ⟨i+1,by omega,by omega⟩

theorem quarter (ok : Safe P)
    (small : ∀ q : Nat, ∃ L, ∀ m ≥ L, P m → q*D m ≤ r m) :
    ∀ q : Nat, ∃ N, ∀ n ≥ N,
      q*r n ≤ 4*(q*count (union P 1) n)+4*r n := by
  intro q
  obtain ⟨L,hL⟩ := small q
  refine ⟨11*L+1,?_⟩
  intro n hn
  obtain ⟨i,lo,hi⟩ := locate ok n (by omega)
  have f := factor P 1 i
  have v := chain ok (by decide : 0 < 1) i
  rcases crossing ok (by decide : 0 < 1) lo (Nat.le_of_lt hi) v.2.2 with ⟨a,t⟩ | ⟨_,t⟩
  · have z := Nat.le_trans (hL _ (by omega) a) (mono lo)
    have e := Nat.mul_le_mul_left q t
    rw [Nat.add_zero,Nat.mul_add,Nat.mul_left_comm q 4,Nat.mul_left_comm q 4] at e
    omega
  · have e := Nat.mul_le_mul_left q t
    rw [Nat.add_zero,Nat.mul_left_comm q 4] at e
    omega

def Admissible (A : Nat → Prop) : Prop :=
  (∀ K, ∃ x, K ≤ x ∧ A x) ∧
  (∀ x y z, A x → A y → A z → x < y → y < z → x+z ≠ 2*y)

theorem conditional (reg : ∃ L, ∀ m ≥ L, 100*D m ≤ r m) :
    ∃ A, Admissible A ∧ ∃ N, ∀ n ≥ N, 203*r n ≤ 800*count A n := by
  let F := fun m => 100*D m ≤ r m
  have ok : Safe F := fun _ h => h
  obtain ⟨L,hl⟩ := reg
  refine ⟨union F 1,⟨infiniteUnion ok (by decide),freeUnion ok (by decide)⟩,121*(L+2187),?_⟩
  intro n hn
  obtain ⟨i,lo,hi⟩ := locate ok n (by omega)
  cases i with
  | zero =>
    have a := factor F 1 0
    rw [show (walk F 1 0).1 = 1 by rfl] at a
    omega
  | succ i =>
    have a := factor F 1 i
    have t := factor F 1 (i+1)
    have big : ∀ j : Nat, 2^j ≤ r (3^j) := by
      intro j
      induction j with
      | zero => exact r_pos 1 (by decide)
      | succ j ih =>
        rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_comm (3^j)]
        have := double (3^j)
        omega
    have base : 128 ≤ r 2187 := big 7
    exact afterBurst ok (by decide) i n (hl _ (by omega)) lo (Nat.le_of_lt hi)
      (Nat.le_trans (by decide : 100 ≤ 128) (Nat.le_trans base (mono (by omega))))

theorem dyadic (h : ∃ L, ∀ m ≥ L, 6399*r m ≤ 3200*r (2*m)) :
    ∃ A, Admissible A ∧ ∃ N, ∀ n ≥ N, 203*r n ≤ 800*count A n := by
  apply conditional
  obtain ⟨L,hL⟩ := h
  refine ⟨L,?_⟩
  intro m hm
  have a := hL m hm
  have b := hL (2*m) (by omega)
  have c := hL (4*m) (by omega)
  have d := hL (8*m) (by omega)
  rw [show 2*(2*m)=4*m by omega] at b
  rw [show 2*(4*m)=8*m by omega] at c
  rw [show 2*(8*m)=16*m by omega] at d
  have s := subadd (9*m) (7*m)
  rw [show 9*m+7*m=16*m by omega] at s
  have := mul_le 7 m
  unfold D
  omega

#print axioms dyadic
#print axioms quarter
#print axioms conditional
end Burst
