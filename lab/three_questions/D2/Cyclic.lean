/- Odd periodic words. Steps are represented by (q+d)/2, which is
   the negative of (q-d)/2 modulo q. -/
import Std
set_option autoImplicit false
namespace Cyclic

abbrev Word := Nat → Prop
def Free (k D : Nat) (A : Word) : Prop :=
  ∀ x d : Nat, 0 < d → d ≤ D → (∀ i < k, A (x+i*d)) → False
def Period (q : Nat) (W : Word) : Prop := ∀ x, W (x+q) ↔ W x
def Dec (W : Word) : Word := fun x => W (2*x)
def Hits (k D q : Nat) (A : Word) : Prop :=
  ∃ x d h : Nat, 0 < d ∧ d ≤ 2*D ∧ d%2=1 ∧ 2*h=q+d ∧
    ∀ i < k, A (x+i*h)

variable {k D q p d h : Nat} {W : Word}

theorem periods (per : Period q W) (x n : Nat) : W (x+n*q) ↔ W x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul,← Nat.add_assoc,per,ih]

theorem oddterm (per : Period q W) (rel : 2*h=q+d) (i : Nat) :
    Dec W (p+i*h) ↔ W (2*p+i*d) := by
  unfold Dec
  rw [Nat.mul_add, Nat.mul_left_comm 2 i, rel, Nat.mul_add]
  rw [show 2*p+(i*q+i*d) = 2*p+i*d+i*q by omega]
  exact periods per _ _

theorem eventerm (p i h : Nat) : Dec W (p+i*h) ↔ W (2*p+i*(2*h)) := by
  unfold Dec
  rw [Nat.mul_add,Nat.mul_left_comm 2 i]

theorem criterion (odd : q%2=1) (per : Period q W) :
    Free k (2*D) W ↔ Free k D (Dec W) ∧ ¬ Hits k D q (Dec W) := by
  constructor
  · intro hw
    constructor
    · intro x s hs hb all
      exact hw (2*x) (2*s) (by omega) (by omega)
        (fun i hi => (eventerm x i s).mp (all i hi))
    · rintro ⟨x,s,t,hs,hb,_,rel,all⟩
      exact hw (2*x) s hs hb (fun i hi => (oddterm per rel i).mp (all i hi))
  · rintro ⟨weak,clear⟩ z s hs hb all
    have start : ∃ x, ∀ i < k, W (2*x+i*s) := by
      by_cases even : z%2 = 0
      · refine ⟨z/2,?_⟩
        rw [show 2*(z/2)=z by omega]
        exact all
      · refine ⟨(z+q)/2,?_⟩
        intro i hi
        rw [show 2*((z+q)/2)+i*s=z+i*s+q by omega,per]
        exact all i hi
    obtain ⟨x,a⟩ := start
    by_cases even : s%2=0
    · apply weak x (s/2) (by omega) (by omega)
      intro i hi
      rw [eventerm,show 2*(s/2)=s by omega]
      exact a i hi
    · apply clear
      have rel : 2*((q+s)/2)=q+s := by omega
      exact ⟨x,s,(q+s)/2,hs,hb,by omega,rel,fun i hi => (oddterm per rel i).mpr (a i hi)⟩

#print axioms criterion
end Cyclic
