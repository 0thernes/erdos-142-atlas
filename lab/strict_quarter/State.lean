import Cuts
set_option autoImplicit false
namespace Strict
open Uniform Burst

def Strong (m s : Nat) := ∀ x ≤ m, r x + r (m-x) ≤ 2*s
noncomputable def gamma (m s : Nat) := 4*s - 2*r m
noncomputable def d (m : Nat) := 3*r m-r (3*m)
noncomputable def f (m : Nat) := 2*r m-r (2*m)
theorem fd (m : Nat) : f m ≤ d m := by
  have h := subadd (2*m) m
  rw [show 2*m+m=3*m by omega] at h
  unfold f d
  omega

structure Valid (m : Nat) (S : List Nat) : Prop where
  pos : 0 < m
  good : Good S m
  strong : Strong m S.length
  plus : 0 < gamma m S.length

def Covers (m n s : Nat) (T : List Nat) : Prop :=
  ∀ (A : Nat → Prop), (∀ x ∈ T, A x) → ∀ t, m ≤ t → t ≤ n →
    100*r t + gamma m s ≤ 400*count A t

def Pair (m : Nat) (S T : List Nat) : Prop :=
  Valid (11*m) T ∧ S ⊆ T ∧ r (11*m) ≤ 10*gamma (11*m) T.length ∧
  Covers m (11*m) S.length T

def Can (m : Nat) (S : List Nat) := ∃ T, Pair m S T

variable {m : Nat} {S T : List Nat}

theorem gbound (v : Valid m S) : gamma m S.length ≤ 2*r m := by
  have := upper _ _ v.good
  unfold gamma
  omega

theorem rich (v : Valid m S) : Rich m S.length (gamma m S.length/2) := by
  intro x hx
  have := v.strong x hx
  have hp := v.plus
  unfold gamma at *
  omega

theorem bigPair (v : Valid m S) (gt : Good T (11*m))
    (sizeT : 6*r m ≤ T.length) (ss : S ⊆ T) (cc : Covers m (11*m) S.length T) :
    Can m S := by
  have pr := r_pos m v.pos
  have sc := mul_le 11 m
  have g : r m ≤ gamma (11*m) T.length := by unfold gamma; omega
  refine ⟨T, ⟨by have := v.pos; omega,gt,?_,by omega⟩,ss,?_,cc⟩
  · intro x hx
    have b' : Rich m (r m) (r m) := by
      intro y hy
      have := mono hy
      have := mono (show m-y ≤ m by omega)
      omega
    have z := grow b' 10 x hx
    rw [show 10+1=11 by decide] at z
    omega
  · unfold gamma
    omega

theorem direct (v : Valid m S) (flat : 200*D m ≤ gamma m S.length) : Can m S := by
  have t := size m S
  have s := v.plus
  apply bigPair v (stepGood v.good)
  · unfold gamma at *
    omega
  · intro x hx
    exact List.mem_append.mpr (.inl hx)
  · intro A sub n lo hi
    have c := cuts v.good (rich v) lo hi sub
    by_cases a : gamma m S.length = 1
    · have : gamma m S.length ≠ 1 := by unfold gamma; omega
      contradiction
    omega

noncomputable def single (m : Nat) (S : List Nat) :=
  joinBlock S (extremal m) m

theorem singleLen (m : Nat) (S : List Nat) :
    (single m S).length = S.length + r m := by
  simp [single,joinBlock,(extremal_spec m).2]

theorem singleEq (v : Valid m S) :
    gamma (3*m) (single m S).length = gamma m S.length + 2*d m := by
  have := v.plus
  rw [singleLen]
  unfold gamma d at *
  have := scale m
  omega

theorem singleValid (v : Valid m S) : Valid (3*m) (single m S) := by
  have hp := v.plus
  refine ⟨by have := v.pos; omega,glue v.good (extremal_spec m).1,?_,by rw [singleEq v]; omega⟩
  rw [singleLen]
  intro x hx
  have h := grow (rich v) 2 x hx
  rw [show 2+1=3 by decide] at h
  unfold gamma at *
  omega

theorem singleCovers (v : Valid m S) : Covers m (3*m) S.length (single m S) := by
  intro A sub n lo hi
  have t := first (d:=0) v.good (extremal_spec _).1 (rich v)
    (by rw [(extremal_spec _).2];omega) lo hi sub
  unfold gamma at *
  omega

#print axioms direct
#print axioms singleCovers
end Strict
