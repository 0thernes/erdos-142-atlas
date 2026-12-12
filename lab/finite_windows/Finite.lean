-- SPDX-License-Identifier: Apache-2.0
import Density
import Run

/-! A finite criterion and a limsup criterion without a periodicity assumption. -/
set_option autoImplicit false
namespace PeriodTransfer

variable {k D E t r s n : Nat} {B : Word}

def Upper (k t r : Nat) : Prop :=
  ∀ P, Binary P → Free k t P → total P t ≤ r

/-- Arbitrarily large prefixes whose densities approach r/t from below
or exceed that value. The word can change at every length. -/
def Approaches (k D t r : Nat) : Prop :=
  ∀ L K : Nat, 0 < L → 0 < K →
    ∃ B : Word, ∃ n : Nat, Binary B ∧ Avoid k D B ∧
      L*(n*r)+K < L*(t*total B n)+n

/-- One good finite prefix suffices. -/
theorem prefix_witness (hk : 3 ≤ k) (hb : Binary B) (ha : Avoid k D B)
    (hr : Upper k (2*D+1) r)
    (h : let t := 2*D+1
         let L := k/2*t+1
         L*(n*r) + (L*(t*t) + L*(L*r)) < L*(t*total B n) + n) :
    ∃ P, Binary P ∧ Period (2*D+1) P ∧ Avoid k (2*D) P ∧ total P (2*D+1) = r := by
  let t := 2*D+1
  let L := k/2*t+1
  obtain ⟨i,_,hi⟩ := density_run_before (L := L) (n := n) hb
    (win_bound hk (Nat.le_refl _) ha hb hr) h
  exact run_witness (s := i) ha hb (fun j hj => hi j (Nat.lt_succ_of_le hj))

theorem limit_witness (hk : 3 ≤ k) (hr : Upper k (2*D+1) r)
    (h : Approaches k D (2*D+1) r) :
    ∃ P, Binary P ∧ Period (2*D+1) P ∧ Avoid k (2*D) P ∧ total P (2*D+1) = r := by
  let t := 2*D+1
  let L := k/2*t+1
  let C := L*(t*t) + L*(L*r)
  obtain ⟨B,n,hb,ha,hi⟩ := h L (C+1) (Nat.succ_pos _) (Nat.succ_pos _)
  exact prefix_witness (n := n) hk hb ha hr
    (Nat.lt_trans (Nat.lt_succ_self (L*(n*r)+C)) hi)

theorem limit_exact (hk : 3 ≤ k) (hr : Upper k (2*D+1) r)
    (h : Approaches k D (2*D+1) r) : ExactCutoff k D := by
  obtain ⟨P,hb,hp,ha,hm⟩ := limit_witness hk hr h
  exact ⟨P,2*D+1,r,by omega,hb,hp,fun a d hd hu => ha a d hd (by omega),hr,by rw [hm]⟩

theorem periodic_approaches (ht : 0 < t) (hb : Binary B) (hp : Period t B)
    (ha : Avoid k E B) (hm : total B t = r) : Approaches k E t r := by
  intro L K _ _
  refine ⟨B,(K+1)*t,hb,ha,?_⟩
  have h : K < (K+1)*t := Nat.lt_of_lt_of_le (Nat.lt_succ_self K)
    (Nat.le_mul_of_pos_right (K+1) ht)
  rw [mass_multiple hp, hm, Nat.mul_left_comm t, Nat.mul_assoc (K+1)]
  exact Nat.add_lt_add_left h _

/-- Every cutoff through 2D has the same asymptotic extremal density.
The second clause is the uniform upper bound, including the boundary error. -/
theorem limit_plateau (hk : 3 ≤ k) (hr : Upper k (2*D+1) r)
    (h : Approaches k D (2*D+1) r) (lo : D ≤ E) (hi : E ≤ 2*D) :
    Approaches k E (2*D+1) r ∧
      ∀ P, Binary P → Avoid k E P → ∀ m, (2*D+1)*total P m ≤ m*r + (2*D+1)*(2*D+1) := by
  obtain ⟨P,hb,hp,ha,hm⟩ := limit_witness hk hr h
  constructor
  · exact periodic_approaches (by omega) hb hp
      (fun a d hd hu => ha a d hd (Nat.le_trans hu hi)) hm
  · intro Q hbin hav m
    have hD : Avoid k D Q := fun a d hd hu => hav a d hd (Nat.le_trans hu lo)
    have hw := sum_le (B := fun _ => r) (win_bound hk (Nat.le_refl _) hD hbin hr) m
    rw [sum_const] at hw
    have hq := finite_average hbin m (2*D+1)
    rw [Nat.mul_one] at hq
    exact Nat.le_trans hq (Nat.add_le_add_right hw _)

theorem limit_spacing (hk : 3 ≤ k) (lt : D < E)
    (hr : Upper k (2*D+1) r) (hs : Upper k (2*E+1) s)
    (hD : Approaches k D (2*D+1) r) (hE : Approaches k E (2*E+1) s) :
    2*D < E :=
  exact_spacing hk lt (limit_exact hk hr hD) (limit_exact hk hs hE)

#print axioms prefix_witness
#print axioms limit_witness
#print axioms limit_exact
#print axioms periodic_approaches
#print axioms limit_plateau
#print axioms limit_spacing
end PeriodTransfer
