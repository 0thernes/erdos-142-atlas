import Std

/-!
# Relative agreement from a mixed three-scale test

All comparisons use rational thresholds and natural-number products.
Positivity justifies the two cancellations in the main theorem.
-/

set_option autoImplicit false

namespace Envelopes

/-- Eventual domination up to every rational factor greater than one. -/
def Compare (A B : Nat → Nat) : Prop :=
  ∀ p q : Nat, 0 < q → q < p → ∃ J : Nat, ∀ j : Nat, J ≤ j → q * A j ≤ p * B j

/-- For positive w bounded above by U, this expresses U(j)/w(j) → 1. -/
def RatioOne (w U : Nat → Nat) : Prop := Compare U w

def Growth (F : Nat → Nat) : Prop :=
  ∀ p q : Nat, 0 < p → 0 < q → p < 2*q →
    ∃ J : Nat, ∀ j : Nat, J ≤ j → p * F j < q * F (j+1)

def Mixed (w U : Nat → Nat) : Prop :=
  ∀ p q : Nat, 0 < q → q < p → ∃ J : Nat, ∀ j : Nat, J ≤ j →
    q * (U j * U (j+2)) ≤ p * (w (j+1) * w (j+1))

namespace Compare
variable {A B C D : Nat → Nat}

theorem of_le (h : ∀ j, A j ≤ B j) : Compare A B := by
  intro p q _ hqp
  exact ⟨0, fun j _ => Nat.mul_le_mul (Nat.le_of_lt hqp) (h j)⟩

/-- Choose the intermediate factor 2p/(p+q). Its square is at most p/q. -/
theorem trans (h : Compare A B) (k : Compare B C) : Compare A C := by
  intro p q hq hp
  let s := p+q
  let r := 2*p
  have hs : 0 < s := by unfold s; omega
  have hsr : s < r := by unfold s r; omega
  have budget : q * (r*r) ≤ p * (s*s) := by
    let d := p-q
    have hd : p = q+d := by unfold d; omega
    have ident : q * (r*r) + p * (d*d) = p * (s*s) := by
      unfold r s
      rw [hd]
      grind
    rw [← ident]
    exact Nat.le_add_right _ _
  obtain ⟨I, hI⟩ := h r s hs hsr
  obtain ⟨J, hJ⟩ := k r s hs hsr
  refine ⟨max I J, ?_⟩
  intro j hj
  have u := hI j (Nat.le_trans (Nat.le_max_left _ _) hj)
  have v := hJ j (Nat.le_trans (Nat.le_max_right _ _) hj)
  have pair : (s*s) * A j ≤ (r*r) * C j := by
    calc
      _ = s * (s * A j) := by ac_rfl
      _ ≤ s * (r * B j) := Nat.mul_le_mul_left s u
      _ = r * (s * B j) := by ac_rfl
      _ ≤ r * (r * C j) := Nat.mul_le_mul_left r v
      _ = _ := by ac_rfl
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hs hs)
  calc
    _ = q * ((s*s) * A j) := by ac_rfl
    _ ≤ q * ((r*r) * C j) := Nat.mul_le_mul_left q pair
    _ = (q * (r*r)) * C j := by ac_rfl
    _ ≤ (p * (s*s)) * C j := Nat.mul_le_mul_right (C j) budget
    _ = _ := by ac_rfl

theorem shift (h : Compare A B) (d : Nat) :
    Compare (fun j => A (j+d)) (fun j => B (j+d)) := by
  intro p q hq hp
  obtain ⟨J, hJ⟩ := h p q hq hp
  exact ⟨J, fun j hj => hJ (j+d) (by omega)⟩

theorem unshift (d : Nat)
    (h : Compare (fun j => A (j+d)) (fun j => B (j+d))) : Compare A B := by
  intro p q hq hp
  obtain ⟨J, hJ⟩ := h p q hq hp
  refine ⟨J+d, fun j hj => ?_⟩
  have e := hJ (j-d) (by omega)
  change q * A (j-d+d) ≤ p * B (j-d+d) at e
  rw [Nat.sub_add_cancel (by omega : d ≤ j)] at e
  exact e

theorem mul_right (h : Compare A B) (C : Nat → Nat) :
    Compare (fun j => A j * C j) (fun j => B j * C j) := by
  intro p q hq hp
  obtain ⟨J, hJ⟩ := h p q hq hp
  refine ⟨J, fun j hj => ?_⟩
  simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (C j) (hJ j hj)

theorem mul_left (h : Compare A B) (C : Nat → Nat) :
    Compare (fun j => C j * A j) (fun j => C j * B j) := by
  simpa only [Nat.mul_comm] using h.mul_right C

theorem mul (h : Compare A B) (k : Compare C D) :
    Compare (fun j => A j * C j) (fun j => B j * D j) :=
  (h.mul_right C).trans (k.mul_left B)

theorem cancel_right (hC : ∀ j, 0 < C j)
    (h : Compare (fun j => A j * C j) (fun j => B j * C j)) : Compare A B := by
  intro p q hq hp
  obtain ⟨J, hJ⟩ := h p q hq hp
  refine ⟨J, fun j hj => ?_⟩
  apply Nat.le_of_mul_le_mul_right _ (hC j)
  simpa only [Nat.mul_assoc] using hJ j hj

end Compare

/-- A full growth sequence with exact doubling ceiling has negligible
multiplicative curvature in both directions. -/
theorem curvature (F : Nat → Nat)
    (hstep : ∀ j, F (j+1) ≤ 2 * F j) (hg : Growth F) :
    Compare (fun j => F (j+1) * F (j+1)) (fun j => F j * F (j+2)) ∧
    Compare (fun j => F j * F (j+2)) (fun j => F (j+1) * F (j+1)) := by
  have h : Compare (fun j => 2 * F j) (fun j => F (j+1)) := by
    intro p q hq hp
    obtain ⟨J, hJ⟩ := hg (2*q) p (by omega) (by omega) (by omega)
    refine ⟨J, fun j hj => ?_⟩
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl : q * (2 * F j) = 2*q * F j))
      (Nat.le_of_lt (hJ j hj))
  constructor
  · apply Compare.trans _ ((h.shift 1).mul_left F)
    apply Compare.of_le
    intro j
    calc
      _ ≤ (2 * F j) * F (j+1) := Nat.mul_le_mul_right _ (hstep j)
      _ = F j * (2 * F (j+1)) := by ac_rfl
  · apply Compare.trans _ (h.mul_right (fun j => F (j+1)))
    apply Compare.of_le
    intro j
    calc
      _ ≤ F j * (2 * F (j+1)) := Nat.mul_le_mul_left _ (hstep (j+1))
      _ = (2 * F j) * F (j+1) := by ac_rfl

/-- The mixed test is necessary and sufficient for the two positive
envelopes of F to have ratio tending to one. -/
theorem mixed_iff_ratio (F w U : Nat → Nat)
    (hw : ∀ j, 0 < w j) (hwF : ∀ j, w j ≤ F j) (hFU : ∀ j, F j ≤ U j)
    (hstep : ∀ j, F (j+1) ≤ 2 * F j) (hg : Growth F) :
    Mixed w U ↔ RatioOne w U := by
  have hF : ∀ j, 0 < F j := fun j => Nat.lt_of_lt_of_le (hw j) (hwF j)
  have wF : Compare w F := Compare.of_le hwF
  have FU : Compare F U := Compare.of_le hFU
  obtain ⟨mid, ends⟩ := curvature F hstep hg
  constructor
  · intro hm
    change Compare (fun j => U j * U (j+2)) (fun j => w (j+1) * w (j+1)) at hm
    have UF : Compare U F := by
      apply Compare.cancel_right (C := fun j => F (j+2)) (fun j => hF (j+2))
      exact ((FU.shift 2).mul_left U).trans
        (hm.trans (((wF.shift 1).mul (wF.shift 1)).trans mid))
    have Fw : Compare F w := by
      apply Compare.unshift 1
      apply Compare.cancel_right (C := fun j => w (j+1)) (fun j => hw (j+1))
      exact ((wF.shift 1).mul_left (fun j => F (j+1))).trans
        (mid.trans ((FU.mul (FU.shift 2)).trans hm))
    exact UF.trans Fw
  · intro h
    change Compare U w at h
    have UF := h.trans wF
    have Fw := FU.trans h
    exact (UF.mul (UF.shift 2)).trans (ends.trans ((Fw.shift 1).mul (Fw.shift 1)))

#print axioms curvature
#print axioms mixed_iff_ratio
end Envelopes
