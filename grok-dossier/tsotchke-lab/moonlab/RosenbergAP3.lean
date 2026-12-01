import Std

/-! The Rosenberg QUBO used by the native Moonlab harness.
The Boolean fields are the values of three consecutive AP vertices and the
auxiliary variable associated with that progression. -/

namespace RosenbergAP3

structure Gadget where
  a : Bool
  b : Bool
  c : Bool
  w : Bool

def bit (x : Bool) : Int := if x then 1 else 0

/-- The five quadratic entries added for one progression in anneal_ap3.c. -/
def term (g : Gadget) : Int :=
  let a := bit g.a
  let b := bit g.b
  let c := bit g.c
  let w := bit g.w
  2 * w * c + 3 * (a * b - 2 * a * w - 2 * b * w + 3 * w)

def penalty (g : Gadget) : Int := 2 * bit (g.a && g.b && g.c)
def consistent (g : Gadget) : Prop := g.w = (g.a && g.b)

theorem term_lower (g : Gadget) : penalty g ≤ term g := by
  obtain ⟨a, b, c, w⟩ := g
  cases a <;> cases b <;> cases c <;> cases w <;> decide

theorem term_eq_iff (g : Gadget) : term g = penalty g ↔ consistent g := by
  unfold consistent
  obtain ⟨a, b, c, w⟩ := g
  cases a <;> cases b <;> cases c <;> cases w <;> decide

def total (f : Gadget → Int) : List Gadget → Int
  | [] => 0
  | g :: gs => f g + total f gs

theorem total_lower (gs : List Gadget) : total penalty gs ≤ total term gs := by
  induction gs with
  | nil => exact Int.le_refl 0
  | cons g gs ih => exact Int.add_le_add (term_lower g) ih

/-- For any finite list of progressions and fixed input bits, attaining the
sum of cubic penalties is equivalent to setting each auxiliary correctly. -/
theorem total_eq_iff (gs : List Gadget) :
    total term gs = total penalty gs ↔ ∀ g ∈ gs, consistent g := by
  induction gs with
  | nil => simp [total]
  | cons g gs ih =>
    simp only [total, List.forall_mem_cons]
    have headLower := term_lower g
    have tailLower := total_lower gs
    constructor
    · intro h
      exact ⟨(term_eq_iff g).mp (by omega), ih.mp (by omega)⟩
    · rintro ⟨headOk, tailOk⟩
      rw [(term_eq_iff g).mpr headOk, ih.mpr tailOk]

/-- Energy with all auxiliary bits minimized, for a set of size k containing
t progressions. -/
def reducedEnergy (k t : Nat) : Int := -(k : Int) + 2 * (t : Int)

/-- Deleting a vertex of a present progression removes at least one
progression. For counts before and after any such deletion, energy falls. -/
theorem deleting_hit_lowers (k t more : Nat) :
    reducedEnergy k t < reducedEnergy (k + 1) (t + more + 1) := by
  simp only [reducedEnergy, Int.natCast_add, Int.cast_ofNat_Int]
  omega

#print axioms term_lower
#print axioms term_eq_iff
#print axioms total_lower
#print axioms total_eq_iff
#print axioms deleting_hit_lowers

end RosenbergAP3
