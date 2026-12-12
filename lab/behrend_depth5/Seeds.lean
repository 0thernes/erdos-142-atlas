-- SPDX-License-Identifier: Apache-2.0
import Std

/-!
# Rational arithmetic for the starting floors of a notched tower

The free floor is I^e. A main floor is I^(e-2) times the two-coordinate
set D below. The input midpoint relation lists the three possible wraps
for representatives in [0,1). The real-torus reduction to these cases
and the slice volumes are separate from this rational calculation.
-/

namespace Behrend.Seeds

def I (u : Rat) : Prop := 0 ≤ u ∧ u < 1 / 2

def D (u t : Rat) : Prop :=
  I u ∧ 0 ≤ t ∧ t < 3 / 4 ∧
  ((t < 1 / 4 ∧ u < 1 / 4) ∨ (1 / 4 ≤ t ∧ 1 / 4 ≤ u))

def Mid (x y z : Rat) : Prop :=
  x + z = 2 * y ∨ x + z = 2 * y - 1 ∨ x + z = 2 * y + 1

def V (u : Rat) : Rat := 2 * u * u

def W (t : Rat) : Rat := V (3 / 4 - t)

def sqDist (x z : Rat) : Rat := (x - z) * (x - z)

/-- Throughout the full level range the fibre is a quarter interval. -/
theorem fibre (u t : Rat) (hl : 0 ≤ t) (hh : t < 3 / 4) :
    D u t ↔ (if t < 1 / 4 then 0 ≤ u ∧ u < 1 / 4 else 1 / 4 ≤ u ∧ u < 1 / 2) := by
  unfold D I
  split <;> grind

theorem no_wrap (x y z : Rat) (hx : I x) (hy : I y) (hz : I z)
    (hm : Mid x y z) : x + z = 2 * y := by
  unfold I at *
  unfold Mid at hm
  grind

/-- A positive wrap in the last coordinate would put both endpoints
in the upper quarter of I and the middle point in the lower quarter. -/
theorem no_positive_wrap (x y z tx ty tz : Rat)
    (hx : D x tx) (hy : D y ty) (hz : D z tz) (hm : Mid x y z) :
    tx + tz ≠ 2 * ty + 1 := by
  have h := no_wrap x y z hx.1 hy.1 hz.1 hm
  unfold D at hx hy hz
  grind

theorem ordinary_identity (x y z : Rat) (h : x + z = 2 * y) :
    V x + V z = 2 * V y + sqDist x z := by
  unfold V sqDist
  grind

/-- A negative wrap increases the potential surplus by 4(3/4 - y) + 1. -/
theorem negative_identity (x y z : Rat) (h : x + z = 2 * y - 1) :
    W x + W z = 2 * W y + sqDist x z + 4 * (3 / 4 - y) + 1 := by
  unfold W V sqDist
  grind

theorem terminal_bound (x y z tx ty tz : Rat)
    (hx : D x tx) (hy : D y ty) (hz : D z tz)
    (hm : Mid x y z) (ht : Mid tx ty tz) :
    2 * (V y + W ty) + sqDist x z + sqDist tx tz ≤
      (V x + W tx) + (V z + W tz) := by
  have hu := ordinary_identity x y z (no_wrap x y z hx.1 hy.1 hz.1 hm)
  rcases ht with h | h | h
  · have hw := ordinary_identity (3 / 4 - tx) (3 / 4 - ty) (3 / 4 - tz) (by grind)
    unfold W
    unfold sqDist at *
    grind
  · have hw := negative_identity tx ty tz h
    have hty : ty < 3 / 4 := hy.2.2.1
    grind
  · exact (no_positive_wrap x y z tx ty tz hx hy hz hm h).elim

/-- Each entry records one coordinate of the three points. -/
structure Triple where
  x : Rat
  y : Rat
  z : Rat

def Free (p : Triple) : Prop := I p.x ∧ I p.y ∧ I p.z ∧ Mid p.x p.y p.z

def pot (f : Triple → Rat) : List Triple → Rat
  | [] => 0
  | p :: ps => V (f p) + pot f ps

def distSq : List Triple → Rat
  | [] => 0
  | p :: ps => sqDist p.x p.z + distSq ps

theorem free_identity (ps : List Triple) (hf : ∀ p ∈ ps, Free p) :
    pot Triple.x ps + pot Triple.z ps = 2 * pot Triple.y ps + distSq ps := by
  induction ps with
  | nil => simp [pot, distSq]
  | cons p ps ih =>
    have hp := hf p (by simp)
    have h := ordinary_identity p.x p.y p.z
      (no_wrap p.x p.y p.z hp.1 hp.2.1 hp.2.2.1 hp.2.2.2)
    have hi := ih (fun q hq => hf q (List.mem_cons_of_mem _ hq))
    simp only [pot, distSq]
    grind

theorem main_bound (ps : List Triple) (hf : ∀ p ∈ ps, Free p)
    (x y z tx ty tz : Rat) (hx : D x tx) (hy : D y ty) (hz : D z tz)
    (hm : Mid x y z) (ht : Mid tx ty tz) :
    2 * (pot Triple.y ps + V y + W ty) + distSq ps + sqDist x z + sqDist tx tz ≤
      (pot Triple.x ps + V x + W tx) + (pot Triple.z ps + V z + W tz) := by
  have hf' := free_identity ps hf
  have ht' := terminal_bound x y z tx ty tz hx hy hz hm ht
  grind

end Behrend.Seeds

#print axioms Behrend.Seeds.fibre
#print axioms Behrend.Seeds.no_wrap
#print axioms Behrend.Seeds.no_positive_wrap
#print axioms Behrend.Seeds.ordinary_identity
#print axioms Behrend.Seeds.negative_identity
#print axioms Behrend.Seeds.terminal_bound
#print axioms Behrend.Seeds.free_identity
#print axioms Behrend.Seeds.main_bound
