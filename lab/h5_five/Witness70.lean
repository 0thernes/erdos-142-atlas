/-
Elsholtz, Führer, Füredi, Kovács, Pach, Simon and Velich,
Maximal line-free sets in F_p^n, arXiv:2310.03382v2, Fig. 4.
The five grids are read left to right, top row first, x right and y up.
This file checks only the lower bound. Lean 4.35, no external packages.
-/
import Std

namespace FivePointWitness

abbrev F := Fin 5
abbrev Point := F × F × F

def slice (z : F) : Nat :=
  match z.val with
  | 0 => 4415744
  | 1 => 32209826
  | 2 => 16686040
  | 3 => 12450520
  | _ => 32209826

def selected (p : Point) : Bool :=
  (slice p.2.2).testBit (p.1.val + 5 * p.2.1.val)

/-- Count each triple of residues once. -/
def size (S : Point → Bool) : Nat :=
  ((List.finRange 5).flatMap fun x =>
    (List.finRange 5).flatMap fun y =>
      (List.finRange 5).map fun z => S (x, y, z)).count true

/-- Affine coordinates in F₅, evaluated using natural representatives. -/
def coord (a d t : F) : F :=
  ⟨(a.val + t.val * d.val) % 5, Nat.mod_lt _ (by decide)⟩

def line (a d : Point) (t : F) : Point :=
  (coord a.1 d.1 t, coord a.2.1 d.2.1 t, coord a.2.2 d.2.2 t)

def LineFree (S : Point → Bool) : Prop :=
  ∀ x y z u v w : F, (u, v, w) ≠ ((0, 0, 0) : Point) →
    ∃ t : F, S (line (x, y, z) (u, v, w) t) = false

set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

theorem size_selected : size selected = 70 := by decide +kernel

theorem lineFree_selected : LineFree selected := by
  unfold LineFree
  decide +kernel

theorem lower_bound : ∃ S : Point → Bool, size S = 70 ∧ LineFree S :=
  ⟨selected, size_selected, lineFree_selected⟩

#print axioms lower_bound

end FivePointWitness
