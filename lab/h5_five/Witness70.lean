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

private def pow2 (k : Nat) : Nat :=
  match k with
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16
  | 5 => 32 | 6 => 64 | 7 => 128 | 8 => 256 | 9 => 512
  | 10 => 1024 | 11 => 2048 | 12 => 4096 | 13 => 8192 | 14 => 16384
  | 15 => 32768 | 16 => 65536 | 17 => 131072 | 18 => 262144 | 19 => 524288
  | 20 => 1048576 | 21 => 2097152 | 22 => 4194304 | 23 => 8388608 | 24 => 16777216
  | _ => 1

private def selFast (x y z : F) : Bool :=
  ((slice z) / pow2 (x.val + 5 * y.val)) % 2 == 1

private theorem selFast_eq (x y z : F) : selFast x y z = selected (x, y, z) := by
  revert x y z
  decide +kernel

private def checkDir (u v w : F) : Bool :=
  if u.val == 0 && v.val == 0 && w.val == 0 then true
  else
    (List.finRange 5).all fun x =>
    (List.finRange 5).all fun y =>
    (List.finRange 5).all fun z =>
      (List.finRange 5).any fun t =>
        !selFast (coord x u t) (coord y v t) (coord z w t)

private def checkAll : Bool :=
  (List.finRange 5).all fun u =>
  (List.finRange 5).all fun v =>
  (List.finRange 5).all fun w =>
    checkDir u v w

theorem size_selected : size selected = 70 := by decide +kernel

private theorem checkAll_true : checkAll = true := by decide +kernel

theorem lineFree_selected : LineFree selected := by
  intro x y z u v w hne
  have h1 := List.all_eq_true.mp checkAll_true u (List.mem_finRange u)
  have h2 := List.all_eq_true.mp h1 v (List.mem_finRange v)
  have h3 := List.all_eq_true.mp h2 w (List.mem_finRange w)
  have hnz : (u.val == 0 && v.val == 0 && w.val == 0) = false := by
    cases hu : u.val == 0
    · simp
    · cases hv : v.val == 0
      · simp
      · cases hw : w.val == 0
        · simp
        · exfalso
          apply hne
          have hu0 : u = 0 := Fin.ext (beq_iff_eq.mp hu)
          have hv0 : v = 0 := Fin.ext (beq_iff_eq.mp hv)
          have hw0 : w = 0 := Fin.ext (beq_iff_eq.mp hw)
          subst hu0 hv0 hw0; rfl
  simp only [checkDir, hnz, Bool.false_eq_true, ↓reduceIte] at h3
  have h4 := List.all_eq_true.mp h3 x (List.mem_finRange x)
  have h5 := List.all_eq_true.mp h4 y (List.mem_finRange y)
  have h6 := List.all_eq_true.mp h5 z (List.mem_finRange z)
  obtain ⟨t, _, ht⟩ := List.any_eq_true.mp h6
  refine ⟨t, ?_⟩
  rw [line, ← selFast_eq]
  simpa only [Bool.not_eq_true'] using ht

theorem lower_bound : ∃ S : Point → Bool, size S = 70 ∧ LineFree S :=
  ⟨selected, size_selected, lineFree_selected⟩

#print axioms lower_bound

end FivePointWitness
