import Cutoff19Rigidity

/-! Exact sensitivity to arbitrary forbidden steps, and both endpoints. -/
namespace Cutoff19Steps
open CutoffDensity Cutoff19Plateau Cutoff19Rigidity StrictPrefixCertEngine
open Erdos142Patched.CutoffWindow

/-- Only positive steps matter. The predicate may also describe an infinite set. -/
def Avoids (S : Nat → Prop) (w : List Bool) : Prop :=
  ∀ a d : Nat, 0 < d → S d → ¬ ∀ i : Fin 3, w[a + i.val*d]? = some true

/-- The periodic prefix contains a triple of step d precisely when the step
is a multiple of 27 and there is enough space, starting at zero. -/
theorem step_iff (n d : Nat) :
    (∃ a, ∀ i : Fin 3, (word n)[a + i.val*d]? = some true) ↔
      d % 27 = 0 ∧ 2*d < n := by
  constructor
  · rintro ⟨a, hits⟩
    have last := (periodic_at.mp (hits (2 : Fin 3))).1
    change a + 2*d < n at last
    refine ⟨?_, by omega⟩
    by_cases zero : d % 27 = 0
    · exact zero
    exfalso
    apply admissible (D := 26) (by decide) n a (d % 27) (by omega) (by omega)
    intro i
    have mem := (periodic_at.mp (hits i)).2
    apply periodic_at.mpr
    constructor
    · have sz := (periodic_at.mp (hits i)).1
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left _
        (Nat.mod_le d 27)) _) sz
    · rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      exact mem
  · rintro ⟨zero, len⟩
    refine ⟨0, ?_⟩
    intro i
    apply periodic_at.mpr
    constructor
    · rw [Nat.zero_add]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) len
    · simp [Nat.mul_mod _ d, zero, residues]

/-- At the distinguished lengths this is the exact condition for retaining
the old optimum after forbidding any further collection of steps. -/
theorem sensitivity (S : Nat → Prop) (core : ∀ d, 0 < d → d ≤ 19 → S d) (q : Nat) :
    (∃ w, List.length w = 27*q + 14 ∧ Avoids S w ∧ 8*(q+1) ≤ w.count true) ↔
      ∀ t, 0 < t → 2*t ≤ q → ¬ S (27*t) := by
  have ex := extremal (D := 19) (by decide) (by decide) q
  constructor
  · rintro ⟨w, len, legal, lb⟩ t pos fits hit
    have h19 : Admissible 3 19 w := fun a d hd h => legal a d hd (core d hd h)
    have bound := ex.2.2.2 w len h19
    have eq := bound.2.mp (Nat.le_antisymm bound.1 lb)
    rw [eq] at legal
    obtain ⟨a, h⟩ := (step_iff (27*q+14) (27*t)).mpr ⟨by omega, by omega⟩
    exact legal a (27*t) (by omega) hit h
  · intro clean
    refine ⟨word _, ex.2.1, ?_, Nat.le_of_eq ex.2.2.1.symm⟩
    intro a d pos inc hits
    obtain ⟨mult, fits⟩ := (step_iff (27*q+14) d).mp ⟨a, hits⟩
    have eq : 27 * (d / 27) = d := by omega
    exact clean (d / 27) (by omega) (by omega) (by rwa [eq])

theorem cutoff_iff {D : Nat} (lo : 19 ≤ D) (q : Nat) :
    (∃ w, List.length w = 27*q+14 ∧ Admissible 3 D w ∧ 8*(q+1) ≤ w.count true) ↔
      D ≤ 26 ∨ q ≤ 1 := by
  refine (sensitivity (fun d => d ≤ D) (fun _ _ h => Nat.le_trans h lo) q).trans ?_
  constructor
  · intro h
    by_cases hq : q ≤ 1
    · exact Or.inr hq
    have h1 := h 1 (by decide) (by omega)
    omega
  · intro h t ht hq
    omega

set_option maxRecDepth 30000 in
/-- A single length distinguishes every smaller cutoff from the plateau. -/
theorem below {D : Nat} (hi : D ≤ 18) :
    ∃ w, List.length w = 176 ∧ Admissible 3 D w ∧ w.count true = 57 := by
  let pat := periodicWord [1,3,4,8,9,11] 19 19
  have cyc : checkCyclicFree pat = true := by decide +revert
  refine ⟨periodicPrefix pat 176, periodicPrefix_length _ _,
    periodicPrefix_admissible (periodic_of_cyclic cyc (by show D < 19; omega)) _, ?_⟩
  unfold pat
  decide

theorem upper_iff (D : Nat) : Upper D 104 ↔ 19 ≤ D := by
  constructor
  · intro h
    apply Nat.le_of_not_gt
    intro small
    obtain ⟨w, len, ok, weight⟩ := below (D := D) (by omega)
    have bound := h w ok
    omega
  · exact fun lo w hw => Cutoff19Tree.upper w (admissible_smaller_cutoff hw lo)

/-- The entire infinite family of finite maxima characterizes the cutoff range. -/
theorem plateau_iff (D : Nat) :
    (∀ q t : Nat, (∃ w, List.length w = 27*q+14 ∧ Admissible 3 D w ∧ t ≤ w.count true) ↔
      t ≤ 8*(q+1)) ↔ 19 ≤ D ∧ D ≤ 26 := by
  constructor
  · intro h
    have lo : 19 ≤ D := by
      apply Nat.le_of_not_gt
      intro small
      obtain ⟨w, len, ok, weight⟩ := below (D := D) (by omega)
      have bad := (h 6 57).mp ⟨w, len, ok, Nat.le_of_eq weight.symm⟩
      omega
    have edge := (cutoff_iff lo 2).mp ((h 2 24).mpr (by decide))
    exact ⟨lo, by omega⟩
  · exact fun ⟨lo, hi⟩ => threshold_iff lo hi

end Cutoff19Steps

#print axioms Cutoff19Steps.step_iff
#print axioms Cutoff19Steps.sensitivity
#print axioms Cutoff19Steps.cutoff_iff
#print axioms Cutoff19Steps.below
#print axioms Cutoff19Steps.upper_iff
#print axioms Cutoff19Steps.plateau_iff
