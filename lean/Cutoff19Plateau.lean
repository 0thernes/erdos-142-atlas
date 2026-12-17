import CutoffWindow

/-! Finite equality cases for the three-term, bounded-step density 8/27.
Cutoff19Tree now proves the affine upper bound independently of the graph replay. The periodic
construction and its exact occupancy are proved here for every prefix
length of the form 27q + 14. -/
namespace Cutoff19Plateau
open Erdos142Patched

/-- Lorenz and Stephanie Halbeisen (2005, p. 119) list these eight residues
modulo 27. Their ternary digits are all zero or one. -/
def residues : List Nat := [0, 1, 3, 4, 9, 10, 12, 13]

abbrev word (n : Nat) := CutoffWindow.periodicWord residues 27 n

set_option maxRecDepth 30000 in
private theorem modular : ∀ a : Fin 27, ∀ e : Fin 26,
    ¬ ∀ i : Fin 3, (a.val + i.val * (e.val + 1)) % 27 ∈ residues := by decide +kernel

/-- Every prefix avoids all three-term progressions with steps 1 through 26. -/
theorem admissible {D : Nat} (hi : D ≤ 26) (n : Nat) :
    CutoffDensity.Admissible 3 D (word n) := by
  intro a d pos bounded allIn
  apply modular ⟨a % 27, Nat.mod_lt _ (by decide)⟩ ⟨d - 1, by omega⟩
  intro i
  have hit := (CutoffWindow.periodic_at.mp (allIn i)).2
  simpa only [show d - 1 + 1 = d by omega, Nat.mod_add_mod] using hit

/-- Each full period contributes eight sites. The next fourteen sites contain
all eight occupied residues of the next period. -/
theorem prefix_count (q : Nat) : (word (27 * q + 14)).count true = 8 * (q + 1) := by
  have full := CutoffWindow.count_periods (by decide : residues.Nodup)
    (by decide : ∀ x ∈ residues, x < 27) q
  change (word (q * 27)).count true = q * 8 at full
  have split : word (q * 27 + 14) = word (q * 27) ++ word 14 := by
    simp [word, CutoffWindow.periodicWord, List.range_add, List.map_map,
      Function.comp_def, Nat.add_mod]
  rw [Nat.mul_comm 27 q, split, List.count_append, full,
      show (word 14).count true = 8 by decide]
  omega

/-- An admissible word's count obeys the affine inequality at the chosen cutoff. -/
def Upper (D c : Nat) : Prop :=
  ∀ w, CutoffDensity.Admissible 3 D w → 27 * w.count true ≤ 8 * w.length + c

/-- At length 27q + 14 the feasible occupancy thresholds are precisely
those at most 8(q + 1). See Cutoff19Rigidity.threshold_iff for the unconditional theorem. -/
theorem threshold_iff_of_upper {D : Nat} (lo : 19 ≤ D) (hi : D ≤ 26)
    (upper : Upper 19 104) (q t : Nat) :
    (∃ w : List Bool, w.length = 27 * q + 14 ∧ CutoffDensity.Admissible 3 D w ∧
      t ≤ w.count true) ↔ t ≤ 8 * (q + 1) := by
  constructor
  · rintro ⟨w, len, legal, ht⟩
    have bound := upper w (CutoffDensity.admissible_smaller_cutoff legal lo)
    rw [len] at bound
    omega
  · intro ht
    exact ⟨word _, by simp [word, CutoffWindow.periodicWord], admissible hi _,
      (prefix_count q).symm ▸ ht⟩

/-- The 14-site word alone forces the affine intercept at this slope. -/
theorem intercept_necessary {D c : Nat} (hi : D ≤ 26) (bound : Upper D c) : 104 ≤ c := by
  have h := bound _ (admissible hi 14)
  have weight : (word 14).count true = 8 := prefix_count 0
  have len : (word 14).length = 14 := by simp [word, CutoffWindow.periodicWord]
  rw [len, weight] at h
  omega

end Cutoff19Plateau
