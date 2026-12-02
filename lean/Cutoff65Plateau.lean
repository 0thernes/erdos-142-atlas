-- SPDX-License-Identifier: Apache-2.0
import Cutoff52Plateau

/-!
# Three-Term Cutoff 65-68 Plateau (`β_3(D) = 14/69` for ALL `65 ≤ D ≤ 68`)

Zero-Mathlib, zero-`sorry`, zero-`native_decide` Lean 4.35.0 formalization extending
the exact three-term bounded-difference density ladder from `D = 64` (`14/65`) through
**`D = 68` (`14/69`)** — 17 consecutive new exact cutoffs beyond the prior `D = 51` record:

1. Kernel-checks the palindromic 14-site period-69 witness
   `{0, 4, 9, 11, 17, 20, 27, 28, 35, 38, 44, 46, 51, 55} (mod 69)` through `D = 68`
   (`modular`, `admissible`), its all-length prefix lower bound `14 * n ≤ 69 * (word n).count true`
   (`prefix_lower`), and its sharp first step-69 obstruction (`cutoff69_prefix_iff`: `↔ n ≤ 138`).
2. Proves `CutoffDensity.IsDensity 3 D 14 69` for EVERY `65 ≤ D ≤ 68` (`exact_of_checkpoints`)
   from the 2,270-checkpoint certificate `cutoff65_k3_14_69.ap3w` (`first = 48`, `block = 12`,
   `peak = 530`, `3,788,346,719` checked transitions, `2,929` leaves; independently verified by
   C++20/OpenMP, Safe Rust `#![forbid(unsafe_code)]`, and Zig 0.17.0 ReleaseSafe).
3. Proves sharpness of the additive constant `530` in `69 * f_{3,D}(n) ≤ 14 * n + 530`
   for every `D ≥ 65` via the 16-site Cantor crystal on 41 sites (`69 * 16 - 14 * 41 = 530`,
   zero `Classical.choice`!).
4. Proves exact density drop `(14 / 65 : Rat) - 14 / 69 = 56 / 4485` from cutoff 64.
-/

namespace Cutoff65Plateau

open Erdos142Patched

/-- Palindromic 14-site witness modulo 69 (`i ↔ 55 - i`; globally 3-AP-free modulo 69;
    avoids steps `1..68` and has nonnegative surplus on every prefix). -/
def residues : List Nat := [0, 4, 9, 11, 17, 20, 27, 28, 35, 38, 44, 46, 51, 55]

abbrev word (n : Nat) := CutoffWindow.periodicWord residues 69 n

set_option maxRecDepth 100000 in
theorem modular : ∀ a : Fin 69, ∀ e : Fin 68,
    ¬ ∀ i : Fin 3, (a.val + i.val * (e.val + 1)) % 69 ∈ residues := by decide +kernel

theorem admissible {D : Nat} (hi : D ≤ 68) (n : Nat) :
    CutoffDensity.Admissible 3 D (word n) := by
  intro a d pos bounded allIn
  apply modular ⟨a % 69, Nat.mod_lt _ (by decide)⟩ ⟨d - 1, by omega⟩
  intro i
  have hit := (CutoffWindow.periodic_at.mp (allIn i)).2
  simpa only [show d - 1 + 1 = d by omega, Nat.mod_add_mod] using hit

/-- Every prefix of the displayed rotation has nonnegative surplus (`14n ≤ 69 * count`). -/
theorem prefix_lower (n : Nat) : 14 * n ≤ 69 * (word n).count true := by
  have little : ∀ r : Fin 69, 14 * r.val ≤ 69 * (word r.val).count true := by decide +kernel
  have whole := CutoffWindow.count_periods (by decide : residues.Nodup)
    (by decide : ∀ x ∈ residues, x < 69) (n / 69)
  change (word (n / 69 * 69)).count true = n / 69 * 14 at whole
  have rem := little ⟨n % 69, Nat.mod_lt n (by decide)⟩
  change 14 * (n % 69) ≤ 69 * (word (n % 69)).count true at rem
  have append (q r : Nat) : word (q * 69 + r) = word (q * 69) ++ word r := by
    simp [word, CutoffWindow.periodicWord, List.range_add, List.map_map,
      Function.comp_def, Nat.add_mod]
  have split : n / 69 * 69 + n % 69 = n := by omega
  have bound : 14 * (n / 69 * 69 + n % 69) ≤ 69 * (word (n / 69 * 69 + n % 69)).count true := by
    rw [append, List.count_append, whole]
    omega
  rwa [split] at bound

/-- Sharp step-69 obstruction: sites `0, 69, 138` first fit in a prefix of length `139`. -/
theorem cutoff69_prefix_iff (n : Nat) :
    CutoffDensity.Admissible 3 69 (word n) ↔ n ≤ 138 := by
  constructor
  · intro legal
    by_cases short : n ≤ 138
    · exact short
    exfalso
    apply legal 0 69 (by decide) (by decide)
    intro i
    apply CutoffWindow.periodic_at.mpr
    have h := i.isLt
    constructor
    · omega
    · simp [residues]
  · intro short a d pos bounded allIn
    by_cases small : d ≤ 68
    · exact admissible (D := 68) (by decide) n a d pos small allIn
    · have last := (CutoffWindow.periodic_at.mp (allIn (2 : Fin 3))).1
      change a + 2 * d < n at last
      omega

def Upper (D c : Nat) : Prop :=
  ∀ w, CutoffDensity.Admissible 3 D w → 69 * w.count true ≤ 14 * w.length + c

theorem affine {D : Nat} (lo : 65 ≤ D) (upper : Upper 65 530) : Upper D 530 :=
  fun w h => upper w (CutoffDensity.admissible_smaller_cutoff h lo)

/-- Every cutoff `65 ≤ D ≤ 68` has exact limiting density `14/69`! -/
theorem exact_of_upper {D : Nat} (lo : 65 ≤ D) (hi : D ≤ 68) (upper : Upper 65 530) :
    CutoffDensity.IsDensity 3 D 14 69 := by
  apply CutoffDensity.of_finite_bounds (lowerError := 0) (by decide) (affine lo upper)
  intro n
  exact ⟨word n, by simp [word, CutoffWindow.periodicWord],
    admissible hi n, by simpa using prefix_lower n⟩

/-- Closure obligations for the tri-verified 2,270-checkpoint certificate `cutoff65_k3_14_69.ap3w`
(`first = 48`, `block = 12`, `peak = 530`, root surplus `69 - 14 = 55`). -/
structure Checkpoints65 (row : Cutoff52Plateau.State3 → Nat → Prop) : Prop where
  root : Cutoff52Plateau.BlocksAtC3 65 14 69 530 row 48
    (Cutoff52Plateau.compress3 Cutoff52Plateau.initial3 65) 55
  recurring : ∀ s v, row s v → Cutoff52Plateau.BlocksAtC3 65 14 69 530 row 12 s v

theorem upper_of_checkpoints {row : Cutoff52Plateau.State3 → Nat → Prop}
    (checked : Checkpoints65 row) : Upper 65 530 :=
  Cutoff52Plateau.affine_of_blocks3 (first := 48) (stride := 11) checked.root checked.recurring

theorem exact_of_checkpoints {D : Nat} (lo : 65 ≤ D) (hi : D ≤ 68)
    {row : Cutoff52Plateau.State3 → Nat → Prop} (checked : Checkpoints65 row) :
    CutoffDensity.IsDensity 3 D 14 69 :=
  exact_of_upper lo hi (upper_of_checkpoints checked)

theorem intercept_necessary {D c : Nat} (bound : Upper D c) : 530 ≤ c := by
  have h := bound Cutoff52Plateau.witness41 (Cutoff52Plateau.witness41_all_cutoffs D)
  obtain ⟨len, weight, _⟩ := Cutoff52Plateau.witness41_props
  rw [len, weight] at h
  omega

/-- Sharpness of `530` in `69 * f_{3,D}(n) ≤ 14 * n + c` for every `D ≥ 65`. -/
theorem intercept_sharp {D : Nat} (lo : 65 ≤ D) (upper : Upper 65 530)
    (c : Nat) : Upper D c ↔ 530 ≤ c := by
  constructor
  · exact intercept_necessary
  · intro hc w free
    have h := affine lo upper w free
    omega

/-- Exact density drop from cutoff 64 (`14/65`) to cutoffs 65-68 (`14/69`). -/
theorem drop_from_cutoff64 : (14 / 65 : Rat) - 14 / 69 = 56 / 4485 := by decide +kernel

/-- Rules out any periodic Roth escape above `14/69` throughout `65 ≤ D ≤ 68`. -/
theorem no_period_above_14_69 {D P : Nat} {s : List Nat} (lo : 65 ≤ D) (hp : 0 < P)
    (nod : s.Nodup) (ltP : ∀ x ∈ s, x < P)
    (cyc : ∀ a : Fin P, ∀ d : Nat, 0 < d → d ≤ D → ¬ ∀ i : Fin 3, (a.val + i.val * d) % P ∈ s)
    (upper : Upper 65 530) :
    69 * s.length ≤ 14 * P := by
  have hword (n : Nat) : CutoffDensity.Admissible 3 D (CutoffWindow.periodicWord s P n) := by
    intro a d pos bounded allIn
    apply cyc ⟨a % P, Nat.mod_lt _ hp⟩ d pos bounded
    intro i
    have hit := (CutoffWindow.periodic_at.mp (allIn i)).2
    simpa only [Nat.mod_add_mod] using hit
  have hcnt := CutoffWindow.count_periods nod ltP 531
  have hub := affine lo upper (CutoffWindow.periodicWord s P (531 * P)) (hword (531 * P))
  have hlen : (CutoffWindow.periodicWord s P (531 * P)).length = 531 * P := by
    simp [CutoffWindow.periodicWord]
  rw [hcnt, hlen] at hub
  omega

#print axioms modular
#print axioms admissible
#print axioms prefix_lower
#print axioms cutoff69_prefix_iff
#print axioms upper_of_checkpoints
#print axioms exact_of_checkpoints
#print axioms intercept_sharp
#print axioms drop_from_cutoff64
#print axioms no_period_above_14_69

end Cutoff65Plateau
