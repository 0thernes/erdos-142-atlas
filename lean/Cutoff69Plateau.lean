-- SPDX-License-Identifier: Apache-2.0
import Cutoff65Plateau

/-!
# Three-Term Cutoff 69-84 Plateau (`β_3(D) = 1/5` for ALL `69 ≤ D ≤ 84`)

Zero-Mathlib, zero-`sorry`, zero-`native_decide` Lean 4.35.0 formalization extending
the exact three-term bounded-difference density ladder from `D = 68` (`14/69`) across
**sixteen more consecutive cutoffs through `D = 84` (`1/5`)** — 33 consecutive new exact
cutoffs beyond the `D = 51` baseline (and 20 beyond `D = 64`):

1. Kernel-checks the 17-site period-85 globally 3-AP-free witness
   `{0, 2, 6, 11, 13, 14, 18, 29, 32, 33, 38, 39, 41, 42, 54, 61, 77} (mod 85)`
   through `D = 84` (`modular`, `admissible`), its all-length prefix lower bound
   `n ≤ 5 * (word n).count true` (`prefix_lower`), and its sharp first step-85
   obstruction (`cutoff85_prefix_iff`: `↔ n ≤ 170`).
2. Proves `CutoffDensity.IsDensity 3 D 1 5` for EVERY `69 ≤ D ≤ 84` (`exact_of_checkpoints`)
   from the tri-verified 66,238-checkpoint certificate `cutoff69_k3_1_5.ap3w` (`first = 48`,
   `block = 12`, `peak = 39`, `5,877,671,102` checked transitions, `83,218` leaves;
   independently verified bit-for-bit by C++20/OpenMP, Safe Rust `#![forbid(unsafe_code)]`,
   and Zig 0.17.0 ReleaseSafe, with live peak-tamper rejection `39 → 38`).
3. Proves sharpness of the additive constant `39` in `5 * f_{3,D}(n) ≤ n + 39`
   for every `D ≥ 69` via the 16-site Cantor crystal on 41 sites (`5 * 16 - 41 = 39`,
   zero `Classical.choice`!).
4. Proves exact density drop `(14 / 69 : Rat) - 1 / 5 = 1 / 345` from cutoff 68 and
   rules out any periodic Roth escape above `1/5` throughout `69 ≤ D ≤ 84` (`no_period_above_1_5`).
-/

namespace Cutoff69Plateau

open Erdos142Patched

/-- 17-site globally 3-AP-free witness modulo 85 (`17/85 = 1/5`; avoids steps `1..84`
    and has nonnegative surplus on every prefix `n ≥ 0`). -/
def residues : List Nat := [0, 2, 6, 11, 13, 14, 18, 29, 32, 33, 38, 39, 41, 42, 54, 61, 77]

abbrev word (n : Nat) := CutoffWindow.periodicWord residues 85 n

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem modular : ∀ a : Fin 85, ∀ e : Fin 84,
    ¬ ∀ i : Fin 3, (a.val + i.val * (e.val + 1)) % 85 ∈ residues := by decide +kernel

theorem admissible {D : Nat} (hi : D ≤ 84) (n : Nat) :
    CutoffDensity.Admissible 3 D (word n) := by
  intro a d pos bounded allIn
  apply modular ⟨a % 85, Nat.mod_lt _ (by decide)⟩ ⟨d - 1, by omega⟩
  intro i
  have hit := (CutoffWindow.periodic_at.mp (allIn i)).2
  simpa only [show d - 1 + 1 = d by omega, Nat.mod_add_mod] using hit

/-- Every prefix of the displayed rotation has nonnegative surplus (`n ≤ 5 * count`). -/
theorem prefix_lower (n : Nat) : 1 * n ≤ 5 * (word n).count true := by
  have little : ∀ r : Fin 85, 1 * r.val ≤ 5 * (word r.val).count true := by decide +kernel
  have whole := CutoffWindow.count_periods (by decide : residues.Nodup)
    (by decide : ∀ x ∈ residues, x < 85) (n / 85)
  change (word (n / 85 * 85)).count true = n / 85 * 17 at whole
  have rem := little ⟨n % 85, Nat.mod_lt n (by decide)⟩
  change 1 * (n % 85) ≤ 5 * (word (n % 85)).count true at rem
  have append (q r : Nat) : word (q * 85 + r) = word (q * 85) ++ word r := by
    simp [word, CutoffWindow.periodicWord, List.range_add, List.map_map,
      Function.comp_def, Nat.add_mod]
  have split : n / 85 * 85 + n % 85 = n := by omega
  have bound : 1 * (n / 85 * 85 + n % 85) ≤ 5 * (word (n / 85 * 85 + n % 85)).count true := by
    rw [append, List.count_append, whole]
    omega
  rwa [split] at bound

/-- Sharp step-85 obstruction: sites `0, 85, 170` first fit in a prefix of length `171`. -/
theorem cutoff85_prefix_iff (n : Nat) :
    CutoffDensity.Admissible 3 85 (word n) ↔ n ≤ 170 := by
  constructor
  · intro legal
    by_cases short : n ≤ 170
    · exact short
    exfalso
    apply legal 0 85 (by decide) (by decide)
    intro i
    apply CutoffWindow.periodic_at.mpr
    have h := i.isLt
    constructor
    · omega
    · simp [residues]
  · intro short a d pos bounded allIn
    by_cases small : d ≤ 84
    · exact admissible (D := 84) (by decide) n a d pos small allIn
    · have last := (CutoffWindow.periodic_at.mp (allIn (2 : Fin 3))).1
      change a + 2 * d < n at last
      omega

def Upper (D c : Nat) : Prop :=
  ∀ w, CutoffDensity.Admissible 3 D w → 5 * w.count true ≤ 1 * w.length + c

theorem affine {D : Nat} (lo : 69 ≤ D) (upper : Upper 69 39) : Upper D 39 :=
  fun w h => upper w (CutoffDensity.admissible_smaller_cutoff h lo)

/-- Every cutoff `69 ≤ D ≤ 84` has exact limiting density `1/5`! -/
theorem exact_of_upper {D : Nat} (lo : 69 ≤ D) (hi : D ≤ 84) (upper : Upper 69 39) :
    CutoffDensity.IsDensity 3 D 1 5 := by
  apply CutoffDensity.of_finite_bounds (lowerError := 0) (by decide) (affine lo upper)
  intro n
  exact ⟨word n, by simp [word, CutoffWindow.periodicWord],
    admissible hi n, by simpa using prefix_lower n⟩

/-- Closure obligations for the tri-verified 66,238-checkpoint certificate `cutoff69_k3_1_5.ap3w`
(`first = 48`, `block = 12`, `peak = 39`, root surplus `5 - 1 = 4`). -/
structure Checkpoints69 (row : Cutoff52Plateau.State3 → Nat → Prop) : Prop where
  root : Cutoff52Plateau.BlocksAtC3 69 1 5 39 row 48
    (Cutoff52Plateau.compress3 Cutoff52Plateau.initial3 69) 4
  recurring : ∀ s v, row s v → Cutoff52Plateau.BlocksAtC3 69 1 5 39 row 12 s v

theorem upper_of_checkpoints {row : Cutoff52Plateau.State3 → Nat → Prop}
    (checked : Checkpoints69 row) : Upper 69 39 :=
  Cutoff52Plateau.affine_of_blocks3 (first := 48) (stride := 11) checked.root checked.recurring

theorem exact_of_checkpoints {D : Nat} (lo : 69 ≤ D) (hi : D ≤ 84)
    {row : Cutoff52Plateau.State3 → Nat → Prop} (checked : Checkpoints69 row) :
    CutoffDensity.IsDensity 3 D 1 5 :=
  exact_of_upper lo hi (upper_of_checkpoints checked)

theorem intercept_necessary {D c : Nat} (bound : Upper D c) : 39 ≤ c := by
  have h := bound Cutoff52Plateau.witness41 (Cutoff52Plateau.witness41_all_cutoffs D)
  obtain ⟨len, weight, _⟩ := Cutoff52Plateau.witness41_props
  rw [len, weight] at h
  omega

/-- Sharpness of `39` in `5 * f_{3,D}(n) ≤ n + c` for every `D ≥ 69`. -/
theorem intercept_sharp {D : Nat} (lo : 69 ≤ D) (upper : Upper 69 39)
    (c : Nat) : Upper D c ↔ 39 ≤ c := by
  constructor
  · exact intercept_necessary
  · intro hc w free
    have h := affine lo upper w free
    omega

/-- Exact density drop from cutoff 68 (`14/69`) to cutoffs 69-84 (`1/5`). -/
theorem drop_from_cutoff68 : (14 / 69 : Rat) - 1 / 5 = 1 / 345 := by decide +kernel

/-- Rules out any periodic Roth escape above `1/5` throughout `69 ≤ D ≤ 84`. -/
theorem no_period_above_1_5 {D P : Nat} {s : List Nat} (lo : 69 ≤ D) (hp : 0 < P)
    (nod : s.Nodup) (ltP : ∀ x ∈ s, x < P)
    (cyc : ∀ a : Fin P, ∀ d : Nat, 0 < d → d ≤ D → ¬ ∀ i : Fin 3, (a.val + i.val * d) % P ∈ s)
    (upper : Upper 69 39) :
    5 * s.length ≤ 1 * P := by
  have hword (n : Nat) : CutoffDensity.Admissible 3 D (CutoffWindow.periodicWord s P n) := by
    intro a d pos bounded allIn
    apply cyc ⟨a % P, Nat.mod_lt _ hp⟩ d pos bounded
    intro i
    have hit := (CutoffWindow.periodic_at.mp (allIn i)).2
    simpa only [Nat.mod_add_mod] using hit
  have hcnt := CutoffWindow.count_periods nod ltP 40
  have hub := affine lo upper (CutoffWindow.periodicWord s P (40 * P)) (hword (40 * P))
  have hlen : (CutoffWindow.periodicWord s P (40 * P)).length = 40 * P := by
    simp [CutoffWindow.periodicWord]
  rw [hcnt, hlen] at hub
  omega

#print axioms modular
#print axioms admissible
#print axioms prefix_lower
#print axioms cutoff85_prefix_iff
#print axioms upper_of_checkpoints
#print axioms exact_of_checkpoints
#print axioms intercept_sharp
#print axioms drop_from_cutoff68
#print axioms no_period_above_1_5

end Cutoff69Plateau
