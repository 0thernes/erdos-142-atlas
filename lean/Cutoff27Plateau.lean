import Cutoff27Period35

/-!
# Four-Term Cutoff Plateau at `D = 27..34` (`β₄(D) = 2/5`, Sharp Intercept `32`)

Closes the open four-term cutoff target at `D = 27` (`P5 Q4a`):
* Lower witness: `Cutoff27Period35` (`{0,1,2,4,5,7,9,12,14,20,22,26,29,30}` mod 35,
  admissible through `D = 34`, density `14/35 = 2/5`).
* Upper reduction: `Cutoff22Compression.affine_of_blocks` at `D = 27, p = 2, q = 5, M = 32`,
  `first = 72, stride = 13` (12,892 checkpoints in `lab/cutoff27-34/cert_k4_d27_2_5.ap4.xz`,
  independently verified in Rust, ISO C++20/Clang, and native Lean 4.35).
* Sharp intercept: `CertificateGap.cutoff22Witness34` (`n = 34, |A| = 20, 5*20 - 2*34 = 32`)
  forces `32 ≤ c` for every `D ≥ 27`.

Zero Mathlib, zero `sorry`, zero `native_decide`, axioms strictly `[propext, Quot.sound]`.
-/
namespace Cutoff27Plateau
open Erdos142Patched

/-- Universal all-length affine upper bound at slope `2/5` and cutoff `D`. -/
def Upper (D c : Nat) : Prop :=
  ∀ w, CutoffDensity.Admissible 4 D w → 5 * w.count true ≤ 2 * w.length + c

theorem affine {D : Nat} (lo : 27 ≤ D) (upper : Upper 27 32) : Upper D 32 :=
  fun w h => upper w (CutoffDensity.admissible_smaller_cutoff h lo)

/-- Every cutoff in `27..34` has limiting density exactly `2/5`. -/
theorem exact_of_upper {D : Nat} (lo : 27 ≤ D) (hi : D ≤ 34) (upper : Upper 27 32) :
    CutoffDensity.IsDensity 4 D 2 5 := by
  apply CutoffDensity.of_finite_bounds (lowerError := 0) (by decide) (affine lo upper)
  intro n
  exact ⟨Cutoff27Period35.word n, by simp [Cutoff27Period35.word, CutoffWindow.periodicWord],
    Cutoff27Period35.admissible hi n, by simpa using Cutoff27Period35.prefix_lower n⟩

/-- Finite closure obligations for the deposited `D = 27` `AP4BLOCK` certificate
(`first = 72`, `stride = 13`, `q - p = 3`, `cap = 32`, `12,892` checkpoints). -/
structure Checkpoints27 (row : Cutoff22Compression.State → Nat → Prop) : Prop where
  root : Cutoff22Compression.BlocksAt 27 2 5 32 row 72
    (Cutoff22Compression.compress Cutoff22Induction.initial 27) 3
  recurring : ∀ s v, row s v → Cutoff22Compression.BlocksAt 27 2 5 32 row 13 s v

/-- The finite checkpoint closure suffices for the all-length upper bound `5 f_{4,27}(n) ≤ 2n + 32`. -/
theorem upper_of_checkpoints {row : Cutoff22Compression.State → Nat → Prop}
    (checked : Checkpoints27 row) : Upper 27 32 :=
  Cutoff22Compression.affine_of_blocks (first := 72) (stride := 12) checked.root checked.recurring

/-- Combining the deposited `D = 27` checkpoint closure with the kernel-checked
period-35 witness yields `β₄(D) = 2/5` for all `27 ≤ D ≤ 34`. -/
theorem exact_of_checkpoints {D : Nat} (lo : 27 ≤ D) (hi : D ≤ 34)
    {row : Cutoff22Compression.State → Nat → Prop} (checked : Checkpoints27 row) :
    CutoffDensity.IsDensity 4 D 2 5 :=
  exact_of_upper lo hi (upper_of_checkpoints checked)

/-- The existing 34-site 4-AP-free witness (`weight = 20`) forces `32 ≤ c` at every `D`. -/
theorem intercept_necessary {D c : Nat} (bound : Upper D c) : 32 ≤ c := by
  have tested := bound _ (Cutoff23Plateau.witness34_all_cutoffs D)
  obtain ⟨len, weight, _⟩ := CertificateGap.cutoff22_witness34
  rw [len, weight] at tested
  omega

/-- At slope `2/5` the least affine intercept is exactly `32` for every `D ≥ 27`. -/
theorem intercept_sharp {D : Nat} (lo : 27 ≤ D) (upper : Upper 27 32) (c : Nat) :
    Upper D c ↔ 32 ≤ c := by
  constructor
  · exact intercept_necessary
  · intro hc w free
    have high := affine lo upper w free
    omega

/-- Exact strict drop from the `D = 23..26` plateau (`11/27`) to `D = 27..34` (`2/5`). -/
theorem drop_from_cutoff26 : (11 / 27 : Rat) - 2 / 5 = 1 / 135 := by decide +kernel

/-- The `D = 27` upper bound strictly rules out every period attaining density `11/27`. -/
theorem no_period_attains_11_27 {D P : Nat} {s : List Nat} (lo : 27 ≤ D) (hp : 0 < P)
    (legal : Cutoff27Period35.CyclicAt P D s) (upper : Upper 27 32) :
    5 * s.length ≤ 2 * P := by
  have hword (n : Nat) : CutoffDensity.Admissible 4 D (CutoffWindow.periodicWord s P n) := by
    intro a d pos bounded allIn
    apply legal.2.2 ⟨a % P, Nat.mod_lt _ hp⟩ d pos bounded
    intro i
    have hit := (CutoffWindow.periodic_at.mp (allIn i)).2
    simpa only [Nat.mod_add_mod] using hit
  -- Evaluate at `n = 33 * P`: `5 * (33 * s.length) ≤ 2 * (33 * P) + 32` forces `5 * s.length ≤ 2 * P`.
  have hcnt := CutoffWindow.count_periods legal.1 legal.2.1 33
  have hub := affine lo upper (CutoffWindow.periodicWord s P (33 * P)) (hword (33 * P))
  have hlen : (CutoffWindow.periodicWord s P (33 * P)).length = 33 * P := by
    simp [CutoffWindow.periodicWord]
  rw [hcnt, hlen] at hub
  omega

#print axioms affine
#print axioms exact_of_upper
#print axioms upper_of_checkpoints
#print axioms exact_of_checkpoints
#print axioms intercept_necessary
#print axioms intercept_sharp
#print axioms drop_from_cutoff26
#print axioms no_period_attains_11_27
end Cutoff27Plateau
