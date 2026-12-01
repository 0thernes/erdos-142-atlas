import Cutoff23Plateau

/-! A period-35 witness for four-term bounded-difference densities.
The cyclic checks use steps 1 through D, including nonunits modulo 35. -/
namespace Cutoff27Period35
open Erdos142Patched

/-- Occupied residues in 11101101010010100000101000100110000, indexed from zero. -/
def residues : List Nat := [0, 1, 2, 4, 5, 7, 9, 12, 14, 20, 22, 26, 29, 30]

abbrev word (n : Nat) := CutoffWindow.periodicWord residues 35 n

set_option maxRecDepth 40000 in
theorem modular : ∀ a : Fin 35, ∀ e : Fin 34,
    ¬ ∀ i : Fin 4, (a.val + i.val * (e.val + 1)) % 35 ∈ residues := by decide +kernel

theorem admissible {D : Nat} (hi : D ≤ 34) (n : Nat) :
    CutoffDensity.Admissible 4 D (word n) := by
  intro a d pos bounded allIn
  apply modular ⟨a % 35, Nat.mod_lt _ (by decide)⟩ ⟨d - 1, by omega⟩
  intro i
  have hit := (CutoffWindow.periodic_at.mp (allIn i)).2
  simpa only [show d - 1 + 1 = d by omega, Nat.mod_add_mod] using hit

/-- This rotation has nonnegative surplus even in each incomplete period. -/
theorem prefix_lower (n : Nat) : 2 * n ≤ 5 * (word n).count true := by
  have little : ∀ r : Fin 35, 2 * r.val ≤ 5 * (word r.val).count true := by decide +kernel
  have full := CutoffWindow.count_periods (by decide : residues.Nodup)
    (by decide : ∀ x ∈ residues, x < 35) (n / 35)
  change (word (n / 35 * 35)).count true = n / 35 * 14 at full
  have rem := little ⟨n % 35, Nat.mod_lt n (by decide)⟩
  change 2 * (n % 35) ≤ 5 * (word (n % 35)).count true at rem
  have append (q r : Nat) : word (q * 35 + r) = word (q * 35) ++ word r := by
    simp [word, CutoffWindow.periodicWord, List.range_add, List.map_map,
      Function.comp_def, Nat.add_mod]
  have split : n / 35 * 35 + n % 35 = n := by omega
  have bound : 2 * (n / 35 * 35 + n % 35) ≤ 5 * (word (n / 35 * 35 + n % 35)).count true := by
    rw [append, List.count_append, full]
    omega
  rwa [split] at bound

theorem density_lower {D a b : Nat} (hi : D ≤ 34) (density : CutoffDensity.IsDensity 4 D a b) :
    2 * b ≤ 5 * a := by
  have lower := CutoffWindow.density_lower_of_period (by decide : 0 < 35)
    (by decide : residues.Nodup) (by decide : ∀ x ∈ residues, x < 35)
    (admissible hi) density
  change b * 14 ≤ a * 35 at lower
  omega

/-- The lower bound is intrinsic to the word. The upper input is the existing
all-length affine inequality at cutoff 23, established by external replay. -/
theorem density_bracket_of_upper {D a b : Nat} (lo : 23 ≤ D) (hi : D ≤ 34)
    (upper : Cutoff23Plateau.Upper 23 166) (density : CutoffDensity.IsDensity 4 D a b) :
    2 * b ≤ 5 * a ∧ a * 27 ≤ b * 11 :=
  ⟨density_lower hi density, CertificateGap.density_upper_of_affine density
    (Cutoff23Plateau.affine lo upper)⟩

theorem bracket_width : (11/27 : Rat) - 2/5 = 1/135 := by decide +kernel

/-- At cutoff 35, sites 0, 35, 70, 105 form the first forbidden progression. -/
theorem cutoff35_prefix_iff (n : Nat) :
    CutoffDensity.Admissible 4 35 (word n) ↔ n ≤ 105 := by
  constructor
  · intro legal
    by_cases short : n ≤ 105
    · exact short
    exfalso
    apply legal 0 35 (by decide) (by decide)
    intro i
    apply CutoffWindow.periodic_at.mpr
    have h := i.isLt
    constructor
    · omega
    · simp [residues]
  · intro short a d pos bounded allIn
    by_cases small : d ≤ 34
    · exact admissible (D := 34) (by decide) n a d pos small allIn
    · have last := (CutoffWindow.periodic_at.mp (allIn (3 : Fin 4))).1
      change a + 3 * d < n at last
      omega

/-- Occupied residues in one period. Positive steps may revisit a residue. -/
def CyclicAt (P D : Nat) (s : List Nat) : Prop :=
  s.Nodup ∧ (∀ x ∈ s, x < P) ∧ ∀ a : Fin P, ∀ d : Nat, 0 < d → d ≤ D →
    ¬ ∀ i : Fin 4, (a.val + i.val * d) % P ∈ s

abbrev Cyclic (D : Nat) (s : List Nat) := CyclicAt 35 D s

theorem cyclic_witness {D : Nat} (hi : D ≤ 34) : Cyclic D residues := by
  refine ⟨by decide, by decide, ?_⟩
  intro a d pos bounded
  simpa only [show d - 1 + 1 = d by omega] using modular a ⟨d - 1, by omega⟩

/-- The supplied cutoff-22 cap is the separate period-35 UNSAT instance.
This transfers its cap to each stronger cutoff; the displayed word attains it. -/
theorem period35_cap_of_cap22 {D : Nat} (lo : 22 ≤ D) (hi : D ≤ 34)
    (cap : ∀ s, Cyclic 22 s → s.length ≤ 14) :
    (Cyclic D residues ∧ residues.length = 14) ∧ ∀ s, Cyclic D s → s.length ≤ 14 := by
  refine ⟨⟨cyclic_witness hi, rfl⟩, ?_⟩
  intro s h
  exact cap s ⟨h.1, h.2.1, fun a d pos le => h.2.2 a d pos (Nat.le_trans le lo)⟩

/-- With a cutoff at least the period, any occupied residue repeats four times. -/
theorem empty_of_period_le_cutoff {P D : Nat} {s : List Nat}
    (small : P ≤ D) (legal : CyclicAt P D s) : s = [] := by
  cases s with
  | nil => rfl
  | cons x xs =>
    exfalso
    have member : x ∈ x :: xs := by simp
    have lt := legal.2.1 x member
    apply legal.2.2 ⟨x, lt⟩ P (by omega) small
    intro i
    simpa [Nat.add_mod, Nat.mod_eq_of_lt lt] using member

/-- The external exhaustive search rejects weight above 2P/5 at these 54 periods. -/
def Periods28To81Cap : Prop := ∀ P s, 28 ≤ P → P ≤ 81 → CyclicAt P 27 s →
  5 * s.length ≤ 2 * P

/-- Transfer the 54 finite search results to all positive periods up to 81
and every cutoff at least 27. The witness attains the cap through cutoff 34. -/
theorem bounded_period_cap {D P : Nat} {s : List Nat} (lo : 27 ≤ D) (small : P ≤ 81)
    (legal : CyclicAt P D s) (cap : Periods28To81Cap) : 5 * s.length ≤ 2 * P := by
  by_cases short : P ≤ 27
  · rw [empty_of_period_le_cutoff (Nat.le_trans short lo) legal]
    simp
  · exact cap P s (by omega) small
      ⟨legal.1, legal.2.1, fun a d pos le => legal.2.2 a d pos (Nat.le_trans le lo)⟩

theorem attaining_period_ge_108 {D P : Nat} {s : List Nat} (lo : 27 ≤ D) (hp : 0 < P)
    (legal : CyclicAt P D s) (attains : 27 * s.length = 11 * P)
    (cap : Periods28To81Cap) : 108 ≤ P := by
  have large : 81 < P := by
    by_cases small : P ≤ 81
    · have bound := bounded_period_cap lo small legal cap
      omega
    · omega
  have multiple : P = 27 * (5 * s.length - 2 * P) := by omega
  omega

end Cutoff27Period35
