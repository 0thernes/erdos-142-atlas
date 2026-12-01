import CertificateGap
import Compression

/-! Four-term cutoff densities at 23 through 26. The only numerical upper
hypothesis is the affine inequality at cutoff 23. All lower bounds,
sharpness witnesses and the step-27 obstruction are checked internally. -/
namespace Cutoff23Plateau
open Erdos142Patched

/-- Occupied sites in the published period-27 word 111011011100000101010000000. -/
def residues : List Nat := [0,1,2,4,5,7,8,9,15,17,19]

abbrev word (n : Nat) := CutoffWindow.periodicWord residues 27 n

set_option maxRecDepth 30000 in
theorem modular : ∀ a : Fin 27, ∀ e : Fin 26,
    ¬ ∀ i : Fin 4, (a.val+i.val*(e.val+1))%27 ∈ residues := by decide +kernel

theorem admissible (n : Nat) : CutoffDensity.Admissible 4 26 (word n) := by
  intro a d pos bounded allIn
  apply modular ⟨a%27, Nat.mod_lt _ (by decide)⟩ ⟨d-1, by omega⟩
  intro i
  have hit := (CutoffWindow.periodic_at.mp (allIn i)).2
  simpa only [show d-1+1=d by omega, Nat.mod_add_mod] using hit

/-- Each complete period contributes eleven sites. Every remainder starts
in the displayed rotation and has nonnegative surplus. -/
theorem prefix_lower (n : Nat) : 11*n ≤ 27*(word n).count true := by
  have little : ∀ r : Fin 27, 11*r.val ≤ 27*(word r.val).count true := by decide +kernel
  have whole := CutoffWindow.count_periods (by decide : residues.Nodup)
    (by decide : ∀ x ∈ residues, x < 27) (n/27)
  change (word (n/27*27)).count true = n/27*11 at whole
  have rem := little ⟨n%27, Nat.mod_lt n (by decide)⟩
  change 11*(n%27) ≤ 27*(word (n%27)).count true at rem
  have append (q r : Nat) : word (q*27+r) = word (q*27) ++ word r := by
    simp [word,CutoffWindow.periodicWord,List.range_add,List.map_map,Function.comp_def,Nat.add_mod]
  have split : n/27*27+n%27 = n := by omega
  have target : 11*(n/27*27+n%27) ≤ 27*(word (n/27*27+n%27)).count true := by
    rw [append,List.count_append,whole]
    omega
  rwa [split] at target

def Upper (D c : Nat) : Prop :=
  ∀ w, CutoffDensity.Admissible 4 D w → 27*w.count true ≤ 11*w.length+c

theorem affine {D : Nat} (lo : 23 ≤ D) (upper : Upper 23 166) : Upper D 166 :=
  fun w h => upper w (CutoffDensity.admissible_smaller_cutoff h lo)

/-- Every cutoff in the interval has a genuine density equal to 11/27. -/
theorem exact_of_upper {D : Nat} (lo : 23 ≤ D) (hi : D ≤ 26) (upper : Upper 23 166) :
    CutoffDensity.IsDensity 4 D 11 27 := by
  apply CutoffDensity.of_finite_bounds (lowerError := 0) (by decide) (affine lo upper)
  intro n
  exact ⟨word n, by simp [word,CutoffWindow.periodicWord],
    CutoffDensity.admissible_smaller_cutoff (admissible n) hi, by simpa using prefix_lower n⟩

/-- Obligations for the deposited D=23 certificate, whose root starts at
surplus 27−11. A block length counts additional occupied sites. Rows may
overestimate the incoming surplus at their checkpoints. -/
structure Checkpoints23 (row : Cutoff22Compression.State → Nat → Prop) : Prop where
  root : Cutoff22Compression.BlocksAt 23 11 27 166 row 100
    (Cutoff22Compression.compress Cutoff22Induction.initial 23) 16
  recurring : ∀ s v, row s v → Cutoff22Compression.BlocksAt 23 11 27 166 row 13 s v

/-- The two finite closure obligations suffice for the sharp finite upper bound. -/
theorem upper_of_checkpoints {row : Cutoff22Compression.State → Nat → Prop}
    (checked : Checkpoints23 row) : Upper 23 166 :=
  Cutoff22Compression.affine_of_blocks (first := 100) (stride := 12) checked.root checked.recurring

/-- Combining the root and recurring block checks with the period-27 lower
witness gives the density throughout the four-cutoff plateau. -/
theorem exact_of_checkpoints {D : Nat} (lo : 23 ≤ D) (hi : D ≤ 26)
    {row : Cutoff22Compression.State → Nat → Prop} (checked : Checkpoints23 row) :
    CutoffDensity.IsDensity 4 D 11 27 :=
  exact_of_upper lo hi (upper_of_checkpoints checked)

/-- Four sites in a 34-site interval can only have step at most eleven. -/
theorem witness34_all_cutoffs (D : Nat) :
    CutoffDensity.Admissible 4 D CertificateGap.cutoff22Witness34 := by
  obtain ⟨len, _, legal⟩ := CertificateGap.cutoff22_witness34
  intro start d pos _ allIn
  have last := (List.getElem?_eq_some_iff.mp (allIn (3 : Fin 4))).1
  change start+3*d < _ at last
  rw [len] at last
  exact legal start d pos (by omega) allIn

theorem intercept_necessary {D c : Nat} (bound : Upper D c) : 166 ≤ c := by
  have tested := bound _ (witness34_all_cutoffs D)
  obtain ⟨len, weight, _⟩ := CertificateGap.cutoff22_witness34
  rw [len,weight] at tested
  omega

/-- At slope 11/27 the least affine intercept is 166 at every D ≥ 23,
including cutoffs where the limiting density might be smaller. -/
theorem intercept_sharp {D : Nat} (lo : 23 ≤ D) (upper : Upper 23 166)
    (c : Nat) : Upper D c ↔ 166 ≤ c := by
  constructor
  · exact intercept_necessary
  · intro hc w free
    have high := affine lo upper w free
    omega

/-- In this rotation, the first prohibited step-27 progression is
0,27,54,81. It fits for the first time in a prefix of length 82. -/
theorem cutoff27_prefix_iff (n : Nat) :
    CutoffDensity.Admissible 4 27 (word n) ↔ n ≤ 81 := by
  constructor
  · intro legal
    by_cases short : n ≤ 81
    · exact short
    exfalso
    apply legal 0 27 (by decide) (by decide)
    intro i
    apply CutoffWindow.periodic_at.mpr
    have h := i.isLt
    constructor
    · omega
    · simp [residues]
  · intro short a d pos bounded allIn
    by_cases small : d ≤ 26
    · exact admissible n a d pos small allIn
    · have last := (CutoffWindow.periodic_at.mp (allIn (3 : Fin 4))).1
      change a+3*d < n at last
      omega

theorem drop_from_cutoff22 : (16/39 : Rat) - 11/27 = 1/351 := by decide +kernel

#print axioms modular
#print axioms admissible
#print axioms prefix_lower
#print axioms affine
#print axioms upper_of_checkpoints
#print axioms exact_of_checkpoints
#print axioms exact_of_upper
#print axioms witness34_all_cutoffs
#print axioms intercept_necessary
#print axioms intercept_sharp
#print axioms cutoff27_prefix_iff
#print axioms drop_from_cutoff22
end Cutoff23Plateau
