import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-!
# Core Definitions for End-to-End Signed-Displacement Torus Tower (`RowMemoryBehrend.Defs`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington, USA
License: Apache-2.0

Defines lattice blocks (`IsLatticeBlock c T f`), product probability measures on `[0, 1)^ι`,
torus rotations, and bridges our finite-set 3-AP-freeness directly to Mathlib `ThreeAPFree`,
`addRothNumber`, and `rothNumberNat`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RowMemoryBehrend

open MeasureTheory Set

/-- Arithmetic 3-AP-freeness on `Finset ℕ`. -/
def ThreeAPFreeFin (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + c = 2 * b → a = c

/-- Equivalence between `ThreeAPFreeFin A` and Mathlib `ThreeAPFree (A : Set ℕ)`. -/
theorem threeAPFreeFin_iff_mathlib (A : Finset ℕ) :
    ThreeAPFreeFin A ↔ ThreeAPFree (A : Set ℕ) := by
  constructor
  · intro h a ha b hb c hc hab
    have h1 : a + c = 2 * b := by
      have : a + c = b + b := hab
      omega
    have hac : a = c := h a ha b hb c hc h1
    omega
  · intro h a ha b hb c hc hab
    have h1 : a + c = b + b := by omega
    have h2 : a = b := h ha hb hc h1
    omega

/-- Shifting a 3-AP-free subset of `Finset.range N` by `+ 1` yields a 3-AP-free subset of
`Finset.Icc 1 N` with the same cardinality. -/
theorem shift_range_to_Icc {N : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Finset.range N) (hfree : ThreeAPFreeFin A) :
    ∃ A' : Finset ℕ, A' ⊆ Finset.Icc 1 N ∧ ThreeAPFree (A' : Set ℕ) ∧ A'.card = A.card := by
  refine ⟨A.image (· + 1), ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    have haN : a < N := Finset.mem_range.mp (hsub ha)
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos a, Nat.succ_le_of_lt haN⟩
  · rw [← threeAPFreeFin_iff_mathlib]
    intro a ha b hb c hc hab
    rcases Finset.mem_image.mp ha with ⟨a0, ha0, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨b0, hb0, rfl⟩
    rcases Finset.mem_image.mp hc with ⟨c0, hc0, rfl⟩
    have h0 : a0 + c0 = 2 * b0 := by omega
    have heq := hfree a0 ha0 b0 hb0 c0 hc0 h0
    omega
  · exact Finset.card_image_of_injective A (fun _ _ h => Nat.succ.inj h)

/-- Any 3-AP-free subset `A ⊆ Finset.range N` satisfies `A.card ≤ rothNumberNat N`. -/
theorem card_le_rothNumberNat {N : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Finset.range N) (hfree : ThreeAPFreeFin A) :
    A.card ≤ rothNumberNat N := by
  have hM : ThreeAPFree (A : Set ℕ) := (threeAPFreeFin_iff_mathlib A).mp hfree
  exact ThreeAPFree.le_rothNumberNat A hM (fun x hx => Finset.mem_range.mp (hsub hx)) rfl

/-- A subset `A : Finset (Fin n → ZMod m)` is 3-AP-free in `(ZMod m)^n`. -/
def ThreeAPFreeZMod (m n : ℕ) (A : Finset (Fin n → ZMod m)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = y + y → x = z

/-- `T ⊆ [0, 1)^ι` with potential `f` is a lattice block of modulus `c ≥ 1`: for every
`x, y, z ∈ T` with `x + z - 2 y ∈ ℤ^ι`,
`2 f(y) + ∑ i, (c (x i - z i) - round (c (x i - z i)))^2 ≤ f(x) + f(z)`. -/
structure IsLatticeBlock {ι : Type*} [Fintype ι] (c : ℕ) (T : Set (ι → ℝ))
    (f : (ι → ℝ) → ℝ) : Prop where
  subset : T ⊆ Set.pi Set.univ fun _ => Set.Ico (0 : ℝ) 1
  meas : MeasurableSet T
  fmeas : Measurable f
  bdd : ∃ B : ℝ, ∀ x ∈ T, |f x| ≤ B
  ineq : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, (∀ i, ∃ e : ℤ, x i + z i - 2 * y i = e) →
      2 * f y + ∑ i, ((c : ℝ) * (x i - z i) - round ((c : ℝ) * (x i - z i))) ^ 2 ≤ f x + f z

/-- Lebesgue measure on `[0, 1)^ι` as a product probability measure. -/
noncomputable def cubeMeasure (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ => volume.restrict (Ico (0 : ℝ) 1)

/-- Product measure on `([0, 1)^ι)^κ`. -/
noncomputable def powMeasure (κ ι : Type*) [Fintype κ] [Fintype ι] : Measure (κ → ι → ℝ) :=
  Measure.pi fun _ => cubeMeasure ι

/-- Coordinatewise rotation `x ↦ fract (x + c)` on `[0, 1)^ι`. -/
noncomputable def rot {ι : Type*} (c : ι → ℝ) (x : ι → ℝ) : ι → ℝ :=
  fun i => Int.fract (x i + c i)

/-- Coordinatewise rotation on `([0, 1)^ι)^κ`. -/
noncomputable def Rot {κ ι : Type*} (c : κ → ι → ℝ) (x : κ → ι → ℝ) : κ → ι → ℝ :=
  fun j => rot (c j) (x j)

theorem isProb_unitIco : IsProbabilityMeasure (volume.restrict (Ico (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; simp⟩

theorem isProb_cubeMeasure (ι : Type*) [Fintype ι] : IsProbabilityMeasure (cubeMeasure ι) := by
  have : IsProbabilityMeasure (volume.restrict (Ico (0 : ℝ) 1)) := isProb_unitIco
  have hu : (Set.univ : Set (ι → ℝ)) = Set.pi Set.univ fun _ => (Set.univ : Set ℝ) := by
    ext x; simp
  exact ⟨by rw [cubeMeasure, hu, Measure.pi_pi]; simp⟩

theorem isProb_powMeasure (κ ι : Type*) [Fintype κ] [Fintype ι] :
    IsProbabilityMeasure (powMeasure κ ι) := by
  have : IsProbabilityMeasure (cubeMeasure ι) := isProb_cubeMeasure ι
  have hu : (Set.univ : Set (κ → ι → ℝ)) = Set.pi Set.univ fun _ => (Set.univ : Set (ι → ℝ)) := by
    ext x; simp
  exact ⟨by rw [powMeasure, hu, Measure.pi_pi]; simp⟩

theorem cubeMeasure_eq_restrict (ι : Type*) [Fintype ι] :
    cubeMeasure ι = (volume : Measure (ι → ℝ)).restrict (Set.pi univ fun _ => Ico (0 : ℝ) 1) := by
  rw [cubeMeasure, volume_pi, Measure.restrict_pi_pi]

theorem cubeMeasure_apply_of_subset {ι : Type*} [Fintype ι] {T : Set (ι → ℝ)}
    (h : T ⊆ Set.pi univ fun _ => Ico (0 : ℝ) 1) : cubeMeasure ι T = volume T := by
  rw [cubeMeasure_eq_restrict, Measure.restrict_eq_self _ h]

theorem powMeasure_pi {κ ι : Type*} [Fintype κ] [Fintype ι] (T : Set (ι → ℝ)) :
    powMeasure κ ι (Set.pi univ fun _ => T) = cubeMeasure ι T ^ Fintype.card κ := by
  have : IsProbabilityMeasure (cubeMeasure ι) := isProb_cubeMeasure ι
  rw [powMeasure, Measure.pi_pi, Finset.prod_const, Finset.card_univ]

theorem IsLatticeBlock.volume_le_one {ι : Type*} [Fintype ι] {c : ℕ} {T : Set (ι → ℝ)}
    {f : (ι → ℝ) → ℝ} (hT : IsLatticeBlock c T f) : volume T ≤ 1 := by
  have : IsProbabilityMeasure (cubeMeasure ι) := isProb_cubeMeasure ι
  rw [← cubeMeasure_apply_of_subset hT.subset]
  exact prob_le_one

theorem IsLatticeBlock.add_const {ι : Type*} [Fintype ι] {c : ℕ} {T : Set (ι → ℝ)}
    {f : (ι → ℝ) → ℝ} (hT : IsLatticeBlock c T f) (a : ℝ) :
    IsLatticeBlock c T fun x => f x + a where
  subset := hT.subset
  meas := hT.meas
  fmeas := hT.fmeas.add_const a
  bdd := by
    obtain ⟨B, hB⟩ := hT.bdd
    exact ⟨B + |a|, fun x hx => (abs_add_le _ _).trans (by linarith [hB x hx])⟩
  ineq := fun x hx y hy z hz h => by linarith [hT.ineq x hx y hy z hz h]

end RowMemoryBehrend
