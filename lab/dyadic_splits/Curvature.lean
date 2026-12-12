import RampCriterion

/-!
# A curvature test on powers of two

Adapted from the finite telescoping argument in 0thernes/erdos-142-atlas,
lab/angle28/RampCriterion.lean. The private slack lemma is reproduced below.
The only curvature tests here are at starting lengths 2^j. The proof works
entirely on this sequence and makes no assertion of curvature for rₖ.
-/
namespace DyadicCurvature

open RampCriterion

/-- One-sided asymptotic control of the sampled ratios. -/
def Curvature (f : Nat → Nat) : Prop :=
  ∀ p q : Nat, 0 < q → q < p → ∃ J : Nat, ∀ j : Nat, J ≤ j →
    q * (f (2^j) * f (2^(j+2))) ≤ p * (f (2^(j+1)) * f (2^(j+1)))

/-- With positive values and an upper doubling bound, this expresses convergence
of the sampled growth ratios to 2, or of consecutive density ratios to 1. -/
def FullGrowth (f : Nat → Nat) : Prop :=
  ∀ p q : Nat, 0 < p → 0 < q → p < 2*q → ∃ J : Nat, ∀ j : Nat, J ≤ j →
    p * f (2^j) < q * f (2^(j+1))

private theorem slack (k : Nat) (a b : Nat) (gap : a < b) :
    ∃ N : Nat, ∀ q, N ≤ q → a * (q+1)^k < b * q^k := by
  induction k generalizing a b with
  | zero => exact ⟨0, fun q _ => by simpa using gap⟩
  | succ k ih =>
    obtain ⟨N,hN⟩ := ih (2*a) (2*a+1) (by omega)
    refine ⟨N + (2*a+1), ?_⟩
    intro q hq
    have gap' : (2*a+1) * (q+1) ≤ (2*b) * q := by
      calc
        _ = (2*a+1) * q + (2*a+1) := Nat.mul_succ _ _
        _ ≤ (2*a+1) * q + q := Nat.add_le_add_left (by omega) _
        _ = (2*a+1+1) * q := (Nat.succ_mul _ _).symm
        _ ≤ _ := Nat.mul_le_mul_right q (by omega)
    apply Nat.lt_of_mul_lt_mul_left (a := 2)
    calc
      _ = (2*a * (q+1)^k) * (q+1) := by rw [Nat.pow_succ]; ac_rfl
      _ < ((2*a+1) * (q+1)) * q^k := by
        rw [Nat.mul_right_comm (2*a+1)]
        exact Nat.mul_lt_mul_of_pos_right (hN q (by omega)) (by omega)
      _ ≤ (2*b * q) * q^k := Nat.mul_le_mul_right _ gap'
      _ = _ := by rw [Nat.pow_succ]; ac_rfl

/-- Restrict the block hypothesis itself to powers of two. -/
def SampleBlocks (f : Nat → Nat) : Prop :=
  ∀ a b : Nat, a < 2*b → ∃ h A B : Nat, 0 < h ∧ 0 < B ∧ B * a^h < A * b^h ∧
    ∀ j : Nat, A * f (2^j) ≤ B * f (2^(j+h))

variable {f : Nat → Nat}

theorem sampleBlocks_of_uniform (hb : UniformBlocks f) : SampleBlocks f := by
  intro a b hab
  obtain ⟨h,A,B,hh,hB,gap,growth⟩ := hb a b hab
  refine ⟨h,A,B,hh,hB,gap,?_⟩
  intro j
  rw [Nat.pow_add, Nat.mul_comm (2^j) (2^h)]
  exact growth _ (Nat.pow_pos (by decide))

/-- All hypotheses and the conclusion of this implication involve only powers of two. -/
theorem fullGrowth_of_sampleBlocks (hp : ∀ j : Nat, 0 < f (2^j))
    (hb : SampleBlocks f) (hc : Curvature f) : FullGrowth f := by
  intro a b _ _ hab
  obtain ⟨h,A,B,_,_,gap,growth⟩ := hb a b hab
  obtain ⟨K,hK⟩ := slack (tri h) _ _ gap
  let q := K+1
  have small := hK q (by unfold q; omega)
  obtain ⟨J,hJ⟩ := hc (q+1) q (by unfold q; omega) (by omega)
  refine ⟨J, ?_⟩
  intro j hj
  let R := fun i : Nat => f (2^(j+i))
  have pos : ∀ i, 0 < R i := fun i => hp (j+i)
  have control : LocalControl R (q+1) q h := by
    intro i _
    simpa only [R, Nat.mul_assoc, Nat.add_assoc] using hJ (j+i) (by omega)
  have lower : A * R 0 ≤ B * R h := growth j
  have bound := product_bound R pos control lower
  apply Nat.lt_of_not_ge
  intro bad
  have wrong : b^h * R 1 ^ h ≤ a^h * R 0 ^ h := by
    rw [← Nat.mul_pow, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left bad h
  exact (Nat.not_lt_of_ge (Nat.mul_le_mul_left (b^h) bound)) (by
    calc
      _ = (B * (q+1)^tri h) * (b^h * R 1^h) := by ac_rfl
      _ ≤ (B * (q+1)^tri h) * (a^h * R 0^h) := Nat.mul_le_mul_left _ wrong
      _ = (B * a^h * (q+1)^tri h) * R 0^h := by ac_rfl
      _ < (A * b^h * q^tri h) * R 0^h :=
        Nat.mul_lt_mul_of_pos_right small (Nat.pow_pos (pos 0))
      _ = _ := by ac_rfl)

/-- Uniform block growth everywhere suffices by restriction. No upper bound is
required for the eventual strict lower bounds in FullGrowth. -/
theorem fullGrowth_of_curvature (hp : ∀ n, 0 < n → 0 < f n)
    (hb : UniformBlocks f) (hc : Curvature f) : FullGrowth f :=
  fullGrowth_of_sampleBlocks (fun _ => hp _ (Nat.pow_pos (by decide)))
    (sampleBlocks_of_uniform hb) hc

theorem curvature_of_fullGrowth (hu : ∀ j : Nat, f (2^(j+1)) ≤ 2 * f (2^j))
    (hg : FullGrowth f) : Curvature f := by
  intro p q hq hqp
  obtain ⟨J,hJ⟩ := hg (2*q) p (by omega) (by omega) (by omega)
  refine ⟨J, ?_⟩
  intro j hj
  calc
    _ ≤ q * (f (2^j) * (2 * f (2^(j+1)))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hu (j+1)))
    _ = (2*q * f (2^j)) * f (2^(j+1)) := by ac_rfl
    _ ≤ (p * f (2^(j+1))) * f (2^(j+1)) := Nat.mul_le_mul_right _ (Nat.le_of_lt (hJ j hj))
    _ = _ := by ac_rfl

theorem criterion (hp : ∀ j : Nat, 0 < f (2^j))
    (hu : ∀ j : Nat, f (2^(j+1)) ≤ 2 * f (2^j)) (hb : SampleBlocks f) :
    Curvature f ↔ FullGrowth f :=
  ⟨fullGrowth_of_sampleBlocks hp hb, curvature_of_fullGrowth hu⟩

#print axioms fullGrowth_of_curvature
#print axioms criterion

end DyadicCurvature
