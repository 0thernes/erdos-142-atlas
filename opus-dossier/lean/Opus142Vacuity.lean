/-
Opus dossier — Erdős #142 vacuity witness.

The definitions `Set.IsAPOfLengthWith`, `Set.IsAPOfLength`, `Set.IsAPOfLengthFree`,
`Set.IsAPOfLengthFree.maxCard` below are copied verbatim from
google-deepmind/formal-conjectures (Apache-2.0), file
`FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`, local clone at commit
b33be91e8e889f85f7de0506442871927212ab35. They are placed in the namespace `Opus142`
to avoid clashing with the upstream names.

Purpose: show that the *literal* Lean statement of `Erdos142.erdos_142` becomes a
one-line theorem once its `sorry`-valued `erdos_142.answer` is replaced by `r k`
itself. All mathematical content of the upstream statement therefore lives in an
informal convention ("the answer must be an explicit formula") that Lean does not
encode. Same for `erdos_142.variants.isTheta` and `erdos_142.variants.three`.
-/
import Mathlib.Algebra.Module.NatInt
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Tactic.Ring

open Asymptotics Filter

namespace Opus142

variable {α : Type*} [AddCommMonoid α]

def IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

def IsAPOfLength (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, IsAPOfLengthWith s l a d

def IsAPOfLengthFree (s : Set α) (l : ℕ∞) : Prop :=
  ∀ t ⊆ s, IsAPOfLength t l → l ≤ 1

noncomputable def maxCard (k : ℕ) (N : ℕ) : ℕ :=
  sSup {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N) (_ : IsAPOfLengthFree (S : Set ℕ) k)}

noncomputable abbrev r := maxCard

/-- The upstream `erdos_142` with `erdos_142.answer k := fun N => (r k N : ℝ)`. -/
theorem erdos_142_with_tautological_answer (k : ℕ) :
    (fun N => (r k N : ℝ)) ~[atTop] (fun N => (r k N : ℝ)) :=
  IsEquivalent.refl

/-- The existential reading of the problem is trivially true. -/
theorem erdos_142_exists_answer (k : ℕ) :
    ∃ f : ℕ → ℝ, (fun N => (r k N : ℝ)) ~[atTop] f :=
  ⟨_, IsEquivalent.refl⟩

/-- Same for the order-of-magnitude variant `erdos_142.variants.isTheta`. -/
theorem erdos_142_isTheta_with_tautological_answer (k : ℕ) :
    (fun N => (r k N : ℝ)) =Θ[atTop] (fun N => (r k N : ℝ)) :=
  Asymptotics.isTheta_refl _ _

/-- Negative control: a *wrong* explicit answer is not provable this way; e.g. for `k = 0`
upstream `maxCard 0 N = N`, so the answer `0` is false. We record only the trivial fact that
`IsAPOfLengthFree s 0` always holds (the reason `k = 0, 1` are degenerate upstream). -/
theorem isAPOfLengthFree_zero (s : Set α) : IsAPOfLengthFree s 0 := by
  intro _ _ _
  exact zero_le_one

/-! ## Subadditivity of the upstream `maxCard` (core lemma of DOSSIER Observation O1) -/

theorem free_mono {s t : Set α} {l : ℕ∞} (h : IsAPOfLengthFree s l) (hts : t ⊆ s) :
    IsAPOfLengthFree t l :=
  fun u hu hap => h u (hu.trans hts) hap

theorem maxCard_bdd (k N : ℕ) :
    BddAbove {x | ∃ S : Finset ℕ, ∃ (_ : S ⊆ Finset.Icc 1 N),
      ∃ (_ : IsAPOfLengthFree (S : Set ℕ) k), S.card = x} :=
  ⟨N, by
    rintro x ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS⟩

theorem card_le_maxCard {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : IsAPOfLengthFree (S : Set ℕ) k) : S.card ≤ maxCard k N :=
  le_csSup (maxCard_bdd k N) ⟨S, hS, hf, rfl⟩

/-- Translating an AP-free set of naturals down by `M` keeps it AP-free. -/
theorem free_shift {S : Finset ℕ} {l : ℕ∞} {M : ℕ} (hS : IsAPOfLengthFree (S : Set ℕ) l)
    (hM : ∀ x ∈ S, M < x) :
    IsAPOfLengthFree ((S.image (· - M) : Finset ℕ) : Set ℕ) l := by
  intro t ht hap
  obtain ⟨a, d, hc, he⟩ := hap
  apply hS ((· + M) '' t)
  · rintro _ ⟨y, hy, rfl⟩
    have hy' := ht hy
    rw [Finset.coe_image] at hy'
    obtain ⟨x, hx, rfl⟩ := hy'
    show x - M + M ∈ (S : Set ℕ)
    rw [Nat.sub_add_cancel (hM x hx).le]
    exact hx
  · refine ⟨a + M, d, ?_, ?_⟩
    · exact (ENat.card_congr (Equiv.Set.image (· + M) t (add_left_injective M))).symm.trans hc
    · rw [he]
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
        exact ⟨n, hn, (Nat.add_right_comm _ _ _).symm⟩
      · rintro ⟨n, hn, rfl⟩
        exact ⟨a + n • d, ⟨n, hn, rfl⟩, Nat.add_right_comm _ _ _⟩

/-- **Subadditivity** of the upstream extremal function: `r k (M+N) ≤ r k M + r k N`. -/
theorem maxCard_add_le (k M N : ℕ) : maxCard k (M + N) ≤ maxCard k M + maxCard k N := by
  classical
  apply csSup_le'
  rintro x ⟨S, hS, hf, rfl⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun x => x ≤ M)
  have hA : (S.filter (fun x => x ≤ M)).card ≤ maxCard k M := by
    apply card_le_maxCard
    · intro y hy
      simp only [Finset.mem_filter] at hy
      have := Finset.mem_Icc.mp (hS hy.1)
      exact Finset.mem_Icc.mpr ⟨this.1, hy.2⟩
    · exact free_mono hf (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  have hB : (S.filter (fun x => ¬ x ≤ M)).card ≤ maxCard k N := by
    have hinj : Set.InjOn (· - M) ((S.filter (fun x => ¬ x ≤ M) : Finset ℕ) : Set ℕ) := by
      intro x hx y hy hxy
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
      simp only at hxy
      omega
    rw [← Finset.card_image_of_injOn hinj]
    apply card_le_maxCard
    · intro y hy
      simp only [Finset.mem_image, Finset.mem_filter] at hy
      obtain ⟨x, ⟨hxS, hxM⟩, rfl⟩ := hy
      have := Finset.mem_Icc.mp (hS hxS)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · apply free_shift (free_mono hf (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
      intro x hx
      simp only [Finset.mem_filter] at hx
      omega
  omega

/-- Doubling form used in the dyadic telescoping identity. -/
theorem maxCard_two_mul_le (k M : ℕ) : maxCard k (2 * M) ≤ 2 * maxCard k M := by
  have h := maxCard_add_le k M M
  rw [two_mul, two_mul]
  exact h

/-! ## Sparse-defect theorem (DOSSIER Observation O1), exact natural-number form -/

theorem maxCard_le (k N : ℕ) : maxCard k N ≤ N :=
  csSup_le' (by
    rintro x ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS)

/-- Number of dyadic scales `j < J` whose doubling ratio is at most `2a/b`, i.e.
`b · r(2^{j+1}) ≤ a · 2 r(2^j)`. -/
noncomputable def badCount (k a b J : ℕ) : ℕ :=
  ((Finset.range J).filter
    (fun j => b * maxCard k (2 ^ (j + 1)) ≤ a * (2 * maxCard k (2 ^ j)))).card

/-- **Sparse-defect theorem (ℕ form).** For all `a b J`,
`b ^ bad · r(2^J) ≤ a ^ bad · 2^J`, where `bad` counts the `(a/b)`-defective doublings.
With `a < b` and a Behrend/Rankin lower bound `r(2^J) ≥ 2^J e^{-C J^{1/n}}`, this gives
`bad ≤ C J^{1/n} / log(b/a)`. -/
theorem sparse_defect (k a b : ℕ) : ∀ J : ℕ,
    b ^ badCount k a b J * maxCard k (2 ^ J) ≤ a ^ badCount k a b J * 2 ^ J := by
  intro J
  induction J with
  | zero =>
    simpa [badCount] using maxCard_le k 1
  | succ J ih =>
    classical
    have hpow : 2 ^ (J + 1) = 2 * 2 ^ J := by ring
    have hsub : maxCard k (2 ^ (J + 1)) ≤ 2 * maxCard k (2 ^ J) := by
      rw [hpow]
      exact maxCard_two_mul_le k (2 ^ J)
    by_cases hbad : b * maxCard k (2 ^ (J + 1)) ≤ a * (2 * maxCard k (2 ^ J))
    · have hc : badCount k a b (J + 1) = badCount k a b J + 1 := by
        unfold badCount
        rw [Finset.range_add_one, Finset.filter_insert, if_pos hbad,
          Finset.card_insert_of_notMem (by simp)]
      rw [hc]
      calc b ^ (badCount k a b J + 1) * maxCard k (2 ^ (J + 1))
          = b ^ badCount k a b J * (b * maxCard k (2 ^ (J + 1))) := by ring
        _ ≤ b ^ badCount k a b J * (a * (2 * maxCard k (2 ^ J))) :=
          Nat.mul_le_mul_left _ hbad
        _ = (2 * a) * (b ^ badCount k a b J * maxCard k (2 ^ J)) := by ring
        _ ≤ (2 * a) * (a ^ badCount k a b J * 2 ^ J) := Nat.mul_le_mul_left _ ih
        _ = a ^ (badCount k a b J + 1) * 2 ^ (J + 1) := by ring
    · have hc : badCount k a b (J + 1) = badCount k a b J := by
        unfold badCount
        rw [Finset.range_add_one, Finset.filter_insert, if_neg hbad]
      rw [hc]
      calc b ^ badCount k a b J * maxCard k (2 ^ (J + 1))
          ≤ b ^ badCount k a b J * (2 * maxCard k (2 ^ J)) := Nat.mul_le_mul_left _ hsub
        _ = 2 * (b ^ badCount k a b J * maxCard k (2 ^ J)) := by ring
        _ ≤ 2 * (a ^ badCount k a b J * 2 ^ J) := Nat.mul_le_mul_left _ ih
        _ = a ^ badCount k a b J * 2 ^ (J + 1) := by ring

/-- Adversarial sanity check: with `a = b` every scale may be "bad", and the theorem
degenerates to the trivial `r(2^J) ≤ 2^J`; the content needs `a < b`. -/
example (k J : ℕ) : maxCard k (2 ^ J) ≤ 2 ^ J := maxCard_le k _

end Opus142

#print axioms Opus142.erdos_142_with_tautological_answer
#print axioms Opus142.erdos_142_exists_answer
#print axioms Opus142.erdos_142_isTheta_with_tautological_answer
#print axioms Opus142.maxCard_add_le
#print axioms Opus142.maxCard_two_mul_le
#print axioms Opus142.maxCard_le
#print axioms Opus142.sparse_defect
