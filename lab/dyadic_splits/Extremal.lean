import Mathlib.Combinatorics.Additive.AP.Three.Defs

/-!
# The interval extremal function for arithmetic progressions

Use zero-based intervals. A progression is specified by its first k entries
and vanishing second differences, allowing either orientation. Constants
have equal first two entries. The padded product separates both coordinates
of every three consecutive terms.
-/

set_option autoImplicit false
namespace Extremal
open Finset
open scoped Classical

def Progression (k : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ i, i+2 < k → f i + f (i+2) = f (i+1) + f (i+1)

def Free (k : ℕ) (s : Finset ℕ) : Prop :=
  ∀ f : ℕ → ℕ, (∀ i, i < k → f i ∈ s) → Progression k f → 2 ≤ k → f 0 = f 1

theorem Free.mono {k : ℕ} {s t : Finset ℕ} (hs : Free k s) (ht : t ⊆ s) :
    Free k t :=
  fun f h => hs f (fun i hi => ht (h i hi))

/-- The first differences are constant. Write this without signed subtraction. -/
theorem Progression.step {k : ℕ} {f : ℕ → ℕ} (hf : Progression k f)
    (i : ℕ) (hi : i+1 < k) : f (i+1) + f 0 = f i + f 1 := by
  induction i with
  | zero => exact Nat.add_comm _ _
  | succ i ih =>
    have prev := ih (by omega)
    have cur := hf i hi
    change f (i+2) + f 0 = f (i+1) + f 1
    omega

/-- Equivalence with excluding the ordinary positive-step progressions.
In the decreasing case, read the original progression backwards. -/
theorem free_iff {k : ℕ} (hk : 2 ≤ k) (s : Finset ℕ) :
    Free k s ↔ ∀ a d : ℕ, 0 < d → ¬ ∀ i : ℕ, i < k → a + i*d ∈ s := by
  constructor
  · intro hs a d hd hmem
    have hp : Progression k (fun i => a + i*d) := by
      intro i _
      change (a+i*d) + (a+(i+2)*d) = (a+(i+1)*d) + (a+(i+1)*d)
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega
    have eq : a + 0*d = a + 1*d := hs _ hmem hp hk
    omega
  · intro hs f hmem hp _
    rcases lt_trichotomy (f 0) (f 1) with h | h | h
    · let d := f 1 - f 0
      have hd : f 0 + d = f 1 := by unfold d; omega
      have formula : ∀ i, i < k → f 0 + i*d = f i := by
        intro i hi
        induction i with
        | zero => simp
        | succ i ih =>
          have prev := ih (by omega)
          have cur := hp.step i hi
          rw [Nat.succ_mul]
          omega
      exfalso
      apply hs (f 0) d (by omega)
      intro i hi
      rw [formula i hi]
      exact hmem i hi
    · exact h
    · let d := f 0 - f 1
      have hd : f 1 + d = f 0 := by unfold d; omega
      have formula : ∀ i, i < k → f (k-1) + i*d = f (k-1-i) := by
        intro i hi
        induction i with
        | zero => simp
        | succ i ih =>
          have prev := ih (by omega)
          have cur := hp.step (k-1-(i+1)) (by omega)
          rw [show k-1-(i+1)+1 = k-1-i by omega] at cur
          rw [Nat.succ_mul]
          omega
      exfalso
      apply hs (f (k-1)) d (by omega)
      intro i hi
      rw [formula i hi]
      exact hmem _ (by omega)

/-- The maximum cardinality of a k-AP-free subset of [0,N). -/
noncomputable def r (k N : ℕ) : ℕ :=
  Nat.findGreatest (fun m => ∃ s ⊆ range N, s.card = m ∧ Free k s) N

theorem spec (k N : ℕ) : ∃ s ⊆ range N, s.card = r k N ∧ Free k s := by
  unfold r
  apply Nat.findGreatest_spec (P := fun m => ∃ s ⊆ range N, s.card = m ∧ Free k s)
    (Nat.zero_le N)
  refine ⟨∅, empty_subset _, card_empty, ?_⟩
  intro f hf _ hk
  exact False.elim (notMem_empty _ (hf 0 (by omega)))

theorem Free.card_le {k N : ℕ} {s : Finset ℕ} (hf : Free k s) (hs : s ⊆ range N) :
    s.card ≤ r k N := by
  unfold r
  exact Nat.le_findGreatest ((card_le_card hs).trans (card_range N).le) ⟨s, hs, rfl, hf⟩

theorem le_length (k N : ℕ) : r k N ≤ N := by
  unfold r
  exact Nat.findGreatest_le _

@[simp] theorem zero (k : ℕ) : r k 0 = 0 := Nat.eq_zero_of_le_zero (le_length k 0)

theorem mono (k m n : ℕ) (h : m ≤ n) : r k m ≤ r k n := by
  obtain ⟨s, hs, hcard, hf⟩ := spec k m
  rw [← hcard]
  exact hf.card_le (hs.trans (range_mono h))

theorem roth_le {k : ℕ} (hk : 3 ≤ k) (N : ℕ) : rothNumberNat N ≤ r k N := by
  obtain ⟨s, hs, hcard, hf⟩ := rothNumberNat_spec N
  rw [← hcard]
  refine Free.card_le ?_ hs
  intro f hmem hprog _
  exact hf (hmem 0 (by omega)) (hmem 1 (by omega)) (hmem 2 (by omega))
    (hprog 0 (by omega))

/-- At length three the general maximum agrees exactly with Mathlib's. -/
theorem roth_eq (N : ℕ) : r 3 N = rothNumberNat N := by
  apply Nat.le_antisymm _ (roth_le (by decide) N)
  obtain ⟨s, hs, hcard, hf⟩ := spec 3 N
  rw [← hcard, rothNumberNat_def]
  apply ThreeAPFree.le_addRothNumber _ hs
  intro a ha b hb c hc heq
  let f : ℕ → ℕ := fun i => if i = 0 then a else if i = 1 then b else c
  apply hf f _ _ (by decide)
  · intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  · intro i hi
    have h : i = 0 := by omega
    subst i
    exact heq

theorem positive {k : ℕ} (hk : 3 ≤ k) (n : ℕ) (hn : 0 < n) : 0 < r k n := by
  have h : rothNumberNat 1 = 1 := by
    rw [rothNumberNat_def, range_one, addRothNumber_singleton]
  exact Nat.lt_of_lt_of_le (by omega : 0 < rothNumberNat 1)
    ((rothNumberNat.mono hn).trans (roth_le hk n))

/-- Translate the right part of a cut back to an initial interval. -/
theorem sub (k m n : ℕ) : r k (m+n) ≤ r k m + r k n := by
  obtain ⟨s, hs, hcard, hf⟩ := spec k (m+n)
  rw [range_add_eq_union] at hs
  let t := (range n).map (addLeftEmbedding m)
  have hu : s ∩ range m ∪ s ∩ t = s := by
    rw [← inter_union_distrib_left, inter_eq_left.mpr hs]
  have hright : (s ∩ t).card ≤ r k n := by
    have ht : s ∩ t ⊆ (range n).map (addLeftEmbedding m) := inter_subset_right
    obtain ⟨u, hu', huEq⟩ := subset_map_iff.mp ht
    have hfree : Free k (s ∩ t) := hf.mono inter_subset_left
    rw [huEq] at hfree ⊢
    rw [card_map]
    apply Free.card_le _ hu'
    intro f hmem hprog hk
    have h := hfree (fun i => m + f i)
      (fun i hi => mem_map.mpr ⟨_, hmem i hi, rfl⟩)
      (fun i hi => by
        change (m + f i) + (m + f (i+2)) = (m + f (i+1)) + (m + f (i+1))
        have := hprog i hi
        omega) hk
    exact Nat.add_left_cancel h
  calc
    _ = (s ∩ range m ∪ s ∩ t).card := by rw [hu, hcard]
    _ ≤ (s ∩ range m).card + (s ∩ t).card := card_union_le _ _
    _ ≤ _ := Nat.add_le_add ((hf.mono inter_subset_left).card_le inter_subset_right) hright

private def pack (b : ℕ) (p : ℕ × ℕ) := p.1 + b * p.2

/-- Uniqueness of the low digit and the quotient, also used for pair sums. -/
private theorem digits {a c x y b : ℕ} (ha : a < b) (hc : c < b)
    (h : a + b*x = c + b*y) : a = c ∧ x = y := by
  have heq : x = y := by
    rcases lt_trichotomy x y with hxy | hxy | hxy
    · have hmul := Nat.mul_le_mul_left b (Nat.succ_le_of_lt hxy)
      rw [Nat.mul_succ] at hmul
      omega
    · exact hxy
    · have hmul := Nat.mul_le_mul_left b (Nat.succ_le_of_lt hxy)
      rw [Nat.mul_succ] at hmul
      omega
  subst y
  exact ⟨Nat.add_right_cancel h, rfl⟩

private theorem pack_free {k m b : ℕ} {s t : Finset ℕ} (hb : 2*m ≤ b+1)
    (hs : s ⊆ range m) (fs : Free k s) (ft : Free k t) :
    Free k ((s ×ˢ t).image (pack b)) := by
  intro f hmem hprog hk
  have witness : ∀ i : ℕ, ∃ p : ℕ × ℕ, i < k → p ∈ s ×ˢ t ∧ pack b p = f i := by
    intro i
    by_cases hi : i < k
    · obtain ⟨p, hp⟩ := mem_image.mp (hmem i hi)
      exact ⟨p, fun _ => hp⟩
    · exact ⟨(0,0), fun h => (hi h).elim⟩
  let g := fun i => Classical.choose (witness i)
  have hg : ∀ i, i < k → g i ∈ s ×ˢ t ∧ pack b (g i) = f i :=
    fun i => Classical.choose_spec (witness i)
  have lo : ∀ i, i < k → (g i).1 ∈ s :=
    fun i hi => (mem_product.mp (hg i hi).1).1
  have high : ∀ i, i < k → (g i).2 ∈ t :=
    fun i hi => (mem_product.mp (hg i hi).1).2
  have bound : ∀ i, i < k → (g i).1 < m :=
    fun i hi => mem_range.mp (hs (lo i hi))
  have step : ∀ i, i+2 < k →
      (g i).1 + (g (i+2)).1 = (g (i+1)).1 + (g (i+1)).1 ∧
      (g i).2 + (g (i+2)).2 = (g (i+1)).2 + (g (i+1)).2 := by
    intro i hi
    have hx := bound i (by omega)
    have hy := bound (i+1) (by omega)
    have hz := bound (i+2) hi
    apply digits (b := b) (by omega) (by omega)
    have h := hprog i hi
    rw [← (hg i (by omega)).2, ← (hg (i+2) hi).2, ← (hg (i+1) (by omega)).2] at h
    unfold pack at h
    rw [Nat.mul_add, Nat.mul_add]
    omega
  have l := fs (fun i => (g i).1) lo (fun i hi => (step i hi).1) hk
  have u := ft (fun i => (g i).2) high (fun i hi => (step i hi).2) hk
  have same : g 0 = g 1 := Prod.ext l u
  rw [← (hg 0 (by omega)).2, ← (hg 1 (by omega)).2, same]

/-- The radix may be reduced to 2m−1 since each low pair sum is at most 2m−2. -/
theorem product_base (k m n b : ℕ) (hb : 2*m ≤ b+1) :
    r k m * r k n ≤ r k (b*n) := by
  obtain ⟨s, hs, cs, fs⟩ := spec k m
  obtain ⟨t, ht, ct, ft⟩ := spec k n
  have bound : ∀ p ∈ s ×ˢ t, p.1 < b := by
    intro p hp
    have h := mem_range.mp (hs (mem_product.mp hp).1)
    omega
  have inj : Set.InjOn (pack b) ↑(s ×ˢ t) := by
    intro p hp q hq e
    have h := digits (bound p hp) (bound q hq) e
    exact Prod.ext h.1 h.2
  rw [← cs, ← ct, ← card_product, ← card_image_of_injOn inj]
  apply (pack_free hb hs fs ft).card_le
  intro z hz
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
  have h := mem_range.mp (ht (mem_product.mp hp).2)
  have hmul := Nat.mul_le_mul_left b (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ] at hmul
  apply mem_range.mpr
  unfold pack
  have := bound p hp
  omega

theorem product (k m n : ℕ) : r k m * r k n ≤ r k (2*m*n) :=
  product_base k m n (2*m) (by omega)

theorem product_tight (k m n : ℕ) : r k m * r k n ≤ r k ((2*m-1)*n) :=
  product_base k m n (2*m-1) (by omega)

#print axioms sub
#print axioms free_iff
#print axioms roth_eq
#print axioms roth_le
#print axioms product
#print axioms product_tight

end Extremal
