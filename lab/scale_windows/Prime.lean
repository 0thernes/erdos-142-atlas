import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring

/-!
# Prime scales and supersaturation for arithmetic progressions

We count a positive-step progression once, by its first point and step.
For each modulus, remove the starting points of all progressions whose
step is a multiple of that modulus. The survivors in each residue class
compress into a progression-free set. The exact class lengths give a
sharper estimate than the uniform ceiling. A prime-product condition
bounds the number of times any one progression can be charged.
-/

open Finset

namespace PrimeScale

/-- Progressions on the zero-based interval of length n, with k ≥ 2 in the theorems. -/
def aps (k n : ℕ) (A : Finset ℕ) : Finset (ℕ × ℕ) :=
  ((range n) ×ˢ (range n)).filter fun e =>
    0 < e.2 ∧ ∀ j ∈ range k, e.1 + j * e.2 ∈ A

/-- This is the actual extremum over all subsets of the interval. -/
def rk (k n : ℕ) : ℕ :=
  ((range n).powerset.filter fun S => aps k n S = ∅).sup card

/-- Ceiling of n/p for a positive divisor. -/
def up (n p : ℕ) : ℕ := (n + p - 1) / p

/-- Exact sum of the residue-class bounds, including empty classes. -/
def budget (k n p : ℕ) : ℕ :=
  ∑ i ∈ range p, rk k (up (n-i) p)

/-- Progressions charged to the modulus p. -/
def charged (k n : ℕ) (A : Finset ℕ) (p : ℕ) : Finset (ℕ × ℕ) :=
  (aps k n A).filter fun e => p ∣ e.2

variable {k n m p b a d : ℕ} {A P : Finset ℕ}

theorem mem_aps_iff (hk : 2 ≤ k) (hA : A ⊆ range n) :
    (a,d) ∈ aps k n A ↔ 0 < d ∧ ∀ j ∈ range k, a + j*d ∈ A := by
  constructor
  · intro h
    exact (mem_filter.mp h).2
  · rintro ⟨hd,hh⟩
    have h1 : a + d < n := by
      simpa using mem_range.mp (hA (hh 1 (mem_range.mpr (by omega))))
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩,hd,hh⟩

theorem rk_attained (hk : 2 ≤ k) (n : ℕ) :
    ∃ S ⊆ range n, aps k n S = ∅ ∧ rk k n = S.card := by
  have he : aps k n ∅ = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e h
    exact notMem_empty _ ((mem_filter.mp h).2.2 0 (mem_range.mpr (by omega)))
  have hn : ((range n).powerset.filter fun S => aps k n S = ∅).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),he⟩⟩
  obtain ⟨S,hs,heq⟩ := exists_mem_eq_sup _ hn card
  exact ⟨S, mem_powerset.mp (mem_filter.mp hs).1, (mem_filter.mp hs).2, heq⟩

theorem card_le_rk (hA : A ⊆ range n) (hfree : aps k n A = ∅) :
    A.card ≤ rk k n :=
  le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr hA,hfree⟩)

theorem rk_mono (hk : 2 ≤ k) (hn : m ≤ n) : rk k m ≤ rk k n := by
  obtain ⟨S,hS,hf,heq⟩ := rk_attained hk m
  have hSn : S ⊆ range n := hS.trans (range_mono hn)
  rw [heq]
  apply card_le_rk hSn
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨x,y⟩ he
  have := (mem_aps_iff hk hS).mpr ((mem_aps_iff hk hSn).mp he)
  rw [hf] at this
  exact notMem_empty _ this

theorem lt_up_iff (hp : 0 < p) : a < up n p ↔ a * p < n := by
  unfold up
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hp, Nat.add_mul, one_mul]
  omega

theorem budget_le (hk : 2 ≤ k) (hp : 0 < p) :
    budget k n p ≤ p * rk k (up n p) := by
  calc
    budget k n p ≤ ∑ _i ∈ range p, rk k (up n p) := by
      apply sum_le_sum
      intro i _
      apply rk_mono hk
      exact Nat.div_le_div_right (by omega)
    _ = _ := by simp

private theorem class_bound (hk : 2 ≤ k) (hA : A ⊆ range n) (hp : 0 < p)
    (i : ℕ) :
    ((A \ (charged k n A p).image Prod.fst).filter (fun x => x % p = i)).card ≤
      rk k (up (n-i) p) := by
  let B := A \ (charged k n A p).image Prod.fst
  let F := B.filter fun x => x % p = i
  let S := F.image fun x => x / p
  have hdecomp : ∀ x ∈ F, i + (x/p)*p = x := by
    intro x hx
    rw [← (mem_filter.mp hx).2, Nat.mul_comm]
    exact Nat.mod_add_div x p
  have him : S ⊆ range (up (n-i) p) := by
    intro q hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
    have hxl := mem_range.mp (hA (mem_sdiff.mp (mem_filter.mp hx).1).1)
    have hxe := hdecomp _ hx
    exact mem_range.mpr ((lt_up_iff hp).mpr (by omega))
  have hback : ∀ q ∈ S, i + q*p ∈ B := by
    intro q hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
    rw [hdecomp _ hx]
    exact (mem_filter.mp hx).1
  have hfree : aps k (up (n-i) p) S = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨x,y⟩ he
    obtain ⟨hy,ht⟩ := (mem_aps_iff hk him).mp he
    have lif : ∀ j ∈ range k, i + x*p + j*(y*p) ∈ B := by
      intro j hj
      rw [show i + x*p + j*(y*p) = i + (x+j*y)*p by ring]
      exact hback _ (ht _ hj)
    have hac : (i+x*p,y*p) ∈ charged k n A p := by
      refine mem_filter.mpr ⟨(mem_aps_iff hk hA).mpr
        ⟨Nat.mul_pos hy hp, fun j hj => (mem_sdiff.mp (lif j hj)).1⟩, ?_⟩
      exact dvd_mul_left p y
    have hz : i+x*p ∈ B := by
      simpa using lif 0 (mem_range.mpr (by omega))
    exact (mem_sdiff.mp hz).2 (mem_image_of_mem Prod.fst hac)
  have hinj : Set.InjOn (fun x => x/p) (↑F : Set ℕ) := by
    intro x hx y hy h
    exact (hdecomp x hx).symm.trans
      ((congrArg (fun z : ℕ => i + z*p) h).trans (hdecomp y hy))
  have hc : S.card = F.card := card_image_of_injOn hinj
  change F.card ≤ _
  rw [← hc]
  exact card_le_rk him hfree

/-- The bound for a single positive modulus does not require primality. -/
theorem single_exact (hk : 2 ≤ k) (hA : A ⊆ range n) (hp : 0 < p) :
    A.card ≤ budget k n p + (charged k n A p).card := by
  let D := (charged k n A p).image Prod.fst
  have hd : D ⊆ A := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    have h := (mem_filter.mp (mem_filter.mp he).1).2.2
    simpa using h 0 (mem_range.mpr (by omega))
  have hb : (A \ D).card ≤ budget k n p := by
    have hm : Set.MapsTo (fun x => x % p) (↑(A \ D) : Set ℕ) (↑(range p) : Set ℕ) :=
      fun x _ => mem_range.mpr (Nat.mod_lt x hp)
    rw [card_eq_sum_card_fiberwise hm]
    exact sum_le_sum fun i _ => class_bound hk hA hp i
  rw [← card_sdiff_add_card_eq_card hd]
  exact Nat.add_le_add hb card_image_le

theorem single (hk : 2 ≤ k) (hA : A ⊆ range n) (hp : 0 < p) :
    A.card - p * rk k (up n p) ≤ (charged k n A p).card := by
  have h := single_exact hk hA hp
  have hb := budget_le (n := n) hk hp
  omega

/-- Distinct primes hit a positive step fewer than b+1 times whenever every
    b+1-fold product would already make the progression too long. -/
theorem prime_overlap (hk : 2 ≤ k) (hA : A ⊆ range n)
    (hP : ∀ p ∈ P, Nat.Prime p)
    (hprod : ∀ Q ⊆ P, Q.card = b+1 → n ≤ (k-1) * ∏ p ∈ Q, p)
    (e : ℕ × ℕ) (he : e ∈ aps k n A) :
    (P.filter fun p => p ∣ e.2).card ≤ b := by
  obtain ⟨hd,hs⟩ := (mem_filter.mp he).2
  have hlast := mem_range.mp (hA (hs (k-1) (mem_range.mpr (by omega))))
  by_contra! hb
  obtain ⟨Q,hsub,hcard⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hb)
  have hQ : Q ⊆ P := fun p hp => (mem_filter.mp (hsub hp)).1
  have hfac : Q ⊆ e.2.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr
      ⟨hP p (hQ hp), (mem_filter.mp (hsub hp)).2, hd.ne'⟩
  have hdvd : (∏ p ∈ Q, p) ∣ e.2 :=
    (prod_dvd_prod_of_subset Q e.2.primeFactors (fun p => p) hfac).trans
      (Nat.prod_primeFactors_dvd e.2)
  have hc := (hprod Q hQ hcard).trans (Nat.mul_le_mul_left (k-1) (Nat.le_of_dvd hd hdvd))
  omega

theorem incidence (k n : ℕ) (A P : Finset ℕ) :
    ∑ p ∈ P, (charged k n A p).card =
    ∑ e ∈ aps k n A, (P.filter fun p => p ∣ e.2).card := by
  simp only [charged, card_filter]
  rw [sum_comm]

theorem exact_of_overlap (hk : 2 ≤ k) (hA : A ⊆ range n)
    (hP : ∀ p ∈ P, 0 < p)
    (hover : ∀ e ∈ aps k n A, (P.filter fun p => p ∣ e.2).card ≤ b) :
    ∑ p ∈ P, (A.card - budget k n p) ≤ b * (aps k n A).card := by
  calc
    _ ≤ ∑ p ∈ P, (charged k n A p).card := by
      apply sum_le_sum
      intro i hi
      have hl := single_exact hk hA (hP i hi)
      omega
    _ = _ := incidence k n A P
    _ ≤ ∑ _e ∈ aps k n A, b := sum_le_sum hover
    _ = _ := by simp [Nat.mul_comm]

theorem prime_exact (hk : 2 ≤ k) (hA : A ⊆ range n)
    (hP : ∀ p ∈ P, Nat.Prime p)
    (hprod : ∀ Q ⊆ P, Q.card = b+1 → n ≤ (k-1) * ∏ p ∈ Q, p) :
    ∑ p ∈ P, (A.card - budget k n p) ≤ b * (aps k n A).card :=
  exact_of_overlap hk hA (fun p hp => (hP p hp).pos) (prime_overlap hk hA hP hprod)

theorem prime_supersaturation (hk : 2 ≤ k) (hA : A ⊆ range n)
    (hP : ∀ p ∈ P, Nat.Prime p)
    (hprod : ∀ Q ⊆ P, Q.card = b+1 → n ≤ (k-1) * ∏ p ∈ Q, p) :
    P.card * A.card ≤ (∑ p ∈ P, p * rk k (up n p)) + b * (aps k n A).card := by
  calc
    _ = ∑ _p ∈ P, A.card := by simp
    _ ≤ ∑ p ∈ P, (p * rk k (up n p) + (A.card - budget k n p)) := by
      apply sum_le_sum
      intro q hq
      have h := budget_le (n := n) hk (hP q hq).pos
      omega
    _ = _ := sum_add_distrib
    _ ≤ _ := Nat.add_le_add_left (prime_exact hk hA hP hprod) _

end PrimeScale

#print axioms PrimeScale.mem_aps_iff
#print axioms PrimeScale.rk_attained
#print axioms PrimeScale.lt_up_iff
#print axioms PrimeScale.single_exact
#print axioms PrimeScale.single
#print axioms PrimeScale.prime_overlap
#print axioms PrimeScale.incidence
#print axioms PrimeScale.exact_of_overlap
#print axioms PrimeScale.prime_exact
#print axioms PrimeScale.prime_supersaturation
