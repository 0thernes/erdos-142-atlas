import Prime
import Curvature

/-!
# From an actual progression count to a local decrease in dyadic loss

The argument keeps the upper end T of the comparison window separate
from the ambient interval n. Neither n nor any prime must divide T.
-/

open Finset Scale142.Curvature
namespace PrimeScale
variable {k n s p t q b : ℕ} {A P : Finset ℕ}

theorem split_interval (hk : 2 ≤ k) (hn : n ≤ t) :
    rk k t ≤ rk k n + rk k (t-n) := by
  obtain ⟨S,hS,hf,eq⟩ := rk_attained hk t
  let L := S.filter (fun x => x < n)
  let U := S.filter (fun x => ¬ x < n)
  have low : L ⊆ range n := fun _ hx => mem_range.mpr (mem_filter.mp hx).2
  have lf : aps k n L = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨a,d⟩ he
    obtain ⟨hd,h⟩ := (mem_aps_iff hk low).mp he
    have hmem : (a,d) ∈ aps k t S :=
      (mem_aps_iff hk hS).mpr ⟨hd, fun i hi => (mem_filter.mp (h i hi)).1⟩
    rw [hf] at hmem
    exact notMem_empty _ hmem
  let R := U.image (fun x => x - n)
  have right : R ⊆ range (t-n) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have := mem_range.mp (hS (mem_filter.mp hy).1)
    have g := (mem_filter.mp hy).2
    exact mem_range.mpr (by omega)
  have rf : aps k (t-n) R = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨a,d⟩ he
    obtain ⟨hd,h⟩ := (mem_aps_iff hk right).mp he
    have hmem : (n+a,d) ∈ aps k t S := by
      refine (mem_aps_iff hk hS).mpr ⟨hd,?_⟩
      intro i hi
      obtain ⟨y,hy,e⟩ := mem_image.mp (h i hi)
      obtain ⟨ys,ge⟩ := mem_filter.mp hy
      rwa [show n+a+i*d = y by omega]
    rw [hf] at hmem
    exact notMem_empty _ hmem
  have rc : R.card = U.card := by
    apply card_image_of_injOn
    intro x hx y hy h
    have a := (mem_filter.mp hx).2
    have c := (mem_filter.mp hy).2
    change x - n = y - n at h
    omega
  have parts : L.card + U.card = S.card := card_filter_add_card_filter_not _
  rw [eq, ← parts, ← rc]
  exact Nat.add_le_add (card_le_rk low lf) (card_le_rk right rf)

theorem tile (hk : 2 ≤ k) (hs : 0 < s) (n : ℕ) :
    s * rk k n ≤ (n+s)*rk k s := by
  by_cases empty : n = 0
  · rw [empty,zero_add]
    exact Nat.mul_le_mul_left s (rk_mono hk (Nat.zero_le s))
  have h : 0 < up n s := (lt_up_iff hs).mpr (by simpa using Nat.pos_of_ne_zero empty)
  have len : up n (up n s) ≤ s := by
    by_contra! bad
    have lower := (lt_up_iff h).mp bad
    have upper := not_lt.mp (mt (lt_up_iff hs).mpr (lt_irrefl (up n s)))
    rw [Nat.mul_comm] at lower
    omega
  obtain ⟨S,hS,hf,eq⟩ := rk_attained hk n
  have r := single_exact hk hS h
  rw [charged, hf, filter_empty, card_empty, Nat.add_zero] at r
  have e : s * up n s ≤ n+s := by
    have h1 := (lt_up_iff hs).mp (show up n s - 1 < up n s by omega)
    rw [Nat.sub_mul, one_mul, Nat.mul_comm (up n s)] at h1
    omega
  rw [eq]
  calc
    _ ≤ s * (up n s * rk k s) :=
      Nat.mul_le_mul_left s ((r.trans (budget_le hk h)).trans
        (Nat.mul_le_mul_left _ (rk_mono hk len)))
    _ ≤ _ := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ e

theorem compare_scales (hk : 2 ≤ k) (hs : 0 < s) (hn : n ≤ t)
    (hp : 0 < p) (hpq : p ≤ q) :
    s * (p * rk k (up n p) + rk k t) ≤
      s * rk k n + (t + (2*q+1)*s)*rk k s := by
  have top : p * up n p ≤ n+p := by
    rw [Nat.mul_comm]
    exact (Nat.div_mul_le_self (n+p-1) p).trans (by omega)
  have budget' : p*(up n p+s) + (t-n+s) ≤ t+(2*q+1)*s := by
    have hom := Nat.mul_le_mul_right s hpq
    have hq : q ≤ q*s := by simpa using Nat.mul_le_mul_left q hs
    rw [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, one_mul]
    omega
  calc
    _ ≤ p*(s*rk k (up n p)) + s*(rk k n + rk k (t-n)) := by
      rw [Nat.mul_add, Nat.mul_left_comm s p]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left s (split_interval hk hn)) _
    _ ≤ p*((up n p+s)*rk k s) + (s*rk k n + (t-n+s)*rk k s) := by
      rw [Nat.mul_add s]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (tile hk hs _))
        (Nat.add_le_add_left (tile hk hs _) _)
    _ = s*rk k n + (p*(up n p+s)+(t-n+s))*rk k s := by ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ budget') _

/-- A finite comparison with no logarithms or growth hypotheses. -/
theorem scale_bound (hk : 2 ≤ k) (hs : 0 < s) (hn : n ≤ t)
    (hA : A ⊆ range n) (hP : ∀ p ∈ P, Nat.Prime p) (hq : ∀ p ∈ P, p ≤ q)
    (hprod : ∀ Q ⊆ P, Q.card = b+1 → n ≤ (k-1) * ∏ p ∈ Q, p) :
    P.card * (s*(A.card + rk k t)) ≤
      P.card * (s*rk k n + (t+(2*q+1)*s)*rk k s) + s*(b*(aps k n A).card) := by
  have first := Nat.mul_le_mul_left s (prime_supersaturation hk hA hP hprod)
  have second := sum_le_sum (s := P) (fun p hp =>
    compare_scales hk hs hn (hP p hp).pos (hq p hp))
  rw [← mul_sum, sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at second
  rw [Nat.mul_add s] at first
  rw [Nat.mul_add s] at second
  rw [Nat.mul_add s, Nat.mul_add, Nat.mul_left_comm P.card s, Nat.mul_left_comm P.card s]
  omega

/-- If progressions are too scarce to pay for the excess, the two
comparison lengths must exhibit an actual deficit. -/
theorem deficit {g : ℕ} (hk : 2 ≤ k) (hs : 0 < s) (hn : n ≤ t)
    (hA : A ⊆ range n) (hP : ∀ p ∈ P, Nat.Prime p) (hq : ∀ p ∈ P, p ≤ q)
    (hp : 0 < P.card)
    (hprod : ∀ Q ⊆ P, Q.card = b+1 → n ≤ (k-1) * ∏ p ∈ Q, p)
    (few : P.card * (s*rk k n + (2*q+1)*s*rk k s + g) + s*(b*(aps k n A).card)
      ≤ P.card * (s*A.card)) :
    s*rk k t + g ≤ t*rk k s := by
  have up := scale_bound hk hs hn hA hP hq hprod
  apply Nat.le_of_mul_le_mul_left _ hp
  simp only [Nat.mul_add, Nat.add_mul] at few up ⊢
  omega

#print axioms PrimeScale.deficit
#print axioms PrimeScale.split_interval
#print axioms PrimeScale.tile
#print axioms PrimeScale.compare_scales
#print axioms PrimeScale.scale_bound
end PrimeScale
