-- SPDX-License-Identifier: MIT OR Apache-2.0
-- Alexander Stephen Donahue, 2026
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
Offset rigidity for a run of L singleton blocks, indexed 0,...,L-1.
The divisibility, parity and multiplicity hypotheses isolate the
arithmetic consequences of the residue windows in the paper.
-/

namespace Grid142
open Finset

/-- A run cannot repeat the same positive adjacent drop three times. -/
def AtMostTwo (d : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ i j k, i < j → j < k → k < n → 0 < d i → d i = d j → d j = d k → False

/-- The first occurrence of the positive even drop 2u takes slot 2u-2.
Its second occurrence takes slot 2u-1. Thus the largest drop dominates
the size of any subset of indices. -/
private theorem max_cost {n : ℕ} (d : ℕ → ℕ)
    (pos : ∀ i, i < n → 0 < d i) (even : ∀ i, i < n → d i % 2 = 0)
    (twice : AtMostTwo d n) (s : Finset ℕ) (hs : ∀ i ∈ s, i < n)
    (M : ℕ) (bound : ∀ i ∈ s, d i ≤ M) : s.card ≤ M := by
  classical
  let old := fun i => ∃ r, r < i ∧ d r = d i
  let slot := fun i => if old i then d i - 1 else d i - 2
  have diff : ∀ i j, i < j → j < n → slot i ≠ slot j := by
    intro i j hij hj
    have hi := hij.trans hj
    have pi := pos i hi
    have pj := pos j hj
    have ei := even i hi
    have ej := even j hj
    intro he
    have eq : d i = d j := by
      unfold slot at he
      split at he <;> split at he <;> omega
    have oj : old j := ⟨i,hij,eq⟩
    have ni : ¬ old i := by
      rintro ⟨r,hr,hd⟩
      exact twice r i j hr hij hj (by omega) hd eq
    unfold slot at he
    rw [ite_eq_right ni, ite_eq_left oj] at he
    omega
  rw [← card_range M]
  refine card_le_card_of_injOn slot ?_ ?_
  · intro i hi
    have hp := pos i (hs i hi)
    have hm := bound i hi
    apply mem_range.mpr
    unfold slot
    split <;> omega
  · intro i hi j hj he
    rcases lt_trichotomy i j with hij|hij|hij
    · exact (diff i j hij (hs j hj) he).elim
    · exact hij
    · exact (diff j i hij (hs i hi) he.symm).elim

/-- A triangular lower bound for the sum of the positive even drops. -/
theorem even_drop_sum {n : ℕ} (d : ℕ → ℕ)
    (pos : ∀ i, i < n → 0 < d i) (even : ∀ i, i < n → d i % 2 = 0)
    (twice : AtMostTwo d n) :
    n*(n+1) ≤ 2 * ∑ i ∈ range n, d i := by
  have aux : ∀ s : Finset ℕ, (∀ i ∈ s, i < n) →
      s.card*(s.card+1) ≤ 2 * ∑ i ∈ s, d i := by
    intro s
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      intro hs
      rcases s.eq_empty_or_nonempty with hem | hne
      · simp [hem]
      obtain ⟨m,hm,hmax⟩ := s.exists_max_image d hne
      have lower := max_cost d pos even twice s hs (d m) hmax
      have prev := ih (s.erase m) (erase_ssubset hm)
        (fun i hi => hs i (mem_of_mem_erase hi))
      have eq := sum_erase_add _ d hm
      have card : s.card = (s.erase m).card + 1 := by
        have := card_pos.mpr hne
        rw [card_erase_of_mem hm]
        omega
      rw [card] at lower ⊢
      nlinarith
  simpa using aux (range n) (fun _ h => mem_range.mp h)

private theorem adjacent_divisors {x a : ℕ} (hx : 0 < x) (ha : a ∣ x)
    (hb : a+1 ∣ x) : a*(a+1) ≤ x := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  have e : a*u = a*v+v := by rw [← hu,hv,Nat.add_mul,Nat.one_mul]
  have e' : a*(u-v) = v := by rw [Nat.mul_sub,e,Nat.add_sub_cancel_left]
  apply Nat.le_of_dvd hx
  exact ⟨u-v, by rw [Nat.mul_comm a (a+1), Nat.mul_assoc, e', hv]⟩

private theorem flat_edge {L x : ℕ} (hL : 2 ≤ L) (hx : 0 < x)
    (ha : L-2 ∣ x) (hb : L-1 ∣ x) : L*(L-2) ≤ 2*x := by
  have h := adjacent_divisors hx ha (by rwa [show L-2+1 = L-1 by omega])
  have := Nat.mul_le_mul_left (L-2) (show L ≤ 2*(L-2+1) by omega)
  nlinarith

/-- A level pair forces a large drop on the path to each unequal endpoint.
An equal endpoint extends the plateau all the way to that endpoint. -/
theorem flat_run_cost {L : ℕ} (f : ℕ → ℕ) (hL : 3 ≤ L)
    (mono : ∀ i j, i ≤ j → j < L → f j ≤ f i)
    (res : ∀ i j, i < j → j < L → j-i ∣ f i - f j)
    (diff : f (L-1) < f 0)
    (pair : ∃ i, i < L-1 ∧ f i = f (i+1)) :
    L*(L-2) ≤ 2*(f 0 - f (L-1)) := by
  obtain ⟨i,hi,hpair⟩ := pair
  have last := res 0 (L-1) (by omega) (by omega)
  rw [Nat.sub_zero] at last
  have hi0 := mono 0 i (by omega) (by omega)
  have hei := mono i (L-1) (by omega) (by omega)
  by_cases leq : f i = f 0
  · have f1 : f 1 = f 0 := by
      have := mono 1 (i+1) (by omega) (by omega)
      have := mono 0 1 (by omega) (by omega)
      omega
    have aux := res 1 (L-1) (by omega) (by omega)
    rw [f1, show L-1-1 = L-2 by omega] at aux
    exact flat_edge (by omega) (by omega) aux last
  by_cases req : f i = f (L-1)
  · have fp : f (L-2) = f (L-1) := by
      have := mono i (L-2) (by omega) (by omega)
      have := mono (L-2) (L-1) (by omega) (by omega)
      omega
    have aux := res 0 (L-2) (by omega) (by omega)
    rw [fp,Nat.sub_zero] at aux
    exact flat_edge (by omega) (by omega) aux last
  have ipos : 0 < i := by
    by_contra h
    exact leq (by rw [show i=0 by omega])
  have iend : i+1 < L-1 := by
    by_contra h
    rw [show i+1=L-1 by omega] at hpair
    exact req hpair
  have d1 := res 0 i ipos (by omega)
  have d2 := res 0 (i+1) (by omega) (by omega)
  rw [Nat.sub_zero] at d1
  rw [Nat.sub_zero,← hpair] at d2
  have left := adjacent_divisors (by omega : 0 < f 0 - f i) d1 d2
  let b := L-1-(i+1)
  have d3 := res (i+1) (L-1) iend (by omega)
  have d4 := res i (L-1) hi (by omega)
  rw [← hpair] at d3
  rw [show L-1-i=b+1 by unfold b; omega] at d4
  have right := adjacent_divisors (a := b) (by omega : 0 < f i - f (L-1)) d3 d4
  have full : f 0 - f (L-1) = (f 0 - f i) + (f i - f (L-1)) := by omega
  have lb : L*(L-2) ≤ 2*(i*(i+1)+b*(b+1)) := by
    rw [show L-2=i+b by unfold b; omega]
    have len : L = i+b+2 := by unfold b; omega
    rw [len]
    rcases le_total i b with h|h
    · nlinarith [Nat.mul_le_mul_left (b-i) h, Nat.sub_add_cancel h]
    · nlinarith [Nat.mul_le_mul_left (i-b) h, Nat.sub_add_cancel h]
  omega

/-- A nonconstant run pays at least L(L-2)/2 in total offset loss. -/
theorem run_cost {L : ℕ} (f : ℕ → ℕ) (hL : 3 ≤ L)
    (mono : ∀ i j, i ≤ j → j < L → f j ≤ f i)
    (res : ∀ i j, i < j → j < L → j-i ∣ f i - f j)
    (even : ∀ i, i < L-1 → (f i - f (i+1)) % 2 = 0)
    (twice : AtMostTwo (fun i => f i - f (i+1)) (L-1))
    (diff : f (L-1) < f 0) :
    L*(L-2) ≤ 2*(f 0 - f (L-1)) := by
  by_cases pair : ∃ i, i < L-1 ∧ f i = f (i+1)
  · exact flat_run_cost f hL mono res diff pair
  let d := fun i => f i - f (i+1)
  have pos : ∀ i, i < L-1 → 0 < d i := by
    intro i hi
    have h := mono i (i+1) (by omega) (by omega)
    have hne : f i ≠ f (i+1) := fun he => pair ⟨i,hi,he⟩
    unfold d
    omega
  have tel : ∀ n, n < L → (∑ i ∈ range n, d i) + f n = f 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      rw [sum_range_succ]
      have := ih (by omega)
      have := mono n (n+1) (by omega) hn
      unfold d at *
      omega
  have cost := even_drop_sum d pos even twice
  have eq := tel (L-1) (by omega)
  rw [show L-1+1=L by omega, Nat.mul_comm] at cost
  have := Nat.mul_le_mul_left L (show L-2 ≤ L-1 by omega)
  omega

/-- Startup at p ≥ 29. The length condition is 3 L ≥ p-3. -/
theorem startup_constant {p L : ℕ} (f : ℕ → ℕ) (hp : 29 ≤ p) (hlen : p-3 ≤ 3*L)
    (span : f 0 - f (L-1) ≤ p-1)
    (mono : ∀ i j, i ≤ j → j < L → f j ≤ f i)
    (res : ∀ i j, i < j → j < L → j-i ∣ f i - f j)
    (even : ∀ i, i < L-1 → (f i - f (i+1)) % 2 = 0)
    (twice : AtMostTwo (fun i => f i - f (i+1)) (L-1)) :
    ∀ i, i < L → f i = f 0 := by
  intro i hi
  have h₁ := mono 0 i (by omega) hi
  have h₂ := mono i (L-1) (by omega) (by omega)
  by_contra hne
  have cost := run_cost f (by omega) mono res even twice (by omega)
  have lb := Nat.mul_le_mul_left L (show 7 ≤ L-2 by omega)
  omega

#print axioms even_drop_sum
#print axioms flat_run_cost
#print axioms run_cost
#print axioms startup_constant
end Grid142
