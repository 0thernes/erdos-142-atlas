-- SPDX-License-Identifier: Apache-2.0
import Gram
import Homogeneous
import Mathlib.Algebra.BigOperators.Field

/-! Fixed-cardinality transfer for signed weights on the Boolean cube. -/
set_option autoImplicit false
noncomputable section
open Finset FourierKernel
namespace ExactLayer

/-- Syntactic Boolean degree. Coordinates may be multiplied repeatedly. -/
inductive Deg {V : Type} [DecidableEq V] : ℕ → (Finset V → ℝ) → Prop
| mono (S : Finset V) (a : ℝ) : Deg S.card (fun A => if S ⊆ A then a else 0)
| up {d e : ℕ} {g : Finset V → ℝ} : Deg d g → d ≤ e → Deg e g
| add {d : ℕ} {f g : Finset V → ℝ} : Deg d f → Deg d g → Deg d (fun A => f A + g A)
| scale {d : ℕ} {g : Finset V → ℝ} (a : ℝ) : Deg d g → Deg d (fun A => a * g A)
| coord {d : ℕ} {g : Finset V → ℝ} (v : V) : Deg d g →
    Deg (d+1) (fun A => if v ∈ A then g A else 0)

variable {V : Type} [DecidableEq V]
theorem Deg.sum {U : Type} (s : Finset U) {d : ℕ} (f : U → Finset V → ℝ)
    (h : ∀ i ∈ s, Deg d (f i)) : Deg d (fun A => ∑ i ∈ s, f i A) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (Deg.up (Deg.mono (∅ : Finset V) 0) (show (∅ : Finset V).card ≤ d by simp))
  | @insert a t ha ih =>
    simp_rw [sum_insert ha]
    exact Deg.add (h a (mem_insert_self _ _)) (ih fun i h' => h i (mem_insert_of_mem h'))

variable [Fintype V]

theorem Deg.shift {d : ℕ} {g : Finset V → ℝ} (hg : Deg d g) (c : ℝ) :
    Deg (d+1) (fun A => ((A.card : ℝ)-c) * g A) := by
  have q := Deg.sum univ (fun (i : V) (A : Finset V) => if i ∈ A then g A else 0)
    (fun i _ => Deg.coord i hg)
  have he : (fun A : Finset V => ((A.card : ℝ)-c) * g A) =
      fun A => (∑ i : V, if i ∈ A then g A else 0) + -c * g A := by
    funext A
    rw [← sum_filter, show univ.filter (fun i => i ∈ A) = A by ext; simp, sum_const,
      nsmul_eq_mul]
    ring
  rw [he]
  exact Deg.add q (Deg.scale (-c) (hg.up (by omega)))

/-- Standard positivity at order 2r and a single lower size inequality. -/
structure Localized (w : Finset V → ℝ) (m r : ℕ) : Prop where
  mass : (∑ A, w A) = 1
  psd : ∀ g, Deg (2*r) g → 0 ≤ ∑ A, w A * (g A)^2
  lower : ∀ (d : ℕ) (g : Finset V → ℝ), d < 2*r → Deg d g →
    0 ≤ ∑ A, w A * ((A.card:ℝ) - m - 2*(r:ℝ)) * (g A)^2

theorem pow_test {w : Finset V → ℝ} {m r : ℕ} (h : Localized w m r)
    (k d : ℕ) (g : Finset V → ℝ) (hg : Deg d g) (hk : 2*d+k ≤ 4*r) :
    0 ≤ ∑ A, w A * ((A.card:ℝ)-m-2*(r:ℝ))^k * (g A)^2 := by
  match k with
  | 0 => simpa using h.psd g (hg.up (by omega))
  | 1 => simpa using h.lower d g (by omega) hg
  | k+2 =>
    have ht := pow_test h k (d+1) _ (hg.shift ((m:ℝ)+2*r)) (by omega)
    refine le_trans ht (le_of_eq ?_)
    refine sum_congr rfl ?_
    intro A _
    rw [pow_add]
    ring
termination_by k

theorem power {w : Finset V → ℝ} {m r : ℕ} (h : Localized w m r) :
    PowerPSD w m r := by
  intro R hr a k hk
  have hd : Deg r (poly R a) :=
    Deg.sum R (fun I A => if I ⊆ A then a I else 0)
      (fun I hi => (Deg.mono I (a I)).up (hr I hi))
  exact pow_test h k r _ hd (by omega)

theorem denom {w : Finset V → ℝ} {m r : ℕ} (h : Localized w m r) (hm : 1 ≤ m) :
    1 ≤ raw w (2*r) m ∅ := by
  have h1 : Deg 0 (fun _ : Finset V => (1:ℝ)) := by simpa using Deg.mono (∅ : Finset V) 1
  have he : ∀ k : ℕ, k ≤ 2*r →
      0 ≤ ∑ A, w A * ((A.card:ℝ)-m-2*(r:ℝ))^k := by
    intro k hk
    simpa using pow_test h k 0 _ h1 (by omega)
  simpa [raw, atom, fall] using shift_fall_total_lower he h.mass
    (show (1:ℝ) ≤ m by exact_mod_cast hm) (2*r) le_rfl

def normalized (w : Finset V → ℝ) (m r : ℕ) (S : Finset V) : ℝ :=
  raw w (2*r) m S / raw w (2*r) m ∅

structure Layer (y : Finset V → ℝ) (m r : ℕ) (bad : Finset V → Prop) : Prop where
  norm : y ∅ = 1
  vanishes : ∀ S, bad S → y S = 0
  positive : ∀ S : Finset V, S.card ≤ 2*r → 0 ≤ y S
  exactSize : ∀ S : Finset V, S.card < 2*r → (∑ i : V, y (insert i S)) = (m:ℝ) * y S
  psd : ∀ R : Finset (Finset V), (∀ I ∈ R, I.card ≤ r) → ∀ a : Finset V → ℝ,
    0 ≤ ∑ I ∈ R, ∑ J ∈ R, a I * a J * y (I ∪ J)

/-- The input is signed. No exact-size constraint is assumed. -/
theorem transfer {w : Finset V → ℝ} {m r : ℕ} {bad : Finset V → Prop}
    (hr : 1 ≤ r) (hm : 2*r ≤ m) (h : Localized w m r)
    (hb : ∀ S, bad S → ∀ A, S ⊆ A → w A = 0) :
    Layer (normalized w m r) m r bad := by
  have hd : 0 < raw w (2*r) m ∅ := lt_of_lt_of_le zero_lt_one (denom h (by omega))
  have he := raw_sum w (2*r) m
  have hq := Slice.full_psd_of_top (raw w (2*r) m) r m (by omega) he (top w m r (power h))
  constructor
  · exact div_self hd.ne'
  · intro S hs
    unfold normalized
    rw [raw_zero w _ _ S (hb S hs), zero_div]
  · intro S hs
    refine div_nonneg (raw_positive w _ _ hm ?_ S hs) hd.le
    intro I hi
    have t := h.psd _ ((Deg.mono I 1).up hi.le)
    refine le_trans t (le_of_eq ?_)
    apply sum_congr rfl
    intro A _
    by_cases ha : I ⊆ A <;> simp [ha]
  · intro S hs
    unfold normalized
    rw [← sum_div, he S hs, mul_div_assoc]
  · intro R hh a
    unfold normalized
    simp only [← mul_div_assoc, ← sum_div]
    exact div_nonneg (hq R hh a) hd.le

theorem singleton_mass {y : Finset V → ℝ} {m r : ℕ} {bad : Finset V → Prop}
    (h : Layer y m r bad) (hr : 1 ≤ r) : (∑ i : V, y {i}) = (m:ℝ) := by
  simpa [h.norm] using h.exactSize ∅ (by simp; omega)

#print axioms power
#print axioms denom
#print axioms transfer
#print axioms singleton_mass

/-- Positive-step progressions in the actual integer interval. -/
def HasProgression {N : ℕ} (k : ℕ) (S : Finset (Fin N)) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → ∃ v ∈ S, v.val = a + i*d

/-- The same exact-size witness works for every progression length at least three. -/
theorem interval_transfer {N m r : ℕ} {w : Finset (Fin N) → ℝ}
    (hr : 1 ≤ r) (hm : 2*r ≤ m) (h : Localized w m r)
    (hf : ∀ A, HasProgression 3 A → w A = 0) :
    ∃ y : Finset (Fin N) → ℝ, (∑ i, y {i}) = (m:ℝ) ∧
      ∀ k : ℕ, 3 ≤ k → Layer y m r (HasProgression k) := by
  have q (k : ℕ) (hk : 3 ≤ k) : Layer (normalized w m r) m r (HasProgression k) := by
    apply transfer hr hm h
    rintro S ⟨a,d,hd,he⟩ A hS
    apply hf
    refine ⟨a,d,hd,?_⟩
    intro i hi
    obtain ⟨v,hv,eq⟩ := he i (by omega)
    exact ⟨v,hS hv,eq⟩
  exact ⟨_, singleton_mass (q 3 le_rfl) hr, q⟩

#print axioms interval_transfer
end ExactLayer
