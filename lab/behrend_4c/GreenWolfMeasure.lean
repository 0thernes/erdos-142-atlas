-- SPDX-License-Identifier: Apache-2.0
import Std

/-!
# Green–Wolf transfer by finite additivity

No cardinality assumption on the underlying space. The finite partition argument
works for a nonnegative finitely additive measure, including restrictions of
Haar probability measures to algebras of measurable sets. It uses no integral
API. Translation and dilation invariance are hypotheses, not conclusions.
-/
set_option autoImplicit false
namespace GreenWolfMeasure

class Mass (R : Type) [Zero R] [Add R] [LE R] : Prop where
  assoc : ∀ x y z : R, x + y + z = x + (y + z)
  comm : ∀ x y : R, x + y = y + x
  addZero : ∀ x : R, x + 0 = x
  refl : ∀ x : R, x ≤ x
  trans : ∀ {x y z : R}, x ≤ y → y ≤ z → x ≤ z
  addMono : ∀ {a b c d : R}, a ≤ b → c ≤ d → a + c ≤ b + d

variable {R X : Type} [Zero R] [Add R] [LE R] [Mass R]
local instance : Std.Associative (α := R) (· + ·) := ⟨Mass.assoc⟩
local instance : Std.Commutative (α := R) (· + ·) := ⟨Mass.comm⟩

/-- Integer scalar multiplication without field operations. -/
def copies {V : Type} [Zero V] [Add V] : Nat → V → V
  | 0, _ => 0
  | n+1, r => copies n r + r

theorem copies_zero (n : Nat) : copies n (0 : R) = 0 := by
  induction n with
  | zero => rfl
  | succ _ ih => rw [copies, ih, Mass.addZero]

theorem copies_add (n : Nat) (a b : R) :
    copies n (a+b) = copies n a + copies n b := by
  induction n with
  | zero => simp only [copies, Mass.addZero]
  | succ n ih => simp only [copies, ih]; ac_rfl

theorem copies_mono {a : R} (ha : 0 ≤ a) {m n : Nat} (h : m ≤ n) :
    copies m a ≤ copies n a := by
  induction h with
  | refl => apply Mass.refl
  | @step k _ ih =>
    rw [copies]
    exact Mass.trans ih (by
      have h' := Mass.addMono (Mass.refl (copies k a)) ha
      rw [Mass.addZero] at h'
      exact h')

/-- Measurability and finite additivity on arbitrary spaces. -/
structure Content (X R : Type) [Zero R] [Add R] [LE R] where
  meas : (X → Prop) → Prop
  μ : (X → Prop) → R
  full : meas (fun _ => True)
  inter : ∀ {s t}, meas s → meas t → meas fun x => s x ∧ t x
  diff : ∀ {s t}, meas s → meas t → meas fun x => s x ∧ ¬ t x
  empty : μ (fun _ => False) = 0
  nonneg : ∀ {s}, meas s → 0 ≤ μ s
  split : ∀ {s t}, meas s → meas t →
    μ s = μ (fun x => s x ∧ t x) + μ (fun x => s x ∧ ¬ t x)

open Classical
noncomputable section
namespace Content
variable (P : Content X R)

def hits (E : Nat → X → Prop) (I : List Nat) (x : X) : Nat :=
  I.countP (fun i => decide (E i x))

def total (s : X → Prop) (E : Nat → X → Prop) : List Nat → R
  | [] => 0
  | i::is => P.μ (fun x => s x ∧ E i x) + total s E is

theorem total_split {s t : X → Prop} (hs : P.meas s) (ht : P.meas t)
    (E : Nat → X → Prop) (I : List Nat) (he : ∀ i ∈ I, P.meas (E i)) :
    P.total s E I = P.total (fun x => s x ∧ t x) E I +
      P.total (fun x => s x ∧ ¬ t x) E I := by
  induction I with
  | nil => simp only [total, Mass.addZero]
  | cons i is ih =>
    simp only [List.forall_mem_cons] at he
    simp only [total, ih he.2, P.split (P.inter hs he.1) ht]
    have h₁ : (fun x => (s x ∧ E i x) ∧ t x) = (fun x => (s x ∧ t x) ∧ E i x) :=
      funext fun x => propext (by grind)
    have h₂ : (fun x => (s x ∧ E i x) ∧ ¬ t x) = (fun x => (s x ∧ ¬ t x) ∧ E i x) :=
      funext fun x => propext (by grind)
    rw [h₁, h₂]
    ac_rfl

/-- Integrate a two-sided bound on a finite sum of indicators by splitting
the space into the two pieces for each event. No measurable singleton needed. -/
theorem sandwich (E : Nat → X → Prop) (I : List Nat) (lo hi : Nat)
    (s : X → Prop) (hs : P.meas s) (off : Nat)
    (he : ∀ i ∈ I, P.meas (E i))
    (hc : ∀ x, s x → lo ≤ off + hits E I x ∧ off + hits E I x ≤ hi) :
    copies lo (P.μ s) ≤ copies off (P.μ s) + P.total s E I ∧
    copies off (P.μ s) + P.total s E I ≤ copies hi (P.μ s) := by
  induction I generalizing s off with
  | nil =>
    simp only [total, Mass.addZero]
    by_cases h : ∃ x, s x
    · obtain ⟨x, hx⟩ := h
      have h' := hc x hx
      simp [hits] at h'
      exact ⟨copies_mono (P.nonneg hs) h'.1, copies_mono (P.nonneg hs) h'.2⟩
    · have hz : s = fun _ => False := funext fun x =>
        propext ⟨fun hx => h ⟨x,hx⟩, False.elim⟩
      rw [hz, P.empty]
      simp only [copies_zero, Mass.refl, and_self]
  | cons i is ih =>
    simp only [List.forall_mem_cons] at he
    have hit := ih _ (P.inter hs he.1) (off+1) he.2 (by
      intro x hx
      have h := hc x hx.1
      simp only [hits, List.countP_cons, decide_eq_true_eq, hx.2, ite_true] at h ⊢
      omega)
    have miss := ih _ (P.diff hs he.1) off he.2 (by
      intro x hx
      have h := hc x hx.1
      simp only [hits, List.countP_cons, decide_eq_true_eq, hx.2, ite_false, Nat.add_zero] at h ⊢
      exact h)
    have lo' := Mass.addMono hit.1 miss.1
    have hi' := Mass.addMono hit.2 miss.2
    rw [total, P.total_split hs he.1 E is he.2, P.split hs he.1]
    simp only [copies_add]
    simp only [copies] at lo' hi'
    have rearrange (a b c d e : R) :
        a + b + (c + (d + e)) = (a + c + d) + (b + e) := by ac_rfl
    rw [rearrange]
    exact ⟨lo', hi'⟩

theorem uniform (E : Nat → X → Prop) (I : List Nat) (r : R)
    (he : ∀ i ∈ I, P.μ (E i) = r) :
    P.total (fun _ => True) E I = copies I.length r := by
  induction I with
  | nil => rfl
  | cons i is ih =>
    simp only [List.forall_mem_cons] at he
    simp only [total, true_and, he.1, ih he.2, List.length_cons, copies]
    exact Mass.comm _ _

theorem extrema (E : Nat → X → Prop) (I : List Nat) (lo hi : Nat) (r : R)
    (he : ∀ i ∈ I, P.meas (E i)) (heq : ∀ i ∈ I, P.μ (E i) = r)
    (hc : ∀ x, lo ≤ hits E I x ∧ hits E I x ≤ hi) :
    copies lo (P.μ fun _ => True) ≤ copies I.length r ∧
    copies I.length r ≤ copies hi (P.μ fun _ => True) := by
  have h := P.sandwich E I lo hi _ P.full 0 he (by simpa using hc)
  rw [P.uniform E I r heq, copies, Mass.comm (0 : R), Mass.addZero] at h
  exact h

end Content

theorem bounded_max {f : X → Nat} (x₀ : X) (n : Nat) (h : ∀ x, f x ≤ n) :
    ∃ x, ∀ y, f y ≤ f x := by
  induction n with
  | zero => exact ⟨x₀, fun y => Nat.le_trans (h y) (Nat.zero_le _)⟩
  | succ n ih =>
    by_cases e : ∃ x, f x = n+1
    · obtain ⟨x,hx⟩ := e
      exact ⟨x, fun y => hx.symm ▸ h y⟩
    · exact ih fun x => Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (h x) (fun hx => e ⟨x,hx⟩))

/-- An avoiding parameter as soon as the total mass of forbidden events
is less than the measure of the space. -/
theorem avoid (P : Content X R) (E : Nat → X → Prop) (q : Nat) (r : R)
    (he : ∀ i, i < q → P.meas (E i) ∧ P.μ (E i) = r)
    (small : ¬ P.μ (fun _ => True) ≤ copies q r) :
    ∃ x, ∀ i, i < q → ¬ E i x := by
  apply Classical.byContradiction
  intro bad
  have bound (x : X) : 1 ≤ Content.hits E (List.range q) x ∧
      Content.hits E (List.range q) x ≤ q := by
    constructor
    · apply Nat.succ_le_of_lt
      apply List.countP_pos_iff.mpr
      apply Classical.byContradiction
      intro h
      exact bad ⟨x, fun i hi hix =>
        h ⟨i, List.mem_range.mpr hi, decide_eq_true hix⟩⟩
    · simpa only [Content.hits, List.length_range] using
        (List.countP_le_length (l := List.range q) (p := fun i => decide (E i x)))
  have hh := (P.extrema E (List.range q) 1 q r
    (fun i hi => (he i (List.mem_range.mp hi)).1)
    (fun i hi => (he i (List.mem_range.mp hi)).2) bound).1
  rw [List.length_range, copies, copies, Mass.comm (0 : R), Mass.addZero] at hh
  exact small hh

/-- A translate attaining at least the average number of visits. -/
theorem capture (P : Content X R) (x₀ : X) (E : Nat → X → Prop) (N : Nat) (r : R)
    (he : ∀ i, i < N → P.meas (E i) ∧ P.μ (E i) = r) :
    ∃ x, copies N r ≤ copies (Content.hits E (List.range N) x) (P.μ fun _ => True) := by
  obtain ⟨x,hx⟩ := bounded_max (f := Content.hits E (List.range N)) x₀ (List.range N).length
    (fun _ => List.countP_le_length)
  have hh := (P.extrema E (List.range N) 0 (Content.hits E (List.range N) x) r
    (fun i hi => (he i (List.mem_range.mp hi)).1)
    (fun i hi => (he i (List.mem_range.mp hi)).2) (fun y => ⟨Nat.zero_le _, hx y⟩)).2
  rw [List.length_range] at hh
  exact ⟨x, hh⟩

section Affine
variable [Zero X] [Add X] [Std.Associative (α := X) (· + ·)]
    [Std.Commutative (α := X) (· + ·)]

theorem copies_sum (add0 : ∀ x : X, x + 0 = x) (i j : Nat) (b : X) :
    copies (i+j) b = copies i b + copies j b := by
  induction j with
  | zero => simp only [Nat.add_zero, copies, add0]
  | succ j ih => rw [Nat.add_succ, copies, ih, copies]; ac_rfl

/-- A genuine finite subset of the integer interval [0,N), with no
three-term arithmetic progression of positive common difference. -/
def Admissible (N : Nat) (S : List Nat) : Prop :=
  S.Nodup ∧ (∀ x ∈ S, x < N) ∧
  ∀ x d : Nat, 0 < d → x ∈ S → x+d ∈ S → x+d+d ∉ S

/-- The Green–Wolf step on any commutative additive monoid. Only even
endpoint dilations up to N−1 are used. No independence hypothesis. -/
theorem transfer (P : Content X R) (add0 : ∀ x : X, x + 0 = x)
    (N : Nat) (A D : X → Prop)
    (robust : ∀ x y z v, A x → A y → A z → x+z = y+y → z = x+v → D v)
    (shift : ∀ t, P.meas (fun x => A (x+t)) ∧ P.μ (fun x => A (x+t)) = P.μ A)
    (dilate : ∀ d : Nat, 0 < d → d+d < N →
      P.meas (fun b => D (copies (d+d) b)) ∧ P.μ (fun b => D (copies (d+d) b)) = P.μ D)
    (small : ¬ P.μ (fun _ => True) ≤ copies ((N-1)/2) (P.μ D)) :
    ∃ S, Admissible N S ∧ copies N (P.μ A) ≤ copies S.length (P.μ fun _ => True) := by
  obtain ⟨b,hb⟩ := avoid P (fun i b => D (copies ((i+1)+(i+1)) b)) ((N-1)/2) (P.μ D)
    (fun i hi => dilate (i+1) (by omega) (by omega)) small
  obtain ⟨a,ha⟩ := capture P 0 (fun i x => A (x + copies i b)) N (P.μ A)
    (fun i _ => shift (copies i b))
  let S := (List.range N).filter (fun i => decide (A (a + copies i b)))
  have mem (i : Nat) : i ∈ S ↔ i < N ∧ A (a + copies i b) := by simp [S]
  refine ⟨S, ⟨List.Nodup.sublist List.filter_sublist List.nodup_range,
    fun i hi => ((mem i).mp hi).1, ?_⟩, ?_⟩
  · intro i d hd hi hj hk
    have hx := ((mem i).mp hi).2
    have hy := ((mem (i+d)).mp hj).2
    obtain ⟨hN,hz⟩ := (mem (i+d+d)).mp hk
    have bad := hb (d-1) (by omega)
    simp only [Nat.sub_add_cancel hd] at bad
    exact bad (robust _ _ _ _ hx hy hz
      (by simp only [copies_sum add0]; ac_rfl)
      (by simp only [copies_sum add0]; ac_rfl))
  · rw [Content.hits, List.countP_eq_length_filter] at ha
    exact ha

end Affine
end

#print axioms Content.sandwich
#print axioms transfer
end GreenWolfMeasure
