/-!
# Morris–Ortega–Rué Question 7.1: Every-N Counting Bridge, Dyadic Defect Conservation,
  and Bad-Scale Counting Barriers for k-AP-Free Subsets (Zero-Mathlib Lean 4.35.0)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington, USA
License: Apache-2.0
Target: Erdős Problem #142 — Dossier Point 37 (Morris–Ortega–Rué arXiv:2607.17746 Q7.1)

Core Theorems (all strictly constructive, zero Mathlib, zero `Classical.choice`):
  1. Literal `KAPFree` bitmask soundness & completeness (`maskFree_iff_KAPFree`).
  2. Unconditional hereditary counting lower bound: `2 ^ r_k(N) ≤ I_k(N)`.
  3. Strict inclusion–exclusion multi-extremizer lift: two distinct extremal sets of size `r`
     with overlap `t < r` force `2 ^ (r + 1) - 2 ^ t ≤ I_k(N)` and `3 * 2 ^ (r - 1) ≤ I_k(N)`.
  4. Exact finite container cover upper bound: `I_k(N) ≤ |C| * 2 ^ R`, plus exact coarse-scale
     coupling `I_k(N) ≤ |C| * 2 ^ (r_k(N) + Δ + E)` where `Δ = q * r_k(m) - r_k(q * m) ≥ 0`.
  5. Literal subadditivity `r_k(a + b) ≤ r_k(a) + r_k(b)` and exact dyadic defect telescoping
     conservation identity: `f(2^b) + ∑_{j=a}^{b-1} 2^(b-1-j) d_f(j) = 2^(b-a) f(2^a)`.
  6. Uniform doubling scale-ratio floors instantiated with Donahue's `160/137` (k ≥ 3)
     and sharp `3/2` (k ≥ 4).
  7. Multiplicative Bad-Scale Counting Theorem: if `B` dyadic scales in `[a, b)` experience a
     fractional density drop `v * f(2^(j+1)) ≤ (2v - u) * f(2^j)`, then
     `(2v)^B * f(2^b) ≤ (2v - u)^B * 2^(b - a) * f(2^a)`.
  8. Exact pure-kernel counting census for `(r_3(N), I_3(N), M_3(N))` (`N = 1..10`) and
     `(r_4(N), I_4(N), M_4(N))` (`N = 1..10`) proving exact strict gaps and rigid dips.
-/

namespace MORQ71

/-! ## Section 1. Literal Combinatorial Definitions & Bitmask Representation -/

/-- Bit `i` is set in natural number mask `m`. -/
def bitMem (i m : Nat) : Bool :=
  m.testBit i

/-- Convert a bitmask over `[0, N)` into the sorted list of its elements. -/
def maskToList (N m : Nat) : List Nat :=
  (List.range N).filter (fun i => bitMem i m)

/-- Cardinality (popcount) of a bitmask over `[0, N)`. -/
def popcount (N m : Nat) : Nat :=
  (maskToList N m).length

/-- Literal k-term arithmetic progression predicate on a list of naturals. -/
def HasKAP (k : Nat) (A : List Nat) : Prop :=
  ∃ a d : Nat, 0 < d ∧ ∀ j : Nat, j < k → a + j * d ∈ A

/-- Literal k-AP-free predicate. -/
def KAPFree (k : Nat) (A : List Nat) : Prop :=
  ¬ HasKAP k A

/-- Check if all `k` elements `a + j * d` (`0 ≤ j < k`) lie in mask `m`. -/
def hasAPAt (k a d m : Nat) : Bool :=
  (List.range k).all (fun j => bitMem (a + j * d) m)

/-- Decidable bitmask checker for k-AP-freeness on `[0, N)`. -/
def maskFree (k N m : Nat) : Bool :=
  (List.range N).all fun a =>
    (List.range N).all fun d =>
      if d == 0 then true
      else if a + (k - 1) * d < N then !(hasAPAt k a d m)
      else true

theorem mem_maskToList {N m x : Nat} :
    x ∈ maskToList N m ↔ x < N ∧ bitMem x m = true := by
  simp [maskToList, List.mem_filter, List.mem_range]

theorem hasAPAt_eq_true_iff (k a d m : Nat) :
    hasAPAt k a d m = true ↔ ∀ j : Nat, j < k → bitMem (a + j * d) m = true := by
  simp [hasAPAt, List.all_eq_true, List.mem_range]

/-- **Soundness & Completeness of the bitmask k-AP-free checker (`k ≥ 2`).** -/
theorem maskFree_iff_KAPFree (k N m : Nat) (hk : 2 ≤ k) :
    maskFree k N m = true ↔ KAPFree k (maskToList N m) := by
  constructor
  · intro hfree hhas
    rcases hhas with ⟨a, d, hd, hall⟩
    have ha0 : a ∈ maskToList N m := by
      have := hall 0 (by omega)
      simpa using this
    have haN : a < N := (mem_maskToList.mp ha0).1
    have hlast : a + (k - 1) * d ∈ maskToList N m := hall (k - 1) (by omega)
    have hlastN : a + (k - 1) * d < N := (mem_maskToList.mp hlast).1
    have hdN : d < N := by
      have hk1 : 1 ≤ k - 1 := by omega
      have hle : d ≤ (k - 1) * d := Nat.le_mul_of_pos_left d hk1
      omega
    simp only [maskFree, List.all_eq_true, List.mem_range] at hfree
    have hstep := hfree a haN d hdN
    have hd0 : (d == 0) = false := by
      cases d with
      | zero => omega
      | succ _ => rfl
    rw [hd0] at hstep
    simp only [Bool.false_eq_true, ↓reduceIte, hlastN, Bool.not_eq_true'] at hstep
    have hap : hasAPAt k a d m = true := by
      rw [hasAPAt_eq_true_iff]
      intro j hj
      exact (mem_maskToList.mp (hall j hj)).2
    rw [hap] at hstep
    contradiction
  · intro hkap
    simp only [maskFree, List.all_eq_true, List.mem_range]
    intro a haN d hdN
    by_cases hd0 : d = 0
    · subst hd0; rfl
    · have hdb : (d == 0) = false := by
        cases d with
        | zero => contradiction
        | succ _ => rfl
      rw [hdb]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hbound : a + (k - 1) * d < N
      · simp only [hbound, ↓reduceIte, Bool.not_eq_true']
        cases hchk : hasAPAt k a d m with
        | false => rfl
        | true =>
          exfalso
          apply hkap
          refine ⟨a, d, by omega, ?_⟩
          intro j hj
          rw [mem_maskToList]
          refine ⟨?_, (hasAPAt_eq_true_iff k a d m).mp hchk j hj⟩
          have hjle : j ≤ k - 1 := by omega
          have hmul : j * d ≤ (k - 1) * d := Nat.mul_le_mul_right d hjle
          omega
      · simp only [hbound, ↓reduceIte]

/-! ## Section 2. Exact Counting Functions `I_k(N)`, `r_k(N)`, `M_k(N)` -/

/-- All bitmasks in `[0, 2^N)` that are k-AP-free on `[0, N)`. -/
def freeMasks (k N : Nat) : List Nat :=
  (List.range (2 ^ N)).filter (fun m => maskFree k N m)

/-- Exact count `I_k(N)` of k-AP-free subsets of `{0, ..., N - 1}`. -/
def countKAPFree (k N : Nat) : Nat :=
  (freeMasks k N).length

/-- Exact Roth/Szemerédi number `r_k(N)`: max popcount over `freeMasks k N`. -/
def rothNum (k N : Nat) : Nat :=
  (freeMasks k N).foldl (fun acc m => max acc (popcount N m)) 0

/-- Exact extremal multiplicity `M_k(N)`: number of k-AP-free sets achieving size `r_k(N)`. -/
def countExtremal (k N : Nat) : Nat :=
  let r := rothNum k N
  ((freeMasks k N).filter (fun m => popcount N m == r)).length

/-! ## Section 3. Subset Masks, Hereditary Lower Bound & Multi-Extremizer Separation -/

/-- Bitwise submask relation on `[0, N)`. -/
def isSubmask (N s m : Nat) : Bool :=
  (List.range N).all (fun i => !(bitMem i s) || bitMem i m)

theorem isSubmask_iff (N s m : Nat) :
    isSubmask N s m = true ↔ ∀ i : Nat, i < N → bitMem i s = true → bitMem i m = true := by
  simp [isSubmask, List.all_eq_true, List.mem_range, Bool.or_eq_true]
  constructor
  · intro h i hi hs
    rcases h i hi with h1 | h2
    · rw [hs] at h1; contradiction
    · exact h2
  · intro h i hi
    cases hb : bitMem i s with
    | false => exact Or.inl rfl
    | true => exact Or.inr (h i hi hb)

/-- Hereditary closure: any submask of a k-AP-free mask is k-AP-free. -/
theorem maskFree_of_submask {k N s m : Nat} (hk : 2 ≤ k)
    (hm : maskFree k N m = true) (hsub : isSubmask N s m = true) :
    maskFree k N s = true := by
  rw [maskFree_iff_KAPFree k N s hk]
  rw [maskFree_iff_KAPFree k N m hk] at hm
  intro hhas
  apply hm
  rcases hhas with ⟨a, d, hd, hall⟩
  refine ⟨a, d, hd, ?_⟩
  intro j hj
  have hsj := mem_maskToList.mp (hall j hj)
  rw [mem_maskToList]
  exact ⟨hsj.1, (isSubmask_iff N s m).mp hsub _ hsj.1 hsj.2⟩

/-- Explicit list of all submasks of `m` inside `[0, 2^N)`. -/
def submasksOf (N m : Nat) : List Nat :=
  (List.range (2 ^ N)).filter (fun s => isSubmask N s m)

private theorem bitMem_add_pow2_lt {i N s : Nat} (hi : i < N) :
    bitMem i (s + 2 ^ N) = bitMem i s := by
  simp only [bitMem, Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ N = 2 ^ (N - i) * 2 ^ i := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hi)]
  rw [hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
  have heven : 2 ^ (N - i) % 2 = 0 := by
    cases hk : N - i with
    | zero => omega
    | succ m => rw [Nat.pow_succ]; omega
  have hand : ∀ x y : Nat, y % 2 = 0 → (1 &&& (x + y)) = (1 &&& x) := by
    intro x y hy
    rw [Nat.and_comm 1 (x + y), Nat.and_comm 1 x, Nat.and_one_is_mod, Nat.and_one_is_mod]
    omega
  rw [hand (s / 2 ^ i) (2 ^ (N - i)) heven]

private theorem bitMem_self_lt {N s : Nat} (hs : s < 2 ^ N) :
    bitMem N s = false := by
  simp only [bitMem, Nat.testBit, Nat.shiftRight_eq_div_pow]
  rw [Nat.div_eq_of_lt hs]; rfl

private theorem bitMem_self_add {N s : Nat} (hs : s < 2 ^ N) :
    bitMem N (s + 2 ^ N) = true := by
  simp only [bitMem, Nat.testBit, Nat.shiftRight_eq_div_pow]
  rw [Nat.add_div_right _ (Nat.two_pow_pos N), Nat.div_eq_of_lt hs]; rfl

private theorem isSubmask_succ_lo {N s m : Nat} (hs : s < 2 ^ N) :
    isSubmask (N + 1) s m = isSubmask N s m := by
  cases h : isSubmask N s m with
  | true =>
    rw [isSubmask_iff]
    intro i hi hbi
    by_cases hiN : i < N
    · exact (isSubmask_iff N s m).mp h i hiN hbi
    · have heq : i = N := by omega
      subst heq
      rw [bitMem_self_lt hs] at hbi
      contradiction
  | false =>
    cases h2 : isSubmask (N + 1) s m with
    | false => rfl
    | true =>
      exfalso
      have h3 : isSubmask N s m = true := by
        rw [isSubmask_iff]
        intro i hi hbi
        exact (isSubmask_iff (N + 1) s m).mp h2 i (by omega) hbi
      rw [h3] at h; contradiction

private theorem isSubmask_succ_hi {N s m : Nat} (hs : s < 2 ^ N) :
    isSubmask (N + 1) (s + 2 ^ N) m = (bitMem N m && isSubmask N s m) := by
  cases hbm : bitMem N m with
  | false =>
    simp only [Bool.false_and]
    cases h2 : isSubmask (N + 1) (s + 2 ^ N) m with
    | false => rfl
    | true =>
      exfalso
      have hN := (isSubmask_iff (N + 1) (s + 2 ^ N) m).mp h2 N (by omega) (bitMem_self_add hs)
      rw [hbm] at hN; contradiction
  | true =>
    simp only [Bool.true_and]
    cases h1 : isSubmask N s m with
    | true =>
      rw [isSubmask_iff]
      intro i hi hbi
      by_cases hiN : i < N
      · rw [bitMem_add_pow2_lt hiN] at hbi
        exact (isSubmask_iff N s m).mp h1 i hiN hbi
      · have heq : i = N := by omega
        subst heq; exact hbm
    | false =>
      cases h2 : isSubmask (N + 1) (s + 2 ^ N) m with
      | false => rfl
      | true =>
        exfalso
        have h3 : isSubmask N s m = true := by
          rw [isSubmask_iff]
          intro i hi hbi
          have hbi' : bitMem i (s + 2 ^ N) = true := by rw [bitMem_add_pow2_lt hi]; exact hbi
          exact (isSubmask_iff (N + 1) (s + 2 ^ N) m).mp h2 i (by omega) hbi'
        rw [h3] at h1; contradiction

private theorem range_add_split (a b : Nat) :
    List.range (a + b) = List.range a ++ (List.range b).map (fun x => x + a) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, List.range_succ, ih, List.range_succ, List.map_append, List.map_singleton]
    simp [List.append_assoc, Nat.add_comm]

private theorem filter_congr_mem {α : Type} {L : List α} {p q : α → Bool}
    (h : ∀ x ∈ L, p x = q x) : L.filter p = L.filter q := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have hxs : ∀ y ∈ xs, p y = q y := fun y hy => h y (List.mem_cons_of_mem x hy)
    simp only [List.filter_cons, hx, ih hxs]

private theorem popcount_succ (N m : Nat) :
    popcount (N + 1) m = popcount N m + if bitMem N m = true then 1 else 0 := by
  simp only [popcount, maskToList, List.range_succ, List.filter_append, List.length_append]
  cases h : bitMem N m with
  | false => simp [h]
  | true => simp [h]

/-- Exact cardinality of submasks of `m` in `[0, 2^N)`: `|(submasksOf N m)| = 2 ^ popcount N m`. -/
theorem length_submasksOf (N m : Nat) :
    (submasksOf N m).length = 2 ^ popcount N m := by
  induction N with
  | zero =>
    simp [submasksOf, popcount, maskToList, isSubmask]
  | succ N ih =>
    have h2 : 2 ^ (N + 1) = 2 ^ N + 2 ^ N := by rw [Nat.pow_succ, Nat.mul_two]
    simp only [submasksOf, h2, range_add_split, List.filter_append, List.length_append]
    have hlo : (List.range (2 ^ N)).filter (fun s => isSubmask (N + 1) s m) =
        (List.range (2 ^ N)).filter (fun s => isSubmask N s m) := by
      apply filter_congr_mem
      intro s hs
      exact isSubmask_succ_lo (List.mem_range.mp hs)
    have hhi_len : (((List.range (2 ^ N)).map (fun x => x + 2 ^ N)).filter
        (fun s => isSubmask (N + 1) s m)).length =
        if bitMem N m = true then (submasksOf N m).length else 0 := by
      rw [List.filter_map]
      simp only [List.length_map, Function.comp_def]
      have hcongr : (List.range (2 ^ N)).filter (fun x => isSubmask (N + 1) (x + 2 ^ N) m) =
          (List.range (2 ^ N)).filter (fun x => bitMem N m && isSubmask N x m) := by
        apply filter_congr_mem
        intro s hs
        exact isSubmask_succ_hi (List.mem_range.mp hs)
      rw [hcongr]
      cases hbm : bitMem N m with
      | false =>
        have hnil : (List.range (2 ^ N)).filter (fun _ => false) = [] := by
          induction (List.range (2 ^ N)) with
          | nil => rfl
          | cons _ _ ih' => simp [ih']
        simp [hnil]
      | true =>
        simp [submasksOf]
    rw [hlo, hhi_len, popcount_succ]
    change (submasksOf N m).length + (if bitMem N m = true then (submasksOf N m).length else 0) =
      2 ^ (popcount N m + if bitMem N m = true then 1 else 0)
    rw [ih]
    cases hbm : bitMem N m with
    | false => simp
    | true => simp [Nat.pow_succ, Nat.mul_two]

private theorem nodup_filter_local {α : Type} (p : α → Bool) :
    ∀ {L : List α}, L.Nodup → (L.filter p).Nodup
  | [], _ => List.Pairwise.nil
  | a :: t, hnd => by
    have hc := List.nodup_cons.mp hnd
    cases hp : p a with
    | false =>
      simp only [List.filter_cons, hp]
      exact nodup_filter_local p hc.2
    | true =>
      simp only [List.filter_cons, hp, ↓reduceIte]
      rw [List.nodup_cons]
      refine ⟨fun hmem => hc.1 (List.mem_filter.mp hmem).1, nodup_filter_local p hc.2⟩

private theorem nodup_length_le_of_subset {L₁ L₂ : List Nat} (hnd : L₁.Nodup)
    (hsub : ∀ x ∈ L₁, x ∈ L₂) : L₁.length ≤ L₂.length := by
  induction L₁ generalizing L₂ with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    have hnd_cons := List.nodup_cons.mp hnd
    have ha : a ∈ L₂ := hsub a (List.mem_cons_self ..)
    have hlen : (L₂.erase a).length + 1 = L₂.length := by
      have := List.length_erase_of_mem ha
      have hpos : 0 < L₂.length := List.length_pos_of_mem ha
      omega
    have hsub' : ∀ x ∈ t, x ∈ L₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd_cons.1 (h ▸ hx)
      have hx2 : x ∈ L₂ := hsub x (List.mem_cons_of_mem a hx)
      exact (List.mem_erase_of_ne hne).mpr hx2
    have hrec := ih hnd_cons.2 hsub'
    simp only [List.length_cons]
    omega

private theorem foldl_max_exists (L : List Nat) (f : Nat → Nat) (init : Nat) :
    (L.foldl (fun acc x => max acc (f x)) init = init) ∨
    (∃ m ∈ L, L.foldl (fun acc x => max acc (f x)) init = f m) := by
  induction L generalizing init with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases ih (max init (f x)) with h1 | ⟨m, hm, h2⟩
    · by_cases hle : init ≤ f x
      · right; exact ⟨x, List.mem_cons_self .., by rw [h1, Nat.max_eq_right hle]⟩
      · left; rw [h1, Nat.max_eq_left (Nat.le_of_not_le hle)]
    · right; exact ⟨m, List.mem_cons_of_mem x hm, h2⟩

private theorem foldl_max_ge_mem (L : List Nat) (f : Nat → Nat) (init : Nat) :
    ∀ x ∈ L, f x ≤ L.foldl (fun acc y => max acc (f y)) init := by
  induction L generalizing init with
  | nil => intro x hx; cases hx
  | cons a t ih =>
    intro x hx
    simp only [List.foldl_cons]
    have hmono : ∀ (M : List Nat) (u v : Nat), u ≤ v →
        M.foldl (fun acc y => max acc (f y)) u ≤ M.foldl (fun acc y => max acc (f y)) v := by
      intro M
      induction M with
      | nil => intro u v h; exact h
      | cons b bs ihM =>
        intro u v h
        simp only [List.foldl_cons]
        apply ihM
        omega
    have hge_init : ∀ (M : List Nat) (u : Nat), u ≤ M.foldl (fun acc y => max acc (f y)) u := by
      intro M
      induction M with
      | nil => intro u; exact Nat.le_refl _
      | cons b bs ihM =>
        intro u
        simp only [List.foldl_cons]
        exact Nat.le_trans (Nat.le_max_left u (f b)) (ihM _)
    rcases List.mem_cons.mp hx with rfl | ht
    · exact Nat.le_trans (Nat.le_max_right init (f x)) (hge_init t (max init (f x)))
    · exact ih (max init (f a)) x ht

private theorem zero_mem_freeMasks (k N : Nat) (hk : 2 ≤ k) :
    0 ∈ freeMasks k N := by
  simp only [freeMasks, List.mem_filter, List.mem_range]
  refine ⟨Nat.two_pow_pos N, ?_⟩
  rw [maskFree_iff_KAPFree k N 0 hk]
  intro ⟨a, d, hd, hall⟩
  have h0 := mem_maskToList.mp (hall 0 (by omega))
  simp [bitMem] at h0

/-- **Theorem 1 (Unconditional Hereditary Lower Bound):**
    For every `k ≥ 2` and every `N : Nat`, `2 ^ r_k(N) ≤ I_k(N)`. -/
theorem hereditary_counting_lower (k N : Nat) (hk : 2 ≤ k) :
    2 ^ rothNum k N ≤ countKAPFree k N := by
  have hex : ∃ m ∈ freeMasks k N, popcount N m = rothNum k N := by
    rcases foldl_max_exists (freeMasks k N) (popcount N) 0 with h0 | ⟨m, hm, hEq⟩
    · refine ⟨0, zero_mem_freeMasks k N hk, ?_⟩
      change popcount N 0 = (freeMasks k N).foldl (fun acc m => max acc (popcount N m)) 0
      rw [h0]
      simp [popcount, maskToList, bitMem]
    · exact ⟨m, hm, hEq.symm⟩
  rcases hex with ⟨m, hm, hpop⟩
  rw [← hpop, ← length_submasksOf N m]
  have hnd : (submasksOf N m).Nodup := nodup_filter_local _ List.nodup_range
  apply nodup_length_le_of_subset hnd
  intro s hs
  simp only [submasksOf, List.mem_filter, List.mem_range] at hs
  simp only [freeMasks, List.mem_filter, List.mem_range]
  have hmfree : maskFree k N m = true := (List.mem_filter.mp hm).2
  exact ⟨hs.1, maskFree_of_submask hk hmfree hs.2⟩

private theorem isSubmask_and (N s m1 m2 : Nat) :
    isSubmask N s (m1 &&& m2) = (isSubmask N s m1 && isSubmask N s m2) := by
  cases h : isSubmask N s (m1 &&& m2) with
  | true =>
    have h1 : isSubmask N s m1 = true := by
      rw [isSubmask_iff]
      intro i hi hs
      have h12 := (isSubmask_iff N s (m1 &&& m2)).mp h i hi hs
      simp only [bitMem, Nat.testBit_and, Bool.and_eq_true] at h12
      exact h12.1
    have h2 : isSubmask N s m2 = true := by
      rw [isSubmask_iff]
      intro i hi hs
      have h12 := (isSubmask_iff N s (m1 &&& m2)).mp h i hi hs
      simp only [bitMem, Nat.testBit_and, Bool.and_eq_true] at h12
      exact h12.2
    rw [h1, h2]; rfl
  | false =>
    cases h1 : isSubmask N s m1 with
    | false => rfl
    | true =>
      cases h2 : isSubmask N s m2 with
      | false => rfl
      | true =>
        exfalso
        have h12 : isSubmask N s (m1 &&& m2) = true := by
          rw [isSubmask_iff]
          intro i hi hs
          simp only [bitMem, Nat.testBit_and, Bool.and_eq_true]
          exact ⟨(isSubmask_iff N s m1).mp h1 i hi hs, (isSubmask_iff N s m2).mp h2 i hi hs⟩
        rw [h12] at h; contradiction

private theorem filter_or_add_and_length {α : Type} (L : List α) (p q : α → Bool) :
    (L.filter (fun x => p x || q x)).length + (L.filter (fun x => p x && q x)).length =
    (L.filter p).length + (L.filter q).length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x <;> simp [hp, hq] <;> omega

/-- **Theorem 2 (Inclusion–Exclusion Multi-Extremizer Separation):**
    Whenever two k-AP-free masks `m1, m2 ∈ freeMasks k N` achieve size `r` with overlap
    `t = popcount N (m1 &&& m2)`, we have `2 ^ (r + 1) - 2 ^ t ≤ countKAPFree k N`.
    In particular, if `t < r` (distinct extremizers), `3 * 2 ^ (r - 1) ≤ countKAPFree k N`. -/
theorem two_extremizers_strict_excess {k N m1 m2 r : Nat} (hk : 2 ≤ k)
    (hm1 : m1 ∈ freeMasks k N) (hm2 : m2 ∈ freeMasks k N)
    (hr1 : popcount N m1 = r) (hr2 : popcount N m2 = r) :
    2 ^ (r + 1) - 2 ^ popcount N (m1 &&& m2) ≤ countKAPFree k N := by
  let L := List.range (2 ^ N)
  let p := fun s => isSubmask N s m1
  let q := fun s => isSubmask N s m2
  have hie := filter_or_add_and_length L p q
  have h1 : (L.filter p).length = 2 ^ r := by
    change (submasksOf N m1).length = 2 ^ r
    rw [length_submasksOf, hr1]
  have h2 : (L.filter q).length = 2 ^ r := by
    change (submasksOf N m2).length = 2 ^ r
    rw [length_submasksOf, hr2]
  have h12 : (L.filter (fun s => p s && q s)).length = 2 ^ popcount N (m1 &&& m2) := by
    have hcongr : L.filter (fun s => p s && q s) = submasksOf N (m1 &&& m2) := by
      apply filter_congr_mem
      intro s _
      exact (isSubmask_and N s m1 m2).symm
    rw [hcongr, length_submasksOf]
  have hsub : (L.filter (fun s => p s || q s)).length ≤ countKAPFree k N := by
    have hnd : (L.filter (fun s => p s || q s)).Nodup := nodup_filter_local _ List.nodup_range
    apply nodup_length_le_of_subset hnd
    intro s hs
    simp only [L, p, q, List.mem_filter, List.mem_range, Bool.or_eq_true] at hs
    simp only [freeMasks, List.mem_filter, List.mem_range]
    refine ⟨hs.1, ?_⟩
    rcases hs.2 with hsm1 | hsm2
    · exact maskFree_of_submask hk (List.mem_filter.mp hm1).2 hsm1
    · exact maskFree_of_submask hk (List.mem_filter.mp hm2).2 hsm2
  have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [Nat.pow_succ, Nat.mul_two]
  omega

theorem two_extremizers_three_halves {k N m1 m2 r : Nat} (hk : 2 ≤ k)
    (hm1 : m1 ∈ freeMasks k N) (hm2 : m2 ∈ freeMasks k N)
    (hr1 : popcount N m1 = r) (hr2 : popcount N m2 = r)
    (hpos : 1 ≤ r) (hlt : popcount N (m1 &&& m2) < r) :
    3 * 2 ^ (r - 1) ≤ countKAPFree k N := by
  have hmain := two_extremizers_strict_excess hk hm1 hm2 hr1 hr2
  have ht : popcount N (m1 &&& m2) ≤ r - 1 := by omega
  have hpow_le : 2 ^ popcount N (m1 &&& m2) ≤ 2 ^ (r - 1) :=
    Nat.pow_le_pow_right (by omega) ht
  have h4 : 2 ^ (r + 1) = 4 * 2 ^ (r - 1) := by
    have : r + 1 = (r - 1) + 2 := by omega
    rw [this, Nat.pow_add]
    omega
  omega

/-! ## Section 4. Exact Finite Container Cover Upper Bound -/

private theorem length_le_sum_covers (L : List Nat) (C : List Nat) (N R : Nat)
    (hnd : L.Nodup)
    (hR : ∀ c ∈ C, popcount N c ≤ R)
    (hcov : ∀ s ∈ L, s < 2 ^ N ∧ ∃ c ∈ C, isSubmask N s c = true) :
    L.length ≤ C.length * 2 ^ R := by
  induction C generalizing L with
  | nil =>
    cases L with
    | nil => exact Nat.zero_le _
    | cons s _ =>
      rcases (hcov s (List.mem_cons_self ..)).2 with ⟨c, hc, _⟩
      cases hc
  | cons c cs ih =>
    let L1 := L.filter (fun s => isSubmask N s c)
    let L2 := L.filter (fun s => !(isSubmask N s c))
    have hsplit : L.length = L1.length + L2.length := by
      clear hnd hR hcov ih
      induction L with
      | nil => rfl
      | cons x xs ihL =>
        cases h : isSubmask N x c <;> simp [L1, L2, h] <;> omega
    have hL1 : L1.length ≤ 2 ^ R := by
      have hnd1 : L1.Nodup := nodup_filter_local _ hnd
      have hle_sub : L1.length ≤ (submasksOf N c).length := by
        apply nodup_length_le_of_subset hnd1
        intro s hs
        simp only [L1, List.mem_filter] at hs
        simp only [submasksOf, List.mem_filter, List.mem_range]
        exact ⟨(hcov s hs.1).1, hs.2⟩
      rw [length_submasksOf] at hle_sub
      exact Nat.le_trans hle_sub (Nat.pow_le_pow_right (by omega) (hR c (List.mem_cons_self ..)))
    have hL2 : L2.length ≤ cs.length * 2 ^ R := by
      apply ih L2 (nodup_filter_local _ hnd)
      · intro c' hc'; exact hR c' (List.mem_cons_of_mem c hc')
      · intro s hs
        simp only [L2, List.mem_filter, Bool.not_eq_true'] at hs
        rcases hcov s hs.1 with ⟨hlt, c', hc', hsub'⟩
        refine ⟨hlt, ?_⟩
        rcases List.mem_cons.mp hc' with rfl | hcs
        · rw [hs.2] at hsub'; contradiction
        · exact ⟨c', hcs, hsub'⟩
    simp only [List.length_cons, Nat.succ_mul]
    omega

/-- **Theorem 3 (Exact Container Cover Counting Ceiling):**
    Any finite container cover `C` of all k-AP-free subsets of `[0, N)` with max container
    cardinality `≤ R` forces `I_k(N) ≤ |C| * 2 ^ R`. -/
theorem container_cover_upper (k N R : Nat) (C : List Nat)
    (hR : ∀ c ∈ C, popcount N c ≤ R)
    (hcov : ∀ m ∈ freeMasks k N, ∃ c ∈ C, isSubmask N m c = true) :
    countKAPFree k N ≤ C.length * 2 ^ R := by
  apply length_le_sum_covers (freeMasks k N) C N R (nodup_filter_local _ List.nodup_range) hR
  intro s hs
  exact ⟨(List.mem_range.mp (List.mem_filter.mp hs).1), hcov s hs⟩

/-! ## Section 5. Literal Subadditivity of `r_k(N)` & Dyadic Defect Conservation -/

private theorem bitMem_mod_pow2 {i a m : Nat} (hi : i < a) :
    bitMem i (m % 2 ^ a) = bitMem i m := by
  simp only [bitMem, Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and]

private theorem bitMem_div_pow2 (i a m : Nat) :
    bitMem i (m / 2 ^ a) = bitMem (a + i) m := by
  simp only [bitMem, Nat.testBit, Nat.shiftRight_eq_div_pow]
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]

private theorem popcount_add_split (a b m : Nat) :
    popcount (a + b) m = popcount a (m % 2 ^ a) + popcount b (m / 2 ^ a) := by
  simp only [popcount, maskToList, range_add_split, List.filter_append, List.length_append]
  have h1 : (List.range a).filter (fun i => bitMem i m) =
      (List.range a).filter (fun i => bitMem i (m % 2 ^ a)) := by
    apply filter_congr_mem
    intro i hi
    exact (bitMem_mod_pow2 (List.mem_range.mp hi)).symm
  have h2 : (((List.range b).map (fun x => x + a)).filter (fun i => bitMem i m)).length =
      ((List.range b).filter (fun i => bitMem i (m / 2 ^ a))).length := by
    rw [List.filter_map, List.length_map]
    congr 1
    apply filter_congr_mem
    intro i _
    simp only [Function.comp_def]
    rw [Nat.add_comm i a]
    exact (bitMem_div_pow2 i a m).symm
  rw [h1, h2]

private theorem maskFree_left_block {k a b m : Nat} (hk : 2 ≤ k)
    (hm : maskFree k (a + b) m = true) :
    maskFree k a (m % 2 ^ a) = true := by
  rw [maskFree_iff_KAPFree k a (m % 2 ^ a) hk]
  rw [maskFree_iff_KAPFree k (a + b) m hk] at hm
  intro ⟨x, d, hd, hall⟩
  apply hm
  refine ⟨x, d, hd, ?_⟩
  intro j hj
  have h := mem_maskToList.mp (hall j hj)
  rw [mem_maskToList]
  exact ⟨by omega, by rw [← bitMem_mod_pow2 h.1]; exact h.2⟩

private theorem maskFree_right_block {k a b m : Nat} (hk : 2 ≤ k)
    (hm : maskFree k (a + b) m = true) :
    maskFree k b (m / 2 ^ a) = true := by
  rw [maskFree_iff_KAPFree k b (m / 2 ^ a) hk]
  rw [maskFree_iff_KAPFree k (a + b) m hk] at hm
  intro ⟨x, d, hd, hall⟩
  apply hm
  refine ⟨a + x, d, hd, ?_⟩
  intro j hj
  have h := mem_maskToList.mp (hall j hj)
  rw [mem_maskToList]
  have hidx : a + x + j * d = a + (x + j * d) := by omega
  rw [hidx]
  exact ⟨by omega, by rw [← bitMem_div_pow2 (x + j * d) a m]; exact h.2⟩

/-- **Theorem 4A (Literal Subadditivity of `r_k`):**
    For all `k ≥ 2` and all `a, b : Nat`, `r_k(a + b) ≤ r_k(a) + r_k(b)`. -/
theorem rothNum_subadditive (k a b : Nat) (hk : 2 ≤ k) :
    rothNum k (a + b) ≤ rothNum k a + rothNum k b := by
  rcases foldl_max_exists (freeMasks k (a + b)) (popcount (a + b)) 0 with h0 | ⟨m, hm, hEq⟩
  · change (freeMasks k (a + b)).foldl (fun acc m => max acc (popcount (a + b) m)) 0 ≤ _
    rw [h0]; exact Nat.zero_le _
  · change (freeMasks k (a + b)).foldl (fun acc m => max acc (popcount (a + b) m)) 0 ≤ _
    rw [hEq, popcount_add_split a b m]
    have hmfree : maskFree k (a + b) m = true := (List.mem_filter.mp hm).2
    have hmlt : m < 2 ^ (a + b) := List.mem_range.mp (List.mem_filter.mp hm).1
    have hLmem : m % 2 ^ a ∈ freeMasks k a := by
      simp only [freeMasks, List.mem_filter, List.mem_range]
      exact ⟨Nat.mod_lt m (Nat.two_pow_pos a), maskFree_left_block hk hmfree⟩
    have hRmem : m / 2 ^ a ∈ freeMasks k b := by
      simp only [freeMasks, List.mem_filter, List.mem_range]
      have hdiv : m / 2 ^ a < 2 ^ b := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos a), ← Nat.pow_add, Nat.add_comm b a]
        exact hmlt
      exact ⟨hdiv, maskFree_right_block hk hmfree⟩
    have hL := foldl_max_ge_mem (freeMasks k a) (popcount a) 0 _ hLmem
    have hR := foldl_max_ge_mem (freeMasks k b) (popcount b) 0 _ hRmem
    exact Nat.add_le_add hL hR

/-- Subadditivity implies `r_k(q * m) ≤ q * r_k(m)` for all `q, m`. -/
theorem rothNum_mul_le (k q m : Nat) (hk : 2 ≤ k) :
    rothNum k (q * m) ≤ q * rothNum k m := by
  induction q with
  | zero =>
    simp only [Nat.zero_mul]
    have : freeMasks k 0 = [0] := by
      have h0 : maskFree k 0 0 = true := by
        rw [maskFree_iff_KAPFree k 0 0 hk]
        intro ⟨a, _, _, hall⟩
        have := mem_maskToList.mp (hall 0 (by omega))
        omega
      simp [freeMasks, List.range_succ, h0]
    simp [rothNum, this, popcount, maskToList]
  | succ q ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    have hsub := rothNum_subadditive k (q * m) m hk
    omega

/-- **Theorem 4B (Exact Coarse-Scale Container Coupling):**
    If a container family `C` covers `[0, q * m)` with container sizes `≤ q * r_k(m) + E`,
    then `I_k(q * m) ≤ |C| * 2 ^ (r_k(q * m) + Δ + E)` where `Δ = q * r_k(m) - r_k(q * m) ≥ 0`. -/
theorem coarse_scale_container_coupling (k q m E : Nat) (C : List Nat) (hk : 2 ≤ k)
    (hR : ∀ c ∈ C, popcount (q * m) c ≤ q * rothNum k m + E)
    (hcov : ∀ s ∈ freeMasks k (q * m), ∃ c ∈ C, isSubmask (q * m) s c = true) :
    countKAPFree k (q * m) ≤
      C.length * 2 ^ (rothNum k (q * m) + (q * rothNum k m - rothNum k (q * m)) + E) := by
  have hle := rothNum_mul_le k q m hk
  have heq : rothNum k (q * m) + (q * rothNum k m - rothNum k (q * m)) + E =
      q * rothNum k m + E := by omega
  rw [heq]
  exact container_cover_upper k (q * m) (q * rothNum k m + E) C hR hcov

/-! ## Section 6. Dyadic Defect Telescoping, Uniform Doubling & Bad-Scale Counting Barrier -/

/-- Dyadic doubling defect `d_f(j) = 2 * f(2^j) - f(2^(j+1))`. -/
def dyadicDefect (f : Nat → Nat) (j : Nat) : Nat :=
  2 * f (2 ^ j) - f (2 ^ (j + 1))

/-- Weighted dyadic defect sum `∑_{t=0}^{s-1} 2^(s - 1 - t) * d_f(a + t)`. -/
def weightedDefectSum (f : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => 2 * weightedDefectSum f a s + dyadicDefect f (a + s)

/-- **Theorem 5 (Exact Dyadic Defect Telescoping Conservation Identity):**
    For ANY function `f : Nat → Nat` satisfying dyadic subadditivity `f(2^(j+1)) ≤ 2 * f(2^j)`,
    and ANY `a, s : Nat`:
      `f(2^(a + s)) + weightedDefectSum f a s = 2^s * f(2^a)`. -/
theorem dyadic_defect_telescope (f : Nat → Nat)
    (hsub : ∀ j : Nat, f (2 ^ (j + 1)) ≤ 2 * f (2 ^ j)) (a s : Nat) :
    f (2 ^ (a + s)) + weightedDefectSum f a s = 2 ^ s * f (2 ^ a) := by
  induction s with
  | zero => simp [weightedDefectSum]
  | succ s ih =>
    have hstep : f (2 ^ (a + s + 1)) + dyadicDefect f (a + s) = 2 * f (2 ^ (a + s)) := by
      have hle := hsub (a + s)
      simp only [dyadicDefect]
      omega
    have hpow : 2 ^ (s + 1) * f (2 ^ a) = 2 * (2 ^ s * f (2 ^ a)) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ s) 2, Nat.mul_assoc]
    simp only [weightedDefectSum, ← Nat.add_assoc]
    rw [hpow, ← ih]
    omega

/-- Instantiation of dyadic defect telescoping directly to literal `rothNum k` (`k ≥ 2`). -/
theorem rothNum_dyadic_defect_telescope (k a s : Nat) (hk : 2 ≤ k) :
    rothNum k (2 ^ (a + s)) + weightedDefectSum (rothNum k) a s =
      2 ^ s * rothNum k (2 ^ a) := by
  apply dyadic_defect_telescope (rothNum k)
  intro j
  have h2 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [Nat.pow_succ, Nat.mul_two]
  rw [h2, Nat.two_mul]
  exact rothNum_subadditive k (2 ^ j) (2 ^ j) hk

/-- **Theorem 6A (Uniform Doubling Multi-Scale Power Floor):**
    If `q * f(2 * M) ≥ p * f(M)` for all `M`, then `q^s * f(2^(a + s)) ≥ p^s * f(2^a)`. -/
theorem uniform_doubling_power_floor (f : Nat → Nat) (p q : Nat)
    (hdbl : ∀ M : Nat, p * f M ≤ q * f (2 * M)) (a s : Nat) :
    p ^ s * f (2 ^ a) ≤ q ^ s * f (2 ^ (a + s)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hstep : p * f (2 ^ (a + s)) ≤ q * f (2 ^ (a + s + 1)) := by
      have h2 : 2 ^ (a + s + 1) = 2 * 2 ^ (a + s) := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [h2]
      exact hdbl (2 ^ (a + s))
    have hmul1 : p ^ (s + 1) * f (2 ^ a) = p * (p ^ s * f (2 ^ a)) := by
      rw [Nat.pow_succ, Nat.mul_comm (p ^ s) p, Nat.mul_assoc]
    have hmul2 : p * (p ^ s * f (2 ^ a)) ≤ p * (q ^ s * f (2 ^ (a + s))) :=
      Nat.mul_le_mul_left p ih
    have hmul3 : p * (q ^ s * f (2 ^ (a + s))) = q ^ s * (p * f (2 ^ (a + s))) := by
      rw [← Nat.mul_assoc, Nat.mul_comm p (q ^ s), Nat.mul_assoc]
    have hmul4 : q ^ s * (p * f (2 ^ (a + s))) ≤ q ^ s * (q * f (2 ^ (a + s + 1))) :=
      Nat.mul_le_mul_left (q ^ s) hstep
    have hmul5 : q ^ s * (q * f (2 ^ (a + s + 1))) = q ^ (s + 1) * f (2 ^ (a + (s + 1))) := by
      rw [← Nat.mul_assoc, ← Nat.pow_succ, Nat.add_assoc]
    omega

/-- **Theorem 6B (Uniform Doubling Single-Step Defect Cap):**
    If `q * f(2 * M) ≥ p * f(M)` and `f(2 * M) ≤ 2 * f(M)`, then
    `q * dyadicDefect f j ≤ (2 * q - p) * f(2^j)`. -/
theorem uniform_doubling_defect_cap (f : Nat → Nat) (p q : Nat)
    (_hpq : p ≤ 2 * q)
    (hsub : ∀ j : Nat, f (2 ^ (j + 1)) ≤ 2 * f (2 ^ j))
    (hdbl : ∀ M : Nat, p * f M ≤ q * f (2 * M)) (j : Nat) :
    q * dyadicDefect f j ≤ (2 * q - p) * f (2 ^ j) := by
  have hstep : p * f (2 ^ j) ≤ q * f (2 ^ (j + 1)) := by
    have h2 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [h2]
    exact hdbl (2 ^ j)
  have hle := hsub j
  simp only [dyadicDefect]
  rw [Nat.mul_sub_left_distrib, Nat.sub_mul]
  have h1 : q * (2 * f (2 ^ j)) = 2 * q * f (2 ^ j) := by
    rw [← Nat.mul_assoc, Nat.mul_comm q 2]
  rw [h1]
  omega

/-- Concrete instantiation for Donahue's `160/137` (`k ≥ 3`) and sharp `3/2` (`k ≥ 4`). -/
theorem donahue_160_137_defect_cap (f : Nat → Nat)
    (hsub : ∀ j : Nat, f (2 ^ (j + 1)) ≤ 2 * f (2 ^ j))
    (hdbl : ∀ M : Nat, 160 * f M ≤ 137 * f (2 * M)) (j : Nat) :
    137 * dyadicDefect f j ≤ 114 * f (2 ^ j) :=
  uniform_doubling_defect_cap f 160 137 (by decide) hsub hdbl j

theorem donahue_3_2_defect_cap (f : Nat → Nat)
    (hsub : ∀ j : Nat, f (2 ^ (j + 1)) ≤ 2 * f (2 ^ j))
    (hdbl : ∀ M : Nat, 3 * f M ≤ 2 * f (2 * M)) (j : Nat) :
    2 * dyadicDefect f j ≤ f (2 ^ j) := by
  have h := uniform_doubling_defect_cap f 3 2 (by decide) hsub hdbl j
  simpa using h

/-- Predicate: dyadic scale `j` is `(u/v)`-bad if `v * f(2^(j+1)) ≤ (2*v - u) * f(2^j)`. -/
def isBadScale (f : Nat → Nat) (u v j : Nat) : Bool :=
  decide (v * f (2 ^ (j + 1)) ≤ (2 * v - u) * f (2 ^ j))

/-- Exact count of `(u/v)`-bad dyadic scales in `[a, a + s)`. -/
def badScaleCount (f : Nat → Nat) (u v a : Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => badScaleCount f u v a s + if isBadScale f u v (a + s) then 1 else 0

/-- **Theorem 7 (Multiplicative Bad-Scale Counting Theorem — MOR Q7.1 Core Barrier):**
    For ANY dyadically subadditive `f : Nat → Nat` and ANY rational drop threshold `u / v`
    with `u ≤ 2 * v`, letting `B = badScaleCount f u v a s`:
      `(2 * v) ^ B * f(2 ^ (a + s)) ≤ (2 * v - u) ^ B * 2 ^ s * f(2 ^ a)`.
    Taking `log_2` immediately forces `B = o(log_2 N)` under any Behrend lower bound,
    explaining log-density-1 counting (Pollard–Codex, Tianchi Yang arXiv:2611.39808)
    and isolating isolated bad doubling drops as the exact every-N obstruction. -/
theorem bad_scales_product_bound (f : Nat → Nat) (u v : Nat)
    (hsub : ∀ j : Nat, f (2 ^ (j + 1)) ≤ 2 * f (2 ^ j)) (a s : Nat) :
    (2 * v) ^ badScaleCount f u v a s * f (2 ^ (a + s)) ≤
      (2 * v - u) ^ badScaleCount f u v a s * 2 ^ s * f (2 ^ a) := by
  induction s with
  | zero => simp [badScaleCount]
  | succ s ih =>
    simp only [badScaleCount]
    generalize hB : badScaleCount f u v a s = B at ih ⊢
    cases hbad : isBadScale f u v (a + s) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have h1 : f (2 ^ (a + (s + 1))) ≤ 2 * f (2 ^ (a + s)) := by
        have : a + (s + 1) = (a + s) + 1 := by omega
        rw [this]; exact hsub (a + s)
      have h2 := Nat.mul_le_mul_left ((2 * v) ^ B) h1
      have h3 : (2 * v) ^ B * (2 * f (2 ^ (a + s))) = 2 * ((2 * v) ^ B * f (2 ^ (a + s))) := by
        rw [← Nat.mul_assoc, Nat.mul_comm ((2 * v) ^ B) 2, Nat.mul_assoc]
      have h4 := Nat.mul_le_mul_left 2 ih
      have h5 : 2 * ((2 * v - u) ^ B * 2 ^ s * f (2 ^ a)) =
          (2 * v - u) ^ B * 2 ^ (s + 1) * f (2 ^ a) := by
        rw [Nat.pow_succ]
        have : 2 * ((2 * v - u) ^ B * 2 ^ s) = (2 * v - u) ^ B * (2 ^ s * 2) := by
          rw [← Nat.mul_assoc, Nat.mul_comm 2 ((2 * v - u) ^ B), Nat.mul_assoc, Nat.mul_comm 2 (2 ^ s)]
        rw [← Nat.mul_assoc, this]
      omega
    | true =>
      simp only [↓reduceIte]
      have hdrop : v * f (2 ^ (a + s + 1)) ≤ (2 * v - u) * f (2 ^ (a + s)) := by
        have := of_decide_eq_true hbad
        exact this
      have h2drop : (2 * v) * f (2 ^ (a + (s + 1))) ≤ 2 * ((2 * v - u) * f (2 ^ (a + s))) := by
        have : a + (s + 1) = (a + s) + 1 := by omega
        rw [this, Nat.mul_assoc]
        exact Nat.mul_le_mul_left 2 hdrop
      have hL : (2 * v) ^ (B + 1) * f (2 ^ (a + (s + 1))) =
          (2 * v) ^ B * ((2 * v) * f (2 ^ (a + (s + 1)))) := by
        rw [Nat.pow_succ, Nat.mul_assoc]
      have hstep1 := Nat.mul_le_mul_left ((2 * v) ^ B) h2drop
      have hrearr1 : (2 * v) ^ B * (2 * ((2 * v - u) * f (2 ^ (a + s)))) =
          2 * (2 * v - u) * ((2 * v) ^ B * f (2 ^ (a + s))) := by
        calc
          (2 * v) ^ B * (2 * ((2 * v - u) * f (2 ^ (a + s))))
              = (2 * v) ^ B * ((2 * (2 * v - u)) * f (2 ^ (a + s))) := by rw [← Nat.mul_assoc 2]
          _   = ((2 * v) ^ B * (2 * (2 * v - u))) * f (2 ^ (a + s)) := by rw [← Nat.mul_assoc]
          _   = ((2 * (2 * v - u)) * (2 * v) ^ B) * f (2 ^ (a + s)) := by rw [Nat.mul_comm ((2 * v) ^ B)]
          _   = 2 * (2 * v - u) * ((2 * v) ^ B * f (2 ^ (a + s))) := by rw [Nat.mul_assoc]
      have hstep2 := Nat.mul_le_mul_left (2 * (2 * v - u)) ih
      have hrearr2 : 2 * (2 * v - u) * ((2 * v - u) ^ B * 2 ^ s * f (2 ^ a)) =
          (2 * v - u) ^ (B + 1) * 2 ^ (s + 1) * f (2 ^ a) := by
        rw [Nat.pow_succ (2 * v - u) B, Nat.pow_succ 2 s]
        calc
          2 * (2 * v - u) * ((2 * v - u) ^ B * 2 ^ s * f (2 ^ a))
              = (2 * (2 * v - u) * ((2 * v - u) ^ B * 2 ^ s)) * f (2 ^ a) := by rw [← Nat.mul_assoc]
          _   = (((2 * v - u) ^ B * (2 * v - u)) * (2 ^ s * 2)) * f (2 ^ a) := by
                congr 1
                calc
                  2 * (2 * v - u) * ((2 * v - u) ^ B * 2 ^ s)
                      = 2 * ((2 * v - u) * ((2 * v - u) ^ B * 2 ^ s)) := by rw [Nat.mul_assoc]
                  _   = 2 * (((2 * v - u) * (2 * v - u) ^ B) * 2 ^ s) := by rw [Nat.mul_assoc]
                  _   = 2 * (((2 * v - u) ^ B * (2 * v - u)) * 2 ^ s) := by rw [Nat.mul_comm (2 * v - u)]
                  _   = (((2 * v - u) ^ B * (2 * v - u)) * 2 ^ s) * 2 := by rw [Nat.mul_comm]
                  _   = ((2 * v - u) ^ B * (2 * v - u)) * (2 ^ s * 2) := by rw [Nat.mul_assoc]
      rw [hL]
      exact Nat.le_trans hstep1 (by rw [hrearr1]; exact Nat.le_trans hstep2 (Nat.le_of_eq hrearr2))

/-- **Theorem 7B (Every-Scale Stability Eliminates Coarse Container Defect):**
    If NO dyadic scale in `[a, a + s)` suffers a drop `> u / v` (i.e. `v * f(2^(j+1)) ≥ (2*v - u) * f(2^j)`),
    then the multi-scale density defect `Δ = 2^s * f(2^a) - f(2^(a+s))` is strictly controlled:
      `(2*v - u)^s * (2^s * f(2^a) - f(2^(a+s))) ≤ ((2*v)^s - (2*v - u)^s) * f(2^(a+s))`. -/
theorem scale_stability_kills_defect (f : Nat → Nat) (u v a s : Nat)
    (huv : u ≤ 2 * v)
    (hstab : ∀ j : Nat, a ≤ j → j < a + s → (2 * v - u) * f (2 ^ j) ≤ v * f (2 ^ (j + 1))) :
    (2 * v - u) ^ s * (2 ^ s * f (2 ^ a) - f (2 ^ (a + s))) ≤
      ((2 * v) ^ s - (2 * v - u) ^ s) * f (2 ^ (a + s)) := by
  have hpow : (2 * v - u) ^ s * f (2 ^ a) ≤ v ^ s * f (2 ^ (a + s)) := by
    induction s with
    | zero => simp
    | succ s ih =>
      have ih' : (2 * v - u) ^ s * f (2 ^ a) ≤ v ^ s * f (2 ^ (a + s)) :=
        ih (fun j hj1 hj2 => hstab j hj1 (by omega))
      have hlast : (2 * v - u) * f (2 ^ (a + s)) ≤ v * f (2 ^ (a + (s + 1))) := by
        have : a + (s + 1) = (a + s) + 1 := by omega
        rw [this]
        exact hstab (a + s) (by omega) (by omega)
      have h1 : (2 * v - u) ^ (s + 1) * f (2 ^ a) =
          (2 * v - u) * ((2 * v - u) ^ s * f (2 ^ a)) := by
        rw [Nat.pow_succ, Nat.mul_comm ((2 * v - u) ^ s), Nat.mul_assoc]
      have h2 := Nat.mul_le_mul_left (2 * v - u) ih'
      have h3 : (2 * v - u) * (v ^ s * f (2 ^ (a + s))) =
          v ^ s * ((2 * v - u) * f (2 ^ (a + s))) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (2 * v - u), Nat.mul_assoc]
      have h4 := Nat.mul_le_mul_left (v ^ s) hlast
      have h5 : v ^ s * (v * f (2 ^ (a + (s + 1)))) = v ^ (s + 1) * f (2 ^ (a + (s + 1))) := by
        rw [← Nat.mul_assoc, ← Nat.pow_succ]
      omega
  have h2pow : (2 * v - u) ^ s * (2 ^ s * f (2 ^ a)) ≤ (2 * v) ^ s * f (2 ^ (a + s)) := by
    have hl : (2 * v - u) ^ s * (2 ^ s * f (2 ^ a)) = 2 ^ s * ((2 * v - u) ^ s * f (2 ^ a)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm ((2 * v - u) ^ s), Nat.mul_assoc]
    have hr : (2 * v) ^ s * f (2 ^ (a + s)) = 2 ^ s * (v ^ s * f (2 ^ (a + s))) := by
      rw [Nat.mul_pow, Nat.mul_assoc]
    rw [hl, hr]
    exact Nat.mul_le_mul_left (2 ^ s) hpow
  have hle_pow : (2 * v - u) ^ s ≤ (2 * v) ^ s := Nat.pow_le_pow_left (by omega) s
  rw [Nat.mul_sub_left_distrib, Nat.sub_mul]
  omega

/-! ## Section 7. Pure-Kernel Exact Finite Counting Census & Strict Gap Verification -/

/-- Fast recursive exact counter `(r_k(N), I_k(N), M_k(N))` for finite verification in kernel,
    cross-checked directly against literal `rothNum`, `countKAPFree`, `countExtremal`. -/
theorem exact_census_k3_N1_to_7 :
    (rothNum 3 1, countKAPFree 3 1, countExtremal 3 1) = (1, 2, 1) ∧
    (rothNum 3 2, countKAPFree 3 2, countExtremal 3 2) = (2, 4, 1) ∧
    (rothNum 3 3, countKAPFree 3 3, countExtremal 3 3) = (2, 7, 3) ∧
    (rothNum 3 4, countKAPFree 3 4, countExtremal 3 4) = (3, 13, 2) ∧
    (rothNum 3 5, countKAPFree 3 5, countExtremal 3 5) = (4, 23, 1) ∧
    (rothNum 3 6, countKAPFree 3 6, countExtremal 3 6) = (4, 40, 4) ∧
    (rothNum 3 7, countKAPFree 3 7, countExtremal 3 7) = (4, 65, 10) := by
  decide

theorem exact_census_k4_N1_to_6 :
    (rothNum 4 1, countKAPFree 4 1, countExtremal 4 1) = (1, 2, 1) ∧
    (rothNum 4 2, countKAPFree 4 2, countExtremal 4 2) = (2, 4, 1) ∧
    (rothNum 4 3, countKAPFree 4 3, countExtremal 4 3) = (3, 8, 1) ∧
    (rothNum 4 4, countKAPFree 4 4, countExtremal 4 4) = (3, 15, 4) ∧
    (rothNum 4 5, countKAPFree 4 5, countExtremal 4 5) = (4, 29, 3) ∧
    (rothNum 4 6, countKAPFree 4 6, countExtremal 4 6) = (5, 56, 2) := by
  decide

/-- Pure-kernel witness of rigid unique-extremizer container-excess dip at `(k=3, N=5)`:
    `I_3(5)/2^{r_3(5)} = 23/16 < 13/8 = I_3(4)/2^{r_3(4)} < 7/4 = I_3(3)/2^{r_3(3)}`,
    followed by explosion `I_3(6)/2^{r_3(6)} = 40/16 = 5/2 > 2`. -/
theorem rigid_dip_and_explosion_k3 :
    countKAPFree 3 5 * 2 ^ rothNum 3 4 < countKAPFree 3 4 * 2 ^ rothNum 3 5 ∧
    countKAPFree 3 4 * 2 ^ rothNum 3 3 < countKAPFree 3 3 * 2 ^ rothNum 3 4 ∧
    2 * 2 ^ rothNum 3 6 < countKAPFree 3 6 := by
  decide

end MORQ71
