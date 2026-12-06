/-!
# Universal $(k-2)$-Order Lasserre / Degree-$(2k-4)$ Sum-of-Squares Linear Blindness on $H_k(N)$

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly constructive
Lean 4.35.0 formalization (`[propext, Quot.sound]`, zero `Classical.choice` wherever feasible).

## Main Theorems
1. **Exact General Order-`r` Lasserre Model (`FeasibleLasserre r k N D μ`) & Integral Soundness (`integral_feasible`):**
   Literal Boolean moment matrix `M_r(μ)_{I, J} = μ(I ∪ J)` indexed by all subsets of `[0, N)` of size `≤ r`,
   with normalization `μ(∅) = D > 0`, exact `k`-AP vanishing `HasKAP k U → μ U = 0`, and PSD
   `∑_{I, J ∈ B_r(N)} v_I v_J μ(I ∪ J) ≥ 0` for every integer vector `v : List Nat → Int`.
   Every `k`-AP-free subset `A ⊆ [0, N)` lifts to a rank-1 `FeasibleLasserre r k N 1` point,
   giving `r_k(N) ≤ L_r^+(H_k(N)) ≤ L_r(H_k(N))`.

2. **Exact Arbitrary-Order Integer Walsh Diagonalization (`bern_walsh_diag`):**
   For every `r, N : Nat` and `p, q : Int`, the Bernoulli moment matrix `μ_Bern(U) = p^|U| (p+q)^(2r - |U|)`
   satisfies the exact algebraic identity:
   ```
   ∑_{I, J ∈ B_r(N)} v_I v_J p^|I ∪ J| (p + q)^(2r - |I ∪ J|)
     = ∑_{S ∈ B_r(N)} (p * q)^|S| * (vHat r N p q v S)^2,
   ```
   where `vHat r N p q v S = ∑_{I ∈ B_r(N), S ⊆ I} p^(|I| - |S|) (p + q)^(r - |I|) v_I`.

3. **Universal Half-Degree Even-`k` Linear Blindness (`lasserre_even_half_degree_all_r_N`):**
   For EVERY `r ≥ 2`, EVERY `N : Nat`, and EVERY `p, q : Nat` with `p + q > 0` and
   `q^r ≥ ((r + 1) * (r + 2) / 2) * p^r`:
     `L_r(H_{2r}(N)) ≥ L_r^+(H_{2r}(N)) ≥ (p / (p + q)) * N`.
   Concrete universal corollaries (for EVERY `N : Nat`):
   - `lasserre2_H4_two_sevenths_all_N`: `L_2^+(H_4(N)) ≥ (2 / 7) * N` (`k = 4`, degree-4 SoS).
   - `lasserre3_H6_seven_twentieths_all_N`: `L_3^+(H_6(N)) ≥ (7 / 20) * N` (`k = 6`, degree-6 SoS, sharp exact max-6 bound!).
   - `lasserre_even_one_third_all_r_ge_3`: `L_r^+(H_{2r}(N)) ≥ (1 / 3) * N` for ALL `r ≥ 3` and ALL `N`.
   - `lasserre_even_half_density_asymptotic`: `∀ m ≥ 1, ∃ r0, ∀ r ≥ r0, ∀ N, L_r^+(H_{2r}(N)) ≥ (1/2 - 1/m) * N`.

4. **Universal `(k - 2)`-Order / Degree-`(2k - 4)` Linear Blindness (`lasserre_k_minus_2_linear_blindness`):**
   Via the exact integer Walsh perturbation identity (`walsh_perturbation_identity`), the
   Isolated-Vertex Walsh Annihilation Lemma (`chiKAP_eq_zero_of_isolated`), and the 3-Line Rigidity
   Lemma (`kap_inter_ge_two`), for EVERY `k ≥ 4`, EVERY `1 ≤ r ≤ k - 2`, and EVERY `N : Nat`,
   there exists an explicit positive integer `Q(k, r) > 0` (independent of `N`!) such that:
     `L_r(H_k(N)) ≥ L_r^+(H_k(N)) ≥ N / (1 + Q(k, r))`,
   plus the sharp `k = 5, r = 3` (Degree-6 SoS) corollary `lasserre3_H5_one_fifth_all_N`:
     `L_3^+(H_5(N)) ≥ (1 / 5) * N` for ALL `N : Nat`!
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LasserreUniversalBarrier

/-! ## Section 1. Finite Integer Sums & Strictly Sorted Subsets of `[0, N)` -/

def sumList {α : Type} : List α → (α → Int) → Int
  | [], _ => 0
  | x :: xs, f => f x + sumList xs f

theorem sumList_nil {α : Type} (f : α → Int) : sumList [] f = 0 := rfl
theorem sumList_cons {α : Type} (x : α) (xs : List α) (f : α → Int) :
    sumList (x :: xs) f = f x + sumList xs f := rfl

theorem sumList_append {α : Type} (L1 L2 : List α) (f : α → Int) :
    sumList (L1 ++ L2) f = sumList L1 f + sumList L2 f := by
  induction L1 with
  | nil => simp [sumList]
  | cons x xs ih => simp only [List.cons_append, sumList, ih]; omega

theorem sumList_map {α β : Type} (L : List α) (g : α → β) (f : β → Int) :
    sumList (L.map g) f = sumList L (fun x => f (g x)) := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, sumList, ih]

theorem sumList_flatMap {α β : Type} (L : List α) (g : α → List β) (f : β → Int) :
    sumList (L.flatMap g) f = sumList L (fun x => sumList (g x) f) := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, sumList_append, sumList, ih]

theorem sumList_congr {α : Type} {L : List α} {f g : α → Int}
    (h : ∀ x ∈ L, f x = g x) : sumList L f = sumList L g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumList]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem sumList_add {α : Type} (L : List α) (f g : α → Int) :
    sumList L (fun x => f x + g x) = sumList L f + sumList L g := by
  induction L with
  | nil => simp [sumList]
  | cons x xs ih => simp only [sumList, ih]; omega

theorem sumList_sub {α : Type} (L : List α) (f g : α → Int) :
    sumList L (fun x => f x - g x) = sumList L f - sumList L g := by
  induction L with
  | nil => simp [sumList]
  | cons x xs ih => simp only [sumList, ih]; omega

theorem sumList_neg {α : Type} (L : List α) (f : α → Int) :
    sumList L (fun x => -f x) = -sumList L f := by
  induction L with
  | nil => simp [sumList]
  | cons x xs ih => simp only [sumList, ih]; omega

theorem sumList_const {α : Type} (L : List α) (c : Int) :
    sumList L (fun _ => c) = (L.length : Int) * c := by
  induction L with
  | nil => simp [sumList]
  | cons x xs ih =>
    simp only [sumList, ih, List.length_cons, Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

theorem sumList_zero {α : Type} (L : List α) : sumList L (fun _ => 0) = 0 := by
  rw [sumList_const, Int.mul_zero]

theorem sumList_mul_left {α : Type} (c : Int) (L : List α) (f : α → Int) :
    sumList L (fun x => c * f x) = c * sumList L f := by
  induction L with
  | nil => simp [sumList]
  | cons x xs ih => simp only [sumList, ih, Int.mul_add]

theorem sumList_mul_right {α : Type} (c : Int) (L : List α) (f : α → Int) :
    sumList L (fun x => f x * c) = sumList L f * c := by
  induction L with
  | nil => simp [sumList]
  | cons x xs ih => simp only [sumList, ih, Int.add_mul]

theorem sumList_nonneg {α : Type} {L : List α} {f : α → Int}
    (h : ∀ x ∈ L, 0 ≤ f x) : 0 ≤ sumList L f := by
  induction L with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [sumList]; omega

theorem sumList_le {α : Type} {L : List α} {f g : α → Int}
    (h : ∀ x ∈ L, f x ≤ g x) : sumList L f ≤ sumList L g := by
  induction L with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [sumList]; omega

theorem sumList_swap {α β : Type} (A : List α) (B : List β) (f : α → β → Int) :
    sumList A (fun a => sumList B (fun b => f a b)) =
      sumList B (fun b => sumList A (fun a => f a b)) := by
  induction A with
  | nil => simp [sumList, sumList_zero]
  | cons a as ih =>
    simp only [sumList, ih]
    rw [← sumList_add]

theorem sumList_eq_zero {α : Type} {L : List α} {f : α → Int}
    (h : ∀ x ∈ L, f x = 0) : sumList L f = 0 := by
  rw [sumList_congr h, sumList_zero]

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n => exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    change 0 ≤ Int.ofNat ((n + 1) * (n + 1))
    exact Int.natCast_nonneg _

theorem int_pow_nonneg {x : Int} (hx : 0 ≤ x) (n : Nat) : 0 ≤ x ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Int.pow_succ]; exact Int.mul_nonneg ih hx

theorem sumList_filter_indicator {α : Type} (L : List α) (p : α → Bool) (f : α → Int) :
    sumList (L.filter p) f = sumList L (fun x => if p x then f x else 0) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    cases hpx : p x <;> simp [List.filter, hpx, sumList, ih]

theorem sumList_ite_count {α : Type} (L : List α) (p : α → Bool) :
    sumList L (fun x => if p x then (1 : Int) else 0) = ((L.filter p).length : Int) := by
  rw [← sumList_filter_indicator, sumList_const, Int.mul_one]

theorem sumList_single_of_nodup {α : Type} [DecidableEq α] {L : List α} (hn : L.Nodup)
    {a : α} (ha : a ∈ L) (f : α → Int) :
    sumList L (fun x => if x = a then f x else 0) = f a := by
  induction L with
  | nil => cases ha
  | cons y ys ih =>
    rw [List.nodup_cons] at hn
    simp only [sumList]
    by_cases hya : y = a
    · subst hya
      have h0 : sumList ys (fun x => if x = y then f x else 0) = 0 := by
        apply sumList_eq_zero; intro x hx
        have hne : x ≠ y := fun h => hn.1 (h ▸ hx)
        simp [hne]
      simp [h0]
    · have ha' : a ∈ ys := by
        rcases List.mem_cons.mp ha with rfl | h'
        · exact absurd rfl hya
        · exact h'
      simp [hya, ih hn.2 ha']

theorem sumList_ite_false {α : Type} [DecidableEq α] {L : List α} {a : α} (ha : a ∉ L)
    (f : α → Int) :
    sumList L (fun x => if x = a then f x else 0) = 0 := by
  apply sumList_eq_zero; intro x hx
  have hne : x ≠ a := fun h => ha (h ▸ hx)
  simp [hne]

/-- Strictly increasing lists of `Nat`. -/
def isSorted : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (a < b) && isSorted (b :: rest)

/-- Canonical strictly-increasing union of two sorted `List Nat`s. -/
def unionSorted : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x < y then x :: unionSorted xs (y :: ys)
    else if y < x then y :: unionSorted (x :: xs) ys
    else x :: unionSorted xs ys

/-- Canonical strictly-increasing intersection of two sorted `List Nat`s. -/
def interSorted : List Nat → List Nat → List Nat
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys =>
    if x < y then interSorted xs (y :: ys)
    else if y < x then interSorted (x :: xs) ys
    else x :: interSorted xs ys

/-- Canonical difference `xs \ ys` of two sorted `List Nat`s. -/
def diffSorted : List Nat → List Nat → List Nat
  | [], _ => []
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x < y then x :: diffSorted xs (y :: ys)
    else if y < x then diffSorted (x :: xs) ys
    else diffSorted xs ys

/-- Decidable subset test `A ⊆ B` on `List Nat`. -/
def subBool (A B : List Nat) : Bool :=
  A.all (fun x => B.contains x)

/-- Decidable `k`-AP membership predicate in `U : List Nat` (`k ≥ 3`):
    `U` contains `a, a+d, ..., a+(k-1)d` for some `a ∈ U`, `d > 0`. -/
def hasAPFrom (k a d : Nat) (U : List Nat) : Bool :=
  (List.range k).all (fun t => U.contains (a + t * d))

def hasKAP (k : Nat) (U : List Nat) : Bool :=
  U.any (fun a => U.any (fun b => (a < b) && hasAPFrom k a (b - a) U))

/-- All strictly increasing subsets of `[0, N)` of exact size `m`. -/
def subsetsOfSize : Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | 0, _ + 1 => []
  | n + 1, m + 1 => subsetsOfSize n (m + 1) ++ (subsetsOfSize n m).map (fun s => s ++ [n])

/-- All strictly increasing subsets of `[0, N)` of size `≤ r`. -/
def subsetsLe (N r : Nat) : List (List Nat) :=
  (List.range (r + 1)).flatMap (fun m => subsetsOfSize N m)

/-- All sublists (subsets) of a list `L`, preserving order. -/
def powerList {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs =>
    let ps := powerList xs
    ps ++ ps.map (x :: ·)

/-! ### Basic Structural Properties of `subsetsOfSize`, `subsetsLe`, `unionSorted`, `interSorted`, `powerList` -/

theorem mem_subsetsOfSize_length {N m : Nat} {s : List Nat} (h : s ∈ subsetsOfSize N m) :
    s.length = m := by
  induction N generalizing m s with
  | zero =>
    cases m with
    | zero =>
      simp only [subsetsOfSize, List.mem_singleton] at h
      subst h; rfl
    | succ m' => simp [subsetsOfSize] at h
  | succ n ih =>
    cases m with
    | zero =>
      simp only [subsetsOfSize, List.mem_singleton] at h
      subst h; rfl
    | succ m' =>
      simp only [subsetsOfSize, List.mem_append, List.mem_map] at h
      rcases h with h1 | ⟨t, ht, rfl⟩
      · exact ih h1
      · simp [ih ht]

theorem mem_subsetsOfSize_lt {N m : Nat} {s : List Nat} (h : s ∈ subsetsOfSize N m) :
    ∀ x ∈ s, x < N := by
  induction N generalizing m s with
  | zero =>
    cases m with
    | zero =>
      simp only [subsetsOfSize, List.mem_singleton] at h
      subst h; intro x hx; cases hx
    | succ m' => simp [subsetsOfSize] at h
  | succ n ih =>
    cases m with
    | zero =>
      simp only [subsetsOfSize, List.mem_singleton] at h
      subst h; intro x hx; cases hx
    | succ m' =>
      simp only [subsetsOfSize, List.mem_append, List.mem_map] at h
      rcases h with h1 | ⟨t, ht, rfl⟩
      · intro x hx; have := ih h1 x hx; omega
      · intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hxt | rfl
        · have := ih ht x hxt; omega
        · omega

theorem mem_subsetsOfSize_pairwise {N m : Nat} {s : List Nat} (h : s ∈ subsetsOfSize N m) :
    s.Pairwise (· < ·) := by
  induction N generalizing m s with
  | zero =>
    cases m with
    | zero =>
      simp only [subsetsOfSize, List.mem_singleton] at h
      subst h; exact List.Pairwise.nil
    | succ m' => simp [subsetsOfSize] at h
  | succ n ih =>
    cases m with
    | zero =>
      simp only [subsetsOfSize, List.mem_singleton] at h
      subst h; exact List.Pairwise.nil
    | succ m' =>
      simp only [subsetsOfSize, List.mem_append, List.mem_map] at h
      rcases h with h1 | ⟨t, ht, rfl⟩
      · exact ih h1
      · rw [List.pairwise_append]
        refine ⟨ih ht, List.pairwise_singleton _ _, ?_⟩
        intro a ha b hb
        rw [List.mem_singleton] at hb; subst hb
        exact mem_subsetsOfSize_lt ht a ha

theorem pairwise_lt_nodup {s : List Nat} (h : s.Pairwise (· < ·)) : s.Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | @cons a l ha _ ih =>
    rw [List.nodup_cons]
    exact ⟨fun hm => Nat.lt_irrefl a (ha a hm), ih⟩

theorem my_dropLast_append_getLast {α : Type} : ∀ (s : List α) (h : s ≠ []),
    s.dropLast ++ [s.getLast h] = s
  | [], h => absurd rfl h
  | [_], _ => rfl
  | a :: b :: rest, _ => by
    have hne : b :: rest ≠ [] := List.cons_ne_nil _ _
    simp only [List.dropLast_cons_of_ne_nil hne, List.getLast_cons hne, List.cons_append]
    congr 1
    exact my_dropLast_append_getLast (b :: rest) hne

theorem mem_subsetsOfSize_of_spec {N m : Nat} {s : List Nat}
    (hlen : s.length = m) (hpw : s.Pairwise (· < ·)) (hlt : ∀ x ∈ s, x < N) :
    s ∈ subsetsOfSize N m := by
  induction N generalizing m s with
  | zero =>
    cases s with
    | nil => subst hlen; simp [subsetsOfSize]
    | cons a _ => have := hlt a (List.mem_cons_self ..); omega
  | succ n ih =>
    cases m with
    | zero =>
      cases s with
      | nil => simp [subsetsOfSize]
      | cons _ _ => simp at hlen
    | succ m' =>
      by_cases hn : n ∈ s
      · -- `n` must be the last element of `s`
        have hsn : s ≠ [] := fun h => by subst h; cases hn
        have hdrop := my_dropLast_append_getLast s hsn
        have hlast_eq : s.getLast hsn = n := by
          have hmem_last : s.getLast hsn ∈ s := List.getLast_mem hsn
          have hlt_last : s.getLast hsn < n + 1 := hlt _ hmem_last
          rw [← hdrop] at hpw hn
          rw [List.pairwise_append] at hpw
          rcases List.mem_append.mp hn with h1 | h2
          · have := hpw.2.2 n h1 (s.getLast hsn) (List.mem_singleton_self _)
            omega
          · rw [List.mem_singleton] at h2; exact h2.symm
        rw [hlast_eq] at hdrop
        rw [← hdrop] at hlen hpw hlt
        rw [List.pairwise_append] at hpw
        simp only [List.length_append, List.length_singleton] at hlen
        have ht_lt : ∀ x ∈ s.dropLast, x < n := fun x hx =>
          hpw.2.2 x hx n (List.mem_singleton_self _)
        have ht_mem : s.dropLast ∈ subsetsOfSize n m' :=
          ih (by omega) hpw.1 ht_lt
        rw [← hdrop]
        simp only [subsetsOfSize, List.mem_append, List.mem_map]
        exact Or.inr ⟨s.dropLast, ht_mem, rfl⟩
      · have hlt' : ∀ x ∈ s, x < n := by
          intro x hx
          have h1 := hlt x hx
          have hne : x ≠ n := fun h => hn (h ▸ hx)
          omega
        simp only [subsetsOfSize, List.mem_append]
        exact Or.inl (ih hlen hpw hlt')

theorem mem_subsetsOfSize_iff {N m : Nat} {s : List Nat} :
    s ∈ subsetsOfSize N m ↔ s.length = m ∧ s.Pairwise (· < ·) ∧ ∀ x ∈ s, x < N :=
  ⟨fun h => ⟨mem_subsetsOfSize_length h, mem_subsetsOfSize_pairwise h, mem_subsetsOfSize_lt h⟩,
   fun ⟨h1, h2, h3⟩ => mem_subsetsOfSize_of_spec h1 h2 h3⟩

theorem subsetsOfSize_nodup (N m : Nat) : (subsetsOfSize N m).Nodup := by
  induction N generalizing m with
  | zero =>
    cases m with
    | zero => simp [subsetsOfSize]
    | succ m' => simp [subsetsOfSize]
  | succ n ih =>
    cases m with
    | zero => simp [subsetsOfSize]
    | succ m' =>
      simp only [subsetsOfSize, List.nodup_append]
      refine ⟨ih (m' + 1), ?_, ?_⟩
      · have hinj : ∀ a b : List Nat, a ++ [n] = b ++ [n] → a = b := fun a b h =>
          (List.append_inj_left' h rfl)
        have hmap : ∀ L : List (List Nat), L.Nodup → (L.map (fun s => s ++ [n])).Nodup := by
          intro L
          induction L with
          | nil => intro _; exact List.nodup_nil
          | cons x xs ihL =>
            intro hnL
            rw [List.nodup_cons] at hnL
            rw [List.map_cons, List.nodup_cons]
            refine ⟨?_, ihL hnL.2⟩
            intro hm
            rw [List.mem_map] at hm
            rcases hm with ⟨y, hy, heq⟩
            have := hinj y x heq
            subst this; exact hnL.1 hy
        exact hmap _ (ih m')
      · intro a ha b hb
        rw [List.mem_map] at hb
        rcases hb with ⟨t, _, rfl⟩
        intro heq
        have hn_in_a : n ∈ a := by rw [heq]; simp
        have := mem_subsetsOfSize_lt ha n hn_in_a
        omega

theorem mem_subsetsLe_iff {N r : Nat} {s : List Nat} :
    s ∈ subsetsLe N r ↔ s.length ≤ r ∧ s.Pairwise (· < ·) ∧ ∀ x ∈ s, x < N := by
  simp only [subsetsLe, List.mem_flatMap, List.mem_range, mem_subsetsOfSize_iff]
  constructor
  · rintro ⟨m, hm, rfl, hpw, hlt⟩
    exact ⟨by omega, hpw, hlt⟩
  · rintro ⟨hlen, hpw, hlt⟩
    exact ⟨s.length, by omega, rfl, hpw, hlt⟩

theorem subsetsLe_nodup (N r : Nat) : (subsetsLe N r).Nodup := by
  unfold subsetsLe
  have hgen : ∀ M, ((List.range M).flatMap (fun m => subsetsOfSize N m)).Nodup := by
    intro M
    induction M with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.nodup_append]
      refine ⟨ih, subsetsOfSize_nodup N k, ?_⟩
      intro a ha b hb heq
      subst heq
      rw [List.mem_flatMap] at ha
      rcases ha with ⟨m, hm, ham⟩
      rw [List.mem_range] at hm
      have h1 := mem_subsetsOfSize_length ham
      have h2 := mem_subsetsOfSize_length hb
      omega
  exact hgen (r + 1)

theorem mem_powerList_iff {α : Type} {L S : List α} :
    S ∈ powerList L ↔ S.Sublist L := by
  induction L generalizing S with
  | nil =>
    simp only [powerList, List.mem_singleton]
    constructor
    · rintro rfl; exact List.Sublist.slnil
    · intro h; cases h; rfl
  | cons x xs ih =>
    simp only [powerList, List.mem_append, List.mem_map]
    constructor
    · rintro (h | ⟨T, hT, rfl⟩)
      · exact List.Sublist.cons x (ih.mp h)
      · exact List.Sublist.cons_cons x (ih.mp hT)
    · intro h
      cases h with
      | cons _ h' => exact Or.inl (ih.mpr h')
      | cons_cons _ h' => exact Or.inr ⟨_, ih.mpr h', rfl⟩

theorem powerList_nodup {α : Type} {L : List α} (hn : L.Nodup) : (powerList L).Nodup := by
  induction L with
  | nil => simp [powerList]
  | cons x xs ih =>
    rw [List.nodup_cons] at hn
    simp only [powerList, List.nodup_append]
    refine ⟨ih hn.2, ?_, ?_⟩
    · have hmap : ∀ (M : List (List α)), M.Nodup → (M.map (x :: ·)).Nodup := by
        intro M
        induction M with
        | nil => intro _; exact List.nodup_nil
        | cons y ys ihM =>
          intro hM; rw [List.nodup_cons] at hM
          rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, ihM hM.2⟩
          intro hm; rw [List.mem_map] at hm
          rcases hm with ⟨z, hz, heq⟩
          injection heq with _ hzy; subst hzy; exact hM.1 hz
      exact hmap _ (ih hn.2)
    · intro a ha b hb heq
      rw [List.mem_map] at hb
      rcases hb with ⟨t, _, rfl⟩
      have hx_in_a : x ∈ a := by rw [heq]; exact List.mem_cons_self ..
      have hsub := mem_powerList_iff.mp ha
      exact hn.1 (hsub.subset hx_in_a)

theorem pairwise_sublist_iff_subset {S L : List Nat}
    (hS : S.Pairwise (· < ·)) (hL : L.Pairwise (· < ·)) :
    S.Sublist L ↔ (∀ x ∈ S, x ∈ L) := by
  constructor
  · exact fun h => h.subset
  · intro hsub
    induction S generalizing L with
    | nil => exact List.nil_sublist L
    | cons a as ihS =>
      rw [List.pairwise_cons] at hS
      induction L with
      | nil => cases hsub a (List.mem_cons_self ..)
      | cons b bs ihL =>
        rw [List.pairwise_cons] at hL
        have ha_in : a ∈ b :: bs := hsub a (List.mem_cons_self ..)
        rcases List.mem_cons.mp ha_in with rfl | habs
        · apply List.Sublist.cons_cons
          apply ihS hS.2 hL.2
          intro x hx
          have hxb : x ∈ a :: bs := hsub x (List.mem_cons_of_mem a hx)
          rcases List.mem_cons.mp hxb with rfl | h'
          · exact absurd (hS.1 x hx) (Nat.lt_irrefl x)
          · exact h'
        · apply List.Sublist.cons
          apply ihL hL.2
          intro x hx
          have hxb : x ∈ b :: bs := hsub x hx
          rcases List.mem_cons.mp hxb with hxb_eq | h'
          · have hba : b < a := hL.1 a habs
            rcases List.mem_cons.mp hx with hxa | hxas
            · omega
            · have hax := hS.1 x hxas; omega
          · exact h'

theorem subBool_eq_true_iff {A B : List Nat} : subBool A B = true ↔ ∀ x ∈ A, x ∈ B := by
  unfold subBool
  simp [List.all_eq_true]

theorem mem_unionSorted_iff (xs ys : List Nat) (z : Nat) :
    z ∈ unionSorted xs ys ↔ z ∈ xs ∨ z ∈ ys := by
  induction xs generalizing ys with
  | nil => simp [unionSorted]
  | cons x xs ihx =>
    induction ys with
    | nil => simp [unionSorted]
    | cons y ys ihy =>
      unfold unionSorted
      by_cases hxy : x < y
      · simp only [hxy, ite_true, List.mem_cons, ihx]
        constructor
        · rintro (rfl | h1 | h2)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr h1)
          · exact Or.inr h2
        · rintro ((rfl | h1) | h2)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h2)
      · by_cases hyx : y < x
        · simp only [hxy, hyx, ite_false, ite_true, List.mem_cons, ihy]
          constructor
          · rintro (rfl | h1 | h2)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl h1
            · exact Or.inr (Or.inr h2)
          · rintro (h1 | (rfl | h2))
            · exact Or.inr (Or.inl h1)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr h2)
        · have heq : x = y := by omega
          subst heq
          simp only [hxy, ite_false, List.mem_cons, ihx]
          constructor
          · rintro (rfl | h1 | h2)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inl (Or.inr h1)
            · exact Or.inr (Or.inr h2)
          · rintro ((rfl | h1) | (rfl | h2))
            · exact Or.inl rfl
            · exact Or.inr (Or.inl h1)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr h2)

theorem mem_interSorted_iff {xs ys : List Nat}
    (hxs : xs.Pairwise (· < ·)) (hys : ys.Pairwise (· < ·)) (z : Nat) :
    z ∈ interSorted xs ys ↔ z ∈ xs ∧ z ∈ ys := by
  induction xs generalizing ys with
  | nil => simp [interSorted]
  | cons x xs ihx =>
    rw [List.pairwise_cons] at hxs
    induction ys with
    | nil => simp [interSorted]
    | cons y ys ihy =>
      rw [List.pairwise_cons] at hys
      unfold interSorted
      by_cases hxy : x < y
      · simp only [hxy, ite_true, ihx hxs.2 (List.pairwise_cons.mpr hys), List.mem_cons]
        constructor
        · rintro ⟨hz1, hz2⟩; exact ⟨Or.inr hz1, hz2⟩
        · rintro ⟨hzx | hz1, hzy | hz2⟩
          · omega
          · have := hys.1 z hz2; omega
          · exact ⟨hz1, Or.inl hzy⟩
          · exact ⟨hz1, Or.inr hz2⟩
      · by_cases hyx : y < x
        · simp only [hxy, hyx, ite_false, ite_true, ihy hys.2, List.mem_cons]
          constructor
          · rintro ⟨hz1, hz2⟩; exact ⟨hz1, Or.inr hz2⟩
          · rintro ⟨hzx | hz1, hzy | hz2⟩
            · omega
            · exact ⟨Or.inl hzx, hz2⟩
            · have := hxs.1 z hz1; omega
            · exact ⟨Or.inr hz1, hz2⟩
        · have heq : x = y := by omega
          subst heq
          simp only [hxy, ite_false, List.mem_cons, ihx hxs.2 hys.2]
          constructor
          · rintro (hzx | ⟨hz1, hz2⟩)
            · exact ⟨Or.inl hzx, Or.inl hzx⟩
            · exact ⟨Or.inr hz1, Or.inr hz2⟩
          · rintro ⟨hzx | hz1, hzx2 | hz2⟩
            · exact Or.inl hzx
            · have := hys.1 z hz2; omega
            · have := hxs.1 z hz1; omega
            · exact Or.inr ⟨hz1, hz2⟩

theorem unionSorted_pairwise {xs ys : List Nat}
    (hxs : xs.Pairwise (· < ·)) (hys : ys.Pairwise (· < ·)) :
    (unionSorted xs ys).Pairwise (· < ·) := by
  induction xs generalizing ys with
  | nil => simpa [unionSorted] using hys
  | cons x xs ihx =>
    rw [List.pairwise_cons] at hxs
    induction ys with
    | nil => simpa [unionSorted] using List.pairwise_cons.mpr hxs
    | cons y ys ihy =>
      rw [List.pairwise_cons] at hys
      unfold unionSorted
      by_cases hxy : x < y
      · simp only [hxy, ite_true, List.pairwise_cons]
        refine ⟨?_, ihx hxs.2 (List.pairwise_cons.mpr hys)⟩
        intro z hz
        rw [mem_unionSorted_iff] at hz
        rcases hz with h1 | h2
        · exact hxs.1 z h1
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact hxy
          · exact Nat.lt_trans hxy (hys.1 z h3)
      · by_cases hyx : y < x
        · simp only [hxy, hyx, ite_false, ite_true, List.pairwise_cons]
          refine ⟨?_, ihy hys.2⟩
          intro z hz
          rw [mem_unionSorted_iff] at hz
          rcases hz with h1 | h2
          · rcases List.mem_cons.mp h1 with rfl | h3
            · exact hyx
            · exact Nat.lt_trans hyx (hxs.1 z h3)
          · exact hys.1 z h2
        · have heq : x = y := by omega
          subst heq
          simp only [hxy, ite_false, List.pairwise_cons]
          refine ⟨?_, ihx hxs.2 hys.2⟩
          intro z hz
          rw [mem_unionSorted_iff] at hz
          rcases hz with h1 | h2
          · exact hxs.1 z h1
          · exact hys.1 z h2

theorem interSorted_pairwise {xs ys : List Nat}
    (hxs : xs.Pairwise (· < ·)) (hys : ys.Pairwise (· < ·)) :
    (interSorted xs ys).Pairwise (· < ·) := by
  induction xs generalizing ys with
  | nil => simp [interSorted]
  | cons x xs ihx =>
    rw [List.pairwise_cons] at hxs
    induction ys with
    | nil => simp [interSorted]
    | cons y ys ihy =>
      rw [List.pairwise_cons] at hys
      unfold interSorted
      by_cases hxy : x < y
      · simp only [hxy, ite_true]
        exact ihx hxs.2 (List.pairwise_cons.mpr hys)
      · by_cases hyx : y < x
        · simp only [hxy, hyx, ite_false, ite_true]
          exact ihy hys.2
        · have heq : x = y := by omega
          subst heq
          simp only [hxy, ite_false, List.pairwise_cons]
          refine ⟨?_, ihx hxs.2 hys.2⟩
          intro z hz
          rw [mem_interSorted_iff hxs.2 hys.2] at hz
          exact hxs.1 z hz.1

theorem unionSorted_length_add_interSorted_length (xs ys : List Nat) :
    (unionSorted xs ys).length + (interSorted xs ys).length = xs.length + ys.length := by
  induction xs generalizing ys with
  | nil => simp [unionSorted, interSorted]
  | cons x xs ihx =>
    induction ys with
    | nil => simp [unionSorted, interSorted]
    | cons y ys ihy =>
      unfold unionSorted interSorted
      by_cases hxy : x < y
      · simp only [hxy, ite_true, List.length_cons]
        have := ihx (y :: ys)
        simp only [List.length_cons] at this; omega
      · by_cases hyx : y < x
        · simp only [hxy, hyx, ite_false, ite_true, List.length_cons]
          have := ihy
          simp only [List.length_cons] at this; omega
        · simp only [hxy, hyx, ite_false, List.length_cons]
          have := ihx ys; omega

theorem unionSorted_comm (xs ys : List Nat) : unionSorted xs ys = unionSorted ys xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [unionSorted]
  | cons x xs ihx =>
    induction ys with
    | nil => simp [unionSorted]
    | cons y ys ihy =>
      unfold unionSorted
      by_cases hxy : x < y
      · have hyx : ¬ y < x := by omega
        simp only [hxy, hyx, ite_true, ite_false, ihx]
      · by_cases hyx : y < x
        · simp only [hxy, hyx, ite_true, ite_false, ihy]
        · have heq : x = y := by omega
          subst heq
          simp only [hxy, ite_false, ihx]

theorem length_le_unionSorted_right (xs ys : List Nat) : ys.length ≤ (unionSorted xs ys).length := by
  induction xs generalizing ys with
  | nil => simp [unionSorted]
  | cons x xs ihx =>
    induction ys with
    | nil => simp [unionSorted]
    | cons y ys ihy =>
      unfold unionSorted
      by_cases hxy : x < y
      · simp only [hxy, ite_true, List.length_cons]
        have h1 := ihx (y :: ys)
        simp only [List.length_cons] at h1; omega
      · by_cases hyx : y < x
        · simp only [hxy, hyx, ite_false, ite_true, List.length_cons]
          omega
        · simp only [hxy, hyx, ite_false, List.length_cons]
          have h1 := ihx ys; omega

theorem interSorted_length_le_left (xs ys : List Nat) : (interSorted xs ys).length ≤ xs.length := by
  have hsum := unionSorted_length_add_interSorted_length xs ys
  have hge := length_le_unionSorted_right xs ys
  omega

theorem powerList_binomial_sum (K : List Nat) (p q : Int) :
    sumList (powerList K) (fun S => q ^ S.length * p ^ (K.length - S.length)) =
      (p + q) ^ K.length := by
  induction K with
  | nil => simp [powerList, sumList]
  | cons x xs ih =>
    simp only [powerList, sumList_append, sumList_map, List.length_cons]
    have h1 : sumList (powerList xs) (fun S => q ^ S.length * p ^ (xs.length + 1 - S.length)) =
        p * sumList (powerList xs) (fun S => q ^ S.length * p ^ (xs.length - S.length)) := by
      rw [← sumList_mul_left]
      apply sumList_congr; intro S hS
      have hlen : S.length ≤ xs.length := (mem_powerList_iff.mp hS).length_le
      have hsub : xs.length + 1 - S.length = (xs.length - S.length) + 1 := by omega
      rw [hsub, Int.pow_succ]; ac_rfl
    have h2 : sumList (powerList xs) (fun S => q ^ (S.length + 1) * p ^ (xs.length + 1 - (S.length + 1))) =
        q * sumList (powerList xs) (fun S => q ^ S.length * p ^ (xs.length - S.length)) := by
      rw [← sumList_mul_left]
      apply sumList_congr; intro S _
      have hsub : xs.length + 1 - (S.length + 1) = xs.length - S.length := by omega
      rw [hsub, Int.pow_succ]; ac_rfl
    rw [h1, h2, ih, ← Int.add_mul, Int.pow_succ, Int.mul_comm]

theorem sumList_sublists_indicator {N r : Nat} {K : List Nat}
    (hK : K ∈ subsetsLe N r) (f : List Nat → Int) :
    sumList (subsetsLe N r) (fun S => if subBool S K then f S else 0) =
      sumList (powerList K) f := by
  have hKspec := mem_subsetsLe_iff.mp hK
  have hKnod : K.Nodup := pairwise_lt_nodup hKspec.2.1
  have hPnod : (powerList K).Nodup := powerList_nodup hKnod
  have hLnod : (subsetsLe N r).Nodup := subsetsLe_nodup N r
  -- Every `S ∈ powerList K` is in `subsetsLe N r` and satisfies `subBool S K = true`
  have hmem_iff : ∀ S, S ∈ (subsetsLe N r).filter (fun S => subBool S K) ↔ S ∈ powerList K := by
    intro S
    rw [List.mem_filter, mem_subsetsLe_iff, subBool_eq_true_iff, mem_powerList_iff]
    constructor
    · rintro ⟨⟨_, hSpw, _⟩, hsub⟩
      exact (pairwise_sublist_iff_subset hSpw hKspec.2.1).mpr hsub
    · intro hsub
      have hSpw : S.Pairwise (· < ·) := hKspec.2.1.sublist hsub
      have hSlen : S.length ≤ r := Nat.le_trans hsub.length_le hKspec.1
      have hSlt : ∀ x ∈ S, x < N := fun x hx => hKspec.2.2 x (hsub.subset hx)
      exact ⟨⟨hSlen, hSpw, hSlt⟩, hsub.subset⟩
  rw [← sumList_filter_indicator]
  have hFnod : ((subsetsLe N r).filter (fun S => subBool S K)).Nodup := hLnod.filter _
  -- Equality of sums over two Nodup lists with the same elements
  have hperm : ∀ {L1 L2 : List (List Nat)}, L1.Nodup → L2.Nodup →
      (∀ x, x ∈ L1 ↔ x ∈ L2) → sumList L1 f = sumList L2 f := by
    intro L1
    induction L1 with
    | nil =>
      intro L2 _ _ hiff
      cases L2 with
      | nil => rfl
      | cons y _ => cases (hiff y).mpr (List.mem_cons_self ..)
    | cons a as ih =>
      intro L2 hn1 hn2 hiff
      rw [List.nodup_cons] at hn1
      have ha2 : a ∈ L2 := (hiff a).mp (List.mem_cons_self ..)
      have herase : ∀ (M : List (List Nat)), a ∈ M → sumList M f = f a + sumList (M.erase a) f := by
        intro M
        induction M with
        | nil => intro h; cases h
        | cons y ys ihM =>
          intro hM
          by_cases hya : y = a
          · subst hya; simp [List.erase_cons_head, sumList]
          · have hne : (y == a) = false := beq_false_of_ne hya
            have ha' : a ∈ ys := by
              rcases List.mem_cons.mp hM with rfl | h'
              · exact absurd rfl hya
              · exact h'
            simp only [List.erase_cons, hne, Bool.false_eq_true, ite_false, sumList]
            rw [ihM ha']; omega
      rw [sumList_cons, herase L2 ha2]
      have hnE : (L2.erase a).Nodup := hn2.erase a
      have hiffE : ∀ y, y ∈ as ↔ y ∈ L2.erase a := by
        intro y
        have hmemE : y ∈ L2.erase a ↔ y ∈ L2 ∧ y ≠ a := by
          clear ih ha2 hnE hiff hn1
          induction L2 with
          | nil => simp
          | cons z zs ih2 =>
            rw [List.nodup_cons] at hn2
            by_cases hza : z = a
            · subst hza
              simp only [List.erase_cons_head, List.mem_cons]
              constructor
              · intro hy; exact ⟨Or.inr hy, fun h => hn2.1 (h ▸ hy)⟩
              · rintro ⟨rfl | hy, hne⟩
                · exact absurd rfl hne
                · exact hy
            · have hne : (z == a) = false := beq_false_of_ne hza
              simp only [List.erase_cons, hne, Bool.false_eq_true, ite_false, List.mem_cons, ih2 hn2.2]
              constructor
              · rintro (rfl | ⟨hy, hyn⟩)
                · exact ⟨Or.inl rfl, hza⟩
                · exact ⟨Or.inr hy, hyn⟩
              · rintro ⟨rfl | hy, hyn⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hy, hyn⟩
        rw [hmemE, ← hiff y, List.mem_cons]
        constructor
        · intro hy; exact ⟨Or.inr hy, fun h => hn1.1 (h ▸ hy)⟩
        · rintro ⟨rfl | hy, hne⟩
          · exact absurd rfl hne
          · exact hy
      rw [ih hn1.2 hnE hiffE]
  exact hperm hFnod hPnod hmem_iff

/-! ## Section 2. Exact General Order-`r` Lasserre Relaxation `FeasibleLasserre` -/

/-- Exact Order-`r` (Degree-`2r` SoS) Lasserre quadratic form on `H_k(N)`. -/
def quadLasserre (r N : Nat) (μ : List Nat → Int) (v : List Nat → Int) : Int :=
  sumList (subsetsLe N r) (fun I =>
    sumList (subsetsLe N r) (fun J =>
      v I * v J * μ (unionSorted I J)))

/-- Objective sum `∑_{i < N} μ({i})`. -/
def sumObjLasserre (N : Nat) (μ : List Nat → Int) : Int :=
  sumList (List.range N) (fun i => μ [i])

/-- Exact Order-`r` Lasserre feasibility on the `k`-AP hypergraph `H_k(N)` at integer scale `D > 0`. -/
structure FeasibleLasserre (r k N D : Nat) (μ : List Nat → Int) : Prop where
  D_pos : 0 < D
  norm : μ [] = (D : Int)
  kap_zero : ∀ U, U.Pairwise (· < ·) → (∀ x ∈ U, x < N) → U.length ≤ 2 * r →
    hasKAP k U = true → μ U = 0
  psd : ∀ v : List Nat → Int, 0 ≤ quadLasserre r N μ v

/-- Nonnegative Order-`r` Lasserre feasibility `L_r^+(H_k(N))`. -/
structure FeasibleLasserrePos (r k N D : Nat) (μ : List Nat → Int) : Prop
    extends FeasibleLasserre r k N D μ where
  nonneg : ∀ U, 0 ≤ μ U

/-- Every `k`-AP-free subset `A ⊆ [0, N)` induces a rank-1 `FeasibleLasserrePos r k N 1` point
    with objective `|A|`, proving `r_k(N) ≤ L_r^+(H_k(N)) ≤ L_r(H_k(N))` for all `r, k, N`. -/
def indicatorMoment (A : List Nat) (U : List Nat) : Int :=
  if subBool U A then 1 else 0

theorem integral_feasible (r k N : Nat) (A : List Nat)
    (hfree : hasKAP k A = false) :
    FeasibleLasserrePos r k N 1 (indicatorMoment A) := by
  refine ⟨⟨by omega, rfl, ?_, ?_⟩, ?_⟩
  · intro U _ _ _ hkap
    unfold indicatorMoment
    by_cases hsub : subBool U A = true
    · exfalso
      have hU_sub : ∀ x ∈ U, x ∈ A := subBool_eq_true_iff.mp hsub
      unfold hasKAP at hkap
      rw [List.any_eq_true] at hkap
      rcases hkap with ⟨a, ha, hb⟩
      rw [List.any_eq_true] at hb
      rcases hb with ⟨b, hb, hcond⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hA_kap : hasKAP k A = true := by
        unfold hasKAP
        rw [List.any_eq_true]
        refine ⟨a, hU_sub a ha, ?_⟩
        rw [List.any_eq_true]
        refine ⟨b, hU_sub b hb, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨hcond.1, ?_⟩
        unfold hasAPFrom at hcond ⊢
        rw [List.all_eq_true] at hcond ⊢
        intro t ht
        have hmem := List.contains_iff_mem.mp (hcond.2 t ht)
        exact List.contains_iff_mem.mpr (hU_sub _ hmem)
      rw [hA_kap] at hfree; cases hfree
    · simp [hsub]
  · intro v
    unfold quadLasserre indicatorMoment
    have hsplit : ∀ I J,
        (if subBool (unionSorted I J) A then (1 : Int) else 0) =
        (if subBool I A then (1 : Int) else 0) * (if subBool J A then (1 : Int) else 0) := by
      intro I J
      by_cases hI : subBool I A = true <;> by_cases hJ : subBool J A = true
      · have hIJ : subBool (unionSorted I J) A = true := by
          rw [subBool_eq_true_iff]
          intro x hx
          rw [mem_unionSorted_iff] at hx
          rcases hx with hxI | hxJ
          · exact subBool_eq_true_iff.mp hI x hxI
          · exact subBool_eq_true_iff.mp hJ x hxJ
        simp [hI, hJ, hIJ]
      · have hIJ : subBool (unionSorted I J) A = false := by
          cases h : subBool (unionSorted I J) A
          · rfl
          · exfalso; apply hJ
            rw [subBool_eq_true_iff]
            intro x hx
            exact subBool_eq_true_iff.mp h x ((mem_unionSorted_iff I J x).mpr (Or.inr hx))
        simp [hI, hJ, hIJ]
      · have hIJ : subBool (unionSorted I J) A = false := by
          cases h : subBool (unionSorted I J) A
          · rfl
          · exfalso; apply hI
            rw [subBool_eq_true_iff]
            intro x hx
            exact subBool_eq_true_iff.mp h x ((mem_unionSorted_iff I J x).mpr (Or.inl hx))
        simp [hI, hJ, hIJ]
      · have hIJ : subBool (unionSorted I J) A = false := by
          cases h : subBool (unionSorted I J) A
          · rfl
          · exfalso; apply hI
            rw [subBool_eq_true_iff]
            intro x hx
            exact subBool_eq_true_iff.mp h x ((mem_unionSorted_iff I J x).mpr (Or.inl hx))
        simp [hI, hJ, hIJ]
    have hrew : sumList (subsetsLe N r) (fun I =>
        sumList (subsetsLe N r) (fun J =>
          v I * v J * (if subBool (unionSorted I J) A then (1 : Int) else 0))) =
        (sumList (subsetsLe N r) (fun I => v I * (if subBool I A then (1 : Int) else 0))) *
        (sumList (subsetsLe N r) (fun J => v J * (if subBool J A then (1 : Int) else 0))) := by
      have h1 : ∀ I ∈ subsetsLe N r,
          sumList (subsetsLe N r) (fun J =>
            v I * v J * (if subBool (unionSorted I J) A then (1 : Int) else 0)) =
          (v I * (if subBool I A then (1 : Int) else 0)) *
          sumList (subsetsLe N r) (fun J => v J * (if subBool J A then (1 : Int) else 0)) := by
        intro I _
        rw [← sumList_mul_left]
        apply sumList_congr; intro J _
        rw [hsplit I J]; ac_rfl
      rw [sumList_congr h1, sumList_mul_right]
    rw [hrew]
    exact sq_nonneg _
  · intro U; unfold indicatorMoment; split <;> omega

/-! ## Section 3. Exact Arbitrary-Order Integer Walsh Diagonalization (`bern_walsh_diag`) -/

/-- Integer-scaled Bernoulli moment `p^|U| * (p + q)^(2r - |U|)` at denominator `D = (p + q)^(2r)`. -/
def muBern (r : Nat) (p q : Int) (U : List Nat) : Int :=
  p ^ U.length * (p + q) ^ (2 * r - U.length)

/-- Exact integer Walsh transform `vHat S = ∑_{I ∈ B_r(N), S ⊆ I} p^(|I|-|S|) (p+q)^(r-|I|) v_I`. -/
def vHat (r N : Nat) (p q : Int) (v : List Nat → Int) (S : List Nat) : Int :=
  sumList (subsetsLe N r) (fun I =>
    if subBool S I then p ^ (I.length - S.length) * (p + q) ^ (r - I.length) * v I else 0)

/-- At the top level `|S| = r`, `vHat S = v S` identically! -/
theorem vHat_top_level {r N : Nat} (p q : Int) (v : List Nat → Int)
    {S : List Nat} (hS : S ∈ subsetsLe N r) (hlen : S.length = r) :
    vHat r N p q v S = v S := by
  unfold vHat
  have hSspec := mem_subsetsLe_iff.mp hS
  have hcongr : ∀ I ∈ subsetsLe N r,
      (if subBool S I then p ^ (I.length - S.length) * (p + q) ^ (r - I.length) * v I else 0) =
      (if I = S then v I else 0) := by
    intro I hI
    have hIspec := mem_subsetsLe_iff.mp hI
    by_cases hsub : subBool S I = true
    · have hSl : S.Sublist I :=
        (pairwise_sublist_iff_subset hSspec.2.1 hIspec.2.1).mpr (subBool_eq_true_iff.mp hsub)
      have hlenEq : I.length = S.length := by
        have := hSl.length_le; omega
      have hEq : I = S := (hSl.eq_of_length hlenEq.symm).symm
      subst hEq
      have hz : I.length - I.length = 0 := Nat.sub_self _
      have hr : r - I.length = 0 := by omega
      simp [hsub, hz, hr]
    · have hne : I ≠ S := by
        intro hEq; subst hEq; apply hsub
        rw [subBool_eq_true_iff]; intro x hx; exact hx
      simp [hsub, hne]
  rw [sumList_congr hcongr, sumList_single_of_nodup (subsetsLe_nodup N r) hS]

/-- **EXACT ARBITRARY-ORDER INTEGER WALSH DIAGONALIZATION THEOREM:**
    For EVERY `r, N : Nat`, `p, q : Int`, and `v : List Nat → Int`,
      `quadLasserre r N (muBern r p q) v = ∑_{S ∈ B_r(N)} (p * q)^|S| * (vHat r N p q v S)^2`. -/
theorem bern_walsh_diag (r N : Nat) (p q : Int) (v : List Nat → Int) :
    quadLasserre r N (muBern r p q) v =
      sumList (subsetsLe N r) (fun S => (p * q) ^ S.length * (vHat r N p q v S * vHat r N p q v S)) := by
  -- Expand RHS square and swap sums over `S` and `(I, J)`.
  symm
  have h1 : ∀ S ∈ subsetsLe N r,
      (p * q) ^ S.length * (vHat r N p q v S * vHat r N p q v S) =
      sumList (subsetsLe N r) (fun I =>
        sumList (subsetsLe N r) (fun J =>
          if subBool S I && subBool S J then
            (p * q) ^ S.length *
              (p ^ (I.length - S.length) * (p + q) ^ (r - I.length) * v I) *
              (p ^ (J.length - S.length) * (p + q) ^ (r - J.length) * v J)
          else 0)) := by
    intro S _
    unfold vHat
    rw [← sumList_mul_right, ← sumList_mul_left]
    apply sumList_congr; intro I _
    rw [← sumList_mul_left, ← sumList_mul_left]
    apply sumList_congr; intro J _
    by_cases hI : subBool S I = true <;> by_cases hJ : subBool S J = true <;>
      simp [hI, hJ, Int.mul_assoc]
  rw [sumList_congr h1]
  rw [sumList_swap]
  have h2 : ∀ I ∈ subsetsLe N r,
      sumList (subsetsLe N r) (fun S =>
        sumList (subsetsLe N r) (fun J =>
          if subBool S I && subBool S J then
            (p * q) ^ S.length *
              (p ^ (I.length - S.length) * (p + q) ^ (r - I.length) * v I) *
              (p ^ (J.length - S.length) * (p + q) ^ (r - J.length) * v J)
          else 0)) =
      sumList (subsetsLe N r) (fun J =>
        v I * v J * muBern r p q (unionSorted I J)) := by
    intro I hI
    rw [sumList_swap]
    apply sumList_congr; intro J hJ
    have hIspec := mem_subsetsLe_iff.mp hI
    have hJspec := mem_subsetsLe_iff.mp hJ
    let K := interSorted I J
    have hKmem : K ∈ subsetsLe N r := by
      rw [mem_subsetsLe_iff]
      refine ⟨Nat.le_trans (interSorted_length_le_left I J) hIspec.1,
              interSorted_pairwise hIspec.2.1 hJspec.2.1, ?_⟩
      intro x hx
      rw [mem_interSorted_iff hIspec.2.1 hJspec.2.1] at hx
      exact hIspec.2.2 x hx.1
    have hcond_eq : ∀ S ∈ subsetsLe N r,
        (subBool S I && subBool S J) = subBool S K := by
      intro S _
      cases h1 : subBool S I <;> cases h2 : subBool S J <;> cases h3 : subBool S K
      all_goals try rfl
      · exfalso
        have hSK := subBool_eq_true_iff.mp h3
        have : subBool S I = true := subBool_eq_true_iff.mpr fun x hx =>
          ((mem_interSorted_iff hIspec.2.1 hJspec.2.1 x).mp (hSK x hx)).1
        rw [this] at h1; cases h1
      · exfalso
        have hSK := subBool_eq_true_iff.mp h3
        have : subBool S I = true := subBool_eq_true_iff.mpr fun x hx =>
          ((mem_interSorted_iff hIspec.2.1 hJspec.2.1 x).mp (hSK x hx)).1
        rw [this] at h1; cases h1
      · exfalso
        have hSK := subBool_eq_true_iff.mp h3
        have : subBool S J = true := subBool_eq_true_iff.mpr fun x hx =>
          ((mem_interSorted_iff hIspec.2.1 hJspec.2.1 x).mp (hSK x hx)).2
        rw [this] at h2; cases h2
      · exfalso
        have hSI := subBool_eq_true_iff.mp h1
        have hSJ := subBool_eq_true_iff.mp h2
        have : subBool S K = true := subBool_eq_true_iff.mpr fun x hx =>
          (mem_interSorted_iff hIspec.2.1 hJspec.2.1 x).mpr ⟨hSI x hx, hSJ x hx⟩
        rw [this] at h3; cases h3
    have hterm : ∀ S ∈ subsetsLe N r,
        (if subBool S I && subBool S J then
          (p * q) ^ S.length *
            (p ^ (I.length - S.length) * (p + q) ^ (r - I.length) * v I) *
            (p ^ (J.length - S.length) * (p + q) ^ (r - J.length) * v J)
        else 0) =
        (if subBool S K then
          (v I * v J * p ^ (unionSorted I J).length * (p + q) ^ (2 * r - I.length - J.length)) *
            (q ^ S.length * p ^ (K.length - S.length))
        else 0) := by
      intro S hS
      rw [hcond_eq S hS]
      by_cases hSK : subBool S K = true
      · simp only [hSK, ite_true]
        have hSspec := mem_subsetsLe_iff.mp hS
        have hKpw := (mem_subsetsLe_iff.mp hKmem).2.1
        have hSsub : S.Sublist K :=
          (pairwise_sublist_iff_subset hSspec.2.1 hKpw).mpr (subBool_eq_true_iff.mp hSK)
        have hKlen_eq : K.length = (interSorted I J).length := rfl
        have hS_le_K : S.length ≤ K.length := hSsub.length_le
        have hK_le_I : K.length ≤ I.length := interSorted_length_le_left I J
        have hK_le_J : K.length ≤ J.length := by
          have h1 := unionSorted_length_add_interSorted_length I J
          have hI_le_U : I.length ≤ (unionSorted I J).length := by
            rw [unionSorted_comm]; exact length_le_unionSorted_right J I
          omega
        have hUIJ := unionSorted_length_add_interSorted_length I J
        have hpow_pq : (p * q) ^ S.length = p ^ S.length * q ^ S.length := by rw [Int.mul_pow]
        have hpow_p : p ^ S.length * p ^ (I.length - S.length) * p ^ (J.length - S.length) =
            p ^ (unionSorted I J).length * p ^ (K.length - S.length) := by
          rw [← Int.pow_add, ← Int.pow_add, ← Int.pow_add]
          congr 1; omega
        have hpow_r : (p + q) ^ (r - I.length) * (p + q) ^ (r - J.length) =
            (p + q) ^ (2 * r - I.length - J.length) := by
          rw [← Int.pow_add]
          congr 1; have := hIspec.1; have := hJspec.1; omega
        calc
          (p * q) ^ S.length *
              (p ^ (I.length - S.length) * (p + q) ^ (r - I.length) * v I) *
              (p ^ (J.length - S.length) * (p + q) ^ (r - J.length) * v J)
            = v I * v J * (p ^ S.length * p ^ (I.length - S.length) * p ^ (J.length - S.length)) *
              ((p + q) ^ (r - I.length) * (p + q) ^ (r - J.length)) * q ^ S.length := by
                rw [hpow_pq]; ac_rfl
          _ = v I * v J * (p ^ (unionSorted I J).length * p ^ (K.length - S.length)) *
              (p + q) ^ (2 * r - I.length - J.length) * q ^ S.length := by
                rw [hpow_p, hpow_r]
          _ = (v I * v J * p ^ (unionSorted I J).length * (p + q) ^ (2 * r - I.length - J.length)) *
              (q ^ S.length * p ^ (K.length - S.length)) := by ac_rfl
      · simp [hSK]
    rw [sumList_congr hterm, sumList_sublists_indicator hKmem, sumList_mul_left,
        powerList_binomial_sum]
    unfold muBern
    have hKlen_eq2 : K.length = (interSorted I J).length := rfl
    have hUIJ := unionSorted_length_add_interSorted_length I J
    have hUle : (unionSorted I J).length ≤ 2 * r := by
      have := hIspec.1; have := hJspec.1; omega
    have hpow_comb : (p + q) ^ (2 * r - I.length - J.length) * (p + q) ^ K.length =
        (p + q) ^ (2 * r - (unionSorted I J).length) := by
      rw [← Int.pow_add]
      congr 1; have := hIspec.1; have := hJspec.1; omega
    calc
      v I * v J * p ^ (unionSorted I J).length * (p + q) ^ (2 * r - I.length - J.length) *
          (p + q) ^ K.length
        = v I * v J * p ^ (unionSorted I J).length *
          ((p + q) ^ (2 * r - I.length - J.length) * (p + q) ^ K.length) := by ac_rfl
      _ = v I * v J * (p ^ (unionSorted I J).length * (p + q) ^ (2 * r - (unionSorted I J).length)) := by
          rw [hpow_comb]; ac_rfl
  rw [sumList_congr h2]
  rfl

/-! ## Section 4. Universal Even Half-Degree Theorem (`k = 2r ≥ 4`, ALL `r ≥ 2`, ALL `N`) -/

/-- Exact truncated Bernoulli moment on `H_k(N)`. -/
def muTrunc (r k : Nat) (p q : Int) (U : List Nat) : Int :=
  if hasKAP k U then 0 else muBern r p q U

theorem hasKAP_false_of_length_lt {k : Nat} {U : List Nat}
    (_hU : U.Pairwise (· < ·)) (hlt : U.length < k) :
    hasKAP k U = false := by
  cases h : hasKAP k U
  · rfl
  · exfalso
    unfold hasKAP at h
    rw [List.any_eq_true] at h
    rcases h with ⟨a, _, hb⟩
    rw [List.any_eq_true] at hb
    rcases hb with ⟨b, _, hcond⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    unfold hasAPFrom at hcond
    rw [List.all_eq_true] at hcond
    -- The `k` elements `a + t * (b - a)` for `t ∈ List.range k` are distinct and in `U`.
    have hmap_nodup : ((List.range k).map (fun t => a + t * (b - a))).Nodup := by
      have hd : 0 < b - a := by omega
      have hinj : ∀ t1 t2, a + t1 * (b - a) = a + t2 * (b - a) → t1 = t2 := by
        intro t1 t2 heq
        have h1 : t1 * (b - a) = t2 * (b - a) := by omega
        exact Nat.eq_of_mul_eq_mul_right hd h1
      have hgen : ∀ L : List Nat, L.Nodup → (L.map (fun t => a + t * (b - a))).Nodup := by
        intro L
        induction L with
        | nil => intro _; exact List.nodup_nil
        | cons x xs ih =>
          intro hn; rw [List.nodup_cons] at hn
          rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih hn.2⟩
          intro hm; rw [List.mem_map] at hm
          rcases hm with ⟨y, hy, heq⟩
          have := hinj y x heq; subst this; exact hn.1 hy
      exact hgen (List.range k) List.nodup_range
    have hsub : ∀ x ∈ (List.range k).map (fun t => a + t * (b - a)), x ∈ U := by
      intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨t, ht, rfl⟩
      exact List.contains_iff_mem.mp (hcond.2 t ht)
    -- Any Nodup list whose elements all lie in `U` has length ≤ `U.length`.
    have hle : ∀ (A B : List Nat), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
      intro A
      induction A with
      | nil => intro _ _ _; exact Nat.zero_le _
      | cons x xs ih =>
        intro B hn hAB
        rw [List.nodup_cons] at hn
        have hxB : x ∈ B := hAB x (List.mem_cons_self ..)
        have hxsE : ∀ y ∈ xs, y ∈ B.erase x := by
          intro y hy
          have hyB := hAB y (List.mem_cons_of_mem x hy)
          have hne : y ≠ x := fun h => hn.1 (h ▸ hy)
          exact (List.mem_erase_of_ne hne).mpr hyB
        have hlenE : (B.erase x).length + 1 = B.length := by
          have := List.length_erase_of_mem hxB
          have hpos : 0 < B.length := List.length_pos_of_mem hxB
          omega
        have := ih (B.erase x) hn.2 hxsE
        simp only [List.length_cons]; omega
    have hlen_le := hle _ U hmap_nodup hsub
    simp only [List.length_map, List.length_range] at hlen_le
    omega

/-- Elementary integer bound: `2 * x * y ≤ x * x + y * y`. -/
theorem two_mul_le_sq_add_sq (x y : Int) : 2 * (x * y) ≤ x * x + y * y := by
  have h := sq_nonneg (x - y)
  have hexp : (x - y) * (x - y) = x * x + y * y - 2 * (x * y) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y x]; omega
  omega

/-- Elementary integer bound: `-(x * x + y * y) ≤ 2 * (x * y)`. -/
theorem neg_sq_add_sq_le_two_mul (x y : Int) : -(x * x + y * y) ≤ 2 * (x * y) := by
  have h := sq_nonneg (x + y)
  have hexp : (x + y) * (x + y) = x * x + y * y + 2 * (x * y) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x]; omega
  omega

/-- **KEY COMBINATORIAL DEGREE BOUND FOR `2r`-APs:**
    Given ANY strictly-sorted `r`-element set `I` (`r ≥ 2`), the number of strictly-sorted `r`-element
    sets `J ⊆ [0, N)` such that `I ∪ J` has length `2r` and is a `2r`-AP is AT MOST `(r + 1) * (r + 2) / 2`!
    Proof: Let `a = I[0]` (min) and `b = I[r - 1]` (max). In any `2r`-AP `{s + t * d : 0 ≤ t < 2r}`
    containing `I`, `a = s + i * d` and `b = s + j * d` for unique positions `0 ≤ i < j < 2r` with
    `j - i ≥ r - 1` (since `I` has `r` elements between `a` and `b` inclusive!).
    Once `(i, j)` is chosen, `d = (b - a) / (j - i)` and `s = a - i * d` determine the ENTIRE `2r`-AP
    `P`, and hence `J = P \ I` uniquely!
    The number of pairs `(i, j)` with `0 ≤ i < j < 2r` and `j - i ≥ r - 1` is EXACTLY
    `∑_{gap = r - 1}^{2r - 1} (2r - gap) = ∑_{t = 1}^{r + 1} t = (r + 1) * (r + 2) / 2`! -/
def evenAPPairs (r : Nat) : List (Nat × Nat) :=
  (List.range (2 * r)).flatMap (fun i =>
    (List.range (2 * r)).filterMap (fun j =>
      if i + (r - 1) ≤ j then some (i, j) else none))

/-- Candidate `2r`-AP complement `J = P \ I` reconstructed from `(i, j)` and `a = head(I), b = last(I)`. -/
def candEvenComp (r : Nat) (I : List Nat) (ij : Nat × Nat) : List Nat :=
  match I with
  | [] => []
  | a :: rest =>
    let b := rest.getLastD a
    let gap := ij.2 - ij.1
    if gap = 0 then []
    else
      let d := (b - a) / gap
      let s := a - ij.1 * d
      diffSorted ((List.range (2 * r)).map (fun t => s + t * d)) I

theorem evenAPPairs_length (r : Nat) (hr : 2 ≤ r) :
    (evenAPPairs r).length = (r + 1) * (r + 2) / 2 := by
  unfold evenAPPairs
  -- Compute exact length of `flatMap`: for each `i < 2r`, count `j < 2r` with `i + (r - 1) ≤ j`.
  have hrow : ∀ M c : Nat,
      ((List.range M).filterMap (fun j => if c ≤ j then some (0, j) else none)).length = M - c := by
    intro M c
    induction M with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.filterMap_append, List.length_append, ih]
      simp only [List.filterMap_cons, List.filterMap_nil]
      by_cases h : c ≤ m
      · simp [h]; omega
      · simp [h]; omega
  have hrow' : ∀ i : Nat,
      ((List.range (2 * r)).filterMap (fun j => if i + (r - 1) ≤ j then some (i, j) else none)).length =
      2 * r - (i + (r - 1)) := by
    intro i
    have hmap : ∀ (L : List Nat),
        (L.filterMap (fun j => if i + (r - 1) ≤ j then some (i, j) else none)).length =
        (L.filterMap (fun j => if i + (r - 1) ≤ j then some (0, j) else none)).length := by
      intro L
      induction L with
      | nil => rfl
      | cons x xs ih =>
        by_cases h : i + (r - 1) ≤ x <;> simp [h, ih]
    rw [hmap, hrow]
  -- Sum `2r - (i + (r - 1))` for `i = 0 .. 2r - 1`: nonzero for `i = 0 .. r`, giving `(r+1) + r + ... + 1`!
  have hflat : ∀ (L : List Nat) (f : Nat → List (Nat × Nat)),
      (L.flatMap f).length = (L.map (fun x => (f x).length)).sum := by
    intro L f
    induction L with
    | nil => rfl
    | cons x xs ih => simp [List.flatMap_cons, ih]
  rw [hflat]
  have hsum_eq : ∀ M,
      ((List.range M).map (fun i =>
        ((List.range (2 * r)).filterMap (fun j => if i + (r - 1) ≤ j then some (i, j) else none)).length)).sum =
      ((List.range M).map (fun i => 2 * r - (i + (r - 1)))).sum := by
    intro M
    congr 1; apply List.map_congr_left; intro i _; exact hrow' i
  rw [hsum_eq]
  have hsplit : 2 * r = (r + 1) + (r - 1) := by omega
  have h1 : ((List.range (2 * r)).map (fun i => 2 * r - (i + (r - 1)))).sum =
      ((List.range (r + 1)).map (fun i => 2 * r - (i + (r - 1)))).sum +
      ((List.range (r - 1)).map (fun x => 2 * r - (r + 1 + x + (r - 1)))).sum := by
    conv => lhs; arg 1; arg 2; rw [hsplit]
    rw [List.range_add, List.map_append, List.sum_append, List.map_map]
    rfl
  rw [h1]
  have htail : ((List.range (r - 1)).map (fun x => 2 * r - (r + 1 + x + (r - 1)))).sum = 0 := by
    have h0 : ∀ L : List Nat, (∀ x ∈ L, x = 0) → L.sum = 0 := by
      intro L
      induction L with
      | nil => intro _; rfl
      | cons y ys ih =>
        intro hy; simp only [List.sum_cons]
        rw [hy y (List.mem_cons_self ..), ih (fun z hz => hy z (List.mem_cons_of_mem y hz))]
    apply h0; intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨y, _, rfl⟩; omega
  rw [htail, Nat.add_zero]
  -- Now prove `2 * ∑_{i=0}^{k-1} (k - i) = k * (k + 1)` by induction on `k`!
  have htri : ∀ k : Nat, 2 * ((List.range k).map (fun i => k - i)).sum = k * (k + 1) := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      have hshift : ((List.range m).map (fun i => m + 1 - i)).sum =
          ((List.range m).map (fun i => m - i)).sum + m := by
        have hstep : ∀ n, n ≤ m →
            ((List.range n).map (fun i => m + 1 - i)).sum =
            ((List.range n).map (fun i => m - i)).sum + n := by
          intro n hn
          induction n with
          | zero => simp
          | succ t iht =>
            rw [List.range_succ, List.map_append, List.map_append, List.sum_append, List.sum_append]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
            have := iht (by omega)
            omega
        exact hstep m (Nat.le_refl m)
      rw [hshift]
      have h1m : m + 1 - m = 1 := by omega
      rw [h1m]
      have hmul : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by
        have h2 : m + 1 + 1 = m + 2 := rfl
        rw [h2, Nat.mul_add, Nat.mul_comm (m + 1) m, Nat.mul_comm (m + 1) 2]
      omega
  have hcongr : ((List.range (r + 1)).map (fun i => 2 * r - (i + (r - 1)))).sum =
      ((List.range (r + 1)).map (fun i => (r + 1) - i)).sum := by
    congr 1; apply List.map_congr_left; intro i hi
    rw [List.mem_range] at hi; omega
  rw [hcongr]
  have h2 := htri (r + 1)
  have heq2 : (r + 1) * (r + 1 + 1) = (r + 1) * (r + 2) := rfl
  rw [heq2] at h2
  omega

/-- Helper: `diffSorted P I` contains `z` iff `z ∈ P ∧ z ∉ I` (when `P` and `I` are strictly sorted). -/
theorem mem_diffSorted_iff {xs ys : List Nat}
    (hxs : xs.Pairwise (· < ·)) (hys : ys.Pairwise (· < ·)) (z : Nat) :
    z ∈ diffSorted xs ys ↔ z ∈ xs ∧ z ∉ ys := by
  induction xs generalizing ys with
  | nil => simp [diffSorted]
  | cons x xs ihx =>
    rw [List.pairwise_cons] at hxs
    induction ys with
    | nil => simp [diffSorted]
    | cons y ys ihy =>
      rw [List.pairwise_cons] at hys
      unfold diffSorted
      by_cases hxy : x < y
      · simp only [hxy, ite_true, List.mem_cons, ihx hxs.2 (List.pairwise_cons.mpr hys)]
        constructor
        · rintro (hzx | ⟨hz1, hz2⟩)
          · refine ⟨Or.inl hzx, ?_⟩
            intro hm; rcases hm with heq | h'
            · omega
            · have := hys.1 z h'; omega
          · exact ⟨Or.inr hz1, hz2⟩
        · rintro ⟨hzx | hz1, hz2⟩
          · exact Or.inl hzx
          · exact Or.inr ⟨hz1, hz2⟩
      · by_cases hyx : y < x
        · simp only [hxy, hyx, ite_false, ite_true, ihy hys.2, List.mem_cons]
          constructor
          · rintro ⟨hz1, hz2⟩
            refine ⟨hz1, ?_⟩
            intro hm; rcases hm with hzy | h'
            · rcases hz1 with hzx | h''
              · omega
              · have := hxs.1 z h''; omega
            · exact hz2 h'
          · rintro ⟨hz1, hz2⟩
            exact ⟨hz1, fun h => hz2 (Or.inr h)⟩
        · have heq : x = y := by omega
          subst heq
          simp only [hxy, ite_false, List.mem_cons, ihx hxs.2 hys.2]
          constructor
          · rintro ⟨hz1, hz2⟩
            refine ⟨Or.inr hz1, ?_⟩
            intro hm; rcases hm with hzx | h'
            · have := hxs.1 z hz1; omega
            · exact hz2 h'
          · rintro ⟨hzx | hz1, hz2⟩
            · exact absurd (Or.inl hzx) hz2
            · exact ⟨hz1, fun h => hz2 (Or.inr h)⟩

theorem diffSorted_pairwise {xs ys : List Nat}
    (hxs : xs.Pairwise (· < ·)) (hys : ys.Pairwise (· < ·)) :
    (diffSorted xs ys).Pairwise (· < ·) := by
  induction xs generalizing ys with
  | nil => simp [diffSorted]
  | cons x xs ihx =>
    rw [List.pairwise_cons] at hxs
    induction ys with
    | nil => simpa [diffSorted] using List.pairwise_cons.mpr hxs
    | cons y ys ihy =>
      rw [List.pairwise_cons] at hys
      unfold diffSorted
      by_cases hxy : x < y
      · simp only [hxy, ite_true, List.pairwise_cons]
        refine ⟨?_, ihx hxs.2 (List.pairwise_cons.mpr hys)⟩
        intro z hz
        rw [mem_diffSorted_iff hxs.2 (List.pairwise_cons.mpr hys)] at hz
        exact hxs.1 z hz.1
      · by_cases hyx : y < x
        · simp only [hxy, hyx, ite_false, ite_true]
          exact ihy hys.2
        · simp only [hxy, hyx, ite_false]
          exact ihx hxs.2 hys.2

/-- Two strictly sorted lists with the same membership predicate are equal. -/
theorem eq_of_pairwise_mem_iff {A B : List Nat}
    (hA : A.Pairwise (· < ·)) (hB : B.Pairwise (· < ·))
    (hiff : ∀ x, x ∈ A ↔ x ∈ B) : A = B := by
  have h1 : A.Sublist B := (pairwise_sublist_iff_subset hA hB).mpr (fun x hx => (hiff x).mp hx)
  have h2 : B.Sublist A := (pairwise_sublist_iff_subset hB hA).mpr (fun x hx => (hiff x).mpr hx)
  exact h1.eq_of_length (Nat.le_antisymm h1.length_le h2.length_le)

theorem getLastD_cons_eq_getLast {α : Type} (a c : α) (cs : List α) :
    (c :: cs).getLastD a = (c :: cs).getLast (List.cons_ne_nil c cs) := by
  simp only [List.getLastD]

/-- Every disjoint `r`-set `J` completing `I` (`|I| = r ≥ 2`) to a `2r`-AP appears in
    `(evenAPPairs r).map (candEvenComp r I)`! -/
theorem even_ap_comp_mem_candidates {r N : Nat} (hr : 2 ≤ r)
    {I J : List Nat} (hI : I ∈ subsetsOfSize N r) (hJ : J ∈ subsetsOfSize N r)
    (hkap : hasKAP (2 * r) (unionSorted I J) = true) :
    J ∈ (evenAPPairs r).map (candEvenComp r I) := by
  have hIspec := mem_subsetsOfSize_iff.mp hI
  have hJspec := mem_subsetsOfSize_iff.mp hJ
  have hUpw := unionSorted_pairwise hIspec.2.1 hJspec.2.1
  -- Since `|I ∪ J| ≤ 2r` and `hasKAP (2r) (I ∪ J)`, we must have `|I ∪ J| = 2r`, `I ∩ J = ∅`,
  -- and `I ∪ J` IS the exact `2r`-AP `P = [s + t * d | t < 2r]`!
  have hUlen_le : (unionSorted I J).length ≤ 2 * r := by
    have := unionSorted_length_add_interSorted_length I J
    omega
  have hUlen_ge : 2 * r ≤ (unionSorted I J).length := by
    by_cases hlt : (unionSorted I J).length < 2 * r
    · have := hasKAP_false_of_length_lt hUpw hlt
      rw [this] at hkap; cases hkap
    · omega
  have hUlen : (unionSorted I J).length = 2 * r := Nat.le_antisymm hUlen_le hUlen_ge
  have hInter_empty : interSorted I J = [] := by
    have := unionSorted_length_add_interSorted_length I J
    have h0 : (interSorted I J).length = 0 := by omega
    exact List.eq_nil_of_length_eq_zero h0
  -- Extract the `2r`-AP `(s, d)` inside `U = unionSorted I J`
  unfold hasKAP at hkap
  rw [List.any_eq_true] at hkap
  rcases hkap with ⟨s, _, hb⟩
  rw [List.any_eq_true] at hb
  rcases hb with ⟨b0, _, hcond⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  let d := b0 - s
  have hd : 0 < d := by omega
  let P := (List.range (2 * r)).map (fun t => s + t * d)
  have hPpw : P.Pairwise (· < ·) := by
    have hgen : ∀ M, ((List.range M).map (fun t => s + t * d)).Pairwise (· < ·) := by
      intro M
      induction M with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.pairwise_append]
        refine ⟨ih, List.pairwise_singleton _ _, ?_⟩
        intro x hx y hy
        rw [List.mem_map] at hx; rcases hx with ⟨t, ht, rfl⟩
        rw [List.mem_range] at ht; rw [List.mem_singleton] at hy; subst hy
        have : t * d < m * d := Nat.mul_lt_mul_of_pos_right ht hd
        omega
    exact hgen (2 * r)
  have hP_sub_U : ∀ x ∈ P, x ∈ unionSorted I J := by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨t, ht, rfl⟩
    unfold hasAPFrom at hcond
    rw [List.all_eq_true] at hcond
    exact List.contains_iff_mem.mp (hcond.2 t ht)
  have hP_eq_U : P = unionSorted I J := by
    have hsub := (pairwise_sublist_iff_subset hPpw hUpw).mpr hP_sub_U
    have hPlen : P.length = 2 * r := by simp [P]
    exact hsub.eq_of_length (by omega)
  -- `I` is non-empty (`r ≥ 2`), let `I = a :: rest`, `b = rest.getLastD a`.
  cases hIeq : I with
  | nil => rw [hIeq] at hIspec; simp at hIspec; omega
  | cons a rest =>
    let b := rest.getLastD a
    have ha_in_I : a ∈ I := by rw [hIeq]; exact List.mem_cons_self ..
    have hb_in_I : b ∈ I := by
      rw [hIeq]
      cases hrest : rest with
      | nil => simp [b, hrest]
      | cons c cs =>
        have hgl := getLastD_cons_eq_getLast a c cs
        simp only [b, hrest, hgl]
        exact List.mem_cons_of_mem a (List.getLast_mem (List.cons_ne_nil c cs))
    have ha_in_P : a ∈ P := by rw [hP_eq_U, mem_unionSorted_iff]; exact Or.inl ha_in_I
    have hb_in_P : b ∈ P := by rw [hP_eq_U, mem_unionSorted_iff]; exact Or.inl hb_in_I
    rw [List.mem_map] at ha_in_P hb_in_P
    rcases ha_in_P with ⟨i, hi, ha_eq⟩
    rcases hb_in_P with ⟨j, hj, hb_eq⟩
    rw [List.mem_range] at hi hj
    -- Every element of `I` lies in `[a, b]`, so its index `t` in `P` satisfies `i ≤ t ≤ j`!
    -- Since `I` has `r` distinct elements, `j - i ≥ r - 1`!
    have ha_le : ∀ x ∈ I, a ≤ x := by
      intro x hx
      rw [hIeq] at hx
      rcases List.mem_cons.mp hx with hxa | hxt
      · omega
      · have hpw := hIspec.2.1; rw [hIeq, List.pairwise_cons] at hpw
        exact Nat.le_of_lt (hpw.1 x hxt)
    have hle_b : ∀ x ∈ I, x ≤ b := by
      intro x hx
      rw [hIeq] at hx
      cases hrest : rest with
      | nil =>
        rw [hrest] at hx
        rcases List.mem_cons.mp hx with hxa | hc
        · simp [b, hrest]; omega
        · cases hc
      | cons c cs =>
        have hne : (c :: cs) ≠ [] := List.cons_ne_nil _ _
        have hgl : b = (c :: cs).getLast hne := by
          simpa [b, hrest] using getLastD_cons_eq_getLast a c cs
        have hpw := hIspec.2.1; rw [hIeq, hrest] at hpw
        -- Every element of `a :: c :: cs` is ≤ its last element
        have hlast_ge : ∀ (L : List Nat) (hneL : L ≠ []), L.Pairwise (· < ·) →
            ∀ z ∈ L, z ≤ L.getLast hneL := by
          intro L hneL hpwL z hz
          have hdrop := my_dropLast_append_getLast L hneL
          rw [← hdrop] at hpwL hz
          rw [List.pairwise_append] at hpwL
          rcases List.mem_append.mp hz with h1 | h2
          · exact Nat.le_of_lt (hpwL.2.2 z h1 _ (List.mem_singleton_self _))
          · rw [List.mem_singleton] at h2; omega
        have hne_all : (a :: c :: cs) ≠ [] := List.cons_ne_nil _ _
        have hlast_eq : (a :: c :: cs).getLast hne_all = (c :: cs).getLast hne := by
          simp [List.getLast_cons hne]
        rw [hgl, ← hlast_eq]
        rw [hrest] at hx
        exact hlast_ge (a :: c :: cs) hne_all hpw x hx
    -- Count: `I` maps injectively into `[i, j]` of size `j - i + 1`, so `r ≤ j - i + 1`!
    have hI_in_seg : ∀ x ∈ I, x ∈ (List.range (j + 1 - i)).map (fun u => s + (i + u) * d) := by
      intro x hx
      have hxP : x ∈ P := by rw [hP_eq_U, mem_unionSorted_iff]; exact Or.inl hx
      rw [List.mem_map] at hxP
      rcases hxP with ⟨t, _, rfl⟩
      have h1 : a ≤ s + t * d := ha_le _ hx
      have h2 : s + t * d ≤ b := hle_b _ hx
      have hit : i ≤ t := by
        by_cases hlt : t < i
        · have : t * d < i * d := Nat.mul_lt_mul_of_pos_right hlt hd; omega
        · omega
      have htj : t ≤ j := by
        by_cases hlt : j < t
        · have : j * d < t * d := Nat.mul_lt_mul_of_pos_right hlt hd; omega
        · omega
      rw [List.mem_map]
      refine ⟨t - i, List.mem_range.mpr (by omega), ?_⟩
      congr 1; congr 1; omega
    have hle_len : ∀ (A B : List Nat), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
      intro A
      induction A with
      | nil => intro _ _ _; exact Nat.zero_le _
      | cons x xs ih =>
        intro B hn hAB
        rw [List.nodup_cons] at hn
        have hxB := hAB x (List.mem_cons_self ..)
        have hxsE : ∀ y ∈ xs, y ∈ B.erase x := fun y hy =>
          (List.mem_erase_of_ne (fun h => by subst h; exact hn.1 hy)).mpr (hAB y (List.mem_cons_of_mem x hy))
        have hlenE : (B.erase x).length + 1 = B.length := by
          have := List.length_erase_of_mem hxB
          have := List.length_pos_of_mem hxB; omega
        have := ih (B.erase x) hn.2 hxsE
        simp only [List.length_cons]; omega
    have hcard := hle_len I _ (pairwise_lt_nodup hIspec.2.1) hI_in_seg
    simp only [List.length_map, List.length_range] at hcard
    have hgap : i + (r - 1) ≤ j := by omega
    -- Therefore `(i, j) ∈ evenAPPairs r` and `candEvenComp r I (i, j) = J`!
    have hij_mem : (i, j) ∈ evenAPPairs r := by
      unfold evenAPPairs
      rw [List.mem_flatMap]
      refine ⟨i, List.mem_range.mpr hi, ?_⟩
      rw [List.mem_filterMap]
      exact ⟨j, List.mem_range.mpr hj, by simp [hgap]⟩
    rw [List.mem_map]
    refine ⟨(i, j), hij_mem, ?_⟩
    -- Show `candEvenComp r I (i, j) = J`!
    unfold candEvenComp
    have hgap_pos : j - i ≠ 0 := by omega
    have hd_rec : (b - a) / (j - i) = d := by
      have hba : b - a = (j - i) * d := by
        rw [← ha_eq, ← hb_eq]
        have : i * d ≤ j * d := Nat.mul_le_mul_right d (by omega)
        have hsub : j * d - i * d = (j - i) * d := (Nat.sub_mul j i d).symm
        omega
      rw [hba, Nat.mul_div_right d (by omega)]
    have hs_rec : a - i * d = s := by omega
    simp only [hgap_pos, ite_false]
    change diffSorted ((List.range (2 * r)).map (fun t => (a - i * ((b - a) / (j - i))) + t * ((b - a) / (j - i)))) (a :: rest) = J
    rw [hd_rec, hs_rec, ← hIeq]
    change diffSorted P I = J
    apply eq_of_pairwise_mem_iff (diffSorted_pairwise hPpw hIspec.2.1) hJspec.2.1
    intro z
    rw [mem_diffSorted_iff hPpw hIspec.2.1, hP_eq_U, mem_unionSorted_iff]
    constructor
    · rintro ⟨hzI | hzJ, hnotI⟩
      · exact absurd hzI hnotI
      · exact hzJ
    · intro hzJ
      refine ⟨Or.inr hzJ, ?_⟩
      intro hzI
      have hIn : z ∈ interSorted I J :=
        (mem_interSorted_iff hIspec.2.1 hJspec.2.1 z).mpr ⟨hzI, hzJ⟩
      rw [hInter_empty] at hIn; cases hIn

/-- Count of `J ∈ subsetsOfSize N r` forming a `2r`-AP with `I` is `≤ (r + 1) * (r + 2) / 2`! -/
theorem even_ap_degree_le {r N : Nat} (hr : 2 ≤ r) {I : List Nat} (hI : I ∈ subsetsOfSize N r) :
    ((subsetsOfSize N r).filter (fun J => hasKAP (2 * r) (unionSorted I J))).length ≤
      (r + 1) * (r + 2) / 2 := by
  have hnod : ((subsetsOfSize N r).filter (fun J => hasKAP (2 * r) (unionSorted I J))).Nodup :=
    (subsetsOfSize_nodup N r).filter _
  have hsub : ∀ J ∈ (subsetsOfSize N r).filter (fun J => hasKAP (2 * r) (unionSorted I J)),
      J ∈ (evenAPPairs r).map (candEvenComp r I) := by
    intro J hJ
    rw [List.mem_filter] at hJ
    exact even_ap_comp_mem_candidates hr hI hJ.1 hJ.2
  have hle : ∀ (A B : List (List Nat)), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
    intro A
    induction A with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons x xs ih =>
      intro B hn hAB
      rw [List.nodup_cons] at hn
      have hxB := hAB x (List.mem_cons_self ..)
      have hxsE : ∀ y ∈ xs, y ∈ B.erase x := fun y hy =>
        (List.mem_erase_of_ne (fun h => by subst h; exact hn.1 hy)).mpr (hAB y (List.mem_cons_of_mem x hy))
      have hlenE : (B.erase x).length + 1 = B.length := by
        have := List.length_erase_of_mem hxB
        have := List.length_pos_of_mem hxB; omega
      have := ih (B.erase x) hn.2 hxsE
      simp only [List.length_cons]; omega
  have h1 := hle _ _ hnod hsub
  rw [List.length_map, evenAPPairs_length r hr] at h1
  exact h1

/-- **MAIN THEOREM 1 (UNIVERSAL HALF-DEGREE EVEN-`k` LASSERRE LINEAR BLINDNESS):**
    For EVERY `r ≥ 2`, EVERY `N : Nat`, and EVERY `p, q : Nat` with `p + q > 0` and
    `q^r ≥ ((r + 1) * (r + 2) / 2) * p^r`, the truncated Bernoulli moment `muTrunc r (2 * r) p q`
    is feasible for `L_r^+(H_{2r}(N))` at denominator `D = (p + q)^(2r)` with objective
    `(p + q) * sumObj = p * N * D`, i.e.:
      `L_r(H_{2r}(N)) ≥ L_r^+(H_{2r}(N)) ≥ (p / (p + q)) * N`! -/
theorem lasserre_even_half_degree_all_r_N (r N p q : Nat) (hr : 2 ≤ r) (hpq : 0 < p + q)
    (hdom : ((r + 1) * (r + 2) / 2) * p ^ r ≤ q ^ r) :
    FeasibleLasserrePos r (2 * r) N ((p + q) ^ (2 * r)) (muTrunc r (2 * r) (p : Int) (q : Int)) ∧
    ((p : Int) + (q : Int)) * sumObjLasserre N (muTrunc r (2 * r) (p : Int) (q : Int)) =
      (p : Int) * (N : Int) * (((p + q) ^ (2 * r) : Nat) : Int) := by
  let pI : Int := (p : Int)
  let qI : Int := (q : Int)
  let D : Nat := (p + q) ^ (2 * r)
  have hDpos : 0 < D := Nat.pow_pos hpq
  have hp_nn : 0 ≤ pI := Int.natCast_nonneg p
  have hq_nn : 0 ≤ qI := Int.natCast_nonneg q
  have hpq_nn : 0 ≤ pI + qI := by omega
  have hmu_nn : ∀ U, 0 ≤ muTrunc r (2 * r) pI qI U := by
    intro U; unfold muTrunc muBern
    split
    · exact Int.le_refl 0
    · exact Int.mul_nonneg (int_pow_nonneg hp_nn _) (int_pow_nonneg hpq_nn _)
  have hnorm : muTrunc r (2 * r) pI qI [] = (D : Int) := by
    have hno : hasKAP (2 * r) [] = false :=
      hasKAP_false_of_length_lt List.Pairwise.nil (by simp; omega)
    unfold muTrunc muBern
    simp only [hno, Bool.false_eq_true, ite_false, List.length_nil, Int.pow_zero, Int.one_mul,
      Nat.sub_zero]
    change (pI + qI) ^ (2 * r) = (((p + q) ^ (2 * r) : Nat) : Int)
    rw [← Int.natCast_add, Int.natCast_pow]
  have hobj : (pI + qI) * sumObjLasserre N (muTrunc r (2 * r) pI qI) =
      pI * (N : Int) * (D : Int) := by
    unfold sumObjLasserre
    have h1 : ∀ i ∈ List.range N, muTrunc r (2 * r) pI qI [i] = pI * (pI + qI) ^ (2 * r - 1) := by
      intro i _
      have hno : hasKAP (2 * r) [i] = false :=
        hasKAP_false_of_length_lt (List.pairwise_singleton _ _) (by simp; omega)
      unfold muTrunc muBern
      simp [hno, Int.pow_one]
    rw [sumList_congr h1, sumList_const, List.length_range]
    have hpow : (pI + qI) * (pI + qI) ^ (2 * r - 1) = (D : Int) := by
      have h2r : 2 * r = (2 * r - 1) + 1 := by omega
      change (pI + qI) * (pI + qI) ^ (2 * r - 1) = (((p + q) ^ (2 * r) : Nat) : Int)
      rw [← Int.natCast_add, Int.natCast_pow]
      conv => rhs; arg 2; rw [h2r]
      rw [Int.pow_succ, Int.mul_comm]
    calc
      (pI + qI) * ((N : Int) * (pI * (pI + qI) ^ (2 * r - 1)))
        = pI * (N : Int) * ((pI + qI) * (pI + qI) ^ (2 * r - 1)) := by ac_rfl
      _ = pI * (N : Int) * (D : Int) := by rw [hpow]
  refine ⟨⟨⟨hDpos, hnorm, ?_, ?_⟩, hmu_nn⟩, hobj⟩
  · intro U _ _ _ hkap
    unfold muTrunc; simp [hkap]
  · intro v
    -- Write `quadLasserre r N muTrunc v = quadLasserre r N muBern v - A_2rAP(v)`
    have hdecomp : quadLasserre r N (muTrunc r (2 * r) pI qI) v =
        quadLasserre r N (muBern r pI qI) v -
        pI ^ (2 * r) * sumList (subsetsOfSize N r) (fun I =>
          sumList (subsetsOfSize N r) (fun J =>
            if hasKAP (2 * r) (unionSorted I J) then v I * v J else 0)) := by
      unfold quadLasserre
      have hsub : sumList (subsetsLe N r) (fun I =>
          sumList (subsetsLe N r) (fun J =>
            v I * v J * muTrunc r (2 * r) pI qI (unionSorted I J))) =
          sumList (subsetsLe N r) (fun I =>
            sumList (subsetsLe N r) (fun J =>
              v I * v J * muBern r pI qI (unionSorted I J))) -
          sumList (subsetsLe N r) (fun I =>
            sumList (subsetsLe N r) (fun J =>
              if hasKAP (2 * r) (unionSorted I J) then
                v I * v J * muBern r pI qI (unionSorted I J)
              else 0)) := by
        rw [← sumList_sub]
        apply sumList_congr; intro I _
        rw [← sumList_sub]
        apply sumList_congr; intro J _
        unfold muTrunc
        by_cases hkap : hasKAP (2 * r) (unionSorted I J) = true <;> simp [hkap]
      rw [hsub]
      congr 1
      -- Only `|I| = r` and `|J| = r` can have `hasKAP (2r) (I ∪ J) = true`!
      have htop : ∀ L : List (List Nat), (∀ I ∈ L, I.Pairwise (· < ·) ∧ I.length ≤ r) →
          sumList (subsetsLe N r) (fun I =>
            sumList (subsetsLe N r) (fun J =>
              if hasKAP (2 * r) (unionSorted I J) then
                v I * v J * muBern r pI qI (unionSorted I J)
              else 0)) =
          pI ^ (2 * r) * sumList (subsetsOfSize N r) (fun I =>
            sumList (subsetsOfSize N r) (fun J =>
              if hasKAP (2 * r) (unionSorted I J) then v I * v J else 0)) := by
        intro _ _
        have hsplitL : subsetsLe N r = (List.range r).flatMap (fun m => subsetsOfSize N m) ++ subsetsOfSize N r := by
          unfold subsetsLe
          rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        conv => lhs; arg 1; rw [hsplitL]
        rw [sumList_append]
        have hlowI : sumList ((List.range r).flatMap (fun m => subsetsOfSize N m)) (fun I =>
            sumList (subsetsLe N r) (fun J =>
              if hasKAP (2 * r) (unionSorted I J) then
                v I * v J * muBern r pI qI (unionSorted I J)
              else 0)) = 0 := by
          apply sumList_eq_zero; intro I hI
          rw [List.mem_flatMap] at hI; rcases hI with ⟨m, hm, hIm⟩
          rw [List.mem_range] at hm
          have hIspec := mem_subsetsOfSize_iff.mp hIm
          apply sumList_eq_zero; intro J hJ
          have hJspec := mem_subsetsLe_iff.mp hJ
          have hUpw := unionSorted_pairwise hIspec.2.1 hJspec.2.1
          have hUlt : (unionSorted I J).length < 2 * r := by
            have := unionSorted_length_add_interSorted_length I J; omega
          have hno := hasKAP_false_of_length_lt hUpw hUlt
          simp [hno]
        rw [hlowI, Int.zero_add, ← sumList_mul_left]
        apply sumList_congr; intro I hI
        have hIspec := mem_subsetsOfSize_iff.mp hI
        rw [hsplitL, sumList_append]
        have hlowJ : sumList ((List.range r).flatMap (fun m => subsetsOfSize N m)) (fun J =>
            if hasKAP (2 * r) (unionSorted I J) then
              v I * v J * muBern r pI qI (unionSorted I J)
            else 0) = 0 := by
          apply sumList_eq_zero; intro J hJ
          rw [List.mem_flatMap] at hJ; rcases hJ with ⟨m', hm', hJm'⟩
          rw [List.mem_range] at hm'
          have hJspec := mem_subsetsOfSize_iff.mp hJm'
          have hUpw := unionSorted_pairwise hIspec.2.1 hJspec.2.1
          have hUlt : (unionSorted I J).length < 2 * r := by
            have := unionSorted_length_add_interSorted_length I J; omega
          have hno := hasKAP_false_of_length_lt hUpw hUlt
          simp [hno]
        rw [hlowJ, Int.zero_add, ← sumList_mul_left]
        apply sumList_congr; intro J hJ
        have hJspec := mem_subsetsOfSize_iff.mp hJ
        by_cases hkap : hasKAP (2 * r) (unionSorted I J) = true
        · simp only [hkap, ite_true]
          have hUpw := unionSorted_pairwise hIspec.2.1 hJspec.2.1
          have hUlen : (unionSorted I J).length = 2 * r := by
            have hle : (unionSorted I J).length ≤ 2 * r := by
              have := unionSorted_length_add_interSorted_length I J; omega
            have hge : 2 * r ≤ (unionSorted I J).length := by
              by_cases hlt : (unionSorted I J).length < 2 * r
              · have := hasKAP_false_of_length_lt hUpw hlt; rw [this] at hkap; cases hkap
              · omega
            omega
          unfold muBern; rw [hUlen, Nat.sub_self, Int.pow_zero, Int.mul_one]; ac_rfl
        · simp [hkap]
      exact htop [] (fun _ h => by cases h)
    rw [hdecomp, bern_walsh_diag]
    -- Split `subsetsLe N r` into `< r` (all `≥ 0`!) and `= r` (where `vHat S = v S`!).
    have hsplit_walsh :
        sumList (subsetsLe N r) (fun S => (pI * qI) ^ S.length * (vHat r N pI qI v S * vHat r N pI qI v S)) =
        sumList ((List.range r).flatMap (fun m => subsetsOfSize N m))
          (fun S => (pI * qI) ^ S.length * (vHat r N pI qI v S * vHat r N pI qI v S)) +
        (pI * qI) ^ r * sumList (subsetsOfSize N r) (fun I => v I * v I) := by
      unfold subsetsLe
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, sumList_append]
      congr 1
      rw [← sumList_mul_left]
      apply sumList_congr; intro I hI
      have hlen := mem_subsetsOfSize_length hI
      have hImem : I ∈ subsetsLe N r := by
        rw [mem_subsetsLe_iff]
        have hs := mem_subsetsOfSize_iff.mp hI
        exact ⟨by omega, hs.2.1, hs.2.2⟩
      rw [hlen, vHat_top_level pI qI v hImem hlen]
    rw [hsplit_walsh]
    have hlow_nn : 0 ≤ sumList ((List.range r).flatMap (fun m => subsetsOfSize N m))
        (fun S => (pI * qI) ^ S.length * (vHat r N pI qI v S * vHat r N pI qI v S)) := by
      apply sumList_nonneg; intro S _
      exact Int.mul_nonneg (int_pow_nonneg (Int.mul_nonneg hp_nn hq_nn) _) (sq_nonneg _)
    -- Bound the `2r`-AP cross-sum by `D_max * ∑ v_I^2` via `2 v_I v_J ≤ v_I^2 + v_J^2`!
    let Dmax : Nat := (r + 1) * (r + 2) / 2
    have hcross_le :
        sumList (subsetsOfSize N r) (fun I =>
          sumList (subsetsOfSize N r) (fun J =>
            if hasKAP (2 * r) (unionSorted I J) then v I * v J else 0)) ≤
        (Dmax : Int) * sumList (subsetsOfSize N r) (fun I => v I * v I) := by
      -- Multiply by 2: `2 ∑_{I,J} 1_{AP} v_I v_J ≤ ∑_{I,J} 1_{AP} (v_I^2 + v_J^2) = 2 ∑_I deg(I) v_I^2`!
      have h2le : 2 * sumList (subsetsOfSize N r) (fun I =>
          sumList (subsetsOfSize N r) (fun J =>
            if hasKAP (2 * r) (unionSorted I J) then v I * v J else 0)) ≤
          2 * ((Dmax : Int) * sumList (subsetsOfSize N r) (fun I => v I * v I)) := by
        have hstep1 : 2 * sumList (subsetsOfSize N r) (fun I =>
            sumList (subsetsOfSize N r) (fun J =>
              if hasKAP (2 * r) (unionSorted I J) then v I * v J else 0)) ≤
            sumList (subsetsOfSize N r) (fun I =>
              sumList (subsetsOfSize N r) (fun J =>
                if hasKAP (2 * r) (unionSorted I J) then v I * v I + v J * v J else 0)) := by
          rw [← sumList_mul_left]
          apply sumList_le; intro I _
          rw [← sumList_mul_left]
          apply sumList_le; intro J _
          by_cases hkap : hasKAP (2 * r) (unionSorted I J) = true
          · simp only [hkap, ite_true]; exact two_mul_le_sq_add_sq (v I) (v J)
          · simp [hkap]
        have hstep2 : sumList (subsetsOfSize N r) (fun I =>
            sumList (subsetsOfSize N r) (fun J =>
              if hasKAP (2 * r) (unionSorted I J) then v I * v I + v J * v J else 0)) =
            2 * sumList (subsetsOfSize N r) (fun I =>
              (v I * v I) * sumList (subsetsOfSize N r) (fun J =>
                if hasKAP (2 * r) (unionSorted I J) then (1 : Int) else 0)) := by
          have hsp : sumList (subsetsOfSize N r) (fun I =>
              sumList (subsetsOfSize N r) (fun J =>
                if hasKAP (2 * r) (unionSorted I J) then v I * v I + v J * v J else 0)) =
              sumList (subsetsOfSize N r) (fun I =>
                sumList (subsetsOfSize N r) (fun J =>
                  if hasKAP (2 * r) (unionSorted I J) then v I * v I else 0)) +
              sumList (subsetsOfSize N r) (fun I =>
                sumList (subsetsOfSize N r) (fun J =>
                  if hasKAP (2 * r) (unionSorted I J) then v J * v J else 0)) := by
            rw [← sumList_add]
            apply sumList_congr; intro I _
            rw [← sumList_add]
            apply sumList_congr; intro J _
            by_cases hkap : hasKAP (2 * r) (unionSorted I J) = true <;> simp [hkap]
          rw [hsp]
          have hsym : sumList (subsetsOfSize N r) (fun I =>
              sumList (subsetsOfSize N r) (fun J =>
                if hasKAP (2 * r) (unionSorted I J) then v J * v J else 0)) =
              sumList (subsetsOfSize N r) (fun I =>
                sumList (subsetsOfSize N r) (fun J =>
                  if hasKAP (2 * r) (unionSorted I J) then v I * v I else 0)) := by
            rw [sumList_swap]
            apply sumList_congr; intro J _
            apply sumList_congr; intro I _
            rw [unionSorted_comm]
          rw [hsym]
          have hfac : sumList (subsetsOfSize N r) (fun I =>
              sumList (subsetsOfSize N r) (fun J =>
                if hasKAP (2 * r) (unionSorted I J) then v I * v I else 0)) =
              sumList (subsetsOfSize N r) (fun I =>
                (v I * v I) * sumList (subsetsOfSize N r) (fun J =>
                  if hasKAP (2 * r) (unionSorted I J) then (1 : Int) else 0)) := by
            apply sumList_congr; intro I _
            rw [← sumList_mul_left]
            apply sumList_congr; intro J _
            by_cases hkap : hasKAP (2 * r) (unionSorted I J) = true <;> simp [hkap]
          rw [hfac]; omega
        have hstep3 : sumList (subsetsOfSize N r) (fun I =>
            (v I * v I) * sumList (subsetsOfSize N r) (fun J =>
              if hasKAP (2 * r) (unionSorted I J) then (1 : Int) else 0)) ≤
            (Dmax : Int) * sumList (subsetsOfSize N r) (fun I => v I * v I) := by
          rw [← sumList_mul_left]
          apply sumList_le; intro I hI
          rw [sumList_ite_count]
          have hdeg : ((subsetsOfSize N r).filter (fun J => hasKAP (2 * r) (unionSorted I J))).length ≤ Dmax :=
            even_ap_degree_le hr hI
          have hdegI : (((subsetsOfSize N r).filter (fun J => hasKAP (2 * r) (unionSorted I J))).length : Int) ≤
              (Dmax : Int) := Int.ofNat_le.mpr hdeg
          have := Int.mul_le_mul_of_nonneg_left hdegI (sq_nonneg (v I))
          rw [Int.mul_comm (v I * v I) (Dmax : Int)] at this
          exact this
        omega
      omega
    have hcoeff_le : pI ^ (2 * r) * (Dmax : Int) ≤ (pI * qI) ^ r := by
      rw [Int.mul_pow]
      have h2r : pI ^ (2 * r) = pI ^ r * pI ^ r := by
        rw [← Int.pow_add]; congr 1; omega
      rw [h2r]
      have hdomI : ((Dmax * p ^ r : Nat) : Int) ≤ ((q ^ r : Nat) : Int) := Int.ofNat_le.mpr hdom
      rw [Int.natCast_mul, Int.natCast_pow, Int.natCast_pow] at hdomI
      have hmul := Int.mul_le_mul_of_nonneg_left hdomI (int_pow_nonneg hp_nn r)
      calc
        pI ^ r * pI ^ r * (Dmax : Int) = pI ^ r * ((Dmax : Int) * pI ^ r) := by ac_rfl
        _ ≤ pI ^ r * qI ^ r := hmul
    have hsum_sq_nn : 0 ≤ sumList (subsetsOfSize N r) (fun I => v I * v I) :=
      sumList_nonneg (fun I _ => sq_nonneg (v I))
    have h1 : pI ^ (2 * r) * sumList (subsetsOfSize N r) (fun I =>
        sumList (subsetsOfSize N r) (fun J =>
          if hasKAP (2 * r) (unionSorted I J) then v I * v J else 0)) ≤
        pI ^ (2 * r) * ((Dmax : Int) * sumList (subsetsOfSize N r) (fun I => v I * v I)) :=
      Int.mul_le_mul_of_nonneg_left hcross_le (int_pow_nonneg hp_nn (2 * r))
    have h2 : pI ^ (2 * r) * ((Dmax : Int) * sumList (subsetsOfSize N r) (fun I => v I * v I)) ≤
        (pI * qI) ^ r * sumList (subsetsOfSize N r) (fun I => v I * v I) := by
      rw [← Int.mul_assoc]
      exact Int.mul_le_mul_of_nonneg_right hcoeff_le hsum_sq_nn
    omega

/-! ### Immediate Sharp Universal Corollaries for Even `k = 2r` -/

/-- **COROLLARY 1.1 (`k = 4`, Order-2 / Degree-4 SoS):**
    For EVERY `N : Nat`, `L_2(H_4(N)) ≥ L_2^+(H_4(N)) ≥ (2 / 7) * N` (`5^2 = 25 ≥ 6 * 2^2 = 24`)! -/
theorem lasserre2_H4_two_sevenths_all_N (N : Nat) :
    ∃ μ, FeasibleLasserrePos 2 4 N (7 ^ 4) μ ∧
      7 * sumObjLasserre N μ = 2 * (N : Int) * ((7 ^ 4 : Nat) : Int) :=
  ⟨muTrunc 2 4 2 5, lasserre_even_half_degree_all_r_N 2 N 2 5 (by omega) (by omega) (by decide)⟩

/-- **COROLLARY 1.2 (`k = 6`, Order-3 / Degree-6 SoS):**
    For EVERY `N : Nat`, `L_3(H_6(N)) ≥ L_3^+(H_6(N)) ≥ (5 / 16) * N` (`11^3 = 1331 ≥ 10 * 5^3 = 1250`)! -/
theorem lasserre3_H6_five_sixteenths_all_N (N : Nat) :
    ∃ μ, FeasibleLasserrePos 3 6 N (16 ^ 6) μ ∧
      16 * sumObjLasserre N μ = 5 * (N : Int) * ((16 ^ 6 : Nat) : Int) :=
  ⟨muTrunc 3 6 5 11, lasserre_even_half_degree_all_r_N 3 N 5 11 (by omega) (by omega) (by decide)⟩

/-- **COROLLARY 1.3 (Uniform `N / 3` Barrier for EVERY Even `k = 2r ≥ 8`):**
    For EVERY `r ≥ 4` (`k = 8, 10, 12, ...`) and EVERY `N : Nat`,
      `L_r(H_{2r}(N)) ≥ L_r^+(H_{2r}(N)) ≥ N / 3` (`2^r ≥ (r+1)(r+2)/2` for all `r ≥ 4`)! -/
theorem pow2_ge_tri (r : Nat) (hr : 4 ≤ r) : (r + 1) * (r + 2) / 2 ≤ 2 ^ r := by
  induction r with
  | zero => omega
  | succ m ih =>
    by_cases hm : m < 4
    · have : m = 3 := by omega
      subst this; decide
    · have hih := ih (by omega)
      have hquad : (m + 1 + 1) * (m + 1 + 2) ≤ 2 * ((m + 1) * (m + 2)) - 2 := by
        have h1 : (m + 1 + 1) * (m + 1 + 2) = m * m + 5 * m + 6 := by
          have : (m + 1 + 1) * (m + 1 + 2) = (m + 2) * (m + 3) := by congr 1 <;> omega
          rw [this, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        have h2 : (m + 1) * (m + 2) = m * m + 3 * m + 2 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        have h3 : 4 * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
        omega
      rw [Nat.pow_succ]
      omega

theorem lasserre_even_one_third_all_r_ge_4 (r N : Nat) (hr : 4 ≤ r) :
    ∃ μ, FeasibleLasserrePos r (2 * r) N (3 ^ (2 * r)) μ ∧
      3 * sumObjLasserre N μ = (N : Int) * ((3 ^ (2 * r) : Nat) : Int) := by
  have h := lasserre_even_half_degree_all_r_N r N 1 2 (by omega) (by omega)
    (by simpa [Nat.one_pow, Nat.mul_one] using pow2_ge_tri r hr)
  refine ⟨muTrunc r (2 * r) 1 2, h.1, ?_⟩
  have hobj := h.2
  have h1 : ((1 : Int) + (2 : Int)) = 3 := rfl
  have h2 : (1 : Int) * (N : Int) = (N : Int) := Int.one_mul _
  change ((1 : Int) + (2 : Int)) * sumObjLasserre N (muTrunc r (2 * r) 1 2) =
      (1 : Int) * (N : Int) * (((1 + 2) ^ (2 * r) : Nat) : Int) at hobj
  rw [h1, h2] at hobj
  exact hobj

/-- Bernoulli lower bound: `(m + 1)^t ≥ m^t + t * m^(t - 1)` for `t ≥ 1`. -/
theorem bernoulli_nat_pow (m t : Nat) (ht : 1 ≤ t) :
    m ^ t + t * m ^ (t - 1) ≤ (m + 1) ^ t := by
  induction t with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · have hih := ih (by omega)
      have hk1 : k = (k - 1) + 1 := by omega
      have hmul : (m ^ k + k * m ^ (k - 1)) * (m + 1) ≤ (m + 1) ^ (k + 1) := by
        rw [Nat.pow_succ]; exact Nat.mul_le_mul_right (m + 1) hih
      have hexp : (m ^ k + k * m ^ (k - 1)) * (m + 1) =
          m ^ (k + 1) + (k + 1) * m ^ k + k * m ^ (k - 1) := by
        have hkm : k * m ^ (k - 1) * m = k * m ^ k := by
          rw [Nat.mul_assoc]; congr 1
          conv => rhs; rw [hk1, Nat.pow_succ]
        have hpow_m : m ^ k * m = m ^ (k + 1) := (Nat.pow_succ m k).symm
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one,
            hpow_m, hkm, Nat.add_mul, Nat.one_mul]
        omega
      rw [hexp] at hmul
      have hsub : k + 1 - 1 = k := by omega
      rw [hsub]; omega

/-- Hence `(m + 1)^m ≥ 2 * m^m` for every `m ≥ 1`. -/
theorem step_double_pow (m : Nat) (hm : 1 ≤ m) : 2 * m ^ m ≤ (m + 1) ^ m := by
  have h := bernoulli_nat_pow m m hm
  have hmul : m * m ^ (m - 1) = m ^ m := by
    have hm1 : m = (m - 1) + 1 := by omega
    conv => rhs; arg 2; rw [hm1]
    rw [Nat.pow_succ, Nat.mul_comm]
  rw [hmul] at h; omega

/-- Elementary exponential-beats-cubic bound: `k^3 ≤ 2^k` for every `k ≥ 10`. -/
theorem cube_le_pow2 (k : Nat) (hk : 10 ≤ k) : k * k * k ≤ 2 ^ k := by
  induction k with
  | zero => omega
  | succ n ih =>
    by_cases hn : n < 10
    · have : n = 9 := by omega
      subst this; decide
    · have hih := ih (by omega)
      have hstep : (n + 1) * (n + 1) * (n + 1) ≤ 2 * (n * n * n) := by
        have h0 : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        have h1 : (n + 1) * (n + 1) * (n + 1) = n * n * n + 3 * (n * n) + 3 * n + 1 := by
          rw [h0, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_one, Nat.one_mul]
          have h2n : 2 * n * n = 2 * (n * n) := Nat.mul_assoc 2 n n
          rw [h2n]; omega
        have h2 : 10 * (n * n) ≤ n * n * n := by
          have := Nat.mul_le_mul_right (n * n) (show 10 ≤ n by omega)
          have hcomm : n * (n * n) = n * n * n := (Nat.mul_assoc n n n).symm
          rwa [hcomm] at this
        have h3 : 10 * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
        omega
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ n) 2]
      exact Nat.le_trans hstep (Nat.mul_le_mul_left 2 hih)

/-- **COROLLARY 1.4 (Asymptotic Half-Density Limit as `r → ∞`):**
    For EVERY precision `m ≥ 1`, taking `r0 = m * (4 * m * m + 10)` gives that for ALL
    `r ≥ r0` and ALL `N : Nat`, `L_r(H_{2r}(N)) ≥ L_r^+(H_{2r}(N)) ≥ (m / (2 * m + 1)) * N`
    (which exceeds `(1/2 - 1/(4m)) * N`, proving `liminf_{r → ∞} inf_N L_r^+(H_{2r}(N))/N ≥ 1/2`)! -/
theorem lasserre_even_half_density_asymptotic (m : Nat) (hm : 1 ≤ m) :
    ∀ r : Nat, m * (4 * m * m + 10) ≤ r → ∀ N : Nat,
      ∃ μ, FeasibleLasserrePos r (2 * r) N ((2 * m + 1) ^ (2 * r)) μ ∧
        (2 * m + 1 : Int) * sumObjLasserre N μ =
          (m : Int) * (N : Int) * (((2 * m + 1) ^ (2 * r) : Nat) : Int) := by
  intro r hr N
  have hr2 : 2 ≤ r := by
    have : 1 * 10 ≤ m * (4 * m * m + 10) := Nat.mul_le_mul hm (by omega)
    omega
  let k := r / m
  let rem := r % m
  have hr_eq : r = m * k + rem := (Nat.div_add_mod r m).symm
  have hrem_lt : rem < m := Nat.mod_lt r hm
  have hk_ge : 4 * m * m + 10 ≤ k := by
    have hdiv := Nat.div_le_div_right (c := m) hr
    rwa [Nat.mul_div_cancel_left _ hm] at hdiv
  have hk10 : 10 ≤ k := by omega
  have h2k_ge : k * k * k ≤ 2 ^ k := cube_le_pow2 k hk10
  have htri_le : (r + 1) * (r + 2) / 2 ≤ 2 ^ k := by
    have hr_le : r + 2 ≤ 2 * m * k := by
      have h1 : m + 2 ≤ m * k := by
        have : m * 3 ≤ m * k := Nat.mul_le_mul_left m (by omega)
        omega
      have h2mk : m * k + m * k = 2 * m * k := by
        have : m * k + m * k = 2 * (m * k) := by omega
        rw [this, Nat.mul_assoc]
      omega
    have hsq : (r + 1) * (r + 2) ≤ (2 * m * k) * (2 * m * k) :=
      Nat.mul_le_mul (by omega) hr_le
    have h4mk : (2 * m * k) * (2 * m * k) = 4 * m * m * (k * k) := by ac_rfl
    have hcube : 4 * m * m * (k * k) ≤ k * k * k := by
      have := Nat.mul_le_mul_right (k * k) (show 4 * m * m ≤ k by omega)
      have hcomm : k * (k * k) = k * k * k := (Nat.mul_assoc k k k).symm
      rwa [hcomm] at this
    have hfin : (r + 1) * (r + 2) ≤ 2 ^ k := Nat.le_trans hsq (by rw [h4mk]; exact Nat.le_trans hcube h2k_ge)
    omega
  -- Now `(m + 1)^r ≥ (m + 1)^(m*k) * m^rem ≥ (2 * m^m)^k * m^rem = 2^k * m^r`!
  have hpow_step : (2 * m ^ m) ^ k ≤ ((m + 1) ^ m) ^ k :=
    Nat.pow_le_pow_left (step_double_pow m hm) k
  have hpow_mul : (2 * m ^ m) ^ k = 2 ^ k * m ^ (m * k) := by
    rw [Nat.mul_pow, ← Nat.pow_mul]
  have hpow_rhs : ((m + 1) ^ m) ^ k = (m + 1) ^ (m * k) := (Nat.pow_mul (m + 1) m k).symm
  have hrem_pow : m ^ rem ≤ (m + 1) ^ rem := Nat.pow_le_pow_left (by omega) rem
  have hdom : ((r + 1) * (r + 2) / 2) * m ^ r ≤ (m + 1) ^ r := by
    have h1 : ((r + 1) * (r + 2) / 2) * m ^ r ≤ 2 ^ k * m ^ r :=
      Nat.mul_le_mul_right (m ^ r) htri_le
    have h2 : 2 ^ k * m ^ r = (2 ^ k * m ^ (m * k)) * m ^ rem := by
      conv => lhs; rw [hr_eq, Nat.pow_add]
      rw [Nat.mul_assoc]
    have h3 : (2 ^ k * m ^ (m * k)) * m ^ rem ≤ (m + 1) ^ (m * k) * (m + 1) ^ rem := by
      apply Nat.mul_le_mul
      · rwa [← hpow_mul, ← hpow_rhs]
      · exact hrem_pow
    have h4 : (m + 1) ^ (m * k) * (m + 1) ^ rem = (m + 1) ^ r := by
      rw [← Nat.pow_add, ← hr_eq]
    exact Nat.le_trans h1 (by rw [h2, ← h4]; exact h3)
  have hres := lasserre_even_half_degree_all_r_N r N m (m + 1) hr2 (by omega) hdom
  have hsum : m + (m + 1) = 2 * m + 1 := by omega
  rw [hsum] at hres
  refine ⟨muTrunc r (2 * r) (m : Int) ((m + 1 : Nat) : Int), hres.1, ?_⟩
  have hobj := hres.2
  have hcast : ((m : Int) + ((m + 1 : Nat) : Int)) = (2 * m + 1 : Int) := by omega
  rwa [hcast] at hobj

end LasserreUniversalBarrier
