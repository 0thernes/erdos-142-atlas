import Challenge
set_option autoImplicit false
set_option relaxedAutoImplicit false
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

/-!
# Universal $(k-2)$-Order / Degree-$(2k-4)$ Lasserre Linear Blindness on $H_k(N)$
# plus Sharp Degree-6 SoS Bounds on $H_5(N)$ and $H_6(N)$

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly constructive
Lean 4.35.0 formalization (`[propext, Quot.sound]`).

Imports `LasserreUniversalBarrier` (exact `FeasibleLasserrePos`, `bern_walsh_diag`,
and the even half-degree law `lasserre_even_half_degree_all_r_N`).

## Main Theorems Proved Here
1. **Exact Integer Walsh Inversion Identity (`walsh_inversion`) & Perturbation Identity
   (`walsh_perturbation_identity`):**
   Zero-denominator polynomial identity valid over `Int`:
   `(p + q)^(r - |I|) * v I = ∑_{S ∈ B_r(N), I ⊆ S} (-1)^(|S|-|I|) p^(|S|-|I|) vHat S`,
   yielding `quadLasserre r N (deltaTrunc r k p q) v = ∑_{S, T} walshPerturbCoeff k p q S T * vHat S * vHat T`.

2. **Isolated-Element Walsh Annihilation (`walshPerturbCoeff_eq_zero_of_isolated_right`):**
   If any `y ∈ T \ S` belongs to no `k`-AP contained in `S ∪ T`, then `walshPerturbCoeff k p q S T = 0`.

3. **3-Line Rigidity & Universal `(k - 2)`-Order / Degree-`(2k - 4)` Linear Blindness
   (`lasserre_k_minus_2_linear_blindness`):**
   For EVERY `k ≥ 4`, EVERY `1 ≤ r ≤ k - 2`, and EVERY `N : Nat`, there exists an explicit
   `N`-independent positive integer `Q = Q_univ k r` such that:
     `FeasibleLasserrePos r k N ((1 + Q)^(2*r)) (muTrunc r k 1 Q)`
   with objective `(1 + Q) * sumObjLasserre N μ = N * (1 + Q)^(2*r)`, i.e.:
     `L_r(H_k(N)) ≥ L_r^+(H_k(N)) ≥ N / (1 + Q(k, r))`  for ALL `N`!
   In particular, constant-degree SoS up to degree `2k - 4` fails to detect even sublinear
   decay on `H_k(N)` (`r_k(N) = o(N)` by Szemerédi's theorem) for EVERY `k ≥ 4`!

4. **Sharp Degree-6 SoS on `H_6(N)` (`lasserre3_H6_eleven_thirtyfirsts_all_N` & `one_third`):**
   Exact ratio-class proof that every 3-set lies in at most `6` 6-APs, giving
     `L_3^+(H_6(N)) ≥ (11 / 31) * N` (`> 0.3548 * N`) and `≥ (1 / 3) * N` for ALL `N`,
   upgrading `lasserre_even_one_third_all_r_ge_3` to ALL `r ≥ 3`!

5. **Sharp Degree-6 SoS on `H_5(N)` (`lasserre3_H5_one_fifth_all_N`):**
   Exact Walsh Gershgorin bound at `p = 1, q = 4 = 2^2` (level-2 row sum `20 ≤ 64`,
   level-3 row sum `8 + 36 + 6 = 50 ≤ 64`), proving
     `L_3^+(H_5(N)) ≥ (1 / 5) * N` for ALL `N : Nat`!
-/


namespace LasserreUniversalBarrier

/-! ## Section 1. Nodup Sum Equality, Alternating Inclusion-Exclusion & Exact Walsh Inversion -/

/-- Two `Nodup` lists with the same membership predicate have identical `sumList`. -/
theorem sumList_eq_of_nodup_mem_iff {α : Type} [DecidableEq α]
    {L1 L2 : List α} (hn1 : L1.Nodup) (hn2 : L2.Nodup)
    (hiff : ∀ x, x ∈ L1 ↔ x ∈ L2) (f : α → Int) :
    sumList L1 f = sumList L2 f := by
  induction L1 generalizing L2 with
  | nil =>
    cases L2 with
    | nil => rfl
    | cons y _ => cases (hiff y).mpr (List.mem_cons_self ..)
  | cons a as ih =>
    rw [List.nodup_cons] at hn1
    have ha2 : a ∈ L2 := (hiff a).mp (List.mem_cons_self ..)
    have herase : ∀ (M : List α), a ∈ M → sumList M f = f a + sumList (M.erase a) f := by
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

/-- Alternating sum over `powerList D`: `1` if `D = []`, `0` otherwise. -/
theorem powerList_alt_sum (D : List Nat) :
    sumList (powerList D) (fun K => (-1 : Int) ^ K.length) = if D = [] then 1 else 0 := by
  induction D with
  | nil => simp [powerList, sumList]
  | cons x xs _ =>
    simp only [powerList, sumList_append, sumList_map, List.length_cons,
      List.cons_ne_nil, ite_false]
    have hneg : sumList (powerList xs) (fun K => (-1 : Int) ^ (K.length + 1)) =
        - sumList (powerList xs) (fun K => (-1 : Int) ^ K.length) := by
      rw [← sumList_neg]
      apply sumList_congr; intro K _
      rw [Int.pow_succ]; omega
    rw [hneg]; omega

/-- For disjoint strictly sorted `I` and `K`, `diffSorted (unionSorted I K) I = K`. -/
theorem diffSorted_unionSorted_self {I K : List Nat}
    (hI : I.Pairwise (· < ·)) (hK : K.Pairwise (· < ·))
    (hdisj : ∀ x, x ∈ I → x ∉ K) :
    diffSorted (unionSorted I K) I = K := by
  apply eq_of_pairwise_mem_iff (diffSorted_pairwise (unionSorted_pairwise hI hK) hI) hK
  intro z
  rw [mem_diffSorted_iff (unionSorted_pairwise hI hK) hI, mem_unionSorted_iff]
  constructor
  · rintro ⟨hzI | hzK, hnotI⟩
    · exact absurd hzI hnotI
    · exact hzK
  · intro hzK
    exact ⟨Or.inr hzK, fun hzI => hdisj z hzI hzK⟩

/-- For disjoint strictly sorted `I` and `K`, `(unionSorted I K).length = I.length + K.length`. -/
theorem unionSorted_length_disjoint {I K : List Nat}
    (hI : I.Pairwise (· < ·)) (hK : K.Pairwise (· < ·))
    (hdisj : ∀ x, x ∈ I → x ∉ K) :
    (unionSorted I K).length = I.length + K.length := by
  have hinter : interSorted I K = [] := by
    apply eq_of_pairwise_mem_iff (interSorted_pairwise hI hK) List.Pairwise.nil
    intro z; rw [mem_interSorted_iff hI hK]
    constructor
    · rintro ⟨hzI, hzK⟩; exact absurd hzK (hdisj z hzI)
    · intro h; cases h
  have hsum := unionSorted_length_add_interSorted_length I K
  rw [hinter, List.length_nil] at hsum
  omega

/-- Alternating sum over all `S ∈ subsetsLe N r` with `I ⊆ S ⊆ J` equals `1` if `I = J` else `0`. -/
theorem sumList_between_alt {N r : Nat} {I J : List Nat}
    (hI : I ∈ subsetsLe N r) (hJ : J ∈ subsetsLe N r) (hIJ : subBool I J = true) :
    sumList (subsetsLe N r) (fun S =>
      if subBool I S && subBool S J then (-1 : Int) ^ (S.length - I.length) else 0) =
    if I = J then 1 else 0 := by
  have hIspec := mem_subsetsLe_iff.mp hI
  have hJspec := mem_subsetsLe_iff.mp hJ
  have hIJsub : ∀ x ∈ I, x ∈ J := subBool_eq_true_iff.mp hIJ
  let D := diffSorted J I
  have hDpw : D.Pairwise (· < ·) := diffSorted_pairwise hJspec.2.1 hIspec.2.1
  have hDdisj : ∀ x, x ∈ I → x ∉ D := by
    intro x hxI hxD
    exact ((mem_diffSorted_iff hJspec.2.1 hIspec.2.1 x).mp hxD).2 hxI
  have hKdisj : ∀ K ∈ powerList D, ∀ x, x ∈ I → x ∉ K := by
    intro K hK x hxI hxK
    exact hDdisj x hxI ((mem_powerList_iff.mp hK).subset hxK)
  have hKpw : ∀ K ∈ powerList D, K.Pairwise (· < ·) := fun K hK =>
    hDpw.sublist (mem_powerList_iff.mp hK)
  -- Show `(powerList D).map (unionSorted I)` is Nodup and matches the filter of `subsetsLe N r`.
  have hPnod : (powerList D).Nodup := powerList_nodup (pairwise_lt_nodup hDpw)
  have hMnod : ((powerList D).map (unionSorted I)).Nodup := by
    have hinj : ∀ K1 ∈ powerList D, ∀ K2 ∈ powerList D,
        unionSorted I K1 = unionSorted I K2 → K1 = K2 := by
      intro K1 hK1 K2 hK2 heq
      have h1 := diffSorted_unionSorted_self hIspec.2.1 (hKpw K1 hK1) (hKdisj K1 hK1)
      have h2 := diffSorted_unionSorted_self hIspec.2.1 (hKpw K2 hK2) (hKdisj K2 hK2)
      rw [← h1, heq, h2]
    have haux : ∀ (L : List (List Nat)), L.Nodup →
        (∀ K1 ∈ L, ∀ K2 ∈ L, unionSorted I K1 = unionSorted I K2 → K1 = K2) →
        (L.map (unionSorted I)).Nodup := by
      intro L hLn hinjL
      induction L with
      | nil => exact List.nodup_nil
      | cons a as ih =>
        rw [List.nodup_cons] at hLn
        simp only [List.map_cons, List.nodup_cons, List.mem_map]
        refine ⟨?_, ih hLn.2 (fun K1 h1 K2 h2 =>
          hinjL K1 (List.mem_cons_of_mem a h1) K2 (List.mem_cons_of_mem a h2))⟩
        rintro ⟨b, hb, heq⟩
        have hab : b = a := hinjL b (List.mem_cons_of_mem a hb) a (List.mem_cons_self ..) heq
        subst hab; exact hLn.1 hb
    exact haux (powerList D) hPnod hinj
  let filt := (subsetsLe N r).filter (fun S => subBool I S && subBool S J)
  have hFnod : filt.Nodup := (subsetsLe_nodup N r).filter _
  have hiff : ∀ S, S ∈ filt ↔ S ∈ (powerList D).map (unionSorted I) := by
    intro S
    simp only [filt, List.mem_filter, Bool.and_eq_true, mem_subsetsLe_iff,
      subBool_eq_true_iff, List.mem_map, mem_powerList_iff]
    constructor
    · rintro ⟨⟨_, hSpw, _⟩, hIS, hSJ⟩
      let K := diffSorted S I
      have hKpw' : K.Pairwise (· < ·) := diffSorted_pairwise hSpw hIspec.2.1
      have hKsubD : K.Sublist D := by
        rw [pairwise_sublist_iff_subset hKpw' hDpw]
        intro x hx
        rw [mem_diffSorted_iff hSpw hIspec.2.1] at hx
        rw [mem_diffSorted_iff hJspec.2.1 hIspec.2.1]
        exact ⟨hSJ x hx.1, hx.2⟩
      refine ⟨K, hKsubD, ?_⟩
      apply eq_of_pairwise_mem_iff (unionSorted_pairwise hIspec.2.1 hKpw') hSpw
      intro x
      rw [mem_unionSorted_iff, mem_diffSorted_iff hSpw hIspec.2.1]
      by_cases hxI : x ∈ I
      · exact ⟨fun _ => hIS x hxI, fun _ => Or.inl hxI⟩
      · exact ⟨fun h => by rcases h with h1 | h2; exact absurd h1 hxI; exact h2.1,
               fun hxS => Or.inr ⟨hxS, hxI⟩⟩
    · rintro ⟨K, hKsub, rfl⟩
      have hKpw' : K.Pairwise (· < ·) := hDpw.sublist hKsub
      have hSpw : (unionSorted I K).Pairwise (· < ·) := unionSorted_pairwise hIspec.2.1 hKpw'
      have hSJ : ∀ x ∈ unionSorted I K, x ∈ J := by
        intro x hx
        rw [mem_unionSorted_iff] at hx
        rcases hx with hxI | hxK
        · exact hIJsub x hxI
        · exact ((mem_diffSorted_iff hJspec.2.1 hIspec.2.1 x).mp (hKsub.subset hxK)).1
      have hSsubJ : (unionSorted I K).Sublist J :=
        (pairwise_sublist_iff_subset hSpw hJspec.2.1).mpr hSJ
      have hSlen : (unionSorted I K).length ≤ r := Nat.le_trans hSsubJ.length_le hJspec.1
      have hSlt : ∀ x ∈ unionSorted I K, x < N := fun x hx => hJspec.2.2 x (hSJ x hx)
      have hIS : ∀ x ∈ I, x ∈ unionSorted I K := fun x hx => (mem_unionSorted_iff I K x).mpr (Or.inl hx)
      exact ⟨⟨hSlen, hSpw, hSlt⟩, hIS, hSJ⟩
  rw [← sumList_filter_indicator]
  rw [sumList_eq_of_nodup_mem_iff hFnod hMnod hiff]
  rw [sumList_map]
  have hcongr : ∀ K ∈ powerList D,
      (-1 : Int) ^ ((unionSorted I K).length - I.length) = (-1 : Int) ^ K.length := by
    intro K hK
    rw [unionSorted_length_disjoint hIspec.2.1 (hKpw K hK) (hKdisj K hK)]
    have hsub : I.length + K.length - I.length = K.length := by omega
    rw [hsub]
  rw [sumList_congr hcongr, powerList_alt_sum]
  by_cases hEq : I = J
  · subst hEq
    have hDnil : D = [] := by
      apply eq_of_pairwise_mem_iff hDpw List.Pairwise.nil
      intro x; rw [mem_diffSorted_iff hJspec.2.1 hIspec.2.1]
      exact ⟨fun h => absurd h.1 h.2, fun h => by cases h⟩
    simp [hDnil]
  · have hDne : D ≠ [] := by
      intro hnil; apply hEq
      apply eq_of_pairwise_mem_iff hIspec.2.1 hJspec.2.1
      intro x
      refine ⟨hIJsub x, fun hxJ => ?_⟩
      by_cases hxI : x ∈ I
      · exact hxI
      · have hxD : x ∈ D := (mem_diffSorted_iff hJspec.2.1 hIspec.2.1 x).mpr ⟨hxJ, hxI⟩
        rw [hnil] at hxD; cases hxD
    simp [hEq, hDne]

/-- **EXACT INTEGER WALSH INVERSION IDENTITY (ZERO DENOMINATORS):**
    For every `r, N`, `p, q : Int`, `v`, and `I ∈ subsetsLe N r`:
      `(p + q)^(r - |I|) * v I = ∑_{S ∈ B_r(N), I ⊆ S} (-1)^(|S|-|I|) p^(|S|-|I|) vHat S`. -/
theorem walsh_inversion (r N : Nat) (p q : Int) (v : List Nat → Int)
    {I : List Nat} (hI : I ∈ subsetsLe N r) :
    (p + q) ^ (r - I.length) * v I =
      sumList (subsetsLe N r) (fun S =>
        if subBool I S then
          (-1 : Int) ^ (S.length - I.length) * p ^ (S.length - I.length) * vHat r N p q v S
        else 0) := by
  have hIspec := mem_subsetsLe_iff.mp hI
  symm
  have h1 : ∀ S ∈ subsetsLe N r,
      (if subBool I S then
          (-1 : Int) ^ (S.length - I.length) * p ^ (S.length - I.length) * vHat r N p q v S
        else 0) =
      sumList (subsetsLe N r) (fun J =>
        if subBool I S && subBool S J then
          (-1 : Int) ^ (S.length - I.length) * p ^ (S.length - I.length) *
            (p ^ (J.length - S.length) * (p + q) ^ (r - J.length) * v J)
        else 0) := by
    intro S _
    by_cases hIS : subBool I S = true
    · simp only [hIS, ite_true, Bool.true_and]
      unfold vHat
      rw [← sumList_mul_left]
      apply sumList_congr; intro J _
      by_cases hSJ : subBool S J = true <;> simp [hSJ]
    · simp only [hIS, Bool.false_eq_true, ite_false, Bool.false_and]
      exact (sumList_zero _).symm
  rw [sumList_congr h1, sumList_swap]
  have h2 : ∀ J ∈ subsetsLe N r,
      sumList (subsetsLe N r) (fun S =>
        if subBool I S && subBool S J then
          (-1 : Int) ^ (S.length - I.length) * p ^ (S.length - I.length) *
            (p ^ (J.length - S.length) * (p + q) ^ (r - J.length) * v J)
        else 0) =
      if J = I then p ^ (J.length - I.length) * (p + q) ^ (r - J.length) * v J else 0 := by
    intro J hJ
    have hJspec := mem_subsetsLe_iff.mp hJ
    by_cases hIJ : subBool I J = true
    · have hfac : ∀ S ∈ subsetsLe N r,
          (if subBool I S && subBool S J then
            (-1 : Int) ^ (S.length - I.length) * p ^ (S.length - I.length) *
              (p ^ (J.length - S.length) * (p + q) ^ (r - J.length) * v J)
          else 0) =
          (if subBool I S && subBool S J then (-1 : Int) ^ (S.length - I.length) else 0) *
            (p ^ (J.length - I.length) * (p + q) ^ (r - J.length) * v J) := by
        intro S hS
        have hSspec := mem_subsetsLe_iff.mp hS
        by_cases hcond : (subBool I S && subBool S J) = true
        · simp only [hcond, ite_true]
          rw [Bool.and_eq_true] at hcond
          have hlen1 : I.length ≤ S.length :=
            ((pairwise_sublist_iff_subset hIspec.2.1 hSspec.2.1).mpr
              (subBool_eq_true_iff.mp hcond.1)).length_le
          have hlen2 : S.length ≤ J.length :=
            ((pairwise_sublist_iff_subset hSspec.2.1 hJspec.2.1).mpr
              (subBool_eq_true_iff.mp hcond.2)).length_le
          have hexp : (S.length - I.length) + (J.length - S.length) = J.length - I.length := by
            omega
          calc
            (-1 : Int) ^ (S.length - I.length) * p ^ (S.length - I.length) *
                (p ^ (J.length - S.length) * (p + q) ^ (r - J.length) * v J)
              = (-1 : Int) ^ (S.length - I.length) *
                ((p ^ (S.length - I.length) * p ^ (J.length - S.length)) *
                  (p + q) ^ (r - J.length) * v J) := by ac_rfl
            _ = (-1 : Int) ^ (S.length - I.length) *
                (p ^ (J.length - I.length) * (p + q) ^ (r - J.length) * v J) := by
                  rw [← Int.pow_add, hexp]
        · simp [hcond]
      rw [sumList_congr hfac, sumList_mul_right, sumList_between_alt hI hJ hIJ]
      by_cases hEq : J = I
      · subst hEq; simp
      · have hne : I ≠ J := fun h => hEq h.symm
        simp [hEq, hne]
    · have hne : J ≠ I := by
        intro hEq; subst hEq; apply hIJ
        rw [subBool_eq_true_iff]; intro x hx; exact hx
      simp only [hne, ite_false]
      apply sumList_eq_zero; intro S _
      have hfalse : (subBool I S && subBool S J) = false := by
        cases h : (subBool I S && subBool S J)
        · rfl
        · exfalso; apply hIJ
          rw [Bool.and_eq_true] at h
          rw [subBool_eq_true_iff]
          intro x hx
          exact subBool_eq_true_iff.mp h.2 x (subBool_eq_true_iff.mp h.1 x hx)
      simp [hfalse]
  rw [sumList_congr h2, sumList_single_of_nodup (subsetsLe_nodup N r) hI]
  have hz : I.length - I.length = 0 := Nat.sub_self _
  rw [hz, Int.pow_zero, Int.one_mul]

/-! ## Section 2. Exact Walsh Perturbation Matrix `walshPerturbCoeff` & Identity -/

/-- Truncated Bernoulli removal term `deltaTrunc = muBern - muTrunc`. -/
def deltaTrunc (r k : Nat) (p q : Int) (U : List Nat) : Int :=
  if hasKAP k U then p ^ U.length * (p + q) ^ (2 * r - U.length) else 0

/-- Exact Walsh-basis perturbation matrix `C_k(S, T)` — independent of `N` and `r`! -/
def walshPerturbCoeff (k : Nat) (p q : Int) (S T : List Nat) : Int :=
  sumList (powerList S) (fun I =>
    sumList (powerList T) (fun J =>
      if hasKAP k (unionSorted I J) then
        (-1 : Int) ^ ((S.length - I.length) + (T.length - J.length)) *
        p ^ (S.length + T.length - (interSorted I J).length) *
        (p + q) ^ (interSorted I J).length
      else 0))

theorem interSorted_comm (xs ys : List Nat) : interSorted xs ys = interSorted ys xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [interSorted]
  | cons x xs ihx =>
    induction ys with
    | nil => simp [interSorted]
    | cons y ys ihy =>
      unfold interSorted
      by_cases hxy : x < y
      · have hyx : ¬ y < x := by omega
        simp only [hxy, hyx, ite_true, ite_false, ihx]
      · by_cases hyx : y < x
        · simp only [hxy, hyx, ite_true, ite_false, ihy]
        · have heq : x = y := by omega
          subst heq
          simp only [hxy, ite_false, ihx]

theorem walshPerturbCoeff_symm (k : Nat) (p q : Int) (S T : List Nat) :
    walshPerturbCoeff k p q S T = walshPerturbCoeff k p q T S := by
  unfold walshPerturbCoeff
  rw [sumList_swap]
  apply sumList_congr; intro J _
  apply sumList_congr; intro I _
  rw [unionSorted_comm I J, interSorted_comm I J]
  have h1 : (S.length - I.length) + (T.length - J.length) =
            (T.length - J.length) + (S.length - I.length) := Nat.add_comm _ _
  have h2 : S.length + T.length = T.length + S.length := Nat.add_comm _ _
  rw [h1, h2]

/-- **EXACT WALSH PERTURBATION IDENTITY:**
    `quadLasserre r N (deltaTrunc r k p q) v = ∑_{S, T} walshPerturbCoeff k p q S T * vHat S * vHat T`. -/
theorem walsh_perturbation_identity (r k N : Nat) (p q : Int) (v : List Nat → Int) :
    quadLasserre r N (deltaTrunc r k p q) v =
      sumList (subsetsLe N r) (fun S =>
        sumList (subsetsLe N r) (fun T =>
          walshPerturbCoeff k p q S T * vHat r N p q v S * vHat r N p q v T)) := by
  unfold quadLasserre
  -- Step 1: Factor `(p + q)^(r - |I|) * v I` and `(p + q)^(r - |J|) * v J` out of each `(I, J)` term.
  have hterm : ∀ I ∈ subsetsLe N r, ∀ J ∈ subsetsLe N r,
      v I * v J * deltaTrunc r k p q (unionSorted I J) =
      (if hasKAP k (unionSorted I J) then
          p ^ (unionSorted I J).length * (p + q) ^ (interSorted I J).length
        else 0) *
        ((p + q) ^ (r - I.length) * v I) *
        ((p + q) ^ (r - J.length) * v J) := by
    intro I hI J hJ
    have hIlen := (mem_subsetsLe_iff.mp hI).1
    have hJlen := (mem_subsetsLe_iff.mp hJ).1
    have hsum := unionSorted_length_add_interSorted_length I J
    have hexp : 2 * r - (unionSorted I J).length =
        (interSorted I J).length + ((r - I.length) + (r - J.length)) := by omega
    unfold deltaTrunc
    by_cases hkap : hasKAP k (unionSorted I J) = true
    · simp only [hkap, ite_true]
      rw [hexp, Int.pow_add, Int.pow_add]
      ac_rfl
    · simp [hkap]
  have hstep1 :
      sumList (subsetsLe N r) (fun I =>
        sumList (subsetsLe N r) (fun J =>
          v I * v J * deltaTrunc r k p q (unionSorted I J))) =
      sumList (subsetsLe N r) (fun I =>
        sumList (subsetsLe N r) (fun J =>
          sumList (subsetsLe N r) (fun S =>
            sumList (subsetsLe N r) (fun T =>
              if subBool I S && subBool J T then
                (if hasKAP k (unionSorted I J) then
                  (-1 : Int) ^ ((S.length - I.length) + (T.length - J.length)) *
                  p ^ (S.length + T.length - (interSorted I J).length) *
                  (p + q) ^ (interSorted I J).length
                else 0) * vHat r N p q v S * vHat r N p q v T
              else 0)))) := by
    apply sumList_congr; intro I hI
    apply sumList_congr; intro J hJ
    rw [hterm I hI J hJ, walsh_inversion r N p q v hI, walsh_inversion r N p q v hJ]
    conv => lhs; arg 1; rw [← sumList_mul_left]
    rw [← sumList_mul_right]
    apply sumList_congr; intro S hS
    rw [← sumList_mul_left]
    apply sumList_congr; intro T hT
    have hIspec := mem_subsetsLe_iff.mp hI
    have hJspec := mem_subsetsLe_iff.mp hJ
    have hSspec := mem_subsetsLe_iff.mp hS
    have hTspec := mem_subsetsLe_iff.mp hT
    by_cases hIS : subBool I S = true <;> by_cases hJT : subBool J T = true
    · simp only [hIS, hJT, ite_true, Bool.and_self]
      have hISlen : I.length ≤ S.length :=
        ((pairwise_sublist_iff_subset hIspec.2.1 hSspec.2.1).mpr (subBool_eq_true_iff.mp hIS)).length_le
      have hJTlen : J.length ≤ T.length :=
        ((pairwise_sublist_iff_subset hJspec.2.1 hTspec.2.1).mpr (subBool_eq_true_iff.mp hJT)).length_le
      have hsum := unionSorted_length_add_interSorted_length I J
      have hinter_le : (interSorted I J).length ≤ I.length := interSorted_length_le_left I J
      have hexpP : (unionSorted I J).length + (S.length - I.length) + (T.length - J.length) =
          S.length + T.length - (interSorted I J).length := by omega
      by_cases hkap : hasKAP k (unionSorted I J) = true
      · simp only [hkap, ite_true]
        calc
          p ^ (unionSorted I J).length * (p + q) ^ (interSorted I J).length *
              ((-1 : Int) ^ (S.length - I.length) * p ^ (S.length - I.length) * vHat r N p q v S) *
              ((-1 : Int) ^ (T.length - J.length) * p ^ (T.length - J.length) * vHat r N p q v T)
            = ((-1 : Int) ^ (S.length - I.length) * (-1 : Int) ^ (T.length - J.length)) *
              ((p ^ (unionSorted I J).length * p ^ (S.length - I.length)) * p ^ (T.length - J.length)) *
              (p + q) ^ (interSorted I J).length * vHat r N p q v S * vHat r N p q v T := by ac_rfl
          _ = (-1 : Int) ^ ((S.length - I.length) + (T.length - J.length)) *
              p ^ (S.length + T.length - (interSorted I J).length) *
              (p + q) ^ (interSorted I J).length * vHat r N p q v S * vHat r N p q v T := by
                rw [← Int.pow_add, ← Int.pow_add, ← Int.pow_add, hexpP]
      · simp [hkap]
    · simp [hIS, hJT]
    · simp [hIS, hJT]
    · simp [hIS, hJT]
  rw [hstep1]
  -- Step 2: Swap sums `(I, J, S, T)` → `(S, T, I, J)` and collapse `I ⊆ S`, `J ⊆ T` to `powerList`.
  have hswap1 : ∀ I ∈ subsetsLe N r,
      sumList (subsetsLe N r) (fun J =>
        sumList (subsetsLe N r) (fun S =>
          sumList (subsetsLe N r) (fun T =>
            if subBool I S && subBool J T then
              (if hasKAP k (unionSorted I J) then
                (-1 : Int) ^ ((S.length - I.length) + (T.length - J.length)) *
                p ^ (S.length + T.length - (interSorted I J).length) *
                (p + q) ^ (interSorted I J).length
              else 0) * vHat r N p q v S * vHat r N p q v T
            else 0))) =
      sumList (subsetsLe N r) (fun S =>
        sumList (subsetsLe N r) (fun T =>
          sumList (subsetsLe N r) (fun J =>
            if subBool I S && subBool J T then
              (if hasKAP k (unionSorted I J) then
                (-1 : Int) ^ ((S.length - I.length) + (T.length - J.length)) *
                p ^ (S.length + T.length - (interSorted I J).length) *
                (p + q) ^ (interSorted I J).length
              else 0) * vHat r N p q v S * vHat r N p q v T
            else 0))) := by
    intro I _
    rw [sumList_swap]
    apply sumList_congr; intro S _
    rw [sumList_swap]
  rw [sumList_congr hswap1, sumList_swap]
  apply sumList_congr; intro S hS
  rw [sumList_swap]
  apply sumList_congr; intro T hT
  unfold walshPerturbCoeff
  rw [← sumList_mul_right, ← sumList_mul_right]
  have hcollapseI :
      sumList (subsetsLe N r) (fun I =>
        sumList (subsetsLe N r) (fun J =>
          if subBool I S && subBool J T then
            (if hasKAP k (unionSorted I J) then
              (-1 : Int) ^ ((S.length - I.length) + (T.length - J.length)) *
              p ^ (S.length + T.length - (interSorted I J).length) *
              (p + q) ^ (interSorted I J).length
            else 0) * vHat r N p q v S * vHat r N p q v T
          else 0)) =
      sumList (subsetsLe N r) (fun I =>
        if subBool I S then
          sumList (subsetsLe N r) (fun J =>
            if subBool J T then
              (if hasKAP k (unionSorted I J) then
                (-1 : Int) ^ ((S.length - I.length) + (T.length - J.length)) *
                p ^ (S.length + T.length - (interSorted I J).length) *
                (p + q) ^ (interSorted I J).length
              else 0) * vHat r N p q v S * vHat r N p q v T
            else 0)
        else 0) := by
    apply sumList_congr; intro I _
    by_cases hIS : subBool I S = true
    · simp only [hIS, ite_true, Bool.true_and]
    · simp only [hIS, Bool.false_eq_true, ite_false, Bool.false_and]
      exact sumList_zero _
  rw [hcollapseI, sumList_sublists_indicator hS]
  apply sumList_congr; intro I _
  rw [sumList_sublists_indicator hT, ← sumList_mul_right, ← sumList_mul_right]

/-! ## Section 3. Isolated-Element Walsh Annihilation & 3-Line Rigidity -/

/-- Monotonicity of `hasKAP`: if `U ⊆ V` and `hasKAP k U = true`, then `hasKAP k V = true`. -/
theorem hasKAP_mono {k : Nat} {U V : List Nat} (hsub : ∀ x ∈ U, x ∈ V)
    (hkap : hasKAP k U = true) : hasKAP k V = true := by
  unfold hasKAP at hkap ⊢
  rw [List.any_eq_true] at hkap ⊢
  rcases hkap with ⟨a, ha, hb⟩
  rw [List.any_eq_true] at hb
  rcases hb with ⟨b, hb, hcond⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  refine ⟨a, hsub a ha, ?_⟩
  rw [List.any_eq_true]
  refine ⟨b, hsub b hb, ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hcond.1, ?_⟩
  unfold hasAPFrom at hcond ⊢
  rw [List.all_eq_true] at hcond ⊢
  intro t ht
  exact List.contains_iff_mem.mpr (hsub _ (List.contains_iff_mem.mp (hcond.2 t ht)))

/-- If `hasKAP k U = true` (with `k ≥ 2`), there exist `a, d` (`d > 0`) such that
    every `a + t * d` (`t < k`) lies in `U`. -/
theorem hasKAP_exists_ap {k : Nat} {U : List Nat} (hkap : hasKAP k U = true) :
    ∃ a d : Nat, 0 < d ∧ ∀ t < k, a + t * d ∈ U := by
  unfold hasKAP at hkap
  rw [List.any_eq_true] at hkap
  rcases hkap with ⟨a, _, hb⟩
  rw [List.any_eq_true] at hb
  rcases hb with ⟨b, _, hcond⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  refine ⟨a, b - a, by omega, ?_⟩
  intro t ht
  unfold hasAPFrom at hcond
  rw [List.all_eq_true] at hcond
  exact List.contains_iff_mem.mp (hcond.2 t (List.mem_range.mpr ht))

/-- Conversely, if `a + t * d ∈ U` for all `t < k` (`d > 0`, `k ≥ 2`), then `hasKAP k U = true`. -/
theorem hasKAP_of_exists_ap {k : Nat} (hk : 2 ≤ k) {U : List Nat}
    {a d : Nat} (hd : 0 < d) (hap : ∀ t < k, a + t * d ∈ U) :
    hasKAP k U = true := by
  unfold hasKAP
  rw [List.any_eq_true]
  have ha : a ∈ U := by
    have := hap 0 (by omega); simp at this; exact this
  have hb : a + d ∈ U := by
    have := hap 1 (by omega); simp at this; exact this
  refine ⟨a, ha, ?_⟩
  rw [List.any_eq_true]
  refine ⟨a + d, hb, ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by omega, ?_⟩
  have hsub : a + d - a = d := by omega
  rw [hsub]
  unfold hasAPFrom
  rw [List.all_eq_true]
  intro t ht
  rw [List.mem_range] at ht
  exact List.contains_iff_mem.mpr (hap t ht)

/-- 10-line general pairing cancellation on `powerList (T1 ++ y :: T2)`. -/
theorem sumList_powerList_cancel_elem {α : Type} (y : α) (T1 T2 : List α)
    (f : List α → Int)
    (hpair : ∀ A B, A.Sublist T1 → B.Sublist T2 → f (A ++ y :: B) = - f (A ++ B)) :
    sumList (powerList (T1 ++ y :: T2)) f = 0 := by
  induction T1 generalizing f with
  | nil =>
    simp only [List.nil_append, powerList, sumList_append, sumList_map]
    have hneg : sumList (powerList T2) (fun B => f (y :: B)) =
        - sumList (powerList T2) f := by
      rw [← sumList_neg]
      apply sumList_congr; intro B hB
      exact hpair [] B List.Sublist.slnil (mem_powerList_iff.mp hB)
    rw [hneg]; omega
  | cons a T1' ih =>
    simp only [List.cons_append, powerList, sumList_append, sumList_map]
    have h1 : sumList (powerList (T1' ++ y :: T2)) f = 0 :=
      ih f (fun A B hA hB => hpair A B (List.Sublist.cons a hA) hB)
    have h2 : sumList (powerList (T1' ++ y :: T2)) (fun L => f (a :: L)) = 0 :=
      ih (fun L => f (a :: L)) (fun A B hA hB => hpair (a :: A) B (List.Sublist.cons_cons a hA) hB)
    rw [h1, h2]; rfl

/-- **ISOLATED-ELEMENT WALSH ANNIHILATION LEMMA:**
    Let `S, T` be strictly sorted, `k ≥ 2`, and `y ∈ T` with `y ∉ S`.
    If `y` does not belong to ANY `k`-AP contained in `unionSorted S T`, then
      `walshPerturbCoeff k p q S T = 0` identically for all `p, q : Int`! -/
theorem walshPerturbCoeff_eq_zero_of_isolated_right {k : Nat} (hk : 2 ≤ k) (p q : Int)
    {S T : List Nat} (hSpw : S.Pairwise (· < ·)) (hTpw : T.Pairwise (· < ·))
    {y : Nat} (hyT : y ∈ T) (hyS : y ∉ S)
    (hiso : ∀ a d : Nat, 0 < d → (∀ t < k, a + t * d ∈ unionSorted S T) →
      ∀ t < k, a + t * d ≠ y) :
    walshPerturbCoeff k p q S T = 0 := by
  rcases List.append_of_mem hyT with ⟨T1, T2, hTeq⟩
  subst hTeq
  unfold walshPerturbCoeff
  apply sumList_eq_zero; intro I hI
  have hIsubS : I.Sublist S := mem_powerList_iff.mp hI
  have hIpw : I.Pairwise (· < ·) := hSpw.sublist hIsubS
  have hyI : y ∉ I := fun hy => hyS (hIsubS.subset hy)
  apply sumList_powerList_cancel_elem y T1 T2
  intro A B hA hB
  have hAB_sub : (A ++ B).Sublist (T1 ++ y :: T2) :=
    hA.append (List.Sublist.cons y hB)
  have hAyB_sub : (A ++ y :: B).Sublist (T1 ++ y :: T2) :=
    hA.append (List.Sublist.cons_cons y hB)
  have hAB_pw : (A ++ B).Pairwise (· < ·) := hTpw.sublist hAB_sub
  have hAyB_pw : (A ++ y :: B).Pairwise (· < ·) := hTpw.sublist hAyB_sub
  -- 1. `interSorted I (A ++ y :: B) = interSorted I (A ++ B)` since `y ∉ I`.
  have hinter_eq : interSorted I (A ++ y :: B) = interSorted I (A ++ B) := by
    apply eq_of_pairwise_mem_iff (interSorted_pairwise hIpw hAyB_pw) (interSorted_pairwise hIpw hAB_pw)
    intro z
    rw [mem_interSorted_iff hIpw hAyB_pw, mem_interSorted_iff hIpw hAB_pw]
    simp only [List.mem_append, List.mem_cons]
    constructor
    · rintro ⟨hzI, hzA | rfl | hzB⟩
      · exact ⟨hzI, Or.inl hzA⟩
      · exact absurd hzI hyI
      · exact ⟨hzI, Or.inr hzB⟩
    · rintro ⟨hzI, hzA | hzB⟩
      · exact ⟨hzI, Or.inl hzA⟩
      · exact ⟨hzI, Or.inr (Or.inr hzB)⟩
  -- 2. `hasKAP k (unionSorted I (A ++ y :: B)) = hasKAP k (unionSorted I (A ++ B))`.
  have hkap_eq : hasKAP k (unionSorted I (A ++ y :: B)) = hasKAP k (unionSorted I (A ++ B)) := by
    cases h1 : hasKAP k (unionSorted I (A ++ y :: B))
    · cases h2 : hasKAP k (unionSorted I (A ++ B))
      · rfl
      · exfalso
        have hmono := hasKAP_mono (U := unionSorted I (A ++ B)) (V := unionSorted I (A ++ y :: B))
          (fun z hz => by
            rw [mem_unionSorted_iff] at hz ⊢
            rcases hz with hzI | hzAB
            · exact Or.inl hzI
            · rw [List.mem_append] at hzAB
              rcases hzAB with hzA | hzB
              · exact Or.inr (List.mem_append.mpr (Or.inl hzA))
              · exact Or.inr (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem y hzB)))) h2
        rw [hmono] at h1; cases h1
    · symm
      rcases hasKAP_exists_ap h1 with ⟨a, d, hd, hap⟩
      have hapST : ∀ t < k, a + t * d ∈ unionSorted S (T1 ++ y :: T2) := by
        intro t ht
        have hmem := hap t ht
        rw [mem_unionSorted_iff] at hmem ⊢
        rcases hmem with hI' | hAyB'
        · exact Or.inl (hIsubS.subset hI')
        · exact Or.inr (hAyB_sub.subset hAyB')
      apply hasKAP_of_exists_ap hk hd
      intro t ht
      have hmem := hap t ht
      have hney := hiso a d hd hapST t ht
      rw [mem_unionSorted_iff] at hmem ⊢
      rcases hmem with hI' | hAyB'
      · exact Or.inl hI'
      · simp only [List.mem_append, List.mem_cons] at hAyB'
        rcases hAyB' with hA' | heq | hB'
        · exact Or.inr (List.mem_append.mpr (Or.inl hA'))
        · exact absurd heq hney
        · exact Or.inr (List.mem_append.mpr (Or.inr hB'))
  -- 3. Length parity flips `(-1)^(...)`!
  rw [hkap_eq, hinter_eq]
  by_cases hkap : hasKAP k (unionSorted I (A ++ B)) = true
  · simp only [hkap, ite_true]
    have hlen1 : (A ++ y :: B).length ≤ (T1 ++ y :: T2).length := hAyB_sub.length_le
    have hlen2 : (A ++ y :: B).length = (A ++ B).length + 1 := by simp; omega
    have hexp :
        ((S.length - I.length) + ((T1 ++ y :: T2).length - (A ++ B).length)) =
        ((S.length - I.length) + ((T1 ++ y :: T2).length - (A ++ y :: B).length)) + 1 := by omega
    rw [hexp, Int.pow_succ]
    simp only [Int.mul_neg, Int.mul_one, Int.neg_mul, Int.neg_neg]
  · simp [hkap]

/-- Explicit `k`-AP list `[a, a + d, ..., a + (k - 1) * d]`. -/
def apListGen (k a d : Nat) : List Nat :=
  (List.range k).map (fun t => a + t * d)

theorem apListGen_length (k a d : Nat) : (apListGen k a d).length = k := by
  simp [apListGen]

theorem mem_apListGen_iff (k a d z : Nat) :
    z ∈ apListGen k a d ↔ ∃ t < k, a + t * d = z := by
  simp [apListGen, List.mem_map, List.mem_range]

theorem apListGen_pairwise {k a d : Nat} (hd : 0 < d) :
    (apListGen k a d).Pairwise (· < ·) := by
  unfold apListGen
  rw [List.pairwise_map]
  have hrange : (List.range k).Pairwise (· < ·) := by
    induction k with
    | zero => exact List.Pairwise.nil
    | succ m ih =>
      rw [List.range_succ, List.pairwise_append]
      refine ⟨ih, List.pairwise_singleton _ _, ?_⟩
      intro x hx y hy
      rw [List.mem_range] at hx; rw [List.mem_singleton] at hy; subst hy; exact hx
  refine hrange.imp ?_
  intro x y hxy
  have : x * d < y * d := Nat.mul_lt_mul_of_pos_right hxy hd
  omega

/-- Explicit `N`-independent candidate element pool `candElems k S`:
    `S` together with every `k`-AP passing through any ordered pair `(a < b)` in `S`. -/
def candElems (k : Nat) (S : List Nat) : List Nat :=
  S ++ (S.flatMap fun a =>
    S.flatMap fun b =>
      if a < b then
        (List.range k).flatMap fun i =>
          (List.range k).flatMap fun j =>
            if i < j ∧ (b - a) % (j - i) = 0 ∧ i * ((b - a) / (j - i)) ≤ a then
              let d := (b - a) / (j - i)
              let s := a - i * d
              apListGen k s d
            else []
      else [])

/-- Helper: length of `flatMap` bounded by `L.length * B`. -/
theorem flatMap_length_le {α β : Type} (L : List α) (f : α → List β) (B : Nat)
    (h : ∀ x ∈ L, (f x).length ≤ B) :
    (L.flatMap f).length ≤ L.length * B := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

theorem candElems_length_le (k : Nat) (S : List Nat) :
    (candElems k S).length ≤ S.length + S.length * S.length * k * k * k := by
  unfold candElems
  rw [List.length_append]
  have h1 : (S.flatMap fun a =>
      S.flatMap fun b =>
        if a < b then
          (List.range k).flatMap fun i =>
            (List.range k).flatMap fun j =>
              if i < j ∧ (b - a) % (j - i) = 0 ∧ i * ((b - a) / (j - i)) ≤ a then
                apListGen k (a - i * ((b - a) / (j - i))) ((b - a) / (j - i))
              else []
        else []).length ≤ S.length * (S.length * (k * (k * k))) := by
    apply flatMap_length_le; intro a _
    apply flatMap_length_le; intro b _
    split
    · have h2 : ((List.range k).flatMap fun i =>
          (List.range k).flatMap fun j =>
            if i < j ∧ (b - a) % (j - i) = 0 ∧ i * ((b - a) / (j - i)) ≤ a then
              apListGen k (a - i * ((b - a) / (j - i))) ((b - a) / (j - i))
            else []).length ≤ (List.range k).length * (k * k) := by
        apply flatMap_length_le; intro i _
        have h3 : ((List.range k).flatMap fun j =>
            if i < j ∧ (b - a) % (j - i) = 0 ∧ i * ((b - a) / (j - i)) ≤ a then
              apListGen k (a - i * ((b - a) / (j - i))) ((b - a) / (j - i))
            else []).length ≤ (List.range k).length * k := by
          apply flatMap_length_le; intro j _
          split
          · rw [apListGen_length]; exact Nat.le_refl k
          · simp
        simpa [List.length_range] using h3
      simpa [List.length_range] using h2
    · simp
  have hassoc : S.length * (S.length * (k * (k * k))) =
      S.length * S.length * k * k * k := by ac_rfl
  rw [hassoc] at h1
  exact Nat.add_le_add_left h1 S.length

/-- **3-LINE RIGIDITY LEMMA:**
    If `r + 2 ≤ k`, `|T| ≤ r`, and a `k`-AP `P = apListGen k s d` (`d > 0`) lies inside
    `unionSorted S T`, then `P` intersects `S` in at least `k - r ≥ 2` elements, and hence
    EVERY element of `P` belongs to `candElems k S`! -/
theorem ap_subset_candElems_of_le_k_sub_two {k r : Nat} (hkr : r + 2 ≤ k)
    {S T : List Nat} (hTpw : T.Pairwise (· < ·)) (hTlen : T.length ≤ r)
    {s d : Nat} (hd : 0 < d) (hap : ∀ t < k, s + t * d ∈ unionSorted S T) :
    ∀ t < k, s + t * d ∈ candElems k S := by
  let P := apListGen k s d
  have hPpw : P.Pairwise (· < ·) := apListGen_pairwise hd
  have hPlen : P.length = k := apListGen_length k s d
  let PS := P.filter (fun x => S.contains x)
  let PnotS := P.filter (fun x => !(S.contains x))
  -- Split `P.length = PS.length + PnotS.length`
  have hsplit : ∀ (L : List Nat) (p : Nat → Bool),
      (L.filter p).length + (L.filter (fun x => !(p x))).length = L.length := by
    intro L p
    induction L with
    | nil => rfl
    | cons x xs ih =>
      cases hpx : p x <;> simp [List.filter, hpx] <;> omega
  have hsum_len : PS.length + PnotS.length = k := by
    rw [← hPlen]; exact hsplit P (fun x => S.contains x)
  -- Every element of `PnotS` is in `T`, so `PnotS.Sublist T`, hence `PnotS.length ≤ r`.
  have hPnotS_pw : PnotS.Pairwise (· < ·) := hPpw.filter _
  have hPnotS_subT : ∀ x ∈ PnotS, x ∈ T := by
    intro x hx
    rw [List.mem_filter] at hx
    rcases (mem_apListGen_iff k s d x).mp hx.1 with ⟨t, ht, rfl⟩
    have hmem := hap t ht
    rw [mem_unionSorted_iff] at hmem
    rcases hmem with hS | hT
    · have hcont : S.contains (s + t * d) = true := List.contains_iff_mem.mpr hS
      rw [hcont] at hx; simp at hx
    · exact hT
  have hPnotS_le : PnotS.length ≤ r := by
    have hsub : PnotS.Sublist T := (pairwise_sublist_iff_subset hPnotS_pw hTpw).mpr hPnotS_subT
    exact Nat.le_trans hsub.length_le hTlen
  -- Hence `PS.length ≥ 2`, giving two distinct elements `a < b` in `PS`!
  have hPS_ge2 : 2 ≤ PS.length := by omega
  have hPS_pw : PS.Pairwise (· < ·) := hPpw.filter _
  cases hPS_eq : PS with
  | nil => rw [hPS_eq] at hPS_ge2; simp at hPS_ge2
  | cons a rest =>
    cases rest with
    | nil => rw [hPS_eq] at hPS_ge2; simp at hPS_ge2
    | cons b rest' =>
      rw [hPS_eq, List.pairwise_cons] at hPS_pw
      have hab : a < b := hPS_pw.1 b (List.mem_cons_self ..)
      have ha_PS : a ∈ PS := by rw [hPS_eq]; exact List.mem_cons_self ..
      have hb_PS : b ∈ PS := by rw [hPS_eq]; exact List.mem_cons_of_mem a (List.mem_cons_self ..)
      have haS : a ∈ S := List.contains_iff_mem.mp (List.mem_filter.mp ha_PS).2
      have hbS : b ∈ S := List.contains_iff_mem.mp (List.mem_filter.mp hb_PS).2
      rcases (mem_apListGen_iff k s d a).mp (List.mem_filter.mp ha_PS).1 with ⟨i, hi, rfl⟩
      rcases (mem_apListGen_iff k s d b).mp (List.mem_filter.mp hb_PS).1 with ⟨j, hj, rfl⟩
      have hij : i < j :=
        match Nat.lt_or_ge i j with
        | Or.inl h => h
        | Or.inr hle => by
          have : j * d ≤ i * d := Nat.mul_le_mul_right d hle
          omega
      have hdiff : (s + j * d) - (s + i * d) = (j - i) * d := by
        have h1 : (j - i) * d = j * d - i * d := Nat.sub_mul j i d
        have h2 : i * d ≤ j * d := Nat.mul_le_mul_right d (by omega)
        omega
      have hji_pos : 0 < j - i := by omega
      have hmod : ((s + j * d) - (s + i * d)) % (j - i) = 0 := by
        rw [hdiff, Nat.mul_mod_right]
      have hdiv : ((s + j * d) - (s + i * d)) / (j - i) = d := by
        rw [hdiff, Nat.mul_div_cancel_left d hji_pos]
      have hid_le : i * d ≤ s + i * d := Nat.le_add_left _ _
      have hs_eq : (s + i * d) - i * d = s := by omega
      intro t ht
      unfold candElems
      rw [List.mem_append]; right
      rw [List.mem_flatMap]; refine ⟨s + i * d, haS, ?_⟩
      rw [List.mem_flatMap]; refine ⟨s + j * d, hbS, ?_⟩
      simp only [hab, ite_true]
      rw [List.mem_flatMap]; refine ⟨i, List.mem_range.mpr hi, ?_⟩
      rw [List.mem_flatMap]; refine ⟨j, List.mem_range.mpr hj, ?_⟩
      simp only [hij, hmod, hdiv, hid_le, hs_eq, and_self, ite_true]
      exact (mem_apListGen_iff k s d _).mpr ⟨t, ht, rfl⟩

/-- All lists of length `≤ m` drawn from elements of `L` (for instant `≤ (|L|+1)^m` counting). -/
def tuplesLe (L : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | m + 1 => [[]] ++ L.flatMap (fun x => (tuplesLe L m).map (fun t => x :: t))

theorem tuplesLe_length_le (L : List Nat) (m : Nat) :
    (tuplesLe L m).length ≤ (L.length + 1) ^ m := by
  induction m with
  | zero => simp [tuplesLe]
  | succ m ih =>
    simp only [tuplesLe, List.length_append, List.length_singleton]
    have hfm : (L.flatMap (fun x => (tuplesLe L m).map (fun t => x :: t))).length ≤
        L.length * (L.length + 1) ^ m := by
      apply flatMap_length_le; intro x _
      rw [List.length_map]; exact ih
    have hpow : (L.length + 1) ^ (m + 1) = L.length * (L.length + 1) ^ m + (L.length + 1) ^ m := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.add_mul, Nat.one_mul]
    have hpos : 1 ≤ (L.length + 1) ^ m := Nat.pow_pos (by omega)
    omega

theorem mem_tuplesLe_of_subset {L T : List Nat} {m : Nat}
    (hlen : T.length ≤ m) (hsub : ∀ x ∈ T, x ∈ L) :
    T ∈ tuplesLe L m := by
  induction T generalizing m with
  | nil =>
    cases m <;> simp [tuplesLe]
  | cons x xs ih =>
    cases m with
    | zero => simp at hlen
    | succ m' =>
      simp only [tuplesLe, List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_map]
      right
      refine ⟨x, hsub x (List.mem_cons_self ..), xs, ?_, rfl⟩
      exact ih (by simp at hlen; omega) (fun y hy => hsub y (List.mem_cons_of_mem x hy))

/-- **UNIVERSAL ROW-DEGREE CONSTANT `M_univ k r`:**
    For every `S ∈ subsetsLe N r`, the number of `T ∈ subsetsLe N r` with
    `walshPerturbCoeff k p q S T ≠ 0` is at most `(r + r * r * k * k * k + 1) ^ r`! -/
def M_univ (k r : Nat) : Nat :=
  (r + r * r * k * k * k + 1) ^ r

theorem M_univ_pos (k r : Nat) : 1 ≤ M_univ k r :=
  Nat.pow_pos (by omega)

theorem walshPerturbCoeff_nonzero_mem_tuplesLe {k r N : Nat} (hk : 2 ≤ k) (hkr : r + 2 ≤ k)
    (p q : Int) {S T : List Nat} (hS : S ∈ subsetsLe N r) (hT : T ∈ subsetsLe N r)
    (hne : walshPerturbCoeff k p q S T ≠ 0) :
    T ∈ tuplesLe (candElems k S) r := by
  have hSspec := mem_subsetsLe_iff.mp hS
  have hTspec := mem_subsetsLe_iff.mp hT
  apply mem_tuplesLe_of_subset hTspec.1
  intro y hyT
  by_cases hyS : y ∈ S
  · unfold candElems; exact List.mem_append.mpr (Or.inl hyS)
  · -- By contrapositive of `walshPerturbCoeff_eq_zero_of_isolated_right`, `y` MUST lie in a `k`-AP
    -- inside `unionSorted S T`!
    have hex : ∃ a d : Nat, 0 < d ∧ (∀ t < k, a + t * d ∈ unionSorted S T) ∧
        ∃ t < k, a + t * d = y := by
      -- Decidable search over pairs `(a, b)` in `unionSorted S T`!
      let U := unionSorted S T
      have hnot_iso : ¬ (∀ a d : Nat, 0 < d → (∀ t < k, a + t * d ∈ U) → ∀ t < k, a + t * d ≠ y) := by
        intro hiso
        exact hne (walshPerturbCoeff_eq_zero_of_isolated_right hk p q hSspec.2.1 hTspec.2.1 hyT hyS hiso)
      -- Constructively extract `(a, b, t)` using decidable finite list predicates (ZERO `Classical.choice`!)
      let okPair (a b : Nat) : Bool :=
        (a < b) && hasAPFrom k a (b - a) U && (List.range k).any (fun t => a + t * (b - a) == y)
      by_cases hany : U.any (fun a => U.any (fun b => okPair a b)) = true
      · rw [List.any_eq_true] at hany
        rcases hany with ⟨a, _, hb⟩
        rw [List.any_eq_true] at hb
        rcases hb with ⟨b, _, hok⟩
        simp only [okPair, Bool.and_eq_true, decide_eq_true_eq] at hok
        rcases hok with ⟨⟨hab, hap⟩, ht⟩
        rw [List.any_eq_true] at ht
        rcases ht with ⟨t0, ht0, heq0⟩
        rw [List.mem_range] at ht0
        rw [beq_iff_eq] at heq0
        refine ⟨a, b - a, by omega, ?_, t0, ht0, heq0⟩
        intro t ht'
        unfold hasAPFrom at hap
        rw [List.all_eq_true] at hap
        exact List.contains_iff_mem.mp (hap t (List.mem_range.mpr ht'))
      · exfalso; apply hnot_iso
        intro a d hd hap t0 ht0 heq0
        apply hany
        rw [List.any_eq_true]
        have haU : a ∈ U := by have := hap 0 (by omega); simp at this; exact this
        have hbU : a + d ∈ U := by have := hap 1 (by omega); simp at this; exact this
        refine ⟨a, haU, ?_⟩
        rw [List.any_eq_true]
        refine ⟨a + d, hbU, ?_⟩
        simp only [okPair, Bool.and_eq_true, decide_eq_true_eq]
        have hsub : a + d - a = d := by omega
        refine ⟨⟨by omega, ?_⟩, ?_⟩
        · rw [hsub]; unfold hasAPFrom; rw [List.all_eq_true]
          intro t ht; rw [List.mem_range] at ht
          exact List.contains_iff_mem.mpr (hap t ht)
        · rw [hsub, List.any_eq_true]
          exact ⟨t0, List.mem_range.mpr ht0, beq_iff_eq.mpr heq0⟩
    rcases hex with ⟨a, d, hd, hap, t0, ht0, rfl⟩
    exact ap_subset_candElems_of_le_k_sub_two hkr hTspec.2.1 hTspec.1 hd hap t0 ht0

/-- Standard Nodup filter-length bound against any superset list `C`. -/
theorem nodup_filter_length_le_list {α : Type} [DecidableEq α]
    {L C : List α} (hL : L.Nodup) (hsub : ∀ x ∈ L, x ∈ C) :
    L.length ≤ C.length := by
  induction L generalizing C with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hL
    have haC : a ∈ C := hsub a (List.mem_cons_self ..)
    have hsubE : ∀ x ∈ as, x ∈ C.erase a := by
      intro x hx
      have hxC : x ∈ C := hsub x (List.mem_cons_of_mem a hx)
      have hne : x ≠ a := fun h => hL.1 (h ▸ hx)
      have herase_mem : ∀ (M : List α), x ∈ M → x ∈ M.erase a := by
        intro M hM
        induction M with
        | nil => cases hM
        | cons y ys ihC =>
          by_cases hya : y = a
          · subst hya
            simp only [List.erase_cons_head]
            rcases List.mem_cons.mp hM with rfl | h'
            · exact absurd rfl hne
            · exact h'
          · have hne' : (y == a) = false := beq_false_of_ne hya
            simp only [List.erase_cons, hne', Bool.false_eq_true, ite_false, List.mem_cons]
            rcases List.mem_cons.mp hM with rfl | h'
            · exact Or.inl rfl
            · exact Or.inr (ihC h')
      exact herase_mem C hxC
    have hlenE : (C.erase a).length + 1 = C.length := by
      clear ih hL hsub hsubE
      induction C with
      | nil => cases haC
      | cons y ys ihC =>
        by_cases hya : y = a
        · subst hya; simp [List.erase_cons_head]
        · have hne' : (y == a) = false := beq_false_of_ne hya
          have ha' : a ∈ ys := by
            rcases List.mem_cons.mp haC with rfl | h'
            · exact absurd rfl hya
            · exact h'
          simp only [List.erase_cons, hne', Bool.false_eq_true, ite_false, List.length_cons]
          have := ihC ha'; omega
    have hrec := ih hL.2 hsubE
    simp only [List.length_cons]; omega

theorem walshPerturbCoeff_row_count_le {k r N : Nat} (hk : 2 ≤ k) (hkr : r + 2 ≤ k)
    (p q : Int) {S : List Nat} (hS : S ∈ subsetsLe N r) :
    ((subsetsLe N r).filter (fun T => decide (walshPerturbCoeff k p q S T ≠ 0))).length ≤
      M_univ k r := by
  have hSlen : S.length ≤ r := (mem_subsetsLe_iff.mp hS).1
  have h1 : ((subsetsLe N r).filter (fun T => decide (walshPerturbCoeff k p q S T ≠ 0))).length ≤
      (tuplesLe (candElems k S) r).length := by
    apply nodup_filter_length_le_list ((subsetsLe_nodup N r).filter _)
    intro T hT
    rw [List.mem_filter, decide_eq_true_eq] at hT
    exact walshPerturbCoeff_nonzero_mem_tuplesLe hk hkr p q hS hT.1 hT.2
  have h2 := tuplesLe_length_le (candElems k S) r
  have h3 : (candElems k S).length + 1 ≤ r + r * r * k * k * k + 1 := by
    have hce := candElems_length_le k S
    have hsq : S.length * S.length ≤ r * r := Nat.mul_le_mul hSlen hSlen
    have hmul : S.length * S.length * k * k * k ≤ r * r * k * k * k :=
      Nat.mul_le_mul_right k (Nat.mul_le_mul_right k (Nat.mul_le_mul_right k hsq))
    omega
  exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.pow_le_pow_left h3 r))

/-! ## Section 4. Coefficient Magnitude Bound, Integer AM-GM & Universal `(k - 2)` Theorem -/

theorem powerList_length {α : Type} (L : List α) : (powerList L).length = 2 ^ L.length := by
  induction L with
  | nil => simp [powerList]
  | cons _ xs ih =>
    simp only [powerList, List.length_append, List.length_map, List.length_cons, ih, Nat.pow_succ]
    omega

theorem sumList_abs_le {α : Type} {L : List α} {f : α → Int} {B : Int} (_hB : 0 ≤ B)
    (h : ∀ x ∈ L, -B ≤ f x ∧ f x ≤ B) :
    -(L.length : Int) * B ≤ sumList L f ∧ sumList L f ≤ (L.length : Int) * B := by
  induction L with
  | nil => simp [sumList]
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [sumList, List.length_cons, Int.natCast_succ, Int.add_mul, Int.one_mul, Int.neg_add]
    omega

/-- Monotonicity of `interSorted` length under sublists (`I ⊆ S`, `J ⊆ T`). -/
theorem interSorted_length_le_of_sublist {I J S T : List Nat}
    (hSpw : S.Pairwise (· < ·)) (hTpw : T.Pairwise (· < ·))
    (hI : I.Sublist S) (hJ : J.Sublist T) :
    (interSorted I J).length ≤ (interSorted S T).length := by
  have hIpw : I.Pairwise (· < ·) := hSpw.sublist hI
  have hJpw : J.Pairwise (· < ·) := hTpw.sublist hJ
  have hsub : (interSorted I J).Sublist (interSorted S T) := by
    rw [pairwise_sublist_iff_subset (interSorted_pairwise hIpw hJpw) (interSorted_pairwise hSpw hTpw)]
    intro z hz
    rw [mem_interSorted_iff hIpw hJpw] at hz
    rw [mem_interSorted_iff hSpw hTpw]
    exact ⟨hI.subset hz.1, hJ.subset hz.2⟩
  exact hsub.length_le

/-- If `walshPerturbCoeff k p q S T ≠ 0`, then `hasKAP k (unionSorted S T) = true`
    and hence `k ≤ (unionSorted S T).length`. -/
theorem length_unionSorted_ge_k_of_walshPerturbCoeff_ne_zero {k : Nat} (_hk : 2 ≤ k) (p q : Int)
    {S T : List Nat} (hSpw : S.Pairwise (· < ·)) (hTpw : T.Pairwise (· < ·))
    (hne : walshPerturbCoeff k p q S T ≠ 0) :
    k ≤ (unionSorted S T).length := by
  have hkapST : hasKAP k (unionSorted S T) = true := by
    cases h : hasKAP k (unionSorted S T)
    · exfalso; apply hne
      unfold walshPerturbCoeff
      apply sumList_eq_zero; intro I hI
      apply sumList_eq_zero; intro J hJ
      have hfalse : hasKAP k (unionSorted I J) = false := by
        cases hIJ : hasKAP k (unionSorted I J)
        · rfl
        · exfalso
          have hmono := hasKAP_mono (U := unionSorted I J) (V := unionSorted S T) (fun z hz => by
            rw [mem_unionSorted_iff] at hz ⊢
            rcases hz with hzI | hzJ
            · exact Or.inl ((mem_powerList_iff.mp hI).subset hzI)
            · exact Or.inr ((mem_powerList_iff.mp hJ).subset hzJ)) hIJ
          rw [hmono] at h; cases h
      simp [hfalse]
    · rfl
  rcases hasKAP_exists_ap hkapST with ⟨a, d, hd, hap⟩
  have hPsub : (apListGen k a d).Sublist (unionSorted S T) := by
    rw [pairwise_sublist_iff_subset (apListGen_pairwise hd) (unionSorted_pairwise hSpw hTpw)]
    intro z hz
    rcases (mem_apListGen_iff k a d z).mp hz with ⟨t, ht, rfl⟩
    exact hap t ht
  have := hPsub.length_le
  rw [apListGen_length] at this
  exact this

theorem int_pow_le_pow_of_le {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) (n : Nat) :
    a ^ n ≤ b ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Int.pow_succ, Int.pow_succ]
    have hb : 0 ≤ b := Int.le_trans ha hab
    have h1 : a ^ m * a ≤ b ^ m * a := Int.mul_le_mul_of_nonneg_right ih ha
    have h2 : b ^ m * a ≤ b ^ m * b := Int.mul_le_mul_of_nonneg_left hab (int_pow_nonneg hb m)
    exact Int.le_trans h1 h2

theorem int_pow_le_pow_right {a : Int} (ha : 1 ≤ a) {m n : Nat} (hmn : m ≤ n) :
    a ^ m ≤ a ^ n := by
  have hk : n = m + (n - m) := by omega
  rw [hk, Int.pow_add]
  have h1 : 1 ≤ a ^ (n - m) := by
    have h := int_pow_le_pow_of_le (a := 1) (b := a) (by omega) ha (n - m)
    simpa [Int.one_pow] using h
  have h2 : a ^ m * 1 ≤ a ^ m * a ^ (n - m) :=
    Int.mul_le_mul_of_nonneg_left h1 (int_pow_nonneg (by omega) m)
  simpa using h2

/-- Magnitude bound on `walshPerturbCoeff k 1 q S T` for `q ≥ 1` and `|S|, |T| ≤ r`:
    `|walshPerturbCoeff k 1 q S T| ≤ (8 : Int) ^ r * q ^ (interSorted S T).length`. -/
theorem walshPerturbCoeff_abs_bound {k r : Nat} {q : Int} (hq : 1 ≤ q)
    {S T : List Nat} (hSpw : S.Pairwise (· < ·)) (hTpw : T.Pairwise (· < ·))
    (hSlen : S.length ≤ r) (hTlen : T.length ≤ r) :
    -((8 : Int) ^ r * q ^ (interSorted S T).length) ≤ walshPerturbCoeff k 1 q S T ∧
    walshPerturbCoeff k 1 q S T ≤ (8 : Int) ^ r * q ^ (interSorted S T).length := by
  let c := (interSorted S T).length
  have hc_le : c ≤ r := Nat.le_trans (interSorted_length_le_left S T) hSlen
  let B : Int := (1 + q) ^ c
  have hB_nn : 0 ≤ B := int_pow_nonneg (by omega) c
  have hterm : ∀ I ∈ powerList S, ∀ J ∈ powerList T,
      -B ≤ (if hasKAP k (unionSorted I J) then
              (-1 : Int) ^ ((S.length - I.length) + (T.length - J.length)) *
              (1 : Int) ^ (S.length + T.length - (interSorted I J).length) *
              (1 + q) ^ (interSorted I J).length
            else 0) ∧
      (if hasKAP k (unionSorted I J) then
              (-1 : Int) ^ ((S.length - I.length) + (T.length - J.length)) *
              (1 : Int) ^ (S.length + T.length - (interSorted I J).length) *
              (1 + q) ^ (interSorted I J).length
            else 0) ≤ B := by
    intro I hI J hJ
    by_cases hkap : hasKAP k (unionSorted I J) = true
    · simp only [hkap, ite_true, Int.one_pow, Int.mul_one]
      have hle_c : (interSorted I J).length ≤ c :=
        interSorted_length_le_of_sublist hSpw hTpw (mem_powerList_iff.mp hI) (mem_powerList_iff.mp hJ)
      have hpow_le : (1 + q) ^ (interSorted I J).length ≤ B :=
        int_pow_le_pow_right (by omega) hle_c
      have hpow_nn : 0 ≤ (1 + q) ^ (interSorted I J).length := int_pow_nonneg (by omega) _
      have hsign : ∀ n : Nat, (-1 : Int) ^ n = 1 ∨ (-1 : Int) ^ n = -1 := by
        intro n; induction n with
        | zero => left; rfl
        | succ m ihm =>
          rw [Int.pow_succ]
          rcases ihm with h | h <;> simp [h]
      rcases hsign ((S.length - I.length) + (T.length - J.length)) with hs | hs
      · rw [hs, Int.one_mul]; omega
      · rw [hs]; omega
    · simp only [hkap, Bool.false_eq_true, ite_false]; omega
  -- Sum over `J` then `I`
  have hinner : ∀ I ∈ powerList S,
      -((powerList T).length : Int) * B ≤
        sumList (powerList T) (fun J =>
          if hasKAP k (unionSorted I J) then
            (-1 : Int) ^ ((S.length - I.length) + (T.length - J.length)) *
            (1 : Int) ^ (S.length + T.length - (interSorted I J).length) *
            (1 + q) ^ (interSorted I J).length
          else 0) ∧
      sumList (powerList T) (fun J =>
          if hasKAP k (unionSorted I J) then
            (-1 : Int) ^ ((S.length - I.length) + (T.length - J.length)) *
            (1 : Int) ^ (S.length + T.length - (interSorted I J).length) *
            (1 + q) ^ (interSorted I J).length
          else 0) ≤ ((powerList T).length : Int) * B :=
    fun I hI => sumList_abs_le hB_nn (hterm I hI)
  have hB2_nn : 0 ≤ ((powerList T).length : Int) * B :=
    Int.mul_nonneg (Int.natCast_nonneg _) hB_nn
  have houter := sumList_abs_le hB2_nn (fun I hI => by
    have hi := hinner I hI
    constructor
    · have : -(((powerList T).length : Int) * B) = -((powerList T).length : Int) * B := by
        rw [Int.neg_mul]
      rw [this]; exact hi.1
    · exact hi.2)
  -- Compare `|powerList S| * |powerList T| * (1 + q)^c ≤ 8^r * q^c`
  have hbound : ((powerList S).length : Int) * (((powerList T).length : Int) * B) ≤
      (8 : Int) ^ r * q ^ c := by
    rw [powerList_length, powerList_length]
    have h2S : ((2 ^ S.length : Nat) : Int) ≤ (2 : Int) ^ r := by
      rw [Int.natCast_pow]; exact int_pow_le_pow_right (by omega) hSlen
    have h2T : ((2 ^ T.length : Nat) : Int) ≤ (2 : Int) ^ r := by
      rw [Int.natCast_pow]; exact int_pow_le_pow_right (by omega) hTlen
    have h1q : B ≤ (2 : Int) ^ c * q ^ c := by
      have h1 : (1 + q) ^ c ≤ (2 * q) ^ c := int_pow_le_pow_of_le (by omega) (by omega) c
      rwa [Int.mul_pow] at h1
    have h2c : (2 : Int) ^ c * q ^ c ≤ (2 : Int) ^ r * q ^ c :=
      Int.mul_le_mul_of_nonneg_right (int_pow_le_pow_right (by omega) hc_le)
        (int_pow_nonneg (by omega) c)
    have hB_le : B ≤ (2 : Int) ^ r * q ^ c := Int.le_trans h1q h2c
    have h1 : ((2 ^ S.length : Nat) : Int) * (((2 ^ T.length : Nat) : Int) * B) ≤
        (2 : Int) ^ r * ((2 : Int) ^ r * ((2 : Int) ^ r * q ^ c)) := by
      apply Int.mul_le_mul h2S
      · exact Int.mul_le_mul h2T hB_le hB_nn (int_pow_nonneg (by omega) r)
      · exact Int.mul_nonneg (Int.natCast_nonneg _) hB_nn
      · exact int_pow_nonneg (by omega) r
    have h8 : (2 : Int) ^ r * ((2 : Int) ^ r * ((2 : Int) ^ r * q ^ c)) = (8 : Int) ^ r * q ^ c := by
      have h8eq : (8 : Int) ^ r = (2 : Int) ^ r * (2 : Int) ^ r * (2 : Int) ^ r := by
        have h222 : (8 : Int) = 2 * 2 * 2 := rfl
        rw [h222, Int.mul_pow, Int.mul_pow]
      rw [h8eq]; ac_rfl
    rwa [h8] at h1
  unfold walshPerturbCoeff
  have hneg_eq : -((powerList S).length : Int) * (((powerList T).length : Int) * B) =
      -(((powerList S).length : Int) * (((powerList T).length : Int) * B)) := by
    rw [Int.neg_mul]
  rw [hneg_eq] at houter
  exact ⟨Int.le_trans (Int.neg_le_neg hbound) houter.1, Int.le_trans houter.2 hbound⟩

/-- **PURE INTEGER WEIGHTED AM-GM (ZERO SQUARE ROOTS):**
    If `0 < A`, `0 ≤ B`, and `C * C ≤ A * B`, then for ALL `x, y : Int`:
      `2 * C * x * y ≤ A * (x * x) + B * (y * y)`. -/
theorem two_mul_le_weighted_sq {A B C : Int} (hA : 0 < A) (hC : C * C ≤ A * B) (x y : Int) :
    2 * C * x * y ≤ A * (x * x) + B * (y * y) := by
  have hdiff : A * (A * (x * x) + B * (y * y) - 2 * C * x * y) =
      (A * x - C * y) * (A * x - C * y) + (A * B - C * C) * (y * y) := by
    rw [Int.mul_sub, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.sub_mul]
    have h1 : A * x * (C * y) = C * y * (A * x) := Int.mul_comm _ _
    have h2 : A * (2 * C * x * y) = C * y * (A * x) + C * y * (A * x) := by
      have h2' : (2 : Int) = 1 + 1 := rfl
      rw [h2', Int.add_mul, Int.one_mul, Int.add_mul, Int.add_mul, Int.mul_add]
      have h3 : A * (C * x * y) = C * y * (A * x) := by ac_rfl
      rw [h3]
    have h4 : A * (A * (x * x)) = A * x * (A * x) := by ac_rfl
    have h5 : A * (B * (y * y)) = A * B * (y * y) := by ac_rfl
    have h6 : C * y * (C * y) = C * C * (y * y) := by ac_rfl
    rw [h1, h2, h4, h5, h6]; omega
  have hnn : 0 ≤ A * (A * (x * x) + B * (y * y) - 2 * C * x * y) := by
    rw [hdiff]
    have hsq1 : 0 ≤ (A * x - C * y) * (A * x - C * y) := sq_nonneg _
    have hsq2 : 0 ≤ (A * B - C * C) * (y * y) := Int.mul_nonneg (by omega) (sq_nonneg y)
    omega
  by_cases hneg : A * (x * x) + B * (y * y) - 2 * C * x * y < 0
  · have hprod_neg : A * (A * (x * x) + B * (y * y) - 2 * C * x * y) < 0 := by
      have hpos_neg : 0 < A * (-(A * (x * x) + B * (y * y) - 2 * C * x * y)) :=
        Int.mul_pos hA (by omega)
      rw [Int.mul_neg] at hpos_neg; omega
    omega
  · omega

/-- Explicit `N`-independent denominator parameter `Q_univ k r = M_univ k r * 8^r`. -/
def Q_univ (k r : Nat) : Nat :=
  M_univ k r * 8 ^ r

theorem Q_univ_pos (k r : Nat) : 1 ≤ Q_univ k r :=
  Nat.mul_pos (M_univ_pos k r) (Nat.pow_pos (by omega))

/-- **MAIN THEOREM 2 (UNIVERSAL `(k - 2)`-ORDER / DEGREE-`(2k - 4)` LASSERRE LINEAR BLINDNESS):**
    For EVERY `k ≥ 4`, EVERY `1 ≤ r ≤ k - 2`, and EVERY `N : Nat`, the truncated Bernoulli
    pseudodistribution `muTrunc r k 1 (Q_univ k r)` is a valid nonnegative Order-`r`
    Lasserre solution on `H_k(N)` at scale `D = (1 + Q_univ k r)^(2*r)` with linear objective:
      `(1 + Q_univ k r) * sumObjLasserre N μ = N * (1 + Q_univ k r)^(2*r)`,
    i.e., `L_r(H_k(N)) ≥ L_r^+(H_k(N)) ≥ N / (1 + Q_univ k r)` for ALL `N : Nat`! -/
theorem lasserre_k_minus_2_linear_blindness (k r N : Nat) (hk : 4 ≤ k) (hr1 : 1 ≤ r)
    (hkr : r + 2 ≤ k) :
    FeasibleLasserrePos r k N ((1 + Q_univ k r) ^ (2 * r))
      (muTrunc r k (1 : Int) (Q_univ k r : Int)) ∧
    ((1 : Int) + (Q_univ k r : Int)) *
        sumObjLasserre N (muTrunc r k (1 : Int) (Q_univ k r : Int)) =
      (N : Int) * (((1 + Q_univ k r) ^ (2 * r) : Nat) : Int) := by
  let M : Nat := M_univ k r
  let Q : Nat := Q_univ k r
  let qI : Int := (Q : Int)
  let D : Nat := (1 + Q) ^ (2 * r)
  have hMpos : 1 ≤ M := M_univ_pos k r
  have hQpos : 1 ≤ Q := Q_univ_pos k r
  have hDpos : 0 < D := Nat.pow_pos (by omega)
  have hmu_nn : ∀ U, 0 ≤ muTrunc r k (1 : Int) qI U := by
    intro U; unfold muTrunc muBern
    split
    · exact Int.le_refl 0
    · exact Int.mul_nonneg (int_pow_nonneg (by omega) _) (int_pow_nonneg (by omega) _)
  have hnorm : muTrunc r k (1 : Int) qI [] = (D : Int) := by
    have hno : hasKAP k [] = false := hasKAP_false_of_length_lt List.Pairwise.nil (by simp; omega)
    unfold muTrunc muBern
    simp only [hno, Bool.false_eq_true, ite_false, List.length_nil, Int.pow_zero, Int.one_mul,
      Nat.sub_zero]
    change (1 + qI) ^ (2 * r) = (((1 + Q) ^ (2 * r) : Nat) : Int)
    have hcast : (1 : Int) + qI = ((1 + Q : Nat) : Int) := by omega
    rw [hcast, Int.natCast_pow]
  have hobj : ((1 : Int) + qI) * sumObjLasserre N (muTrunc r k (1 : Int) qI) =
      (N : Int) * (D : Int) := by
    unfold sumObjLasserre
    have h1 : ∀ i ∈ List.range N, muTrunc r k (1 : Int) qI [i] = (1 + qI) ^ (2 * r - 1) := by
      intro i _
      have hno : hasKAP k [i] = false :=
        hasKAP_false_of_length_lt (List.pairwise_singleton _ _) (by simp; omega)
      unfold muTrunc muBern
      simp [hno, Int.one_pow]
    rw [sumList_congr h1, sumList_const, List.length_range]
    have hpow : (1 + qI) * (1 + qI) ^ (2 * r - 1) = (D : Int) := by
      have h2r : 2 * r = (2 * r - 1) + 1 := by omega
      change (1 + qI) * (1 + qI) ^ (2 * r - 1) = (((1 + Q) ^ (2 * r) : Nat) : Int)
      have hcast : (1 : Int) + qI = ((1 + Q : Nat) : Int) := by omega
      rw [hcast, Int.natCast_pow]
      conv => rhs; arg 2; rw [h2r]
      rw [Int.pow_succ, Int.mul_comm]
    calc
      (1 + qI) * ((N : Int) * (1 + qI) ^ (2 * r - 1))
        = (N : Int) * ((1 + qI) * (1 + qI) ^ (2 * r - 1)) := by ac_rfl
      _ = (N : Int) * (D : Int) := by rw [hpow]
  refine ⟨⟨⟨hDpos, hnorm, ?_, ?_⟩, hmu_nn⟩, hobj⟩
  · intro U _ _ _ hkap
    unfold muTrunc; simp [hkap]
  · intro v
    -- Step 1: Decompose `quadLasserre(muTrunc) = quadLasserre(muBern) - quadLasserre(deltaTrunc)`.
    have hdecomp : quadLasserre r N (muTrunc r k 1 qI) v =
        quadLasserre r N (muBern r 1 qI) v - quadLasserre r N (deltaTrunc r k 1 qI) v := by
      unfold quadLasserre
      rw [← sumList_sub]
      apply sumList_congr; intro I _
      rw [← sumList_sub]
      apply sumList_congr; intro J _
      unfold muTrunc muBern deltaTrunc
      by_cases hkap : hasKAP k (unionSorted I J) = true <;> simp [hkap]
    rw [hdecomp, bern_walsh_diag, walsh_perturbation_identity]
    -- Simplify `(1 * qI)^|S| = qI^|S|`.
    have hdiag : sumList (subsetsLe N r) (fun S => (1 * qI) ^ S.length * (vHat r N 1 qI v S * vHat r N 1 qI v S)) =
        sumList (subsetsLe N r) (fun S => qI ^ S.length * (vHat r N 1 qI v S * vHat r N 1 qI v S)) := by
      apply sumList_congr; intro S _; rw [Int.one_mul]
    rw [hdiag]
    -- Step 2: Show `2 * M * ∑_{S, T} C(S, T) * vHat S * vHat T ≤ 2 * M * ∑_S qI^|S| * (vHat S)^2`.
    let w (S : List Nat) : Int := vHat r N 1 qI v S
    let C (S T : List Nat) : Int := walshPerturbCoeff k 1 qI S T
    have hpair_le : ∀ S ∈ subsetsLe N r, ∀ T ∈ subsetsLe N r,
        (2 : Int) * (M : Int) * (C S T * w S * w T) ≤
        if decide (C S T ≠ 0) then
          qI ^ S.length * (w S * w S) + qI ^ T.length * (w T * w T)
        else 0 := by
      intro S hS T hT
      by_cases hne : C S T = 0
      · simp [hne]
      · simp only [hne, ne_eq, not_false_eq_true, decide_true, ite_true]
        have hSspec := mem_subsetsLe_iff.mp hS
        have hTspec := mem_subsetsLe_iff.mp hT
        let c := (interSorted S T).length
        have hUge : k ≤ (unionSorted S T).length :=
          length_unionSorted_ge_k_of_walshPerturbCoeff_ne_zero (by omega) 1 qI hSspec.2.1 hTspec.2.1 hne
        have hsum_len := unionSorted_length_add_interSorted_length S T
        have hgap : 2 * c + 4 ≤ S.length + T.length := by omega
        have habs := walshPerturbCoeff_abs_bound (k := k) (r := r) (q := qI) (by omega)
          hSspec.2.1 hTspec.2.1 hSspec.1 hTspec.1
        -- `|M * C(S, T)| ≤ Q * qI^c = qI^(c + 1)`, so `(M * C)^2 ≤ qI^(2c + 2) ≤ qI^(|S| + |T|)`.
        have hMC_abs : -(qI ^ (c + 1)) ≤ (M : Int) * C S T ∧ (M : Int) * C S T ≤ qI ^ (c + 1) := by
          have hQeq : (M : Int) * (8 : Int) ^ r = qI := by
            change (M : Int) * (8 : Int) ^ r = ((M * 8 ^ r : Nat) : Int)
            rw [Int.natCast_mul, Int.natCast_pow]; rfl
          have h1 : (M : Int) * C S T ≤ (M : Int) * ((8 : Int) ^ r * qI ^ c) :=
            Int.mul_le_mul_of_nonneg_left habs.2 (Int.natCast_nonneg M)
          have h2 : (M : Int) * (-((8 : Int) ^ r * qI ^ c)) ≤ (M : Int) * C S T :=
            Int.mul_le_mul_of_nonneg_left habs.1 (Int.natCast_nonneg M)
          have h3 : (M : Int) * ((8 : Int) ^ r * qI ^ c) = qI ^ (c + 1) := by
            rw [← Int.mul_assoc, hQeq, Int.pow_succ, Int.mul_comm]
          rw [Int.mul_neg, h3] at h2
          rw [h3] at h1
          exact ⟨h2, h1⟩
        have hMC_sq : ((M : Int) * C S T) * ((M : Int) * C S T) ≤ qI ^ S.length * qI ^ T.length := by
          have hsq1 : ((M : Int) * C S T) * ((M : Int) * C S T) ≤ qI ^ (c + 1) * qI ^ (c + 1) := by
            have hnn_b : 0 ≤ qI ^ (c + 1) := int_pow_nonneg (by omega) _
            have hdiff1 : 0 ≤ (qI ^ (c + 1) - (M : Int) * C S T) * (qI ^ (c + 1) + (M : Int) * C S T) :=
              Int.mul_nonneg (by omega) (by omega)
            have hexp : (qI ^ (c + 1) - (M : Int) * C S T) * (qI ^ (c + 1) + (M : Int) * C S T) =
                qI ^ (c + 1) * qI ^ (c + 1) - ((M : Int) * C S T) * ((M : Int) * C S T) := by
              rw [Int.sub_mul, Int.mul_add, Int.mul_add]
              have hc' : qI ^ (c + 1) * ((M : Int) * C S T) = ((M : Int) * C S T) * qI ^ (c + 1) :=
                Int.mul_comm _ _
              rw [hc']; omega
            omega
          have hsq2 : qI ^ (c + 1) * qI ^ (c + 1) ≤ qI ^ (S.length + T.length) := by
            rw [← Int.pow_add]
            exact int_pow_le_pow_right (by omega) (by omega)
          rw [← Int.pow_add]
          exact Int.le_trans hsq1 hsq2
        have hApos : 0 < qI ^ S.length := by
          have := int_pow_le_pow_of_le (a := 1) (b := qI) (by omega) (by omega) S.length
          simp [Int.one_pow] at this; omega
        have hamgm := two_mul_le_weighted_sq hApos hMC_sq (w S) (w T)
        have hlhs : (2 : Int) * (M : Int) * (C S T * w S * w T) =
            2 * ((M : Int) * C S T) * w S * w T := by ac_rfl
        rwa [hlhs]
    -- Sum `hpair_le` over all `S, T ∈ subsetsLe N r`.
    have hsum_le :
        (2 : Int) * (M : Int) *
          sumList (subsetsLe N r) (fun S =>
            sumList (subsetsLe N r) (fun T => C S T * w S * w T)) ≤
        sumList (subsetsLe N r) (fun S =>
          sumList (subsetsLe N r) (fun T =>
            if decide (C S T ≠ 0) then
              qI ^ S.length * (w S * w S) + qI ^ T.length * (w T * w T)
            else 0)) := by
      rw [← sumList_mul_left]
      apply sumList_le; intro S hS
      rw [← sumList_mul_left]
      apply sumList_le; intro T hT
      exact hpair_le S hS T hT
    -- Split RHS into `S`-sum + `T`-sum and bound each count by `M`!
    have hrhs_split :
        sumList (subsetsLe N r) (fun S =>
          sumList (subsetsLe N r) (fun T =>
            if decide (C S T ≠ 0) then
              qI ^ S.length * (w S * w S) + qI ^ T.length * (w T * w T)
            else 0)) =
        sumList (subsetsLe N r) (fun S =>
          (((subsetsLe N r).filter (fun T => decide (C S T ≠ 0))).length : Int) *
            (qI ^ S.length * (w S * w S))) +
        sumList (subsetsLe N r) (fun T =>
          (((subsetsLe N r).filter (fun S => decide (C T S ≠ 0))).length : Int) *
            (qI ^ T.length * (w T * w T))) := by
      have h1 : ∀ S ∈ subsetsLe N r,
          sumList (subsetsLe N r) (fun T =>
            if decide (C S T ≠ 0) then
              qI ^ S.length * (w S * w S) + qI ^ T.length * (w T * w T)
            else 0) =
          sumList (subsetsLe N r) (fun T =>
            if decide (C S T ≠ 0) then qI ^ S.length * (w S * w S) else 0) +
          sumList (subsetsLe N r) (fun T =>
            if decide (C S T ≠ 0) then qI ^ T.length * (w T * w T) else 0) := by
        intro S _
        rw [← sumList_add]
        apply sumList_congr; intro T _
        split <;> omega
      rw [sumList_congr h1, sumList_add]
      congr 1
      · apply sumList_congr; intro S _
        rw [← sumList_filter_indicator, sumList_const]
      · rw [sumList_swap]
        apply sumList_congr; intro T _
        have hsym : ∀ S ∈ subsetsLe N r,
            (if decide (C S T ≠ 0) then qI ^ T.length * (w T * w T) else 0) =
            (if decide (C T S ≠ 0) then qI ^ T.length * (w T * w T) else 0) := by
          intro S _
          have hcs : C S T = C T S := walshPerturbCoeff_symm k 1 qI S T
          rw [hcs]
        rw [sumList_congr hsym, ← sumList_filter_indicator, sumList_const]
    have hrhs_le :
        sumList (subsetsLe N r) (fun S =>
          (((subsetsLe N r).filter (fun T => decide (C S T ≠ 0))).length : Int) *
            (qI ^ S.length * (w S * w S))) ≤
        (M : Int) * sumList (subsetsLe N r) (fun S => qI ^ S.length * (w S * w S)) := by
      rw [← sumList_mul_left]
      apply sumList_le; intro S hS
      have hcnt : ((subsetsLe N r).filter (fun T => decide (C S T ≠ 0))).length ≤ M :=
        walshPerturbCoeff_row_count_le (by omega) hkr 1 qI hS
      exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hcnt)
        (Int.mul_nonneg (int_pow_nonneg (by omega) _) (sq_nonneg _))
    have htotal :
        (2 : Int) * (M : Int) *
          sumList (subsetsLe N r) (fun S =>
            sumList (subsetsLe N r) (fun T => C S T * w S * w T)) ≤
        (2 : Int) * (M : Int) *
          sumList (subsetsLe N r) (fun S => qI ^ S.length * (w S * w S)) := by
      have h2M : (M : Int) * sumList (subsetsLe N r) (fun S => qI ^ S.length * (w S * w S)) +
          (M : Int) * sumList (subsetsLe N r) (fun S => qI ^ S.length * (w S * w S)) =
          (2 : Int) * (M : Int) *
            sumList (subsetsLe N r) (fun S => qI ^ S.length * (w S * w S)) := by
        rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul, Int.add_mul]
      rw [hrhs_split] at hsum_le
      omega
    -- Cancel `2 * M > 0`!
    by_cases hneg :
        sumList (subsetsLe N r) (fun S => qI ^ S.length * (w S * w S)) -
         sumList (subsetsLe N r) (fun S => sumList (subsetsLe N r) (fun T => C S T * w S * w T)) < 0
    · have hpos : (0 : Int) < (2 : Int) * (M : Int) := by omega
      have hprod := Int.mul_pos hpos (show (0 : Int) <
          sumList (subsetsLe N r) (fun S => sumList (subsetsLe N r) (fun T => C S T * w S * w T)) -
          sumList (subsetsLe N r) (fun S => qI ^ S.length * (w S * w S)) by omega)
      rw [Int.mul_sub] at hprod
      omega
    · change 0 ≤ sumList (subsetsLe N r) (fun S => qI ^ S.length * (w S * w S)) -
          sumList (subsetsLe N r) (fun S => sumList (subsetsLe N r) (fun T => C S T * w S * w T))
      omega

/-! ## Section 5. Sharp Exact Ratio-Class Degree Bounds: `L_3^+(H_6(N)) ≥ 11/31 * N` & `L_3^+(H_5(N)) ≥ 1/5 * N` -/

theorem mem_subsetsLe_of_subsetsOfSize {N m r : Nat} (hmr : m ≤ r) {I : List Nat}
    (hI : I ∈ subsetsOfSize N m) : I ∈ subsetsLe N r :=
  mem_subsetsLe_iff.mpr ⟨by rw [mem_subsetsOfSize_length hI]; exact hmr,
    mem_subsetsOfSize_pairwise hI, mem_subsetsOfSize_lt hI⟩

/-- Exact 6-AP completion candidate index-triples `(i, j, l)` (`0 ≤ i < j < l < 6`) grouped by
    the ratio `(b - a) : (c - b)` for a sorted 3-set `[a, b, c]`. Every branch has length `≤ 6`! -/
def sixAPTriples (a b c : Nat) : List (Nat × Nat × Nat) :=
  if b - a = c - b then [(0, 1, 2), (1, 2, 3), (2, 3, 4), (3, 4, 5), (0, 2, 4), (1, 3, 5)]
  else if 2 * (b - a) = c - b then [(0, 1, 3), (1, 2, 4), (2, 3, 5)]
  else if b - a = 2 * (c - b) then [(0, 2, 3), (1, 3, 4), (2, 4, 5)]
  else if 3 * (b - a) = c - b then [(0, 1, 4), (1, 2, 5)]
  else if b - a = 3 * (c - b) then [(0, 3, 4), (1, 4, 5)]
  else if 3 * (b - a) = 2 * (c - b) then [(0, 2, 5)]
  else if 2 * (b - a) = 3 * (c - b) then [(0, 3, 5)]
  else if 4 * (b - a) = c - b then [(0, 1, 5)]
  else if b - a = 4 * (c - b) then [(0, 4, 5)]
  else []

theorem sixAPTriples_length_le (a b c : Nat) : (sixAPTriples a b c).length ≤ 6 := by
  unfold sixAPTriples
  repeat (split; try decide)
  decide

/-- For any `0 ≤ i < j < l < 6` and `d > 0`, `(i, j, l)` belongs to `sixAPTriples (s+i*d) (s+j*d) (s+l*d)`! -/
theorem mem_sixAPTriples_of_ap {s d i j l : Nat} (hd : 0 < d) (hi : i < j) (hj : j < l) (hl : l < 6) :
    (i, j, l) ∈ sixAPTriples (s + i * d) (s + j * d) (s + l * d) := by
  have hba : (s + j * d) - (s + i * d) = (j - i) * d := by
    rw [Nat.sub_mul]; have : i * d ≤ j * d := Nat.mul_le_mul_right d (by omega); omega
  have hcb : (s + l * d) - (s + j * d) = (l - j) * d := by
    rw [Nat.sub_mul]; have : j * d ≤ l * d := Nat.mul_le_mul_right d (by omega); omega
  have hcancel : ∀ u v : Nat, u * d = v * d ↔ u = v := fun u v =>
    ⟨fun h => Nat.eq_of_mul_eq_mul_right hd h, fun h => by rw [h]⟩
  unfold sixAPTriples
  rw [hba, hcb]
  have hmul : ∀ m u : Nat, m * (u * d) = (m * u) * d := fun m u => (Nat.mul_assoc m u d).symm
  simp only [hmul, hcancel]
  -- Exhaust the 20 triples `0 ≤ i < j < l < 6` directly by `omega`!
  have hi5 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have hj5 : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  have hl5 : l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 := by omega
  rcases hi5 with rfl | rfl | rfl | rfl <;>
    rcases hj5 with rfl | rfl | rfl | rfl <;>
    rcases hl5 with rfl | rfl | rfl | rfl <;>
    first | omega | decide

/-- Candidate 6-AP complement built from a 3-set `[a, b, c]` and index triple `(i, j, l)`. -/
def candSixComp (I : List Nat) (t : Nat × Nat × Nat) : List Nat :=
  match I with
  | [a, b, _] =>
    let i := t.1; let j := t.2.1
    if i < j ∧ (b - a) % (j - i) = 0 then
      let d := (b - a) / (j - i)
      if i * d ≤ a then diffSorted (apListGen 6 (a - i * d) d) I else []
    else []
  | _ => []

/-- Every disjoint 3-set `J` completing a 3-set `I` to a 6-AP lies in the `≤ 6`-element candidate list! -/
theorem six_ap_comp_count_le_six {N : Nat} {I : List Nat} (hI : I ∈ subsetsOfSize N 3) :
    ((subsetsOfSize N 3).filter (fun J => hasKAP 6 (unionSorted I J))).length ≤ 6 := by
  have hIspec := mem_subsetsOfSize_iff.mp hI
  cases hIeq : I with
  | nil => rw [hIeq] at hIspec; simp at hIspec
  | cons a r1 =>
    cases r1 with
    | nil => rw [hIeq] at hIspec; simp at hIspec
    | cons b r2 =>
      cases r2 with
      | nil => rw [hIeq] at hIspec; simp at hIspec
      | cons c r3 =>
        cases r3 with
        | cons _ _ => rw [hIeq] at hIspec; simp at hIspec
        | nil =>
          subst hIeq
          let cands := (sixAPTriples a b c).map (candSixComp [a, b, c])
          have hclen : cands.length ≤ 6 := by
            simp only [cands, List.length_map]; exact sixAPTriples_length_le a b c
          have hsub : ∀ J ∈ (subsetsOfSize N 3).filter (fun J => hasKAP 6 (unionSorted [a, b, c] J)),
              J ∈ cands := by
            intro J hJ
            rw [List.mem_filter] at hJ
            have hJspec := mem_subsetsOfSize_iff.mp hJ.1
            have hUpw := unionSorted_pairwise hIspec.2.1 hJspec.2.1
            rcases hasKAP_exists_ap hJ.2 with ⟨s, d, hd, hap⟩
            -- Since `|I ∪ J| ≤ 6` and `apListGen 6 s d ⊆ I ∪ J`, we must have `I ∪ J = apListGen 6 s d`
            -- and `I ∩ J = []`, hence `J = diffSorted (apListGen 6 s d) I`!
            have hPsub : (apListGen 6 s d).Sublist (unionSorted [a, b, c] J) := by
              rw [pairwise_sublist_iff_subset (apListGen_pairwise hd) hUpw]
              intro z hz; rcases (mem_apListGen_iff 6 s d z).mp hz with ⟨t, ht, rfl⟩; exact hap t ht
            have hsum := unionSorted_length_add_interSorted_length [a, b, c] J
            have hUlen_ge : 6 ≤ (unionSorted [a, b, c] J).length := by
              have := hPsub.length_le; rw [apListGen_length] at this; exact this
            have hUlen_eq : (unionSorted [a, b, c] J).length = 6 := by
              simp only [List.length_cons, List.length_nil] at hsum; omega
            have hPeq : apListGen 6 s d = unionSorted [a, b, c] J :=
              hPsub.eq_of_length (by rw [apListGen_length, hUlen_eq])
            have hinter_nil : interSorted [a, b, c] J = [] := by
              have h0 : (interSorted [a, b, c] J).length = 0 := by
                simp only [List.length_cons, List.length_nil] at hsum; omega
              exact List.eq_nil_of_length_eq_zero h0
            have hJeq_diff : diffSorted (apListGen 6 s d) [a, b, c] = J := by
              rw [hPeq]
              apply eq_of_pairwise_mem_iff (diffSorted_pairwise hUpw hIspec.2.1) hJspec.2.1
              intro z
              rw [mem_diffSorted_iff hUpw hIspec.2.1, mem_unionSorted_iff]
              constructor
              · rintro ⟨hzI | hzJ, hnotI⟩
                · exact absurd hzI hnotI
                · exact hzJ
              · intro hzJ
                refine ⟨Or.inr hzJ, fun hzI => ?_⟩
                have hmem : z ∈ interSorted [a, b, c] J :=
                  (mem_interSorted_iff hIspec.2.1 hJspec.2.1 z).mpr ⟨hzI, hzJ⟩
                rw [hinter_nil] at hmem; cases hmem
            -- Locate `a < b < c` inside `apListGen 6 s d`!
            have haP : a ∈ apListGen 6 s d := by
              rw [hPeq, mem_unionSorted_iff]; exact Or.inl (List.mem_cons_self ..)
            have hbP : b ∈ apListGen 6 s d := by
              rw [hPeq, mem_unionSorted_iff]; exact Or.inl (List.mem_cons_of_mem a (List.mem_cons_self ..))
            have hcP : c ∈ apListGen 6 s d := by
              rw [hPeq, mem_unionSorted_iff]
              exact Or.inl (List.mem_cons_of_mem a (List.mem_cons_of_mem b (List.mem_cons_self ..)))
            rcases (mem_apListGen_iff 6 s d a).mp haP with ⟨i, hi, rfl⟩
            rcases (mem_apListGen_iff 6 s d b).mp hbP with ⟨j, hj, rfl⟩
            rcases (mem_apListGen_iff 6 s d c).mp hcP with ⟨l, hl, rfl⟩
            have hpw := hIspec.2.1
            rw [List.pairwise_cons] at hpw
            have hab : s + i * d < s + j * d := hpw.1 _ (List.mem_cons_self ..)
            have hpw2 := hpw.2
            rw [List.pairwise_cons] at hpw2
            have hbc : s + j * d < s + l * d := hpw2.1 _ (List.mem_cons_self ..)
            have hij : i < j :=
              match Nat.lt_or_ge i j with
              | Or.inl h => h
              | Or.inr hge => by have := Nat.mul_le_mul_right d hge; omega
            have hjl : j < l :=
              match Nat.lt_or_ge j l with
              | Or.inl h => h
              | Or.inr hge => by have := Nat.mul_le_mul_right d hge; omega
            have htmem : (i, j, l) ∈ sixAPTriples (s + i * d) (s + j * d) (s + l * d) :=
              mem_sixAPTriples_of_ap hd hij hjl hl
            have hba : (s + j * d) - (s + i * d) = (j - i) * d := by
              rw [Nat.sub_mul]; have := Nat.mul_le_mul_right d (by omega : i ≤ j); omega
            have hji_pos : 0 < j - i := by omega
            have hmod : ((s + j * d) - (s + i * d)) % (j - i) = 0 := by rw [hba, Nat.mul_mod_right]
            have hdiv : ((s + j * d) - (s + i * d)) / (j - i) = d := by
              rw [hba, Nat.mul_div_cancel_left d hji_pos]
            have hid_le : i * d ≤ s + i * d := Nat.le_add_left _ _
            have hs_eq : (s + i * d) - i * d = s := by omega
            simp only [cands, List.mem_map]
            refine ⟨(i, j, l), htmem, ?_⟩
            unfold candSixComp
            simp only [hij, hmod, and_self, ite_true, hdiv, hid_le, hs_eq]
            exact hJeq_diff
          exact Nat.le_trans (nodup_filter_length_le_list ((subsetsOfSize_nodup N 3).filter _) hsub) hclen

/-- **SHARP `k = 6, r = 3` (DEGREE-6 SoS ON 6-APs) THEOREM:**
    Using the exact max-6 degree bound `six_ap_comp_count_le_six`, whenever `6 * p^3 ≤ q^3`,
    `L_3^+(H_6(N)) ≥ (p / (p + q)) * N` for ALL `N : Nat`! -/
theorem lasserre3_H6_sharp_all_N (N p q : Nat) (hpq : 0 < p + q) (hdom : 6 * p ^ 3 ≤ q ^ 3) :
    FeasibleLasserrePos 3 6 N ((p + q) ^ 6) (muTrunc 3 6 (p : Int) (q : Int)) ∧
    ((p : Int) + (q : Int)) * sumObjLasserre N (muTrunc 3 6 (p : Int) (q : Int)) =
      (p : Int) * (N : Int) * (((p + q) ^ 6 : Nat) : Int) := by
  let pI : Int := (p : Int)
  let qI : Int := (q : Int)
  let D : Nat := (p + q) ^ 6
  have hDpos : 0 < D := Nat.pow_pos hpq
  have hp_nn : 0 ≤ pI := Int.natCast_nonneg p
  have hq_nn : 0 ≤ qI := Int.natCast_nonneg q
  have hpq_nn : 0 ≤ pI + qI := by omega
  have hmu_nn : ∀ U, 0 ≤ muTrunc 3 6 pI qI U := by
    intro U; unfold muTrunc muBern
    split
    · exact Int.le_refl 0
    · exact Int.mul_nonneg (int_pow_nonneg hp_nn _) (int_pow_nonneg hpq_nn _)
  have hnorm : muTrunc 3 6 pI qI [] = (D : Int) := by
    have hno : hasKAP 6 [] = false := hasKAP_false_of_length_lt List.Pairwise.nil (by simp)
    unfold muTrunc muBern
    simp only [hno, Bool.false_eq_true, ite_false, List.length_nil, Int.pow_zero, Int.one_mul, Nat.sub_zero]
    change (pI + qI) ^ 6 = (((p + q) ^ 6 : Nat) : Int)
    rw [← Int.natCast_add, Int.natCast_pow]
  have hobj : (pI + qI) * sumObjLasserre N (muTrunc 3 6 pI qI) = pI * (N : Int) * (D : Int) := by
    unfold sumObjLasserre
    have h1 : ∀ i ∈ List.range N, muTrunc 3 6 pI qI [i] = pI * (pI + qI) ^ 5 := by
      intro i _
      have hno : hasKAP 6 [i] = false := hasKAP_false_of_length_lt (List.pairwise_singleton _ _) (by simp)
      unfold muTrunc muBern; simp [hno, Int.pow_one]
    rw [sumList_congr h1, sumList_const, List.length_range]
    have hpow : (pI + qI) * (pI + qI) ^ 5 = (D : Int) := by
      change (pI + qI) * (pI + qI) ^ 5 = (((p + q) ^ 6 : Nat) : Int)
      have h6 : (((p + q) ^ 6 : Nat) : Int) = (pI + qI) ^ 6 := by
        rw [Int.natCast_pow, Int.natCast_add]
      rw [h6]
      calc (pI + qI) * (pI + qI) ^ 5 = (pI + qI) ^ 5 * (pI + qI) := Int.mul_comm _ _
        _ = (pI + qI) ^ 6 := (Int.pow_succ (pI + qI) 5).symm
    calc
      (pI + qI) * ((N : Int) * (pI * (pI + qI) ^ 5))
        = pI * (N : Int) * ((pI + qI) * (pI + qI) ^ 5) := by ac_rfl
      _ = pI * (N : Int) * (D : Int) := by rw [hpow]
  refine ⟨⟨⟨hDpos, hnorm, ?_, ?_⟩, hmu_nn⟩, hobj⟩
  · intro U _ _ _ hkap; unfold muTrunc; simp [hkap]
  · intro v
    -- Reuse the exact top-level perturbation decomposition (`hasKAP 6 (I ∪ J)` implies `|I|=|J|=3`)!
    have hdecomp : quadLasserre 3 N (muTrunc 3 6 pI qI) v =
        quadLasserre 3 N (muBern 3 pI qI) v -
        pI ^ 6 * sumList (subsetsOfSize N 3) (fun I =>
          sumList (subsetsOfSize N 3) (fun J =>
            if hasKAP 6 (unionSorted I J) then v I * v J else 0)) := by
      unfold quadLasserre
      have hsub : sumList (subsetsLe N 3) (fun I =>
            sumList (subsetsLe N 3) (fun J => v I * v J * muTrunc 3 6 pI qI (unionSorted I J))) =
          sumList (subsetsLe N 3) (fun I =>
            sumList (subsetsLe N 3) (fun J => v I * v J * muBern 3 pI qI (unionSorted I J))) -
          sumList (subsetsLe N 3) (fun I =>
            sumList (subsetsLe N 3) (fun J =>
              if hasKAP 6 (unionSorted I J) then v I * v J * muBern 3 pI qI (unionSorted I J) else 0)) := by
        rw [← sumList_sub]
        apply sumList_congr; intro I _
        rw [← sumList_sub]
        apply sumList_congr; intro J _
        unfold muTrunc
        by_cases hkap : hasKAP 6 (unionSorted I J) = true <;> simp [hkap]
      rw [hsub]; congr 1
      have htop_only : ∀ I ∈ subsetsLe N 3, ∀ J ∈ subsetsLe N 3,
          hasKAP 6 (unionSorted I J) = true → I.length = 3 ∧ J.length = 3 ∧ (unionSorted I J).length = 6 := by
        intro I hI J hJ hkap
        have hIspec := mem_subsetsLe_iff.mp hI
        have hJspec := mem_subsetsLe_iff.mp hJ
        have hUpw := unionSorted_pairwise hIspec.2.1 hJspec.2.1
        have hUlen_ge : 6 ≤ (unionSorted I J).length :=
          match Nat.lt_or_ge (unionSorted I J).length 6 with
          | Or.inr hge => hge
          | Or.inl hlt => by
            have hfalse := hasKAP_false_of_length_lt (k := 6) hUpw hlt
            rw [hfalse] at hkap; cases hkap
        have hsum := unionSorted_length_add_interSorted_length I J
        omega
      -- Collapse `subsetsLe N 3` to `subsetsOfSize N 3` on both sums.
      have hcol : ∀ (f : List Nat → Int),
          (∀ I ∈ subsetsLe N 3, I.length ≠ 3 → f I = 0) →
          sumList (subsetsLe N 3) f = sumList (subsetsOfSize N 3) f := by
        intro f hf
        unfold subsetsLe
        rw [show List.range (3 + 1) = [0, 1, 2, 3] from rfl]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, sumList_append]
        have hz0 : sumList (subsetsOfSize N 0) f = 0 :=
          sumList_eq_zero (fun I hI => hf I (mem_subsetsLe_of_subsetsOfSize (by omega) hI)
            (by rw [mem_subsetsOfSize_length hI]; omega))
        have hz1 : sumList (subsetsOfSize N 1) f = 0 :=
          sumList_eq_zero (fun I hI => hf I (mem_subsetsLe_of_subsetsOfSize (by omega) hI)
            (by rw [mem_subsetsOfSize_length hI]; omega))
        have hz2 : sumList (subsetsOfSize N 2) f = 0 :=
          sumList_eq_zero (fun I hI => hf I (mem_subsetsLe_of_subsetsOfSize (by omega) hI)
            (by rw [mem_subsetsOfSize_length hI]; omega))
        rw [hz0, hz1, hz2]; omega
      rw [hcol]
      · rw [← sumList_mul_left]
        apply sumList_congr; intro I hI
        rw [← sumList_mul_left, hcol]
        · apply sumList_congr; intro J hJ
          by_cases hkap : hasKAP 6 (unionSorted I J) = true
          · have ht := htop_only I (mem_subsetsLe_of_subsetsOfSize (by omega) hI)
              J (mem_subsetsLe_of_subsetsOfSize (by omega) hJ) hkap
            simp only [hkap, ite_true]
            unfold muBern
            rw [ht.2.2, show 2 * 3 - 6 = 0 from rfl, Int.pow_zero, Int.mul_one]
            ac_rfl
          · simp [hkap]
        · intro J hJ hJne
          by_cases hkap : hasKAP 6 (unionSorted I J) = true
          · exfalso
            exact hJne (htop_only I (mem_subsetsLe_of_subsetsOfSize (by omega) hI) J hJ hkap).2.1
          · simp [hkap]
      · intro I hI hIne
        apply sumList_eq_zero; intro J hJ
        by_cases hkap : hasKAP 6 (unionSorted I J) = true
        · exfalso; exact hIne (htop_only I hI J hJ hkap).1
        · simp [hkap]
    rw [hdecomp, bern_walsh_diag]
    -- Keep only the `|S| = 3` Walsh diagonal terms (`vHat S = v S`) and apply exact max-6 bound!
    have hdiag_ge :
        (pI * qI) ^ 3 * sumList (subsetsOfSize N 3) (fun I => v I * v I) ≤
        sumList (subsetsLe N 3) (fun S => (pI * qI) ^ S.length * (vHat 3 N pI qI v S * vHat 3 N pI qI v S)) := by
      unfold subsetsLe
      rw [show List.range (3 + 1) = [0, 1, 2, 3] from rfl]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, sumList_append]
      have hnn0 : 0 ≤ sumList (subsetsOfSize N 0) (fun S => (pI * qI) ^ S.length * (vHat 3 N pI qI v S * vHat 3 N pI qI v S)) :=
        sumList_nonneg (fun S _ => Int.mul_nonneg (int_pow_nonneg (Int.mul_nonneg hp_nn hq_nn) _) (sq_nonneg _))
      have hnn1 : 0 ≤ sumList (subsetsOfSize N 1) (fun S => (pI * qI) ^ S.length * (vHat 3 N pI qI v S * vHat 3 N pI qI v S)) :=
        sumList_nonneg (fun S _ => Int.mul_nonneg (int_pow_nonneg (Int.mul_nonneg hp_nn hq_nn) _) (sq_nonneg _))
      have hnn2 : 0 ≤ sumList (subsetsOfSize N 2) (fun S => (pI * qI) ^ S.length * (vHat 3 N pI qI v S * vHat 3 N pI qI v S)) :=
        sumList_nonneg (fun S _ => Int.mul_nonneg (int_pow_nonneg (Int.mul_nonneg hp_nn hq_nn) _) (sq_nonneg _))
      have heq3 : sumList (subsetsOfSize N 3) (fun S => (pI * qI) ^ S.length * (vHat 3 N pI qI v S * vHat 3 N pI qI v S)) =
          (pI * qI) ^ 3 * sumList (subsetsOfSize N 3) (fun I => v I * v I) := by
        rw [← sumList_mul_left]
        apply sumList_congr; intro I hI
        have hlen := mem_subsetsOfSize_length hI
        rw [hlen, vHat_top_level pI qI v (mem_subsetsLe_of_subsetsOfSize (by omega) hI) hlen]
      omega
    -- Bound the quadratic form `∑_{I, J} 1_{6AP} v_I v_J ≤ 6 * ∑_I v_I^2` via `2 v_I v_J ≤ v_I^2 + v_J^2`!
    have hquad_le :
        sumList (subsetsOfSize N 3) (fun I =>
          sumList (subsetsOfSize N 3) (fun J =>
            if hasKAP 6 (unionSorted I J) then v I * v J else 0)) ≤
        6 * sumList (subsetsOfSize N 3) (fun I => v I * v I) := by
      have h2le :
          2 * sumList (subsetsOfSize N 3) (fun I =>
            sumList (subsetsOfSize N 3) (fun J =>
              if hasKAP 6 (unionSorted I J) then v I * v J else 0)) ≤
          sumList (subsetsOfSize N 3) (fun I =>
            sumList (subsetsOfSize N 3) (fun J =>
              if hasKAP 6 (unionSorted I J) then v I * v I + v J * v J else 0)) := by
        rw [← sumList_mul_left]
        apply sumList_le; intro I _
        rw [← sumList_mul_left]
        apply sumList_le; intro J _
        by_cases hkap : hasKAP 6 (unionSorted I J) = true
        · simp only [hkap, ite_true]
          have hsq : 0 ≤ (v I - v J) * (v I - v J) := sq_nonneg _
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub] at hsq
          have hc : v I * v J = v J * v I := Int.mul_comm _ _
          omega
        · simp [hkap]
      have hsplit :
          sumList (subsetsOfSize N 3) (fun I =>
            sumList (subsetsOfSize N 3) (fun J =>
              if hasKAP 6 (unionSorted I J) then v I * v I + v J * v J else 0)) =
          2 * sumList (subsetsOfSize N 3) (fun I =>
            (((subsetsOfSize N 3).filter (fun J => hasKAP 6 (unionSorted I J))).length : Int) * (v I * v I)) := by
        have h1 : ∀ I ∈ subsetsOfSize N 3,
            sumList (subsetsOfSize N 3) (fun J =>
              if hasKAP 6 (unionSorted I J) then v I * v I + v J * v J else 0) =
            sumList (subsetsOfSize N 3) (fun J =>
              if hasKAP 6 (unionSorted I J) then v I * v I else 0) +
            sumList (subsetsOfSize N 3) (fun J =>
              if hasKAP 6 (unionSorted I J) then v J * v J else 0) := by
          intro I _; rw [← sumList_add]; apply sumList_congr; intro J _; split <;> omega
        rw [sumList_congr h1, sumList_add]
        have hsym : sumList (subsetsOfSize N 3) (fun I =>
              sumList (subsetsOfSize N 3) (fun J =>
                if hasKAP 6 (unionSorted I J) then v J * v J else 0)) =
            sumList (subsetsOfSize N 3) (fun I =>
              sumList (subsetsOfSize N 3) (fun J =>
                if hasKAP 6 (unionSorted I J) then v I * v I else 0)) := by
          rw [sumList_swap]
          apply sumList_congr; intro J _
          apply sumList_congr; intro I _
          rw [unionSorted_comm I J]
        rw [hsym]
        have heq : sumList (subsetsOfSize N 3) (fun I =>
              sumList (subsetsOfSize N 3) (fun J =>
                if hasKAP 6 (unionSorted I J) then v I * v I else 0)) =
            sumList (subsetsOfSize N 3) (fun I =>
              (((subsetsOfSize N 3).filter (fun J => hasKAP 6 (unionSorted I J))).length : Int) * (v I * v I)) := by
          apply sumList_congr; intro I _
          rw [← sumList_filter_indicator, sumList_const]
        rw [heq]; omega
      have hcnt_le :
          sumList (subsetsOfSize N 3) (fun I =>
            (((subsetsOfSize N 3).filter (fun J => hasKAP 6 (unionSorted I J))).length : Int) * (v I * v I)) ≤
          6 * sumList (subsetsOfSize N 3) (fun I => v I * v I) := by
        rw [← sumList_mul_left]
        apply sumList_le; intro I hI
        exact Int.mul_le_mul_of_nonneg_right
          (Int.ofNat_le.mpr (six_ap_comp_count_le_six hI)) (sq_nonneg _)
      omega
    have hcoeff : pI ^ 6 * 6 ≤ (pI * qI) ^ 3 := by
      have hdomI : (6 : Int) * pI ^ 3 ≤ qI ^ 3 := by
        have h := Int.ofNat_le.mpr hdom
        simpa [Int.natCast_mul, Int.natCast_pow] using h
      have h1 : pI ^ 3 * (6 * pI ^ 3) ≤ pI ^ 3 * qI ^ 3 :=
        Int.mul_le_mul_of_nonneg_left hdomI (int_pow_nonneg hp_nn 3)
      have hl : pI ^ 3 * (6 * pI ^ 3) = pI ^ 6 * 6 := by
        calc pI ^ 3 * (6 * pI ^ 3) = (pI ^ 3 * pI ^ 3) * 6 := by ac_rfl
          _ = pI ^ 6 * 6 := by rw [← Int.pow_add]
      have hr' : pI ^ 3 * qI ^ 3 = (pI * qI) ^ 3 := by rw [Int.mul_pow]
      rwa [hl, hr'] at h1
    have hsum_nn : 0 ≤ sumList (subsetsOfSize N 3) (fun I => v I * v I) :=
      sumList_nonneg (fun I _ => sq_nonneg _)
    have hp6_nn : 0 ≤ pI ^ 6 := int_pow_nonneg hp_nn 6
    have hmul1 : pI ^ 6 * sumList (subsetsOfSize N 3) (fun I =>
          sumList (subsetsOfSize N 3) (fun J =>
            if hasKAP 6 (unionSorted I J) then v I * v J else 0)) ≤
        pI ^ 6 * (6 * sumList (subsetsOfSize N 3) (fun I => v I * v I)) :=
      Int.mul_le_mul_of_nonneg_left hquad_le hp6_nn
    have hmul2 : (pI ^ 6 * 6) * sumList (subsetsOfSize N 3) (fun I => v I * v I) ≤
        (pI * qI) ^ 3 * sumList (subsetsOfSize N 3) (fun I => v I * v I) :=
      Int.mul_le_mul_of_nonneg_right hcoeff hsum_nn
    have hass : pI ^ 6 * (6 * sumList (subsetsOfSize N 3) (fun I => v I * v I)) =
        (pI ^ 6 * 6) * sumList (subsetsOfSize N 3) (fun I => v I * v I) := by ac_rfl
    omega

/-- **COROLLARY 5.1 (`L_3^+(H_6(N)) ≥ (11 / 31) * N` for ALL `N`, within `0.00014` of `1/(1+6^{1/3})`!):**
    `6 * 11^3 = 7986 ≤ 8000 = 20^3`. -/
theorem lasserre3_H6_eleven_thirtyfirsts_all_N (N : Nat) :
    FeasibleLasserrePos 3 6 N (31 ^ 6) (muTrunc 3 6 11 20) ∧
    (31 : Int) * sumObjLasserre N (muTrunc 3 6 11 20) = 11 * (N : Int) * ((31 ^ 6 : Nat) : Int) :=
  lasserre3_H6_sharp_all_N N 11 20 (by omega) (by decide)

/-- **COROLLARY 5.2 (`L_3^+(H_6(N)) ≥ (1 / 3) * N` for ALL `N`, closing `r = 3` in the `1/3` law!):**
    `6 * 1^3 = 6 ≤ 8 = 2^3`. -/
theorem lasserre3_H6_one_third_all_N (N : Nat) :
    FeasibleLasserrePos 3 6 N (3 ^ 6) (muTrunc 3 6 1 2) ∧
    (3 : Int) * sumObjLasserre N (muTrunc 3 6 1 2) = (N : Int) * ((3 ^ 6 : Nat) : Int) := by
  have h := lasserre3_H6_sharp_all_N N 1 2 (by omega) (by decide)
  simpa using h

/-- **COROLLARY 5.3 (Universal `1/3` Even-`k` Law for ALL `r ≥ 3`, i.e., ALL `k = 6, 8, 10, ...`):** -/
theorem lasserre_even_one_third_all_r_ge_3 (r N : Nat) (hr : 3 ≤ r) :
    FeasibleLasserrePos r (2 * r) N (3 ^ (2 * r)) (muTrunc r (2 * r) 1 2) ∧
    (3 : Int) * sumObjLasserre N (muTrunc r (2 * r) 1 2) =
      (N : Int) * ((3 ^ (2 * r) : Nat) : Int) := by
  by_cases hr3 : r = 3
  · subst hr3; exact lasserre3_H6_one_third_all_N N
  · have h := lasserre_even_half_degree_all_r_N r N 1 2 (by omega) (by omega)
      (by simpa [Nat.one_pow, Nat.mul_one] using pow2_ge_tri r (by omega))
    refine ⟨h.1, ?_⟩
    have hobj := h.2
    have h1 : ((1 : Int) + (2 : Int)) = 3 := rfl
    have h2 : (1 : Int) * (N : Int) = (N : Int) := Int.one_mul _
    change ((1 : Int) + (2 : Int)) * sumObjLasserre N (muTrunc r (2 * r) 1 2) =
        (1 : Int) * (N : Int) * (((1 + 2) ^ (2 * r) : Nat) : Int) at hobj
    rw [h1, h2] at hobj
    exact hobj

/-! ## Section 6. Sharp Odd Degree-6 SoS Barrier: `L_3^+(H_5(N)) ≥ (1 / 5) * N` for ALL `N` -/

/-- Exact 5-AP index-triples `(i, j, l)` (`0 ≤ i < j < l < 5`) grouped by `(b - a) : (c - b)`:
    every branch has length `≤ 4`! -/
def fiveAPTriples (a b c : Nat) : List (Nat × Nat × Nat) :=
  if b - a = c - b then [(0, 1, 2), (1, 2, 3), (2, 3, 4), (0, 2, 4)]
  else if 2 * (b - a) = c - b then [(0, 1, 3), (1, 2, 4)]
  else if b - a = 2 * (c - b) then [(0, 2, 3), (1, 3, 4)]
  else if 3 * (b - a) = c - b then [(0, 1, 4)]
  else if b - a = 3 * (c - b) then [(0, 3, 4)]
  else []

theorem fiveAPTriples_length_le (a b c : Nat) : (fiveAPTriples a b c).length ≤ 4 := by
  unfold fiveAPTriples
  repeat (split; try decide)
  decide

theorem mem_fiveAPTriples_of_ap {s d i j l : Nat} (hd : 0 < d) (hi : i < j) (hj : j < l) (hl : l < 5) :
    (i, j, l) ∈ fiveAPTriples (s + i * d) (s + j * d) (s + l * d) := by
  have hba : (s + j * d) - (s + i * d) = (j - i) * d := by
    rw [Nat.sub_mul]; have := Nat.mul_le_mul_right d (by omega : i ≤ j); omega
  have hcb : (s + l * d) - (s + j * d) = (l - j) * d := by
    rw [Nat.sub_mul]; have := Nat.mul_le_mul_right d (by omega : j ≤ l); omega
  have hcancel : ∀ u v : Nat, u * d = v * d ↔ u = v := fun u v =>
    ⟨fun h => Nat.eq_of_mul_eq_mul_right hd h, fun h => by rw [h]⟩
  unfold fiveAPTriples
  rw [hba, hcb]
  have hmul : ∀ m u : Nat, m * (u * d) = (m * u) * d := fun m u => (Nat.mul_assoc m u d).symm
  simp only [hmul, hcancel]
  have hi4 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hj4 : j = 1 ∨ j = 2 ∨ j = 3 := by omega
  have hl4 : l = 2 ∨ l = 3 ∨ l = 4 := by omega
  rcases hi4 with rfl | rfl | rfl <;>
    rcases hj4 with rfl | rfl | rfl <;>
    rcases hl4 with rfl | rfl | rfl <;>
    first | omega | decide

/-- Exact 10 ordered pairs `(i, j)` with `0 ≤ i < j < 5`. -/
def fiveAPPairs : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]

theorem mem_fiveAPPairs {i j : Nat} (hij : i < j) (hj : j < 5) : (i, j) ∈ fiveAPPairs := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have hj' : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases hi with rfl | rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl | rfl <;>
    first | omega | decide

/-- Helper: every `2`-set `S = [a, b]` has at most `10` disjoint 3-set completions `T` to a 5-AP. -/
theorem five_ap_count_2_3 {N : Nat} {S : List Nat} (hS : S ∈ subsetsOfSize N 2) :
    ((subsetsOfSize N 3).filter (fun T => hasKAP 5 (unionSorted S T))).length ≤ 10 := by
  have hSspec := mem_subsetsOfSize_iff.mp hS
  cases hSeq : S with
  | nil => rw [hSeq] at hSspec; simp at hSspec
  | cons a r1 =>
    cases r1 with
    | nil => rw [hSeq] at hSspec; simp at hSspec
    | cons b r2 =>
      cases r2 with
      | cons _ _ => rw [hSeq] at hSspec; simp at hSspec
      | nil =>
        subst hSeq
        let cand (p : Nat × Nat) : List Nat :=
          if p.1 < p.2 ∧ (b - a) % (p.2 - p.1) = 0 then
            let d := (b - a) / (p.2 - p.1)
            if p.1 * d ≤ a then diffSorted (apListGen 5 (a - p.1 * d) d) [a, b] else []
          else []
        let cands := fiveAPPairs.map cand
        have hsub : ∀ T ∈ (subsetsOfSize N 3).filter (fun T => hasKAP 5 (unionSorted [a, b] T)),
            T ∈ cands := by
          intro T hT
          rw [List.mem_filter] at hT
          have hTspec := mem_subsetsOfSize_iff.mp hT.1
          have hUpw := unionSorted_pairwise hSspec.2.1 hTspec.2.1
          rcases hasKAP_exists_ap hT.2 with ⟨s, d, hd, hap⟩
          have hPsub : (apListGen 5 s d).Sublist (unionSorted [a, b] T) := by
            rw [pairwise_sublist_iff_subset (apListGen_pairwise hd) hUpw]
            intro z hz; rcases (mem_apListGen_iff 5 s d z).mp hz with ⟨t, ht, rfl⟩; exact hap t ht
          have hsum := unionSorted_length_add_interSorted_length [a, b] T
          have hUlen_ge : 5 ≤ (unionSorted [a, b] T).length := by
            have := hPsub.length_le; rw [apListGen_length] at this; exact this
          have hUlen_eq : (unionSorted [a, b] T).length = 5 := by
            simp only [List.length_cons, List.length_nil] at hsum; omega
          have hPeq : apListGen 5 s d = unionSorted [a, b] T :=
            hPsub.eq_of_length (by rw [apListGen_length, hUlen_eq])
          have hinter_nil : interSorted [a, b] T = [] :=
            List.eq_nil_of_length_eq_zero (by simp only [List.length_cons, List.length_nil] at hsum; omega)
          have hTeq_diff : diffSorted (apListGen 5 s d) [a, b] = T := by
            rw [hPeq]
            apply eq_of_pairwise_mem_iff (diffSorted_pairwise hUpw hSspec.2.1) hTspec.2.1
            intro z; rw [mem_diffSorted_iff hUpw hSspec.2.1, mem_unionSorted_iff]
            constructor
            · rintro ⟨hzS | hzT, hnotS⟩; exact absurd hzS hnotS; exact hzT
            · intro hzT
              refine ⟨Or.inr hzT, fun hzS => ?_⟩
              have hmem := (mem_interSorted_iff hSspec.2.1 hTspec.2.1 z).mpr ⟨hzS, hzT⟩
              rw [hinter_nil] at hmem; cases hmem
          have haP : a ∈ apListGen 5 s d := by rw [hPeq, mem_unionSorted_iff]; exact Or.inl (List.mem_cons_self ..)
          have hbP : b ∈ apListGen 5 s d := by
            rw [hPeq, mem_unionSorted_iff]; exact Or.inl (List.mem_cons_of_mem a (List.mem_cons_self ..))
          rcases (mem_apListGen_iff 5 s d a).mp haP with ⟨i, hi, rfl⟩
          rcases (mem_apListGen_iff 5 s d b).mp hbP with ⟨j, hj, rfl⟩
          have hab : s + i * d < s + j * d := (List.pairwise_cons.mp hSspec.2.1).1 _ (List.mem_cons_self ..)
          have hij : i < j :=
            match Nat.lt_or_ge i j with
            | Or.inl h => h
            | Or.inr hge => by have := Nat.mul_le_mul_right d hge; omega
          have hba : (s + j * d) - (s + i * d) = (j - i) * d := by
            rw [Nat.sub_mul]; have := Nat.mul_le_mul_right d (by omega : i ≤ j); omega
          have hmod : ((s + j * d) - (s + i * d)) % (j - i) = 0 := by rw [hba, Nat.mul_mod_right]
          have hdiv : ((s + j * d) - (s + i * d)) / (j - i) = d := by
            rw [hba, Nat.mul_div_cancel_left d (by omega)]
          have hs_eq : (s + i * d) - i * d = s := by omega
          simp only [cands, List.mem_map]
          refine ⟨(i, j), mem_fiveAPPairs hij hj, ?_⟩
          simp only [cand, hij, hmod, and_self, ite_true, hdiv, Nat.le_add_left, hs_eq]
          exact hTeq_diff
        have hlen : cands.length = 10 := rfl
        rw [← hlen]
        exact nodup_filter_length_le_list ((subsetsOfSize_nodup N 3).filter _) hsub

/-- Helper: every `3`-set `S = [a, b, c]` has at most `4` disjoint 2-set completions `T` to a 5-AP. -/
theorem five_ap_count_3_2 {N : Nat} {S : List Nat} (hS : S ∈ subsetsOfSize N 3) :
    ((subsetsOfSize N 2).filter (fun T => hasKAP 5 (unionSorted S T))).length ≤ 4 := by
  have hSspec := mem_subsetsOfSize_iff.mp hS
  cases hSeq : S with
  | nil => rw [hSeq] at hSspec; simp at hSspec
  | cons a r1 =>
    cases r1 with
    | nil => rw [hSeq] at hSspec; simp at hSspec
    | cons b r2 =>
      cases r2 with
      | nil => rw [hSeq] at hSspec; simp at hSspec
      | cons c r3 =>
        cases r3 with
        | cons _ _ => rw [hSeq] at hSspec; simp at hSspec
        | nil =>
          subst hSeq
          let cand (t : Nat × Nat × Nat) : List Nat :=
            if t.1 < t.2.1 ∧ (b - a) % (t.2.1 - t.1) = 0 then
              let d := (b - a) / (t.2.1 - t.1)
              if t.1 * d ≤ a then diffSorted (apListGen 5 (a - t.1 * d) d) [a, b, c] else []
            else []
          let cands := (fiveAPTriples a b c).map cand
          have hsub : ∀ T ∈ (subsetsOfSize N 2).filter (fun T => hasKAP 5 (unionSorted [a, b, c] T)),
              T ∈ cands := by
            intro T hT
            rw [List.mem_filter] at hT
            have hTspec := mem_subsetsOfSize_iff.mp hT.1
            have hUpw := unionSorted_pairwise hSspec.2.1 hTspec.2.1
            rcases hasKAP_exists_ap hT.2 with ⟨s, d, hd, hap⟩
            have hPsub : (apListGen 5 s d).Sublist (unionSorted [a, b, c] T) := by
              rw [pairwise_sublist_iff_subset (apListGen_pairwise hd) hUpw]
              intro z hz; rcases (mem_apListGen_iff 5 s d z).mp hz with ⟨t, ht, rfl⟩; exact hap t ht
            have hsum := unionSorted_length_add_interSorted_length [a, b, c] T
            have hUlen_ge : 5 ≤ (unionSorted [a, b, c] T).length := by
              have := hPsub.length_le; rw [apListGen_length] at this; exact this
            have hUlen_eq : (unionSorted [a, b, c] T).length = 5 := by
              simp only [List.length_cons, List.length_nil] at hsum; omega
            have hPeq : apListGen 5 s d = unionSorted [a, b, c] T :=
              hPsub.eq_of_length (by rw [apListGen_length, hUlen_eq])
            have hinter_nil : interSorted [a, b, c] T = [] :=
              List.eq_nil_of_length_eq_zero (by simp only [List.length_cons, List.length_nil] at hsum; omega)
            have hTeq_diff : diffSorted (apListGen 5 s d) [a, b, c] = T := by
              rw [hPeq]
              apply eq_of_pairwise_mem_iff (diffSorted_pairwise hUpw hSspec.2.1) hTspec.2.1
              intro z; rw [mem_diffSorted_iff hUpw hSspec.2.1, mem_unionSorted_iff]
              constructor
              · rintro ⟨hzS | hzT, hnotS⟩; exact absurd hzS hnotS; exact hzT
              · intro hzT
                refine ⟨Or.inr hzT, fun hzS => ?_⟩
                have hmem := (mem_interSorted_iff hSspec.2.1 hTspec.2.1 z).mpr ⟨hzS, hzT⟩
                rw [hinter_nil] at hmem; cases hmem
            have haP : a ∈ apListGen 5 s d := by rw [hPeq, mem_unionSorted_iff]; exact Or.inl (List.mem_cons_self ..)
            have hbP : b ∈ apListGen 5 s d := by
              rw [hPeq, mem_unionSorted_iff]; exact Or.inl (List.mem_cons_of_mem a (List.mem_cons_self ..))
            have hcP : c ∈ apListGen 5 s d := by
              rw [hPeq, mem_unionSorted_iff]
              exact Or.inl (List.mem_cons_of_mem a (List.mem_cons_of_mem b (List.mem_cons_self ..)))
            rcases (mem_apListGen_iff 5 s d a).mp haP with ⟨i, hi, rfl⟩
            rcases (mem_apListGen_iff 5 s d b).mp hbP with ⟨j, hj, rfl⟩
            rcases (mem_apListGen_iff 5 s d c).mp hcP with ⟨l, hl, rfl⟩
            have hpw := List.pairwise_cons.mp hSspec.2.1
            have hab : s + i * d < s + j * d := hpw.1 _ (List.mem_cons_self ..)
            have hbc : s + j * d < s + l * d := (List.pairwise_cons.mp hpw.2).1 _ (List.mem_cons_self ..)
            have hij : i < j :=
              match Nat.lt_or_ge i j with | Or.inl h => h | Or.inr hge => by have := Nat.mul_le_mul_right d hge; omega
            have hjl : j < l :=
              match Nat.lt_or_ge j l with | Or.inl h => h | Or.inr hge => by have := Nat.mul_le_mul_right d hge; omega
            have hba : (s + j * d) - (s + i * d) = (j - i) * d := by
              rw [Nat.sub_mul]; have := Nat.mul_le_mul_right d (by omega : i ≤ j); omega
            have hmod : ((s + j * d) - (s + i * d)) % (j - i) = 0 := by rw [hba, Nat.mul_mod_right]
            have hdiv : ((s + j * d) - (s + i * d)) / (j - i) = d := by
              rw [hba, Nat.mul_div_cancel_left d (by omega)]
            have hs_eq : (s + i * d) - i * d = s := by omega
            simp only [cands, List.mem_map]
            refine ⟨(i, j, l), mem_fiveAPTriples_of_ap hd hij hjl hl, ?_⟩
            simp only [cand, hij, hmod, and_self, ite_true, hdiv, Nat.le_add_left, hs_eq]
            exact hTeq_diff
          have hclen : cands.length ≤ 4 := by
            simp only [cands, List.length_map]; exact fiveAPTriples_length_le a b c
          exact Nat.le_trans (nodup_filter_length_le_list ((subsetsOfSize_nodup N 2).filter _) hsub) hclen

/-- Helper: every `3`-set `S` has at most `12` overlapping 3-sets `T` (`|S ∩ T| = 1`) whose
    union `S ∪ T` is a 5-AP (`hasKAP 5 (S ∪ T)`). -/
theorem five_ap_count_3_3_overlap1 {N : Nat} {S : List Nat} (hS : S ∈ subsetsOfSize N 3) :
    ((subsetsOfSize N 3).filter (fun T =>
      decide ((interSorted S T).length = 1) && hasKAP 5 (unionSorted S T))).length ≤ 12 := by
  have hSspec := mem_subsetsOfSize_iff.mp hS
  cases hSeq : S with
  | nil => rw [hSeq] at hSspec; simp at hSspec
  | cons a r1 =>
    cases r1 with
    | nil => rw [hSeq] at hSspec; simp at hSspec
    | cons b r2 =>
      cases r2 with
      | nil => rw [hSeq] at hSspec; simp at hSspec
      | cons c r3 =>
        cases r3 with
        | cons _ _ => rw [hSeq] at hSspec; simp at hSspec
        | nil =>
          subst hSeq
          let cand (t : Nat × Nat × Nat) (z : Nat) : List Nat :=
            if t.1 < t.2.1 ∧ (b - a) % (t.2.1 - t.1) = 0 then
              let d := (b - a) / (t.2.1 - t.1)
              if t.1 * d ≤ a then unionSorted [z] (diffSorted (apListGen 5 (a - t.1 * d) d) [a, b, c]) else []
            else []
          let cands := (fiveAPTriples a b c).flatMap (fun t => [a, b, c].map (cand t))
          have hclen : cands.length ≤ 12 := by
            have h1 := flatMap_length_le (fiveAPTriples a b c) (fun t => [a, b, c].map (cand t)) 3
              (fun _ _ => by simp)
            have h2 := fiveAPTriples_length_le a b c
            change ((fiveAPTriples a b c).flatMap (fun t => [a, b, c].map (cand t))).length ≤ 12
            omega
          have hsub : ∀ T ∈ (subsetsOfSize N 3).filter (fun T =>
              decide ((interSorted [a, b, c] T).length = 1) && hasKAP 5 (unionSorted [a, b, c] T)),
              T ∈ cands := by
            intro T hT
            rw [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hT
            rcases hT with ⟨hTmem, hinter1, hkap⟩
            have hTspec := mem_subsetsOfSize_iff.mp hTmem
            have hUpw := unionSorted_pairwise hSspec.2.1 hTspec.2.1
            rcases hasKAP_exists_ap hkap with ⟨s, d, hd, hap⟩
            have hPsub : (apListGen 5 s d).Sublist (unionSorted [a, b, c] T) := by
              rw [pairwise_sublist_iff_subset (apListGen_pairwise hd) hUpw]
              intro z hz; rcases (mem_apListGen_iff 5 s d z).mp hz with ⟨t, ht, rfl⟩; exact hap t ht
            have hsum := unionSorted_length_add_interSorted_length [a, b, c] T
            have hUlen_eq : (unionSorted [a, b, c] T).length = 5 := by
              simp only [List.length_cons, List.length_nil] at hsum; omega
            have hPeq : apListGen 5 s d = unionSorted [a, b, c] T :=
              hPsub.eq_of_length (by rw [apListGen_length, hUlen_eq])
            -- Extract the unique element `z` in `interSorted [a, b, c] T`!
            cases hIeq : interSorted [a, b, c] T with
            | nil => rw [hIeq] at hinter1; simp at hinter1
            | cons z zrest =>
              cases zrest with
              | cons _ _ => rw [hIeq] at hinter1; simp at hinter1
              | nil =>
                have hz_inter : z ∈ interSorted [a, b, c] T := by rw [hIeq]; exact List.mem_cons_self ..
                have hzST := (mem_interSorted_iff hSspec.2.1 hTspec.2.1 z).mp hz_inter
                have hTeq : unionSorted [z] (diffSorted (apListGen 5 s d) [a, b, c]) = T := by
                  rw [hPeq]
                  apply eq_of_pairwise_mem_iff
                    (unionSorted_pairwise (List.pairwise_singleton _ _) (diffSorted_pairwise hUpw hSspec.2.1))
                    hTspec.2.1
                  intro x
                  rw [mem_unionSorted_iff, List.mem_singleton,
                      mem_diffSorted_iff hUpw hSspec.2.1, mem_unionSorted_iff]
                  constructor
                  · rintro (rfl | ⟨hxS | hxT, hnotS⟩)
                    · exact hzST.2
                    · exact absurd hxS hnotS
                    · exact hxT
                  · intro hxT
                    by_cases hxS : x ∈ [a, b, c]
                    · have hxin : x ∈ interSorted [a, b, c] T :=
                        (mem_interSorted_iff hSspec.2.1 hTspec.2.1 x).mpr ⟨hxS, hxT⟩
                      rw [hIeq, List.mem_singleton] at hxin
                      exact Or.inl hxin
                    · exact Or.inr ⟨Or.inr hxT, hxS⟩
                have haP : a ∈ apListGen 5 s d := by rw [hPeq, mem_unionSorted_iff]; exact Or.inl (List.mem_cons_self ..)
                have hbP : b ∈ apListGen 5 s d := by
                  rw [hPeq, mem_unionSorted_iff]; exact Or.inl (List.mem_cons_of_mem a (List.mem_cons_self ..))
                have hcP : c ∈ apListGen 5 s d := by
                  rw [hPeq, mem_unionSorted_iff]
                  exact Or.inl (List.mem_cons_of_mem a (List.mem_cons_of_mem b (List.mem_cons_self ..)))
                rcases (mem_apListGen_iff 5 s d a).mp haP with ⟨i, hi, rfl⟩
                rcases (mem_apListGen_iff 5 s d b).mp hbP with ⟨j, hj, rfl⟩
                rcases (mem_apListGen_iff 5 s d c).mp hcP with ⟨l, hl, rfl⟩
                have hpw := List.pairwise_cons.mp hSspec.2.1
                have hab : s + i * d < s + j * d := hpw.1 _ (List.mem_cons_self ..)
                have hbc : s + j * d < s + l * d := (List.pairwise_cons.mp hpw.2).1 _ (List.mem_cons_self ..)
                have hij : i < j :=
                  match Nat.lt_or_ge i j with | Or.inl h => h | Or.inr hge => by have := Nat.mul_le_mul_right d hge; omega
                have hjl : j < l :=
                  match Nat.lt_or_ge j l with | Or.inl h => h | Or.inr hge => by have := Nat.mul_le_mul_right d hge; omega
                have hba : (s + j * d) - (s + i * d) = (j - i) * d := by
                  rw [Nat.sub_mul]; have := Nat.mul_le_mul_right d (by omega : i ≤ j); omega
                have hmod : ((s + j * d) - (s + i * d)) % (j - i) = 0 := by rw [hba, Nat.mul_mod_right]
                have hdiv : ((s + j * d) - (s + i * d)) / (j - i) = d := by
                  rw [hba, Nat.mul_div_cancel_left d (by omega)]
                have hs_eq : (s + i * d) - i * d = s := by omega
                simp only [cands, List.mem_flatMap, List.mem_map]
                refine ⟨(i, j, l), mem_fiveAPTriples_of_ap hd hij hjl hl, z, hzST.1, ?_⟩
                simp only [cand, hij, hmod, and_self, ite_true, hdiv, Nat.le_add_left, hs_eq]
                exact hTeq
          exact Nat.le_trans (nodup_filter_length_le_list ((subsetsOfSize_nodup N 3).filter _) hsub) hclen

/-- **EXACT 6-SET TWO-5-AP RIGIDITY LEMMA:**
    If a strictly sorted 6-set `U` has NO isolated element for 5-APs (i.e. every element of `U`
    belongs to some 5-AP inside `U`), then `U` MUST be a 6-AP (`hasKAP 6 U = true`)! -/
theorem hasKAP6_of_six_set_no_isolated_5AP {U : List Nat} (hUpw : U.Pairwise (· < ·))
    (hUlen : U.length = 6)
    (hcover : ∀ w ∈ U, ∃ a d : Nat, 0 < d ∧ (∀ t < 5, a + t * d ∈ U) ∧ ∃ t < 5, a + t * d = w) :
    hasKAP 6 U = true := by
  cases hUeq : U with
  | nil => rw [hUeq] at hUlen; simp at hUlen
  | cons x0 r1 =>
    cases r1 with
    | nil => rw [hUeq] at hUlen; simp at hUlen
    | cons x1 r2 =>
      cases r2 with
      | nil => rw [hUeq] at hUlen; simp at hUlen
      | cons x2 r3 =>
        cases r3 with
        | nil => rw [hUeq] at hUlen; simp at hUlen
        | cons x3 r4 =>
          cases r4 with
          | nil => rw [hUeq] at hUlen; simp at hUlen
          | cons x4 r5 =>
            cases r5 with
            | nil => rw [hUeq] at hUlen; simp at hUlen
            | cons x5 r6 =>
              cases r6 with
              | cons _ _ => rw [hUeq] at hUlen; simp at hUlen
              | nil =>
                subst hUeq
                -- Extract `x0 < x1 < x2 < x3 < x4 < x5`
                have h01 : x0 < x1 := (List.pairwise_cons.mp hUpw).1 x1 (List.mem_cons_self ..)
                have h12 : x1 < x2 := (List.pairwise_cons.mp (List.pairwise_cons.mp hUpw).2).1 x2 (List.mem_cons_self ..)
                have h23 : x2 < x3 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hUpw).2).2).1 x3 (List.mem_cons_self ..)
                have h34 : x3 < x4 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hUpw).2).2).2).1 x4 (List.mem_cons_self ..)
                have h45 : x4 < x5 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hUpw).2).2).2).2).1 x5 (List.mem_cons_self ..)
                -- Any strictly sorted 5-AP `P ⊆ [x0, x1, x2, x3, x4, x5]` omits exactly ONE of the 6 elements!
                have h5ap_shape : ∀ a d : Nat, 0 < d → (∀ t < 5, a + t * d ∈ [x0, x1, x2, x3, x4, x5]) →
                    (apListGen 5 a d = [x1, x2, x3, x4, x5]) ∨
                    (apListGen 5 a d = [x0, x2, x3, x4, x5]) ∨
                    (apListGen 5 a d = [x0, x1, x3, x4, x5]) ∨
                    (apListGen 5 a d = [x0, x1, x2, x4, x5]) ∨
                    (apListGen 5 a d = [x0, x1, x2, x3, x5]) ∨
                    (apListGen 5 a d = [x0, x1, x2, x3, x4]) := by
                  intro a d hd hap
                  have hsub : (apListGen 5 a d).Sublist [x0, x1, x2, x3, x4, x5] := by
                    rw [pairwise_sublist_iff_subset (apListGen_pairwise hd) hUpw]
                    intro z hz; rcases (mem_apListGen_iff 5 a d z).mp hz with ⟨t, ht, rfl⟩; exact hap t ht
                  have hlen : (apListGen 5 a d).length = 5 := apListGen_length 5 a d
                  -- General lemma: any length-5 sublist of a 6-element list is one of the 6 drop-1 lists!
                  have hdrop : ∀ {α : Type} {A : List α} {b0 b1 b2 b3 b4 b5 : α},
                      A.Sublist [b0, b1, b2, b3, b4, b5] → A.length = 5 →
                      A = [b1, b2, b3, b4, b5] ∨ A = [b0, b2, b3, b4, b5] ∨
                      A = [b0, b1, b3, b4, b5] ∨ A = [b0, b1, b2, b4, b5] ∨
                      A = [b0, b1, b2, b3, b5] ∨ A = [b0, b1, b2, b3, b4] := by
                    intro α A b0 b1 b2 b3 b4 b5 hs hl
                    cases hs with
                    | cons _ hs1 =>
                      left; exact hs1.eq_of_length (by simpa using hl)
                    | cons_cons _ hs1 =>
                      cases hs1 with
                      | cons _ hs2 =>
                        right; left; congr 1; exact hs2.eq_of_length (by simp at hl; omega)
                      | cons_cons _ hs2 =>
                        cases hs2 with
                        | cons _ hs3 =>
                          right; right; left; congr 1; congr 1; exact hs3.eq_of_length (by simp at hl; omega)
                        | cons_cons _ hs3 =>
                          cases hs3 with
                          | cons _ hs4 =>
                            right; right; right; left
                            congr 1; congr 1; congr 1; exact hs4.eq_of_length (by simp at hl; omega)
                          | cons_cons _ hs4 =>
                            cases hs4 with
                            | cons _ hs5 =>
                              right; right; right; right; left
                              congr 1; congr 1; congr 1; congr 1; exact hs5.eq_of_length (by simp at hl; omega)
                            | cons_cons _ hs5 =>
                              cases hs5 with
                              | cons _ hs6 =>
                                right; right; right; right; right
                                congr 1; congr 1; congr 1; congr 1; congr 1
                                cases hs6; rfl
                              | cons_cons _ hs6 =>
                                cases hs6; simp at hl
                  exact hdrop hsub hlen
                -- Apply `hcover` to `x0` (gives a 5-AP containing `x0`) and to `x5` (gives a 5-AP containing `x5`),
                -- plus check the omitted element of the first 5-AP!
                rcases hcover x0 (List.mem_cons_self ..) with ⟨a1, d1, hd1, hap1, t1, ht1, hx0_eq⟩
                have hshape1 := h5ap_shape a1 d1 hd1 hap1
                -- A 5-AP containing `x0` cannot be `[x1, x2, x3, x4, x5]`!
                have hnot_drop0 : apListGen 5 a1 d1 ≠ [x1, x2, x3, x4, x5] := by
                  intro heq
                  have hx0m : x0 ∈ apListGen 5 a1 d1 := (mem_apListGen_iff 5 a1 d1 x0).mpr ⟨t1, ht1, hx0_eq⟩
                  rw [heq] at hx0m
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx0m
                  omega
                -- Helper: from `apListGen 5 a d = [y0, y1, y2, y3, y4]`, extract the 4 equal gaps!
                have haps : ∀ a d y0 y1 y2 y3 y4 : Nat,
                    apListGen 5 a d = [y0, y1, y2, y3, y4] →
                    y1 - y0 = d ∧ y2 - y1 = d ∧ y3 - y2 = d ∧ y4 - y3 = d ∧ y0 = a := by
                  intro a d y0 y1 y2 y3 y4 h
                  have hlist : apListGen 5 a d = [a, a + d, a + 2 * d, a + 3 * d, a + 4 * d] := by
                    simp [apListGen, List.range_succ]
                  rw [hlist] at h
                  injection h with h0 h'; injection h' with h1 h''; injection h'' with h2 h'''
                  injection h''' with h3 h4'; injection h4' with h4 _
                  omega
                -- Now case-split on which element `P1` omits (`x1, x2, x3, x4`, or `x5`), and apply `hcover`
                -- to THAT omitted element! Only `[x0..x4] + [x1..x5]` is consistent, forcing a 6-AP!
                rcases hshape1 with h1 | h1 | h1 | h1 | h1 | h1
                · exact absurd h1 hnot_drop0
                · -- `P1 = [x0, x2, x3, x4, x5]` omits `x1`: cover `x1` by `P2`!
                  have g1 := haps a1 d1 x0 x2 x3 x4 x5 h1
                  rcases hcover x1 (by simp) with ⟨a2, d2, hd2, hap2, t2, ht2, hx1_eq⟩
                  have hx1m : x1 ∈ apListGen 5 a2 d2 := (mem_apListGen_iff 5 a2 d2 x1).mpr ⟨t2, ht2, hx1_eq⟩
                  rcases h5ap_shape a2 d2 hd2 hap2 with h2 | h2 | h2 | h2 | h2 | h2
                  · have g2 := haps a2 d2 x1 x2 x3 x4 x5 h2; omega
                  · rw [h2] at hx1m; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1m; omega
                  · have g2 := haps a2 d2 x0 x1 x3 x4 x5 h2; omega
                  · have g2 := haps a2 d2 x0 x1 x2 x4 x5 h2; omega
                  · have g2 := haps a2 d2 x0 x1 x2 x3 x5 h2; omega
                  · have g2 := haps a2 d2 x0 x1 x2 x3 x4 h2; omega
                · -- `P1 = [x0, x1, x3, x4, x5]` omits `x2`: cover `x2` by `P2`!
                  have g1 := haps a1 d1 x0 x1 x3 x4 x5 h1
                  rcases hcover x2 (by simp) with ⟨a2, d2, hd2, hap2, t2, ht2, hx2_eq⟩
                  have hx2m : x2 ∈ apListGen 5 a2 d2 := (mem_apListGen_iff 5 a2 d2 x2).mpr ⟨t2, ht2, hx2_eq⟩
                  rcases h5ap_shape a2 d2 hd2 hap2 with h2 | h2 | h2 | h2 | h2 | h2
                  · have g2 := haps a2 d2 x1 x2 x3 x4 x5 h2; omega
                  · have g2 := haps a2 d2 x0 x2 x3 x4 x5 h2; omega
                  · rw [h2] at hx2m; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx2m; omega
                  · have g2 := haps a2 d2 x0 x1 x2 x4 x5 h2; omega
                  · have g2 := haps a2 d2 x0 x1 x2 x3 x5 h2; omega
                  · have g2 := haps a2 d2 x0 x1 x2 x3 x4 h2; omega
                · -- `P1 = [x0, x1, x2, x4, x5]` omits `x3`: cover `x3` by `P2`!
                  have g1 := haps a1 d1 x0 x1 x2 x4 x5 h1
                  rcases hcover x3 (by simp) with ⟨a2, d2, hd2, hap2, t2, ht2, hx3_eq⟩
                  have hx3m : x3 ∈ apListGen 5 a2 d2 := (mem_apListGen_iff 5 a2 d2 x3).mpr ⟨t2, ht2, hx3_eq⟩
                  rcases h5ap_shape a2 d2 hd2 hap2 with h2 | h2 | h2 | h2 | h2 | h2
                  · have g2 := haps a2 d2 x1 x2 x3 x4 x5 h2; omega
                  · have g2 := haps a2 d2 x0 x2 x3 x4 x5 h2; omega
                  · have g2 := haps a2 d2 x0 x1 x3 x4 x5 h2; omega
                  · rw [h2] at hx3m; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx3m; omega
                  · have g2 := haps a2 d2 x0 x1 x2 x3 x5 h2; omega
                  · have g2 := haps a2 d2 x0 x1 x2 x3 x4 h2; omega
                · -- `P1 = [x0, x1, x2, x3, x5]` omits `x4`: cover `x4` by `P2`!
                  have g1 := haps a1 d1 x0 x1 x2 x3 x5 h1
                  rcases hcover x4 (by simp) with ⟨a2, d2, hd2, hap2, t2, ht2, hx4_eq⟩
                  have hx4m : x4 ∈ apListGen 5 a2 d2 := (mem_apListGen_iff 5 a2 d2 x4).mpr ⟨t2, ht2, hx4_eq⟩
                  rcases h5ap_shape a2 d2 hd2 hap2 with h2 | h2 | h2 | h2 | h2 | h2
                  · have g2 := haps a2 d2 x1 x2 x3 x4 x5 h2; omega
                  · have g2 := haps a2 d2 x0 x2 x3 x4 x5 h2; omega
                  · have g2 := haps a2 d2 x0 x1 x3 x4 x5 h2; omega
                  · have g2 := haps a2 d2 x0 x1 x2 x4 x5 h2; omega
                  · rw [h2] at hx4m; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx4m; omega
                  · have g2 := haps a2 d2 x0 x1 x2 x3 x4 h2; omega
                · -- `P1 = [x0, x1, x2, x3, x4]` omits `x5`: cover `x5` by `P2` → forces `P2 = [x1,x2,x3,x4,x5]` → 6-AP!
                  have g1 := haps a1 d1 x0 x1 x2 x3 x4 h1
                  rcases hcover x5 (by simp) with ⟨a2, d2, hd2, hap2, t2, ht2, hx5_eq⟩
                  have hx5m : x5 ∈ apListGen 5 a2 d2 := (mem_apListGen_iff 5 a2 d2 x5).mpr ⟨t2, ht2, hx5_eq⟩
                  rcases h5ap_shape a2 d2 hd2 hap2 with h2 | h2 | h2 | h2 | h2 | h2
                  · have g2 := haps a2 d2 x1 x2 x3 x4 x5 h2
                    apply hasKAP_of_exists_ap (by omega) hd1
                    intro t ht
                    have ht6 : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by omega
                    rcases ht6 with rfl | rfl | rfl | rfl | rfl | rfl
                    · simp only [Nat.zero_mul, Nat.add_zero, List.mem_cons]; left; omega
                    · simp only [Nat.one_mul, List.mem_cons]; right; left; omega
                    · simp only [List.mem_cons]; right; right; left; omega
                    · simp only [List.mem_cons]; right; right; right; left; omega
                    · simp only [List.mem_cons]; right; right; right; right; left; omega
                    · simp only [List.mem_cons, List.not_mem_nil, or_false]; right; right; right; right; right; omega
                  · have g2 := haps a2 d2 x0 x2 x3 x4 x5 h2; omega
                  · have g2 := haps a2 d2 x0 x1 x3 x4 x5 h2; omega
                  · have g2 := haps a2 d2 x0 x1 x2 x4 x5 h2; omega
                  · have g2 := haps a2 d2 x0 x1 x2 x3 x5 h2; omega
                  · rw [h2] at hx5m; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx5m; omega

/-- Exact evaluation of `walshPerturbCoeff 5 1 4 S T` on all nonzero `(S, T)` shapes! -/
theorem walshPerturbCoeff_5_1_4_cases {N : Nat} {S T : List Nat}
    (hS : S ∈ subsetsLe N 3) (hT : T ∈ subsetsLe N 3) :
    (S.length = 2 ∧ T.length = 3 ∧ hasKAP 5 (unionSorted S T) = true ∧ walshPerturbCoeff 5 1 4 S T = 1) ∨
    (S.length = 3 ∧ T.length = 2 ∧ hasKAP 5 (unionSorted S T) = true ∧ walshPerturbCoeff 5 1 4 S T = 1) ∨
    (S.length = 3 ∧ T.length = 3 ∧ (interSorted S T).length = 1 ∧ hasKAP 5 (unionSorted S T) = true ∧
      walshPerturbCoeff 5 1 4 S T = 3) ∨
    (S.length = 3 ∧ T.length = 3 ∧ (interSorted S T).length = 0 ∧ hasKAP 6 (unionSorted S T) = true ∧
      walshPerturbCoeff 5 1 4 S T = -1) ∨
    walshPerturbCoeff 5 1 4 S T = 0 := by
  have hSspec := mem_subsetsLe_iff.mp hS
  have hTspec := mem_subsetsLe_iff.mp hT
  by_cases hzero : walshPerturbCoeff 5 1 4 S T = 0
  · exact Or.inr (Or.inr (Or.inr (Or.inr hzero)))
  · have hUge : 5 ≤ (unionSorted S T).length :=
      length_unionSorted_ge_k_of_walshPerturbCoeff_ne_zero (by omega) 1 4 hSspec.2.1 hTspec.2.1 hzero
    have hsum := unionSorted_length_add_interSorted_length S T
    have hkap5 : hasKAP 5 (unionSorted S T) = true := by
      cases h : hasKAP 5 (unionSorted S T)
      · exfalso; apply hzero; unfold walshPerturbCoeff
        apply sumList_eq_zero; intro I hI; apply sumList_eq_zero; intro J hJ
        have hf : hasKAP 5 (unionSorted I J) = false := by
          cases h1 : hasKAP 5 (unionSorted I J)
          · rfl
          · exfalso
            have hm := hasKAP_mono (fun z hz => by
              rw [mem_unionSorted_iff] at hz ⊢
              rcases hz with h1' | h2'
              · exact Or.inl ((mem_powerList_iff.mp hI).subset h1')
              · exact Or.inr ((mem_powerList_iff.mp hJ).subset h2')) h1
            rw [hm] at h; cases h
        simp [hf]
      · rfl
    -- Helper: if `I ⊆ S`, `J ⊆ T`, `|S ∪ T| = 5`, `hasKAP 5 (I ∪ J) = true`, then `I ∪ J = S ∪ T`!
    have hfull5 : ∀ I ∈ powerList S, ∀ J ∈ powerList T,
        (unionSorted S T).length = 5 → hasKAP 5 (unionSorted I J) = true →
        unionSorted I J = unionSorted S T := by
      intro I hI J hJ hlen5 hkapIJ
      have hIpw := hSspec.2.1.sublist (mem_powerList_iff.mp hI)
      have hJpw := hTspec.2.1.sublist (mem_powerList_iff.mp hJ)
      have hUpw := unionSorted_pairwise hSspec.2.1 hTspec.2.1
      have hIJpw := unionSorted_pairwise hIpw hJpw
      have hsub : (unionSorted I J).Sublist (unionSorted S T) := by
        rw [pairwise_sublist_iff_subset hIJpw hUpw]
        intro z hz; rw [mem_unionSorted_iff] at hz ⊢
        rcases hz with h1 | h2
        · exact Or.inl ((mem_powerList_iff.mp hI).subset h1)
        · exact Or.inr ((mem_powerList_iff.mp hJ).subset h2)
      have hge5 : 5 ≤ (unionSorted I J).length :=
        match Nat.lt_or_ge (unionSorted I J).length 5 with
        | Or.inr hge => hge
        | Or.inl hlt => by
          have hf := hasKAP_false_of_length_lt (k := 5) hIJpw hlt
          rw [hf] at hkapIJ; cases hkapIJ
      have hle_len := hsub.length_le
      exact hsub.eq_of_length (by omega)
    -- Split into the 4 possible `(S.length, T.length, (interSorted S T).length)` shapes with `|S ∪ T| ≥ 5`:
    have hcase : (S.length = 2 ∧ T.length = 3 ∧ (interSorted S T).length = 0) ∨
        (S.length = 3 ∧ T.length = 2 ∧ (interSorted S T).length = 0) ∨
        (S.length = 3 ∧ T.length = 3 ∧ (interSorted S T).length = 1) ∨
        (S.length = 3 ∧ T.length = 3 ∧ (interSorted S T).length = 0) := by omega
    rcases hcase with ⟨hSl, hTl, hIl⟩ | ⟨hSl, hTl, hIl⟩ | ⟨hSl, hTl, hIl⟩ | ⟨hSl, hTl, hIl⟩
    · -- Case 1: `(2, 3, 0)` — only `I = S, J = T` has `|I ∪ J| = 5`, giving `C = 1`!
      left; refine ⟨hSl, hTl, hkap5, ?_⟩
      unfold walshPerturbCoeff
      have honly : ∀ I ∈ powerList S,
          sumList (powerList T) (fun J =>
            if hasKAP 5 (unionSorted I J) then
              (-1 : Int) ^ ((S.length - I.length) + (T.length - J.length)) *
              (1 : Int) ^ (S.length + T.length - (interSorted I J).length) *
              (1 + 4 : Int) ^ (interSorted I J).length
            else 0) = if I = S then 1 else 0 := by
        intro I hI
        have hIsub := mem_powerList_iff.mp hI
        by_cases hIS : I = S
        · subst hIS
          have honlyJ : ∀ J ∈ powerList T,
              (if hasKAP 5 (unionSorted I J) then
                (-1 : Int) ^ ((I.length - I.length) + (T.length - J.length)) *
                (1 : Int) ^ (I.length + T.length - (interSorted I J).length) *
                (1 + 4 : Int) ^ (interSorted I J).length
              else 0) = if J = T then 1 else 0 := by
            intro J hJ
            have hJsub := mem_powerList_iff.mp hJ
            by_cases hJT : J = T
            · subst hJT; simp [hkap5, hIl, Int.one_pow]
            · have hJlt : J.length < T.length := by
                have hle := hJsub.length_le
                have hne : J.length ≠ T.length := fun h => hJT (hJsub.eq_of_length h)
                omega
              have hf : hasKAP 5 (unionSorted I J) = false := by
                apply hasKAP_false_of_length_lt (unionSorted_pairwise hSspec.2.1 (hTspec.2.1.sublist hJsub))
                have hs := unionSorted_length_add_interSorted_length I J; omega
              simp [hJT, hf]
          rw [sumList_congr honlyJ, sumList_single_of_nodup (powerList_nodup (pairwise_lt_nodup hTspec.2.1))
            (mem_powerList_iff.mpr (List.Sublist.refl T))]
          simp
        · simp only [hIS, ite_false]
          apply sumList_eq_zero; intro J hJ
          have hIlt : I.length < S.length := by
            have hle := hIsub.length_le
            have hne : I.length ≠ S.length := fun h => hIS (hIsub.eq_of_length h)
            omega
          have hJle := (mem_powerList_iff.mp hJ).length_le
          have hf : hasKAP 5 (unionSorted I J) = false := by
            apply hasKAP_false_of_length_lt
              (unionSorted_pairwise (hSspec.2.1.sublist hIsub) (hTspec.2.1.sublist (mem_powerList_iff.mp hJ)))
            have hs := unionSorted_length_add_interSorted_length I J; omega
          simp [hf]
      rw [sumList_congr honly, sumList_single_of_nodup (powerList_nodup (pairwise_lt_nodup hSspec.2.1))
        (mem_powerList_iff.mpr (List.Sublist.refl S))]
    · -- Case 2: `(3, 2, 0)` — symmetric to Case 1!
      right; left; refine ⟨hSl, hTl, hkap5, ?_⟩
      rw [walshPerturbCoeff_symm]
      unfold walshPerturbCoeff
      have hkap5' : hasKAP 5 (unionSorted T S) = true := by rwa [unionSorted_comm]
      have hIl' : (interSorted T S).length = 0 := by rwa [interSorted_comm]
      have honly : ∀ I ∈ powerList T,
          sumList (powerList S) (fun J =>
            if hasKAP 5 (unionSorted I J) then
              (-1 : Int) ^ ((T.length - I.length) + (S.length - J.length)) *
              (1 : Int) ^ (T.length + S.length - (interSorted I J).length) *
              (1 + 4 : Int) ^ (interSorted I J).length
            else 0) = if I = T then 1 else 0 := by
        intro I hI
        have hIsub := mem_powerList_iff.mp hI
        by_cases hIT : I = T
        · subst hIT
          have honlyJ : ∀ J ∈ powerList S,
              (if hasKAP 5 (unionSorted I J) then
                (-1 : Int) ^ ((I.length - I.length) + (S.length - J.length)) *
                (1 : Int) ^ (I.length + S.length - (interSorted I J).length) *
                (1 + 4 : Int) ^ (interSorted I J).length
              else 0) = if J = S then 1 else 0 := by
            intro J hJ
            have hJsub := mem_powerList_iff.mp hJ
            by_cases hJS : J = S
            · subst hJS; simp [hkap5', hIl', Int.one_pow]
            · have hJlt : J.length < S.length := by
                have hle := hJsub.length_le
                have hne : J.length ≠ S.length := fun h => hJS (hJsub.eq_of_length h)
                omega
              have hf : hasKAP 5 (unionSorted I J) = false := by
                apply hasKAP_false_of_length_lt (unionSorted_pairwise hTspec.2.1 (hSspec.2.1.sublist hJsub))
                have hs := unionSorted_length_add_interSorted_length I J; omega
              simp [hJS, hf]
          rw [sumList_congr honlyJ, sumList_single_of_nodup (powerList_nodup (pairwise_lt_nodup hSspec.2.1))
            (mem_powerList_iff.mpr (List.Sublist.refl S))]
          simp
        · simp only [hIT, ite_false]
          apply sumList_eq_zero; intro J hJ
          have hIlt : I.length < T.length := by
            have hle := hIsub.length_le
            have hne : I.length ≠ T.length := fun h => hIT (hIsub.eq_of_length h)
            omega
          have hJle := (mem_powerList_iff.mp hJ).length_le
          have hf : hasKAP 5 (unionSorted I J) = false := by
            apply hasKAP_false_of_length_lt
              (unionSorted_pairwise (hTspec.2.1.sublist hIsub) (hSspec.2.1.sublist (mem_powerList_iff.mp hJ)))
            have hs := unionSorted_length_add_interSorted_length I J; omega
          simp [hf]
      rw [sumList_congr honly, sumList_single_of_nodup (powerList_nodup (pairwise_lt_nodup hTspec.2.1))
        (mem_powerList_iff.mpr (List.Sublist.refl T))]
    · -- Case 3: `(3, 3, 1)` — `S ∩ T = [z]`, only 3 terms `(S, T), (S\{z}, T), (S, T\{z})` give `5 - 1 - 1 = 3`!
      right; right; left; refine ⟨hSl, hTl, hIl, hkap5, ?_⟩
      cases hIeq : interSorted S T with
      | nil => rw [hIeq] at hIl; simp at hIl
      | cons z zrest =>
        cases zrest with
        | cons _ _ => rw [hIeq] at hIl; simp at hIl
        | nil =>
          have hz_in : z ∈ interSorted S T := by rw [hIeq]; exact List.mem_cons_self ..
          have hzST := (mem_interSorted_iff hSspec.2.1 hTspec.2.1 z).mp hz_in
          let S' := diffSorted S [z]
          let T' := diffSorted T [z]
          have hS'pw : S'.Pairwise (· < ·) := diffSorted_pairwise hSspec.2.1 (List.pairwise_singleton _ _)
          have hT'pw : T'.Pairwise (· < ·) := diffSorted_pairwise hTspec.2.1 (List.pairwise_singleton _ _)
          have hS'sub : S'.Sublist S := by
            rw [pairwise_sublist_iff_subset hS'pw hSspec.2.1]
            intro x hx; exact ((mem_diffSorted_iff hSspec.2.1 (List.pairwise_singleton _ _) x).mp hx).1
          have hT'sub : T'.Sublist T := by
            rw [pairwise_sublist_iff_subset hT'pw hTspec.2.1]
            intro x hx; exact ((mem_diffSorted_iff hTspec.2.1 (List.pairwise_singleton _ _) x).mp hx).1
          have hS'ne : S' ≠ S := by
            intro h; have hz := h ▸ hzST.1
            have := ((mem_diffSorted_iff hSspec.2.1 (List.pairwise_singleton _ _) z).mp hz).2
            exact this (List.mem_singleton_self z)
          have hT'ne : T' ≠ T := by
            intro h; have hz := h ▸ hzST.2
            have := ((mem_diffSorted_iff hTspec.2.1 (List.pairwise_singleton _ _) z).mp hz).2
            exact this (List.mem_singleton_self z)
          have hS'len : S'.length = 2 := by
            have hdisj : ∀ x, x ∈ [z] → x ∉ S' := by
              intro x hx hx'
              rw [List.mem_singleton] at hx; subst hx
              exact ((mem_diffSorted_iff hSspec.2.1 (List.pairwise_singleton _ _) x).mp hx').2 (List.mem_singleton_self x)
            have hun : unionSorted [z] S' = S := by
              apply eq_of_pairwise_mem_iff (unionSorted_pairwise (List.pairwise_singleton _ _) hS'pw) hSspec.2.1
              intro x; rw [mem_unionSorted_iff, List.mem_singleton, mem_diffSorted_iff hSspec.2.1 (List.pairwise_singleton _ _), List.mem_singleton]
              by_cases hxz : x = z
              · subst hxz; exact ⟨fun _ => hzST.1, fun _ => Or.inl rfl⟩
              · exact ⟨fun h => by rcases h with h1 | h2; exact absurd h1 hxz; exact h2.1, fun hx => Or.inr ⟨hx, hxz⟩⟩
            have hl := unionSorted_length_disjoint (List.pairwise_singleton _ _) hS'pw hdisj
            rw [hun] at hl; simp at hl; omega
          have hT'len : T'.length = 2 := by
            have hdisj : ∀ x, x ∈ [z] → x ∉ T' := by
              intro x hx hx'
              rw [List.mem_singleton] at hx; subst hx
              exact ((mem_diffSorted_iff hTspec.2.1 (List.pairwise_singleton _ _) x).mp hx').2 (List.mem_singleton_self x)
            have hun : unionSorted [z] T' = T := by
              apply eq_of_pairwise_mem_iff (unionSorted_pairwise (List.pairwise_singleton _ _) hT'pw) hTspec.2.1
              intro x; rw [mem_unionSorted_iff, List.mem_singleton, mem_diffSorted_iff hTspec.2.1 (List.pairwise_singleton _ _), List.mem_singleton]
              by_cases hxz : x = z
              · subst hxz; exact ⟨fun _ => hzST.2, fun _ => Or.inl rfl⟩
              · exact ⟨fun h => by rcases h with h1 | h2; exact absurd h1 hxz; exact h2.1, fun hx => Or.inr ⟨hx, hxz⟩⟩
            have hl := unionSorted_length_disjoint (List.pairwise_singleton _ _) hT'pw hdisj
            rw [hun] at hl; simp at hl; omega
          have hST_len5 : (unionSorted S T).length = 5 := by omega
          -- Check exact union & intersection for the 3 surviving pairs `(S, T)`, `(S', T)`, `(S, T')`!
          have hU_S'T : unionSorted S' T = unionSorted S T := by
            apply eq_of_pairwise_mem_iff (unionSorted_pairwise hS'pw hTspec.2.1) (unionSorted_pairwise hSspec.2.1 hTspec.2.1)
            intro x; rw [mem_unionSorted_iff, mem_unionSorted_iff, mem_diffSorted_iff hSspec.2.1 (List.pairwise_singleton _ _), List.mem_singleton]
            by_cases hxz : x = z
            · subst hxz; exact ⟨fun _ => Or.inr hzST.2, fun _ => Or.inr hzST.2⟩
            · exact ⟨fun h => by rcases h with h1 | h2; exact Or.inl h1.1; exact Or.inr h2,
                     fun h => by rcases h with h1 | h2; exact Or.inl ⟨h1, hxz⟩; exact Or.inr h2⟩
          have hU_ST' : unionSorted S T' = unionSorted S T := by
            apply eq_of_pairwise_mem_iff (unionSorted_pairwise hSspec.2.1 hT'pw) (unionSorted_pairwise hSspec.2.1 hTspec.2.1)
            intro x; rw [mem_unionSorted_iff, mem_unionSorted_iff, mem_diffSorted_iff hTspec.2.1 (List.pairwise_singleton _ _), List.mem_singleton]
            by_cases hxz : x = z
            · subst hxz; exact ⟨fun _ => Or.inl hzST.1, fun _ => Or.inl hzST.1⟩
            · exact ⟨fun h => by rcases h with h1 | h2; exact Or.inl h1; exact Or.inr h2.1,
                     fun h => by rcases h with h1 | h2; exact Or.inl h1; exact Or.inr ⟨h2, hxz⟩⟩
          have hI_S'T : (interSorted S' T).length = 0 := by
            have hs := unionSorted_length_add_interSorted_length S' T; rw [hU_S'T] at hs; omega
          have hI_ST' : (interSorted S T').length = 0 := by
            have hs := unionSorted_length_add_interSorted_length S T'; rw [hU_ST'] at hs; omega
          -- For any `I ∈ powerList S, J ∈ powerList T`, `hasKAP 5 (I ∪ J)` iff `(I, J) ∈ {(S, T), (S', T), (S, T')}`!
          have hchar : ∀ I ∈ powerList S, ∀ J ∈ powerList T,
              hasKAP 5 (unionSorted I J) = true →
              (I = S ∧ J = T) ∨ (I = S' ∧ J = T) ∨ (I = S ∧ J = T') := by
            intro I hI J hJ hkapIJ
            have hUeq := hfull5 I hI J hJ hST_len5 hkapIJ
            have hIsub := mem_powerList_iff.mp hI
            have hJsub := mem_powerList_iff.mp hJ
            have hIpw := hSspec.2.1.sublist hIsub
            have hJpw := hTspec.2.1.sublist hJsub
            -- Every element of `S'` must be in `I` (since it's not in `T`!)
            have hS'inI : ∀ x ∈ S', x ∈ I := by
              intro x hx
              have hx' := (mem_diffSorted_iff hSspec.2.1 (List.pairwise_singleton _ _) x).mp hx
              have hxST : x ∈ unionSorted S T := (mem_unionSorted_iff S T x).mpr (Or.inl hx'.1)
              rw [← hUeq, mem_unionSorted_iff] at hxST
              rcases hxST with h1 | h2
              · exact h1
              · exfalso
                have hxin : x ∈ interSorted S T := (mem_interSorted_iff hSspec.2.1 hTspec.2.1 x).mpr ⟨hx'.1, hJsub.subset h2⟩
                rw [hIeq, List.mem_singleton] at hxin
                exact hx'.2 (List.mem_singleton.mpr hxin)
            have hT'inJ : ∀ x ∈ T', x ∈ J := by
              intro x hx
              have hx' := (mem_diffSorted_iff hTspec.2.1 (List.pairwise_singleton _ _) x).mp hx
              have hxST : x ∈ unionSorted S T := (mem_unionSorted_iff S T x).mpr (Or.inr hx'.1)
              rw [← hUeq, mem_unionSorted_iff] at hxST
              rcases hxST with h1 | h2
              · exfalso
                have hxin : x ∈ interSorted S T := (mem_interSorted_iff hSspec.2.1 hTspec.2.1 x).mpr ⟨hIsub.subset h1, hx'.1⟩
                rw [hIeq, List.mem_singleton] at hxin
                exact hx'.2 (List.mem_singleton.mpr hxin)
              · exact h2
            have hzIJ : z ∈ I ∨ z ∈ J := by
              have hzU : z ∈ unionSorted S T := (mem_unionSorted_iff S T z).mpr (Or.inl hzST.1)
              rw [← hUeq, mem_unionSorted_iff] at hzU; exact hzU
            have hIeq_cases : I = S ∨ I = S' := by
              by_cases hzI : z ∈ I
              · left; apply eq_of_pairwise_mem_iff hIpw hSspec.2.1; intro x
                refine ⟨fun hx => hIsub.subset hx, fun hxS => ?_⟩
                by_cases hxz : x = z
                · subst hxz; exact hzI
                · exact hS'inI x ((mem_diffSorted_iff hSspec.2.1 (List.pairwise_singleton _ _) x).mpr ⟨hxS, by simp [hxz]⟩)
              · right; apply eq_of_pairwise_mem_iff hIpw hS'pw; intro x
                rw [mem_diffSorted_iff hSspec.2.1 (List.pairwise_singleton _ _), List.mem_singleton]
                exact ⟨fun hx => ⟨hIsub.subset hx, fun h => hzI (h ▸ hx)⟩, fun hx => hS'inI x ((mem_diffSorted_iff hSspec.2.1 (List.pairwise_singleton _ _) x).mpr ⟨hx.1, by simp [hx.2]⟩)⟩
            have hJeq_cases : J = T ∨ J = T' := by
              by_cases hzJ : z ∈ J
              · left; apply eq_of_pairwise_mem_iff hJpw hTspec.2.1; intro x
                refine ⟨fun hx => hJsub.subset hx, fun hxT => ?_⟩
                by_cases hxz : x = z
                · subst hxz; exact hzJ
                · exact hT'inJ x ((mem_diffSorted_iff hTspec.2.1 (List.pairwise_singleton _ _) x).mpr ⟨hxT, by simp [hxz]⟩)
              · right; apply eq_of_pairwise_mem_iff hJpw hT'pw; intro x
                rw [mem_diffSorted_iff hTspec.2.1 (List.pairwise_singleton _ _), List.mem_singleton]
                exact ⟨fun hx => ⟨hJsub.subset hx, fun h => hzJ (h ▸ hx)⟩, fun hx => hT'inJ x ((mem_diffSorted_iff hTspec.2.1 (List.pairwise_singleton _ _) x).mpr ⟨hx.1, by simp [hx.2]⟩)⟩
            rcases hIeq_cases with rfl | rfl <;> rcases hJeq_cases with rfl | rfl
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
            · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
            · exfalso
              rcases hzIJ with hz1 | hz2
              · exact ((mem_diffSorted_iff hSspec.2.1 (List.pairwise_singleton _ _) z).mp hz1).2 (List.mem_singleton_self z)
              · exact ((mem_diffSorted_iff hTspec.2.1 (List.pairwise_singleton _ _) z).mp hz2).2 (List.mem_singleton_self z)
          -- Evaluate the 3-term sum `5 + (-1) + (-1) = 3`!
          unfold walshPerturbCoeff
          have houter : ∀ I ∈ powerList S,
              sumList (powerList T) (fun J =>
                if hasKAP 5 (unionSorted I J) then
                  (-1 : Int) ^ ((S.length - I.length) + (T.length - J.length)) *
                  (1 : Int) ^ (S.length + T.length - (interSorted I J).length) *
                  (1 + 4 : Int) ^ (interSorted I J).length
                else 0) =
              (if I = S then (4 : Int) else 0) + (if I = S' then (-1 : Int) else 0) := by
            intro I hI
            by_cases hIS : I = S
            · subst hIS
              have hne : I ≠ S' := fun h => hS'ne h.symm
              simp only [ite_true, hne, ite_false, Int.add_zero]
              have hinner : ∀ J ∈ powerList T,
                  (if hasKAP 5 (unionSorted I J) then
                    (-1 : Int) ^ ((I.length - I.length) + (T.length - J.length)) *
                    (1 : Int) ^ (I.length + T.length - (interSorted I J).length) *
                    (1 + 4 : Int) ^ (interSorted I J).length
                  else 0) =
                  (if J = T then (5 : Int) else 0) + (if J = T' then (-1 : Int) else 0) := by
                intro J hJ
                by_cases hJT : J = T
                · subst hJT; have hne' : J ≠ T' := fun h => hT'ne h.symm
                  simp [hkap5, hIl, hne', Int.one_pow]
                · by_cases hJT' : J = T'
                  · subst hJT'
                    have hkap' : hasKAP 5 (unionSorted I T') = true := by rwa [hU_ST']
                    simp [hkap', hI_ST', hTl, hT'len, hJT, Int.one_pow]
                  · have hf : hasKAP 5 (unionSorted I J) = false := by
                      cases h : hasKAP 5 (unionSorted I J)
                      · rfl
                      · exfalso
                        rcases hchar I hI J hJ h with ⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨_, rfl⟩
                        · exact hJT rfl
                        · exact hne h1
                        · exact hJT' rfl
                    simp [hf, hJT, hJT']
              rw [sumList_congr hinner, sumList_add,
                  sumList_single_of_nodup (powerList_nodup (pairwise_lt_nodup hTspec.2.1))
                    (mem_powerList_iff.mpr (List.Sublist.refl T)),
                  sumList_single_of_nodup (powerList_nodup (pairwise_lt_nodup hTspec.2.1))
                    (mem_powerList_iff.mpr hT'sub)]
              rfl
            · by_cases hIS' : I = S'
              · subst hIS'
                simp only [hIS, ite_false, ite_true, Int.zero_add]
                have hinner : ∀ J ∈ powerList T,
                    (if hasKAP 5 (unionSorted S' J) then
                      (-1 : Int) ^ ((S.length - S'.length) + (T.length - J.length)) *
                      (1 : Int) ^ (S.length + T.length - (interSorted S' J).length) *
                      (1 + 4 : Int) ^ (interSorted S' J).length
                    else 0) = if J = T then (-1 : Int) else 0 := by
                  intro J hJ
                  by_cases hJT : J = T
                  · subst hJT
                    have hkap' : hasKAP 5 (unionSorted S' J) = true := by rwa [hU_S'T]
                    simp [hkap', hI_S'T, hSl, hS'len, Int.one_pow]
                  · have hf : hasKAP 5 (unionSorted S' J) = false := by
                      cases h : hasKAP 5 (unionSorted S' J)
                      · rfl
                      · exfalso
                        rcases hchar S' hI J hJ h with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
                        · exact hIS h1
                        · exact hJT h2
                        · exact hIS h1
                    simp [hf, hJT]
                rw [sumList_congr hinner, sumList_single_of_nodup (powerList_nodup (pairwise_lt_nodup hTspec.2.1))
                  (mem_powerList_iff.mpr (List.Sublist.refl T))]
              · simp only [hIS, hIS', ite_false, Int.add_zero]
                apply sumList_eq_zero; intro J hJ
                have hf : hasKAP 5 (unionSorted I J) = false := by
                  cases h : hasKAP 5 (unionSorted I J)
                  · rfl
                  · exfalso
                    rcases hchar I hI J hJ h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
                    · exact hIS h1
                    · exact hIS' h1
                    · exact hIS h1
                simp [hf]
          rw [sumList_congr houter, sumList_add,
              sumList_single_of_nodup (powerList_nodup (pairwise_lt_nodup hSspec.2.1))
                (mem_powerList_iff.mpr (List.Sublist.refl S)),
              sumList_single_of_nodup (powerList_nodup (pairwise_lt_nodup hSspec.2.1))
                (mem_powerList_iff.mpr hS'sub)]
          rfl
    · -- Case 4: `(3, 3, 0)` — disjoint 6-set `U = S ∪ T`: no isolated element → MUST be a 6-AP → `C = -1`!
      right; right; right; left
      have hUpw := unionSorted_pairwise hSspec.2.1 hTspec.2.1
      have hUlen6 : (unionSorted S T).length = 6 := by omega
      have hdisj : ∀ x, x ∈ S → x ∉ T := by
        intro x hxS hxT
        have hmem := (mem_interSorted_iff hSspec.2.1 hTspec.2.1 x).mpr ⟨hxS, hxT⟩
        have hnil : interSorted S T = [] := List.eq_nil_of_length_eq_zero hIl
        rw [hnil] at hmem; cases hmem
      -- Every element `w ∈ S ∪ T` must lie in a 5-AP inside `S ∪ T` (by `walshPerturbCoeff_eq_zero_of_isolated_right`!).
      have hcover : ∀ w ∈ unionSorted S T, ∃ a d : Nat, 0 < d ∧
          (∀ t < 5, a + t * d ∈ unionSorted S T) ∧ ∃ t < 5, a + t * d = w := by
        intro w hw
        let U := unionSorted S T
        let okPair (a b : Nat) : Bool :=
          (a < b) && hasAPFrom 5 a (b - a) U && (List.range 5).any (fun t => a + t * (b - a) == w)
        by_cases hany : U.any (fun a => U.any (fun b => okPair a b)) = true
        · rw [List.any_eq_true] at hany; rcases hany with ⟨a, _, hb⟩
          rw [List.any_eq_true] at hb; rcases hb with ⟨b, _, hok⟩
          simp only [okPair, Bool.and_eq_true, decide_eq_true_eq] at hok
          rcases hok with ⟨⟨hab, hap⟩, ht⟩
          rw [List.any_eq_true] at ht; rcases ht with ⟨t0, ht0, heq0⟩
          rw [List.mem_range] at ht0; rw [beq_iff_eq] at heq0
          refine ⟨a, b - a, by omega, ?_, t0, ht0, heq0⟩
          intro t ht'; unfold hasAPFrom at hap; rw [List.all_eq_true] at hap
          exact List.contains_iff_mem.mp (hap t (List.mem_range.mpr ht'))
        · exfalso
          have hiso : ∀ a d : Nat, 0 < d → (∀ t < 5, a + t * d ∈ U) → ∀ t < 5, a + t * d ≠ w := by
            intro a d hd hap t0 ht0 heq0
            apply hany; rw [List.any_eq_true]
            refine ⟨a, by have := hap 0 (by omega); simp at this; exact this, ?_⟩
            rw [List.any_eq_true]
            refine ⟨a + d, by have := hap 1 (by omega); simp at this; exact this, ?_⟩
            simp only [okPair, Bool.and_eq_true, decide_eq_true_eq]
            have hsub : a + d - a = d := by omega
            refine ⟨⟨by omega, ?_⟩, ?_⟩
            · rw [hsub]; unfold hasAPFrom; rw [List.all_eq_true]
              intro t ht; rw [List.mem_range] at ht
              exact List.contains_iff_mem.mpr (hap t ht)
            · rw [hsub, List.any_eq_true]
              exact ⟨t0, List.mem_range.mpr ht0, beq_iff_eq.mpr heq0⟩
          rw [mem_unionSorted_iff] at hw
          rcases hw with hwS | hwT
          · have hw_notT : w ∉ T := hdisj w hwS
            have hsym := walshPerturbCoeff_symm 5 1 4 S T
            have hz := walshPerturbCoeff_eq_zero_of_isolated_right (by omega) 1 4 hTspec.2.1 hSspec.2.1 hwS hw_notT
              (fun a d hd hap => hiso a d hd (fun t ht => by
                have h := hap t ht; rwa [unionSorted_comm T S] at h))
            rw [hsym] at hzero; exact hzero hz
          · have hw_notS : w ∉ S := fun h => hdisj w h hwT
            exact hzero (walshPerturbCoeff_eq_zero_of_isolated_right (by omega) 1 4 hSspec.2.1 hTspec.2.1 hwT hw_notS hiso)
      have hkap6 : hasKAP 6 (unionSorted S T) = true :=
        hasKAP6_of_six_set_no_isolated_5AP hUpw hUlen6 hcover
      refine ⟨hSl, hTl, hIl, hkap6, ?_⟩
      -- Now `U = S ∪ T = [a, a+d, a+2d, a+3d, a+4d, a+5d]` is a 6-AP!
      -- The ONLY subsets `W ⊆ U` with `hasKAP 5 W = true` are: `U`, `U \ {a}`, `U \ {a + 5d}`!
      -- Since `S` and `T` are disjoint, every `W ⊆ U` corresponds UNIQUELY to `(I, J) = (W ∩ S, W ∩ T)`,
      -- with `interSorted I J = []` and `(|S|-|I|)+(|T|-|J|) = 6 - |W|`!
      -- Thus `walshPerturbCoeff 5 1 4 S T = (-1)^0 + (-1)^1 + (-1)^1 = 1 - 1 - 1 = -1`!
      rcases hasKAP_exists_ap hkap6 with ⟨a, d, hd, hap6⟩
      have hP6sub : (apListGen 6 a d).Sublist (unionSorted S T) := by
        rw [pairwise_sublist_iff_subset (apListGen_pairwise hd) hUpw]
        intro z hz; rcases (mem_apListGen_iff 6 a d z).mp hz with ⟨t, ht, rfl⟩; exact hap6 t ht
      have hUeq6 : unionSorted S T = [a, a + d, a + 2 * d, a + 3 * d, a + 4 * d, a + 5 * d] := by
        have h1 := hP6sub.eq_of_length (by rw [apListGen_length, hUlen6])
        rw [← h1]; simp [apListGen, List.range_succ]
      let W0 := [a + d, a + 2 * d, a + 3 * d, a + 4 * d, a + 5 * d]
      let W5 := [a, a + d, a + 2 * d, a + 3 * d, a + 4 * d]
      -- Show `∀ W ⊆ U, hasKAP 5 W = true ↔ W = U ∨ W = W0 ∨ W = W5`
      have hW_iff : ∀ {W : List Nat}, W.Sublist (unionSorted S T) →
          (hasKAP 5 W = true ↔ W = unionSorted S T ∨ W = W0 ∨ W = W5) := by
        intro W hWsub
        have hWpw := hUpw.sublist hWsub
        constructor
        · intro hkapW
          rcases hasKAP_exists_ap hkapW with ⟨a', d', hd', hap'⟩
          have hP5sub : (apListGen 5 a' d').Sublist W := by
            rw [pairwise_sublist_iff_subset (apListGen_pairwise hd') hWpw]
            intro z hz; rcases (mem_apListGen_iff 5 a' d' z).mp hz with ⟨t, ht, rfl⟩; exact hap' t ht
          have hWge5 : 5 ≤ W.length := by have := hP5sub.length_le; rw [apListGen_length] at this; exact this
          have hWle6 : W.length ≤ 6 := by have := hWsub.length_le; omega
          by_cases hW6 : W.length = 6
          · left; exact hWsub.eq_of_length (by omega)
          · have hW5 : W.length = 5 := by omega
            have hWeq5 : W = apListGen 5 a' d' := (hP5sub.eq_of_length (by rw [apListGen_length, hW5])).symm
            -- `W` is a length-5 sublist of `[a, a+d, a+2d, a+3d, a+4d, a+5d]` AND an AP of length 5!
            rw [hUeq6] at hWsub
            have hdrop : ∀ {α : Type} {A : List α} {b0 b1 b2 b3 b4 b5 : α},
                A.Sublist [b0, b1, b2, b3, b4, b5] → A.length = 5 →
                A = [b1, b2, b3, b4, b5] ∨ A = [b0, b2, b3, b4, b5] ∨
                A = [b0, b1, b3, b4, b5] ∨ A = [b0, b1, b2, b4, b5] ∨
                A = [b0, b1, b2, b3, b5] ∨ A = [b0, b1, b2, b3, b4] := by
              intro α A b0 b1 b2 b3 b4 b5 hs hl
              cases hs with
              | cons _ hs1 => left; exact hs1.eq_of_length (by simpa using hl)
              | cons_cons _ hs1 =>
                cases hs1 with
                | cons _ hs2 => right; left; congr 1; exact hs2.eq_of_length (by simp at hl; omega)
                | cons_cons _ hs2 =>
                  cases hs2 with
                  | cons _ hs3 => right; right; left; congr 1; congr 1; exact hs3.eq_of_length (by simp at hl; omega)
                  | cons_cons _ hs3 =>
                    cases hs3 with
                    | cons _ hs4 =>
                      right; right; right; left; congr 1; congr 1; congr 1
                      exact hs4.eq_of_length (by simp at hl; omega)
                    | cons_cons _ hs4 =>
                      cases hs4 with
                      | cons _ hs5 =>
                        right; right; right; right; left; congr 1; congr 1; congr 1; congr 1
                        exact hs5.eq_of_length (by simp at hl; omega)
                      | cons_cons _ hs5 =>
                        cases hs5 with
                        | cons _ hs6 =>
                          right; right; right; right; right; congr 1; congr 1; congr 1; congr 1; congr 1
                          cases hs6; rfl
                        | cons_cons _ hs6 => cases hs6; simp at hl
            have haps : ∀ y0 y1 y2 y3 y4 : Nat,
                apListGen 5 a' d' = [y0, y1, y2, y3, y4] →
                y1 - y0 = d' ∧ y2 - y1 = d' ∧ y3 - y2 = d' ∧ y4 - y3 = d' := by
              intro y0 y1 y2 y3 y4 h
              have hlist : apListGen 5 a' d' = [a', a' + d', a' + 2 * d', a' + 3 * d', a' + 4 * d'] := by
                simp [apListGen, List.range_succ]
              rw [hlist] at h
              injection h with h0 h1; injection h1 with h2 h3; injection h3 with h4 h5
              injection h5 with h6 h7; injection h7 with h8 _; omega
            rcases hdrop hWsub hW5 with h | h | h | h | h | h
            · right; left; exact h
            · exfalso; have := haps _ _ _ _ _ (hWeq5.symm.trans h); omega
            · exfalso; have := haps _ _ _ _ _ (hWeq5.symm.trans h); omega
            · exfalso; have := haps _ _ _ _ _ (hWeq5.symm.trans h); omega
            · exfalso; have := haps _ _ _ _ _ (hWeq5.symm.trans h); omega
            · right; right; exact h
        · rintro (rfl | rfl | rfl)
          · exact hkap5
          · apply hasKAP_of_exists_ap (a := a + d) (by omega) hd
            intro t ht
            have ht5 : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
            rcases ht5 with rfl | rfl | rfl | rfl | rfl
            · simp [W0]
            · simp only [W0, Nat.one_mul, List.mem_cons]; right; left; omega
            · simp only [W0, List.mem_cons]; right; right; left; omega
            · simp only [W0, List.mem_cons]; right; right; right; left; omega
            · simp only [W0, List.mem_cons, List.not_mem_nil, or_false]; right; right; right; right; omega
          · apply hasKAP_of_exists_ap (a := a) (by omega) hd
            intro t ht
            have ht5 : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
            rcases ht5 with rfl | rfl | rfl | rfl | rfl <;> simp [W5]
      -- Since `S ∩ T = ∅`, each `I ∈ powerList S, J ∈ powerList T` satisfies `I ∩ J = ∅` and
      -- `(I, J) ↦ unionSorted I J` is a bijection onto `powerList (unionSorted S T)`!
      have hIJ_disj : ∀ I ∈ powerList S, ∀ J ∈ powerList T, (interSorted I J).length = 0 := by
        intro I hI J hJ
        have hle := interSorted_length_le_of_sublist hSspec.2.1 hTspec.2.1
          (mem_powerList_iff.mp hI) (mem_powerList_iff.mp hJ)
        omega
      -- Evaluate `walshPerturbCoeff 5 1 4 S T` by turning the double sum into a single sum over `powerList (unionSorted S T)`!
      let U := unionSorted S T
      have hterm_U : ∀ I ∈ powerList S, ∀ J ∈ powerList T,
          (if hasKAP 5 (unionSorted I J) then
            (-1 : Int) ^ ((S.length - I.length) + (T.length - J.length)) *
            (1 : Int) ^ (S.length + T.length - (interSorted I J).length) *
            (1 + 4 : Int) ^ (interSorted I J).length
          else 0) =
          (if hasKAP 5 (unionSorted I J) then (-1 : Int) ^ (6 - (unionSorted I J).length) else 0) := by
        intro I hI J hJ
        have hi0 := hIJ_disj I hI J hJ
        have hsumIJ := unionSorted_length_add_interSorted_length I J
        have hIle := (mem_powerList_iff.mp hI).length_le
        have hJle := (mem_powerList_iff.mp hJ).length_le
        have hexp : (S.length - I.length) + (T.length - J.length) = 6 - (unionSorted I J).length := by omega
        by_cases hkap : hasKAP 5 (unionSorted I J) = true
        · simp [hkap, hi0, hexp, Int.one_pow]
        · simp [hkap]
      unfold walshPerturbCoeff
      have hrew1 : sumList (powerList S) (fun I => sumList (powerList T) (fun J =>
          if hasKAP 5 (unionSorted I J) then
            (-1 : Int) ^ ((S.length - I.length) + (T.length - J.length)) *
            (1 : Int) ^ (S.length + T.length - (interSorted I J).length) *
            (1 + 4 : Int) ^ (interSorted I J).length
          else 0)) =
          sumList ((powerList S).flatMap (fun I => (powerList T).map (fun J => unionSorted I J)))
            (fun W => if hasKAP 5 W then (-1 : Int) ^ (6 - W.length) else 0) := by
        rw [sumList_flatMap]
        apply sumList_congr; intro I hI
        rw [sumList_map]
        exact sumList_congr (hterm_U I hI)
      rw [hrew1]
      -- Prove the `flatMap` list is `Nodup` and has the exact same elements as `powerList U`!
      have hrecover : ∀ I ∈ powerList S, ∀ J ∈ powerList T,
          interSorted (unionSorted I J) S = I ∧ interSorted (unionSorted I J) T = J := by
        intro I hI J hJ
        have hIsub := mem_powerList_iff.mp hI
        have hJsub := mem_powerList_iff.mp hJ
        have hIpw := hSspec.2.1.sublist hIsub
        have hJpw := hTspec.2.1.sublist hJsub
        have hIJpw := unionSorted_pairwise hIpw hJpw
        constructor
        · apply eq_of_pairwise_mem_iff (interSorted_pairwise hIJpw hSspec.2.1) hIpw
          intro x; rw [mem_interSorted_iff hIJpw hSspec.2.1, mem_unionSorted_iff]
          constructor
          · rintro ⟨hxI | hxJ, hxS⟩
            · exact hxI
            · exact absurd (hJsub.subset hxJ) (hdisj x hxS)
          · intro hxI; exact ⟨Or.inl hxI, hIsub.subset hxI⟩
        · apply eq_of_pairwise_mem_iff (interSorted_pairwise hIJpw hTspec.2.1) hJpw
          intro x; rw [mem_interSorted_iff hIJpw hTspec.2.1, mem_unionSorted_iff]
          constructor
          · rintro ⟨hxI | hxJ, hxT⟩
            · exact absurd hxT (hdisj x (hIsub.subset hxI))
            · exact hxJ
          · intro hxJ; exact ⟨Or.inr hxJ, hJsub.subset hxJ⟩
      let Lflat := (powerList S).flatMap (fun I => (powerList T).map (fun J => unionSorted I J))
      have hLnod : Lflat.Nodup := by
        have hPnodS : (powerList S).Nodup := powerList_nodup (pairwise_lt_nodup hSspec.2.1)
        have hPnodT : (powerList T).Nodup := powerList_nodup (pairwise_lt_nodup hTspec.2.1)
        -- Prove Nodup of `L1.flatMap (fun I => L2.map (unionSorted I))` via `hrecover`!
        have haux : ∀ (L1 : List (List Nat)), L1.Nodup → (∀ I ∈ L1, I ∈ powerList S) →
            (L1.flatMap (fun I => (powerList T).map (fun J => unionSorted I J))).Nodup := by
          intro L1 h1nod h1sub
          induction L1 with
          | nil => exact List.nodup_nil
          | cons I Is ih =>
            rw [List.nodup_cons] at h1nod
            rw [List.flatMap_cons, List.nodup_append]
            refine ⟨?_, ih h1nod.2 (fun x hx => h1sub x (List.mem_cons_of_mem I hx)), ?_⟩
            · -- `(powerList T).map (unionSorted I)` is Nodup
              have hIin := h1sub I (List.mem_cons_self ..)
              have hmap : ∀ (L2 : List (List Nat)), L2.Nodup → (∀ J ∈ L2, J ∈ powerList T) →
                  (L2.map (fun J => unionSorted I J)).Nodup := by
                intro L2 h2n h2s
                induction L2 with
                | nil => exact List.nodup_nil
                | cons J Js ih2 =>
                  rw [List.nodup_cons] at h2n
                  simp only [List.map_cons, List.nodup_cons, List.mem_map]
                  refine ⟨?_, ih2 h2n.2 (fun x hx => h2s x (List.mem_cons_of_mem J hx))⟩
                  rintro ⟨J', hJ', heq⟩
                  have h1 := (hrecover I hIin J (h2s J (List.mem_cons_self ..))).2
                  have h2 := (hrecover I hIin J' (h2s J' (List.mem_cons_of_mem J hJ'))).2
                  rw [heq, h1] at h2; subst h2; exact h2n.1 hJ'
              exact hmap (powerList T) hPnodT (fun _ hx => hx)
            · intro W1 hW1 W2 hW2 heq
              rw [List.mem_map] at hW1; rcases hW1 with ⟨J, hJ, rfl⟩
              rw [List.mem_flatMap] at hW2; rcases hW2 with ⟨I', hI', hW2'⟩
              rw [List.mem_map] at hW2'; rcases hW2' with ⟨J', hJ', rfl⟩
              have h1 := (hrecover I (h1sub I (List.mem_cons_self ..)) J hJ).1
              have h2 := (hrecover I' (h1sub I' (List.mem_cons_of_mem I hI')) J' hJ').1
              rw [← heq, h1] at h2; subst h2; exact h1nod.1 hI'
        exact haux (powerList S) hPnodS (fun _ hx => hx)
      have hiffU : ∀ W, W ∈ Lflat ↔ W ∈ powerList U := by
        intro W
        simp only [Lflat, List.mem_flatMap, List.mem_map, mem_powerList_iff]
        constructor
        · rintro ⟨I, hIsub, J, hJsub, rfl⟩
          rw [pairwise_sublist_iff_subset
            (unionSorted_pairwise (hSspec.2.1.sublist hIsub) (hTspec.2.1.sublist hJsub)) hUpw]
          intro x hx; rw [mem_unionSorted_iff] at hx ⊢
          rcases hx with hxI | hxJ
          · exact Or.inl (hIsub.subset hxI)
          · exact Or.inr (hJsub.subset hxJ)
        · intro hWsub
          have hWpw := hUpw.sublist hWsub
          let I := interSorted W S
          let J := interSorted W T
          have hIpw : I.Pairwise (· < ·) := interSorted_pairwise hWpw hSspec.2.1
          have hJpw : J.Pairwise (· < ·) := interSorted_pairwise hWpw hTspec.2.1
          have hIsub : I.Sublist S := (pairwise_sublist_iff_subset hIpw hSspec.2.1).mpr
            (fun x hx => ((mem_interSorted_iff hWpw hSspec.2.1 x).mp hx).2)
          have hJsub : J.Sublist T := (pairwise_sublist_iff_subset hJpw hTspec.2.1).mpr
            (fun x hx => ((mem_interSorted_iff hWpw hTspec.2.1 x).mp hx).2)
          refine ⟨I, hIsub, J, hJsub, ?_⟩
          apply eq_of_pairwise_mem_iff (unionSorted_pairwise hIpw hJpw) hWpw
          intro x; rw [mem_unionSorted_iff, mem_interSorted_iff hWpw hSspec.2.1, mem_interSorted_iff hWpw hTspec.2.1]
          constructor
          · rintro (⟨hxW, _⟩ | ⟨hxW, _⟩) <;> exact hxW
          · intro hxW
            have hxU := hWsub.subset hxW
            rw [mem_unionSorted_iff] at hxU
            rcases hxU with hxS | hxT
            · exact Or.inl ⟨hxW, hxS⟩
            · exact Or.inr ⟨hxW, hxT⟩
      rw [sumList_eq_of_nodup_mem_iff hLnod (powerList_nodup (pairwise_lt_nodup hUpw)) hiffU]
      -- Now evaluate `sumList (powerList U) (fun W => if hasKAP 5 W then (-1)^(6 - |W|) else 0)` = `1 + (-1) + (-1) = -1`!
      have hW0sub : W0.Sublist U := by
        change W0.Sublist (unionSorted S T); rw [hUeq6]
        exact List.Sublist.cons a (List.Sublist.refl W0)
      have hW5sub : W5.Sublist U := by
        change W5.Sublist (unionSorted S T); rw [hUeq6]
        exact List.Sublist.cons_cons a (List.Sublist.cons_cons (a + d) (List.Sublist.cons_cons (a + 2 * d)
          (List.Sublist.cons_cons (a + 3 * d) (List.Sublist.cons_cons (a + 4 * d) (List.Sublist.cons (a + 5 * d) List.Sublist.slnil)))))
      have hne_U_W0 : U ≠ W0 := by
        intro h; have hl := congrArg List.length h
        change (unionSorted S T).length = W0.length at hl
        rw [hUlen6] at hl; simp [W0] at hl
      have hne_U_W5 : U ≠ W5 := by
        intro h; have hl := congrArg List.length h
        change (unionSorted S T).length = W5.length at hl
        rw [hUlen6] at hl; simp [W5] at hl
      have hne_W0_W5 : W0 ≠ W5 := by
        intro h; injection h with h0 _; omega
      have hsplit3 : ∀ W ∈ powerList U,
          (if hasKAP 5 W then (-1 : Int) ^ (6 - W.length) else 0) =
          (if W = U then (1 : Int) else 0) +
          (if W = W0 then (-1 : Int) else 0) +
          (if W = W5 then (-1 : Int) else 0) := by
        intro W hW
        have hWsub := mem_powerList_iff.mp hW
        by_cases h1 : W = U
        · subst h1
          have hkapU : hasKAP 5 U = true := hkap5
          have hlenU : U.length = 6 := hUlen6
          simp [hkapU, hlenU, hne_U_W0, hne_U_W5]
        · by_cases h2 : W = W0
          · subst h2
            have hkapW0 : hasKAP 5 W0 = true := (hW_iff hWsub).mpr (Or.inr (Or.inl rfl))
            simp [hkapW0, h1, hne_W0_W5, W0]
          · by_cases h3 : W = W5
            · subst h3
              have hkapW5 : hasKAP 5 W5 = true := (hW_iff hWsub).mpr (Or.inr (Or.inr rfl))
              have hne' : W5 ≠ W0 := fun h => hne_W0_W5 h.symm
              simp [hkapW5, h1, hne', W5]
            · have hf : hasKAP 5 W = false := by
                cases h : hasKAP 5 W
                · rfl
                · exfalso
                  rcases (hW_iff hWsub).mp h with rfl | rfl | rfl
                  · exact h1 rfl
                  · exact h2 rfl
                  · exact h3 rfl
              simp [hf, h1, h2, h3]
      rw [sumList_congr hsplit3, sumList_add, sumList_add,
          sumList_single_of_nodup (powerList_nodup (pairwise_lt_nodup hUpw)) (mem_powerList_iff.mpr (List.Sublist.refl U)),
          sumList_single_of_nodup (powerList_nodup (pairwise_lt_nodup hUpw)) (mem_powerList_iff.mpr hW0sub),
          sumList_single_of_nodup (powerList_nodup (pairwise_lt_nodup hUpw)) (mem_powerList_iff.mpr hW5sub)]
      rfl

/-- **MAIN THEOREM 3 (SHARP ODD DEGREE-6 SoS BARRIER ON `H_5(N)`):**
    For EVERY `N : Nat`, `L_3(H_5(N)) ≥ L_3^+(H_5(N)) ≥ (1 / 5) * N`!
    Proof: Exact `p = 1, q = 4 = 2^2` Walsh diagonalization (`u_S = 2^|S| * vHat S`, diagonal `u_S^2`)
    with integer Gershgorin row sums scaled by `64`:
    - Level `|S| = 2`: `2 * 10 = 20 ≤ 64` (margin `+44`)
    - Level `|S| = 3`: `2 * 4 + 3 * 12 + 1 * 6 = 50 ≤ 64` (margin `+14`). -/
theorem lasserre3_H5_one_fifth_all_N (N : Nat) :
    FeasibleLasserrePos 3 5 N (5 ^ 6) (muTrunc 3 5 1 4) ∧
    (5 : Int) * sumObjLasserre N (muTrunc 3 5 1 4) = (N : Int) * ((5 ^ 6 : Nat) : Int) := by
  have hmu_nn : ∀ U, 0 ≤ muTrunc 3 5 1 4 U := by
    intro U; unfold muTrunc muBern
    split
    · exact Int.le_refl 0
    · exact Int.mul_nonneg (int_pow_nonneg (by omega) _) (int_pow_nonneg (by omega) _)
  have hnorm : muTrunc 3 5 1 4 [] = ((5 ^ 6 : Nat) : Int) := by
    have hno : hasKAP 5 [] = false := hasKAP_false_of_length_lt List.Pairwise.nil (by simp)
    unfold muTrunc muBern; simp [hno]
  have hobj : (5 : Int) * sumObjLasserre N (muTrunc 3 5 1 4) = (N : Int) * ((5 ^ 6 : Nat) : Int) := by
    unfold sumObjLasserre
    have h1 : ∀ i ∈ List.range N, muTrunc 3 5 1 4 [i] = (5 : Int) ^ 5 := by
      intro i _
      have hno : hasKAP 5 [i] = false := hasKAP_false_of_length_lt (List.pairwise_singleton _ _) (by simp)
      unfold muTrunc muBern; simp [hno]
    rw [sumList_congr h1, sumList_const, List.length_range]
    have hpow : (5 : Int) * (5 : Int) ^ 5 = ((5 ^ 6 : Nat) : Int) := by decide
    calc
      (5 : Int) * ((N : Int) * (5 : Int) ^ 5) = (N : Int) * ((5 : Int) * (5 : Int) ^ 5) := by ac_rfl
      _ = (N : Int) * ((5 ^ 6 : Nat) : Int) := by rw [hpow]
  refine ⟨⟨⟨by omega, hnorm, ?_, ?_⟩, hmu_nn⟩, hobj⟩
  · intro U _ _ _ hkap; unfold muTrunc; simp [hkap]
  · intro v
    -- Decompose `quadLasserre(muTrunc) = ∑_S 4^|S| (vHat S)^2 - ∑_{S, T} C(S, T) vHat S vHat T`.
    have hdecomp : quadLasserre 3 N (muTrunc 3 5 1 4) v =
        quadLasserre 3 N (muBern 3 1 4) v - quadLasserre 3 N (deltaTrunc 3 5 1 4) v := by
      unfold quadLasserre; rw [← sumList_sub]; apply sumList_congr; intro I _
      rw [← sumList_sub]; apply sumList_congr; intro J _
      unfold muTrunc muBern deltaTrunc
      by_cases hkap : hasKAP 5 (unionSorted I J) = true <;> simp [hkap]
    rw [hdecomp, bern_walsh_diag, walsh_perturbation_identity]
    -- Set `u S = 2^|S| * vHat S`, so `(1 * 4)^|S| * (vHat S)^2 = (u S)^2`!
    let w (S : List Nat) : Int := vHat 3 N 1 4 v S
    let u (S : List Nat) : Int := (2 : Int) ^ S.length * w S
    let C (S T : List Nat) : Int := walshPerturbCoeff 5 1 4 S T
    have hdiag_u : sumList (subsetsLe N 3) (fun S => (1 * 4 : Int) ^ S.length * (w S * w S)) =
        sumList (subsetsLe N 3) (fun S => u S * u S) := by
      apply sumList_congr; intro S _
      simp only [u]
      have h4 : (1 * 4 : Int) ^ S.length = (2 : Int) ^ S.length * (2 : Int) ^ S.length := by
        rw [Int.one_mul, show (4 : Int) = 2 * 2 from rfl, Int.mul_pow]
      rw [h4]; ac_rfl
    rw [hdiag_u]
    -- Define the exact integer scaled edge weight `wt S T ∈ {0, 1, 2, 3}` (at scale `64`)!
    let wt (S T : List Nat) : Int :=
      if S.length = 2 ∧ T.length = 3 ∧ hasKAP 5 (unionSorted S T) = true then 2
      else if S.length = 3 ∧ T.length = 2 ∧ hasKAP 5 (unionSorted S T) = true then 2
      else if S.length = 3 ∧ T.length = 3 ∧ (interSorted S T).length = 1 ∧ hasKAP 5 (unionSorted S T) = true then 3
      else if S.length = 3 ∧ T.length = 3 ∧ (interSorted S T).length = 0 ∧ hasKAP 6 (unionSorted S T) = true then 1
      else 0
    have hwt_symm : ∀ S T, wt S T = wt T S := by
      intro S T
      simp only [wt, unionSorted_comm S T, interSorted_comm S T]
      rcases (show S.length = 2 ∨ S.length = 3 ∨ (S.length ≠ 2 ∧ S.length ≠ 3) by omega) with hS | hS | ⟨hS1, hS2⟩
      · rcases (show T.length = 2 ∨ T.length = 3 ∨ (T.length ≠ 2 ∧ T.length ≠ 3) by omega) with hT | hT | ⟨_, hT2⟩
        · simp [hS, hT]
        · simp [hS, hT]
        · simp [hS, hT2]
      · rcases (show T.length = 2 ∨ T.length = 3 ∨ (T.length ≠ 2 ∧ T.length ≠ 3) by omega) with hT | hT | ⟨hT1, hT2⟩
        · simp [hS, hT]
        · simp [hS, hT]
        · simp [hS, hT1, hT2]
      · simp [hS1, hS2]
    -- Pointwise AM-GM: `128 * C(S, T) * w S * w T ≤ wt S T * (u S^2 + u T^2)`!
    have hpoint : ∀ S ∈ subsetsLe N 3, ∀ T ∈ subsetsLe N 3,
        (128 : Int) * (C S T * w S * w T) ≤ wt S T * (u S * u S + u T * u T) := by
      intro S hS T hT
      have hsq_pos : ∀ a b : Int, 2 * (a * b) ≤ a * a + b * b ∧ -2 * (a * b) ≤ a * a + b * b := by
        intro a b
        have h1 : 0 ≤ (a - b) * (a - b) := sq_nonneg _
        have h2 : 0 ≤ (a + b) * (a + b) := sq_nonneg _
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub] at h1
        rw [Int.add_mul, Int.mul_add, Int.mul_add] at h2
        have hc : a * b = b * a := Int.mul_comm _ _
        omega
      rcases walshPerturbCoeff_5_1_4_cases hS hT with
        ⟨hSl, hTl, hkap, hC⟩ | ⟨hSl, hTl, hkap, hC⟩ | ⟨hSl, hTl, hIl, hkap, hC⟩ |
        ⟨hSl, hTl, hIl, hkap6, hC⟩ | hC
      · -- `(2, 3)`: `u S = 4 w S`, `u T = 8 w T`, `128 w S w T = 4 u S u T ≤ 2 (u S^2 + u T^2)`.
        have hwt2 : wt S T = 2 := by simp [wt, hSl, hTl, hkap]
        simp only [C]; rw [hC, hwt2]; simp only [u, hSl, hTl]
        have := (hsq_pos ((2 : Int) ^ 2 * w S) ((2 : Int) ^ 3 * w T)).1
        have h128 : (128 : Int) * (1 * w S * w T) = 2 * (2 * ((2 : Int) ^ 2 * w S * ((2 : Int) ^ 3 * w T))) := by
          have hpow : (2 : Int) ^ 2 = 4 := rfl
          have hpow3 : (2 : Int) ^ 3 = 8 := rfl
          rw [hpow, hpow3]
          calc (128 : Int) * (1 * w S * w T) = (4 * 32) * (w S * w T) := by rw [Int.one_mul]; ac_rfl
            _ = 2 * (2 * (4 * w S * (8 * w T))) := by ac_rfl
        omega
      · -- `(3, 2)`: symmetric!
        have hwt2 : wt S T = 2 := by simp [wt, hSl, hTl, hkap]
        simp only [C]; rw [hC, hwt2]; simp only [u, hSl, hTl]
        have := (hsq_pos ((2 : Int) ^ 3 * w S) ((2 : Int) ^ 2 * w T)).1
        have h128 : (128 : Int) * (1 * w S * w T) = 2 * (2 * ((2 : Int) ^ 3 * w S * ((2 : Int) ^ 2 * w T))) := by
          have hpow : (2 : Int) ^ 2 = 4 := rfl
          have hpow3 : (2 : Int) ^ 3 = 8 := rfl
          rw [hpow, hpow3]
          calc (128 : Int) * (1 * w S * w T) = (4 * 32) * (w S * w T) := by rw [Int.one_mul]; ac_rfl
            _ = 2 * (2 * (8 * w S * (4 * w T))) := by ac_rfl
        omega
      · -- `(3, 3, overlap 1)`: `C = 3`, `u S = 8 w S`, `u T = 8 w T`, `128 * 3 w S w T = 6 u S u T ≤ 3 (u S^2 + u T^2)`.
        have hwt3 : wt S T = 3 := by simp [wt, hSl, hTl, hIl, hkap]
        simp only [C]; rw [hC, hwt3]; simp only [u, hSl, hTl]
        have := (hsq_pos ((2 : Int) ^ 3 * w S) ((2 : Int) ^ 3 * w T)).1
        have h384 : (128 : Int) * (3 * w S * w T) = 3 * (2 * ((2 : Int) ^ 3 * w S * ((2 : Int) ^ 3 * w T))) := by
          have hpow3 : (2 : Int) ^ 3 = 8 := rfl
          rw [hpow3]
          calc (128 : Int) * (3 * w S * w T) = (6 * 64) * (w S * w T) := by ac_rfl
            _ = 3 * (2 * (8 * w S * (8 * w T))) := by ac_rfl
        omega
      · -- `(3, 3, overlap 0, 6-AP)`: `C = -1`, `128 * (-1) w S w T = -2 u S u T ≤ 1 (u S^2 + u T^2)`.
        have hwt1 : wt S T = 1 := by
          have hnil := List.eq_nil_of_length_eq_zero hIl
          simp [wt, hSl, hTl, hnil, hkap6]
        simp only [C]; rw [hC, hwt1]; simp only [u, hSl, hTl]
        have := (hsq_pos ((2 : Int) ^ 3 * w S) ((2 : Int) ^ 3 * w T)).2
        have hm128 : (128 : Int) * (-1 * w S * w T) = -2 * ((2 : Int) ^ 3 * w S * ((2 : Int) ^ 3 * w T)) := by
          have hpow3 : (2 : Int) ^ 3 = 8 := rfl
          rw [hpow3]
          calc (128 : Int) * (-1 * w S * w T) = (-2 * 64) * (w S * w T) := by ac_rfl
            _ = -2 * (8 * w S * (8 * w T)) := by ac_rfl
        omega
      · -- `C = 0`: `wt S T ≥ 0` and `u S^2 + u T^2 ≥ 0`!
        simp only [C]; rw [hC]; simp only [Int.zero_mul, Int.mul_zero]
        have hwt_nn : 0 ≤ wt S T := by
          unfold wt
          repeat (split; try omega)
          omega
        have hsq_nn : 0 ≤ u S * u S + u T * u T := by
          have := sq_nonneg (u S); have := sq_nonneg (u T); omega
        exact Int.mul_nonneg hwt_nn hsq_nn
    -- Row-sum bound: `∀ S ∈ subsetsLe N 3, sumList (subsetsLe N 3) (wt S) ≤ 64`!
    have hrow_le : ∀ S ∈ subsetsLe N 3, sumList (subsetsLe N 3) (fun T => wt S T) ≤ 64 := by
      intro S hS
      have hSspec := mem_subsetsLe_iff.mp hS
      -- Decompose `subsetsLe N 3 = subsetsOfSize N 0 ++ ... ++ subsetsOfSize N 3`.
      unfold subsetsLe
      rw [show List.range (3 + 1) = [0, 1, 2, 3] from rfl]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, sumList_append]
      have hz0 : sumList (subsetsOfSize N 0) (fun T => wt S T) = 0 := by
        apply sumList_eq_zero; intro T hT
        have hTl := mem_subsetsOfSize_length hT; simp [wt, hTl]
      have hz1 : sumList (subsetsOfSize N 1) (fun T => wt S T) = 0 := by
        apply sumList_eq_zero; intro T hT
        have hTl := mem_subsetsOfSize_length hT; simp [wt, hTl]
      rw [hz0, hz1, Int.zero_add, Int.zero_add]
      have hSlen : S.length = 0 ∨ S.length = 1 ∨ S.length = 2 ∨ S.length = 3 := by omega
      rcases hSlen with h0 | h1 | h2 | h3
      · have a2 : sumList (subsetsOfSize N 2) (fun T => wt S T) = 0 :=
          sumList_eq_zero (fun T _ => by simp [wt, h0])
        have a3 : sumList (subsetsOfSize N 3) (fun T => wt S T) = 0 :=
          sumList_eq_zero (fun T _ => by simp [wt, h0])
        omega
      · have a2 : sumList (subsetsOfSize N 2) (fun T => wt S T) = 0 :=
          sumList_eq_zero (fun T _ => by simp [wt, h1])
        have a3 : sumList (subsetsOfSize N 3) (fun T => wt S T) = 0 :=
          sumList_eq_zero (fun T _ => by simp [wt, h1])
        omega
      · -- `|S| = 2`: `wt = 0` on `|T| = 2`, and `≤ 2 * 10 = 20 ≤ 64` on `|T| = 3`!
        have a2 : sumList (subsetsOfSize N 2) (fun T => wt S T) = 0 :=
          sumList_eq_zero (fun T hT => by have hTl := mem_subsetsOfSize_length hT; simp [wt, h2, hTl])
        have hS2 : S ∈ subsetsOfSize N 2 := mem_subsetsOfSize_of_spec h2 hSspec.2.1 hSspec.2.2
        have a3_eq : sumList (subsetsOfSize N 3) (fun T => wt S T) =
            2 * (((subsetsOfSize N 3).filter (fun T => hasKAP 5 (unionSorted S T))).length : Int) := by
          have hcongr : ∀ T ∈ subsetsOfSize N 3,
              wt S T = if hasKAP 5 (unionSorted S T) then (2 : Int) else 0 := by
            intro T hT
            have hTl := mem_subsetsOfSize_length hT
            by_cases hkap : hasKAP 5 (unionSorted S T) = true <;> simp [wt, h2, hTl, hkap]
          rw [sumList_congr hcongr, ← sumList_filter_indicator, sumList_const, Int.mul_comm]
        have hcnt := five_ap_count_2_3 hS2
        omega
      · -- `|S| = 3`: `2 * 4 + 3 * 12 + 1 * 6 = 50 ≤ 64`!
        have hS3 : S ∈ subsetsOfSize N 3 := mem_subsetsOfSize_of_spec h3 hSspec.2.1 hSspec.2.2
        have a2_eq : sumList (subsetsOfSize N 2) (fun T => wt S T) =
            2 * (((subsetsOfSize N 2).filter (fun T => hasKAP 5 (unionSorted S T))).length : Int) := by
          have hcongr : ∀ T ∈ subsetsOfSize N 2,
              wt S T = if hasKAP 5 (unionSorted S T) then (2 : Int) else 0 := by
            intro T hT
            have hTl := mem_subsetsOfSize_length hT
            by_cases hkap : hasKAP 5 (unionSorted S T) = true <;> simp [wt, h3, hTl, hkap]
          rw [sumList_congr hcongr, ← sumList_filter_indicator, sumList_const, Int.mul_comm]
        have a3_le : sumList (subsetsOfSize N 3) (fun T => wt S T) ≤
            3 * (((subsetsOfSize N 3).filter (fun T =>
              decide ((interSorted S T).length = 1) && hasKAP 5 (unionSorted S T))).length : Int) +
            1 * (((subsetsOfSize N 3).filter (fun T => hasKAP 6 (unionSorted S T))).length : Int) := by
          have hle_pt : ∀ T ∈ subsetsOfSize N 3,
              wt S T ≤
                (if decide ((interSorted S T).length = 1) && hasKAP 5 (unionSorted S T) then (3 : Int) else 0) +
                (if hasKAP 6 (unionSorted S T) then (1 : Int) else 0) := by
            intro T hT
            have hTl := mem_subsetsOfSize_length hT
            by_cases h1 : (interSorted S T).length = 1 ∧ hasKAP 5 (unionSorted S T) = true
            · simp [wt, h3, hTl, h1.1, h1.2]
              split <;> omega
            · by_cases h0 : (interSorted S T).length = 0 ∧ hasKAP 6 (unionSorted S T) = true
              · have hwt1 : wt S T = 1 := by
                  have hnil := List.eq_nil_of_length_eq_zero h0.1
                  simp [wt, h3, hTl, hnil, h0.2]
                rw [hwt1]; simp [h0.1, h0.2]
              · have hwt0 : wt S T = 0 := by
                  dsimp only [wt]
                  split
                  · next h => omega
                  · split
                    · next h => omega
                    · split
                      · next h => exact absurd h.2.2 h1
                      · split
                        · next h => exact absurd h.2.2 h0
                        · rfl
                rw [hwt0]
                have hnn1 : (0 : Int) ≤ if decide ((interSorted S T).length = 1) && hasKAP 5 (unionSorted S T) then 3 else 0 := by
                  split <;> omega
                have hnn2 : (0 : Int) ≤ if hasKAP 6 (unionSorted S T) then 1 else 0 := by
                  split <;> omega
                omega
          have hsum := sumList_le hle_pt
          rw [sumList_add, ← sumList_filter_indicator, sumList_const,
              ← sumList_filter_indicator, sumList_const, Int.mul_comm _ (3 : Int), Int.mul_comm _ (1 : Int)] at hsum
          exact hsum
        have hc32 := five_ap_count_3_2 hS3
        have hc331 := five_ap_count_3_3_overlap1 hS3
        have hc330 := six_ap_comp_count_le_six hS3
        omega
    -- Sum `hpoint` over all `S, T ∈ subsetsLe N 3`, split `wt S T * (u S^2 + u T^2)`, cancel `128`!
    have hsum_pt :
        (128 : Int) * sumList (subsetsLe N 3) (fun S =>
          sumList (subsetsLe N 3) (fun T => C S T * w S * w T)) ≤
        sumList (subsetsLe N 3) (fun S =>
          sumList (subsetsLe N 3) (fun T => wt S T * (u S * u S + u T * u T))) := by
      rw [← sumList_mul_left]
      apply sumList_le; intro S hS
      rw [← sumList_mul_left]
      apply sumList_le; intro T hT
      exact hpoint S hS T hT
    have hsplit :
        sumList (subsetsLe N 3) (fun S =>
          sumList (subsetsLe N 3) (fun T => wt S T * (u S * u S + u T * u T))) =
        2 * sumList (subsetsLe N 3) (fun S =>
          (sumList (subsetsLe N 3) (fun T => wt S T)) * (u S * u S)) := by
      have h1 : ∀ S ∈ subsetsLe N 3,
          sumList (subsetsLe N 3) (fun T => wt S T * (u S * u S + u T * u T)) =
          sumList (subsetsLe N 3) (fun T => wt S T * (u S * u S)) +
          sumList (subsetsLe N 3) (fun T => wt S T * (u T * u T)) := by
        intro S _; rw [← sumList_add]; apply sumList_congr; intro T _; rw [Int.mul_add]
      rw [sumList_congr h1, sumList_add]
      have hsym : sumList (subsetsLe N 3) (fun S =>
            sumList (subsetsLe N 3) (fun T => wt S T * (u T * u T))) =
          sumList (subsetsLe N 3) (fun S =>
            sumList (subsetsLe N 3) (fun T => wt S T * (u S * u S))) := by
        rw [sumList_swap]
        apply sumList_congr; intro T _
        apply sumList_congr; intro S _
        rw [hwt_symm S T]
      rw [hsym]
      have hfac : sumList (subsetsLe N 3) (fun S =>
            sumList (subsetsLe N 3) (fun T => wt S T * (u S * u S))) =
          sumList (subsetsLe N 3) (fun S =>
            (sumList (subsetsLe N 3) (fun T => wt S T)) * (u S * u S)) := by
        apply sumList_congr; intro S _; rw [sumList_mul_right]
      rw [hfac]; omega
    have hbound : sumList (subsetsLe N 3) (fun S =>
          (sumList (subsetsLe N 3) (fun T => wt S T)) * (u S * u S)) ≤
        64 * sumList (subsetsLe N 3) (fun S => u S * u S) := by
      rw [← sumList_mul_left]
      apply sumList_le; intro S hS
      exact Int.mul_le_mul_of_nonneg_right (hrow_le S hS) (sq_nonneg _)
    change 0 ≤ sumList (subsetsLe N 3) (fun S => u S * u S) -
        sumList (subsetsLe N 3) (fun S => sumList (subsetsLe N 3) (fun T => C S T * w S * w T))
    omega

/-! ## Section 7. Non-Vacuity & Finite Witness Checks -/

/-- Non-vacuity check: `k = 4, r = 2, N = 4` has `L_2^+(H_4(4)) ≥ 8/7` (`sumObj = 8/7 * D`,
    strictly positive, while `[0, 1, 2]` is a valid 4-AP-free set of size 3). -/
theorem nonvacuity_k4_N4 :
    FeasibleLasserrePos 2 4 4 (7 ^ 4) (muTrunc 2 4 2 5) ∧
    (7 : Int) * sumObjLasserre 4 (muTrunc 2 4 2 5) = 8 * ((7 ^ 4 : Nat) : Int) ∧
    FeasibleLasserrePos 2 4 4 1 (indicatorMoment [0, 1, 2]) := by
  have h1 := lasserre_even_half_degree_all_r_N 2 4 2 5 (by omega) (by omega) (by decide)
  have h2 : FeasibleLasserrePos 2 4 4 1 (indicatorMoment [0, 1, 2]) :=
    integral_feasible 2 4 4 [0, 1, 2] (by decide)
  exact ⟨h1.1, by simpa using h1.2, h2⟩

/-- Non-vacuity check: `k = 5, r = 3, N = 5` has `L_3^+(H_5(5)) ≥ 1` (`1/5 * 5 = 1`). -/
theorem nonvacuity_k5_N5 :
    FeasibleLasserrePos 3 5 5 (5 ^ 6) (muTrunc 3 5 1 4) ∧
    (5 : Int) * sumObjLasserre 5 (muTrunc 3 5 1 4) = 5 * ((5 ^ 6 : Nat) : Int) :=
  lasserre3_H5_one_fifth_all_N 5

/-- Non-vacuity check: `k = 6, r = 3, N = 31` has `L_3^+(H_6(31)) ≥ 11`. -/
theorem nonvacuity_k6_N31 :
    FeasibleLasserrePos 3 6 31 (31 ^ 6) (muTrunc 3 6 11 20) ∧
    (31 : Int) * sumObjLasserre 31 (muTrunc 3 6 11 20) = 11 * 31 * ((31 ^ 6 : Nat) : Int) :=
  lasserre3_H6_eleven_thirtyfirsts_all_N 31

end LasserreUniversalBarrier

/-!
# First Unconditional All-`N` Order-3 Lasserre (Degree-6 SoS) Barrier on `H_3(N)`:
# `L_3(H_3(N)) ≥ L_3^+(H_3(N)) ≥ Ω(N^{2/3})` for EVERY `N : Nat`

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard axioms
(`[propext, Classical.choice, Quot.sound]`), Lean 4.35.0.

## Proof Architecture (Imports `LasserreUniversalBarrier` & `LasserreKMinus2Barrier`)
1. **3-AP Row Reduction:** Since every 3-AP row `P ∈ B_3(N)` of `M_3(muTrunc 3 3 1 q)` is identically
   zero (`hasKAP 3 P → hasKAP 3 (P ∪ J) → μ(P ∪ J) = 0`), replacing `v` by
   `v'(I) = if hasKAP 3 I then 0 else v I` leaves `quadLasserre 3 N (muTrunc 3 3 1 q) v` unchanged.
   By `vHat_top_level`, `vHat 3 N 1 q v' P = v' P = 0` for every 3-AP `P`!
   Thus EVERY diagonal entry on active indices remains `q^|S|` (never dropping to `3 q^2`).
2. **Complete 11-Block Decomposition of Active Pairs `(S, T)`:**
   Every active pair `(S, T)` (`hasKAP 3 S = false`, `hasKAP 3 T = false`, `walshPerturbCoeff 3 1 q S T ≠ 0`)
   satisfies `c < |S| ≤ 3`, `c < |T| ≤ 3`, `|S| + |T| - c ≥ 3` (`c = |S ∩ T|`), yielding exactly
   11 `(s, u, c)` blocks governed by 3 universal degree-counting lemmas via `walshPerturbCoeff_eq_zero_of_isolated_right`:
   - `|T \ S| = 1`: `deg_out(S) ≤ 216` (`O(1)` — covers `(2,2,1), (3,3,2), (2,1,0), (3,2,1)`).
   - `|T \ S| = 2, |S \ T| = 1`: `deg_out(S) ≤ 108 * N` (`O(N)` — covers `(1,2,0), (2,3,1)`).
   - `|T \ S| = 2, |S \ T| ≥ 2`: `deg_out(S) ≤ 12960` (`O(1)` via 2×2 3-AP system `pairClose` — covers `(2,2,0), (3,3,1), (3,2,0)`).
   - `|T \ S| = 3`: `deg_out(S) ≤ 3924 * N` (`O(N)` — covers `(2,3,0), (3,3,0)`).
3. **Asymmetric Weighted Integer AM-GM Across All 11 Blocks (`two_mul_le_weighted_sq`):**
   Setting `q = 1300000 * t` for ANY `t ≥ 1` with `N ≤ t^3`, EVERY one of the 11 blocks satisfies
     `11^2 * 512^2 * D_out * D_in ≤ q^(s + u - 2c)`,
   proving `FeasibleLasserrePos 3 3 N ((1 + 1300000 * t)^6) (muTrunc 3 3 1 (1300000 * t))` with objective
     `L_3(H_3(N)) ≥ L_3^+(H_3(N)) ≥ N / (1 + 1300000 * t)`!
4. **Canonical `N^{2/3}` Formulation (`lasserre3_H3_omega_N_two_thirds`):**
   With explicit constructive `ceilCubeRoot N` (`1 ≤ ceilCubeRoot N`, `N ≤ (ceilCubeRoot N)^3`,
   and `(ceilCubeRoot N - 1)^3 < N` for `N ≥ 1`), this gives the first unconditional all-`N`
   Order-3 Lasserre / Degree-6 SoS barrier on `H_3(N)`: `L_3^+(H_3(N)) ≥ Ω(N^{2/3})` for ALL `N`!
-/


namespace Lasserre3BarrierH3

open LasserreUniversalBarrier

/-! ## Section 1. 3-AP Closure Operators (`ap3Step`, `pairClose`) & Exact Linear Algebra -/

/-- All points completing some ordered pair `(a < b)` in `A` to a 3-AP. -/
def ap3Step (A : List Nat) : List Nat :=
  A.flatMap (fun a =>
    A.flatMap (fun b =>
      if a < b then
        [2 * b - a, (a + b) / 2] ++ (if b ≤ 2 * a then [2 * a - b] else [])
      else []))

theorem ap3Step_length_le (A : List Nat) : (ap3Step A).length ≤ 3 * A.length * A.length := by
  unfold ap3Step
  have h1 : (A.flatMap (fun a =>
      A.flatMap (fun b =>
        if a < b then [2 * b - a, (a + b) / 2] ++ (if b ≤ 2 * a then [2 * a - b] else [])
        else []))).length ≤ A.length * (A.length * 3) := by
    apply flatMap_length_le; intro a _
    apply flatMap_length_le; intro b _
    split
    · split <;> simp
    · simp
  have hassoc : A.length * (A.length * 3) = 3 * A.length * A.length := by ac_rfl
  rwa [hassoc] at h1

/-- If `a, b ∈ A`, `a ≠ b`, and `{a, b, y}` is a 3-AP (`x + z = 2 * m` for a permutation),
    then `y ∈ ap3Step A`! -/
theorem mem_ap3Step_of_ap3 {A : List Nat} {a b y : Nat}
    (ha : a ∈ A) (hb : b ∈ A) (hab_ne : a ≠ b)
    (hap : a + b = 2 * y ∨ a + y = 2 * b ∨ b + y = 2 * a) :
    y ∈ ap3Step A := by
  have hordered : ∀ u v : Nat, u ∈ A → v ∈ A → u < v →
      (u + v = 2 * y ∨ u + y = 2 * v ∨ v + y = 2 * u) → y ∈ ap3Step A := by
    intro u v hu hv huv h
    unfold ap3Step
    rw [List.mem_flatMap]; refine ⟨u, hu, ?_⟩
    rw [List.mem_flatMap]; refine ⟨v, hv, ?_⟩
    simp only [huv, ite_true, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rcases h with h1 | h2 | h3
    · left; right; omega
    · left; left; omega
    · right
      have hle : v ≤ 2 * u := by omega
      simp only [hle, ite_true, List.mem_singleton]; omega
  rcases (show a < b ∨ b < a by omega) with hlt | hgt
  · exact hordered a b ha hb hlt hap
  · exact hordered b a hb ha hgt (by
      rcases hap with h | h | h
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr (by omega))
      · exact Or.inr (Or.inl (by omega)))

/-- Characterization: if `hasKAP 3 U = true` and `y ∈ U` belongs to a 3-AP inside `U`,
    then there exist distinct `p, q ∈ U` with `p ≠ y, q ≠ y` forming a 3-AP with `y`. -/
theorem ap3_triple_of_mem {a d t0 : Nat} (_hd : 0 < d) (ht0 : t0 < 3) :
    ∃ t1 t2 : Nat, t1 < 3 ∧ t2 < 3 ∧ t1 ≠ t0 ∧ t2 ≠ t0 ∧ t1 ≠ t2 ∧
      ((a + t1 * d) + (a + t2 * d) = 2 * (a + t0 * d) ∨
       (a + t1 * d) + (a + t0 * d) = 2 * (a + t2 * d) ∨
       (a + t2 * d) + (a + t0 * d) = 2 * (a + t1 * d)) := by
  have h : t0 = 0 ∨ t0 = 1 ∨ t0 = 2 := by omega
  rcases h with rfl | rfl | rfl
  · exact ⟨1, 2, by omega, by omega, by omega, by omega, by omega, Or.inr (Or.inr (by omega))⟩
  · exact ⟨0, 2, by omega, by omega, by omega, by omega, by omega, Or.inl (by omega)⟩
  · exact ⟨0, 1, by omega, by omega, by omega, by omega, by omega, Or.inr (Or.inl (by omega))⟩

/-- All points solving the 2×2 system `{x1, y1, y2}` and `{x2, y1, y2}` both being 3-APs (`x1 ≠ x2`). -/
def pairClose (A : List Nat) : List Nat :=
  A.flatMap (fun x1 =>
    A.flatMap (fun x2 =>
      [(2 * x1 + x2) / 3, (4 * x1 - x2) / 3]))

theorem pairClose_length_le (A : List Nat) : (pairClose A).length ≤ 2 * A.length * A.length := by
  unfold pairClose
  have h1 : (A.flatMap (fun x1 => A.flatMap (fun x2 => [(2 * x1 + x2) / 3, (4 * x1 - x2) / 3]))).length ≤
      A.length * (A.length * 2) := by
    apply flatMap_length_le; intro _ _
    apply flatMap_length_le; intro _ _
    simp
  have hassoc : A.length * (A.length * 2) = 2 * A.length * A.length := by ac_rfl
  rwa [hassoc] at h1

/-- Exact 2×2 linear algebra lemma: if `x1, x2 ∈ A`, `x1 ≠ x2`, and BOTH `{x1, y1, y2}` and
    `{x2, y1, y2}` satisfy a 3-AP equation, then `y1 ∈ pairClose A ∧ y2 ∈ pairClose A`! -/
theorem mem_pairClose_of_two_ap3 {A : List Nat} {x1 x2 y1 y2 : Nat}
    (hx1 : x1 ∈ A) (hx2 : x2 ∈ A) (hne : x1 ≠ x2)
    (h1 : y1 + y2 = 2 * x1 ∨ x1 + y2 = 2 * y1 ∨ x1 + y1 = 2 * y2)
    (h2 : y1 + y2 = 2 * x2 ∨ x2 + y2 = 2 * y1 ∨ x2 + y1 = 2 * y2) :
    y1 ∈ pairClose A ∧ y2 ∈ pairClose A := by
  have hmem : ∀ u v z : Nat, u ∈ A → v ∈ A →
      (z = (2 * u + v) / 3 ∨ z = (4 * u - v) / 3) → z ∈ pairClose A := by
    intro u v z hu hv hz
    unfold pairClose
    rw [List.mem_flatMap]; refine ⟨u, hu, ?_⟩
    rw [List.mem_flatMap]; refine ⟨v, hv, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact hz
  rcases h1 with e1 | e1 | e1 <;> rcases h2 with e2 | e2 | e2
  · omega
  · exact ⟨hmem x1 x2 y1 hx1 hx2 (Or.inl (by omega)), hmem x1 x2 y2 hx1 hx2 (Or.inr (by omega))⟩
  · exact ⟨hmem x1 x2 y1 hx1 hx2 (Or.inr (by omega)), hmem x1 x2 y2 hx1 hx2 (Or.inl (by omega))⟩
  · exact ⟨hmem x2 x1 y1 hx2 hx1 (Or.inl (by omega)), hmem x2 x1 y2 hx2 hx1 (Or.inr (by omega))⟩
  · omega
  · exact ⟨hmem x1 x2 y1 hx1 hx2 (Or.inl (by omega)), hmem x2 x1 y2 hx2 hx1 (Or.inl (by omega))⟩
  · exact ⟨hmem x2 x1 y1 hx2 hx1 (Or.inr (by omega)), hmem x2 x1 y2 hx2 hx1 (Or.inl (by omega))⟩
  · exact ⟨hmem x2 x1 y1 hx2 hx1 (Or.inl (by omega)), hmem x1 x2 y2 hx1 hx2 (Or.inl (by omega))⟩
  · omega

/-- Helper: given `S, T` strictly sorted with `walshPerturbCoeff 3 1 q S T ≠ 0` and `y ∈ T`, `y ∉ S`,
    constructively extract a 3-AP `(a, d)` inside `unionSorted S T` containing `y`! -/
theorem exists_ap3_in_union_of_ne_zero {q : Int} {S T : List Nat}
    (hSpw : S.Pairwise (· < ·)) (hTpw : T.Pairwise (· < ·))
    (hne : walshPerturbCoeff 3 1 q S T ≠ 0)
    {y : Nat} (hyT : y ∈ T) (hyS : y ∉ S) :
    ∃ p r : Nat, p ∈ unionSorted S T ∧ r ∈ unionSorted S T ∧ p ≠ y ∧ r ≠ y ∧ p ≠ r ∧
      (p + r = 2 * y ∨ p + y = 2 * r ∨ r + y = 2 * p) := by
  let U := unionSorted S T
  let okPair (a b : Nat) : Bool :=
    (a < b) && hasAPFrom 3 a (b - a) U && (List.range 3).any (fun t => a + t * (b - a) == y)
  by_cases hany : U.any (fun a => U.any (fun b => okPair a b)) = true
  · rw [List.any_eq_true] at hany; rcases hany with ⟨a, _, hb⟩
    rw [List.any_eq_true] at hb; rcases hb with ⟨b, _, hok⟩
    simp only [okPair, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨hab, hap⟩, ht⟩
    rw [List.any_eq_true] at ht; rcases ht with ⟨t0, ht0, heq0⟩
    rw [List.mem_range] at ht0; rw [beq_iff_eq] at heq0
    have hd : 0 < b - a := by omega
    rcases ap3_triple_of_mem (a := a) (d := b - a) hd ht0 with ⟨t1, t2, ht1, ht2, h10, h20, h12, heq⟩
    have hmem : ∀ t < 3, a + t * (b - a) ∈ U := by
      intro t ht'; unfold hasAPFrom at hap; rw [List.all_eq_true] at hap
      exact List.contains_iff_mem.mp (hap t (List.mem_range.mpr ht'))
    refine ⟨a + t1 * (b - a), a + t2 * (b - a), hmem t1 ht1, hmem t2 ht2, ?_, ?_, ?_, ?_⟩
    · intro h; rw [← heq0] at h
      have : t1 * (b - a) = t0 * (b - a) := by omega
      exact h10 (Nat.eq_of_mul_eq_mul_right hd this)
    · intro h; rw [← heq0] at h
      have : t2 * (b - a) = t0 * (b - a) := by omega
      exact h20 (Nat.eq_of_mul_eq_mul_right hd this)
    · intro h
      have : t1 * (b - a) = t2 * (b - a) := by omega
      exact h12 (Nat.eq_of_mul_eq_mul_right hd this)
    · rwa [heq0] at heq
  · exfalso
    have hiso : ∀ a d : Nat, 0 < d → (∀ t < 3, a + t * d ∈ U) → ∀ t < 3, a + t * d ≠ y := by
      intro a d hd hap t0 ht0 heq0
      apply hany; rw [List.any_eq_true]
      refine ⟨a, by have := hap 0 (by omega); simp at this; exact this, ?_⟩
      rw [List.any_eq_true]
      refine ⟨a + d, by have := hap 1 (by omega); simp at this; exact this, ?_⟩
      simp only [okPair, Bool.and_eq_true, decide_eq_true_eq]
      have hsub : a + d - a = d := by omega
      refine ⟨⟨by omega, ?_⟩, ?_⟩
      · rw [hsub]; unfold hasAPFrom; rw [List.all_eq_true]
        intro t ht; rw [List.mem_range] at ht
        exact List.contains_iff_mem.mpr (hap t ht)
      · rw [hsub, List.any_eq_true]
        exact ⟨t0, List.mem_range.mpr ht0, beq_iff_eq.mpr heq0⟩
    exact hne (walshPerturbCoeff_eq_zero_of_isolated_right (by omega) 1 q hSpw hTpw hyT hyS hiso)

/-- Helper: if `hasKAP 3 A = false`, NO three distinct elements `p, q, r ∈ A` can form a 3-AP! -/
theorem not_ap3_of_hasKAP_false {A : List Nat} (hfree : hasKAP 3 A = false)
    {p q r : Nat} (hp : p ∈ A) (hq : q ∈ A) (hr : r ∈ A)
    (_hpq : p ≠ q) (_hpr : p ≠ r) (_hqr : q ≠ r)
    (hap : p + q = 2 * r ∨ p + r = 2 * q ∨ q + r = 2 * p) : False := by
  have hord : ∀ x y z : Nat, x ∈ A → y ∈ A → z ∈ A → x < y → x + z = 2 * y → False := by
    intro x y z hx hy hz hxy heq
    have hd : 0 < y - x := by omega
    have hkap : hasKAP 3 A = true := by
      apply hasKAP_of_exists_ap (a := x) (d := y - x) (by omega) hd
      intro t ht
      have ht3 : t = 0 ∨ t = 1 ∨ t = 2 := by omega
      rcases ht3 with rfl | rfl | rfl
      · simpa using hx
      · have : x + 1 * (y - x) = y := by omega
        rwa [this]
      · have : x + 2 * (y - x) = z := by omega
        rwa [this]
    rw [hkap] at hfree; cases hfree
  rcases hap with h1 | h2 | h3
  · rcases (show p < r ∨ r < p by omega) with hlt | hgt
    · exact hord p r q hp hr hq hlt h1
    · exact hord q r p hq hr hp (by omega) (by omega)
  · rcases (show p < q ∨ q < p by omega) with hlt | hgt
    · exact hord p q r hp hq hr hlt h2
    · exact hord r q p hr hq hp (by omega) (by omega)
  · rcases (show q < p ∨ p < q by omega) with hlt | hgt
    · exact hord q p r hq hp hr hlt h3
    · exact hord r p q hr hp hq (by omega) (by omega)

/-- Helper: `unionSorted (interSorted S T) (diffSorted T S) = T`. -/
theorem unionSorted_inter_diff {S T : List Nat}
    (hSpw : S.Pairwise (· < ·)) (hTpw : T.Pairwise (· < ·)) :
    unionSorted (interSorted S T) (diffSorted T S) = T := by
  apply eq_of_pairwise_mem_iff
    (unionSorted_pairwise (interSorted_pairwise hSpw hTpw) (diffSorted_pairwise hTpw hSpw)) hTpw
  intro x
  rw [mem_unionSorted_iff, mem_interSorted_iff hSpw hTpw, mem_diffSorted_iff hTpw hSpw]
  by_cases hxS : x ∈ S
  · exact ⟨fun h => by rcases h with h1 | h2; exact h1.2; exact h2.1, fun hxT => Or.inl ⟨hxS, hxT⟩⟩
  · exact ⟨fun h => by rcases h with h1 | h2; exact h1.2; exact h2.1, fun hxT => Or.inr ⟨hxT, hxS⟩⟩

theorem diffSorted_length_eq {S T : List Nat}
    (hSpw : S.Pairwise (· < ·)) (hTpw : T.Pairwise (· < ·)) :
    (diffSorted T S).length + (interSorted S T).length = T.length := by
  have hdisj : ∀ x, x ∈ interSorted S T → x ∉ diffSorted T S := by
    intro x h1 h2
    exact ((mem_diffSorted_iff hTpw hSpw x).mp h2).2 ((mem_interSorted_iff hSpw hTpw x).mp h1).1
  have hl := unionSorted_length_disjoint (interSorted_pairwise hSpw hTpw) (diffSorted_pairwise hTpw hSpw) hdisj
  rw [unionSorted_inter_diff hSpw hTpw] at hl
  omega

theorem interSorted_sublist_left {S T : List Nat}
    (hSpw : S.Pairwise (· < ·)) (hTpw : T.Pairwise (· < ·)) :
    (interSorted S T).Sublist S := by
  rw [pairwise_sublist_iff_subset (interSorted_pairwise hSpw hTpw) hSpw]
  intro x hx; exact ((mem_interSorted_iff hSpw hTpw x).mp hx).1

/-! ## Section 2. The Four Universal Degree-Counting Lemmas (`D_b1`, `D_b2_lin`, `D_b2_const`, `D_b3_lin`) -/

/-- Candidate list for `|T \ S| = 1`: length `≤ 216` (for `|S| ≤ 3`). -/
def candB1 (S : List Nat) : List (List Nat) :=
  (powerList S).flatMap (fun K => (ap3Step S).map (fun y => unionSorted K [y]))

theorem candB1_length_le {S : List Nat} (hSlen : S.length ≤ 3) : (candB1 S).length ≤ 216 := by
  unfold candB1
  have h1 : ((powerList S).flatMap (fun K => (ap3Step S).map (fun y => unionSorted K [y]))).length ≤
      (powerList S).length * (3 * S.length * S.length) := by
    apply flatMap_length_le; intro _ _
    rw [List.length_map]; exact ap3Step_length_le S
  rw [powerList_length] at h1
  have h2S : 2 ^ S.length ≤ 8 := by
    have : S.length = 0 ∨ S.length = 1 ∨ S.length = 2 ∨ S.length = 3 := by omega
    rcases this with h | h | h | h <;> rw [h] <;> decide
  have hsq : 3 * S.length * S.length ≤ 27 := by
    have : S.length = 0 ∨ S.length = 1 ∨ S.length = 2 ∨ S.length = 3 := by omega
    rcases this with h | h | h | h <;> rw [h] <;> decide
  have hmul : 2 ^ S.length * (3 * S.length * S.length) ≤ 8 * 27 := Nat.mul_le_mul h2S hsq
  omega

/-- **DEGREE LEMMA 1 (`|T \ S| = 1`):** `T ∈ candB1 S`, so count `≤ 216`! -/
theorem mem_candB1_of_diff1 {q : Int} {S T : List Nat}
    (hSpw : S.Pairwise (· < ·)) (hTpw : T.Pairwise (· < ·))
    (hne : walshPerturbCoeff 3 1 q S T ≠ 0)
    (hdiff1 : (diffSorted T S).length = 1) :
    T ∈ candB1 S := by
  cases hd : diffSorted T S with
  | nil => rw [hd] at hdiff1; simp at hdiff1
  | cons y rest =>
    cases rest with
    | cons _ _ => rw [hd] at hdiff1; simp at hdiff1
    | nil =>
      have hy_diff : y ∈ diffSorted T S := by rw [hd]; exact List.mem_cons_self ..
      have hyTS := (mem_diffSorted_iff hTpw hSpw y).mp hy_diff
      rcases exists_ap3_in_union_of_ne_zero hSpw hTpw hne hyTS.1 hyTS.2 with
        ⟨p, r, hpU, hrU, hpy, hry, hpr, hap⟩
      -- Every element of `unionSorted S T` other than `y` lies in `S`!
      have hmemS : ∀ z ∈ unionSorted S T, z ≠ y → z ∈ S := by
        intro z hz hzy
        rw [mem_unionSorted_iff] at hz
        rcases hz with hzS | hzT
        · exact hzS
        · by_cases h : z ∈ S
          · exact h
          · have hzd : z ∈ diffSorted T S := (mem_diffSorted_iff hTpw hSpw z).mpr ⟨hzT, h⟩
            rw [hd, List.mem_singleton] at hzd; exact absurd hzd hzy
      have hpS : p ∈ S := hmemS p hpU hpy
      have hrS : r ∈ S := hmemS r hrU hry
      have hy_ap : y ∈ ap3Step S := mem_ap3Step_of_ap3 hpS hrS hpr hap
      unfold candB1
      rw [List.mem_flatMap]; refine ⟨interSorted S T, mem_powerList_iff.mpr (interSorted_sublist_left hSpw hTpw), ?_⟩
      rw [List.mem_map]; refine ⟨y, hy_ap, ?_⟩
      have hun := unionSorted_inter_diff hSpw hTpw
      rwa [hd] at hun

/-- Candidate list for `|T \ S| = 2, |S| ≤ 2`: length `≤ 108 * N`. -/
def candB2Lin (N : Nat) (S : List Nat) : List (List Nat) :=
  (powerList S).flatMap (fun K =>
    (List.range N).flatMap (fun y1 =>
      (ap3Step (y1 :: S)).map (fun y2 => unionSorted K (unionSorted [y1] [y2]))))

theorem candB2Lin_length_le (N : Nat) {S : List Nat} (hSlen : S.length ≤ 2) :
    (candB2Lin N S).length ≤ 108 * N := by
  unfold candB2Lin
  have h1 : ((powerList S).flatMap (fun K =>
      (List.range N).flatMap (fun y1 =>
        (ap3Step (y1 :: S)).map (fun y2 => unionSorted K (unionSorted [y1] [y2]))))).length ≤
      (powerList S).length * (N * 27) := by
    apply flatMap_length_le; intro K _
    have h2 : ((List.range N).flatMap (fun y1 =>
        (ap3Step (y1 :: S)).map (fun y2 => unionSorted K (unionSorted [y1] [y2])))).length ≤
        (List.range N).length * 27 := by
      apply flatMap_length_le; intro y1 _
      rw [List.length_map]
      have hap := ap3Step_length_le (y1 :: S)
      simp only [List.length_cons] at hap
      have hsq : 3 * (S.length + 1) * (S.length + 1) ≤ 27 := by
        have : S.length = 0 ∨ S.length = 1 ∨ S.length = 2 := by omega
        rcases this with h | h | h <;> rw [h] <;> decide
      omega
    simpa [List.length_range] using h2
  rw [powerList_length] at h1
  have h2S : 2 ^ S.length ≤ 4 := by
    have : S.length = 0 ∨ S.length = 1 ∨ S.length = 2 := by omega
    rcases this with h | h | h <;> rw [h] <;> decide
  have hmul : 2 ^ S.length * (N * 27) ≤ 4 * (N * 27) := Nat.mul_le_mul_right _ h2S
  have heq : 4 * (N * 27) = 108 * N := by ac_rfl
  omega

/-- Helper: `unionSorted [y1] [y2] = [y1, y2]` when `y1 < y2`. -/
theorem unionSorted_pair_eq {y1 y2 : Nat} (h : y1 < y2) :
    unionSorted [y1] [y2] = [y1, y2] := by
  unfold unionSorted; simp [h, unionSorted]

theorem unionSorted_pair_eq_swap {y1 y2 : Nat} (h : y1 < y2) :
    unionSorted [y2] [y1] = [y1, y2] := by
  rw [unionSorted_comm]; exact unionSorted_pair_eq h

/-- **DEGREE LEMMA 2 (`|T \ S| = 2, |S| ≤ 2`):** `T ∈ candB2Lin N S`, so count `≤ 108 * N`! -/
theorem mem_candB2Lin_of_diff2 {N : Nat} {q : Int} {S T : List Nat}
    (hSpw : S.Pairwise (· < ·)) (hTpw : T.Pairwise (· < ·)) (hTlt : ∀ x ∈ T, x < N)
    (hne : walshPerturbCoeff 3 1 q S T ≠ 0)
    (hdiff2 : (diffSorted T S).length = 2) :
    T ∈ candB2Lin N S := by
  cases hd : diffSorted T S with
  | nil => rw [hd] at hdiff2; simp at hdiff2
  | cons y1 r1 =>
    cases r1 with
    | nil => rw [hd] at hdiff2; simp at hdiff2
    | cons y2 r2 =>
      cases r2 with
      | cons _ _ => rw [hd] at hdiff2; simp at hdiff2
      | nil =>
        have hdpw := diffSorted_pairwise hTpw hSpw
        rw [hd, List.pairwise_cons] at hdpw
        have hy12 : y1 < y2 := hdpw.1 y2 (List.mem_cons_self ..)
        have hy1_diff : y1 ∈ diffSorted T S := by rw [hd]; exact List.mem_cons_self ..
        have hy2_diff : y2 ∈ diffSorted T S := by rw [hd]; exact List.mem_cons_of_mem y1 (List.mem_cons_self ..)
        have hy1TS := (mem_diffSorted_iff hTpw hSpw y1).mp hy1_diff
        have hy2TS := (mem_diffSorted_iff hTpw hSpw y2).mp hy2_diff
        rcases exists_ap3_in_union_of_ne_zero hSpw hTpw hne hy2TS.1 hy2TS.2 with
          ⟨p, r, hpU, hrU, hpy2, hry2, hpr, hap⟩
        have hmem_y1S : ∀ z ∈ unionSorted S T, z ≠ y2 → z ∈ y1 :: S := by
          intro z hz hzy2
          rw [mem_unionSorted_iff] at hz
          rcases hz with hzS | hzT
          · exact List.mem_cons_of_mem y1 hzS
          · by_cases h : z ∈ S
            · exact List.mem_cons_of_mem y1 h
            · have hzd : z ∈ diffSorted T S := (mem_diffSorted_iff hTpw hSpw z).mpr ⟨hzT, h⟩
              rw [hd] at hzd
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hzd
              rcases hzd with rfl | rfl
              · exact List.mem_cons_self ..
              · exact absurd rfl hzy2
        have hy2_ap : y2 ∈ ap3Step (y1 :: S) :=
          mem_ap3Step_of_ap3 (hmem_y1S p hpU hpy2) (hmem_y1S r hrU hry2) hpr hap
        unfold candB2Lin
        rw [List.mem_flatMap]; refine ⟨interSorted S T, mem_powerList_iff.mpr (interSorted_sublist_left hSpw hTpw), ?_⟩
        rw [List.mem_flatMap]; refine ⟨y1, List.mem_range.mpr (hTlt y1 hy1TS.1), ?_⟩
        rw [List.mem_map]; refine ⟨y2, hy2_ap, ?_⟩
        rw [unionSorted_pair_eq hy12]
        have hun := unionSorted_inter_diff hSpw hTpw
        rwa [hd] at hun

/-- Candidate list for `|T \ S| = 2, |S \ T| ≥ 2` (`|S| ≤ 3`): `O(1)` length `≤ 12960`! -/
def candB2Const (S : List Nat) : List (List Nat) :=
  (powerList S).flatMap (fun K =>
    ((ap3Step S).flatMap (fun y1 =>
      (ap3Step (y1 :: S)).map (fun y2 => unionSorted K (unionSorted [y1] [y2])))) ++
    ((pairClose S).flatMap (fun y1 =>
      (pairClose S).map (fun y2 => unionSorted K (unionSorted [y1] [y2])))))

theorem candB2Const_length_le {S : List Nat} (hSlen : S.length ≤ 3) :
    (candB2Const S).length ≤ 12960 := by
  unfold candB2Const
  have h1 : ((powerList S).flatMap (fun K =>
      ((ap3Step S).flatMap (fun y1 =>
        (ap3Step (y1 :: S)).map (fun y2 => unionSorted K (unionSorted [y1] [y2])))) ++
      ((pairClose S).flatMap (fun y1 =>
        (pairClose S).map (fun y2 => unionSorted K (unionSorted [y1] [y2])))))).length ≤
      (powerList S).length * 1620 := by
    apply flatMap_length_le; intro K _
    rw [List.length_append]
    have hA : ((ap3Step S).flatMap (fun y1 =>
        (ap3Step (y1 :: S)).map (fun y2 => unionSorted K (unionSorted [y1] [y2])))).length ≤ 1296 := by
      have ha1 : ((ap3Step S).flatMap (fun y1 =>
          (ap3Step (y1 :: S)).map (fun y2 => unionSorted K (unionSorted [y1] [y2])))).length ≤
          (ap3Step S).length * 48 := by
        apply flatMap_length_le; intro y1 _
        rw [List.length_map]
        have h := ap3Step_length_le (y1 :: S)
        simp only [List.length_cons] at h
        have hsq : 3 * (S.length + 1) * (S.length + 1) ≤ 48 := by
          have : S.length = 0 ∨ S.length = 1 ∨ S.length = 2 ∨ S.length = 3 := by omega
          rcases this with h' | h' | h' | h' <;> rw [h'] <;> decide
        omega
      have ha2 : (ap3Step S).length ≤ 27 := by
        have h := ap3Step_length_le S
        have hsq : 3 * S.length * S.length ≤ 27 := by
          have : S.length = 0 ∨ S.length = 1 ∨ S.length = 2 ∨ S.length = 3 := by omega
          rcases this with h' | h' | h' | h' <;> rw [h'] <;> decide
        omega
      have ha3 : (ap3Step S).length * 48 ≤ 27 * 48 := Nat.mul_le_mul_right 48 ha2
      omega
    have hB : ((pairClose S).flatMap (fun y1 =>
        (pairClose S).map (fun y2 => unionSorted K (unionSorted [y1] [y2])))).length ≤ 324 := by
      have hb1 : (pairClose S).length ≤ 18 := by
        have h := pairClose_length_le S
        have hsq : 2 * S.length * S.length ≤ 18 := by
          have : S.length = 0 ∨ S.length = 1 ∨ S.length = 2 ∨ S.length = 3 := by omega
          rcases this with h' | h' | h' | h' <;> rw [h'] <;> decide
        omega
      have hb2 : ((pairClose S).flatMap (fun y1 =>
          (pairClose S).map (fun y2 => unionSorted K (unionSorted [y1] [y2])))).length ≤
          (pairClose S).length * 18 := by
        apply flatMap_length_le; intro _ _; rw [List.length_map]; exact hb1
      have hb3 : (pairClose S).length * 18 ≤ 18 * 18 := Nat.mul_le_mul_right 18 hb1
      omega
    omega
  rw [powerList_length] at h1
  have h2S : 2 ^ S.length ≤ 8 := by
    have : S.length = 0 ∨ S.length = 1 ∨ S.length = 2 ∨ S.length = 3 := by omega
    rcases this with h | h | h | h <;> rw [h] <;> decide
  have hmul : 2 ^ S.length * 1620 ≤ 8 * 1620 := Nat.mul_le_mul_right 1620 h2S
  omega

/-- **DEGREE LEMMA 3 (`|T \ S| = 2, |S \ T| ≥ 2`, `S` 3-AP-free):**
    `T ∈ candB2Const S`, so count `≤ 12960` (COMPLETELY INDEPENDENT OF `N`!) -/
theorem mem_candB2Const_of_diff2_ge2 {q : Int} {S T : List Nat}
    (hSpw : S.Pairwise (· < ·)) (hTpw : T.Pairwise (· < ·))
    (hSfree : hasKAP 3 S = false)
    (hne : walshPerturbCoeff 3 1 q S T ≠ 0)
    (hdiffT2 : (diffSorted T S).length = 2)
    (hdiffS2 : 2 ≤ (diffSorted S T).length) :
    T ∈ candB2Const S := by
  cases hd : diffSorted T S with
  | nil => rw [hd] at hdiffT2; simp at hdiffT2
  | cons y1 r1 =>
    cases r1 with
    | nil => rw [hd] at hdiffT2; simp at hdiffT2
    | cons y2 r2 =>
      cases r2 with
      | cons _ _ => rw [hd] at hdiffT2; simp at hdiffT2
      | nil =>
        have hdpw := diffSorted_pairwise hTpw hSpw
        rw [hd, List.pairwise_cons] at hdpw
        have hy12 : y1 < y2 := hdpw.1 y2 (List.mem_cons_self ..)
        have hy1TS := (mem_diffSorted_iff hTpw hSpw y1).mp (by rw [hd]; exact List.mem_cons_self ..)
        have hy2TS := (mem_diffSorted_iff hTpw hSpw y2).mp (by rw [hd]; exact List.mem_cons_of_mem y1 (List.mem_cons_self ..))
        have hmem_S_or_y : ∀ z ∈ unionSorted S T, z ∈ S ∨ z = y1 ∨ z = y2 := by
          intro z hz; rw [mem_unionSorted_iff] at hz
          rcases hz with hzS | hzT
          · exact Or.inl hzS
          · by_cases h : z ∈ S
            · exact Or.inl h
            · have hzd := (mem_diffSorted_iff hTpw hSpw z).mpr ⟨hzT, h⟩
              rw [hd] at hzd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hzd
              exact Or.inr hzd
        -- Case split: does EITHER `y1` or `y2` lie in `ap3Step S`?
        by_cases h1in : y1 ∈ ap3Step S
        · -- `y1 ∈ ap3Step S`, and `y2 ∈ ap3Step (y1 :: S)`!
          rcases exists_ap3_in_union_of_ne_zero hSpw hTpw hne hy2TS.1 hy2TS.2 with
            ⟨p, r, hpU, hrU, hpy2, hry2, hpr, hap⟩
          have hp' : p ∈ y1 :: S := by
            rcases hmem_S_or_y p hpU with h | rfl | rfl
            · exact List.mem_cons_of_mem y1 h
            · exact List.mem_cons_self ..
            · exact absurd rfl hpy2
          have hr' : r ∈ y1 :: S := by
            rcases hmem_S_or_y r hrU with h | rfl | rfl
            · exact List.mem_cons_of_mem y1 h
            · exact List.mem_cons_self ..
            · exact absurd rfl hry2
          have hy2_ap : y2 ∈ ap3Step (y1 :: S) := mem_ap3Step_of_ap3 hp' hr' hpr hap
          unfold candB2Const
          rw [List.mem_flatMap]; refine ⟨interSorted S T, mem_powerList_iff.mpr (interSorted_sublist_left hSpw hTpw), ?_⟩
          rw [List.mem_append]; left
          rw [List.mem_flatMap]; refine ⟨y1, h1in, ?_⟩
          rw [List.mem_map]; refine ⟨y2, hy2_ap, ?_⟩
          rw [unionSorted_pair_eq hy12]
          have hun := unionSorted_inter_diff hSpw hTpw; rwa [hd] at hun
        · by_cases h2in : y2 ∈ ap3Step S
          · -- `y2 ∈ ap3Step S`, and `y1 ∈ ap3Step (y2 :: S)`!
            rcases exists_ap3_in_union_of_ne_zero hSpw hTpw hne hy1TS.1 hy1TS.2 with
              ⟨p, r, hpU, hrU, hpy1, hry1, hpr, hap⟩
            have hp' : p ∈ y2 :: S := by
              rcases hmem_S_or_y p hpU with h | rfl | rfl
              · exact List.mem_cons_of_mem y2 h
              · exact absurd rfl hpy1
              · exact List.mem_cons_self ..
            have hr' : r ∈ y2 :: S := by
              rcases hmem_S_or_y r hrU with h | rfl | rfl
              · exact List.mem_cons_of_mem y2 h
              · exact absurd rfl hry1
              · exact List.mem_cons_self ..
            have hy1_ap : y1 ∈ ap3Step (y2 :: S) := mem_ap3Step_of_ap3 hp' hr' hpr hap
            unfold candB2Const
            rw [List.mem_flatMap]; refine ⟨interSorted S T, mem_powerList_iff.mpr (interSorted_sublist_left hSpw hTpw), ?_⟩
            rw [List.mem_append]; left
            rw [List.mem_flatMap]; refine ⟨y2, h2in, ?_⟩
            rw [List.mem_map]; refine ⟨y1, hy1_ap, ?_⟩
            rw [unionSorted_pair_eq_swap hy12]
            have hun := unionSorted_inter_diff hSpw hTpw; rwa [hd] at hun
          · -- NEITHER `y1` nor `y2` lies in `ap3Step S`!
            -- Extract TWO distinct elements `x1 < x2` in `diffSorted S T`:
            cases hdS : diffSorted S T with
            | nil => rw [hdS] at hdiffS2; simp at hdiffS2
            | cons x1 s1 =>
              cases s1 with
              | nil => rw [hdS] at hdiffS2; simp at hdiffS2
              | cons x2 s2 =>
                have hds_pw := diffSorted_pairwise hSpw hTpw
                rw [hdS, List.pairwise_cons] at hds_pw
                have hx12 : x1 < x2 := hds_pw.1 x2 (List.mem_cons_self ..)
                have hx1ST := (mem_diffSorted_iff hSpw hTpw x1).mp (by rw [hdS]; exact List.mem_cons_self ..)
                have hx2ST := (mem_diffSorted_iff hSpw hTpw x2).mp (by rw [hdS]; exact List.mem_cons_of_mem x1 (List.mem_cons_self ..))
                have hne_sym : walshPerturbCoeff 3 1 q T S ≠ 0 := by rwa [walshPerturbCoeff_symm]
                -- Helper: ANY `x ∈ S \ T` must form a 3-AP `{x, y1, y2}`!
                have hx_forms : ∀ x, x ∈ S → x ∉ T →
                    y1 + y2 = 2 * x ∨ x + y2 = 2 * y1 ∨ x + y1 = 2 * y2 := by
                  intro x hxS hxT
                  rcases exists_ap3_in_union_of_ne_zero hTpw hSpw hne_sym hxS hxT with
                    ⟨p, r, hpU, hrU, hpx, hrx, hpr, hap⟩
                  rw [unionSorted_comm] at hpU hrU
                  rcases hmem_S_or_y p hpU with hpS | rfl | rfl <;>
                  rcases hmem_S_or_y r hrU with hrS | rfl | rfl
                  · exact False.elim (not_ap3_of_hasKAP_false hSfree hpS hrS hxS hpr hpx hrx hap)
                  · exact False.elim (h1in (mem_ap3Step_of_ap3 hpS hxS hpx (by
                      rcases hap with h | h | h
                      · exact Or.inr (Or.inl (by omega))
                      · exact Or.inl (by omega)
                      · exact Or.inr (Or.inr (by omega)))))
                  · exact False.elim (h2in (mem_ap3Step_of_ap3 hpS hxS hpx (by
                      rcases hap with h | h | h
                      · exact Or.inr (Or.inl (by omega))
                      · exact Or.inl (by omega)
                      · exact Or.inr (Or.inr (by omega)))))
                  · exact False.elim (h1in (mem_ap3Step_of_ap3 hrS hxS hrx (by
                      rcases hap with h | h | h
                      · exact Or.inr (Or.inl (by omega))
                      · exact Or.inr (Or.inr (by omega))
                      · exact Or.inl (by omega))))
                  · exact absurd rfl hpr
                  · rcases hap with h | h | h
                    · exact Or.inl (by omega)
                    · exact Or.inr (Or.inr (by omega))
                    · exact Or.inr (Or.inl (by omega))
                  · exact False.elim (h2in (mem_ap3Step_of_ap3 hrS hxS hrx (by
                      rcases hap with h | h | h
                      · exact Or.inr (Or.inl (by omega))
                      · exact Or.inr (Or.inr (by omega))
                      · exact Or.inl (by omega))))
                  · rcases hap with h | h | h
                    · exact Or.inl (by omega)
                    · exact Or.inr (Or.inl (by omega))
                    · exact Or.inr (Or.inr (by omega))
                  · exact absurd rfl hpr
                have hpair := mem_pairClose_of_two_ap3 hx1ST.1 hx2ST.1 (by omega)
                  (hx_forms x1 hx1ST.1 hx1ST.2) (hx_forms x2 hx2ST.1 hx2ST.2)
                unfold candB2Const
                rw [List.mem_flatMap]; refine ⟨interSorted S T, mem_powerList_iff.mpr (interSorted_sublist_left hSpw hTpw), ?_⟩
                rw [List.mem_append]; right
                rw [List.mem_flatMap]; refine ⟨y1, hpair.1, ?_⟩
                rw [List.mem_map]; refine ⟨y2, hpair.2, ?_⟩
                rw [unionSorted_pair_eq hy12]
                have hun := unionSorted_inter_diff hSpw hTpw; rwa [hd] at hun

/-- Candidate list for `|T \ S| = 3` (`T` disjoint from `S`, `|S| ≤ 3`): length `≤ 3924 * N`! -/
def candB3Lin (N : Nat) (S : List Nat) : List (List Nat) :=
  ((List.range N).flatMap (fun y1 =>
    (ap3Step (y1 :: S)).flatMap (fun y2 =>
      (ap3Step (y2 :: y1 :: S)).map (fun y3 => unionSorted [y1] (unionSorted [y2] [y3]))))) ++
  ((List.range N).flatMap (fun y1 =>
    (pairClose S).flatMap (fun y2 =>
      (pairClose S).map (fun y3 => unionSorted [y1] (unionSorted [y2] [y3])))))

theorem candB3Lin_length_le (N : Nat) {S : List Nat} (hSlen : S.length ≤ 3) :
    (candB3Lin N S).length ≤ 3924 * N := by
  unfold candB3Lin
  rw [List.length_append]
  have hA : ((List.range N).flatMap (fun y1 =>
      (ap3Step (y1 :: S)).flatMap (fun y2 =>
        (ap3Step (y2 :: y1 :: S)).map (fun y3 => unionSorted [y1] (unionSorted [y2] [y3]))))).length ≤
      3600 * N := by
    have h1 : ((List.range N).flatMap (fun y1 =>
        (ap3Step (y1 :: S)).flatMap (fun y2 =>
          (ap3Step (y2 :: y1 :: S)).map (fun y3 => unionSorted [y1] (unionSorted [y2] [y3]))))).length ≤
        (List.range N).length * 3600 := by
      apply flatMap_length_le; intro y1 _
      have h2 : ((ap3Step (y1 :: S)).flatMap (fun y2 =>
          (ap3Step (y2 :: y1 :: S)).map (fun y3 => unionSorted [y1] (unionSorted [y2] [y3])))).length ≤
          (ap3Step (y1 :: S)).length * 75 := by
        apply flatMap_length_le; intro y2 _
        rw [List.length_map]
        have h := ap3Step_length_le (y2 :: y1 :: S)
        simp only [List.length_cons] at h
        have hsq : 3 * (S.length + 1 + 1) * (S.length + 1 + 1) ≤ 75 := by
          have : S.length = 0 ∨ S.length = 1 ∨ S.length = 2 ∨ S.length = 3 := by omega
          rcases this with h' | h' | h' | h' <;> rw [h'] <;> decide
        omega
      have h3 : (ap3Step (y1 :: S)).length ≤ 48 := by
        have h := ap3Step_length_le (y1 :: S)
        simp only [List.length_cons] at h
        have hsq : 3 * (S.length + 1) * (S.length + 1) ≤ 48 := by
          have : S.length = 0 ∨ S.length = 1 ∨ S.length = 2 ∨ S.length = 3 := by omega
          rcases this with h' | h' | h' | h' <;> rw [h'] <;> decide
        omega
      have h4 : (ap3Step (y1 :: S)).length * 75 ≤ 48 * 75 := Nat.mul_le_mul_right 75 h3
      omega
    rw [List.length_range] at h1; omega
  have hB : ((List.range N).flatMap (fun y1 =>
      (pairClose S).flatMap (fun y2 =>
        (pairClose S).map (fun y3 => unionSorted [y1] (unionSorted [y2] [y3]))))).length ≤
      324 * N := by
    have hp : (pairClose S).length ≤ 18 := by
      have h := pairClose_length_le S
      have hsq : 2 * S.length * S.length ≤ 18 := by
        have : S.length = 0 ∨ S.length = 1 ∨ S.length = 2 ∨ S.length = 3 := by omega
        rcases this with h' | h' | h' | h' <;> rw [h'] <;> decide
      omega
    have h1 : ((List.range N).flatMap (fun y1 =>
        (pairClose S).flatMap (fun y2 =>
          (pairClose S).map (fun y3 => unionSorted [y1] (unionSorted [y2] [y3]))))).length ≤
        (List.range N).length * 324 := by
      apply flatMap_length_le; intro y1 _
      have h2 : ((pairClose S).flatMap (fun y2 =>
          (pairClose S).map (fun y3 => unionSorted [y1] (unionSorted [y2] [y3])))).length ≤
          (pairClose S).length * 18 := by
        apply flatMap_length_le; intro _ _; rw [List.length_map]; exact hp
      have h3 : (pairClose S).length * 18 ≤ 18 * 18 := Nat.mul_le_mul_right 18 hp
      omega
    rw [List.length_range] at h1; omega
  omega

/-- Helper: `unionSorted [a] (unionSorted [b] [c]) = [x, y, z]` for ANY permutation of `{x, y, z}` (`x < y < z`). -/
theorem unionSorted_triple_perm {x y z u v w : Nat}
    (hxy : x < y) (hyz : y < z)
    (hset : ∀ t, (t = u ∨ t = v ∨ t = w) ↔ (t = x ∨ t = y ∨ t = z)) :
    unionSorted [u] (unionSorted [v] [w]) = [x, y, z] := by
  have hpw1 : (unionSorted [u] (unionSorted [v] [w])).Pairwise (· < ·) :=
    unionSorted_pairwise (List.pairwise_singleton _ _)
      (unionSorted_pairwise (List.pairwise_singleton _ _) (List.pairwise_singleton _ _))
  have hpw2 : ([x, y, z] : List Nat).Pairwise (· < ·) := by
    simp [hxy, hyz, Nat.lt_trans hxy hyz]
  apply eq_of_pairwise_mem_iff hpw1 hpw2
  intro t
  rw [mem_unionSorted_iff, mem_unionSorted_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  exact hset t

/-- **DEGREE LEMMA 4 (`|T \ S| = 3`, `T` disjoint from `S`, both 3-AP-free):**
    `T ∈ candB3Lin N S`, so count `≤ 3924 * N`! -/
theorem mem_candB3Lin_of_diff3 {N : Nat} {q : Int} {S T : List Nat}
    (hSpw : S.Pairwise (· < ·)) (hTpw : T.Pairwise (· < ·))
    (hTlt : ∀ x ∈ T, x < N) (hTfree : hasKAP 3 T = false)
    (hne : walshPerturbCoeff 3 1 q S T ≠ 0)
    (hTlen : T.length = 3) (hdisj0 : (interSorted S T).length = 0) :
    T ∈ candB3Lin N S := by
  cases hTeq : T with
  | nil => rw [hTeq] at hTlen; simp at hTlen
  | cons y1 r1 =>
    cases r1 with
    | nil => rw [hTeq] at hTlen; simp at hTlen
    | cons y2 r2 =>
      cases r2 with
      | nil => rw [hTeq] at hTlen; simp at hTlen
      | cons y3 r3 =>
        cases r3 with
        | cons _ _ => rw [hTeq] at hTlen; simp at hTlen
        | nil =>
          subst hTeq
          have hpw := List.pairwise_cons.mp hTpw
          have hy12 : y1 < y2 := hpw.1 y2 (List.mem_cons_self ..)
          have hy23 : y2 < y3 := (List.pairwise_cons.mp hpw.2).1 y3 (List.mem_cons_self ..)
          have hdisj : ∀ z, z ∈ [y1, y2, y3] → z ∉ S := by
            intro z hzT hzS
            have hmem := (mem_interSorted_iff hSpw hTpw z).mpr ⟨hzS, hzT⟩
            have hnil := List.eq_nil_of_length_eq_zero hdisj0
            rw [hnil] at hmem; cases hmem
          have hy1_nS : y1 ∉ S := hdisj y1 (by simp)
          have hy2_nS : y2 ∉ S := hdisj y2 (by simp)
          have hy3_nS : y3 ∉ S := hdisj y3 (by simp)
          have hmemU : ∀ z ∈ unionSorted S [y1, y2, y3], z ∈ S ∨ z = y1 ∨ z = y2 ∨ z = y3 := by
            intro z hz; rw [mem_unionSorted_iff] at hz
            rcases hz with h | h
            · exact Or.inl h
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; exact Or.inr h
          -- Extract a 3-AP witness for EACH of `y1, y2, y3`!
          rcases exists_ap3_in_union_of_ne_zero hSpw hTpw hne (by simp) hy1_nS with
            ⟨p1, r1, hp1, hr1, hp1y, hr1y, hp1r1, hap1⟩
          rcases exists_ap3_in_union_of_ne_zero hSpw hTpw hne (by simp) hy2_nS with
            ⟨p2, r2, hp2, hr2, hp2y, hr2y, hp2r2, hap2⟩
          rcases exists_ap3_in_union_of_ne_zero hSpw hTpw hne (by simp) hy3_nS with
            ⟨p3, r3, hp3, hr3, hp3y, hr3y, hp3r3, hap3⟩
          -- Helper: if ANY permutation `(u, v, w)` of `(y1, y2, y3)` has `v ∈ ap3Step (u :: S)`,
          -- then `w ∈ ap3Step (v :: u :: S)` automatically, putting `[y1, y2, y3] ∈ candB3Lin N S`!
          have hcloseA : ∀ u v w : Nat,
              (∀ t, (t = u ∨ t = v ∨ t = w) ↔ (t = y1 ∨ t = y2 ∨ t = y3)) →
              u < N → v ∈ ap3Step (u :: S) →
              [y1, y2, y3] ∈ candB3Lin N S := by
            intro u v w hset huN hv_ap
            have hwT : w ∈ [y1, y2, y3] := by
              have := (hset w).mp (Or.inr (Or.inr rfl))
              simp only [List.mem_cons, List.not_mem_nil, or_false]; exact this
            have hw_nS : w ∉ S := hdisj w hwT
            rcases exists_ap3_in_union_of_ne_zero hSpw hTpw hne hwT hw_nS with
              ⟨pw, rw_, hpwU, hrwU, hpww, hrww, hpwrw, hapw⟩
            have hmem_vuS : ∀ z ∈ unionSorted S [y1, y2, y3], z ≠ w → z ∈ v :: u :: S := by
              intro z hz hzw
              rcases hmemU z hz with hzS | hz1 | hz2 | hz3
              · exact List.mem_cons_of_mem v (List.mem_cons_of_mem u hzS)
              · have := (hset z).mpr (Or.inl hz1)
                rcases this with rfl | rfl | rfl
                · exact List.mem_cons_of_mem v (List.mem_cons_self ..)
                · exact List.mem_cons_self ..
                · exact absurd rfl hzw
              · have := (hset z).mpr (Or.inr (Or.inl hz2))
                rcases this with rfl | rfl | rfl
                · exact List.mem_cons_of_mem v (List.mem_cons_self ..)
                · exact List.mem_cons_self ..
                · exact absurd rfl hzw
              · have := (hset z).mpr (Or.inr (Or.inr hz3))
                rcases this with rfl | rfl | rfl
                · exact List.mem_cons_of_mem v (List.mem_cons_self ..)
                · exact List.mem_cons_self ..
                · exact absurd rfl hzw
            have hw_ap : w ∈ ap3Step (v :: u :: S) :=
              mem_ap3Step_of_ap3 (hmem_vuS pw hpwU hpww) (hmem_vuS rw_ hrwU hrww) hpwrw hapw
            unfold candB3Lin
            rw [List.mem_append]; left
            rw [List.mem_flatMap]; refine ⟨u, List.mem_range.mpr huN, ?_⟩
            rw [List.mem_flatMap]; refine ⟨v, hv_ap, ?_⟩
            rw [List.mem_map]; refine ⟨w, hw_ap, ?_⟩
            exact unionSorted_triple_perm hy12 hy23 hset
          -- Helper: check if `y2`'s 3-AP `(p2, r2)` avoids `y3` → `y2 ∈ ap3Step (y1 :: S)` → DONE!
          by_cases h2_no3 : p2 ≠ y3 ∧ r2 ≠ y3
          · have hp2' : p2 ∈ y1 :: S := by
              rcases hmemU p2 hp2 with h | rfl | rfl | rfl
              · exact List.mem_cons_of_mem y1 h
              · exact List.mem_cons_self ..
              · exact absurd rfl hp2y
              · exact absurd rfl h2_no3.1
            have hr2' : r2 ∈ y1 :: S := by
              rcases hmemU r2 hr2 with h | rfl | rfl | rfl
              · exact List.mem_cons_of_mem y1 h
              · exact List.mem_cons_self ..
              · exact absurd rfl hr2y
              · exact absurd rfl h2_no3.2
            exact hcloseA y1 y2 y3 (fun _ => Iff.rfl) (hTlt y1 (by simp))
              (mem_ap3Step_of_ap3 hp2' hr2' hp2r2 hap2)
          · -- Otherwise `y3 ∈ {p2, r2}`, so `y2`'s 3-AP is `{x2, y2, y3}` with `x2 ∈ S` (since `T` is 3-AP-free!).
            -- Symmetrically check if `y3`'s 3-AP avoids `y2`!
            by_cases h3_no2 : p3 ≠ y2 ∧ r3 ≠ y2
            · have hp3' : p3 ∈ y1 :: S := by
                rcases hmemU p3 hp3 with h | rfl | rfl | rfl
                · exact List.mem_cons_of_mem y1 h
                · exact List.mem_cons_self ..
                · exact absurd rfl h3_no2.1
                · exact absurd rfl hp3y
              have hr3' : r3 ∈ y1 :: S := by
                rcases hmemU r3 hr3 with h | rfl | rfl | rfl
                · exact List.mem_cons_of_mem y1 h
                · exact List.mem_cons_self ..
                · exact absurd rfl h3_no2.2
                · exact absurd rfl hr3y
              exact hcloseA y1 y3 y2 (fun t => by
                constructor <;> (rintro (rfl | rfl | rfl) <;> simp)) (hTlt y1 (by simp))
                (mem_ap3Step_of_ap3 hp3' hr3' hp3r3 hap3)
            · -- Check if `y1`'s 3-AP avoids `y3` (`y1 ∈ ap3Step (y2 :: S)`) OR avoids `y2` (`y1 ∈ ap3Step (y3 :: S)`)!
              by_cases h1_no3 : p1 ≠ y3 ∧ r1 ≠ y3
              · have hp1' : p1 ∈ y2 :: S := by
                  rcases hmemU p1 hp1 with h | rfl | rfl | rfl
                  · exact List.mem_cons_of_mem y2 h
                  · exact absurd rfl hp1y
                  · exact List.mem_cons_self ..
                  · exact absurd rfl h1_no3.1
                have hr1' : r1 ∈ y2 :: S := by
                  rcases hmemU r1 hr1 with h | rfl | rfl | rfl
                  · exact List.mem_cons_of_mem y2 h
                  · exact absurd rfl hr1y
                  · exact List.mem_cons_self ..
                  · exact absurd rfl h1_no3.2
                exact hcloseA y2 y1 y3 (fun t => by
                  constructor <;> (rintro (rfl | rfl | rfl) <;> simp)) (hTlt y2 (by simp))
                  (mem_ap3Step_of_ap3 hp1' hr1' hp1r1 hap1)
              · -- IMPOSSIBLE for `y1`'s 3-AP to contain BOTH `y2` AND `y3` (since `T = [y1, y2, y3]` is 3-AP-free!)
                -- So `y1`'s 3-AP contains `y3` and NOT `y2` → `y1 ∈ ap3Step (y3 :: S)` → DONE!
                have h1_no2 : p1 ≠ y2 ∧ r1 ≠ y2 := by
                  constructor <;> intro heq
                  · subst heq
                    have hr13 : r1 = y3 := by
                      by_cases h : r1 = y3
                      · exact h
                      · exact False.elim (h1_no3 ⟨by omega, h⟩)
                    subst hr13
                    exact not_ap3_of_hasKAP_false hTfree (by simp) (by simp) (by simp)
                      (by omega) (by omega) (by omega) hap1
                  · subst heq
                    have hp13 : p1 = y3 := by
                      by_cases h : p1 = y3
                      · exact h
                      · exact False.elim (h1_no3 ⟨h, by omega⟩)
                    subst hp13
                    exact not_ap3_of_hasKAP_false hTfree (by simp) (by simp) (by simp)
                      (by omega) (by omega) (by omega) hap1
                have hp1' : p1 ∈ y3 :: S := by
                  rcases hmemU p1 hp1 with h | rfl | rfl | rfl
                  · exact List.mem_cons_of_mem y3 h
                  · exact absurd rfl hp1y
                  · exact absurd rfl h1_no2.1
                  · exact List.mem_cons_self ..
                have hr1' : r1 ∈ y3 :: S := by
                  rcases hmemU r1 hr1 with h | rfl | rfl | rfl
                  · exact List.mem_cons_of_mem y3 h
                  · exact absurd rfl hr1y
                  · exact absurd rfl h1_no2.2
                  · exact List.mem_cons_self ..
                exact hcloseA y3 y1 y2 (fun t => by
                  constructor <;> (rintro (rfl | rfl | rfl) <;> simp)) (hTlt y3 (by simp))
                  (mem_ap3Step_of_ap3 hp1' hr1' hp1r1 hap1)

/-! ## Section 3. 11-Block Classification & Asymmetric Weighted Integer AM-GM -/

/-- Exact 13 active block IDs `0..12` for `(S.length, T.length, (interSorted S T).length)`:
    0:(2,2,1), 1:(3,3,2), 2:(1,2,0), 3:(2,1,0), 4:(2,3,1), 5:(3,2,1),
    6:(2,2,0), 7:(3,3,1), 8:(2,3,0), 9:(3,2,0), 10:(3,3,0), 11:(1,3,0), 12:(3,1,0). -/
def blockId (s u c : Nat) : Nat :=
  if s = 2 ∧ u = 2 ∧ c = 1 then 0
  else if s = 3 ∧ u = 3 ∧ c = 2 then 1
  else if s = 1 ∧ u = 2 ∧ c = 0 then 2
  else if s = 2 ∧ u = 1 ∧ c = 0 then 3
  else if s = 2 ∧ u = 3 ∧ c = 1 then 4
  else if s = 3 ∧ u = 2 ∧ c = 1 then 5
  else if s = 2 ∧ u = 2 ∧ c = 0 then 6
  else if s = 3 ∧ u = 3 ∧ c = 1 then 7
  else if s = 2 ∧ u = 3 ∧ c = 0 then 8
  else if s = 3 ∧ u = 2 ∧ c = 0 then 9
  else if s = 3 ∧ u = 3 ∧ c = 0 then 10
  else if s = 1 ∧ u = 3 ∧ c = 0 then 11
  else if s = 3 ∧ u = 1 ∧ c = 0 then 12
  else 13

/-- Transpose of block ID `b` when swapping `(S, T) ↔ (T, S)`. -/
def blockDual (b : Nat) : Nat :=
  match b with
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 2
  | 4 => 5
  | 5 => 4
  | 6 => 6
  | 7 => 7
  | 8 => 9
  | 9 => 8
  | 10 => 10
  | 11 => 12
  | 12 => 11
  | _ => 13

theorem blockId_swap (s u c : Nat) (hs : s ≤ 3) (hu : u ≤ 3) (hc : c ≤ 3) :
    blockId u s c = blockDual (blockId s u c) := by
  have hs' : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
  have hu' : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by omega
  have hc' : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  rcases hs' with rfl | rfl | rfl | rfl <;>
    rcases hu' with rfl | rfl | rfl | rfl <;>
    rcases hc' with rfl | rfl | rfl | rfl <;> decide

/-- Explicit positive integer out-degree bound `D_out(b, t)` for block `b < 13` when `N ≤ t^3` (`t ≥ 1`). -/
def blockOutBound (b t : Nat) : Nat :=
  match b with
  | 0 => 216
  | 1 => 216
  | 2 => 108 * t ^ 3
  | 3 => 216
  | 4 => 108 * t ^ 3
  | 5 => 216
  | 6 => 12960
  | 7 => 12960
  | 8 => 3924 * t ^ 3
  | 9 => 12960
  | 10 => 3924 * t ^ 3
  | 11 => 3924 * t ^ 3
  | 12 => 216
  | _ => 1

theorem blockOutBound_pos (b t : Nat) (ht : 1 ≤ t) : 1 ≤ blockOutBound b t := by
  have ht3 : 1 ≤ t ^ 3 := Nat.pow_pos ht
  unfold blockOutBound
  split <;> omega

/-- Every nonzero active pair `(S, T)` lands in one of the 13 blocks `b < 13`! -/
theorem blockId_lt_13_of_active {N : Nat} {q : Int} {S T : List Nat}
    (hS : S ∈ subsetsLe N 3) (hT : T ∈ subsetsLe N 3)
    (hSfree : hasKAP 3 S = false) (hTfree : hasKAP 3 T = false)
    (hne : walshPerturbCoeff 3 1 q S T ≠ 0) :
    blockId S.length T.length (interSorted S T).length < 13 := by
  have hSspec := mem_subsetsLe_iff.mp hS
  have hTspec := mem_subsetsLe_iff.mp hT
  have hUge : 3 ≤ (unionSorted S T).length :=
    length_unionSorted_ge_k_of_walshPerturbCoeff_ne_zero (by omega) 1 q hSspec.2.1 hTspec.2.1 hne
  have hsum := unionSorted_length_add_interSorted_length S T
  have hcleS := interSorted_length_le_left S T
  have hcleT : (interSorted S T).length ≤ T.length := by
    rw [interSorted_comm]; exact interSorted_length_le_left T S
  -- Cannot have `c = S.length` (then `S ⊆ T`, so `unionSorted S T = T`, contradicting `hTfree`!)
  have hcltS : (interSorted S T).length < S.length := by
    by_cases heq : (interSorted S T).length = S.length
    · exfalso
      have hsub := interSorted_sublist_left hSspec.2.1 hTspec.2.1
      have hIS : interSorted S T = S := hsub.eq_of_length heq
      have hUT : unionSorted S T = T := by
        apply eq_of_pairwise_mem_iff (unionSorted_pairwise hSspec.2.1 hTspec.2.1) hTspec.2.1
        intro z; rw [mem_unionSorted_iff]
        constructor
        · rintro (hzS | hzT)
          · rw [← hIS] at hzS; exact ((mem_interSorted_iff hSspec.2.1 hTspec.2.1 z).mp hzS).2
          · exact hzT
        · exact Or.inr
      have hkapST : hasKAP 3 (unionSorted S T) = true := by
        cases h : hasKAP 3 (unionSorted S T)
        · exfalso; apply hne; unfold walshPerturbCoeff
          apply sumList_eq_zero; intro I hI; apply sumList_eq_zero; intro J hJ
          have hf : hasKAP 3 (unionSorted I J) = false := by
            cases h1 : hasKAP 3 (unionSorted I J)
            · rfl
            · exfalso
              have hm := hasKAP_mono (fun z hz => by
                rw [mem_unionSorted_iff] at hz ⊢
                rcases hz with h1' | h2'
                · exact Or.inl ((mem_powerList_iff.mp hI).subset h1')
                · exact Or.inr ((mem_powerList_iff.mp hJ).subset h2')) h1
              rw [hm] at h; cases h
          simp [hf]
        · rfl
      rw [hUT, hTfree] at hkapST; cases hkapST
    · omega
  have hcltT : (interSorted S T).length < T.length := by
    by_cases heq : (interSorted S T).length = T.length
    · exfalso
      have hsub : (interSorted T S).Sublist T := interSorted_sublist_left hTspec.2.1 hSspec.2.1
      have hIT : interSorted T S = T := hsub.eq_of_length (by rw [interSorted_comm]; exact heq)
      have hUS : unionSorted S T = S := by
        apply eq_of_pairwise_mem_iff (unionSorted_pairwise hSspec.2.1 hTspec.2.1) hSspec.2.1
        intro z; rw [mem_unionSorted_iff]
        constructor
        · rintro (hzS | hzT)
          · exact hzS
          · rw [← hIT] at hzT; exact ((mem_interSorted_iff hTspec.2.1 hSspec.2.1 z).mp hzT).2
        · exact Or.inl
      have hkapST : hasKAP 3 (unionSorted S T) = true := by
        cases h : hasKAP 3 (unionSorted S T)
        · exfalso; apply hne; unfold walshPerturbCoeff
          apply sumList_eq_zero; intro I hI; apply sumList_eq_zero; intro J hJ
          have hf : hasKAP 3 (unionSorted I J) = false := by
            cases h1 : hasKAP 3 (unionSorted I J)
            · rfl
            · exfalso
              have hm := hasKAP_mono (fun z hz => by
                rw [mem_unionSorted_iff] at hz ⊢
                rcases hz with h1' | h2'
                · exact Or.inl ((mem_powerList_iff.mp hI).subset h1')
                · exact Or.inr ((mem_powerList_iff.mp hJ).subset h2')) h1
              rw [hm] at h; cases h
          simp [hf]
        · rfl
      rw [hUS, hSfree] at hkapST; cases hkapST
    · omega
  have hs' : S.length = 0 ∨ S.length = 1 ∨ S.length = 2 ∨ S.length = 3 := by omega
  have hu' : T.length = 0 ∨ T.length = 1 ∨ T.length = 2 ∨ T.length = 3 := by omega
  have hc' : (interSorted S T).length = 0 ∨ (interSorted S T).length = 1 ∨
             (interSorted S T).length = 2 ∨ (interSorted S T).length = 3 := by omega
  rcases hs' with hs | hs | hs | hs <;>
    rcases hu' with hu | hu | hu | hu <;>
    rcases hc' with hc | hc | hc | hc <;>
    (rw [hs] at hsum hcltS ⊢; rw [hu] at hsum hcltT ⊢; rw [hc] at hsum hcltS hcltT ⊢; first | omega | decide)

/-- Block-level row-count bound: for EVERY `b < 13`, EVERY `N ≤ t^3`, and EVERY 3-AP-free `S ∈ B_3(N)`,
    the number of 3-AP-free `T ∈ B_3(N)` in block `b` with `walshPerturbCoeff 3 1 q S T ≠ 0` is
    at most `blockOutBound b t`! -/
theorem block_row_count_le {N t b : Nat} (hNt : N ≤ t ^ 3) (hb : b < 13) (q : Int)
    {S : List Nat} (hS : S ∈ subsetsLe N 3) (hSfree : hasKAP 3 S = false) :
    ((subsetsLe N 3).filter (fun T =>
      decide (hasKAP 3 T = false ∧ walshPerturbCoeff 3 1 q S T ≠ 0 ∧
        blockId S.length T.length (interSorted S T).length = b))).length ≤
    blockOutBound b t := by
  have hSspec := mem_subsetsLe_iff.mp hS
  have hfilt_nod := (subsetsLe_nodup N 3).filter
    (fun T => decide (hasKAP 3 T = false ∧ walshPerturbCoeff 3 1 q S T ≠ 0 ∧
      blockId S.length T.length (interSorted S T).length = b))
  have hshape : ∀ s u c : Nat, s ≤ 3 → u ≤ 3 → c ≤ 3 → blockId s u c = b →
      (b = 0 → s = 2 ∧ u = 2 ∧ c = 1) ∧
      (b = 1 → s = 3 ∧ u = 3 ∧ c = 2) ∧
      (b = 2 → s = 1 ∧ u = 2 ∧ c = 0) ∧
      (b = 3 → s = 2 ∧ u = 1 ∧ c = 0) ∧
      (b = 4 → s = 2 ∧ u = 3 ∧ c = 1) ∧
      (b = 5 → s = 3 ∧ u = 2 ∧ c = 1) ∧
      (b = 6 → s = 2 ∧ u = 2 ∧ c = 0) ∧
      (b = 7 → s = 3 ∧ u = 3 ∧ c = 1) ∧
      (b = 8 → s = 2 ∧ u = 3 ∧ c = 0) ∧
      (b = 9 → s = 3 ∧ u = 2 ∧ c = 0) ∧
      (b = 10 → s = 3 ∧ u = 3 ∧ c = 0) ∧
      (b = 11 → s = 1 ∧ u = 3 ∧ c = 0) ∧
      (b = 12 → s = 3 ∧ u = 1 ∧ c = 0) := by
    intro s u c hs hu hc hbeq
    have hs' : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
    have hu' : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by omega
    have hc' : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
    rcases hs' with rfl | rfl | rfl | rfl <;>
      rcases hu' with rfl | rfl | rfl | rfl <;>
      rcases hc' with rfl | rfl | rfl | rfl <;>
      (dsimp only [blockId] at hbeq; simp at hbeq; omega)
  have hb13 : b = 0 ∨ b = 1 ∨ b = 3 ∨ b = 5 ∨ b = 12 ∨ b = 2 ∨ b = 4 ∨ b = 6 ∨ b = 7 ∨ b = 9 ∨ b = 8 ∨ b = 10 ∨ b = 11 := by
    omega
  rcases hb13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  -- Cases 0, 1, 3, 5, 12: `|T \ S| = 1` → `candB1 S` (≤ 216)
  · apply Nat.le_trans (nodup_filter_length_le_list hfilt_nod (C := candB1 S) ?_) (candB1_length_le hSspec.1)
    intro T hT; rw [List.mem_filter, decide_eq_true_eq] at hT
    have hTspec := mem_subsetsLe_iff.mp hT.1
    have hsh := (hshape _ _ _ hSspec.1 hTspec.1 (Nat.le_trans (interSorted_length_le_left S T) hSspec.1) hT.2.2.2).1 rfl
    have hdl := diffSorted_length_eq hSspec.2.1 hTspec.2.1
    exact mem_candB1_of_diff1 hSspec.2.1 hTspec.2.1 hT.2.2.1 (by omega)
  · apply Nat.le_trans (nodup_filter_length_le_list hfilt_nod (C := candB1 S) ?_) (candB1_length_le hSspec.1)
    intro T hT; rw [List.mem_filter, decide_eq_true_eq] at hT
    have hTspec := mem_subsetsLe_iff.mp hT.1
    have hsh := (hshape _ _ _ hSspec.1 hTspec.1 (Nat.le_trans (interSorted_length_le_left S T) hSspec.1) hT.2.2.2).2.1 rfl
    have hdl := diffSorted_length_eq hSspec.2.1 hTspec.2.1
    exact mem_candB1_of_diff1 hSspec.2.1 hTspec.2.1 hT.2.2.1 (by omega)
  · apply Nat.le_trans (nodup_filter_length_le_list hfilt_nod (C := candB1 S) ?_) (candB1_length_le hSspec.1)
    intro T hT; rw [List.mem_filter, decide_eq_true_eq] at hT
    have hTspec := mem_subsetsLe_iff.mp hT.1
    have hsh := (hshape _ _ _ hSspec.1 hTspec.1 (Nat.le_trans (interSorted_length_le_left S T) hSspec.1) hT.2.2.2).2.2.2.1 rfl
    have hdl := diffSorted_length_eq hSspec.2.1 hTspec.2.1
    exact mem_candB1_of_diff1 hSspec.2.1 hTspec.2.1 hT.2.2.1 (by omega)
  · apply Nat.le_trans (nodup_filter_length_le_list hfilt_nod (C := candB1 S) ?_) (candB1_length_le hSspec.1)
    intro T hT; rw [List.mem_filter, decide_eq_true_eq] at hT
    have hTspec := mem_subsetsLe_iff.mp hT.1
    have hsh := (hshape _ _ _ hSspec.1 hTspec.1 (Nat.le_trans (interSorted_length_le_left S T) hSspec.1) hT.2.2.2).2.2.2.2.2.1 rfl
    have hdl := diffSorted_length_eq hSspec.2.1 hTspec.2.1
    exact mem_candB1_of_diff1 hSspec.2.1 hTspec.2.1 hT.2.2.1 (by omega)
  · apply Nat.le_trans (nodup_filter_length_le_list hfilt_nod (C := candB1 S) ?_) (candB1_length_le hSspec.1)
    intro T hT; rw [List.mem_filter, decide_eq_true_eq] at hT
    have hTspec := mem_subsetsLe_iff.mp hT.1
    have hsh := (hshape _ _ _ hSspec.1 hTspec.1 (Nat.le_trans (interSorted_length_le_left S T) hSspec.1) hT.2.2.2).2.2.2.2.2.2.2.2.2.2.2.2 rfl
    have hdl := diffSorted_length_eq hSspec.2.1 hTspec.2.1
    exact mem_candB1_of_diff1 hSspec.2.1 hTspec.2.1 hT.2.2.1 (by omega)
  -- Cases 2, 4: `|T \ S| = 2, |S| ≤ 2` → `candB2Lin N S` (≤ 108 * N ≤ 108 * t^3)
  · by_cases hS2 : S.length ≤ 2
    · apply Nat.le_trans (nodup_filter_length_le_list hfilt_nod (C := candB2Lin N S) ?_)
        (Nat.le_trans (candB2Lin_length_le N hS2) (Nat.mul_le_mul_left 108 hNt))
      intro T hT; rw [List.mem_filter, decide_eq_true_eq] at hT
      have hTspec := mem_subsetsLe_iff.mp hT.1
      have hsh := (hshape _ _ _ hSspec.1 hTspec.1 (Nat.le_trans (interSorted_length_le_left S T) hSspec.1) hT.2.2.2).2.2.1 rfl
      have hdl := diffSorted_length_eq hSspec.2.1 hTspec.2.1
      exact mem_candB2Lin_of_diff2 hSspec.2.1 hTspec.2.1 hTspec.2.2 hT.2.2.1 (by omega)
    · have hempty : ((subsetsLe N 3).filter (fun T =>
          decide (hasKAP 3 T = false ∧ walshPerturbCoeff 3 1 q S T ≠ 0 ∧
            blockId S.length T.length (interSorted S T).length = 2))).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro T hT hc; rw [decide_eq_true_eq] at hc
        have hTspec := mem_subsetsLe_iff.mp hT
        have hsh := (hshape _ _ _ hSspec.1 hTspec.1 (Nat.le_trans (interSorted_length_le_left S T) hSspec.1) hc.2.2).2.2.1 rfl
        omega
      rw [hempty]; exact Nat.zero_le _
  · by_cases hS2 : S.length ≤ 2
    · apply Nat.le_trans (nodup_filter_length_le_list hfilt_nod (C := candB2Lin N S) ?_)
        (Nat.le_trans (candB2Lin_length_le N hS2) (Nat.mul_le_mul_left 108 hNt))
      intro T hT; rw [List.mem_filter, decide_eq_true_eq] at hT
      have hTspec := mem_subsetsLe_iff.mp hT.1
      have hsh := (hshape _ _ _ hSspec.1 hTspec.1 (Nat.le_trans (interSorted_length_le_left S T) hSspec.1) hT.2.2.2).2.2.2.2.1 rfl
      have hdl := diffSorted_length_eq hSspec.2.1 hTspec.2.1
      exact mem_candB2Lin_of_diff2 hSspec.2.1 hTspec.2.1 hTspec.2.2 hT.2.2.1 (by omega)
    · have hempty : ((subsetsLe N 3).filter (fun T =>
          decide (hasKAP 3 T = false ∧ walshPerturbCoeff 3 1 q S T ≠ 0 ∧
            blockId S.length T.length (interSorted S T).length = 4))).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro T hT hc; rw [decide_eq_true_eq] at hc
        have hTspec := mem_subsetsLe_iff.mp hT
        have hsh := (hshape _ _ _ hSspec.1 hTspec.1 (Nat.le_trans (interSorted_length_le_left S T) hSspec.1) hc.2.2).2.2.2.2.1 rfl
        omega
      rw [hempty]; exact Nat.zero_le _
  -- Cases 6, 7, 9: `|T \ S| = 2, |S \ T| ≥ 2` → `candB2Const S` (≤ 12960)
  · apply Nat.le_trans (nodup_filter_length_le_list hfilt_nod (C := candB2Const S) ?_) (candB2Const_length_le hSspec.1)
    intro T hT; rw [List.mem_filter, decide_eq_true_eq] at hT
    have hTspec := mem_subsetsLe_iff.mp hT.1
    have hsh := (hshape _ _ _ hSspec.1 hTspec.1 (Nat.le_trans (interSorted_length_le_left S T) hSspec.1) hT.2.2.2).2.2.2.2.2.2.1 rfl
    have hdlT := diffSorted_length_eq hSspec.2.1 hTspec.2.1
    have hdlS := diffSorted_length_eq hTspec.2.1 hSspec.2.1
    rw [interSorted_comm T S] at hdlS
    exact mem_candB2Const_of_diff2_ge2 hSspec.2.1 hTspec.2.1 hSfree hT.2.2.1 (by omega) (by omega)
  · apply Nat.le_trans (nodup_filter_length_le_list hfilt_nod (C := candB2Const S) ?_) (candB2Const_length_le hSspec.1)
    intro T hT; rw [List.mem_filter, decide_eq_true_eq] at hT
    have hTspec := mem_subsetsLe_iff.mp hT.1
    have hsh := (hshape _ _ _ hSspec.1 hTspec.1 (Nat.le_trans (interSorted_length_le_left S T) hSspec.1) hT.2.2.2).2.2.2.2.2.2.2.1 rfl
    have hdlT := diffSorted_length_eq hSspec.2.1 hTspec.2.1
    have hdlS := diffSorted_length_eq hTspec.2.1 hSspec.2.1
    rw [interSorted_comm T S] at hdlS
    exact mem_candB2Const_of_diff2_ge2 hSspec.2.1 hTspec.2.1 hSfree hT.2.2.1 (by omega) (by omega)
  · apply Nat.le_trans (nodup_filter_length_le_list hfilt_nod (C := candB2Const S) ?_) (candB2Const_length_le hSspec.1)
    intro T hT; rw [List.mem_filter, decide_eq_true_eq] at hT
    have hTspec := mem_subsetsLe_iff.mp hT.1
    have hsh := (hshape _ _ _ hSspec.1 hTspec.1 (Nat.le_trans (interSorted_length_le_left S T) hSspec.1) hT.2.2.2).2.2.2.2.2.2.2.2.2.1 rfl
    have hdlT := diffSorted_length_eq hSspec.2.1 hTspec.2.1
    have hdlS := diffSorted_length_eq hTspec.2.1 hSspec.2.1
    rw [interSorted_comm T S] at hdlS
    exact mem_candB2Const_of_diff2_ge2 hSspec.2.1 hTspec.2.1 hSfree hT.2.2.1 (by omega) (by omega)
  -- Cases 8, 10, 11: `|T \ S| = 3` → `candB3Lin N S` (≤ 3924 * N ≤ 3924 * t^3)
  · apply Nat.le_trans (nodup_filter_length_le_list hfilt_nod (C := candB3Lin N S) ?_)
      (Nat.le_trans (candB3Lin_length_le N hSspec.1) (Nat.mul_le_mul_left 3924 hNt))
    intro T hT; rw [List.mem_filter, decide_eq_true_eq] at hT
    have hTspec := mem_subsetsLe_iff.mp hT.1
    have hsh := (hshape _ _ _ hSspec.1 hTspec.1 (Nat.le_trans (interSorted_length_le_left S T) hSspec.1) hT.2.2.2).2.2.2.2.2.2.2.2.1 rfl
    exact mem_candB3Lin_of_diff3 hSspec.2.1 hTspec.2.1 hTspec.2.2 hT.2.1 hT.2.2.1 hsh.2.1 hsh.2.2
  · apply Nat.le_trans (nodup_filter_length_le_list hfilt_nod (C := candB3Lin N S) ?_)
      (Nat.le_trans (candB3Lin_length_le N hSspec.1) (Nat.mul_le_mul_left 3924 hNt))
    intro T hT; rw [List.mem_filter, decide_eq_true_eq] at hT
    have hTspec := mem_subsetsLe_iff.mp hT.1
    have hsh := (hshape _ _ _ hSspec.1 hTspec.1 (Nat.le_trans (interSorted_length_le_left S T) hSspec.1) hT.2.2.2).2.2.2.2.2.2.2.2.2.2.1 rfl
    exact mem_candB3Lin_of_diff3 hSspec.2.1 hTspec.2.1 hTspec.2.2 hT.2.1 hT.2.2.1 hsh.2.1 hsh.2.2
  · apply Nat.le_trans (nodup_filter_length_le_list hfilt_nod (C := candB3Lin N S) ?_)
      (Nat.le_trans (candB3Lin_length_le N hSspec.1) (Nat.mul_le_mul_left 3924 hNt))
    intro T hT; rw [List.mem_filter, decide_eq_true_eq] at hT
    have hTspec := mem_subsetsLe_iff.mp hT.1
    have hsh := (hshape _ _ _ hSspec.1 hTspec.1 (Nat.le_trans (interSorted_length_le_left S T) hSspec.1) hT.2.2.2).2.2.2.2.2.2.2.2.2.2.2.1 rfl
    exact mem_candB3Lin_of_diff3 hSspec.2.1 hTspec.2.1 hTspec.2.2 hT.2.1 hT.2.2.1 hsh.2.1 hsh.2.2

/-- Exact block slack inequality: for EVERY `b < 13` and `t ≥ 1`, with `q = 1500000 * t`,
    `13^2 * 512^2 * blockOutBound b t * blockOutBound (blockDual b) t ≤ q ^ (s + u - 2*c)`! -/
theorem block_amgm_ineq {s u c t : Nat} (hs : s ≤ 3) (hu : u ≤ 3) (hc : c ≤ 3) (ht : 1 ≤ t)
    (hb : blockId s u c < 13) :
    (13 : Int) * (512 : Int) * (13 * 512) *
      ((blockOutBound (blockId s u c) t : Int) * (blockOutBound (blockDual (blockId s u c)) t : Int)) ≤
    ((1500000 * t : Nat) : Int) ^ (s + u - 2 * c) := by
  have hQ : ((1500000 * t : Nat) : Int) = (1500000 : Int) * (t : Int) := Int.natCast_mul 1500000 t
  have htI : (1 : Int) ≤ (t : Int) := by omega
  have ht2 : (1 : Int) ≤ (t : Int) ^ 2 := by
    have := int_pow_le_pow_of_le (a := 1) (b := (t : Int)) (by omega) htI 2
    simpa [Int.one_pow] using this
  have ht3 : (1 : Int) ≤ (t : Int) ^ 3 := by
    have := int_pow_le_pow_of_le (a := 1) (b := (t : Int)) (by omega) htI 3
    simpa [Int.one_pow] using this
  have ht3_4 : (t : Int) ^ 3 ≤ (t : Int) ^ 4 := int_pow_le_pow_right htI (by omega)
  have ht4 : (1 : Int) ≤ (t : Int) ^ 4 := by
    have := int_pow_le_pow_of_le (a := 1) (b := (t : Int)) (by omega) htI 4
    simpa [Int.one_pow] using this
  have ht5 : (t : Int) ^ 3 ≤ (t : Int) ^ 5 := int_pow_le_pow_right htI (by omega)
  have ht6 : (t : Int) ^ 3 * (t : Int) ^ 3 = (t : Int) ^ 6 := (Int.pow_add (t : Int) 3 3).symm
  have ht6_nn : (0 : Int) ≤ (t : Int) ^ 6 := int_pow_nonneg (by omega) 6
  have h3924 : (3924 : Int) * (t : Int) ^ 3 * (3924 * (t : Int) ^ 3) = (3924 * 3924) * (t : Int) ^ 6 := by
    rw [← ht6]; ac_rfl
  have hs' : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
  have hu' : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by omega
  have hc' : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  rcases hs' with rfl | rfl | rfl | rfl <;>
    rcases hu' with rfl | rfl | rfl | rfl <;>
    rcases hc' with rfl | rfl | rfl | rfl <;>
    first
    | (simp [blockId] at hb; done)
    | (simp [blockId, blockDual, blockOutBound, hQ, Int.mul_pow]
       try rw [h3924]
       omega)

/-! ## Section 4. Main Theorem: Unconditional All-`N` Order-3 Lasserre Barrier on `H_3(N)` -/

/-- **MAIN THEOREM (UNCONDITIONAL ALL-`N` ORDER-3 LASSERRE / DEGREE-6 SoS BARRIER ON `H_3(N)`):**
    For EVERY `N, t : Nat` with `1 ≤ t` and `N ≤ t^3`, the truncated Bernoulli pseudodistribution
    `muTrunc 3 3 1 (1500000 * t)` is a valid nonnegative Order-3 Lasserre point on `H_3(N)` at
    scale `D = (1 + 1500000 * t)^6`, proving:
      `L_3(H_3(N)) ≥ L_3^+(H_3(N)) ≥ N / (1 + 1500000 * t)`! -/
theorem lasserre3_H3_two_thirds_all_N (N t : Nat) (ht : 1 ≤ t) (hNt : N ≤ t ^ 3) :
    FeasibleLasserrePos 3 3 N ((1 + 1500000 * t) ^ 6) (muTrunc 3 3 1 ((1500000 * t : Nat) : Int)) ∧
    ((1 : Int) + ((1500000 * t : Nat) : Int)) *
        sumObjLasserre N (muTrunc 3 3 1 ((1500000 * t : Nat) : Int)) =
      (N : Int) * (((1 + 1500000 * t) ^ 6 : Nat) : Int) := by
  let Q : Nat := 1500000 * t
  let qI : Int := (Q : Int)
  let D : Nat := (1 + Q) ^ 6
  have hQpos : 1 ≤ Q := by omega
  have hDpos : 0 < D := Nat.pow_pos (by omega)
  have hmu_nn : ∀ U, 0 ≤ muTrunc 3 3 (1 : Int) qI U := by
    intro U; unfold muTrunc muBern
    split
    · exact Int.le_refl 0
    · exact Int.mul_nonneg (int_pow_nonneg (by omega) _) (int_pow_nonneg (by omega) _)
  have hnorm : muTrunc 3 3 (1 : Int) qI [] = (D : Int) := by
    have hno : hasKAP 3 [] = false := hasKAP_false_of_length_lt List.Pairwise.nil (by simp)
    unfold muTrunc muBern
    simp only [hno, Bool.false_eq_true, ite_false, List.length_nil, Int.pow_zero, Int.one_mul, Nat.sub_zero]
    change (1 + qI) ^ 6 = (((1 + Q) ^ 6 : Nat) : Int)
    have hcast : (1 : Int) + qI = ((1 + Q : Nat) : Int) := by omega
    rw [hcast, Int.natCast_pow]
  have hobj : ((1 : Int) + qI) * sumObjLasserre N (muTrunc 3 3 (1 : Int) qI) = (N : Int) * (D : Int) := by
    unfold sumObjLasserre
    have h1 : ∀ i ∈ List.range N, muTrunc 3 3 (1 : Int) qI [i] = (1 + qI) ^ 5 := by
      intro i _
      have hno : hasKAP 3 [i] = false := hasKAP_false_of_length_lt (List.pairwise_singleton _ _) (by simp)
      unfold muTrunc muBern; simp [hno, Int.one_pow]
    rw [sumList_congr h1, sumList_const, List.length_range]
    have hpow : (1 + qI) * (1 + qI) ^ 5 = (D : Int) := by
      change (1 + qI) * (1 + qI) ^ 5 = (((1 + Q) ^ 6 : Nat) : Int)
      have hcast : (((1 + Q) ^ 6 : Nat) : Int) = (1 + qI) ^ 6 := by
        rw [Int.natCast_pow, Int.natCast_add]; rfl
      rw [hcast]
      calc (1 + qI) * (1 + qI) ^ 5 = (1 + qI) ^ 5 * (1 + qI) := Int.mul_comm _ _
        _ = (1 + qI) ^ 6 := (Int.pow_succ (1 + qI) 5).symm
    calc (1 + qI) * ((N : Int) * (1 + qI) ^ 5) = (N : Int) * ((1 + qI) * (1 + qI) ^ 5) := by ac_rfl
      _ = (N : Int) * (D : Int) := by rw [hpow]
  refine ⟨⟨⟨hDpos, hnorm, ?_, ?_⟩, hmu_nn⟩, hobj⟩
  · intro U _ _ _ hkap; unfold muTrunc; simp [hkap]
  · intro v
    -- Step 1: Zero out `v` on every 3-AP row (`v' I = if hasKAP 3 I then 0 else v I`) without changing `quadLasserre`!
    let v' (I : List Nat) : Int := if hasKAP 3 I then 0 else v I
    have hv'_eq : quadLasserre 3 N (muTrunc 3 3 1 qI) v = quadLasserre 3 N (muTrunc 3 3 1 qI) v' := by
      unfold quadLasserre
      apply sumList_congr; intro I _
      apply sumList_congr; intro J _
      by_cases hI : hasKAP 3 I = true
      · have hIJ : hasKAP 3 (unionSorted I J) = true :=
          hasKAP_mono (fun z hz => (mem_unionSorted_iff I J z).mpr (Or.inl hz)) hI
        unfold muTrunc; simp [hIJ]
      · by_cases hJ : hasKAP 3 J = true
        · have hIJ : hasKAP 3 (unionSorted I J) = true :=
            hasKAP_mono (fun z hz => (mem_unionSorted_iff I J z).mpr (Or.inr hz)) hJ
          unfold muTrunc; simp [hIJ]
        · simp [v', hI, hJ]
    rw [hv'_eq]
    -- Step 2: Decompose `quadLasserre(muTrunc) = ∑ q^|S| w_S^2 - ∑ C(S, T) w_S w_T`.
    have hdecomp : quadLasserre 3 N (muTrunc 3 3 1 qI) v' =
        quadLasserre 3 N (muBern 3 1 qI) v' - quadLasserre 3 N (deltaTrunc 3 3 1 qI) v' := by
      unfold quadLasserre; rw [← sumList_sub]; apply sumList_congr; intro I _
      rw [← sumList_sub]; apply sumList_congr; intro J _
      unfold muTrunc muBern deltaTrunc
      by_cases hkap : hasKAP 3 (unionSorted I J) = true <;> simp [hkap]
    rw [hdecomp, bern_walsh_diag, walsh_perturbation_identity]
    let w (S : List Nat) : Int := vHat 3 N 1 qI v' S
    let C (S T : List Nat) : Int := walshPerturbCoeff 3 1 qI S T
    -- Key step: `w S = 0` for EVERY 3-AP `S ∈ B_3(N)`!
    have hw_zero_of_ap : ∀ S ∈ subsetsLe N 3, hasKAP 3 S = true → w S = 0 := by
      intro S hS hkap
      have hSspec := mem_subsetsLe_iff.mp hS
      have hSlen3 : S.length = 3 := by
        cases hlt : decide (S.length < 3)
        · have : ¬ S.length < 3 := of_decide_eq_false hlt; omega
        · exfalso
          have hf := hasKAP_false_of_length_lt (k := 3) hSspec.2.1 (of_decide_eq_true hlt)
          rw [hf] at hkap; cases hkap
      change vHat 3 N 1 qI v' S = 0
      rw [vHat_top_level 1 qI v' hS hSlen3]
      simp [v', hkap]
    have hdiag : sumList (subsetsLe N 3) (fun S => (1 * qI) ^ S.length * (w S * w S)) =
        sumList (subsetsLe N 3) (fun S => qI ^ S.length * (w S * w S)) := by
      apply sumList_congr; intro S _; rw [Int.one_mul]
    rw [hdiag]
    -- Step 3: Split `∑_{S, T} C(S, T) w S w T` into the 13 active blocks `b = 0..12`!
    let inBlock (b : Nat) (S T : List Nat) : Bool :=
      decide (hasKAP 3 S = false ∧ hasKAP 3 T = false ∧ C S T ≠ 0 ∧
        blockId S.length T.length (interSorted S T).length = b)
    have hsplit13 :
        sumList (subsetsLe N 3) (fun S => sumList (subsetsLe N 3) (fun T => C S T * w S * w T)) =
        sumList (List.range 13) (fun b =>
          sumList (subsetsLe N 3) (fun S =>
            sumList (subsetsLe N 3) (fun T => if inBlock b S T then C S T * w S * w T else 0))) := by
      symm
      rw [sumList_swap]
      apply sumList_congr; intro S hS
      rw [sumList_swap]
      apply sumList_congr; intro T hT
      symm
      by_cases hact : hasKAP 3 S = false ∧ hasKAP 3 T = false ∧ C S T ≠ 0
      · have hblt : blockId S.length T.length (interSorted S T).length < 13 :=
          blockId_lt_13_of_active hS hT hact.1 hact.2.1 hact.2.2
        have hcongr : ∀ b ∈ List.range 13,
            (if inBlock b S T then C S T * w S * w T else 0) =
            (if b = blockId S.length T.length (interSorted S T).length then C S T * w S * w T else 0) := by
          intro b _
          by_cases heq : b = blockId S.length T.length (interSorted S T).length
          · subst heq; simp [inBlock, hact]
          · have hne' : blockId S.length T.length (interSorted S T).length ≠ b := fun h => heq h.symm
            simp [inBlock, hact, heq, hne']
        have hnod13 : (List.range 13).Nodup := by decide
        rw [sumList_congr hcongr, sumList_single_of_nodup hnod13 (List.mem_range.mpr hblt)]
      · have hlhs0 : C S T * w S * w T = 0 := by
          cases h1 : hasKAP 3 S
          · cases h2 : hasKAP 3 T
            · have hC0 : C S T = 0 := by
                by_cases hc : C S T = 0; exact hc; exact False.elim (hact ⟨h1, h2, hc⟩)
              simp [hC0]
            · rw [hw_zero_of_ap T hT h2]; simp
          · rw [hw_zero_of_ap S hS h1]; simp
        rw [hlhs0]; symm
        apply sumList_eq_zero; intro b _
        have hfb : inBlock b S T = false := by
          simp only [inBlock, decide_eq_false_iff_not]
          intro h; exact hact ⟨h.1, h.2.1, h.2.2.1⟩
        simp [hfb]
    -- Step 4: Bound EACH block `b < 13` by `(1 / 13) * ∑_S qI^|S| w_S^2` (exact integer factor `26`)!
    have hblock_le : ∀ b ∈ List.range 13,
        (26 : Int) * sumList (subsetsLe N 3) (fun S =>
          sumList (subsetsLe N 3) (fun T => if inBlock b S T then C S T * w S * w T else 0)) ≤
        (2 : Int) * sumList (subsetsLe N 3) (fun S => qI ^ S.length * (w S * w S)) := by
      intro b hb_mem
      have hb : b < 13 := List.mem_range.mp hb_mem
      let D1 : Nat := blockOutBound b t
      let D2 : Nat := blockOutBound (blockDual b) t
      have hD1pos : 1 ≤ D1 := blockOutBound_pos b t ht
      have hD2pos : 1 ≤ D2 := blockOutBound_pos (blockDual b) t ht
      have hpt : ∀ S ∈ subsetsLe N 3, ∀ T ∈ subsetsLe N 3,
          (26 : Int) * (D1 : Int) * (D2 : Int) * (if inBlock b S T then C S T * w S * w T else 0) ≤
          if inBlock b S T then
            (D2 : Int) * (qI ^ S.length * (w S * w S)) + (D1 : Int) * (qI ^ T.length * (w T * w T))
          else 0 := by
        intro S hS T hT
        by_cases hin : inBlock b S T = true
        · simp only [hin, ite_true]
          simp only [inBlock, decide_eq_true_eq] at hin
          rcases hin with ⟨hSf, hTf, hCne, hbeq⟩
          have hSspec := mem_subsetsLe_iff.mp hS
          have hTspec := mem_subsetsLe_iff.mp hT
          let c := (interSorted S T).length
          have hc_le : c ≤ 3 := Nat.le_trans (interSorted_length_le_left S T) hSspec.1
          have habs := walshPerturbCoeff_abs_bound (k := 3) (r := 3) (q := qI) (by omega)
            hSspec.2.1 hTspec.2.1 hSspec.1 hTspec.1
          have hC_sq : ((13 : Int) * (D1 : Int) * (D2 : Int) * C S T) *
                       ((13 : Int) * (D1 : Int) * (D2 : Int) * C S T) ≤
                       ((D2 : Int) * qI ^ S.length) * ((D1 : Int) * qI ^ T.length) := by
            have hbound1 : -((13 : Int) * (D1 : Int) * (D2 : Int) * ((8 : Int) ^ 3 * qI ^ c)) ≤
                (13 : Int) * (D1 : Int) * (D2 : Int) * C S T ∧
                (13 : Int) * (D1 : Int) * (D2 : Int) * C S T ≤
                (13 : Int) * (D1 : Int) * (D2 : Int) * ((8 : Int) ^ 3 * qI ^ c) := by
              have hnn : (0 : Int) ≤ (13 : Int) * (D1 : Int) * (D2 : Int) := by
                exact Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.natCast_nonneg D1)) (Int.natCast_nonneg D2)
              have hlo := Int.mul_le_mul_of_nonneg_left habs.1 hnn
              have hhi := Int.mul_le_mul_of_nonneg_left habs.2 hnn
              rw [Int.mul_neg] at hlo
              exact ⟨hlo, hhi⟩
            have hsq1 : ((13 : Int) * (D1 : Int) * (D2 : Int) * C S T) *
                        ((13 : Int) * (D1 : Int) * (D2 : Int) * C S T) ≤
                        ((13 : Int) * (D1 : Int) * (D2 : Int) * ((8 : Int) ^ 3 * qI ^ c)) *
                        ((13 : Int) * (D1 : Int) * (D2 : Int) * ((8 : Int) ^ 3 * qI ^ c)) := by
              let X := (13 : Int) * (D1 : Int) * (D2 : Int) * C S T
              let B := (13 : Int) * (D1 : Int) * (D2 : Int) * ((8 : Int) ^ 3 * qI ^ c)
              have hdiff : 0 ≤ (B - X) * (B + X) := Int.mul_nonneg (by omega) (by omega)
              have hexp : (B - X) * (B + X) = B * B - X * X := by
                rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm B X]; omega
              change X * X ≤ B * B; omega
            have ham := block_amgm_ineq hSspec.1 hTspec.1 hc_le ht (by rw [hbeq]; exact hb)
            rw [hbeq] at ham
            have h2c_le : 2 * c ≤ S.length + T.length := by
              have h1 := interSorted_length_le_left S T
              have h2 : c ≤ T.length := by
                change (interSorted S T).length ≤ T.length
                rw [interSorted_comm]; exact interSorted_length_le_left T S
              omega
            have hq_split : qI ^ c * qI ^ c * qI ^ (S.length + T.length - 2 * c) =
                qI ^ S.length * qI ^ T.length := by
              rw [← Int.pow_add, ← Int.pow_add, ← Int.pow_add]
              congr 1; omega
            have hfac_nn : (0 : Int) ≤ (D1 : Int) * (D2 : Int) * (qI ^ c * qI ^ c) :=
              Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg D1) (Int.natCast_nonneg D2))
                (Int.mul_nonneg (int_pow_nonneg (by omega) c) (int_pow_nonneg (by omega) c))
            have hmul := Int.mul_le_mul_of_nonneg_right ham hfac_nn
            have h512 : (8 : Int) ^ 3 = 512 := rfl
            have hlhs_eq :
                ((13 : Int) * (D1 : Int) * (D2 : Int) * ((8 : Int) ^ 3 * qI ^ c)) *
                ((13 : Int) * (D1 : Int) * (D2 : Int) * ((8 : Int) ^ 3 * qI ^ c)) =
                ((13 : Int) * 512 * (13 * 512) * ((D1 : Int) * (D2 : Int))) *
                ((D1 : Int) * (D2 : Int) * (qI ^ c * qI ^ c)) := by rw [h512]; ac_rfl
            have hrhs_eq :
                qI ^ (S.length + T.length - 2 * c) * ((D1 : Int) * (D2 : Int) * (qI ^ c * qI ^ c)) =
                ((D2 : Int) * qI ^ S.length) * ((D1 : Int) * qI ^ T.length) := by
              calc qI ^ (S.length + T.length - 2 * c) * ((D1 : Int) * (D2 : Int) * (qI ^ c * qI ^ c))
                = (D2 : Int) * (D1 : Int) * (qI ^ c * qI ^ c * qI ^ (S.length + T.length - 2 * c)) := by ac_rfl
                _ = (D2 : Int) * (D1 : Int) * (qI ^ S.length * qI ^ T.length) := by rw [hq_split]
                _ = ((D2 : Int) * qI ^ S.length) * ((D1 : Int) * qI ^ T.length) := by ac_rfl
            rw [hlhs_eq] at hsq1
            exact Int.le_trans hsq1 (by rw [← hrhs_eq]; exact hmul)
          have hApos : 0 < (D2 : Int) * qI ^ S.length := by
            have hqpos : 0 < qI ^ S.length := by
              have := int_pow_le_pow_of_le (a := 1) (b := qI) (by omega) (by omega) S.length
              simp [Int.one_pow] at this; omega
            exact Int.mul_pos (by omega) hqpos
          have hamgm := two_mul_le_weighted_sq hApos hC_sq (w S) (w T)
          have hl : (26 : Int) * (D1 : Int) * (D2 : Int) * (C S T * w S * w T) =
              2 * ((13 : Int) * (D1 : Int) * (D2 : Int) * C S T) * w S * w T := by
            have h26 : (26 : Int) = 2 * 13 := rfl
            rw [h26]; ac_rfl
          have hr : (D2 : Int) * qI ^ S.length * (w S * w S) + (D1 : Int) * qI ^ T.length * (w T * w T) =
              (D2 : Int) * (qI ^ S.length * (w S * w S)) + (D1 : Int) * (qI ^ T.length * (w T * w T)) := by
            rw [Int.mul_assoc, Int.mul_assoc]
          rw [hl, ← hr]; exact hamgm
        · simp [hin]
      have hsum_pt :
          (26 : Int) * (D1 : Int) * (D2 : Int) *
            sumList (subsetsLe N 3) (fun S =>
              sumList (subsetsLe N 3) (fun T => if inBlock b S T then C S T * w S * w T else 0)) ≤
          sumList (subsetsLe N 3) (fun S =>
            sumList (subsetsLe N 3) (fun T =>
              if inBlock b S T then
                (D2 : Int) * (qI ^ S.length * (w S * w S)) + (D1 : Int) * (qI ^ T.length * (w T * w T))
              else 0)) := by
        rw [← sumList_mul_left]
        apply sumList_le; intro S hS
        rw [← sumList_mul_left]
        apply sumList_le; intro T hT
        exact hpt S hS T hT
      have hrhs_split :
          sumList (subsetsLe N 3) (fun S =>
            sumList (subsetsLe N 3) (fun T =>
              if inBlock b S T then
                (D2 : Int) * (qI ^ S.length * (w S * w S)) + (D1 : Int) * (qI ^ T.length * (w T * w T))
              else 0)) =
          (D2 : Int) * sumList (subsetsLe N 3) (fun S =>
            (((subsetsLe N 3).filter (fun T => inBlock b S T)).length : Int) * (qI ^ S.length * (w S * w S))) +
          (D1 : Int) * sumList (subsetsLe N 3) (fun T =>
            (((subsetsLe N 3).filter (fun S => inBlock b S T)).length : Int) * (qI ^ T.length * (w T * w T))) := by
        have h1 : ∀ S ∈ subsetsLe N 3,
            sumList (subsetsLe N 3) (fun T =>
              if inBlock b S T then
                (D2 : Int) * (qI ^ S.length * (w S * w S)) + (D1 : Int) * (qI ^ T.length * (w T * w T))
              else 0) =
            (D2 : Int) * sumList (subsetsLe N 3) (fun T =>
              if inBlock b S T then qI ^ S.length * (w S * w S) else 0) +
            (D1 : Int) * sumList (subsetsLe N 3) (fun T =>
              if inBlock b S T then qI ^ T.length * (w T * w T) else 0) := by
          intro S _
          rw [← sumList_mul_left, ← sumList_mul_left, ← sumList_add]
          apply sumList_congr; intro T _
          split <;> simp
        rw [sumList_congr h1, sumList_add, sumList_mul_left, sumList_mul_left]
        congr 1
        · congr 1; apply sumList_congr; intro S _
          rw [← sumList_filter_indicator, sumList_const]
        · congr 1; rw [sumList_swap]
          apply sumList_congr; intro T _
          rw [← sumList_filter_indicator, sumList_const]
      have hcnt1 : ∀ S ∈ subsetsLe N 3,
          ((subsetsLe N 3).filter (fun T => inBlock b S T)).length ≤ D1 := by
        intro S hS
        by_cases hSf : hasKAP 3 S = false
        · have heq : (subsetsLe N 3).filter (fun T => inBlock b S T) =
              (subsetsLe N 3).filter (fun T => decide (hasKAP 3 T = false ∧ C S T ≠ 0 ∧
                blockId S.length T.length (interSorted S T).length = b)) := by
            congr 1; funext T; simp [inBlock, hSf]
          rw [heq]; exact block_row_count_le hNt hb qI hS hSf
        · have hempty : ((subsetsLe N 3).filter (fun T => inBlock b S T)).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro T _ hc; simp only [inBlock, decide_eq_true_eq] at hc; exact hSf hc.1
          rw [hempty]; exact Nat.zero_le _
      have hcnt2 : ∀ T ∈ subsetsLe N 3,
          ((subsetsLe N 3).filter (fun S => inBlock b S T)).length ≤ D2 := by
        intro T hT
        by_cases hTf : hasKAP 3 T = false
        · have hdual_lt : blockDual b < 13 := by
            have : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨
                   b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 ∨ b = 11 ∨ b = 12 := by omega
            rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          have hTspec := mem_subsetsLe_iff.mp hT
          have heq : (subsetsLe N 3).filter (fun S => inBlock b S T) =
              (subsetsLe N 3).filter (fun S => decide (hasKAP 3 S = false ∧ C T S ≠ 0 ∧
                blockId T.length S.length (interSorted T S).length = blockDual b)) := by
            apply List.filter_congr; intro S hS
            have hSspec := mem_subsetsLe_iff.mp hS
            have hcs : C S T = C T S := walshPerturbCoeff_symm 3 1 qI S T
            have hswap := blockId_swap S.length T.length (interSorted S T).length
              hSspec.1 hTspec.1 (Nat.le_trans (interSorted_length_le_left S T) hSspec.1)
            have hinv : ∀ x < 13, blockDual (blockDual x) = x := by
              intro x hx
              have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨
                     x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 := by omega
              rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            simp only [inBlock, hTf, true_and, hcs, interSorted_comm T S, hswap]
            rw [decide_eq_decide]
            constructor
            · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by rw [h3]⟩
            · rintro ⟨h1, h2, h3⟩
              refine ⟨h1, h2, ?_⟩
              have hlt13 : blockId S.length T.length (interSorted S T).length < 13 :=
                blockId_lt_13_of_active (q := qI) hS hT h1 hTf (by change C S T ≠ 0; rwa [hcs])
              have := congrArg blockDual h3
              rw [hinv _ hlt13, hinv _ hb] at this
              exact this
          rw [heq]; exact block_row_count_le hNt hdual_lt qI hT hTf
        · have hempty : ((subsetsLe N 3).filter (fun S => inBlock b S T)).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro S _ hc; simp only [inBlock, decide_eq_true_eq] at hc; exact hTf hc.2.1
          rw [hempty]; exact Nat.zero_le _
      have hrhs_bound1 :
          sumList (subsetsLe N 3) (fun S =>
            (((subsetsLe N 3).filter (fun T => inBlock b S T)).length : Int) * (qI ^ S.length * (w S * w S))) ≤
          (D1 : Int) * sumList (subsetsLe N 3) (fun S => qI ^ S.length * (w S * w S)) := by
        rw [← sumList_mul_left]
        apply sumList_le; intro S hS
        exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (hcnt1 S hS))
          (Int.mul_nonneg (int_pow_nonneg (by omega) _) (sq_nonneg _))
      have hrhs_bound2 :
          sumList (subsetsLe N 3) (fun T =>
            (((subsetsLe N 3).filter (fun S => inBlock b S T)).length : Int) * (qI ^ T.length * (w T * w T))) ≤
          (D2 : Int) * sumList (subsetsLe N 3) (fun T => qI ^ T.length * (w T * w T)) := by
        rw [← sumList_mul_left]
        apply sumList_le; intro T hT
        exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (hcnt2 T hT))
          (Int.mul_nonneg (int_pow_nonneg (by omega) _) (sq_nonneg _))
      have htot :
          ((D1 : Int) * (D2 : Int)) *
            ((26 : Int) * sumList (subsetsLe N 3) (fun S =>
              sumList (subsetsLe N 3) (fun T => if inBlock b S T then C S T * w S * w T else 0))) ≤
          ((D1 : Int) * (D2 : Int)) *
            ((2 : Int) * sumList (subsetsLe N 3) (fun S => qI ^ S.length * (w S * w S))) := by
        have hm1 := Int.mul_le_mul_of_nonneg_left hrhs_bound1 (Int.natCast_nonneg D2)
        have hm2 := Int.mul_le_mul_of_nonneg_left hrhs_bound2 (Int.natCast_nonneg D1)
        rw [hrhs_split] at hsum_pt
        have hL : ((D1 : Int) * (D2 : Int)) * ((26 : Int) * sumList (subsetsLe N 3) (fun S =>
            sumList (subsetsLe N 3) (fun T => if inBlock b S T then C S T * w S * w T else 0))) =
            (26 : Int) * (D1 : Int) * (D2 : Int) * sumList (subsetsLe N 3) (fun S =>
              sumList (subsetsLe N 3) (fun T => if inBlock b S T then C S T * w S * w T else 0)) := by ac_rfl
        have hR : (D2 : Int) * ((D1 : Int) * sumList (subsetsLe N 3) (fun S => qI ^ S.length * (w S * w S))) +
            (D1 : Int) * ((D2 : Int) * sumList (subsetsLe N 3) (fun S => qI ^ S.length * (w S * w S))) =
            ((D1 : Int) * (D2 : Int)) * ((2 : Int) * sumList (subsetsLe N 3) (fun S => qI ^ S.length * (w S * w S))) := by
          have h2 : (2 : Int) = 1 + 1 := rfl
          rw [h2, Int.add_mul, Int.one_mul, Int.mul_add]
          have hc1 : (D2 : Int) * ((D1 : Int) * sumList (subsetsLe N 3) (fun S => qI ^ S.length * (w S * w S))) =
              (D1 : Int) * (D2 : Int) * sumList (subsetsLe N 3) (fun S => qI ^ S.length * (w S * w S)) := by ac_rfl
          have hc2 : (D1 : Int) * ((D2 : Int) * sumList (subsetsLe N 3) (fun S => qI ^ S.length * (w S * w S))) =
              (D1 : Int) * (D2 : Int) * sumList (subsetsLe N 3) (fun S => qI ^ S.length * (w S * w S)) := by ac_rfl
          rw [hc1, hc2]
        omega
      have hDpos : (0 : Int) < (D1 : Int) * (D2 : Int) := Int.mul_pos (by omega) (by omega)
      by_cases hlt : (2 : Int) * sumList (subsetsLe N 3) (fun S => qI ^ S.length * (w S * w S)) <
          (26 : Int) * sumList (subsetsLe N 3) (fun S =>
            sumList (subsetsLe N 3) (fun T => if inBlock b S T then C S T * w S * w T else 0))
      · exfalso
        have hp := Int.mul_pos hDpos (show (0 : Int) <
            (26 : Int) * sumList (subsetsLe N 3) (fun S =>
              sumList (subsetsLe N 3) (fun T => if inBlock b S T then C S T * w S * w T else 0)) -
            (2 : Int) * sumList (subsetsLe N 3) (fun S => qI ^ S.length * (w S * w S)) by omega)
        rw [Int.mul_sub] at hp; omega
      · omega
    -- Step 5: Sum `hblock_le` over all `b ∈ List.range 13` and cancel `26`!
    have hsum13 := sumList_le hblock_le
    rw [sumList_mul_left, sumList_const, List.length_range] at hsum13
    rw [← hsplit13] at hsum13
    change 0 ≤ sumList (subsetsLe N 3) (fun S => qI ^ S.length * (w S * w S)) -
        sumList (subsetsLe N 3) (fun S => sumList (subsetsLe N 3) (fun T => C S T * w S * w T))
    omega

/-! ## Section 5. Explicit Constructive `ceilCubeRoot N` & `Ω(N^{2/3})` Corollary + Non-Vacuity -/

/-- Exact smallest `t ≥ 1` with `N ≤ t^3` (found linearly in `N` steps for total simplicity). -/
def ceilCubeRootAux (N : Nat) : Nat → Nat
  | 0 => 1
  | fuel + 1 =>
    let prev := ceilCubeRootAux N fuel
    if N ≤ prev ^ 3 then prev else prev + 1

def ceilCubeRoot (N : Nat) : Nat :=
  ceilCubeRootAux N N

theorem ceilCubeRootAux_ge_one (N fuel : Nat) : 1 ≤ ceilCubeRootAux N fuel := by
  induction fuel with
  | zero => exact Nat.le_refl 1
  | succ f ih =>
    unfold ceilCubeRootAux; dsimp only
    split <;> omega

theorem ceilCubeRootAux_spec (N fuel : Nat) :
    (N ≤ (ceilCubeRootAux N fuel) ^ 3 ∨ ceilCubeRootAux N fuel = fuel + 1) ∧
    (ceilCubeRootAux N fuel = 1 ∨ (ceilCubeRootAux N fuel - 1) ^ 3 < N) := by
  induction fuel with
  | zero =>
    unfold ceilCubeRootAux
    exact ⟨Or.inr rfl, Or.inl rfl⟩
  | succ f ih =>
    unfold ceilCubeRootAux; dsimp only
    split
    · next h => exact ⟨Or.inl h, ih.2⟩
    · next h =>
      have heq : ceilCubeRootAux N f = f + 1 := by
        rcases ih.1 with h1 | h2
        · exact absurd h1 h
        · exact h2
      have hsub : ceilCubeRootAux N f + 1 - 1 = ceilCubeRootAux N f := by omega
      exact ⟨Or.inr (by omega), Or.inr (by rw [hsub]; omega)⟩

theorem ceilCubeRoot_ge_one (N : Nat) : 1 ≤ ceilCubeRoot N :=
  ceilCubeRootAux_ge_one N N

theorem le_ceilCubeRoot_cube (N : Nat) : N ≤ (ceilCubeRoot N) ^ 3 := by
  have h := (ceilCubeRootAux_spec N N).1
  rcases h with hle | heq
  · exact hle
  · unfold ceilCubeRoot; rw [heq]
    have h1 : N + 1 ≤ (N + 1) * (N + 1) := Nat.le_mul_of_pos_right (N + 1) (by omega)
    have h2 : (N + 1) * (N + 1) ≤ (N + 1) * (N + 1) * (N + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have h3 : (N + 1) ^ 3 = (N + 1) * (N + 1) * (N + 1) := by
      simp [Nat.pow_succ, Nat.mul_assoc]
    omega

theorem ceilCubeRoot_tight (N : Nat) (hN : 1 ≤ N) : (ceilCubeRoot N - 1) ^ 3 < N := by
  rcases (ceilCubeRootAux_spec N N).2 with h1 | hlt
  · unfold ceilCubeRoot; rw [h1]; simp; omega
  · exact hlt

/-- **COROLLARY (`Ω(N^{2/3})` ORDER-3 LASSERRE BARRIER FOR EVERY `N : Nat`):**
    For EVERY `N : Nat`, letting `t = ceilCubeRoot N` (`1 ≤ t`, `N ≤ t^3`, and `(t - 1)^3 < N` for `N ≥ 1`),
    `L_3(H_3(N)) ≥ L_3^+(H_3(N)) ≥ N / (1 + 1500000 * ceilCubeRoot N) = Ω(N^{2/3})`! -/
theorem lasserre3_H3_omega_N_two_thirds (N : Nat) :
    let t := ceilCubeRoot N
    1 ≤ t ∧ N ≤ t ^ 3 ∧ (1 ≤ N → (t - 1) ^ 3 < N) ∧
    FeasibleLasserrePos 3 3 N ((1 + 1500000 * t) ^ 6) (muTrunc 3 3 1 ((1500000 * t : Nat) : Int)) ∧
    ((1 : Int) + ((1500000 * t : Nat) : Int)) *
        sumObjLasserre N (muTrunc 3 3 1 ((1500000 * t : Nat) : Int)) =
      (N : Int) * (((1 + 1500000 * t) ^ 6 : Nat) : Int) := by
  have hmain := lasserre3_H3_two_thirds_all_N N (ceilCubeRoot N) (ceilCubeRoot_ge_one N) (le_ceilCubeRoot_cube N)
  exact ⟨ceilCubeRoot_ge_one N, le_ceilCubeRoot_cube N, ceilCubeRoot_tight N, hmain.1, hmain.2⟩

/-- Non-vacuity check at `N = 8` (`ceilCubeRoot 8 = 2`): valid Order-3 Lasserre point on `H_3(8)`
    alongside rank-1 integral 3-AP-free witness `[0, 1, 3, 4]` (`r_3(8) = 4`). -/
theorem nonvacuity_L3_H3_N8 :
    FeasibleLasserrePos 3 3 8 ((1 + 3000000) ^ 6) (muTrunc 3 3 1 3000000) ∧
    FeasibleLasserrePos 3 3 8 1 (indicatorMoment [0, 1, 3, 4]) := by
  have h1 := lasserre3_H3_two_thirds_all_N 8 2 (by omega) (by decide)
  have h2 : FeasibleLasserrePos 3 3 8 1 (indicatorMoment [0, 1, 3, 4]) :=
    integral_feasible 3 3 8 [0, 1, 3, 4] (by decide)
  exact ⟨h1.1, h2⟩

end Lasserre3BarrierH3

namespace PalomarV021

private theorem sumList_eq {α : Type} (L : List α) (f : α → Int) :
    PalomarV021.sumList L f = LasserreUniversalBarrier.sumList L f := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [PalomarV021.sumList, LasserreUniversalBarrier.sumList, ih]

private theorem subsetsOfSize_eq (N m : Nat) :
    PalomarV021.subsetsOfSize N m = LasserreUniversalBarrier.subsetsOfSize N m := by
  induction N generalizing m with
  | zero => cases m <;> rfl
  | succ n ih =>
    cases m with
    | zero => rfl
    | succ k => simp only [PalomarV021.subsetsOfSize, LasserreUniversalBarrier.subsetsOfSize, ih]

private theorem subsetsLe_eq (N r : Nat) :
    PalomarV021.subsetsLe N r = LasserreUniversalBarrier.subsetsLe N r := by
  unfold PalomarV021.subsetsLe LasserreUniversalBarrier.subsetsLe
  congr 1; funext m; exact subsetsOfSize_eq N m

private theorem unionSorted_eq (xs ys : List Nat) :
    PalomarV021.unionSorted xs ys = LasserreUniversalBarrier.unionSorted xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp only [PalomarV021.unionSorted, LasserreUniversalBarrier.unionSorted]
  | cons x xs ihx =>
    induction ys with
    | nil => simp only [PalomarV021.unionSorted, LasserreUniversalBarrier.unionSorted]
    | cons y ys ihy =>
      unfold PalomarV021.unionSorted LasserreUniversalBarrier.unionSorted
      by_cases h1 : x < y
      · simp only [h1, ite_true, ihx]
      · by_cases h2 : y < x
        · simp only [h1, h2, ite_false, ite_true, ihy]
        · simp only [h1, h2, ite_false, ihx]

private theorem hasAPFrom_eq (k a d : Nat) (U : List Nat) :
    PalomarV021.hasAPFrom k a d U = LasserreUniversalBarrier.hasAPFrom k a d U := rfl

private theorem hasKAP_eq (k : Nat) (U : List Nat) :
    PalomarV021.hasKAP k U = LasserreUniversalBarrier.hasKAP k U := rfl

private theorem quadLasserre_eq (r N : Nat) (μ v : List Nat → Int) :
    PalomarV021.quadLasserre r N μ v = LasserreUniversalBarrier.quadLasserre r N μ v := by
  unfold PalomarV021.quadLasserre LasserreUniversalBarrier.quadLasserre
  rw [subsetsLe_eq, sumList_eq]
  apply LasserreUniversalBarrier.sumList_congr; intro I _
  rw [sumList_eq]
  apply LasserreUniversalBarrier.sumList_congr; intro J _
  rw [unionSorted_eq]

private theorem sumObjLasserre_eq (N : Nat) (μ : List Nat → Int) :
    PalomarV021.sumObjLasserre N μ = LasserreUniversalBarrier.sumObjLasserre N μ :=
  sumList_eq (List.range N) (fun i => μ [i])

private theorem ceilCubeRootAux_eq (N f : Nat) :
    PalomarV021.ceilCubeRootAux N f = Lasserre3BarrierH3.ceilCubeRootAux N f := by
  induction f with
  | zero => rfl
  | succ m ih => simp only [PalomarV021.ceilCubeRootAux, Lasserre3BarrierH3.ceilCubeRootAux, ih]

private theorem ceilCubeRoot_eq (N : Nat) :
    PalomarV021.ceilCubeRoot N = Lasserre3BarrierH3.ceilCubeRoot N :=
  ceilCubeRootAux_eq N N

private theorem QUniv_eq (k r : Nat) :
    PalomarV021.QUniv k r = LasserreUniversalBarrier.Q_univ k r := rfl

private theorem bridge_feasiblePos {r k N D : Nat} {μ : List Nat → Int}
    (h : LasserreUniversalBarrier.FeasibleLasserrePos r k N D μ) :
    PalomarV021.FeasibleLasserrePos r k N D μ where
  D_pos := h.D_pos
  norm := h.norm
  kap_zero := fun U hpw hlt hlen hkap => h.kap_zero U hpw hlt hlen (by rwa [← hasKAP_eq])
  psd := fun v => by rw [quadLasserre_eq]; exact h.psd v
  nonneg := h.nonneg

/-- **Solution 1**: Discharges `Challenge_L3_H3_Omega_N_TwoThirds`. -/
theorem solve_L3_H3_Omega_N_TwoThirds : Challenge_L3_H3_Omega_N_TwoThirds := by
  intro N
  have h := Lasserre3BarrierH3.lasserre3_H3_omega_N_two_thirds N
  rw [ceilCubeRoot_eq]
  refine ⟨h.1, h.2.1, h.2.2.1,
    LasserreUniversalBarrier.muTrunc 3 3 1 ((1500000 * Lasserre3BarrierH3.ceilCubeRoot N : Nat) : Int),
    bridge_feasiblePos h.2.2.2.1, ?_⟩
  rw [sumObjLasserre_eq]; exact h.2.2.2.2

/-- **Solution 2**: Discharges `Challenge_Universal_KMinus2_Linear`. -/
theorem solve_Universal_KMinus2_Linear : Challenge_Universal_KMinus2_Linear := by
  intro k r N hk hr hle
  have h := LasserreUniversalBarrier.lasserre_k_minus_2_linear_blindness k r N hk hr (by omega)
  refine ⟨LasserreUniversalBarrier.muTrunc r k 1 (LasserreUniversalBarrier.Q_univ k r : Int), ?_, ?_⟩
  · rw [QUniv_eq]; exact bridge_feasiblePos h.1
  · rw [QUniv_eq, sumObjLasserre_eq]; exact h.2

/-- **Solution 3**: Discharges `Challenge_L3_H6_ElevenThirtyFirsts`. -/
theorem solve_L3_H6_ElevenThirtyFirsts : Challenge_L3_H6_ElevenThirtyFirsts := by
  intro N
  have h := LasserreUniversalBarrier.lasserre3_H6_eleven_thirtyfirsts_all_N N
  exact ⟨LasserreUniversalBarrier.muTrunc 3 6 11 20, bridge_feasiblePos h.1, by rw [sumObjLasserre_eq]; exact h.2⟩

/-- **Solution 4**: Discharges `Challenge_L3_H5_OneFifth`. -/
theorem solve_L3_H5_OneFifth : Challenge_L3_H5_OneFifth := by
  intro N
  have h := LasserreUniversalBarrier.lasserre3_H5_one_fifth_all_N N
  exact ⟨LasserreUniversalBarrier.muTrunc 3 5 1 4, bridge_feasiblePos h.1, by rw [sumObjLasserre_eq]; exact h.2⟩

/-- **Solution 5**: Discharges `Challenge_Integral_Soundness`. -/
theorem solve_Integral_Soundness : Challenge_Integral_Soundness := by
  intro r k N A hfree
  have hf := LasserreUniversalBarrier.integral_feasible r k N A (by rwa [← hasKAP_eq])
  exact ⟨LasserreUniversalBarrier.indicatorMoment A, bridge_feasiblePos hf, fun U => rfl⟩

end PalomarV021
