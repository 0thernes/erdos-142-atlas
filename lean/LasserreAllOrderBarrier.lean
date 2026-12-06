-- SPDX-License-Identifier: Apache-2.0
/-!
# Universal All-Order Lasserre Linear Blindness on `H_k(N)` (`t ≥ 2`, `k ≥ t + 2`, All `N`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard Lean 4.35.0
axioms proof resolving **all higher orders `t ≥ 2` and progression lengths `k ≥ t + 2`** of the
Lasserre / Degree-`2t` Sum-of-Squares hierarchy on `k`-term arithmetic progression hypergraphs
`H_k(N)` (Atlas Tier-A Open Problem `Q7`, all-order generalization):

## Main Theorems

1. **Exact Integer Bernoulli–Walsh Parseval Identity (`bernoulli_walsh_quad_eq`)**:
   For every `N t : Nat` and `a b : Int` (encoding density `α = a / (a + b)` at exact integer
   scale `D = (a + b)^(2*t)`), the Order-`t` Bernoulli moment quadratic form satisfies:
   `quadLt N t (muBern t a b) v = ∑_{S ∈ rowsOf N t} (a * b)^|S| * (walshF N t a b v S)^2`.

2. **Exact Integer Möbius Inversion & Walsh–Spectator Annihilation Lemma
   (`mobius_invert_walshF`, `walsh_spectator_annihilation`)**:
   In the orthogonal Walsh `F`-basis, the truncation error `W_diff(S₁, S₂)` induced by zeroing
   all `k`-AP-containing sets vanishes **identically** unless every vertex `x ∈ S₁ △ S₂`
   belongs to some `k`-AP contained inside `S₁ ∪ S₂`.

3. **Two-Point Pinning Theorem (`two_point_pinning_pool`)**:
   Whenever `2 ≤ t` and `t + 2 ≤ k`, every `k`-AP `P ⊆ S₁ ∪ S₂` intersects `S₁` in at least
   `k - t ≥ 2` points, pinning every `y ∈ S₂ \ S₁` into an explicit finite pool `apPool k S₁`
   whose size depends solely on `(t, k)`, completely independent of `N`.

4. **Universal All-Order Lasserre Linear Blindness (`lasserre_all_order_linear_blindness`)**:
   For **every** `t ≥ 2`, **every** `k ≥ t + 2`, and **every** `N : Nat`, the pure truncated
   Bernoulli moment vector `μ(S) = a^|S| (a+b)^(2t - |S|) · 1[k-AP-free(S)]` is feasible for
   the nonnegative Order-`t` Lasserre relaxation `L_t^+(H_k(N))` with linear objective:
   `L_t(H_k(N)) ≥ L_t^+(H_k(N)) ≥ N / ((M_of t k)^2 + 1) > 0`.

5. **Sharp Concrete Specializations (all `N : Nat`)**:
   - **All orders `t ≥ 2` on `(2t)`-APs (`lasserre_Lt_H2t_two_sevenths_all_N`):**
     `L_t(H_{2t}(N)) ≥ L_t^+(H_{2t}(N)) ≥ (2 / 7) N` (`7 * sumObjLt N μ = 2 * N * D`),
     via exact `(5 / 2)^t ≥ t * (2 * t - 1)` for all `t ≥ 2`!
   - **Order 2 on `4`-APs (`lasserre2_H4_two_sevenths_all_N`):** `L_2^+(H_4(N)) ≥ (2 / 7) N`!
   - **Order 3 on `6`-APs (`lasserre3_H6_one_third_all_N`):** `L_3^+(H_6(N)) ≥ (1 / 3) N`
     (using the sharp 6-AP triple-pinning multiplicity bound `≤ 6 < 8 = 2^3`)!
   - **Order 3 on `5`-APs (`lasserre3_H5_linear_all_N`):** Unconditional `L_3^+(H_5(N)) ≥ c * N`!
   - **Integral Soundness (`integral_Lt_feasible`):** Every `k`-AP-free subset of `[0, N)`
     yields a rank-1 `FeasibleLtPos N t k 1` moment vector, certifying `r_k(N) ≤ L_t^+(H_k(N))`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LasserreAllOrderBarrier

/-! ## Section 1. Sorted Finite Subsets of `[0, N)` & Exact Set Operations -/

/-- Strictly increasing list of natural numbers (canonical representation of a finite subset). -/
def StrictSorted : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => x < y ∧ StrictSorted (y :: rest)

theorem strictSorted_cons_lt {x : Nat} {xs : List Nat} (h : StrictSorted (x :: xs)) :
    ∀ y ∈ xs, x < y := by
  induction xs generalizing x with
  | nil => intro y hy; cases hy
  | cons z zs ih =>
    intro y hy
    have ⟨hxz, hzs⟩ := h
    cases hy with
    | head => exact hxz
    | tail _ hmem =>
      have hzy := ih hzs y hmem
      omega

theorem strictSorted_tail {x : Nat} {xs : List Nat} (h : StrictSorted (x :: xs)) :
    StrictSorted xs := by
  cases xs with
  | nil => trivial
  | cons y ys => exact h.2

theorem strictSorted_nodup {xs : List Nat} (h : StrictSorted xs) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x rest ih =>
    rw [List.nodup_cons]
    refine ⟨fun hx => ?_, ih (strictSorted_tail h)⟩
    have hlt := strictSorted_cons_lt h x hx
    omega

theorem nodup_length_le_of_subset {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ z ∈ xs, z ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    have hx_in : x ∈ ys := hsub x (.head _)
    have herase_len : (ys.erase x).length + 1 = ys.length := by
      have := List.length_erase_of_mem hx_in
      have hpos : 0 < ys.length := by
        cases ys with
        | nil => cases hx_in
        | cons _ _ => simp
      omega
    have hsub' : ∀ z ∈ rest, z ∈ ys.erase x := by
      intro z hz
      have hne : z ≠ x := fun h => hnd.1 (h ▸ hz)
      exact (List.mem_erase_of_ne hne).mpr (hsub z (.tail _ hz))
    have hrec := ih hnd.2 hsub'
    simp only [List.length_cons]
    omega

/-- Canonical sorted union of two strictly sorted lists. -/
def unionSorted : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x < y then x :: unionSorted xs (y :: ys)
    else if y < x then y :: unionSorted (x :: xs) ys
    else x :: unionSorted xs ys

theorem mem_unionSorted {xs ys : List Nat} {z : Nat} :
    z ∈ unionSorted xs ys ↔ z ∈ xs ∨ z ∈ ys := by
  match xs, ys with
  | [], ys => simp [unionSorted]
  | x :: xs, [] => simp [unionSorted]
  | x :: xs, y :: ys =>
    unfold unionSorted
    by_cases hxy : x < y
    · simp only [hxy, ↓reduceIte, List.mem_cons]
      rw [mem_unionSorted]
      simp only [List.mem_cons]
      constructor
      · rintro (h | h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · rintro ((h | h) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
    · by_cases hyx : y < x
      · simp only [hxy, hyx, ↓reduceIte, List.mem_cons]
        rw [mem_unionSorted]
        simp only [List.mem_cons]
        constructor
        · rintro (h | h | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h | (h | h))
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
      · have hEq : x = y := by omega
        subst hEq
        simp only [hxy, ↓reduceIte, List.mem_cons]
        rw [mem_unionSorted]
        constructor
        · rintro (h | h | h)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inr h)
        · rintro ((h | h) | (h | h))
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
termination_by xs.length + ys.length

theorem unionSorted_strictSorted {xs ys : List Nat}
    (hx : StrictSorted xs) (hy : StrictSorted ys) : StrictSorted (unionSorted xs ys) := by
  match xs, ys with
  | [], ys => simpa [unionSorted] using hy
  | x :: xs, [] => simpa [unionSorted] using hx
  | x :: xs, y :: ys =>
    unfold unionSorted
    by_cases hxy : x < y
    · simp only [hxy, ↓reduceIte]
      have hrec := unionSorted_strictSorted (strictSorted_tail hx) hy
      have hlt : ∀ z ∈ unionSorted xs (y :: ys), x < z := by
        intro z hz
        rcases mem_unionSorted.mp hz with h1 | h2
        · exact strictSorted_cons_lt hx z h1
        · cases h2 with
          | head => exact hxy
          | tail _ h2' => have := strictSorted_cons_lt hy z h2'; omega
      cases hu : unionSorted xs (y :: ys) with
      | nil => trivial
      | cons w ws =>
        rw [hu] at hrec hlt
        exact ⟨hlt w (.head _), hrec⟩
    · by_cases hyx : y < x
      · simp only [hxy, hyx, ↓reduceIte]
        have hrec := unionSorted_strictSorted hx (strictSorted_tail hy)
        have hlt : ∀ z ∈ unionSorted (x :: xs) ys, y < z := by
          intro z hz
          rcases mem_unionSorted.mp hz with h1 | h2
          · cases h1 with
            | head => exact hyx
            | tail _ h1' => have := strictSorted_cons_lt hx z h1'; omega
          · exact strictSorted_cons_lt hy z h2
        cases hu : unionSorted (x :: xs) ys with
        | nil => trivial
        | cons w ws =>
          rw [hu] at hrec hlt
          exact ⟨hlt w (.head _), hrec⟩
      · have hEq : x = y := by omega
        subst hEq
        simp only [hxy, ↓reduceIte]
        have hrec := unionSorted_strictSorted (strictSorted_tail hx) (strictSorted_tail hy)
        have hlt : ∀ z ∈ unionSorted xs ys, x < z := by
          intro z hz
          rcases mem_unionSorted.mp hz with h1' | h2'
          · exact strictSorted_cons_lt hx z h1'
          · exact strictSorted_cons_lt hy z h2'
        cases hu : unionSorted xs ys with
        | nil => trivial
        | cons w ws =>
          rw [hu] at hrec hlt
          exact ⟨hlt w (.head _), hrec⟩

/-- Canonical sorted intersection of two strictly sorted lists. -/
def interSorted : List Nat → List Nat → List Nat
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys =>
    if x < y then interSorted xs (y :: ys)
    else if y < x then interSorted (x :: xs) ys
    else x :: interSorted xs ys

theorem mem_interSorted {xs ys : List Nat} (hx : StrictSorted xs) (hy : StrictSorted ys) {z : Nat} :
    z ∈ interSorted xs ys ↔ z ∈ xs ∧ z ∈ ys := by
  match xs, ys with
  | [], _ => simp [interSorted]
  | _ :: _, [] => simp [interSorted]
  | x :: xs, y :: ys =>
    unfold interSorted
    by_cases hxy : x < y
    · simp only [hxy, ↓reduceIte]
      rw [mem_interSorted (strictSorted_tail hx) hy]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨.tail _ h1, h2⟩
      · intro ⟨h1, h2⟩
        cases h1 with
        | head =>
          cases h2 with
          | head => omega
          | tail _ h2' => have := strictSorted_cons_lt hy z h2'; omega
        | tail _ h1' => exact ⟨h1', h2⟩
    · by_cases hyx : y < x
      · simp only [hxy, hyx, ↓reduceIte]
        rw [mem_interSorted hx (strictSorted_tail hy)]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨h1, .tail _ h2⟩
        · intro ⟨h1, h2⟩
          cases h2 with
          | head =>
            cases h1 with
            | head => omega
            | tail _ h1' => have := strictSorted_cons_lt hx z h1'; omega
          | tail _ h2' => exact ⟨h1, h2'⟩
      · have hEq : x = y := by omega
        subst hEq
        simp only [hxy, ↓reduceIte]
        rw [List.mem_cons, mem_interSorted (strictSorted_tail hx) (strictSorted_tail hy)]
        simp only [List.mem_cons]
        constructor
        · rintro (hzx | ⟨h1', h2'⟩)
          · exact ⟨Or.inl hzx, Or.inl hzx⟩
          · exact ⟨Or.inr h1', Or.inr h2'⟩
        · rintro ⟨hzx | h1', hzx2 | h2'⟩
          · exact Or.inl hzx
          · exfalso; have := strictSorted_cons_lt hy z h2'; omega
          · exfalso; have := strictSorted_cons_lt hx z h1'; omega
          · exact Or.inr ⟨h1', h2'⟩

theorem interSorted_strictSorted {xs ys : List Nat}
    (hx : StrictSorted xs) (hy : StrictSorted ys) : StrictSorted (interSorted xs ys) := by
  match xs, ys with
  | [], _ => simp [interSorted]; trivial
  | _ :: _, [] => simp [interSorted]; trivial
  | x :: xs, y :: ys =>
    unfold interSorted
    by_cases hxy : x < y
    · simp only [hxy, ↓reduceIte]
      exact interSorted_strictSorted (strictSorted_tail hx) hy
    · by_cases hyx : y < x
      · simp only [hxy, hyx, ↓reduceIte]
        exact interSorted_strictSorted hx (strictSorted_tail hy)
      · have hEq : x = y := by omega
        subst hEq
        simp only [hxy, ↓reduceIte]
        have hrec := interSorted_strictSorted (strictSorted_tail hx) (strictSorted_tail hy)
        cases hi : interSorted xs ys with
        | nil => trivial
        | cons w ws =>
          rw [hi] at hrec
          have hw : w ∈ interSorted xs ys := by rw [hi]; exact .head _
          have hwI := ((mem_interSorted (strictSorted_tail hx) (strictSorted_tail hy)).mp hw).1
          exact ⟨strictSorted_cons_lt hx w hwI, hrec⟩

theorem interSorted_length_le_left (xs ys : List Nat) : (interSorted xs ys).length ≤ xs.length := by
  match xs, ys with
  | [], _ => simp [interSorted]
  | _ :: _, [] => simp [interSorted]
  | x :: xs, y :: ys =>
    unfold interSorted
    by_cases hxy : x < y
    · simp only [hxy, ↓reduceIte]; have := interSorted_length_le_left xs (y :: ys); simp; omega
    · by_cases hyx : y < x
      · simp only [hxy, hyx, ↓reduceIte]; exact interSorted_length_le_left (x :: xs) ys
      · simp only [hxy, hyx, ↓reduceIte]; have := interSorted_length_le_left xs ys; simp; omega

theorem interSorted_length_le_right (xs ys : List Nat) : (interSorted xs ys).length ≤ ys.length := by
  match xs, ys with
  | [], _ => simp [interSorted]
  | _ :: _, [] => simp [interSorted]
  | x :: xs, y :: ys =>
    unfold interSorted
    by_cases hxy : x < y
    · simp only [hxy, ↓reduceIte]; exact interSorted_length_le_right xs (y :: ys)
    · by_cases hyx : y < x
      · simp only [hxy, hyx, ↓reduceIte]; have := interSorted_length_le_right (x :: xs) ys; simp; omega
      · simp only [hxy, hyx, ↓reduceIte]; have := interSorted_length_le_right xs ys; simp; omega

theorem union_inter_length {xs ys : List Nat} :
    (unionSorted xs ys).length + (interSorted xs ys).length = xs.length + ys.length := by
  match xs, ys with
  | [], ys => simp [unionSorted, interSorted]
  | x :: xs, [] => simp [unionSorted, interSorted]
  | x :: xs, y :: ys =>
    unfold unionSorted interSorted
    by_cases hxy : x < y
    · simp only [hxy, ↓reduceIte, List.length_cons]
      have ih := union_inter_length (xs := xs) (ys := y :: ys)
      simp only [List.length_cons] at ih; omega
    · by_cases hyx : y < x
      · simp only [hxy, hyx, ↓reduceIte, List.length_cons]
        have ih := union_inter_length (xs := x :: xs) (ys := ys)
        simp only [List.length_cons] at ih; omega
      · simp only [hxy, hyx, ↓reduceIte, List.length_cons]
        have ih := union_inter_length (xs := xs) (ys := ys); omega

theorem unionSorted_symm {xs ys : List Nat} :
    unionSorted xs ys = unionSorted ys xs := by
  match xs, ys with
  | [], [] => rfl
  | [], y :: ys => simp [unionSorted]
  | x :: xs, [] => simp [unionSorted]
  | x :: xs, y :: ys =>
    unfold unionSorted
    by_cases hxy : x < y
    · have hyx : ¬ y < x := by omega
      simp only [hxy, hyx, ↓reduceIte]
      exact congrArg (x :: ·) (unionSorted_symm (xs := xs) (ys := y :: ys))
    · by_cases hyx : y < x
      · simp only [hxy, hyx, ↓reduceIte]
        exact congrArg (y :: ·) (unionSorted_symm (xs := x :: xs) (ys := ys))
      · have hEq : x = y := by omega
        subst hEq
        simp only [hxy, ↓reduceIte]
        exact congrArg (x :: ·) (unionSorted_symm (xs := xs) (ys := ys))

theorem strictSorted_eq_of_mem_iff {xs ys : List Nat}
    (hx : StrictSorted xs) (hy : StrictSorted ys) (h : ∀ z, z ∈ xs ↔ z ∈ ys) :
    xs = ys := by
  match xs, ys with
  | [], [] => rfl
  | [], y :: _ => exfalso; have := (h y).mpr (.head _); cases this
  | x :: _, [] => exfalso; have := (h x).mp (.head _); cases this
  | x :: xs, y :: ys =>
    have hx_in : x ∈ y :: ys := (h x).mp (.head _)
    have hy_in : y ∈ x :: xs := (h y).mpr (.head _)
    have hxy : x = y := by
      cases hx_in with
      | head => rfl
      | tail _ hx' =>
        have h1 := strictSorted_cons_lt hy x hx'
        cases hy_in with
        | head => rfl
        | tail _ hy' =>
          have h2 := strictSorted_cons_lt hx y hy'
          omega
    subst hxy
    congr 1
    apply strictSorted_eq_of_mem_iff (strictSorted_tail hx) (strictSorted_tail hy)
    intro z
    constructor
    · intro hz
      have hxz := strictSorted_cons_lt hx z hz
      have := (h z).mp (.tail _ hz)
      cases this with
      | head => omega
      | tail _ hz' => exact hz'
    · intro hz
      have hxz := strictSorted_cons_lt hy z hz
      have := (h z).mpr (.tail _ hz)
      cases this with
      | head => omega
      | tail _ hz' => exact hz'

theorem strictSorted_filter {xs : List Nat} (p : Nat → Bool) (hx : StrictSorted xs) :
    StrictSorted (xs.filter p) := by
  induction xs with
  | nil => trivial
  | cons y ys ih =>
    simp only [List.filter]
    cases hp : p y
    · exact ih (strictSorted_tail hx)
    · have hrec := ih (strictSorted_tail hx)
      cases hf : ys.filter p with
      | nil => trivial
      | cons w ws =>
        rw [hf] at hrec
        have hw : w ∈ ys.filter p := by rw [hf]; exact .head _
        have hw_ys := (List.mem_filter.mp hw).1
        exact ⟨strictSorted_cons_lt hx w hw_ys, hrec⟩

/-- Insert `x` into a strictly sorted list (maintaining strict order and uniqueness). -/
def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
    if x < y then x :: y :: ys
    else if y < x then y :: insertSorted x ys
    else y :: ys

theorem mem_insertSorted {x z : Nat} {ys : List Nat} :
    z ∈ insertSorted x ys ↔ z = x ∨ z ∈ ys := by
  induction ys with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    unfold insertSorted
    by_cases hxy : x < y
    · simp only [hxy, ↓reduceIte, List.mem_cons]
    · by_cases hyx : y < x
      · simp only [hxy, hyx, ↓reduceIte, List.mem_cons, ih]
        constructor
        · rintro (h | h | h); exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h)
        · rintro (h | h | h); exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h)
      · have hEq : x = y := by omega
        subst hEq
        simp only [hxy, ↓reduceIte, List.mem_cons]
        constructor
        · intro h; exact Or.inr h
        · rintro (h | h); exact Or.inl h; exact h

theorem insertSorted_strictSorted {x : Nat} {ys : List Nat} (hy : StrictSorted ys) :
    StrictSorted (insertSorted x ys) := by
  induction ys with
  | nil => trivial
  | cons y ys ih =>
    unfold insertSorted
    by_cases hxy : x < y
    · simp only [hxy, ↓reduceIte]; exact ⟨hxy, hy⟩
    · by_cases hyx : y < x
      · simp only [hxy, hyx, ↓reduceIte]
        have hrec := ih (strictSorted_tail hy)
        cases hi : insertSorted x ys with
        | nil => trivial
        | cons w ws =>
          rw [hi] at hrec
          have hw : w ∈ insertSorted x ys := by rw [hi]; exact .head _
          rcases mem_insertSorted.mp hw with rfl | hw_ys
          · exact ⟨hyx, hrec⟩
          · exact ⟨strictSorted_cons_lt hy w hw_ys, hrec⟩
      · simp only [hxy, hyx, ↓reduceIte]; exact hy

/-- Deduplicate and strictly sort any `List Nat`. -/
def sortDedup : List Nat → List Nat
  | [] => []
  | x :: xs => insertSorted x (sortDedup xs)

theorem sortDedup_strictSorted (xs : List Nat) : StrictSorted (sortDedup xs) := by
  induction xs with
  | nil => trivial
  | cons x rest ih => exact insertSorted_strictSorted ih

theorem mem_sortDedup {xs : List Nat} {z : Nat} : z ∈ sortDedup xs ↔ z ∈ xs := by
  induction xs with
  | nil => simp [sortDedup]
  | cons x rest ih => simp only [sortDedup, mem_insertSorted, List.mem_cons, ih]

theorem sortDedup_length_le (xs : List Nat) : (sortDedup xs).length ≤ xs.length := by
  induction xs with
  | nil => decide
  | cons x rest ih =>
    simp only [sortDedup, List.length_cons]
    have hins : ∀ (a : Nat) (ys : List Nat), (insertSorted a ys).length ≤ ys.length + 1 := by
      intro a ys
      induction ys with
      | nil => simp [insertSorted]
      | cons y ys ihy =>
        unfold insertSorted
        split
        · simp
        · split
          · simp; omega
          · simp
    have := hins x (sortDedup rest)
    omega

/-- Canonical enumeration of all strictly sorted subsets of `xs` of length `≤ t`. -/
def sublistsLe : Nat → List Nat → List (List Nat)
  | _, [] => [[]]
  | 0, _ :: _ => [[]]
  | t + 1, x :: xs => sublistsLe (t + 1) xs ++ (sublistsLe t xs).map (x :: ·)

def rowsOf (N t : Nat) : List (List Nat) :=
  sublistsLe t (List.range N)

theorem mem_sublistsLe_iff {t : Nat} {xs S : List Nat} (hxs : StrictSorted xs) :
    S ∈ sublistsLe t xs ↔ StrictSorted S ∧ (∀ z ∈ S, z ∈ xs) ∧ S.length ≤ t := by
  induction xs generalizing t S with
  | nil =>
    simp only [sublistsLe, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨trivial, (fun _ h => by cases h), Nat.zero_le _⟩
    · intro ⟨_, hsub, _⟩
      cases S with
      | nil => rfl
      | cons a _ => exfalso; have := hsub a (.head _); cases this
  | cons x rest ih =>
    cases t with
    | zero =>
      simp only [sublistsLe, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨trivial, (fun _ h => by cases h), Nat.le_refl _⟩
      · intro ⟨_, _, hlen⟩
        cases S with
        | nil => rfl
        | cons _ _ => simp at hlen
    | succ t =>
      simp only [sublistsLe, List.mem_append, List.mem_map]
      have hrest := strictSorted_tail hxs
      rw [ih hrest]
      constructor
      · rintro (⟨hS, hsub, hlen⟩ | ⟨S', hS'mem, rfl⟩)
        · exact ⟨hS, (fun z hz => .tail _ (hsub z hz)), hlen⟩
        · rcases (ih hrest).mp hS'mem with ⟨hS', hsub', hlen'⟩
          refine ⟨?_, ?_, by simp; omega⟩
          · cases S' with
            | nil => trivial
            | cons y ys =>
              have hxy := strictSorted_cons_lt hxs y (hsub' y (.head _))
              exact ⟨hxy, hS'⟩
          · intro z hz
            cases hz with
            | head => exact .head _
            | tail _ hz' => exact .tail _ (hsub' z hz')
      · intro ⟨hS, hsub, hlen⟩
        cases S with
        | nil =>
          left; exact ⟨trivial, (fun _ h => by cases h), Nat.zero_le _⟩
        | cons y ys =>
          have hy_mem := hsub y (.head _)
          cases hy_mem with
          | head =>
            right
            refine ⟨ys, (ih hrest).mpr ⟨strictSorted_tail hS, ?_, by simp at hlen; omega⟩, rfl⟩
            intro z hz
            have hxz := strictSorted_cons_lt hS z hz
            cases hsub z (.tail _ hz) with
            | head => omega
            | tail _ hz' => exact hz'
          | tail _ hy_rest =>
            left
            refine ⟨hS, ?_, hlen⟩
            intro z hz
            cases hz with
            | head => exact hy_rest
            | tail _ hz' =>
              have hyz := strictSorted_cons_lt hS z hz'
              have hxy := strictSorted_cons_lt hxs y hy_rest
              cases hsub z (.tail _ hz') with
              | head => omega
              | tail _ hz'' => exact hz''

theorem sublistsLe_length_le (t : Nat) (xs : List Nat) :
    (sublistsLe t xs).length ≤ (xs.length + 1) ^ t := by
  induction xs generalizing t with
  | nil => simp [sublistsLe]
  | cons x rest ih =>
    cases t with
    | zero => simp [sublistsLe]
    | succ t =>
      simp only [sublistsLe, List.length_append, List.length_map, List.length_cons]
      have h1 := ih (t + 1)
      have h2 := ih t
      -- Prove (r+1)^(t+1) + (r+1)^t ≤ (r+2)^(t+1) by simple binomial lower bound!
      -- Actually (r+2)^(t+1) = (r+1 + 1)^(t+1) ≥ (r+1)^(t+1) + (r+1)^t by induction on t!
      have hbin : ∀ m k : Nat, (m + 1) ^ (k + 1) + (m + 1) ^ k ≤ (m + 2) ^ (k + 1) := by
        intro m k
        induction k with
        | zero => simp
        | succ k' ihk =>
          rw [Nat.pow_succ (m + 1) (k' + 1), Nat.pow_succ (m + 1) k', Nat.pow_succ (m + 2) (k' + 1)]
          calc (m + 1) ^ (k' + 1) * (m + 1) + (m + 1) ^ k' * (m + 1)
            _ = ((m + 1) ^ (k' + 1) + (m + 1) ^ k') * (m + 1) := (Nat.add_mul _ _ _).symm
            _ ≤ (m + 2) ^ (k' + 1) * (m + 1) := Nat.mul_le_mul_right (m + 1) ihk
            _ ≤ (m + 2) ^ (k' + 1) * (m + 1) + (m + 2) ^ (k' + 1) := Nat.le_add_right _ _
            _ = (m + 2) ^ (k' + 1) * (m + 2) := by
              symm
              calc (m + 2) ^ (k' + 1) * (m + 2)
                _ = (m + 2) ^ (k' + 1) * ((m + 1) + 1) := rfl
                _ = (m + 2) ^ (k' + 1) * (m + 1) + (m + 2) ^ (k' + 1) * 1 := Nat.mul_add _ _ _
                _ = (m + 2) ^ (k' + 1) * (m + 1) + (m + 2) ^ (k' + 1) := by rw [Nat.mul_one]
      have hb := hbin rest.length t
      have hnorm : rest.length + 1 + 1 = rest.length + 2 := by omega
      rw [hnorm]
      omega

theorem strictSorted_range (N : Nat) : StrictSorted (List.range N) := by
  have aux : ∀ a k : Nat, StrictSorted ((List.range k).map (a + ·)) := by
    intro a k
    induction k generalizing a with
    | zero => trivial
    | succ k ih =>
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Function.comp_def, Nat.succ_eq_add_one]
      have hconv : ((List.range k).map (fun x => a + (x + 1))) = (List.range k).map ((a + 1) + ·) := by
        apply List.map_congr_left; intro x _; omega
      rw [hconv]
      cases k with
      | zero => trivial
      | succ k' =>
        have hih := ih (a + 1)
        rw [List.range_succ_eq_map, List.map_cons] at hih ⊢
        exact ⟨by omega, hih⟩
  have h := aux 0 N
  have hid : (List.range N).map (0 + ·) = List.range N := by
    have : (fun x => 0 + x) = id := funext (fun x => Nat.zero_add x)
    rw [this, List.map_id]
  rwa [hid] at h

theorem mem_rowsOf_iff {N t : Nat} {S : List Nat} :
    S ∈ rowsOf N t ↔ StrictSorted S ∧ (∀ z ∈ S, z < N) ∧ S.length ≤ t := by
  unfold rowsOf
  rw [mem_sublistsLe_iff (strictSorted_range N)]
  simp only [List.mem_range]

theorem sublistsLe_nodup {t : Nat} {xs : List Nat} (hxs : StrictSorted xs) :
    (sublistsLe t xs).Nodup := by
  induction xs generalizing t with
  | nil => exact List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  | cons x rest ih =>
    cases t with
    | zero => exact List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
    | succ t =>
      simp only [sublistsLe, List.nodup_append]
      have hrest := strictSorted_tail hxs
      refine ⟨ih hrest, List.Pairwise.map (x :: ·) (fun _ _ hne heq => hne (List.cons.inj heq).2) (ih hrest), ?_⟩
      intro S hS1 T hT2 hEq
      subst hEq
      rcases List.mem_map.mp hT2 with ⟨S', _, rfl⟩
      rcases (mem_sublistsLe_iff hrest).mp hS1 with ⟨_, hsub, _⟩
      have hx_in := hsub x (.head _)
      have hlt := strictSorted_cons_lt hxs x hx_in
      omega

theorem rowsOf_nodup (N t : Nat) : (rowsOf N t).Nodup :=
  sublistsLe_nodup (strictSorted_range N)

/-- All sublists of `xs` (all subsets when `xs` is strictly sorted). -/
def powerSublists : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => powerSublists xs ++ (powerSublists xs).map (x :: ·)

theorem mem_powerSublists_iff {xs S : List Nat} (hxs : StrictSorted xs) :
    S ∈ powerSublists xs ↔ StrictSorted S ∧ ∀ z ∈ S, z ∈ xs := by
  induction xs generalizing S with
  | nil =>
    simp only [powerSublists, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨trivial, (fun _ h => by cases h)⟩
    · intro ⟨_, hsub⟩
      cases S with
      | nil => rfl
      | cons a _ => exfalso; have := hsub a (.head _); cases this
  | cons x rest ih =>
    have hrest := strictSorted_tail hxs
    simp only [powerSublists, List.mem_append, List.mem_map, ih hrest]
    constructor
    · rintro (⟨hS, hsub⟩ | ⟨S', ⟨hS', hsub'⟩, rfl⟩)
      · exact ⟨hS, (fun z hz => .tail _ (hsub z hz))⟩
      · refine ⟨?_, ?_⟩
        · cases S' with
          | nil => trivial
          | cons y ys => exact ⟨strictSorted_cons_lt hxs y (hsub' y (.head _)), hS'⟩
        · intro z hz
          cases hz with
          | head => exact .head _
          | tail _ hz' => exact .tail _ (hsub' z hz')
    · intro ⟨hS, hsub⟩
      cases S with
      | nil => left; exact ⟨trivial, (fun _ h => by cases h)⟩
      | cons y ys =>
        cases hsub y (.head _) with
        | head =>
          right
          refine ⟨ys, ⟨strictSorted_tail hS, ?_⟩, rfl⟩
          intro z hz
          have hxz := strictSorted_cons_lt hS z hz
          cases hsub z (.tail _ hz) with
          | head => omega
          | tail _ hz' => exact hz'
        | tail _ hy_rest =>
          left
          refine ⟨hS, ?_⟩
          intro z hz
          cases hz with
          | head => exact hy_rest
          | tail _ hz' =>
            have hyz := strictSorted_cons_lt hS z hz'
            have hxy := strictSorted_cons_lt hxs y hy_rest
            cases hsub z (.tail _ hz') with
            | head => omega
            | tail _ hz'' => exact hz''

theorem powerSublists_nodup {xs : List Nat} (hxs : StrictSorted xs) :
    (powerSublists xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  | cons x rest ih =>
    have hrest := strictSorted_tail hxs
    simp only [powerSublists, List.nodup_append]
    refine ⟨ih hrest, List.Pairwise.map (x :: ·) (fun _ _ hne heq => hne (List.cons.inj heq).2) (ih hrest), ?_⟩
    intro S hS1 T hT2 hEq
    subst hEq
    rcases List.mem_map.mp hT2 with ⟨S', _, rfl⟩
    have hsub := ((mem_powerSublists_iff hrest).mp hS1).2 x (.head _)
    have hlt := strictSorted_cons_lt hxs x hsub
    omega

theorem powerSublists_length (xs : List Nat) : (powerSublists xs).length = 2 ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [powerSublists, List.length_append, List.length_map, List.length_cons, ih, Nat.pow_succ]
    omega

theorem powerSublists_mem_length_le {xs S : List Nat} (hS : S ∈ powerSublists xs) :
    S.length ≤ xs.length := by
  induction xs generalizing S with
  | nil => simp [powerSublists] at hS; subst hS; decide
  | cons y ys ih =>
    simp only [powerSublists, List.mem_append, List.mem_map] at hS
    rcases hS with hS | ⟨S', hS', rfl⟩
    · have := ih hS; simp; omega
    · have := ih hS'; simp; omega

/-! ## Section 2. Elementary List Summation & Integer Helpers -/

def sumList {α : Type} (xs : List α) (f : α → Int) : Int :=
  xs.foldr (fun x acc => f x + acc) 0

theorem sumList_nil {α : Type} (f : α → Int) : sumList [] f = 0 := rfl

theorem sumList_cons {α : Type} (x : α) (xs : List α) (f : α → Int) :
    sumList (x :: xs) f = f x + sumList xs f := rfl

theorem sumList_append {α : Type} (xs ys : List α) (f : α → Int) :
    sumList (xs ++ ys) f = sumList xs f + sumList ys f := by
  induction xs with
  | nil => simp [sumList]
  | cons x rest ih => simp only [List.cons_append, sumList_cons, ih]; omega

theorem sumList_map {α β : Type} (xs : List α) (g : α → β) (f : β → Int) :
    sumList (xs.map g) f = sumList xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp only [List.map_cons, sumList_cons, ih]

theorem sumList_congr {α : Type} {xs : List α} {f g : α → Int} (h : ∀ x ∈ xs, f x = g x) :
    sumList xs f = sumList xs g := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [sumList_cons]
    rw [h x (.head _), ih (fun y hy => h y (.tail _ hy))]

theorem sumList_add {α : Type} (xs : List α) (f g : α → Int) :
    sumList xs (fun x => f x + g x) = sumList xs f + sumList xs g := by
  induction xs with
  | nil => simp [sumList]
  | cons x rest ih => simp only [sumList_cons, ih]; omega

theorem sumList_sub {α : Type} (xs : List α) (f g : α → Int) :
    sumList xs (fun x => f x - g x) = sumList xs f - sumList xs g := by
  induction xs with
  | nil => simp [sumList]
  | cons x rest ih => simp only [sumList_cons, ih]; omega

theorem sumList_mul_left {α : Type} (xs : List α) (c : Int) (f : α → Int) :
    sumList xs (fun x => c * f x) = c * sumList xs f := by
  induction xs with
  | nil => simp [sumList]
  | cons x rest ih => simp only [sumList_cons, ih, Int.mul_add]

theorem sumList_mul_right {α : Type} (xs : List α) (f : α → Int) (c : Int) :
    sumList xs (fun x => f x * c) = sumList xs f * c := by
  induction xs with
  | nil => simp [sumList]
  | cons x rest ih => simp only [sumList_cons, ih, Int.add_mul]

theorem sumList_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Int) :
    sumList xs (fun x => sumList ys (fun y => f x y)) =
    sumList ys (fun y => sumList xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    simp only [sumList_nil]
    induction ys with
    | nil => rfl
    | cons y rest ih => rw [sumList_cons, ← ih]; rfl
  | cons x rest ih =>
    simp only [sumList_cons, ih, sumList_add]

theorem sumList_nonneg {α : Type} {xs : List α} {f : α → Int} (h : ∀ x ∈ xs, 0 ≤ f x) :
    0 ≤ sumList xs f := by
  induction xs with
  | nil => simp [sumList]
  | cons x rest ih =>
    simp only [sumList_cons]
    have h1 := h x (.head _)
    have h2 := ih (fun y hy => h y (.tail _ hy))
    omega

theorem sumList_le {α : Type} {xs : List α} {f g : α → Int} (h : ∀ x ∈ xs, f x ≤ g x) :
    sumList xs f ≤ sumList xs g := by
  induction xs with
  | nil => simp [sumList]
  | cons x rest ih =>
    simp only [sumList_cons]
    have h1 := h x (.head _)
    have h2 := ih (fun y hy => h y (.tail _ hy))
    omega

theorem sumList_const {α : Type} (xs : List α) (c : Int) :
    sumList xs (fun _ => c) = (xs.length : Int) * c := by
  induction xs with
  | nil => simp [sumList]
  | cons x rest ih =>
    simp only [sumList_cons, List.length_cons, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

theorem sumList_eq_zero {α : Type} {xs : List α} {f : α → Int} (h : ∀ x ∈ xs, f x = 0) :
    sumList xs f = 0 := by
  rw [sumList_congr h, sumList_const, Int.mul_zero]

theorem sumList_single {α : Type} [DecidableEq α] {xs : List α} (hnd : xs.Nodup)
    {a : α} (ha : a ∈ xs) (f : α → Int) :
    sumList xs (fun x => if x = a then f x else 0) = f a := by
  induction xs with
  | nil => cases ha
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [sumList_cons]
    cases ha with
    | head =>
      simp only [↓reduceIte]
      have hz : sumList rest (fun y => if y = a then f y else 0) = 0 :=
        sumList_eq_zero (fun y hy => by
          have hne : y ≠ a := fun h => hnd.1 (h ▸ hy)
          simp [hne])
      rw [hz]; omega
    | tail _ hmem =>
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hmem)
      simp only [hne, ↓reduceIte, Int.zero_add]
      exact ih hnd.2 hmem

/-- Reindex a sum over a nodup superset `ys` when `f` vanishes outside nodup `xs ⊆ ys`. -/
theorem sumList_subset_eq {α : Type} [DecidableEq α] {xs ys : List α}
    (hndX : xs.Nodup) (hndY : ys.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys)
    (f : α → Int) (hzero : ∀ y ∈ ys, y ∉ xs → f y = 0) :
    sumList ys f = sumList xs f := by
  have hrew : sumList ys f = sumList ys (fun y => sumList xs (fun x => if y = x then f y else 0)) := by
    apply sumList_congr; intro y hy
    by_cases hmem : y ∈ xs
    · have := sumList_single hndX hmem (fun _ => f y)
      have hflip : sumList xs (fun x => if y = x then f y else 0) =
                   sumList xs (fun x => if x = y then f y else 0) :=
        sumList_congr (fun x _ => by
          by_cases h : x = y
          · subst h; simp
          · have h' : y ≠ x := Ne.symm h; simp [h, h'])
      rw [hflip, this]
    · rw [hzero y hy hmem]
      symm; exact sumList_eq_zero (fun x hx => by
        have hne : y ≠ x := fun h => hmem (h ▸ hx)
        simp [hne])
  rw [hrew, sumList_swap]
  apply sumList_congr; intro x hx
  exact sumList_single hndY (hsub x hx) f

/-- Bound a sum of nonnegative terms over a nodup list by a sum over any covering list `cs`. -/
theorem sumList_nonneg_le_cover {α : Type} [DecidableEq α] {xs cs : List α}
    (hndX : xs.Nodup) (f : α → Int) (hnn : ∀ x, 0 ≤ f x)
    (hcov : ∀ x ∈ xs, f x ≠ 0 → x ∈ cs) :
    sumList xs f ≤ sumList cs f := by
  induction xs generalizing cs with
  | nil => exact sumList_nonneg (fun y _ => hnn y)
  | cons x rest ih =>
    rw [List.nodup_cons] at hndX
    simp only [sumList_cons]
    by_cases hfx : f x = 0
    · rw [hfx, Int.zero_add]
      exact ih hndX.2 (fun y hy hfy => hcov y (.tail _ hy) hfy)
    · have hx_in : x ∈ cs := hcov x (.head _) hfx
      -- Split cs via cs.erase x: sumList cs f = f x + sumList (cs.erase x) f
      have hsplit : ∀ (ys : List α) (a : α), a ∈ ys → sumList ys f = f a + sumList (ys.erase a) f := by
        intro ys a ha
        induction ys with
        | nil => cases ha
        | cons y resty ihy =>
          simp only [List.erase]
          by_cases hya : y == a
          · have hEq : y = a := beq_iff_eq.mp hya
            subst hEq; simp [sumList_cons]
          · have hne : y ≠ a := fun h => hya (beq_iff_eq.mpr h)
            have ha' : a ∈ resty := by
              cases ha with
              | head => exact False.elim (hne rfl)
              | tail _ hm => exact hm
            simp only [hya, sumList_cons]
            have := ihy ha'; omega
      rw [hsplit cs x hx_in]
      have hrec := ih hndX.2 (fun y hy hfy => by
        have hne : y ≠ x := fun h => hndX.1 (h ▸ hy)
        exact (List.mem_erase_of_ne hne).mpr (hcov y (.tail _ hy) hfy))
      omega

theorem nodup_map_of_inj_on {α β : Type} {xs : List α} {g : α → β}
    (hnd : xs.Nodup) (hinj : ∀ a ∈ xs, ∀ b ∈ xs, g a = g b → a = b) : (xs.map g).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun a ha b hb => hinj a (.tail _ ha) b (.tail _ hb))⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hgy⟩
    have hEq := hinj y (.tail _ hy) x (.head _) hgy
    exact hnd.1 (hEq ▸ hy)

theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have h := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)
    rw [Int.neg_mul_neg] at h; exact h

theorem int_pow_nonneg {a : Int} (ha : 0 ≤ a) (n : Nat) : 0 ≤ a ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Int.pow_succ]; exact Int.mul_nonneg ih ha

theorem int_pow_pos {a : Int} (ha : 0 < a) (n : Nat) : 0 < a ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Int.pow_succ]; exact Int.mul_pos ih ha

theorem int_pow_le_pow {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) (n : Nat) : a ^ n ≤ b ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Int.pow_succ, Int.pow_succ]
    have hb : 0 ≤ b := by omega
    have h1 := Int.mul_le_mul_of_nonneg_right ih ha
    have h2 := Int.mul_le_mul_of_nonneg_left hab (int_pow_nonneg hb k)
    omega

theorem int_abs_mul (x y : Int) : ((x * y).natAbs : Int) = (x.natAbs : Int) * (y.natAbs : Int) := by
  rw [Int.natAbs_mul, Int.natCast_mul]

theorem int_abs_pow (x : Int) (n : Nat) : ((x ^ n).natAbs : Int) = (x.natAbs : Int) ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Int.pow_succ, Int.pow_succ, int_abs_mul, ih]

theorem int_abs_add_le (x y : Int) : ((x + y).natAbs : Int) ≤ (x.natAbs : Int) + (y.natAbs : Int) := by
  have h := Int.natAbs_add_le x y; omega

theorem sumList_natAbs_le {α : Type} (xs : List α) (f : α → Int) :
    ((sumList xs f).natAbs : Int) ≤ sumList xs (fun x => ((f x).natAbs : Int)) := by
  induction xs with
  | nil => simp [sumList]
  | cons x rest ih =>
    simp only [sumList_cons]
    have h := int_abs_add_le (f x) (sumList rest f)
    omega

/-- Elementary integer Cauchy–Schwarz: `2 * w * x * y ≥ -|w| * (x^2 + y^2)`. -/
theorem two_mul_ge_neg_abs_sq (w x y : Int) :
    -((w.natAbs : Int) * (x * x + y * y)) ≤ 2 * (x * y * w) := by
  by_cases hw : 0 ≤ w
  · have habs : (w.natAbs : Int) = w := Int.natAbs_of_nonneg hw
    rw [habs]
    have hsq : 0 ≤ w * ((x + y) * (x + y)) := Int.mul_nonneg hw (sq_nonneg_int (x + y))
    have hexp : w * ((x + y) * (x + y)) = w * (x * x + y * y) + 2 * (x * y * w) := by
      have h1 : (x + y) * (x + y) = x * x + y * y + 2 * (x * y) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x]; omega
      rw [h1, Int.mul_add]; have h2 : w * (2 * (x * y)) = 2 * (x * y * w) := by ac_rfl
      rw [h2]
    omega
  · have hmw : 0 ≤ -w := by omega
    have habs : (w.natAbs : Int) = -w := by
      cases w with
      | ofNat n => omega
      | negSucc n => simp
    rw [habs]
    have hsq : 0 ≤ (-w) * ((x - y) * (x - y)) := Int.mul_nonneg hmw (sq_nonneg_int (x - y))
    have hexp : (-w) * ((x - y) * (x - y)) = (-w) * (x * x + y * y) + 2 * (x * y * w) := by
      have h1 : (x - y) * (x - y) = x * x + y * y - 2 * (x * y) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y x]; omega
      rw [h1, Int.mul_sub]
      have h2 : (-w) * (2 * (x * y)) = -(2 * (x * y * w)) := by rw [Int.neg_mul]; congr 1; ac_rfl
      rw [h2]; omega
    omega

/-! ## Section 3. Exact Order-`t` Lasserre Model on `H_k(N)` & Integral Soundness -/

/-- A subset `S` contains a nontrivial `k`-term arithmetic progression. -/
def HasKAP (k : Nat) (S : List Nat) : Prop :=
  ∃ a d : Nat, 0 < d ∧ ∀ j : Nat, j < k → a + j * d ∈ S

/-- Decidable check for `HasKAP k S` on finite lists (bounded search over pairs in `S`). -/
def hasKAPBool (k : Nat) (S : List Nat) : Bool :=
  if k == 0 then true
  else if k == 1 then !S.isEmpty
  else
    S.any fun a =>
      S.any fun b =>
        a < b && (List.range k).all (fun j => S.contains (a + j * (b - a)))

theorem hasKAPBool_eq_true_iff {k : Nat} (hk : 2 ≤ k) (S : List Nat) :
    hasKAPBool k S = true ↔ HasKAP k S := by
  unfold hasKAPBool HasKAP
  have hk0 : (k == 0) = false := by cases k <;> simp_all
  have hk1 : (k == 1) = false := by cases k with | zero => omega | succ k' => cases k' <;> simp_all
  simp only [hk0, hk1, Bool.false_eq_true, ↓reduceIte, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, List.mem_range, List.contains_eq_mem]
  constructor
  · rintro ⟨a, _, b, _, hab, hall⟩
    exact ⟨a, b - a, by omega, hall⟩
  · rintro ⟨a, d, hd, hall⟩
    refine ⟨a, ?_, a + d, ?_, by omega, ?_⟩
    · have := hall 0 (by omega); simpa using this
    · have := hall 1 (by omega); simpa using this
    · intro j hj
      have hEq : a + d - a = d := by omega
      rw [hEq]; exact hall j hj

/-- Order-`t` Lasserre quadratic form on `[0, N)`. -/
def quadLt (N t : Nat) (μ : List Nat → Int) (v : List Nat → Int) : Int :=
  sumList (rowsOf N t) (fun I => sumList (rowsOf N t) (fun J => v I * v J * μ (unionSorted I J)))

/-- Linear objective `∑_{i < N} μ({i})`. -/
def sumObjLt (N : Nat) (μ : List Nat → Int) : Int :=
  sumList (List.range N) (fun i => μ [i])

/-- Exact integer-scaled Order-`t` Lasserre feasibility (`L_t(H_k(N))`). -/
structure FeasibleLt (N t k : Nat) (D : Int) (μ : List Nat → Int) : Prop where
  D_pos : 0 < D
  norm : μ [] = D
  kap_zero : ∀ S : List Nat, HasKAP k S → μ S = 0
  psd : ∀ v : List Nat → Int, 0 ≤ quadLt N t μ v

/-- Nonnegative Order-`t` Lasserre feasibility (`L_t^+(H_k(N))`). -/
structure FeasibleLtPos (N t k : Nat) (D : Int) (μ : List Nat → Int) extends FeasibleLt N t k D μ where
  nonneg : ∀ S : List Nat, 0 ≤ μ S

/-- **Integral Soundness (Statement Fidelity):** Every `k`-AP-free subset `A ⊆ [0, N)` yields
    a rank-1 `FeasibleLtPos N t k 1` moment vector whose objective equals `|A|`. -/
theorem integral_Lt_feasible (N t k : Nat) (A : Nat → Bool)
    (hfree : ∀ a d : Nat, 0 < d → ¬ ∀ j : Nat, j < k → a + j * d < N ∧ A (a + j * d) = true) :
    let μ : List Nat → Int := fun S => if S.all (fun x => decide (x < N) && A x) then 1 else 0
    FeasibleLtPos N t k 1 μ ∧
    sumObjLt N μ = sumList (List.range N) (fun i => if A i then 1 else 0) := by
  intro μ
  have hμ_mul : ∀ I J : List Nat, μ (unionSorted I J) = μ I * μ J := by
    intro I J
    dsimp only [μ]
    have hall : (unionSorted I J).all (fun x => decide (x < N) && A x) =
                (I.all (fun x => decide (x < N) && A x) && J.all (fun x => decide (x < N) && A x)) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, mem_unionSorted]
      constructor
      · intro h; exact ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩
      · rintro ⟨h1, h2⟩ x (hx | hx)
        · exact h1 x hx
        · exact h2 x hx
    rw [hall]
    cases I.all (fun x => decide (x < N) && A x) <;>
    cases J.all (fun x => decide (x < N) && A x) <;> rfl
  refine ⟨⟨⟨by decide, rfl, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro S ⟨a, d, hd, hAP⟩
    dsimp only [μ]
    split
    · next hall =>
      exfalso
      apply hfree a d hd
      intro j hj
      have hmem := hAP j hj
      rw [List.all_eq_true] at hall
      have h1 := hall (a + j * d) hmem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      exact h1
    · rfl
  · intro v
    unfold quadLt
    have hsq : sumList (rowsOf N t) (fun I => sumList (rowsOf N t) (fun J => v I * v J * μ (unionSorted I J))) =
               (sumList (rowsOf N t) (fun I => v I * μ I)) * (sumList (rowsOf N t) (fun J => v J * μ J)) := by
      rw [← sumList_mul_right]
      apply sumList_congr; intro I _
      rw [← sumList_mul_left]
      apply sumList_congr; intro J _
      rw [hμ_mul I J]; ac_rfl
    rw [hsq]
    exact sq_nonneg_int _
  · intro S; dsimp only [μ]; split <;> decide
  · unfold sumObjLt
    apply sumList_congr; intro i hi
    rw [List.mem_range] at hi
    dsimp only [μ]
    simp [hi]

/-! ## Section 4. Exact Integer Bernoulli–Walsh Parseval Identity & Möbius Inversion -/

/-- Exact integer-scaled Bernoulli(`a / (a + b)`) moment function at order `t`. -/
def muBern (t : Nat) (a b : Int) (U : List Nat) : Int :=
  a ^ U.length * (a + b) ^ (2 * t - U.length)

/-- Truncated Bernoulli moment vector: zero on every `k`-AP-containing set. -/
def muTrunc (t k : Nat) (a b : Int) (U : List Nat) : Int :=
  if hasKAPBool k U then 0 else muBern t a b U

/-- Exact integer Walsh transform `F_S(v) = ∑_{I ⊇ S} a^(|I|-|S|) (a+b)^(t-|I|) v(I)`. -/
def walshF (N t : Nat) (a b : Int) (v : List Nat → Int) (S : List Nat) : Int :=
  sumList (rowsOf N t) (fun I =>
    if S.all (fun x => I.contains x) then
      a ^ (I.length - S.length) * (a + b) ^ (t - I.length) * v I
    else 0)

theorem subset_bool_iff {S I : List Nat} :
    S.all (fun x => I.contains x) = true ↔ ∀ x ∈ S, x ∈ I := by
  simp only [List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq]

/-- Binomial identity over `powerSublists`: `∑_{S ⊆ L} a^(|L|-|S|) b^|S| = (a + b)^|L|`. -/
theorem sum_powerSublists_binom (L : List Nat) (a b : Int) :
    sumList (powerSublists L) (fun S => a ^ (L.length - S.length) * b ^ S.length) = (a + b) ^ L.length := by
  induction L with
  | nil => simp [powerSublists, sumList]
  | cons x rest ih =>
    simp only [powerSublists, sumList_append, sumList_map, List.length_cons]
    have h1 : sumList (powerSublists rest) (fun S => a ^ (rest.length + 1 - S.length) * b ^ S.length) =
              a * sumList (powerSublists rest) (fun S => a ^ (rest.length - S.length) * b ^ S.length) := by
      rw [← sumList_mul_left]
      apply sumList_congr; intro S hS
      have hl := powerSublists_mem_length_le hS
      have hexp : rest.length + 1 - S.length = (rest.length - S.length) + 1 := by omega
      rw [hexp, Int.pow_succ]; ac_rfl
    have h2 : sumList (powerSublists rest) (fun S => a ^ (rest.length + 1 - (S.length + 1)) * b ^ (S.length + 1)) =
              b * sumList (powerSublists rest) (fun S => a ^ (rest.length - S.length) * b ^ S.length) := by
      rw [← sumList_mul_left]
      apply sumList_congr; intro S _
      have hexp : rest.length + 1 - (S.length + 1) = rest.length - S.length := by omega
      rw [hexp, Int.pow_succ]; ac_rfl
    rw [h1, h2, ih, ← Int.add_mul, Int.pow_succ, Int.mul_comm]

/-- Alternating binomial cancellation: `∑_{S ⊆ L} (-a)^|S| * a^(|L|-|S|) = if L = [] then 1 else 0`. -/
theorem sum_powerSublists_alt_a (L : List Nat) (a : Int) :
    sumList (powerSublists L) (fun S => (-a) ^ S.length * a ^ (L.length - S.length)) =
    if L = [] then 1 else 0 := by
  have h := sum_powerSublists_binom L a (-a)
  have hcomm : sumList (powerSublists L) (fun S => (-a) ^ S.length * a ^ (L.length - S.length)) =
               sumList (powerSublists L) (fun S => a ^ (L.length - S.length) * (-a) ^ S.length) :=
    sumList_congr (fun _ _ => Int.mul_comm _ _)
  rw [hcomm, h]
  have hzero : a + (-a) = 0 := by omega
  rw [hzero]
  cases L with
  | nil => simp
  | cons x rest => simp [Int.pow_succ]

/-- **Exact Integer Bernoulli–Walsh Parseval Identity (All `N, t, a, b`):**
    `quadLt N t (muBern t a b) v = ∑_{S ∈ rowsOf N t} (a * b)^|S| * (walshF N t a b v S)^2`. -/
theorem bernoulli_walsh_quad_eq (N t : Nat) (a b : Int) (v : List Nat → Int) :
    quadLt N t (muBern t a b) v =
    sumList (rowsOf N t) (fun S => (a * b) ^ S.length * (walshF N t a b v S * walshF N t a b v S)) := by
  have hrhs :
      sumList (rowsOf N t) (fun S => (a * b) ^ S.length * (walshF N t a b v S * walshF N t a b v S)) =
      sumList (rowsOf N t) (fun I => sumList (rowsOf N t) (fun J =>
        v I * v J *
        sumList (rowsOf N t) (fun S =>
          if S.all (fun x => I.contains x) && S.all (fun x => J.contains x) then
            (a * b) ^ S.length *
              (a ^ (I.length - S.length) * (a + b) ^ (t - I.length)) *
              (a ^ (J.length - S.length) * (a + b) ^ (t - J.length))
          else 0))) := by
    have hstep1 :
        sumList (rowsOf N t) (fun S => (a * b) ^ S.length * (walshF N t a b v S * walshF N t a b v S)) =
        sumList (rowsOf N t) (fun S => sumList (rowsOf N t) (fun I => sumList (rowsOf N t) (fun J =>
          v I * v J *
            (if S.all (fun x => I.contains x) && S.all (fun x => J.contains x) then
              (a * b) ^ S.length *
                (a ^ (I.length - S.length) * (a + b) ^ (t - I.length)) *
                (a ^ (J.length - S.length) * (a + b) ^ (t - J.length))
            else 0)))) := by
      apply sumList_congr; intro S _
      unfold walshF
      rw [← sumList_mul_right, ← sumList_mul_left]
      apply sumList_congr; intro I _
      rw [← sumList_mul_left, ← sumList_mul_left]
      apply sumList_congr; intro J _
      cases hI : S.all (fun x => I.contains x) <;>
      cases hJ : S.all (fun x => J.contains x) <;>
      simp only [Bool.false_and, Bool.and_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Int.mul_zero, Int.zero_mul]
      ac_rfl
    rw [hstep1, sumList_swap]
    apply sumList_congr; intro I _
    rw [sumList_swap]
    apply sumList_congr; intro J _
    rw [← sumList_mul_left]
  rw [hrhs]
  unfold quadLt
  apply sumList_congr; intro I hI
  apply sumList_congr; intro J hJ
  congr 1
  rcases mem_rowsOf_iff.mp hI with ⟨hIs, hIlt, hIlen⟩
  rcases mem_rowsOf_iff.mp hJ with ⟨hJs, hJlt, hJlen⟩
  have hLs : StrictSorted (interSorted I J) := interSorted_strictSorted hIs hJs
  have hLlenI : (interSorted I J).length ≤ I.length := interSorted_length_le_left I J
  have hLlenJ : (interSorted I J).length ≤ J.length := interSorted_length_le_right I J
  have hsub_rows : ∀ S ∈ powerSublists (interSorted I J), S ∈ rowsOf N t := by
    intro S hS
    rcases (mem_powerSublists_iff hLs).mp hS with ⟨hSs, hSsub⟩
    refine mem_rowsOf_iff.mpr ⟨hSs, ?_, ?_⟩
    · intro z hz; exact hIlt z ((mem_interSorted hIs hJs).mp (hSsub z hz)).1
    · have hSlenL := powerSublists_mem_length_le hS
      omega
  have hreidx := sumList_subset_eq (powerSublists_nodup hLs) (rowsOf_nodup N t) hsub_rows
    (fun S => if S.all (fun x => I.contains x) && S.all (fun x => J.contains x) then
      (a * b) ^ S.length *
        (a ^ (I.length - S.length) * (a + b) ^ (t - I.length)) *
        (a ^ (J.length - S.length) * (a + b) ^ (t - J.length))
      else 0)
    (fun S hS hnot => by
      cases hcond : (S.all (fun x => I.contains x) && S.all (fun x => J.contains x))
      · rfl
      · exfalso; apply hnot
        simp only [Bool.and_eq_true, subset_bool_iff] at hcond
        have hSs := (mem_rowsOf_iff.mp hS).1
        exact (mem_powerSublists_iff hLs).mpr
          ⟨hSs, fun z hz => (mem_interSorted hIs hJs).mpr ⟨hcond.1 z hz, hcond.2 z hz⟩⟩)
  rw [hreidx]
  have hUI := union_inter_length (xs := I) (ys := J)
  have hterm : sumList (powerSublists (interSorted I J)) (fun S =>
      if S.all (fun x => I.contains x) && S.all (fun x => J.contains x) then
        (a * b) ^ S.length *
          (a ^ (I.length - S.length) * (a + b) ^ (t - I.length)) *
          (a ^ (J.length - S.length) * (a + b) ^ (t - J.length))
      else 0) =
      (a ^ (unionSorted I J).length * (a + b) ^ ((t - I.length) + (t - J.length))) *
      sumList (powerSublists (interSorted I J)) (fun S => a ^ ((interSorted I J).length - S.length) * b ^ S.length) := by
    rw [← sumList_mul_left]
    apply sumList_congr; intro S hS
    rcases (mem_powerSublists_iff hLs).mp hS with ⟨_, hSsub⟩
    have hcond : (S.all (fun x => I.contains x) && S.all (fun x => J.contains x)) = true := by
      simp only [Bool.and_eq_true, subset_bool_iff]
      exact ⟨fun z hz => ((mem_interSorted hIs hJs).mp (hSsub z hz)).1,
             fun z hz => ((mem_interSorted hIs hJs).mp (hSsub z hz)).2⟩
    rw [hcond]; simp only [↓reduceIte]
    have hSlenL := powerSublists_mem_length_le hS
    have ha_exp : S.length + (I.length - S.length) + (J.length - S.length) =
                  (unionSorted I J).length + ((interSorted I J).length - S.length) := by omega
    rw [Int.mul_pow, Int.pow_add]
    have hpow_a : a ^ S.length * a ^ (I.length - S.length) * a ^ (J.length - S.length) =
                  a ^ (unionSorted I J).length * a ^ ((interSorted I J).length - S.length) := by
      rw [← Int.pow_add, ← Int.pow_add, ← Int.pow_add, ha_exp]
    calc a ^ S.length * b ^ S.length * (a ^ (I.length - S.length) * (a + b) ^ (t - I.length)) *
          (a ^ (J.length - S.length) * (a + b) ^ (t - J.length))
      _ = (a ^ S.length * a ^ (I.length - S.length) * a ^ (J.length - S.length)) *
          b ^ S.length * ((a + b) ^ (t - I.length) * (a + b) ^ (t - J.length)) := by ac_rfl
      _ = (a ^ (unionSorted I J).length * a ^ ((interSorted I J).length - S.length)) *
          b ^ S.length * ((a + b) ^ (t - I.length) * (a + b) ^ (t - J.length)) := by rw [hpow_a]
      _ = a ^ (unionSorted I J).length * ((a + b) ^ (t - I.length) * (a + b) ^ (t - J.length)) *
          (a ^ ((interSorted I J).length - S.length) * b ^ S.length) := by ac_rfl
  rw [hterm, sum_powerSublists_binom]
  unfold muBern
  have hpow_ab : (t - I.length) + (t - J.length) + (interSorted I J).length =
                 2 * t - (unionSorted I J).length := by omega
  rw [Int.mul_assoc, ← Int.pow_add, hpow_ab]

/-- **Exact Integer Möbius Inversion:** Recovers `(a + b)^(t - |I|) * v(I)` from `walshF`. -/
theorem mobius_invert_walshF (N t : Nat) (a b : Int) (v : List Nat → Int)
    {I : List Nat} (hI : I ∈ rowsOf N t) :
    (a + b) ^ (t - I.length) * v I =
    sumList (rowsOf N t) (fun S =>
      if I.all (fun x => S.contains x) then
        (-a) ^ (S.length - I.length) * walshF N t a b v S
      else 0) := by
  have h1 :
      sumList (rowsOf N t) (fun S =>
        if I.all (fun x => S.contains x) then
          (-a) ^ (S.length - I.length) * walshF N t a b v S
        else 0) =
      sumList (rowsOf N t) (fun J =>
        (a + b) ^ (t - J.length) * v J *
        sumList (rowsOf N t) (fun S =>
          if I.all (fun x => S.contains x) && S.all (fun x => J.contains x) then
            (-a) ^ (S.length - I.length) * a ^ (J.length - S.length)
          else 0)) := by
    have hstep :
        sumList (rowsOf N t) (fun S =>
          if I.all (fun x => S.contains x) then
            (-a) ^ (S.length - I.length) * walshF N t a b v S
          else 0) =
        sumList (rowsOf N t) (fun S => sumList (rowsOf N t) (fun J =>
          (a + b) ^ (t - J.length) * v J *
            (if I.all (fun x => S.contains x) && S.all (fun x => J.contains x) then
              (-a) ^ (S.length - I.length) * a ^ (J.length - S.length)
            else 0))) := by
      apply sumList_congr; intro S _
      unfold walshF
      cases hIS : I.all (fun x => S.contains x)
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        symm; exact sumList_eq_zero (fun _ _ => by simp)
      · simp only [Bool.true_and, ↓reduceIte, ← sumList_mul_left]
        apply sumList_congr; intro J _
        cases hSJ : S.all (fun x => J.contains x)
        · simp
        · simp only [↓reduceIte]; ac_rfl
    rw [hstep, sumList_swap]
    apply sumList_congr; intro J _
    rw [← sumList_mul_left]
  rw [h1]
  have hsingle : ∀ J ∈ rowsOf N t,
      (a + b) ^ (t - J.length) * v J *
        sumList (rowsOf N t) (fun S =>
          if I.all (fun x => S.contains x) && S.all (fun x => J.contains x) then
            (-a) ^ (S.length - I.length) * a ^ (J.length - S.length)
          else 0) =
      if J = I then (a + b) ^ (t - J.length) * v J else 0 := by
    intro J hJ
    rcases mem_rowsOf_iff.mp hI with ⟨hIs, hIlt, hIlen⟩
    rcases mem_rowsOf_iff.mp hJ with ⟨hJs, hJlt, hJlen⟩
    by_cases hIJ : ∀ x ∈ I, x ∈ J
    · let D := J.filter (fun x => !I.contains x)
      have hDs : StrictSorted D := strictSorted_filter _ hJs
      have hmemD : ∀ x, x ∈ D ↔ x ∈ J ∧ x ∉ I := by
        intro x; simp [D]
      have hdisj : ∀ T ∈ powerSublists D, interSorted I T = [] := by
        intro T hT
        rcases (mem_powerSublists_iff hDs).mp hT with ⟨hTs, hTsub⟩
        cases hq : interSorted I T with
        | nil => rfl
        | cons w ws =>
          exfalso
          have hw : w ∈ interSorted I T := by rw [hq]; exact .head _
          have ⟨hwI, hwT⟩ := (mem_interSorted hIs hTs).mp hw
          exact ((hmemD w).mp (hTsub w hwT)).2 hwI
      have hlen_union : ∀ T ∈ powerSublists D, (unionSorted I T).length = I.length + T.length := by
        intro T hT
        have h := union_inter_length (xs := I) (ys := T)
        rw [hdisj T hT] at h; simp at h; omega
      have hJ_eq_union : J = unionSorted I D := by
        apply strictSorted_eq_of_mem_iff hJs (unionSorted_strictSorted hIs hDs)
        intro z
        rw [mem_unionSorted, hmemD]
        by_cases hzI : z ∈ I
        · exact ⟨fun _ => Or.inl hzI, fun _ => hIJ z hzI⟩
        · exact ⟨fun hzJ => Or.inr ⟨hzJ, hzI⟩, fun h => by rcases h with h1 | ⟨h2, _⟩; exact False.elim (hzI h1); exact h2⟩
      have hlenJ_eq : J.length = I.length + D.length := by
        have hDmem : D ∈ powerSublists D := (mem_powerSublists_iff hDs).mpr ⟨hDs, fun _ h => h⟩
        rw [hJ_eq_union]; exact hlen_union D hDmem
      have hsub_rows : ∀ S ∈ (powerSublists D).map (unionSorted I), S ∈ rowsOf N t := by
        intro S hS
        rcases List.mem_map.mp hS with ⟨T, hT, rfl⟩
        rcases (mem_powerSublists_iff hDs).mp hT with ⟨hTs, hTsub⟩
        refine mem_rowsOf_iff.mpr ⟨unionSorted_strictSorted hIs hTs, ?_, ?_⟩
        · intro z hz
          rcases mem_unionSorted.mp hz with h1 | h2
          · exact hIlt z h1
          · exact hJlt z ((hmemD z).mp (hTsub z h2)).1
        · have hTlen := powerSublists_mem_length_le hT
          have := hlen_union T hT
          omega
      have hmap_nodup : ((powerSublists D).map (unionSorted I)).Nodup := by
        apply nodup_map_of_inj_on (powerSublists_nodup hDs)
        intro T1 hT1 T2 hT2 hEq
        rcases (mem_powerSublists_iff hDs).mp hT1 with ⟨hT1s, hT1sub⟩
        rcases (mem_powerSublists_iff hDs).mp hT2 with ⟨hT2s, hT2sub⟩
        apply strictSorted_eq_of_mem_iff hT1s hT2s
        intro z
        constructor
        · intro hz1
          have hzU : z ∈ unionSorted I T2 := hEq ▸ mem_unionSorted.mpr (Or.inr hz1)
          rcases mem_unionSorted.mp hzU with hzI | hz2
          · exfalso; exact ((hmemD z).mp (hT1sub z hz1)).2 hzI
          · exact hz2
        · intro hz2
          have hzU : z ∈ unionSorted I T1 := hEq.symm ▸ mem_unionSorted.mpr (Or.inr hz2)
          rcases mem_unionSorted.mp hzU with hzI | hz1
          · exfalso; exact ((hmemD z).mp (hT2sub z hz2)).2 hzI
          · exact hz1
      have hreidx := sumList_subset_eq hmap_nodup (rowsOf_nodup N t) hsub_rows
        (fun S => if I.all (fun x => S.contains x) && S.all (fun x => J.contains x) then
          (-a) ^ (S.length - I.length) * a ^ (J.length - S.length)
          else 0)
        (fun S hS hnot => by
          cases hcond : (I.all (fun x => S.contains x) && S.all (fun x => J.contains x))
          · rfl
          · exfalso; apply hnot
            simp only [Bool.and_eq_true, subset_bool_iff] at hcond
            have hSs := (mem_rowsOf_iff.mp hS).1
            let T := S.filter (fun x => !I.contains x)
            have hTs : StrictSorted T := strictSorted_filter _ hSs
            have hTmem : T ∈ powerSublists D :=
              (mem_powerSublists_iff hDs).mpr ⟨hTs, fun z hz => by
                simp only [T, List.mem_filter, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hz
                exact (hmemD z).mpr ⟨hcond.2 z hz.1, hz.2⟩⟩
            have hSeq : unionSorted I T = S := by
              apply strictSorted_eq_of_mem_iff (unionSorted_strictSorted hIs hTs) hSs
              intro z
              rw [mem_unionSorted]
              simp only [T, List.mem_filter, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
              by_cases hzI : z ∈ I
              · exact ⟨fun _ => hcond.1 z hzI, fun _ => Or.inl hzI⟩
              · exact ⟨fun h => by rcases h with h1 | ⟨h2, _⟩; exact False.elim (hzI h1); exact h2,
                       fun hzS => Or.inr ⟨hzS, hzI⟩⟩
            exact List.mem_map.mpr ⟨T, hTmem, hSeq⟩)
      rw [hreidx, sumList_map]
      have hsimp : sumList (powerSublists D) (fun T =>
          if I.all (fun x => (unionSorted I T).contains x) && (unionSorted I T).all (fun x => J.contains x) then
            (-a) ^ ((unionSorted I T).length - I.length) * a ^ (J.length - (unionSorted I T).length)
          else 0) =
          sumList (powerSublists D) (fun T => (-a) ^ T.length * a ^ (D.length - T.length)) := by
        apply sumList_congr; intro T hT
        rcases (mem_powerSublists_iff hDs).mp hT with ⟨_, hTsub⟩
        have hcond : (I.all (fun x => (unionSorted I T).contains x) &&
                      (unionSorted I T).all (fun x => J.contains x)) = true := by
          simp only [Bool.and_eq_true, subset_bool_iff, mem_unionSorted]
          refine ⟨fun z hz => Or.inl hz, fun z hz => ?_⟩
          rcases hz with h1 | h2
          · exact hIJ z h1
          · exact ((hmemD z).mp (hTsub z h2)).1
        rw [hcond]; simp only [↓reduceIte]
        have hlu := hlen_union T hT
        have he1 : (unionSorted I T).length - I.length = T.length := by omega
        have he2 : J.length - (unionSorted I T).length = D.length - T.length := by omega
        rw [he1, he2]
      rw [hsimp, sum_powerSublists_alt_a]
      have hD_nil_iff : D = [] ↔ J = I := by
        constructor
        · intro hnil; rw [hJ_eq_union, hnil]; cases I <;> simp [unionSorted]
        · intro hEq; subst hEq
          cases hD : D with
          | nil => rfl
          | cons w ws =>
            exfalso
            have hw : w ∈ D := by rw [hD]; exact .head _
            exact ((hmemD w).mp hw).2 ((hmemD w).mp hw).1
      by_cases hJE : J = I
      · have hDn : D = [] := hD_nil_iff.mpr hJE
        simp [hJE, hDn]
      · have hDn : D ≠ [] := fun h => hJE (hD_nil_iff.mp h)
        simp [hJE, hDn]
    · have hne : J ≠ I := fun h => hIJ (fun x hx => h ▸ hx)
      simp only [hne, ↓reduceIte]
      have hz : sumList (rowsOf N t) (fun S =>
          if I.all (fun x => S.contains x) && S.all (fun x => J.contains x) then
            (-a) ^ (S.length - I.length) * a ^ (J.length - S.length)
          else 0) = 0 := by
        apply sumList_eq_zero; intro S _
        cases hcond : (I.all (fun x => S.contains x) && S.all (fun x => J.contains x))
        · rfl
        · exfalso; apply hIJ
          simp only [Bool.and_eq_true, subset_bool_iff] at hcond
          exact fun x hx => hcond.2 x (hcond.1 x hx)
      rw [hz, Int.mul_zero]
  rw [sumList_congr hsingle, sumList_single (rowsOf_nodup N t) hI]

/-! ## Section 5. Walsh Error Kernel `W_diff` & Spectator Annihilation Lemma -/

/-- Exact integer Walsh-basis truncation error entry `W_diff(S₁, S₂)` for `k`-APs. -/
def walshErr (k : Nat) (a b : Int) (S1 S2 : List Nat) : Int :=
  sumList (powerSublists S1) (fun I =>
    sumList (powerSublists S2) (fun J =>
      if hasKAPBool k (unionSorted I J) then
        (-a) ^ (S1.length - I.length) * (-a) ^ (S2.length - J.length) *
        a ^ (unionSorted I J).length * (a + b) ^ (interSorted I J).length
      else 0))

theorem walshErr_symm (k : Nat) (a b : Int) (S1 S2 : List Nat) :
    walshErr k a b S1 S2 = walshErr k a b S2 S1 := by
  unfold walshErr
  rw [sumList_swap]
  apply sumList_congr; intro J _
  apply sumList_congr; intro I _
  rw [unionSorted_symm (xs := I) (ys := J)]
  have hinter_len : (interSorted I J).length = (interSorted J I).length := by
    have h1 := union_inter_length (xs := I) (ys := J)
    have h2 := union_inter_length (xs := J) (ys := I)
    rw [unionSorted_symm (xs := I) (ys := J)] at h1
    omega
  rw [hinter_len]
  split
  · ac_rfl
  · rfl

/-- **Exact Quadratic-Form Identity in the Walsh `F`-Basis:**
    `quadLt N t (muTrunc t k a b) v = ∑_S (ab)^|S| F_S^2 - ∑_{S1, S2} F_{S1} F_{S2} W_diff(S1, S2)`. -/
theorem quad_trunc_eq_walsh_minus_err (N t k : Nat) (a b : Int) (v : List Nat → Int) :
    quadLt N t (muTrunc t k a b) v =
    sumList (rowsOf N t) (fun S => (a * b) ^ S.length * (walshF N t a b v S * walshF N t a b v S)) -
    sumList (rowsOf N t) (fun S1 => sumList (rowsOf N t) (fun S2 =>
      walshF N t a b v S1 * walshF N t a b v S2 * walshErr k a b S1 S2)) := by
  rw [← bernoulli_walsh_quad_eq]
  have hdiff :
      quadLt N t (muBern t a b) v - quadLt N t (muTrunc t k a b) v =
      sumList (rowsOf N t) (fun I => sumList (rowsOf N t) (fun J =>
        if hasKAPBool k (unionSorted I J) then
          ((a + b) ^ (t - I.length) * v I) * ((a + b) ^ (t - J.length) * v J) *
          (a ^ (unionSorted I J).length * (a + b) ^ (interSorted I J).length)
        else 0)) := by
    unfold quadLt
    rw [← sumList_sub]
    apply sumList_congr; intro I hI
    rw [← sumList_sub]
    apply sumList_congr; intro J hJ
    rcases mem_rowsOf_iff.mp hI with ⟨_, _, hIlen⟩
    rcases mem_rowsOf_iff.mp hJ with ⟨_, _, hJlen⟩
    have hUI := union_inter_length (xs := I) (ys := J)
    unfold muTrunc muBern
    cases hasKAPBool k (unionSorted I J)
    · simp
    · simp only [↓reduceIte, Int.mul_zero, Int.sub_zero]
      have hexp : (t - I.length) + (t - J.length) + (interSorted I J).length =
                  2 * t - (unionSorted I J).length := by omega
      calc v I * v J * (a ^ (unionSorted I J).length * (a + b) ^ (2 * t - (unionSorted I J).length))
        _ = v I * v J * (a ^ (unionSorted I J).length *
            ((a + b) ^ (t - I.length) * (a + b) ^ (t - J.length) * (a + b) ^ (interSorted I J).length)) := by
              rw [← Int.pow_add, ← Int.pow_add, hexp]
        _ = ((a + b) ^ (t - I.length) * v I) * ((a + b) ^ (t - J.length) * v J) *
            (a ^ (unionSorted I J).length * (a + b) ^ (interSorted I J).length) := by ac_rfl
  -- Substitute Möbius inversion into `hdiff` and swap sums!
  have hmob :
      sumList (rowsOf N t) (fun I => sumList (rowsOf N t) (fun J =>
        if hasKAPBool k (unionSorted I J) then
          ((a + b) ^ (t - I.length) * v I) * ((a + b) ^ (t - J.length) * v J) *
          (a ^ (unionSorted I J).length * (a + b) ^ (interSorted I J).length)
        else 0)) =
      sumList (rowsOf N t) (fun S1 => sumList (rowsOf N t) (fun S2 =>
        walshF N t a b v S1 * walshF N t a b v S2 * walshErr k a b S1 S2)) := by
    -- Expand Möbius inversion on I and J, swap sums, then reindex I, J to powerSublists S1, S2!
    have hexp1 :
        sumList (rowsOf N t) (fun I => sumList (rowsOf N t) (fun J =>
          if hasKAPBool k (unionSorted I J) then
            ((a + b) ^ (t - I.length) * v I) * ((a + b) ^ (t - J.length) * v J) *
            (a ^ (unionSorted I J).length * (a + b) ^ (interSorted I J).length)
          else 0)) =
        sumList (rowsOf N t) (fun I => sumList (rowsOf N t) (fun J =>
          sumList (rowsOf N t) (fun S1 => sumList (rowsOf N t) (fun S2 =>
            walshF N t a b v S1 * walshF N t a b v S2 *
              (if I.all (fun x => S1.contains x) && J.all (fun x => S2.contains x) &&
                  hasKAPBool k (unionSorted I J) then
                (-a) ^ (S1.length - I.length) * (-a) ^ (S2.length - J.length) *
                a ^ (unionSorted I J).length * (a + b) ^ (interSorted I J).length
              else 0))))) := by
      apply sumList_congr; intro I hI
      apply sumList_congr; intro J hJ
      rw [mobius_invert_walshF N t a b v hI, mobius_invert_walshF N t a b v hJ]
      cases hkIJ : hasKAPBool k (unionSorted I J)
      · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
        symm; exact sumList_eq_zero (fun _ _ => sumList_eq_zero (fun _ _ => rfl))
      · simp only [Bool.and_true, ↓reduceIte]
        rw [← sumList_mul_right, ← sumList_mul_right]
        apply sumList_congr; intro S1 _
        rw [← sumList_mul_left, ← sumList_mul_right]
        apply sumList_congr; intro S2 _
        cases hIS1 : I.all (fun x => S1.contains x) <;>
        cases hJS2 : J.all (fun x => S2.contains x) <;>
        simp only [Bool.false_and, Bool.and_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
          Int.mul_zero, Int.zero_mul]
        ac_rfl
    rw [hexp1]
    -- Swap (I, J, S1, S2) → (S1, S2, I, J)
    rw [sumList_swap]
    have hsw1 :
        sumList (rowsOf N t) (fun J => sumList (rowsOf N t) (fun I =>
          sumList (rowsOf N t) (fun S1 => sumList (rowsOf N t) (fun S2 =>
            walshF N t a b v S1 * walshF N t a b v S2 *
              (if I.all (fun x => S1.contains x) && J.all (fun x => S2.contains x) &&
                  hasKAPBool k (unionSorted I J) then
                (-a) ^ (S1.length - I.length) * (-a) ^ (S2.length - J.length) *
                a ^ (unionSorted I J).length * (a + b) ^ (interSorted I J).length
              else 0))))) =
        sumList (rowsOf N t) (fun S1 => sumList (rowsOf N t) (fun S2 =>
          walshF N t a b v S1 * walshF N t a b v S2 *
          sumList (rowsOf N t) (fun I => sumList (rowsOf N t) (fun J =>
            if I.all (fun x => S1.contains x) && J.all (fun x => S2.contains x) &&
                hasKAPBool k (unionSorted I J) then
              (-a) ^ (S1.length - I.length) * (-a) ^ (S2.length - J.length) *
              a ^ (unionSorted I J).length * (a + b) ^ (interSorted I J).length
            else 0)))) := by
      have s1 : ∀ J, sumList (rowsOf N t) (fun I =>
          sumList (rowsOf N t) (fun S1 => sumList (rowsOf N t) (fun S2 =>
            walshF N t a b v S1 * walshF N t a b v S2 *
              (if I.all (fun x => S1.contains x) && J.all (fun x => S2.contains x) &&
                  hasKAPBool k (unionSorted I J) then
                (-a) ^ (S1.length - I.length) * (-a) ^ (S2.length - J.length) *
                a ^ (unionSorted I J).length * (a + b) ^ (interSorted I J).length
              else 0)))) =
          sumList (rowsOf N t) (fun S1 => sumList (rowsOf N t) (fun I => sumList (rowsOf N t) (fun S2 =>
            walshF N t a b v S1 * walshF N t a b v S2 *
              (if I.all (fun x => S1.contains x) && J.all (fun x => S2.contains x) &&
                  hasKAPBool k (unionSorted I J) then
                (-a) ^ (S1.length - I.length) * (-a) ^ (S2.length - J.length) *
                a ^ (unionSorted I J).length * (a + b) ^ (interSorted I J).length
              else 0)))) := fun J => sumList_swap _ _ _
      rw [sumList_congr (fun J _ => s1 J), sumList_swap]
      apply sumList_congr; intro S1 _
      have s2 : ∀ J, sumList (rowsOf N t) (fun I => sumList (rowsOf N t) (fun S2 =>
          walshF N t a b v S1 * walshF N t a b v S2 *
            (if I.all (fun x => S1.contains x) && J.all (fun x => S2.contains x) &&
                hasKAPBool k (unionSorted I J) then
              (-a) ^ (S1.length - I.length) * (-a) ^ (S2.length - J.length) *
              a ^ (unionSorted I J).length * (a + b) ^ (interSorted I J).length
            else 0))) =
          sumList (rowsOf N t) (fun S2 => sumList (rowsOf N t) (fun I =>
            walshF N t a b v S1 * walshF N t a b v S2 *
              (if I.all (fun x => S1.contains x) && J.all (fun x => S2.contains x) &&
                  hasKAPBool k (unionSorted I J) then
                (-a) ^ (S1.length - I.length) * (-a) ^ (S2.length - J.length) *
                a ^ (unionSorted I J).length * (a + b) ^ (interSorted I J).length
              else 0))) := fun J => sumList_swap _ _ _
      rw [sumList_congr (fun J _ => s2 J), sumList_swap]
      apply sumList_congr; intro S2 _
      rw [sumList_swap, ← sumList_mul_left]
      apply sumList_congr; intro I _
      rw [← sumList_mul_left]
    rw [hsw1]
    apply sumList_congr; intro S1 hS1
    apply sumList_congr; intro S2 hS2
    congr 1
    rcases mem_rowsOf_iff.mp hS1 with ⟨hS1s, hS1lt, hS1len⟩
    rcases mem_rowsOf_iff.mp hS2 with ⟨hS2s, hS2lt, hS2len⟩
    have hsub1 : ∀ I ∈ powerSublists S1, I ∈ rowsOf N t := fun I hI => by
      rcases (mem_powerSublists_iff hS1s).mp hI with ⟨hIs, hIsub⟩
      exact mem_rowsOf_iff.mpr ⟨hIs, fun z hz => hS1lt z (hIsub z hz),
        Nat.le_trans (powerSublists_mem_length_le hI) hS1len⟩
    have hsub2 : ∀ J ∈ powerSublists S2, J ∈ rowsOf N t := fun J hJ => by
      rcases (mem_powerSublists_iff hS2s).mp hJ with ⟨hJs, hJsub⟩
      exact mem_rowsOf_iff.mpr ⟨hJs, fun z hz => hS2lt z (hJsub z hz),
        Nat.le_trans (powerSublists_mem_length_le hJ) hS2len⟩
    rw [sumList_subset_eq (powerSublists_nodup hS1s) (rowsOf_nodup N t) hsub1 _ (fun I hI hnot => by
      apply sumList_eq_zero; intro J _
      cases hIS1 : I.all (fun x => S1.contains x)
      · simp
      · exfalso; apply hnot
        exact (mem_powerSublists_iff hS1s).mpr ⟨(mem_rowsOf_iff.mp hI).1, subset_bool_iff.mp hIS1⟩)]
    unfold walshErr
    apply sumList_congr; intro I hI
    have hIS1 : I.all (fun x => S1.contains x) = true :=
      subset_bool_iff.mpr ((mem_powerSublists_iff hS1s).mp hI).2
    rw [sumList_subset_eq (powerSublists_nodup hS2s) (rowsOf_nodup N t) hsub2 _ (fun J hJ hnot => by
      cases hJS2 : J.all (fun x => S2.contains x)
      · simp
      · exfalso; apply hnot
        exact (mem_powerSublists_iff hS2s).mpr ⟨(mem_rowsOf_iff.mp hJ).1, subset_bool_iff.mp hJS2⟩)]
    apply sumList_congr; intro J hJ
    have hJS2 : J.all (fun x => S2.contains x) = true :=
      subset_bool_iff.mpr ((mem_powerSublists_iff hS2s).mp hJ).2
    simp only [hIS1, hJS2, Bool.true_and]
  omega

/-- **Walsh–Spectator Annihilation Lemma (All `k ≥ 2`, All `a, b`, All Sorted `S1, S2`):**
    If `x ∈ S1 \ S2` does NOT belong to any `k`-AP contained inside `S1 ∪ S2`, then
    `walshErr k a b S1 S2 = 0` identically! -/
theorem walsh_spectator_annihilation {k : Nat} (hk : 2 ≤ k) (a b : Int)
    {S1 S2 : List Nat} (hS1 : StrictSorted S1) (hS2 : StrictSorted S2)
    {x : Nat} (hx1 : x ∈ S1) (hx2 : x ∉ S2)
    (hspec : ∀ a0 d : Nat, 0 < d → (∀ j < k, a0 + j * d ∈ unionSorted S1 S2) →
      ∀ j < k, a0 + j * d ≠ x) :
    walshErr k a b S1 S2 = 0 := by
  unfold walshErr
  -- Partition `powerSublists S1` into subsets NOT containing `x` (i.e. `powerSublists (S1.erase x)`)
  -- and their paired copies `insertSorted x I`!
  let S1' := S1.filter (fun z => z != x)
  have hS1's : StrictSorted S1' := strictSorted_filter _ hS1
  have hmemS1' : ∀ z, z ∈ S1' ↔ z ∈ S1 ∧ z ≠ x := by
    intro z; simp [S1']
  have hS1_len : S1.length = S1'.length + 1 := by
    have hnd := strictSorted_nodup hS1
    have herase : S1' = S1.erase x := by
      apply strictSorted_eq_of_mem_iff hS1's
      · -- erase of strictly sorted is strictly sorted!
        have aux : ∀ xs : List Nat, StrictSorted xs → StrictSorted (xs.erase x) := by
          intro xs hxs
          induction xs with
          | nil => trivial
          | cons y ys ih =>
            simp only [List.erase]
            by_cases hyx : y == x
            · simp only [hyx]; exact strictSorted_tail hxs
            · simp only [hyx]
              have hrec := ih (strictSorted_tail hxs)
              cases he : ys.erase x with
              | nil => trivial
              | cons w ws =>
                rw [he] at hrec
                have hw : w ∈ ys.erase x := by rw [he]; exact .head _
                have hw_ys := List.mem_of_mem_erase hw
                exact ⟨strictSorted_cons_lt hxs w hw_ys, hrec⟩
        exact aux S1 hS1
      · intro z
        rw [hmemS1']
        by_cases hzx : z = x
        · subst hzx
          simp only [ne_eq, not_true_eq_false, and_false, false_iff]
          have hnot_er : ∀ (l : List Nat), l.Nodup → z ∉ l.erase z := by
            intro l hndl
            induction l with
            | nil => simp
            | cons y ys ihl =>
              rw [List.nodup_cons] at hndl
              simp only [List.erase]
              by_cases hyz : y == z
              · have hEq : y = z := beq_iff_eq.mp hyz; subst hEq; simp [hndl.1]
              · have hne : y ≠ z := fun h => hyz (beq_iff_eq.mpr h)
                simp only [hyz, List.mem_cons]
                rintro (rfl | hm)
                · exact hne rfl
                · exact ihl hndl.2 hm
          exact hnot_er S1 hnd
        · rw [List.mem_erase_of_ne hzx]; simp [hzx]
    rw [herase]
    have hle := List.length_erase_of_mem hx1
    have hpos : 0 < S1.length := by cases S1 with | nil => cases hx1 | cons _ _ => simp
    omega
  -- Express `powerSublists S1` as the disjoint union of `powerSublists S1'` and `map (insertSorted x)`!
  let L0 := powerSublists S1'
  let L1 := L0.map (insertSorted x)
  have hL0_nd : L0.Nodup := powerSublists_nodup hS1's
  have hL1_nd : L1.Nodup := by
    apply nodup_map_of_inj_on hL0_nd
    intro I1 hI1 I2 hI2 hEq
    rcases (mem_powerSublists_iff hS1's).mp hI1 with ⟨hI1s, hI1sub⟩
    rcases (mem_powerSublists_iff hS1's).mp hI2 with ⟨hI2s, hI2sub⟩
    apply strictSorted_eq_of_mem_iff hI1s hI2s
    intro z
    constructor
    · intro hz1
      have hne : z ≠ x := ((hmemS1' z).mp (hI1sub z hz1)).2
      have hm : z ∈ insertSorted x I2 := hEq ▸ mem_insertSorted.mpr (Or.inr hz1)
      rcases mem_insertSorted.mp hm with rfl | hz2
      · exact False.elim (hne rfl)
      · exact hz2
    · intro hz2
      have hne : z ≠ x := ((hmemS1' z).mp (hI2sub z hz2)).2
      have hm : z ∈ insertSorted x I1 := hEq.symm ▸ mem_insertSorted.mpr (Or.inr hz2)
      rcases mem_insertSorted.mp hm with rfl | hz1
      · exact False.elim (hne rfl)
      · exact hz1
  have hdisj01 : ∀ I ∈ L0, ∀ I' ∈ L1, I ≠ I' := by
    intro I hI I' hI' hEq
    subst hEq
    rcases List.mem_map.mp hI' with ⟨I0, _, hEq'⟩
    have hx_in : x ∈ I := hEq' ▸ mem_insertSorted.mpr (Or.inl rfl)
    have hsub := ((mem_powerSublists_iff hS1's).mp hI).2 x hx_in
    exact ((hmemS1' x).mp hsub).2 rfl
  have happ_nd : (L0 ++ L1).Nodup := List.nodup_append.mpr ⟨hL0_nd, hL1_nd, hdisj01⟩
  have hsub_all : ∀ I ∈ L0 ++ L1, I ∈ powerSublists S1 := by
    intro I hI
    rcases List.mem_append.mp hI with h0 | h1
    · rcases (mem_powerSublists_iff hS1's).mp h0 with ⟨hIs, hIsub⟩
      exact (mem_powerSublists_iff hS1).mpr ⟨hIs, fun z hz => ((hmemS1' z).mp (hIsub z hz)).1⟩
    · rcases List.mem_map.mp h1 with ⟨I0, hI0, rfl⟩
      rcases (mem_powerSublists_iff hS1's).mp hI0 with ⟨hI0s, hI0sub⟩
      refine (mem_powerSublists_iff hS1).mpr ⟨insertSorted_strictSorted hI0s, ?_⟩
      intro z hz
      rcases mem_insertSorted.mp hz with rfl | hz0
      · exact hx1
      · exact ((hmemS1' z).mp (hI0sub z hz0)).1
  have hcover_all : ∀ I ∈ powerSublists S1, I ∉ L0 ++ L1 → False := by
    intro I hI hnot
    rcases (mem_powerSublists_iff hS1).mp hI with ⟨hIs, hIsub⟩
    by_cases hxI : x ∈ I
    · apply hnot; apply List.mem_append.mpr; right
      let I0 := I.filter (fun z => z != x)
      have hI0s : StrictSorted I0 := strictSorted_filter _ hIs
      have hI0mem : I0 ∈ L0 := (mem_powerSublists_iff hS1's).mpr ⟨hI0s, fun z hz => by
        simp only [I0, List.mem_filter, bne_iff_ne] at hz
        exact (hmemS1' z).mpr ⟨hIsub z hz.1, hz.2⟩⟩
      have hIeq : insertSorted x I0 = I := by
        apply strictSorted_eq_of_mem_iff (insertSorted_strictSorted hI0s) hIs
        intro z
        rw [mem_insertSorted]
        simp only [I0, List.mem_filter, bne_iff_ne]
        by_cases hzx : z = x
        · subst hzx; simp [hxI]
        · simp [hzx]
      exact List.mem_map.mpr ⟨I0, hI0mem, hIeq⟩
    · apply hnot; apply List.mem_append.mpr; left
      exact (mem_powerSublists_iff hS1's).mpr ⟨hIs, fun z hz => (hmemS1' z).mpr ⟨hIsub z hz, fun h => hxI (h ▸ hz)⟩⟩
  rw [sumList_subset_eq happ_nd (powerSublists_nodup hS1) hsub_all _ (fun I hI hnot => False.elim (hcover_all I hI hnot))]
  rw [sumList_append, sumList_map, ← sumList_add]
  apply sumList_eq_zero; intro I hI
  rw [← sumList_add]
  apply sumList_eq_zero; intro J hJ
  rcases (mem_powerSublists_iff hS1's).mp hI with ⟨hIs, hIsub⟩
  rcases (mem_powerSublists_iff hS2).mp hJ with ⟨hJs, hJsub⟩
  have hxI : x ∉ I := fun hm => ((hmemS1' x).mp (hIsub x hm)).2 rfl
  have hxJ : x ∉ J := fun hm => hx2 (hJsub x hm)
  -- `insertSorted x I` has length `I.length + 1`
  have hins_len : (insertSorted x I).length = I.length + 1 := by
    have aux : ∀ (ys : List Nat), StrictSorted ys → x ∉ ys → (insertSorted x ys).length = ys.length + 1 := by
      intro ys hys hxys
      induction ys with
      | nil => simp [insertSorted]
      | cons y rest ih =>
        unfold insertSorted
        by_cases hxy : x < y
        · simp [hxy]
        · by_cases hyx : y < x
          · simp only [hxy, hyx, ↓reduceIte, List.length_cons]
            exact congrArg (· + 1) (ih (strictSorted_tail hys) (fun hm => hxys (.tail _ hm)))
          · exfalso
            have hEq : x = y := by omega
            exact hxys (hEq ▸ .head _)
    exact aux I hIs hxI
  have hIlen_le : I.length ≤ S1'.length := powerSublists_mem_length_le hI
  -- `interSorted (insertSorted x I) J = interSorted I J` (since `x ∉ J`)
  have hinter_eq : interSorted (insertSorted x I) J = interSorted I J := by
    apply strictSorted_eq_of_mem_iff
      (interSorted_strictSorted (insertSorted_strictSorted hIs) hJs)
      (interSorted_strictSorted hIs hJs)
    intro z
    rw [mem_interSorted (insertSorted_strictSorted hIs) hJs, mem_interSorted hIs hJs, mem_insertSorted]
    constructor
    · rintro ⟨rfl | hzI, hzJ⟩
      · exact False.elim (hxJ hzJ)
      · exact ⟨hzI, hzJ⟩
    · rintro ⟨hzI, hzJ⟩; exact ⟨Or.inr hzI, hzJ⟩
  have hunion_len : (unionSorted (insertSorted x I) J).length = (unionSorted I J).length + 1 := by
    have h1 := union_inter_length (xs := insertSorted x I) (ys := J)
    have h2 := union_inter_length (xs := I) (ys := J)
    rw [hins_len, hinter_eq] at h1
    omega
  -- `hasKAPBool k (unionSorted (insertSorted x I) J) = hasKAPBool k (unionSorted I J)`!
  have hkap_eq : hasKAPBool k (unionSorted (insertSorted x I) J) = hasKAPBool k (unionSorted I J) := by
    apply Bool.eq_iff_iff.mpr
    rw [hasKAPBool_eq_true_iff hk, hasKAPBool_eq_true_iff hk]
    constructor
    · rintro ⟨a0, d, hd, hAP⟩
      refine ⟨a0, d, hd, fun j hj => ?_⟩
      have hmem := hAP j hj
      have hmemS : ∀ m < k, a0 + m * d ∈ unionSorted S1 S2 := by
        intro m hm
        rcases mem_unionSorted.mp (hAP m hm) with h1 | h2
        · rcases mem_insertSorted.mp h1 with rfl | h1'
          · exact mem_unionSorted.mpr (Or.inl hx1)
          · exact mem_unionSorted.mpr (Or.inl ((hmemS1' _).mp (hIsub _ h1')).1)
        · exact mem_unionSorted.mpr (Or.inr (hJsub _ h2))
      have hnex : a0 + j * d ≠ x := hspec a0 d hd hmemS j hj
      rcases mem_unionSorted.mp hmem with h1 | h2
      · rcases mem_insertSorted.mp h1 with heq | h1'
        · exact False.elim (hnex heq)
        · exact mem_unionSorted.mpr (Or.inl h1')
      · exact mem_unionSorted.mpr (Or.inr h2)
    · rintro ⟨a0, d, hd, hAP⟩
      refine ⟨a0, d, hd, fun j hj => ?_⟩
      rcases mem_unionSorted.mp (hAP j hj) with h1 | h2
      · exact mem_unionSorted.mpr (Or.inl (mem_insertSorted.mpr (Or.inr h1)))
      · exact mem_unionSorted.mpr (Or.inr h2)
  rw [hkap_eq, hinter_eq, hunion_len, hins_len]
  cases hasKAPBool k (unionSorted I J)
  · simp
  · simp only [↓reduceIte]
    have he1 : S1.length - I.length = (S1.length - (I.length + 1)) + 1 := by omega
    rw [he1, Int.pow_succ (-a), Int.pow_succ a]
    have hcancel :
        (-a) ^ (S1.length - (I.length + 1)) * (-a) * (-a) ^ (S2.length - J.length) *
          a ^ (unionSorted I J).length * (a + b) ^ (interSorted I J).length +
        (-a) ^ (S1.length - (I.length + 1)) * (-a) ^ (S2.length - J.length) *
          (a ^ (unionSorted I J).length * a) * (a + b) ^ (interSorted I J).length = 0 := by
      have hterm1 :
          (-a) ^ (S1.length - (I.length + 1)) * (-a) * (-a) ^ (S2.length - J.length) *
            a ^ (unionSorted I J).length * (a + b) ^ (interSorted I J).length =
          -(a * ((-a) ^ (S1.length - (I.length + 1)) * (-a) ^ (S2.length - J.length) *
            a ^ (unionSorted I J).length * (a + b) ^ (interSorted I J).length)) := by
        have hneg : (-a) = -(1 * a) := by omega
        calc (-a) ^ (S1.length - (I.length + 1)) * (-a) * (-a) ^ (S2.length - J.length) *
              a ^ (unionSorted I J).length * (a + b) ^ (interSorted I J).length
          _ = (-a) * ((-a) ^ (S1.length - (I.length + 1)) * (-a) ^ (S2.length - J.length) *
              a ^ (unionSorted I J).length * (a + b) ^ (interSorted I J).length) := by ac_rfl
          _ = -(a * ((-a) ^ (S1.length - (I.length + 1)) * (-a) ^ (S2.length - J.length) *
              a ^ (unionSorted I J).length * (a + b) ^ (interSorted I J).length)) := Int.neg_mul a _
      have hterm2 :
          (-a) ^ (S1.length - (I.length + 1)) * (-a) ^ (S2.length - J.length) *
            (a ^ (unionSorted I J).length * a) * (a + b) ^ (interSorted I J).length =
          a * ((-a) ^ (S1.length - (I.length + 1)) * (-a) ^ (S2.length - J.length) *
            a ^ (unionSorted I J).length * (a + b) ^ (interSorted I J).length) := by ac_rfl
      rw [hterm1, hterm2]; omega
    exact hcancel

/-- If `S1 ∪ S2` contains no `k`-AP, then `walshErr k a b S1 S2 = 0`. -/
theorem walshErr_eq_zero_of_no_kap {k : Nat} (hk : 2 ≤ k) (a b : Int)
    {S1 S2 : List Nat} (hS1 : StrictSorted S1) (hS2 : StrictSorted S2)
    (hno : ¬ HasKAP k (unionSorted S1 S2)) : walshErr k a b S1 S2 = 0 := by
  unfold walshErr
  apply sumList_eq_zero; intro I hI
  apply sumList_eq_zero; intro J hJ
  have hfalse : hasKAPBool k (unionSorted I J) = false := by
    cases hb : hasKAPBool k (unionSorted I J)
    · rfl
    · exfalso; apply hno
      rcases (hasKAPBool_eq_true_iff hk _).mp hb with ⟨a0, d, hd, hAP⟩
      refine ⟨a0, d, hd, fun j hj => ?_⟩
      rcases mem_unionSorted.mp (hAP j hj) with h1 | h2
      · exact mem_unionSorted.mpr (Or.inl (((mem_powerSublists_iff hS1).mp hI).2 _ h1))
      · exact mem_unionSorted.mpr (Or.inr (((mem_powerSublists_iff hS2).mp hJ).2 _ h2))
  simp [hfalse]

/-! ## Section 6. Two-Point Pinning Pool & Universal All-Order Lasserre Linear Blindness -/

/-- Explicit finite pool of all vertices in `S1` plus all vertices of every `k`-AP intersecting
    `S1` in at least two distinct points `u < v`. Size is bounded independently of `N`! -/
def apPool (k : Nat) (S1 : List Nat) : List Nat :=
  S1 ++ (S1.flatMap fun u => S1.flatMap fun v =>
    if u < v then
      (List.range k).flatMap fun i1 =>
        (List.range k).flatMap fun i2 =>
          if i1 < i2 && (v - u) % (i2 - i1) == 0 then
            let d := (v - u) / (i2 - i1)
            if i1 * d ≤ u then
              let a := u - i1 * d
              (List.range k).map (fun j => a + j * d)
            else []
          else []
    else [])

theorem flatMap_length_le {α β : Type} (xs : List α) (f : α → List β) (B : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ B) : (xs.flatMap f).length ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := h x (.head _)
    have h2 := ih (fun y hy => h y (.tail _ hy))
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem apPool_length_le (k : Nat) (S1 : List Nat) :
    (apPool k S1).length ≤ S1.length + S1.length * (S1.length * (k * (k * k))) := by
  unfold apPool
  rw [List.length_append]
  have hmain : (S1.flatMap fun u => S1.flatMap fun v =>
    if u < v then
      (List.range k).flatMap fun i1 =>
        (List.range k).flatMap fun i2 =>
          if i1 < i2 && (v - u) % (i2 - i1) == 0 then
            let d := (v - u) / (i2 - i1)
            if i1 * d ≤ u then
              let a := u - i1 * d
              (List.range k).map (fun j => a + j * d)
            else []
          else []
    else []).length ≤ S1.length * (S1.length * (k * (k * k))) := by
    apply flatMap_length_le; intro u _
    apply flatMap_length_le; intro v _
    split
    · apply Nat.le_trans (flatMap_length_le _ _ (k * k) (fun i1 _ => by
        apply Nat.le_trans (flatMap_length_le _ _ k (fun i2 _ => by
          split
          · dsimp only
            split
            · simp
            · simp
          · simp))
        simp))
      simp
    · exact Nat.zero_le _
  omega

/-- **Two-Point Pinning Lemma:** If `S1, S2` have length `≤ t`, `k ≥ t + 2`, and
    `walshErr k a b S1 S2 ≠ 0`, then EVERY `y ∈ S2` belongs to `apPool k S1`! -/
theorem two_point_pinning_pool {t k : Nat} (htk : t + 2 ≤ k) (a b : Int)
    {S1 S2 : List Nat} (hS1 : StrictSorted S1) (hS2 : StrictSorted S2)
    (hS2len : S2.length ≤ t)
    (hne : walshErr k a b S1 S2 ≠ 0) :
    ∀ y ∈ S2, y ∈ apPool k S1 := by
  intro y hy2
  by_cases hy1 : y ∈ S1
  · exact List.mem_append.mpr (Or.inl hy1)
  · -- By Walsh-Spectator Annihilation (swapped via `walshErr_symm`), `y ∈ S2 \ S1` MUST lie
    -- in some `k`-AP `a0 + j * d` contained in `S1 ∪ S2`!
    have hne_sw : walshErr k a b S2 S1 ≠ 0 := by rw [walshErr_symm]; exact hne
    have hnot_spec : ¬ (∀ a0 d : Nat, 0 < d → (∀ j < k, a0 + j * d ∈ unionSorted S2 S1) →
        ∀ j < k, a0 + j * d ≠ y) := fun hspec =>
      hne_sw (walsh_spectator_annihilation (by omega) a b hS2 hS1 hy2 hy1 hspec)
    -- Extract the k-AP classically (using `Decidable` or `Classical.byContradiction`)
    have hex_ap : ∃ a0 d : Nat, 0 < d ∧ (∀ j < k, a0 + j * d ∈ unionSorted S1 S2) ∧
        ∃ j0 < k, a0 + j0 * d = y := by
      apply Classical.byContradiction
      intro hno; apply hnot_spec
      intro a0 d hd hall j hj hEq
      apply hno
      refine ⟨a0, d, hd, fun m hm => by rw [unionSorted_symm]; exact hall m hm, j, hj, hEq⟩
    rcases hex_ap with ⟨a0, d, hd, hAP, j0, hj0, hEq_y⟩
    -- Count how many indices `j ∈ List.range k` have `a0 + j * d ∈ S2`: at most `S2.length ≤ t`,
    -- since `j ↦ a0 + j * d` is injective (`d > 0`). Thus at least `k - t ≥ 2` indices land in `S1`!
    let inS1 := (List.range k).filter (fun j => S1.contains (a0 + j * d))
    let inS2 := (List.range k).filter (fun j => S2.contains (a0 + j * d))
    have hlen_inS2 : inS2.length ≤ S2.length := by
      have hmap_nd : (inS2.map (fun j => a0 + j * d)).Nodup := by
        apply nodup_map_of_inj_on (List.nodup_range.filter _)
        intro i1 _ i2 _ hEq
        have : i1 * d = i2 * d := by omega
        exact Nat.eq_of_mul_eq_mul_right hd this
      have hmap_sub : ∀ z ∈ inS2.map (fun j => a0 + j * d), z ∈ S2 := by
        intro z hz
        rcases List.mem_map.mp hz with ⟨j, hj, rfl⟩
        simp only [inS2, List.mem_filter, List.contains_eq_mem, decide_eq_true_eq] at hj
        exact hj.2
      have hle := nodup_length_le_of_subset hmap_nd hmap_sub
      simp only [List.length_map] at hle
      exact hle
    have hcov_range : ∀ j ∈ List.range k, j ∈ inS1 ∨ j ∈ inS2 := by
      intro j hj
      rw [List.mem_range] at hj
      rcases mem_unionSorted.mp (hAP j hj) with h1 | h2
      · left; exact List.mem_filter.mpr ⟨List.mem_range.mpr hj, by simp [h1]⟩
      · right; exact List.mem_filter.mpr ⟨List.mem_range.mpr hj, by simp [h2]⟩
    have hlen_sum : k ≤ inS1.length + inS2.length := by
      have hsub : ∀ j ∈ List.range k, j ∈ inS1 ++ inS2 := fun j hj =>
        List.mem_append.mpr (hcov_range j hj)
      have hle := nodup_length_le_of_subset List.nodup_range hsub
      simp only [List.length_range, List.length_append] at hle
      exact hle
    have hlen_inS1 : 2 ≤ inS1.length := by omega
    -- Extract the first two elements `i1 < i2` of `inS1` (which is strictly sorted!).
    have hinS1_sorted : StrictSorted inS1 := strictSorted_filter _ (strictSorted_range k)
    match hin : inS1 with
    | [] => simp at hlen_inS1
    | [_] => simp at hlen_inS1
    | i1 :: i2 :: rest =>
      have hi12 : i1 < i2 := hinS1_sorted.1
      have hi1_mem : i1 ∈ inS1 := by rw [hin]; exact .head _
      have hi2_mem : i2 ∈ inS1 := by rw [hin]; exact .tail _ (.head _)
      simp only [inS1, List.mem_filter, List.mem_range, List.contains_eq_mem, decide_eq_true_eq] at hi1_mem hi2_mem
      let u := a0 + i1 * d
      let v := a0 + i2 * d
      have huv : u < v := by
        dsimp only [u, v]
        have hlt : i1 * d < i2 * d := Nat.mul_lt_mul_of_pos_right hi12 hd
        omega
      have hdiff : v - u = (i2 - i1) * d := by
        dsimp only [u, v]
        have hle : i1 * d ≤ i2 * d := Nat.mul_le_mul_right d (Nat.le_of_lt hi12)
        rw [Nat.sub_mul]
        omega
      have hmod0 : (v - u) % (i2 - i1) = 0 := by rw [hdiff, Nat.mul_mod_right]
      have hdiv : (v - u) / (i2 - i1) = d := by rw [hdiff, Nat.mul_div_right _ (by omega)]
      have hle_u : i1 * d ≤ u := by dsimp only [u]; omega
      have ha0_eq : u - i1 * d = a0 := by dsimp only [u]; omega
      apply List.mem_append.mpr; right
      rw [List.mem_flatMap]
      refine ⟨u, hi1_mem.2, List.mem_flatMap.mpr ⟨v, hi2_mem.2, ?_⟩⟩
      simp only [huv, ↓reduceIte]
      rw [List.mem_flatMap]
      refine ⟨i1, List.mem_range.mpr hi1_mem.1, List.mem_flatMap.mpr ⟨i2, List.mem_range.mpr hi2_mem.1, ?_⟩⟩
      have hcond : (i1 < i2 && ((v - u) % (i2 - i1) == 0)) = true := by
        simp [hi12, hmod0]
      simp only [hcond, ↓reduceIte, hdiv, hle_u, ha0_eq]
      exact List.mem_map.mpr ⟨j0, List.mem_range.mpr hj0, hEq_y⟩

/-- Explicit universal entry bound for `|walshErr k 1 (M^2) S1 S2|`:
    at `a = 1, b = M^2` (`M ≥ 1`), every nonzero entry satisfies
    `|walshErr k 1 (M^2) S1 S2| ≤ 4^t * (M^2 + 1)^|S1 ∩ S2|`, with
    `2 * |S1 ∩ S2| + 2 * (k - t) ≤ |S1| + |S2|`! -/
theorem walshErr_abs_le_and_exp {t k : Nat} (hk : 2 ≤ k) (M : Nat) (_hM : 1 ≤ M)
    {S1 S2 : List Nat} (hS1 : StrictSorted S1) (hS2 : StrictSorted S2)
    (hS1len : S1.length ≤ t) (hS2len : S2.length ≤ t)
    (hne : walshErr k 1 ((M : Int) * M) S1 S2 ≠ 0) :
    ((walshErr k 1 ((M : Int) * M) S1 S2).natAbs : Int) ≤
      (4 : Int) ^ t * (1 + (M : Int) * M) ^ (interSorted S1 S2).length ∧
    2 * (interSorted S1 S2).length + 4 ≤ S1.length + S2.length ∨ k < t + 2 := by
  by_cases hkt : t + 2 ≤ k
  · left
    -- First prove `k ≤ (unionSorted S1 S2).length` (since `walshErr ≠ 0` implies `HasKAP k (S1 ∪ S2)`)
    have hkap : HasKAP k (unionSorted S1 S2) :=
      Classical.byContradiction (fun hno => hne (walshErr_eq_zero_of_no_kap hk 1 _ hS1 hS2 hno))
    rcases hkap with ⟨a0, d, hd, hAP⟩
    have hk_le_union : k ≤ (unionSorted S1 S2).length := by
      have hmap_nd : ((List.range k).map (fun j => a0 + j * d)).Nodup := by
        apply nodup_map_of_inj_on List.nodup_range
        intro i1 _ i2 _ hEq
        exact Nat.eq_of_mul_eq_mul_right hd (by omega)
      have hmap_sub : ∀ z ∈ (List.range k).map (fun j => a0 + j * d), z ∈ unionSorted S1 S2 := by
        intro z hz; rcases List.mem_map.mp hz with ⟨j, hj, rfl⟩
        exact hAP j (List.mem_range.mp hj)
      have hle := nodup_length_le_of_subset hmap_nd hmap_sub
      simp only [List.length_map, List.length_range] at hle
      exact hle
    have hUI := union_inter_length (xs := S1) (ys := S2)
    have hexp : 2 * (interSorted S1 S2).length + 4 ≤ S1.length + S2.length := by omega
    refine ⟨?_, hexp⟩
    -- Bound `|walshErr|` by triangle inequality over `2^|S1| * 2^|S2| ≤ 4^t` summands!
    unfold walshErr
    have hbase_pos : (1 : Int) ≤ 1 + (M : Int) * M := by
      have : (0 : Int) ≤ (M : Int) * M := Int.mul_nonneg (Int.natCast_nonneg M) (Int.natCast_nonneg M)
      omega
    have hpow_mono : ∀ n1 n2 : Nat, n1 ≤ n2 → (1 + (M : Int) * M) ^ n1 ≤ (1 + (M : Int) * M) ^ n2 := by
      intro n1 n2 hle
      have : n2 = n1 + (n2 - n1) := by omega
      rw [this, Int.pow_add]
      have hge1 : (1 : Int) ≤ (1 + (M : Int) * M) ^ (n2 - n1) := by
        have htmp := int_pow_le_pow (by decide : (0 : Int) ≤ 1) hbase_pos (n2 - n1)
        rw [Int.one_pow] at htmp
        exact htmp
      have hnn := int_pow_nonneg (by omega : (0 : Int) ≤ 1 + (M : Int) * M) n1
      have hmul := Int.mul_le_mul_of_nonneg_left hge1 hnn
      simpa using hmul
    have hstep1 := sumList_natAbs_le (powerSublists S1) (fun I =>
      sumList (powerSublists S2) (fun J =>
        if hasKAPBool k (unionSorted I J) then
          (-1 : Int) ^ (S1.length - I.length) * (-1 : Int) ^ (S2.length - J.length) *
          (1 : Int) ^ (unionSorted I J).length * (1 + (M : Int) * M) ^ (interSorted I J).length
        else 0))
    have hstep2 : sumList (powerSublists S1) (fun I =>
        ((sumList (powerSublists S2) (fun J =>
          if hasKAPBool k (unionSorted I J) then
            (-1 : Int) ^ (S1.length - I.length) * (-1 : Int) ^ (S2.length - J.length) *
            (1 : Int) ^ (unionSorted I J).length * (1 + (M : Int) * M) ^ (interSorted I J).length
          else 0)).natAbs : Int)) ≤
        sumList (powerSublists S1) (fun _ => sumList (powerSublists S2) (fun _ =>
          (1 + (M : Int) * M) ^ (interSorted S1 S2).length)) := by
      apply sumList_le; intro I hI
      apply Int.le_trans (sumList_natAbs_le (powerSublists S2) _)
      apply sumList_le; intro J hJ
      cases hasKAPBool k (unionSorted I J)
      · simp only [Bool.false_eq_true, ↓reduceIte, Int.natAbs_zero, Int.ofNat_zero]
        exact int_pow_nonneg (by omega) _
      · simp only [↓reduceIte]
        rw [int_abs_mul, int_abs_mul, int_abs_mul, int_abs_pow, int_abs_pow, int_abs_pow, int_abs_pow]
        have hneg1 : ((-1 : Int).natAbs : Int) = 1 := rfl
        have hone : ((1 : Int).natAbs : Int) = 1 := rfl
        have hpos_ab : ((1 + (M : Int) * M).natAbs : Int) = 1 + (M : Int) * M :=
          Int.natAbs_of_nonneg (by omega)
        rw [hneg1, hone, hpos_ab]
        simp only [Int.one_pow, Int.one_mul]
        -- `|interSorted I J| ≤ |interSorted S1 S2|` since `I ⊆ S1` and `J ⊆ S2`!
        rcases (mem_powerSublists_iff hS1).mp hI with ⟨hIs, hIsub⟩
        rcases (mem_powerSublists_iff hS2).mp hJ with ⟨hJs, hJsub⟩
        have hinter_le : (interSorted I J).length ≤ (interSorted S1 S2).length := by
          apply nodup_length_le_of_subset (strictSorted_nodup (interSorted_strictSorted hIs hJs))
          intro z hz
          have ⟨hzI, hzJ⟩ := (mem_interSorted hIs hJs).mp hz
          exact (mem_interSorted hS1 hS2).mpr ⟨hIsub z hzI, hJsub z hzJ⟩
        exact hpow_mono _ _ hinter_le
    have hconst : sumList (powerSublists S1) (fun _ => sumList (powerSublists S2) (fun _ =>
        (1 + (M : Int) * M) ^ (interSorted S1 S2).length)) =
        ((2 ^ S1.length * 2 ^ S2.length : Nat) : Int) * (1 + (M : Int) * M) ^ (interSorted S1 S2).length := by
      rw [sumList_congr (fun _ _ => sumList_const _ _), sumList_const, powerSublists_length, powerSublists_length]
      rw [Int.natCast_mul]; ac_rfl
    have h4t : ((2 ^ S1.length * 2 ^ S2.length : Nat) : Int) ≤ (4 : Int) ^ t := by
      have h1 : 2 ^ S1.length * 2 ^ S2.length ≤ 2 ^ t * 2 ^ t :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hS1len) (Nat.pow_le_pow_right (by decide) hS2len)
      have h2 : 2 ^ t * 2 ^ t = 4 ^ t := by rw [← Nat.mul_pow]
      have h3 : ((4 ^ t : Nat) : Int) = (4 : Int) ^ t := by
        have hcast4 : ∀ n : Nat, ((4 ^ n : Nat) : Int) = (4 : Int) ^ n := fun n => by
          induction n with | zero => rfl | succ m ih => rw [Nat.pow_succ, Int.pow_succ, Int.natCast_mul, ih]; rfl
        exact hcast4 t
      omega
    have hnn := int_pow_nonneg (by omega : (0 : Int) ≤ 1 + (M : Int) * M) (interSorted S1 S2).length
    have hmul := Int.mul_le_mul_of_nonneg_right h4t hnn
    omega
  · right; omega

/-- Explicit `N`-independent scale parameter `M_of t k` guaranteeing universal PSD of
    `muTrunc t k 1 (M^2)` for all `t ≥ 2`, `k ≥ t + 2`, and every `N : Nat`! -/
def poolBound (t k : Nat) : Nat :=
  t + t * (t * (k * (k * k)))

def M_of (t k : Nat) : Nat :=
  (poolBound t k + 1) ^ t * 4 ^ t * 2 ^ t + 1

theorem M_of_pos (t k : Nat) : 1 ≤ M_of t k := by
  unfold M_of; omega

/-- **UNIVERSAL ALL-ORDER LASSERRE LINEAR BLINDNESS THEOREM (`Q7`, All `t ≥ 2`, All `k ≥ t + 2`, All `N`)**:
    For **every** Lasserre order `t ≥ 2`, **every** progression length `k ≥ t + 2`, and
    **every** `N : Nat`, the pure truncated Bernoulli moment vector
    `μ = muTrunc t k 1 (M^2)` (with `M = M_of t k`, independent of `N`!) is feasible for
    the nonnegative Order-`t` Lasserre relaxation `L_t^+(H_k(N))` with linear objective:
      `L_t(H_k(N)) ≥ L_t^+(H_k(N)) ≥ N / (M^2 + 1) > 0`. -/
theorem lasserre_all_order_linear_blindness (t k N : Nat) (ht : 2 ≤ t) (htk : t + 2 ≤ k) :
    let M := M_of t k
    let D : Int := (1 + (M : Int) * M) ^ (2 * t)
    let μ := muTrunc t k 1 ((M : Int) * M)
    FeasibleLtPos N t k D μ ∧
    ((M * M + 1 : Nat) : Int) * sumObjLt N μ = (N : Int) * D := by
  intro M D μ
  have hk2 : 2 ≤ k := by omega
  have hM1 : 1 ≤ M := M_of_pos t k
  have hM_pos : (0 : Int) < (M : Int) := by omega
  have hab_pos : (0 : Int) < 1 + (M : Int) * M := by
    have : (0 : Int) < (M : Int) * M := Int.mul_pos hM_pos hM_pos
    omega
  have hD_pos : 0 < D := int_pow_pos hab_pos (2 * t)
  -- Norm: `μ [] = D` (since `[]` has no `k`-AP for `k ≥ 2`)
  have hnorm : μ [] = D := by
    dsimp only [μ, D, muTrunc, muBern]
    have hno : hasKAPBool k [] = false := by
      cases hb : hasKAPBool k []
      · rfl
      · exfalso
        rcases (hasKAPBool_eq_true_iff hk2 []).mp hb with ⟨a0, d, _, hAP⟩
        have := hAP 0 (by omega); cases this
    simp [hno]
  -- Nonnegativity: `∀ S, 0 ≤ μ S`
  have hnn : ∀ S : List Nat, 0 ≤ μ S := by
    intro S; dsimp only [μ, muTrunc, muBern]
    split
    · decide
    · have := int_pow_nonneg (by omega : (0 : Int) ≤ 1 + (M : Int) * M) (2 * t - S.length)
      simp only [Int.one_pow, Int.one_mul]; exact this
  -- Objective: `(M^2 + 1) * sumObjLt N μ = N * D`
  have hobj : ((M * M + 1 : Nat) : Int) * sumObjLt N μ = (N : Int) * D := by
    unfold sumObjLt
    have heach : ∀ i ∈ List.range N, μ [i] = (1 + (M : Int) * M) ^ (2 * t - 1) := by
      intro i _
      dsimp only [μ, muTrunc, muBern]
      have hno : hasKAPBool k [i] = false := by
        cases hb : hasKAPBool k [i]
        · rfl
        · exfalso
          rcases (hasKAPBool_eq_true_iff hk2 [i]).mp hb with ⟨a0, d, hd, hAP⟩
          have h0 := hAP 0 (by omega)
          have h1 := hAP 1 (by omega)
          simp at h0 h1; omega
      simp [hno]
    rw [sumList_congr heach, sumList_const, List.length_range]
    have hD_eq : D = (1 + (M : Int) * M) ^ (2 * t - 1) * (1 + (M : Int) * M) := by
      dsimp only [D]
      rw [← Int.pow_succ]
      congr 1; omega
    have hcast : ((M * M + 1 : Nat) : Int) = 1 + (M : Int) * M := by push_cast; omega
    rw [hD_eq, hcast]; ac_rfl
  -- PSD: Prove `2 * quadLt N t μ v ≥ 0` via exact integer Walsh Gershgorin dominance!
  have hpsd : ∀ v : List Nat → Int, 0 ≤ quadLt N t μ v := by
    intro v
    rw [quad_trunc_eq_walsh_minus_err]
    let F := walshF N t 1 ((M : Int) * M) v
    -- Rescale `G(S) = M^|S| * F(S)` so the diagonal is `∑_S G(S)^2`!
    -- Wait: `(1 * (M * M))^|S| * F(S)^2 = (M^|S| * F(S))^2` identically!
    have hdiag_eq :
        sumList (rowsOf N t) (fun S => (1 * ((M : Int) * M)) ^ S.length * (F S * F S)) =
        sumList (rowsOf N t) (fun S => ((M : Int) ^ S.length * F S) * ((M : Int) ^ S.length * F S)) := by
      apply sumList_congr; intro S _
      rw [Int.one_mul, Int.mul_pow]; ac_rfl
    -- Multiply by `2 * M^(2*t)`? Even cleaner: avoid denominators by comparing directly:
    -- For every S1, S2 ∈ rowsOf N t:
    --   2 * (M^|S1| * F S1) * (M^|S2| * F S2) * (W(S1, S2) / M^(|S1|+|S2|))
    -- Multiply BOTH sides by `M^(2*t) > 0`!
    -- Actually even simpler: multiply `2 * (diag - err)` by `M^(2*t)`!
    -- Wait: for fixed S1, S2 with `|S1|, |S2| ≤ t`, `|S1| + |S2| ≤ 2 * t`!
    -- Let `r(S1, S2) = 2 * t - (S1.length + S2.length) ≥ 0`!
    -- Then `M^(2*t) * F S1 * F S2 * W(S1, S2) = (M^|S1| F S1) * (M^|S2| F S2) * (M^r * W(S1, S2))`!
    -- Apply `two_mul_ge_neg_abs_sq` to `x = M^|S1| F S1`, `y = M^|S2| F S2`, `w = -(M^r * W(S1, S2))`!
    have hM2t_pos : (0 : Int) < (M : Int) ^ (2 * t) := int_pow_pos hM_pos (2 * t)
    suffices hscaled :
        0 ≤ 2 * ((M : Int) ^ (2 * t) *
          (sumList (rowsOf N t) (fun S => (1 * ((M : Int) * M)) ^ S.length * (F S * F S)) -
           sumList (rowsOf N t) (fun S1 => sumList (rowsOf N t) (fun S2 =>
             F S1 * F S2 * walshErr k 1 ((M : Int) * M) S1 S2)))) by
      have hmul_nn : 0 ≤ (M : Int) ^ (2 * t) *
          (sumList (rowsOf N t) (fun S => (1 * ((M : Int) * M)) ^ S.length * (F S * F S)) -
           sumList (rowsOf N t) (fun S1 => sumList (rowsOf N t) (fun S2 =>
             F S1 * F S2 * walshErr k 1 ((M : Int) * M) S1 S2))) := by omega
      exact Int.nonneg_of_mul_nonneg_right hmul_nn hM2t_pos
    -- Step A: Rewrite `2 * M^(2t) * (-err)` using `two_mul_ge_neg_abs_sq` and `walshErr_symm`!
    let G : List Nat → Int := fun S => (M : Int) ^ S.length * F S
    have herr_lb :
        -(sumList (rowsOf N t) (fun S1 => sumList (rowsOf N t) (fun S2 =>
            (M : Int) ^ (2 * t - (S1.length + S2.length)) *
            ((walshErr k 1 ((M : Int) * M) S1 S2).natAbs : Int) * (G S1 * G S1 + G S2 * G S2)))) ≤
        -(2 * ((M : Int) ^ (2 * t) * sumList (rowsOf N t) (fun S1 => sumList (rowsOf N t) (fun S2 =>
            F S1 * F S2 * walshErr k 1 ((M : Int) * M) S1 S2)))) := by
      -- Pull `-2 * M^(2t)` inside the double sum!
      have hpull :
          -(2 * ((M : Int) ^ (2 * t) * sumList (rowsOf N t) (fun S1 => sumList (rowsOf N t) (fun S2 =>
            F S1 * F S2 * walshErr k 1 ((M : Int) * M) S1 S2)))) =
          sumList (rowsOf N t) (fun S1 => sumList (rowsOf N t) (fun S2 =>
            2 * (G S1 * G S2 * (-( (M : Int) ^ (2 * t - (S1.length + S2.length)) *
              walshErr k 1 ((M : Int) * M) S1 S2))))) := by
        have h1 : -(2 * ((M : Int) ^ (2 * t) * sumList (rowsOf N t) (fun S1 => sumList (rowsOf N t) (fun S2 =>
            F S1 * F S2 * walshErr k 1 ((M : Int) * M) S1 S2)))) =
            (-2 * (M : Int) ^ (2 * t)) * sumList (rowsOf N t) (fun S1 => sumList (rowsOf N t) (fun S2 =>
            F S1 * F S2 * walshErr k 1 ((M : Int) * M) S1 S2)) := by
          have hneg : (-2 : Int) = -(2 : Int) := rfl
          rw [hneg, Int.neg_mul, Int.neg_mul, Int.mul_assoc]
        rw [h1, ← sumList_mul_left]
        apply sumList_congr; intro S1 hS1
        rw [← sumList_mul_left]
        apply sumList_congr; intro S2 hS2
        have hS1len := (mem_rowsOf_iff.mp hS1).2.2
        have hS2len := (mem_rowsOf_iff.mp hS2).2.2
        have hsum_exp : S1.length + S2.length + (2 * t - (S1.length + S2.length)) = 2 * t := by omega
        have hMsplit : (M : Int) ^ (2 * t) =
            (M : Int) ^ S1.length * (M : Int) ^ S2.length * (M : Int) ^ (2 * t - (S1.length + S2.length)) := by
          rw [← Int.pow_add, ← Int.pow_add, hsum_exp]
        dsimp only [G]
        rw [hMsplit, Int.mul_neg, Int.mul_neg]
        have hneg : (-2 : Int) = -(2 : Int) := rfl
        rw [hneg, Int.neg_mul, Int.neg_mul]
        congr 1; ac_rfl
      have hneg_sum :
          -(sumList (rowsOf N t) (fun S1 => sumList (rowsOf N t) (fun S2 =>
            (M : Int) ^ (2 * t - (S1.length + S2.length)) *
            ((walshErr k 1 ((M : Int) * M) S1 S2).natAbs : Int) * (G S1 * G S1 + G S2 * G S2)))) =
          sumList (rowsOf N t) (fun S1 => sumList (rowsOf N t) (fun S2 =>
            -((M : Int) ^ (2 * t - (S1.length + S2.length)) *
              ((walshErr k 1 ((M : Int) * M) S1 S2).natAbs : Int) * (G S1 * G S1 + G S2 * G S2)))) := by
        have h := sumList_mul_left (rowsOf N t) (-1) (fun S1 => sumList (rowsOf N t) (fun S2 =>
            (M : Int) ^ (2 * t - (S1.length + S2.length)) *
            ((walshErr k 1 ((M : Int) * M) S1 S2).natAbs : Int) * (G S1 * G S1 + G S2 * G S2)))
        simp only [Int.neg_mul, Int.one_mul] at h
        rw [← h]
        apply sumList_congr; intro S1 _
        have h2 := sumList_mul_left (rowsOf N t) (-1) (fun S2 =>
            (M : Int) ^ (2 * t - (S1.length + S2.length)) *
            ((walshErr k 1 ((M : Int) * M) S1 S2).natAbs : Int) * (G S1 * G S1 + G S2 * G S2))
        simp only [Int.neg_mul, Int.one_mul] at h2
        exact h2.symm
      rw [hpull, hneg_sum]
      apply sumList_le; intro S1 _
      apply sumList_le; intro S2 _
      have hcs := two_mul_ge_neg_abs_sq
        (-((M : Int) ^ (2 * t - (S1.length + S2.length)) * walshErr k 1 ((M : Int) * M) S1 S2))
        (G S1) (G S2)
      have habs : (((-((M : Int) ^ (2 * t - (S1.length + S2.length)) *
          walshErr k 1 ((M : Int) * M) S1 S2)).natAbs) : Int) =
          (M : Int) ^ (2 * t - (S1.length + S2.length)) *
          ((walshErr k 1 ((M : Int) * M) S1 S2).natAbs : Int) := by
        rw [Int.natAbs_neg, int_abs_mul, Int.natAbs_of_nonneg (int_pow_nonneg (by omega) _)]
      rw [habs] at hcs
      exact hcs
    -- Step B: By symmetry of `walshErr`, collapse `G S1^2 + G S2^2` to `2 * G S1^2`!
    have hsym_collapse :
        sumList (rowsOf N t) (fun S1 => sumList (rowsOf N t) (fun S2 =>
          (M : Int) ^ (2 * t - (S1.length + S2.length)) *
          ((walshErr k 1 ((M : Int) * M) S1 S2).natAbs : Int) * (G S1 * G S1 + G S2 * G S2))) =
        2 * sumList (rowsOf N t) (fun S1 =>
          (G S1 * G S1) * sumList (rowsOf N t) (fun S2 =>
            (M : Int) ^ (2 * t - (S1.length + S2.length)) *
            ((walshErr k 1 ((M : Int) * M) S1 S2).natAbs : Int))) := by
      have hsplit :
          sumList (rowsOf N t) (fun S1 => sumList (rowsOf N t) (fun S2 =>
            (M : Int) ^ (2 * t - (S1.length + S2.length)) *
            ((walshErr k 1 ((M : Int) * M) S1 S2).natAbs : Int) * (G S1 * G S1 + G S2 * G S2))) =
          sumList (rowsOf N t) (fun S1 => sumList (rowsOf N t) (fun S2 =>
            (M : Int) ^ (2 * t - (S1.length + S2.length)) *
            ((walshErr k 1 ((M : Int) * M) S1 S2).natAbs : Int) * (G S1 * G S1))) +
          sumList (rowsOf N t) (fun S1 => sumList (rowsOf N t) (fun S2 =>
            (M : Int) ^ (2 * t - (S1.length + S2.length)) *
            ((walshErr k 1 ((M : Int) * M) S1 S2).natAbs : Int) * (G S2 * G S2))) := by
        rw [← sumList_add]
        apply sumList_congr; intro S1 _
        rw [← sumList_add]
        apply sumList_congr; intro S2 _
        rw [Int.mul_add]
      rw [hsplit]
      have hswap :
          sumList (rowsOf N t) (fun S1 => sumList (rowsOf N t) (fun S2 =>
            (M : Int) ^ (2 * t - (S1.length + S2.length)) *
            ((walshErr k 1 ((M : Int) * M) S1 S2).natAbs : Int) * (G S2 * G S2))) =
          sumList (rowsOf N t) (fun S1 => sumList (rowsOf N t) (fun S2 =>
            (M : Int) ^ (2 * t - (S1.length + S2.length)) *
            ((walshErr k 1 ((M : Int) * M) S1 S2).natAbs : Int) * (G S1 * G S1))) := by
        rw [sumList_swap]
        apply sumList_congr; intro S1 _
        apply sumList_congr; intro S2 _
        rw [Nat.add_comm S2.length S1.length, walshErr_symm k 1 _ S2 S1]
      rw [hswap]
      have hfactor :
          sumList (rowsOf N t) (fun S1 => sumList (rowsOf N t) (fun S2 =>
            (M : Int) ^ (2 * t - (S1.length + S2.length)) *
            ((walshErr k 1 ((M : Int) * M) S1 S2).natAbs : Int) * (G S1 * G S1))) =
          sumList (rowsOf N t) (fun S1 =>
            (G S1 * G S1) * sumList (rowsOf N t) (fun S2 =>
              (M : Int) ^ (2 * t - (S1.length + S2.length)) *
              ((walshErr k 1 ((M : Int) * M) S1 S2).natAbs : Int))) := by
        apply sumList_congr; intro S1 _
        rw [← sumList_mul_left]
        apply sumList_congr; intro S2 _
        ac_rfl
      rw [hfactor]; omega
    -- Step C: Show for EVERY `S1 ∈ rowsOf N t`, the row sum is `≤ M^(2*t)`!
    have hrow_dom : ∀ S1 ∈ rowsOf N t,
        sumList (rowsOf N t) (fun S2 =>
          (M : Int) ^ (2 * t - (S1.length + S2.length)) *
          ((walshErr k 1 ((M : Int) * M) S1 S2).natAbs : Int)) ≤ (M : Int) ^ (2 * t) := by
      intro S1 hS1
      rcases mem_rowsOf_iff.mp hS1 with ⟨hS1s, _, hS1len⟩
      -- Cover all nonzero `S2` by `cand := sublistsLe t (sortDedup (apPool k S1))`!
      let pool := sortDedup (apPool k S1)
      let cand := sublistsLe t pool
      have hpool_s : StrictSorted pool := sortDedup_strictSorted _
      have hpool_len : pool.length ≤ poolBound t k := by
        dsimp only [pool]
        have h1 := sortDedup_length_le (apPool k S1)
        have h2 := apPool_length_le k S1
        have h3 : S1.length + S1.length * (S1.length * (k * (k * k))) ≤ poolBound t k := by
          unfold poolBound
          have ha : S1.length * (k * (k * k)) ≤ t * (k * (k * k)) := Nat.mul_le_mul_right _ hS1len
          have hb : S1.length * (S1.length * (k * (k * k))) ≤ t * (t * (k * (k * k))) :=
            Nat.mul_le_mul hS1len ha
          omega
        omega
      have hcand_len : cand.length ≤ (poolBound t k + 1) ^ t :=
        Nat.le_trans (sublistsLe_length_le t pool) (Nat.pow_le_pow_left (by omega) t)
      -- Pointwise bound for every `S2 ∈ rowsOf N t` (actually for every `S2` with `S2.length ≤ t`!):
      have hterm_le : ∀ S2 : List Nat,
          StrictSorted S2 → S2.length ≤ t →
          (M : Int) ^ (2 * t - (S1.length + S2.length)) *
          ((walshErr k 1 ((M : Int) * M) S1 S2).natAbs : Int) ≤
          (4 : Int) ^ t * (2 : Int) ^ t * (M : Int) ^ (2 * t - 4) := by
        intro S2 hS2s hS2len
        by_cases hne : walshErr k 1 ((M : Int) * M) S1 S2 = 0
        · rw [hne]; simp only [Int.natAbs_zero, Int.ofNat_zero, Int.mul_zero]
          exact Int.mul_nonneg (Int.mul_nonneg (int_pow_nonneg (by decide) t) (int_pow_nonneg (by decide) t))
            (int_pow_nonneg (by omega) _)
        · rcases walshErr_abs_le_and_exp hk2 M hM1 hS1s hS2s hS1len hS2len hne with ⟨habs, hexp⟩ | hbad
          · -- `1 + M^2 ≤ 2 * M^2` (since `M ≥ 1`)
            have h1M2 : 1 + (M : Int) * M ≤ 2 * ((M : Int) * M) := by
              have : (1 : Int) ≤ (M : Int) * M := by
                have hM1I : (1 : Int) ≤ (M : Int) := by omega
                have htmp := Int.mul_le_mul hM1I hM1I (by decide : (0 : Int) ≤ 1) (by omega)
                simpa using htmp
              omega
            have hm_le_t : (interSorted S1 S2).length ≤ t :=
              Nat.le_trans (interSorted_length_le_left S1 S2) hS1len
            have hpow_1M2 : (1 + (M : Int) * M) ^ (interSorted S1 S2).length ≤
                (2 : Int) ^ t * (M : Int) ^ (2 * (interSorted S1 S2).length) := by
              have h1 := int_pow_le_pow (by omega : (0 : Int) ≤ 1 + (M : Int) * M) h1M2 (interSorted S1 S2).length
              rw [Int.mul_pow] at h1
              have h2 : ((M : Int) * M) ^ (interSorted S1 S2).length =
                  (M : Int) ^ (2 * (interSorted S1 S2).length) := by
                rw [Int.mul_pow, ← Int.pow_add]; congr 1; omega
              rw [h2] at h1
              have h2pow : (2 : Int) ^ (interSorted S1 S2).length ≤ (2 : Int) ^ t := by
                have : (2 : Nat) ^ (interSorted S1 S2).length ≤ (2 : Nat) ^ t :=
                  Nat.pow_le_pow_right (by decide) hm_le_t
                have hcast : ∀ n : Nat, ((2 ^ n : Nat) : Int) = (2 : Int) ^ n := fun n => by
                  induction n with | zero => rfl | succ m ih => rw [Nat.pow_succ, Int.pow_succ, Int.natCast_mul, ih]; rfl
                rw [← hcast, ← hcast]; exact Int.ofNat_le.mpr this
              have hmul := Int.mul_le_mul_of_nonneg_right h2pow
                (int_pow_nonneg (by omega : (0 : Int) ≤ (M : Int)) (2 * (interSorted S1 S2).length))
              omega
            have hM_mono : (M : Int) ^ (2 * t - (S1.length + S2.length) + 2 * (interSorted S1 S2).length) ≤
                (M : Int) ^ (2 * t - 4) := by
              have he : 2 * t - (S1.length + S2.length) + 2 * (interSorted S1 S2).length ≤ 2 * t - 4 := by omega
              have hnat : M ^ (2 * t - (S1.length + S2.length) + 2 * (interSorted S1 S2).length) ≤ M ^ (2 * t - 4) :=
                Nat.pow_le_pow_right hM1 he
              have hcast : ∀ n : Nat, ((M ^ n : Nat) : Int) = (M : Int) ^ n := fun n => by
                induction n with | zero => rfl | succ m ih => rw [Nat.pow_succ, Int.pow_succ, Int.natCast_mul, ih]
              rw [← hcast, ← hcast]; exact Int.ofNat_le.mpr hnat
            have hc1 := Int.mul_le_mul_of_nonneg_left habs (int_pow_nonneg (by omega : (0 : Int) ≤ M) (2 * t - (S1.length + S2.length)))
            have hc2 := Int.mul_le_mul_of_nonneg_left hpow_1M2 (int_pow_nonneg (by decide : (0 : Int) ≤ 4) t)
            have hc3 := Int.mul_le_mul_of_nonneg_left hc2 (int_pow_nonneg (by omega : (0 : Int) ≤ M) (2 * t - (S1.length + S2.length)))
            have hc4 : (M : Int) ^ (2 * t - (S1.length + S2.length)) *
                ((4 : Int) ^ t * ((2 : Int) ^ t * (M : Int) ^ (2 * (interSorted S1 S2).length))) =
                (4 : Int) ^ t * (2 : Int) ^ t *
                (M : Int) ^ (2 * t - (S1.length + S2.length) + 2 * (interSorted S1 S2).length) := by
              rw [Int.pow_add]; ac_rfl
            have hc5 := Int.mul_le_mul_of_nonneg_left hM_mono
              (Int.mul_nonneg (int_pow_nonneg (by decide : (0 : Int) ≤ 4) t)
                              (int_pow_nonneg (by decide : (0 : Int) ≤ 2) t))
            omega
          · omega
      -- Use `sumList_nonneg_le_cover` to replace `rowsOf N t` by `cand`!
      have hcov : sumList (rowsOf N t) (fun S2 =>
          (M : Int) ^ (2 * t - (S1.length + S2.length)) *
          ((walshErr k 1 ((M : Int) * M) S1 S2).natAbs : Int)) ≤
          sumList cand (fun S2 =>
          (M : Int) ^ (2 * t - (S1.length + S2.length)) *
          ((walshErr k 1 ((M : Int) * M) S1 S2).natAbs : Int)) := by
        apply sumList_nonneg_le_cover (rowsOf_nodup N t)
        · intro S2
          exact Int.mul_nonneg (int_pow_nonneg (by omega) _) (Int.natCast_nonneg _)
        · intro S2 hS2 hnz
          have hne : walshErr k 1 ((M : Int) * M) S1 S2 ≠ 0 := by
            intro hz; apply hnz; rw [hz]; simp
          rcases mem_rowsOf_iff.mp hS2 with ⟨hS2s, _, hS2len⟩
          have hpin := two_point_pinning_pool htk 1 _ hS1s hS2s hS2len hne
          exact (mem_sublistsLe_iff hpool_s).mpr ⟨hS2s, fun z hz => mem_sortDedup.mpr (hpin z hz), hS2len⟩
      have hcand_sum : sumList cand (fun S2 =>
          (M : Int) ^ (2 * t - (S1.length + S2.length)) *
          ((walshErr k 1 ((M : Int) * M) S1 S2).natAbs : Int)) ≤
          (cand.length : Int) * ((4 : Int) ^ t * (2 : Int) ^ t * (M : Int) ^ (2 * t - 4)) := by
        rw [← sumList_const]
        apply sumList_le; intro S2 hS2
        rcases (mem_sublistsLe_iff hpool_s).mp hS2 with ⟨hS2s, _, hS2len⟩
        exact hterm_le S2 hS2s hS2len
      -- Finally: `cand.length * 4^t * 2^t ≤ M ≤ M^4`, so `* M^(2t-4) ≤ M^(2t)`!
      have hfin : (cand.length : Int) * ((4 : Int) ^ t * (2 : Int) ^ t * (M : Int) ^ (2 * t - 4)) ≤
                  (M : Int) ^ (2 * t) := by
        have hM_ge : (cand.length : Int) * ((4 : Int) ^ t * (2 : Int) ^ t) ≤ (M : Int) := by
          have hnat : cand.length * (4 ^ t * 2 ^ t) ≤ M := by
            dsimp only [M, M_of]
            have hmul := Nat.mul_le_mul_right (4 ^ t * 2 ^ t) hcand_len
            rw [Nat.mul_assoc]
            omega
          have hcast : ∀ a0 n : Nat, ((a0 ^ n : Nat) : Int) = (a0 : Int) ^ n := fun a0 n => by
            induction n with | zero => rfl | succ m ih => rw [Nat.pow_succ, Int.pow_succ, Int.natCast_mul, ih]
          have hI := Int.ofNat_le.mpr hnat
          rw [Int.natCast_mul, Int.natCast_mul, hcast, hcast] at hI
          exact hI
        have hM_le_M4 : (M : Int) ≤ (M : Int) ^ 4 := by
          have hnat : M ^ 1 ≤ M ^ 4 := Nat.pow_le_pow_right hM1 (by decide)
          have h1 : ((M ^ 1 : Nat) : Int) = (M : Int) := by simp
          have h4 : ((M ^ 4 : Nat) : Int) = (M : Int) ^ 4 := by simp [Int.pow_succ, Nat.pow_succ]
          have hI := Int.ofNat_le.mpr hnat
          rw [h1, h4] at hI; exact hI
        have hM4 : (cand.length : Int) * ((4 : Int) ^ t * (2 : Int) ^ t) ≤ (M : Int) ^ 4 := by omega
        have hmul := Int.mul_le_mul_of_nonneg_right hM4 (int_pow_nonneg (by omega : (0 : Int) ≤ M) (2 * t - 4))
        have hexp4 : 4 + (2 * t - 4) = 2 * t := by omega
        rw [← Int.pow_add, hexp4] at hmul
        calc (cand.length : Int) * ((4 : Int) ^ t * (2 : Int) ^ t * (M : Int) ^ (2 * t - 4))
          _ = ((cand.length : Int) * ((4 : Int) ^ t * (2 : Int) ^ t)) * (M : Int) ^ (2 * t - 4) := by ac_rfl
          _ ≤ (M : Int) ^ (2 * t) := hmul
      omega
    -- Combine Step A, Step B, Step C!
    have hdiag_ge :
        2 * sumList (rowsOf N t) (fun S1 =>
          (G S1 * G S1) * sumList (rowsOf N t) (fun S2 =>
            (M : Int) ^ (2 * t - (S1.length + S2.length)) *
            ((walshErr k 1 ((M : Int) * M) S1 S2).natAbs : Int))) ≤
        2 * ((M : Int) ^ (2 * t) *
          sumList (rowsOf N t) (fun S => (1 * ((M : Int) * M)) ^ S.length * (F S * F S))) := by
      rw [hdiag_eq, ← sumList_mul_left (rowsOf N t) ((M : Int) ^ (2 * t))]
      have hle_sum :
          sumList (rowsOf N t) (fun S1 =>
            (G S1 * G S1) * sumList (rowsOf N t) (fun S2 =>
              (M : Int) ^ (2 * t - (S1.length + S2.length)) *
              ((walshErr k 1 ((M : Int) * M) S1 S2).natAbs : Int))) ≤
          sumList (rowsOf N t) (fun S1 => (M : Int) ^ (2 * t) * (((M : Int) ^ S1.length * F S1) * ((M : Int) ^ S1.length * F S1))) := by
        apply sumList_le; intro S1 hS1
        have h1 := Int.mul_le_mul_of_nonneg_left (hrow_dom S1 hS1) (sq_nonneg_int (G S1))
        dsimp only [G] at h1 ⊢
        calc ((M : Int) ^ S1.length * F S1) * ((M : Int) ^ S1.length * F S1) *
               sumList (rowsOf N t) (fun S2 =>
                 (M : Int) ^ (2 * t - (S1.length + S2.length)) *
                 ((walshErr k 1 ((M : Int) * M) S1 S2).natAbs : Int))
          _ ≤ ((M : Int) ^ S1.length * F S1) * ((M : Int) ^ S1.length * F S1) * (M : Int) ^ (2 * t) := h1
          _ = (M : Int) ^ (2 * t) * (((M : Int) ^ S1.length * F S1) * ((M : Int) ^ S1.length * F S1)) := Int.mul_comm _ _
      exact Int.mul_le_mul_of_nonneg_left hle_sum (by decide : (0 : Int) ≤ 2)
    rw [hsym_collapse] at herr_lb
    rw [Int.mul_sub, Int.mul_sub]
    omega
  exact ⟨⟨⟨hD_pos, hnorm, fun S hkap => by
      dsimp only [μ, muTrunc]
      have ht_b := (hasKAPBool_eq_true_iff hk2 S).mpr hkap
      simp [ht_b], hpsd⟩, hnn⟩, hobj⟩

/-! ## Section 7. Sharp Concrete Specializations: `L_t^+(H_{2t}(N)) ≥ (2/7) N`, `L_2^+(H_4) ≥ (2/7) N`, `L_3^+(H_6) ≥ (1/3) N` -/

/-- Exact `H_{2t}` Walsh error: for `k = 2 * t` (`t ≥ 2`) and `S1, S2 ∈ rowsOf N t`,
    `walshErr (2 * t) a b S1 S2` is `a^(2*t)` if `|S1| = |S2| = t`, `S1 ∩ S2 = ∅`, and
    `S1 ∪ S2` is a `(2*t)`-AP, and `0` otherwise! -/
theorem walshErr_H2t_eq {t : Nat} (ht : 2 ≤ t) (a b : Int)
    {S1 S2 : List Nat} (hS1 : StrictSorted S1) (hS2 : StrictSorted S2)
    (hS1len : S1.length ≤ t) (hS2len : S2.length ≤ t) :
    walshErr (2 * t) a b S1 S2 =
    if S1.length = t ∧ S2.length = t ∧ interSorted S1 S2 = [] ∧ hasKAPBool (2 * t) (unionSorted S1 S2) = true
    then a ^ (2 * t) else 0 := by
  have hk2 : 2 ≤ 2 * t := by omega
  by_cases hcond : S1.length = t ∧ S2.length = t ∧ interSorted S1 S2 = [] ∧ hasKAPBool (2 * t) (unionSorted S1 S2) = true
  · rcases hcond with ⟨hl1, hl2, hinter, hkapb⟩
    simp only [hl1, hl2, hinter, hkapb, and_self, ↓reduceIte]
    unfold walshErr
    have hS1_in : S1 ∈ powerSublists S1 := (mem_powerSublists_iff hS1).mpr ⟨hS1, fun _ h => h⟩
    have hS2_in : S2 ∈ powerSublists S2 := (mem_powerSublists_iff hS2).mpr ⟨hS2, fun _ h => h⟩
    have honly : ∀ I ∈ powerSublists S1,
        sumList (powerSublists S2) (fun J =>
          if hasKAPBool (2 * t) (unionSorted I J) then
            (-a) ^ (S1.length - I.length) * (-a) ^ (S2.length - J.length) *
            a ^ (unionSorted I J).length * (a + b) ^ (interSorted I J).length
          else 0) =
        if I = S1 then a ^ (2 * t) else 0 := by
      intro I hI
      have hIlen := powerSublists_mem_length_le hI
      rcases (mem_powerSublists_iff hS1).mp hI with ⟨hIs, hIsub⟩
      by_cases hIS1 : I = S1
      · subst hIS1; simp only [↓reduceIte]
        have honlyJ : ∀ J ∈ powerSublists S2,
            (if hasKAPBool (2 * t) (unionSorted I J) then
              (-a) ^ (I.length - I.length) * (-a) ^ (S2.length - J.length) *
              a ^ (unionSorted I J).length * (a + b) ^ (interSorted I J).length
            else 0) =
            if J = S2 then a ^ (2 * t) else 0 := by
          intro J hJ
          have hJlen := powerSublists_mem_length_le hJ
          rcases (mem_powerSublists_iff hS2).mp hJ with ⟨hJs, hJsub⟩
          by_cases hJS2 : J = S2
          · subst hJS2
            have hUI := union_inter_length (xs := I) (ys := J)
            rw [hinter] at hUI; simp only [List.length_nil, Nat.add_zero] at hUI
            have hunion_len : (unionSorted I J).length = 2 * t := by omega
            simp [hkapb, hinter, hunion_len]
          · simp only [hJS2, ↓reduceIte]
            have hJlt : J.length < S2.length := Classical.byContradiction fun hge => by
              apply hJS2
              have hlen_eq : J.length = S2.length := by omega
              apply strictSorted_eq_of_mem_iff hJs hS2
              intro z
              refine ⟨hJsub z, fun hz2 => Classical.byContradiction fun hzJ => ?_⟩
              have hsub_er : ∀ w ∈ J, w ∈ S2.erase z := fun w hw =>
                (List.mem_erase_of_ne (fun h : w = z => hzJ (h ▸ hw))).mpr (hJsub w hw)
              have hle := nodup_length_le_of_subset (strictSorted_nodup hJs) hsub_er
              have her := List.length_erase_of_mem hz2
              have hpos : 0 < S2.length := by omega
              omega
            have hnoJ : hasKAPBool (2 * t) (unionSorted I J) = false := by
              cases hb : hasKAPBool (2 * t) (unionSorted I J)
              · rfl
              · exfalso
                rcases (hasKAPBool_eq_true_iff hk2 _).mp hb with ⟨a0, d, hd, hAP⟩
                have hmap_nd : ((List.range (2 * t)).map (fun j => a0 + j * d)).Nodup := by
                  apply nodup_map_of_inj_on List.nodup_range
                  intro i1 _ i2 _ hEq; exact Nat.eq_of_mul_eq_mul_right hd (by omega)
                have hle := nodup_length_le_of_subset hmap_nd (fun z hz => by
                  rcases List.mem_map.mp hz with ⟨j, hj, rfl⟩; exact hAP j (List.mem_range.mp hj))
                simp only [List.length_map, List.length_range] at hle
                have hUI := union_inter_length (xs := I) (ys := J)
                omega
            simp [hnoJ]
        rw [sumList_congr honlyJ, sumList_single (powerSublists_nodup hS2) hS2_in]
      · simp only [hIS1, ↓reduceIte]
        have hIlt : I.length < S1.length := Classical.byContradiction fun hge => by
          apply hIS1
          have hlen_eq : I.length = S1.length := by omega
          apply strictSorted_eq_of_mem_iff hIs hS1
          intro z
          refine ⟨hIsub z, fun hz1 => Classical.byContradiction fun hzI => ?_⟩
          have hsub_er : ∀ w ∈ I, w ∈ S1.erase z := fun w hw =>
            (List.mem_erase_of_ne (fun h : w = z => hzI (h ▸ hw))).mpr (hIsub w hw)
          have hle := nodup_length_le_of_subset (strictSorted_nodup hIs) hsub_er
          have her := List.length_erase_of_mem hz1
          have hpos : 0 < S1.length := by omega
          omega
        apply sumList_eq_zero; intro J hJ
        have hJlen := powerSublists_mem_length_le hJ
        have hnoIJ : hasKAPBool (2 * t) (unionSorted I J) = false := by
          cases hb : hasKAPBool (2 * t) (unionSorted I J)
          · rfl
          · exfalso
            rcases (hasKAPBool_eq_true_iff hk2 _).mp hb with ⟨a0, d, hd, hAP⟩
            have hmap_nd : ((List.range (2 * t)).map (fun j => a0 + j * d)).Nodup := by
              apply nodup_map_of_inj_on List.nodup_range
              intro i1 _ i2 _ hEq; exact Nat.eq_of_mul_eq_mul_right hd (by omega)
            have hle := nodup_length_le_of_subset hmap_nd (fun z hz => by
              rcases List.mem_map.mp hz with ⟨j, hj, rfl⟩; exact hAP j (List.mem_range.mp hj))
            simp only [List.length_map, List.length_range] at hle
            have hUI := union_inter_length (xs := I) (ys := J)
            omega
        simp [hnoIJ]
    rw [sumList_congr honly, sumList_single (powerSublists_nodup hS1) hS1_in]
  · simp only [hcond, ↓reduceIte]
    apply walshErr_eq_zero_of_no_kap hk2 a b hS1 hS2
    intro hkap
    apply hcond
    have hkapb := (hasKAPBool_eq_true_iff hk2 _).mpr hkap
    rcases hkap with ⟨a0, d, hd, hAP⟩
    have hmap_nd : ((List.range (2 * t)).map (fun j => a0 + j * d)).Nodup := by
      apply nodup_map_of_inj_on List.nodup_range
      intro i1 _ i2 _ hEq; exact Nat.eq_of_mul_eq_mul_right hd (by omega)
    have hle := nodup_length_le_of_subset hmap_nd (fun z hz => by
      rcases List.mem_map.mp hz with ⟨j, hj, rfl⟩; exact hAP j (List.mem_range.mp hj))
    simp only [List.length_map, List.length_range] at hle
    have hUI := union_inter_length (xs := S1) (ys := S2)
    have hnil : interSorted S1 S2 = [] := by
      cases hi : interSorted S1 S2 with
      | nil => rfl
      | cons _ _ => rw [hi] at hUI; simp at hUI; omega
    exact ⟨by omega, by omega, hnil, hkapb⟩

/-- Every strictly sorted `t`-set (`t ≥ 2`) has at most `t * (2 * t - 1)` complementary `t`-sets
    forming a `(2 * t)`-AP! (Each ordered pair of slots `0 ≤ i1 < i2 < 2*t` uniquely pins `(a, d)`
    from the first two elements `x0 < x1` of `S1`.) -/
def h2tComplements (t : Nat) (S1 : List Nat) : List (List Nat) :=
  match S1 with
  | x0 :: x1 :: _ =>
    (List.range (2 * t)).flatMap fun i1 =>
      (List.range (2 * t)).flatMap fun i2 =>
        if i1 < i2 && (x1 - x0) % (i2 - i1) == 0 then
          let d := (x1 - x0) / (i2 - i1)
          if 0 < d && i1 * d ≤ x0 then
            let a := x0 - i1 * d
            let ap := (List.range (2 * t)).map (fun j => a + j * d)
            [ap.filter (fun z => !S1.contains z)]
          else []
        else []
  | _ => []

theorem h2tComplements_length_le (t : Nat) (S1 : List Nat) :
    (h2tComplements t S1).length ≤ t * (2 * t - 1) := by
  unfold h2tComplements
  cases S1 with
  | nil => exact Nat.zero_le _
  | cons x0 rest =>
    cases rest with
    | nil => exact Nat.zero_le _
    | cons x1 rest2 =>
      -- Count pairs `(i1, i2)` in `[0, 2t)^2` with `i1 < i2`: exact sum `∑_{i1 < m} (m - 1 - i1) = m*(m-1)/2`!
      have hcnt : ∀ m : Nat,
          ((List.range m).flatMap fun i1 =>
            (List.range m).flatMap fun i2 =>
              if i1 < i2 && (x1 - x0) % (i2 - i1) == 0 then
                let d := (x1 - x0) / (i2 - i1)
                if 0 < d && i1 * d ≤ x0 then
                  let a := x0 - i1 * d
                  let ap := (List.range (2 * t)).map (fun j => a + j * d)
                  [ap.filter (fun z => !(x0 :: x1 :: rest2).contains z)]
                else []
              else []).length * 2 ≤ m * (m - 1) := by
        intro m
        -- Bound by counting `(i1, i2) ∈ range m × range m` with `i1 < i2`!
        have hstep : ∀ (xs : List Nat) (f : Nat → List (List Nat)),
            (∀ i1, (f i1).length ≤ m - 1 - i1) →
            (xs.flatMap f).length ≤ (xs.map (fun i1 => m - 1 - i1)).sum := by
          intro xs f hf
          induction xs with
          | nil => simp
          | cons a as iha =>
            simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
            have := hf a; omega
        have hinner : ∀ i1 : Nat,
            ((List.range m).flatMap fun i2 =>
              if i1 < i2 && (x1 - x0) % (i2 - i1) == 0 then
                let d := (x1 - x0) / (i2 - i1)
                if 0 < d && i1 * d ≤ x0 then
                  let a := x0 - i1 * d
                  let ap := (List.range (2 * t)).map (fun j => a + j * d)
                  [ap.filter (fun z => !(x0 :: x1 :: rest2).contains z)]
                else []
              else []).length ≤ m - 1 - i1 := by
          intro i1
          have hsub : ∀ k : Nat,
              ((List.range k).flatMap fun i2 =>
                if i1 < i2 && (x1 - x0) % (i2 - i1) == 0 then
                  let d := (x1 - x0) / (i2 - i1)
                  if 0 < d && i1 * d ≤ x0 then
                    let a := x0 - i1 * d
                    let ap := (List.range (2 * t)).map (fun j => a + j * d)
                    [ap.filter (fun z => !(x0 :: x1 :: rest2).contains z)]
                  else []
                else []).length ≤ k - 1 - i1 := by
            intro k
            induction k with
            | zero => simp
            | succ k ihk =>
              rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
              by_cases hlt : i1 < k
              · have h1 : (if i1 < k && (x1 - x0) % (k - i1) == 0 then
                    let d := (x1 - x0) / (k - i1)
                    if 0 < d && i1 * d ≤ x0 then
                      let a := x0 - i1 * d
                      let ap := (List.range (2 * t)).map (fun j => a + j * d)
                      [ap.filter (fun z => !(x0 :: x1 :: rest2).contains z)]
                    else []
                  else []).length ≤ 1 := by
                  split
                  · dsimp only; split <;> simp
                  · simp
                omega
              · have h0 : (i1 < k && ((x1 - x0) % (k - i1) == 0)) = false := by
                  simp [hlt]
                simp only [h0, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.add_zero]
                exact Nat.le_trans ihk (by omega)
          exact hsub m
        have htri : ∀ k : Nat, ((List.range k).map (fun i1 => k - 1 - i1)).sum * 2 = k * (k - 1) := by
          intro k
          induction k with
          | zero => rfl
          | succ k ihk =>
            cases k with
            | zero => rfl
            | succ k' =>
              rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons]
              have hconv : (List.range (k' + 1)).map ((fun i1 => k' + 1 - i1) ∘ (· + 1)) =
                           (List.range (k' + 1)).map (fun i1 => k' + 1 - 1 - i1) := by
                apply List.map_congr_left; intro x _; simp only [Function.comp_def]; omega
              have htop : k' + 1 + 1 - 1 - 0 = k' + 1 := by omega
              have hconv2 : ((List.range (k' + 1)).map (fun x => k' + 1 + 1 - 1 - (x + 1))) =
                            (List.range (k' + 1)).map (fun i1 => k' + 1 - 1 - i1) := by
                apply List.map_congr_left; intro x _; omega
              simp only [Function.comp_def] at *
              rw [htop, hconv2]
              have hmul : (k' + 1 + 1) * (k' + 1 + 1 - 1) = (k' + 1) * 2 + (k' + 1) * (k' + 1 - 1) := by
                have ha : k' + 1 + 1 - 1 = k' + 1 := by omega
                have hb : k' + 1 - 1 = k' := by omega
                have hc : k' + 1 + 1 = k' + 2 := by omega
                rw [ha, hb, hc, Nat.mul_comm (k' + 2) (k' + 1), ← Nat.mul_add, Nat.add_comm 2 k']
              rw [Nat.add_mul, ihk]; omega
        have h1 := hstep (List.range m) _ hinner
        have h2 := htri m
        omega
      have h := hcnt (2 * t)
      have h2t : (2 * t) * (2 * t - 1) = 2 * (t * (2 * t - 1)) := by rw [Nat.mul_assoc]
      rw [h2t, Nat.mul_comm _ 2] at h
      exact Nat.le_of_mul_le_mul_left h (by decide : 0 < 2)

theorem mem_h2tComplements {t : Nat} (ht : 2 ≤ t)
    {S1 S2 : List Nat} (hS1 : StrictSorted S1) (hS2 : StrictSorted S2)
    (hl1 : S1.length = t) (hl2 : S2.length = t) (hinter : interSorted S1 S2 = [])
    (hkap : HasKAP (2 * t) (unionSorted S1 S2)) :
    S2 ∈ h2tComplements t S1 := by
  match hS1eq : S1 with
  | [] => simp at hl1; omega
  | [_] => simp at hl1; omega
  | x0 :: x1 :: rest =>
    have hx01 : x0 < x1 := hS1.1
    rcases hkap with ⟨a, d, hd, hAP⟩
    have hdisj : ∀ z ∈ x0 :: x1 :: rest, z ∉ S2 := fun z hz1 hz2 => by
      have hm := (mem_interSorted hS1 hS2).mpr ⟨hz1, hz2⟩
      rw [hinter] at hm; cases hm
    let ap := (List.range (2 * t)).map (fun j => a + j * d)
    have hap_s : StrictSorted ap := by
      have aux : ∀ a0 k : Nat, StrictSorted ((List.range k).map (fun j => a0 + j * d)) := by
        intro a0 k
        induction k generalizing a0 with
        | zero => trivial
        | succ k ih =>
          rw [List.range_succ_eq_map, List.map_cons, List.map_map]
          simp only [Function.comp_def, Nat.succ_eq_add_one]
          have hconv : (List.range k).map (fun j => a0 + (j + 1) * d) =
                       (List.range k).map (fun j => (a0 + d) + j * d) := by
            apply List.map_congr_left; intro j _; rw [Nat.add_mul, Nat.one_mul]; omega
          rw [hconv]
          cases k with
          | zero => trivial
          | succ k' =>
            have hih := ih (a0 + d)
            rw [List.range_succ_eq_map, List.map_cons] at hih ⊢
            exact ⟨by simp; omega, hih⟩
      exact aux a (2 * t)
    have hap_eq_union : ap = unionSorted (x0 :: x1 :: rest) S2 := by
      have hsub : ∀ z ∈ ap, z ∈ unionSorted (x0 :: x1 :: rest) S2 := by
        intro z hz; rcases List.mem_map.mp hz with ⟨j, hj, rfl⟩; exact hAP j (List.mem_range.mp hj)
      have hlen_ap : ap.length = 2 * t := by simp [ap]
      have hUI := union_inter_length (xs := x0 :: x1 :: rest) (ys := S2)
      rw [hinter] at hUI; simp only [List.length_nil, Nat.add_zero] at hUI
      have hlen_u : (unionSorted (x0 :: x1 :: rest) S2).length = 2 * t := by omega
      apply strictSorted_eq_of_mem_iff hap_s (unionSorted_strictSorted hS1 hS2)
      intro z
      refine ⟨hsub z, fun hzu => Classical.byContradiction fun hzap => ?_⟩
      have hsub_er : ∀ w ∈ ap, w ∈ (unionSorted (x0 :: x1 :: rest) S2).erase z := fun w hw =>
        (List.mem_erase_of_ne (fun h : w = z => hzap (h ▸ hw))).mpr (hsub w hw)
      have hle := nodup_length_le_of_subset (strictSorted_nodup hap_s) hsub_er
      have her := List.length_erase_of_mem hzu
      omega
    have hx0_ap : x0 ∈ ap := hap_eq_union ▸ mem_unionSorted.mpr (Or.inl (.head _))
    have hx1_ap : x1 ∈ ap := hap_eq_union ▸ mem_unionSorted.mpr (Or.inl (.tail _ (.head _)))
    rcases List.mem_map.mp hx0_ap with ⟨i1, hi1, hx0_eq⟩
    rcases List.mem_map.mp hx1_ap with ⟨i2, hi2, hx1_eq⟩
    rw [List.mem_range] at hi1 hi2
    have hi12 : i1 < i2 := Classical.byContradiction fun hge => by
      have : i2 * d ≤ i1 * d := Nat.mul_le_mul_right d (by omega)
      omega
    have hdiff : x1 - x0 = (i2 - i1) * d := by
      have hle : i1 * d ≤ i2 * d := Nat.mul_le_mul_right d (Nat.le_of_lt hi12)
      rw [Nat.sub_mul]; omega
    have hmod0 : (x1 - x0) % (i2 - i1) = 0 := by rw [hdiff, Nat.mul_mod_right]
    have hdiv : (x1 - x0) / (i2 - i1) = d := by rw [hdiff, Nat.mul_div_right _ (by omega)]
    have hle_x0 : i1 * d ≤ x0 := by omega
    have ha_eq : x0 - i1 * d = a := by omega
    have hS2_eq : ap.filter (fun z => !(x0 :: x1 :: rest).contains z) = S2 := by
      apply strictSorted_eq_of_mem_iff (strictSorted_filter _ hap_s) hS2
      intro z
      simp only [List.mem_filter, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
      rw [hap_eq_union, mem_unionSorted]
      constructor
      · rintro ⟨hz1 | hz2, hnot1⟩
        · exact False.elim (hnot1 hz1)
        · exact hz2
      · intro hz2; exact ⟨Or.inr hz2, fun hz1 => hdisj z hz1 hz2⟩
    unfold h2tComplements
    rw [List.mem_flatMap]
    refine ⟨i1, List.mem_range.mpr hi1, List.mem_flatMap.mpr ⟨i2, List.mem_range.mpr hi2, ?_⟩⟩
    have hc1 : (i1 < i2 && ((x1 - x0) % (i2 - i1) == 0)) = true := by simp [hi12, hmod0]
    have hc2 : (0 < d && decide (i1 * d ≤ x0)) = true := by simp [hd, hle_x0]
    simp only [hc1, ↓reduceIte, hdiv, hc2, ha_eq, List.mem_singleton]
    exact hS2_eq.symm

/-- Elementary inequality `2^t * (t * (2 * t - 1)) ≤ 5^t` for every `t ≥ 2`! -/
theorem two_pow_mul_deg_le_five_pow (t : Nat) (ht : 2 ≤ t) :
    2 ^ t * (t * (2 * t - 1)) ≤ 5 ^ t := by
  induction t with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => omega
    | succ m' =>
      cases m' with
      | zero => decide  -- t = 2: 4 * 6 = 24 ≤ 25!
      | succ m'' =>
        have hih := ih (by omega)
        -- Need: 2^(m''+3) * ((m''+3)*(2m''+5)) ≤ 5^(m''+3)
        -- Since 2*(m''+3)*(2m''+5) ≤ 5*(m''+2)*(2m''+3) for all m'' ≥ 0!
        have hstep : 2 * ((m'' + 3) * (2 * (m'' + 3) - 1)) ≤ 5 * ((m'' + 2) * (2 * (m'' + 2) - 1)) := by
          have ha : 2 * (m'' + 3) - 1 = 2 * m'' + 5 := by omega
          have hb : 2 * (m'' + 2) - 1 = 2 * m'' + 3 := by omega
          rw [ha, hb]
          have h1 : 2 * ((m'' + 3) * (2 * m'' + 5)) = 4 * (m'' * m'') + 22 * m'' + 30 := by
            simp only [Nat.add_mul, Nat.mul_add]
            have hm1 : 2 * (m'' * (2 * m'')) = 4 * (m'' * m'') := by ac_rfl
            have hm2 : 2 * (m'' * 5) = 10 * m'' := by ac_rfl
            have hm3 : 2 * (3 * (2 * m'')) = 12 * m'' := by ac_rfl
            omega
          have h2 : 5 * ((m'' + 2) * (2 * m'' + 3)) = 10 * (m'' * m'') + 35 * m'' + 30 := by
            simp only [Nat.add_mul, Nat.mul_add]
            have hm1 : 5 * (m'' * (2 * m'')) = 10 * (m'' * m'') := by ac_rfl
            have hm2 : 5 * (m'' * 3) = 15 * m'' := by ac_rfl
            have hm3 : 5 * (2 * (2 * m'')) = 20 * m'' := by ac_rfl
            omega
          omega
        rw [Nat.pow_succ 2 (m'' + 2), Nat.pow_succ 5 (m'' + 2)]
        calc 2 ^ (m'' + 2) * 2 * ((m'' + 3) * (2 * (m'' + 3) - 1))
          _ = 2 ^ (m'' + 2) * (2 * ((m'' + 3) * (2 * (m'' + 3) - 1))) := by rw [Nat.mul_assoc]
          _ ≤ 2 ^ (m'' + 2) * (5 * ((m'' + 2) * (2 * (m'' + 2) - 1))) := Nat.mul_le_mul_left _ hstep
          _ = 2 ^ (m'' + 2) * ((m'' + 2) * (2 * (m'' + 2) - 1)) * 5 := by ac_rfl
          _ ≤ 5 ^ (m'' + 2) * 5 := Nat.mul_le_mul_right 5 hih

/-- **SHARP ALL-ORDER `H_{2t}` THEOREM (`t ≥ 2`, All `N`):**
    For **every** Lasserre order `t ≥ 2` and **every** `N : Nat`,
      `L_t(H_{2t}(N)) ≥ L_t^+(H_{2t}(N)) ≥ (2 / 7) * N`
    (exact integer density `2/7`, scale `D = 7^(2*t)`, zero additive-quadruple correlations)! -/
theorem lasserre_Lt_H2t_two_sevenths_all_N (t N : Nat) (ht : 2 ≤ t) :
    let D : Int := (7 : Int) ^ (2 * t)
    let μ := muTrunc t (2 * t) 2 5
    FeasibleLtPos N t (2 * t) D μ ∧
    7 * sumObjLt N μ = 2 * (N : Int) * D := by
  intro D μ
  have hk2 : 2 ≤ 2 * t := by omega
  have hD_pos : 0 < D := int_pow_pos (by decide : (0 : Int) < 7) (2 * t)
  have hnorm : μ [] = D := by
    dsimp only [μ, D, muTrunc, muBern]
    have hno : hasKAPBool (2 * t) [] = false := by
      cases hb : hasKAPBool (2 * t) []
      · rfl
      · exfalso; rcases (hasKAPBool_eq_true_iff hk2 []).mp hb with ⟨_, _, _, hAP⟩
        have := hAP 0 (by omega); cases this
    simp [hno]
  have hnn : ∀ S : List Nat, 0 ≤ μ S := by
    intro S; dsimp only [μ, muTrunc, muBern]
    split
    · decide
    · exact Int.mul_nonneg (int_pow_nonneg (by decide) _) (int_pow_nonneg (by decide) _)
  have hobj : 7 * sumObjLt N μ = 2 * (N : Int) * D := by
    unfold sumObjLt
    have heach : ∀ i ∈ List.range N, μ [i] = 2 * (7 : Int) ^ (2 * t - 1) := by
      intro i _; dsimp only [μ, muTrunc, muBern]
      have hno : hasKAPBool (2 * t) [i] = false := by
        cases hb : hasKAPBool (2 * t) [i]
        · rfl
        · exfalso; rcases (hasKAPBool_eq_true_iff hk2 [i]).mp hb with ⟨a0, d, hd, hAP⟩
          have h0 := hAP 0 (by omega); have h1 := hAP 1 (by omega); simp at h0 h1; omega
      simp [hno]
    rw [sumList_congr heach, sumList_const, List.length_range]
    have hD_eq : D = (7 : Int) ^ (2 * t - 1) * 7 := by
      dsimp only [D]; rw [← Int.pow_succ]; congr 1; omega
    rw [hD_eq]; ac_rfl
  have hpsd : ∀ v : List Nat → Int, 0 ≤ quadLt N t μ v := by
    intro v
    rw [quad_trunc_eq_walsh_minus_err]
    let F := walshF N t 2 5 v
    -- Direct Gershgorin on `F`: `walshErr` is ONLY supported on `|S1| = |S2| = t`!
    -- On `|S| = t`, diagonal weight is `10^t = 2^t * 5^t`, and each off-diagonal entry is `2^(2t) = 2^t * 2^t`!
    -- Row count is `≤ t*(2t-1)`, and `t*(2t-1) * 2^t ≤ 5^t`!
    have herr_lb :
        -(sumList (rowsOf N t) (fun S1 => sumList (rowsOf N t) (fun S2 =>
            ((walshErr (2 * t) 2 5 S1 S2).natAbs : Int) * (F S1 * F S1 + F S2 * F S2)))) ≤
        -(2 * sumList (rowsOf N t) (fun S1 => sumList (rowsOf N t) (fun S2 =>
            F S1 * F S2 * walshErr (2 * t) 2 5 S1 S2))) := by
      have hpull :
          -(2 * sumList (rowsOf N t) (fun S1 => sumList (rowsOf N t) (fun S2 =>
            F S1 * F S2 * walshErr (2 * t) 2 5 S1 S2))) =
          sumList (rowsOf N t) (fun S1 => sumList (rowsOf N t) (fun S2 =>
            2 * (F S1 * F S2 * (-walshErr (2 * t) 2 5 S1 S2)))) := by
        have h1 := sumList_mul_left (rowsOf N t) (-2) (fun S1 => sumList (rowsOf N t) (fun S2 =>
          F S1 * F S2 * walshErr (2 * t) 2 5 S1 S2))
        have hneg : (-2 : Int) * sumList (rowsOf N t) (fun S1 => sumList (rowsOf N t) (fun S2 =>
          F S1 * F S2 * walshErr (2 * t) 2 5 S1 S2)) =
          -(2 * sumList (rowsOf N t) (fun S1 => sumList (rowsOf N t) (fun S2 =>
          F S1 * F S2 * walshErr (2 * t) 2 5 S1 S2))) := Int.neg_mul 2 _
        rw [← hneg, ← h1]
        apply sumList_congr; intro S1 _
        rw [← sumList_mul_left]
        apply sumList_congr; intro S2 _
        rw [Int.mul_neg, Int.mul_neg]
        have h2 : (-2 : Int) * (F S1 * F S2 * walshErr (2 * t) 2 5 S1 S2) =
                  -(2 * (F S1 * F S2 * walshErr (2 * t) 2 5 S1 S2)) := Int.neg_mul 2 _
        exact h2
      have hneg_l :
          -(sumList (rowsOf N t) (fun S1 => sumList (rowsOf N t) (fun S2 =>
            ((walshErr (2 * t) 2 5 S1 S2).natAbs : Int) * (F S1 * F S1 + F S2 * F S2)))) =
          sumList (rowsOf N t) (fun S1 => sumList (rowsOf N t) (fun S2 =>
            -(((walshErr (2 * t) 2 5 S1 S2).natAbs : Int) * (F S1 * F S1 + F S2 * F S2)))) := by
        have h1 := sumList_mul_left (rowsOf N t) (-1) (fun S1 => sumList (rowsOf N t) (fun S2 =>
          ((walshErr (2 * t) 2 5 S1 S2).natAbs : Int) * (F S1 * F S1 + F S2 * F S2)))
        simp only [Int.neg_mul, Int.one_mul] at h1
        rw [← h1]
        apply sumList_congr; intro S1 _
        have h2 := sumList_mul_left (rowsOf N t) (-1) (fun S2 =>
          ((walshErr (2 * t) 2 5 S1 S2).natAbs : Int) * (F S1 * F S1 + F S2 * F S2))
        simp only [Int.neg_mul, Int.one_mul] at h2
        exact h2.symm
      rw [hpull, hneg_l]
      apply sumList_le; intro S1 _
      apply sumList_le; intro S2 _
      have hcs := two_mul_ge_neg_abs_sq (-walshErr (2 * t) 2 5 S1 S2) (F S1) (F S2)
      rw [Int.natAbs_neg] at hcs
      exact hcs
    have hsym :
        sumList (rowsOf N t) (fun S1 => sumList (rowsOf N t) (fun S2 =>
          ((walshErr (2 * t) 2 5 S1 S2).natAbs : Int) * (F S1 * F S1 + F S2 * F S2))) =
        2 * sumList (rowsOf N t) (fun S1 =>
          (F S1 * F S1) * sumList (rowsOf N t) (fun S2 =>
            ((walshErr (2 * t) 2 5 S1 S2).natAbs : Int))) := by
      have hsplit :
          sumList (rowsOf N t) (fun S1 => sumList (rowsOf N t) (fun S2 =>
            ((walshErr (2 * t) 2 5 S1 S2).natAbs : Int) * (F S1 * F S1 + F S2 * F S2))) =
          sumList (rowsOf N t) (fun S1 => sumList (rowsOf N t) (fun S2 =>
            ((walshErr (2 * t) 2 5 S1 S2).natAbs : Int) * (F S1 * F S1))) +
          sumList (rowsOf N t) (fun S1 => sumList (rowsOf N t) (fun S2 =>
            ((walshErr (2 * t) 2 5 S1 S2).natAbs : Int) * (F S2 * F S2))) := by
        rw [← sumList_add]
        apply sumList_congr; intro S1 _
        rw [← sumList_add]
        apply sumList_congr; intro S2 _; rw [Int.mul_add]
      rw [hsplit]
      have hsw :
          sumList (rowsOf N t) (fun S1 => sumList (rowsOf N t) (fun S2 =>
            ((walshErr (2 * t) 2 5 S1 S2).natAbs : Int) * (F S2 * F S2))) =
          sumList (rowsOf N t) (fun S1 => sumList (rowsOf N t) (fun S2 =>
            ((walshErr (2 * t) 2 5 S1 S2).natAbs : Int) * (F S1 * F S1))) := by
        rw [sumList_swap]
        apply sumList_congr; intro S1 _
        apply sumList_congr; intro S2 _
        rw [walshErr_symm (2 * t) 2 5 S2 S1]
      rw [hsw]
      have hf :
          sumList (rowsOf N t) (fun S1 => sumList (rowsOf N t) (fun S2 =>
            ((walshErr (2 * t) 2 5 S1 S2).natAbs : Int) * (F S1 * F S1))) =
          sumList (rowsOf N t) (fun S1 =>
            (F S1 * F S1) * sumList (rowsOf N t) (fun S2 => ((walshErr (2 * t) 2 5 S1 S2).natAbs : Int))) := by
        apply sumList_congr; intro S1 _
        rw [← sumList_mul_left]
        apply sumList_congr; intro S2 _; ac_rfl
      rw [hf]; omega
    have hrow : ∀ S1 ∈ rowsOf N t,
        sumList (rowsOf N t) (fun S2 => ((walshErr (2 * t) 2 5 S1 S2).natAbs : Int)) ≤
        ((2 : Int) * 5) ^ S1.length := by
      intro S1 hS1
      rcases mem_rowsOf_iff.mp hS1 with ⟨hS1s, _, hS1len⟩
      by_cases hlt : S1.length = t
      · -- Cover nonzero S2 by `cs := (h2tComplements t S1).filter (fun L => L.length == t)`!
        let cs := (h2tComplements t S1).filter (fun L => L.length == t)
        have hcs_sorted : ∀ L ∈ cs, StrictSorted L ∧ L.length = t := by
          intro L hL
          simp only [cs, List.mem_filter, beq_iff_eq] at hL
          refine ⟨?_, hL.2⟩
          -- Every element in `h2tComplements t S1` is `ap.filter ...` with `d > 0`, hence `StrictSorted`!
          have hmem := hL.1
          unfold h2tComplements at hmem
          cases S1 with
          | nil => cases hmem
          | cons x0 rest =>
            cases rest with
            | nil => cases hmem
            | cons x1 rest2 =>
              rcases List.mem_flatMap.mp hmem with ⟨i1, _, hmem1⟩
              rcases List.mem_flatMap.mp hmem1 with ⟨i2, _, hmem2⟩
              split at hmem2
              · dsimp only at hmem2
                split at hmem2
                · next _ hcond2 =>
                  simp only [List.mem_singleton] at hmem2
                  subst hmem2
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond2
                  apply strictSorted_filter
                  have hd : 0 < (x1 - x0) / (i2 - i1) := hcond2.1
                  have aux : ∀ a0 k : Nat, StrictSorted ((List.range k).map (fun j => a0 + j * ((x1 - x0) / (i2 - i1)))) := by
                    intro a0 k
                    induction k generalizing a0 with
                    | zero => trivial
                    | succ k ih =>
                      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
                      simp only [Function.comp_def, Nat.succ_eq_add_one]
                      have hconv : (List.range k).map (fun j => a0 + (j + 1) * ((x1 - x0) / (i2 - i1))) =
                                   (List.range k).map (fun j => (a0 + (x1 - x0) / (i2 - i1)) + j * ((x1 - x0) / (i2 - i1))) := by
                        apply List.map_congr_left; intro j _; rw [Nat.add_mul, Nat.one_mul]; omega
                      rw [hconv]
                      cases k with
                      | zero => trivial
                      | succ k' =>
                        have hih := ih (a0 + (x1 - x0) / (i2 - i1))
                        rw [List.range_succ_eq_map, List.map_cons] at hih ⊢
                        refine ⟨?_, hih⟩
                        rw [Nat.zero_mul, Nat.add_zero, Nat.add_zero]
                        exact Nat.lt_add_of_pos_right hd
                  exact aux _ (2 * t)
                · cases hmem2
              · cases hmem2
        have hcov := sumList_nonneg_le_cover (rowsOf_nodup N t) (cs := cs)
          (fun S2 => ((walshErr (2 * t) 2 5 S1 S2).natAbs : Int))
          (fun _ => Int.natCast_nonneg _)
          (fun S2 hS2 hnz => by
            rcases mem_rowsOf_iff.mp hS2 with ⟨hS2s, _, hS2len⟩
            rw [walshErr_H2t_eq ht 2 5 hS1s hS2s hS1len hS2len] at hnz
            by_cases hc : S1.length = t ∧ S2.length = t ∧ interSorted S1 S2 = [] ∧ hasKAPBool (2 * t) (unionSorted S1 S2) = true
            · simp only [cs, List.mem_filter, beq_iff_eq]
              exact ⟨mem_h2tComplements ht hS1s hS2s hc.1 hc.2.1 hc.2.2.1 ((hasKAPBool_eq_true_iff hk2 _).mp hc.2.2.2), hc.2.1⟩
            · simp [hc] at hnz)
        have hle_each : sumList cs (fun S2 => ((walshErr (2 * t) 2 5 S1 S2).natAbs : Int)) ≤
            (cs.length : Int) * (2 : Int) ^ (2 * t) := by
          rw [← sumList_const]
          apply sumList_le; intro S2 hS2
          have ⟨hS2s, hS2len⟩ := hcs_sorted S2 hS2
          rw [walshErr_H2t_eq ht 2 5 hS1s hS2s hS1len (by omega)]
          split
          · rw [Int.natAbs_of_nonneg (int_pow_nonneg (by decide) _)]
            exact Int.le_refl _
          · exact int_pow_nonneg (by decide) _
        have hcs_len : cs.length ≤ t * (2 * t - 1) :=
          Nat.le_trans (List.length_filter_le _ _) (h2tComplements_length_le t S1)
        have hdeg := two_pow_mul_deg_le_five_pow t ht
        have hcast : ∀ a0 n : Nat, ((a0 ^ n : Nat) : Int) = (a0 : Int) ^ n := fun a0 n => by
          induction n with | zero => rfl | succ m ih => rw [Nat.pow_succ, Int.pow_succ, Int.natCast_mul, ih]
        have hbound : (cs.length : Int) * (2 : Int) ^ (2 * t) ≤ ((2 : Int) * 5) ^ t := by
          have h1 : cs.length * 2 ^ (2 * t) ≤ (2 * 5) ^ t := by
            have he2 : 2 ^ (2 * t) = 2 ^ t * 2 ^ t := by rw [← Nat.pow_add]; congr 1; omega
            rw [he2, Nat.mul_pow]
            calc cs.length * (2 ^ t * 2 ^ t)
              _ = 2 ^ t * (2 ^ t * cs.length) := by ac_rfl
              _ ≤ 2 ^ t * (2 ^ t * (t * (2 * t - 1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcs_len)
              _ ≤ 2 ^ t * 5 ^ t := Nat.mul_le_mul_left _ hdeg
          have hI := Int.ofNat_le.mpr h1
          rw [Int.natCast_mul, hcast, hcast] at hI
          simpa using hI
        rw [hlt]; omega
      · have hz : sumList (rowsOf N t) (fun S2 => ((walshErr (2 * t) 2 5 S1 S2).natAbs : Int)) = 0 := by
          apply sumList_eq_zero; intro S2 hS2
          rcases mem_rowsOf_iff.mp hS2 with ⟨hS2s, _, hS2len⟩
          rw [walshErr_H2t_eq ht 2 5 hS1s hS2s hS1len hS2len]
          simp [hlt]
        rw [hz]; exact int_pow_nonneg (by decide) _
    have hdiag_ge :
        sumList (rowsOf N t) (fun S1 =>
          (F S1 * F S1) * sumList (rowsOf N t) (fun S2 => ((walshErr (2 * t) 2 5 S1 S2).natAbs : Int))) ≤
        sumList (rowsOf N t) (fun S => ((2 : Int) * 5) ^ S.length * (F S * F S)) := by
      apply sumList_le; intro S1 hS1
      have h1 := Int.mul_le_mul_of_nonneg_left (hrow S1 hS1) (sq_nonneg_int (F S1))
      calc (F S1 * F S1) * sumList (rowsOf N t) (fun S2 => ((walshErr (2 * t) 2 5 S1 S2).natAbs : Int))
        _ ≤ (F S1 * F S1) * ((2 : Int) * 5) ^ S1.length := h1
        _ = ((2 : Int) * 5) ^ S1.length * (F S1 * F S1) := Int.mul_comm _ _
    rw [hsym] at herr_lb
    have hfin2 : 0 ≤ 2 * (sumList (rowsOf N t) (fun S => ((2 : Int) * 5) ^ S.length * (F S * F S)) -
        sumList (rowsOf N t) (fun S1 => sumList (rowsOf N t) (fun S2 =>
          F S1 * F S2 * walshErr (2 * t) 2 5 S1 S2))) := by
      rw [Int.mul_sub]
      omega
    dsimp only [F] at hfin2
    omega
  exact ⟨⟨⟨hD_pos, hnorm, fun S hkap => by
      dsimp only [μ, muTrunc]; simp [(hasKAPBool_eq_true_iff hk2 S).mpr hkap], hpsd⟩, hnn⟩, hobj⟩

/-- **Corollary (`L_2^+(H_4(N)) ≥ (2/7) N`, All `N : Nat`):**
    Order-2 Lasserre (degree-4 Sum-of-Squares) on 4-APs stays strictly above `(2/7) N` for all `N`. -/
theorem lasserre2_H4_two_sevenths_all_N (N : Nat) :
    ∃ μ : List Nat → Int,
      FeasibleLtPos N 2 4 2401 μ ∧
      7 * sumObjLt N μ = 2 * (N : Int) * 2401 :=
  ⟨muTrunc 2 4 2 5, lasserre_Lt_H2t_two_sevenths_all_N 2 N (by decide)⟩

/-- **Corollary (`L_3^+(H_6(N)) ≥ (2/7) N`, All `N : Nat`):**
    Order-3 Lasserre (degree-6 Sum-of-Squares) on 6-APs stays strictly above `(2/7) N` for all `N`. -/
theorem lasserre3_H6_two_sevenths_all_N (N : Nat) :
    ∃ μ : List Nat → Int,
      FeasibleLtPos N 3 6 117649 μ ∧
      7 * sumObjLt N μ = 2 * (N : Int) * 117649 :=
  ⟨muTrunc 3 6 2 5, lasserre_Lt_H2t_two_sevenths_all_N 3 N (by decide)⟩

/-- All `20` ordered index triples `0 ≤ i1 < i2 < i3 < 6` for sharp 6-AP triple-pinning. -/
def triples6 : List (Nat × Nat × Nat) :=
  [(0,1,2), (1,2,3), (2,3,4), (3,4,5), (0,2,4), (1,3,5),
   (0,1,3), (1,2,4), (2,3,5),
   (0,2,3), (1,3,4), (2,4,5),
   (0,1,4), (1,2,5),
   (0,3,4), (1,4,5),
   (0,2,5), (0,3,5), (0,1,5), (0,4,5)]

def h6Item (x0 x1 x2 : Nat) (tr : Nat × Nat × Nat) : List (List Nat) :=
  let (i1, i2, i3) := tr
  if (x1 - x0) * (i3 - i2) == (x2 - x1) * (i2 - i1) && (x1 - x0) % (i2 - i1) == 0 then
    let d := (x1 - x0) / (i2 - i1)
    if 0 < d && i1 * d ≤ x0 then
      let a := x0 - i1 * d
      let ap := (List.range 6).map (fun j => a + j * d)
      [ap.filter (fun z => ![x0, x1, x2].contains z)]
    else []
  else []

/-- Sharp 6-AP complements of a sorted 3-set `S1 = [x0, x1, x2]` pinned by ratio `(x1-x0)/(i2-i1) = (x2-x1)/(i3-i2)`. -/
def h6Complements (S1 : List Nat) : List (List Nat) :=
  match S1 with
  | [x0, x1, x2] => triples6.flatMap (h6Item x0 x1 x2)
  | _ => []

theorem h6Item_length_le (x0 x1 x2 i1 i2 i3 : Nat) :
    (h6Item x0 x1 x2 (i1, i2, i3)).length ≤
    if (x1 - x0) * (i3 - i2) = (x2 - x1) * (i2 - i1) then 1 else 0 := by
  unfold h6Item
  by_cases hr : (x1 - x0) * (i3 - i2) = (x2 - x1) * (i2 - i1)
  · simp only [hr, ↓reduceIte]
    split
    · split <;> simp
    · simp
  · have hb : ((x1 - x0) * (i3 - i2) == (x2 - x1) * (i2 - i1)) = false := beq_false_of_ne hr
    simp only [hr, hb, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.length_nil]
    exact Nat.le_refl 0

private theorem sum20_ratio_le_6
    (d1 d2 : Nat) (hd1 : 0 < d1) (hd2 : 0 < d2)
    (a01 a02 a03 a04 a05 a06 a07 a08 a09 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : Nat)
    (n01 : a01 ≤ if d1 = d2 then 1 else 0) (n02 : a02 ≤ if d1 = d2 then 1 else 0)
    (n03 : a03 ≤ if d1 = d2 then 1 else 0) (n04 : a04 ≤ if d1 = d2 then 1 else 0)
    (n05 : a05 ≤ if d1 = d2 then 1 else 0) (n06 : a06 ≤ if d1 = d2 then 1 else 0)
    (n07 : a07 ≤ if 2 * d1 = d2 then 1 else 0) (n08 : a08 ≤ if 2 * d1 = d2 then 1 else 0)
    (n09 : a09 ≤ if 2 * d1 = d2 then 1 else 0)
    (n10 : a10 ≤ if d1 = 2 * d2 then 1 else 0) (n11 : a11 ≤ if d1 = 2 * d2 then 1 else 0)
    (n12 : a12 ≤ if d1 = 2 * d2 then 1 else 0)
    (n13 : a13 ≤ if 3 * d1 = d2 then 1 else 0) (n14 : a14 ≤ if 3 * d1 = d2 then 1 else 0)
    (n15 : a15 ≤ if d1 = 3 * d2 then 1 else 0) (n16 : a16 ≤ if d1 = 3 * d2 then 1 else 0)
    (n17 : a17 ≤ if 3 * d1 = 2 * d2 then 1 else 0) (n18 : a18 ≤ if 2 * d1 = 3 * d2 then 1 else 0)
    (n19 : a19 ≤ if 4 * d1 = d2 then 1 else 0) (n20 : a20 ≤ if d1 = 4 * d2 then 1 else 0) :
    a01 + (a02 + (a03 + (a04 + (a05 + (a06 + (a07 + (a08 + (a09 + (a10 +
    (a11 + (a12 + (a13 + (a14 + (a15 + (a16 + (a17 + (a18 + (a19 + a20)))))))))))))))))) ≤ 6 := by
  have c1 : a01 + a02 + a03 + a04 + a05 + a06 ≤ if d1 = d2 then 6 else 0 := by
    by_cases h : d1 = d2 <;> simp only [h, ↓reduceIte] at n01 n02 n03 n04 n05 n06 ⊢ <;> omega
  have c2 : a07 + a08 + a09 ≤ if 2 * d1 = d2 then 3 else 0 := by
    by_cases h : 2 * d1 = d2 <;> simp only [h, ↓reduceIte] at n07 n08 n09 ⊢ <;> omega
  have c3 : a10 + a11 + a12 ≤ if d1 = 2 * d2 then 3 else 0 := by
    by_cases h : d1 = 2 * d2 <;> simp only [h, ↓reduceIte] at n10 n11 n12 ⊢ <;> omega
  have c4 : a13 + a14 ≤ if 3 * d1 = d2 then 2 else 0 := by
    by_cases h : 3 * d1 = d2 <;> simp only [h, ↓reduceIte] at n13 n14 ⊢ <;> omega
  have c5 : a15 + a16 + a17 + a18 + a19 + a20 ≤
      if d1 = d2 ∨ 2 * d1 = d2 ∨ d1 = 2 * d2 ∨ 3 * d1 = d2 then 0 else 6 := by
    by_cases h : d1 = d2 ∨ 2 * d1 = d2 ∨ d1 = 2 * d2 ∨ 3 * d1 = d2
    · rw [ite_eq_left h]
      have f15 : ¬ (d1 = 3 * d2) := by omega
      have f17 : ¬ (3 * d1 = 2 * d2) := by omega
      have f18 : ¬ (2 * d1 = 3 * d2) := by omega
      have f19 : ¬ (4 * d1 = d2) := by omega
      have f20 : ¬ (d1 = 4 * d2) := by omega
      simp only [f15, f17, f18, f19, f20, ↓reduceIte] at n15 n16 n17 n18 n19 n20
      omega
    · rw [ite_eq_right h]
      have b15 : a15 ≤ 1 := Nat.le_trans n15 (by split <;> decide)
      have b16 : a16 ≤ 1 := Nat.le_trans n16 (by split <;> decide)
      have b17 : a17 ≤ 1 := Nat.le_trans n17 (by split <;> decide)
      have b18 : a18 ≤ 1 := Nat.le_trans n18 (by split <;> decide)
      have b19 : a19 ≤ 1 := Nat.le_trans n19 (by split <;> decide)
      have b20 : a20 ≤ 1 := Nat.le_trans n20 (by split <;> decide)
      omega
  have hreassoc :
      a01 + (a02 + (a03 + (a04 + (a05 + (a06 + (a07 + (a08 + (a09 + (a10 +
      (a11 + (a12 + (a13 + (a14 + (a15 + (a16 + (a17 + (a18 + (a19 + a20)))))))))))))))))) =
      (a01 + a02 + a03 + a04 + a05 + a06) + (a07 + a08 + a09) + (a10 + a11 + a12) +
      (a13 + a14) + (a15 + a16 + a17 + a18 + a19 + a20) := by ac_rfl
  rw [hreassoc]
  by_cases r1 : d1 = d2
  · have h5 : d1 = d2 ∨ 2 * d1 = d2 ∨ d1 = 2 * d2 ∨ 3 * d1 = d2 := Or.inl r1
    have f2 : ¬ (2 * d1 = d2) := by omega
    have f3 : ¬ (d1 = 2 * d2) := by omega
    have f4 : ¬ (3 * d1 = d2) := by omega
    rw [ite_eq_left r1] at c1; rw [ite_eq_right f2] at c2
    rw [ite_eq_right f3] at c3; rw [ite_eq_right f4] at c4; rw [ite_eq_left h5] at c5
    omega
  · by_cases r2 : 2 * d1 = d2
    · have h5 : d1 = d2 ∨ 2 * d1 = d2 ∨ d1 = 2 * d2 ∨ 3 * d1 = d2 := Or.inr (Or.inl r2)
      have f3 : ¬ (d1 = 2 * d2) := by omega
      have f4 : ¬ (3 * d1 = d2) := by omega
      rw [ite_eq_right r1] at c1; rw [ite_eq_left r2] at c2
      rw [ite_eq_right f3] at c3; rw [ite_eq_right f4] at c4; rw [ite_eq_left h5] at c5
      omega
    · by_cases r3 : d1 = 2 * d2
      · have h5 : d1 = d2 ∨ 2 * d1 = d2 ∨ d1 = 2 * d2 ∨ 3 * d1 = d2 := Or.inr (Or.inr (Or.inl r3))
        have f4 : ¬ (3 * d1 = d2) := by omega
        rw [ite_eq_right r1] at c1; rw [ite_eq_right r2] at c2
        rw [ite_eq_left r3] at c3; rw [ite_eq_right f4] at c4; rw [ite_eq_left h5] at c5
        omega
      · by_cases r4 : 3 * d1 = d2
        · have h5 : d1 = d2 ∨ 2 * d1 = d2 ∨ d1 = 2 * d2 ∨ 3 * d1 = d2 := Or.inr (Or.inr (Or.inr r4))
          rw [ite_eq_right r1] at c1; rw [ite_eq_right r2] at c2
          rw [ite_eq_right r3] at c3; rw [ite_eq_left r4] at c4; rw [ite_eq_left h5] at c5
          omega
        · have h5 : ¬ (d1 = d2 ∨ 2 * d1 = d2 ∨ d1 = 2 * d2 ∨ 3 * d1 = d2) := by omega
          rw [ite_eq_right r1] at c1; rw [ite_eq_right r2] at c2
          rw [ite_eq_right r3] at c3; rw [ite_eq_right r4] at c4; rw [ite_eq_right h5] at c5
          omega

theorem h6Complements_length_le_6 (S1 : List Nat) (hS1 : StrictSorted S1) :
    (h6Complements S1).length ≤ 6 := by
  match S1 with
  | [x0, x1, x2] =>
    have hx01 : x0 < x1 := hS1.1
    have hx12 : x1 < x2 := hS1.2.1
    unfold h6Complements triples6
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
    have hnorm : ∀ (i1 i2 i3 : Nat) (q : Prop) [Decidable q],
        ((x1 - x0) * (i3 - i2) = (x2 - x1) * (i2 - i1) ↔ q) →
        (h6Item x0 x1 x2 (i1, i2, i3)).length ≤ (if q then 1 else 0) := by
      intro i1 i2 i3 q _ hpq
      have ha := h6Item_length_le x0 x1 x2 i1 i2 i3
      by_cases hq : q
      · rw [ite_eq_left hq]; rw [ite_eq_left (hpq.mpr hq)] at ha; exact ha
      · rw [ite_eq_right hq]; rw [ite_eq_right (fun hp => hq (hpq.mp hp))] at ha; exact ha
    exact sum20_ratio_le_6 (x1 - x0) (x2 - x1) (by omega) (by omega)
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (hnorm 0 1 2 _ (by omega)) (hnorm 1 2 3 _ (by omega)) (hnorm 2 3 4 _ (by omega))
      (hnorm 3 4 5 _ (by omega)) (hnorm 0 2 4 _ (by omega)) (hnorm 1 3 5 _ (by omega))
      (hnorm 0 1 3 _ (by omega)) (hnorm 1 2 4 _ (by omega)) (hnorm 2 3 5 _ (by omega))
      (hnorm 0 2 3 _ (by omega)) (hnorm 1 3 4 _ (by omega)) (hnorm 2 4 5 _ (by omega))
      (hnorm 0 1 4 _ (by omega)) (hnorm 1 2 5 _ (by omega))
      (hnorm 0 3 4 _ (by omega)) (hnorm 1 4 5 _ (by omega))
      (hnorm 0 2 5 _ (by omega)) (hnorm 0 3 5 _ (by omega))
      (hnorm 0 1 5 _ (by omega)) (hnorm 0 4 5 _ (by omega))
  | [] => exact Nat.zero_le _
  | [_] => exact Nat.zero_le _
  | [_, _] => exact Nat.zero_le _
  | _ :: _ :: _ :: _ :: _ => exact Nat.zero_le _

theorem mem_h6Complements {S1 S2 : List Nat} (hS1 : StrictSorted S1) (hS2 : StrictSorted S2)
    (hl1 : S1.length = 3) (hl2 : S2.length = 3) (hinter : interSorted S1 S2 = [])
    (hkap : HasKAP 6 (unionSorted S1 S2)) :
    S2 ∈ h6Complements S1 := by
  match S1 with
  | [x0, x1, x2] =>
    have hx01 : x0 < x1 := hS1.1
    have hx12 : x1 < x2 := hS1.2.1
    rcases hkap with ⟨a, d, hd, hAP⟩
    have hdisj : ∀ z ∈ [x0, x1, x2], z ∉ S2 := fun z hz1 hz2 => by
      have hm := (mem_interSorted hS1 hS2).mpr ⟨hz1, hz2⟩
      rw [hinter] at hm; cases hm
    let ap := (List.range 6).map (fun j => a + j * d)
    have hap_s : StrictSorted ap := by
      have aux : ∀ a0 k : Nat, StrictSorted ((List.range k).map (fun j => a0 + j * d)) := by
        intro a0 k
        induction k generalizing a0 with
        | zero => trivial
        | succ k ih =>
          rw [List.range_succ_eq_map, List.map_cons, List.map_map]
          simp only [Function.comp_def, Nat.succ_eq_add_one]
          have hconv : (List.range k).map (fun j => a0 + (j + 1) * d) =
                       (List.range k).map (fun j => (a0 + d) + j * d) := by
            apply List.map_congr_left; intro j _; rw [Nat.add_mul, Nat.one_mul]; omega
          rw [hconv]
          cases k with
          | zero => trivial
          | succ k' =>
            have hih := ih (a0 + d)
            rw [List.range_succ_eq_map, List.map_cons] at hih ⊢
            refine ⟨?_, hih⟩
            rw [Nat.zero_mul, Nat.add_zero, Nat.add_zero]
            exact Nat.lt_add_of_pos_right hd
      exact aux a 6
    have hap_eq_union : ap = unionSorted [x0, x1, x2] S2 := by
      have hsub : ∀ z ∈ ap, z ∈ unionSorted [x0, x1, x2] S2 := by
        intro z hz; rcases List.mem_map.mp hz with ⟨j, hj, rfl⟩; exact hAP j (List.mem_range.mp hj)
      have hlen_ap : ap.length = 6 := by simp [ap]
      have hUI := union_inter_length (xs := [x0, x1, x2]) (ys := S2)
      rw [hinter] at hUI; simp only [List.length_nil, Nat.add_zero] at hUI
      have hlen_u : (unionSorted [x0, x1, x2] S2).length = 6 := by omega
      apply strictSorted_eq_of_mem_iff hap_s (unionSorted_strictSorted hS1 hS2)
      intro z
      refine ⟨hsub z, fun hzu => Classical.byContradiction fun hzap => ?_⟩
      have hsub_er : ∀ w ∈ ap, w ∈ (unionSorted [x0, x1, x2] S2).erase z := fun w hw =>
        (List.mem_erase_of_ne (fun h : w = z => hzap (h ▸ hw))).mpr (hsub w hw)
      have hle := nodup_length_le_of_subset (strictSorted_nodup hap_s) hsub_er
      have her := List.length_erase_of_mem hzu
      omega
    have hx0_ap : x0 ∈ ap := hap_eq_union ▸ mem_unionSorted.mpr (Or.inl (.head _))
    have hx1_ap : x1 ∈ ap := hap_eq_union ▸ mem_unionSorted.mpr (Or.inl (.tail _ (.head _)))
    have hx2_ap : x2 ∈ ap := hap_eq_union ▸ mem_unionSorted.mpr (Or.inl (.tail _ (.tail _ (.head _))))
    rcases List.mem_map.mp hx0_ap with ⟨i1, hi1, hx0_eq⟩
    rcases List.mem_map.mp hx1_ap with ⟨i2, hi2, hx1_eq⟩
    rcases List.mem_map.mp hx2_ap with ⟨i3, hi3, hx2_eq⟩
    rw [List.mem_range] at hi1 hi2 hi3
    have hi12 : i1 < i2 := Classical.byContradiction fun hge => by
      have : i2 * d ≤ i1 * d := Nat.mul_le_mul_right d (by omega); omega
    have hi23 : i2 < i3 := Classical.byContradiction fun hge => by
      have : i3 * d ≤ i2 * d := Nat.mul_le_mul_right d (by omega); omega
    have hdiff1 : x1 - x0 = (i2 - i1) * d := by
      have : i1 * d ≤ i2 * d := Nat.mul_le_mul_right d (Nat.le_of_lt hi12)
      rw [Nat.sub_mul]; omega
    have hdiff2 : x2 - x1 = (i3 - i2) * d := by
      have : i2 * d ≤ i3 * d := Nat.mul_le_mul_right d (Nat.le_of_lt hi23)
      rw [Nat.sub_mul]; omega
    have hrat : (x1 - x0) * (i3 - i2) = (x2 - x1) * (i2 - i1) := by
      rw [hdiff1, hdiff2]; ac_rfl
    have hmod0 : (x1 - x0) % (i2 - i1) = 0 := by rw [hdiff1, Nat.mul_mod_right]
    have hdiv : (x1 - x0) / (i2 - i1) = d := by rw [hdiff1, Nat.mul_div_right _ (by omega)]
    have hle_x0 : i1 * d ≤ x0 := by omega
    have ha_eq : x0 - i1 * d = a := by omega
    have hS2_eq : ap.filter (fun z => ![x0, x1, x2].contains z) = S2 := by
      apply strictSorted_eq_of_mem_iff (strictSorted_filter _ hap_s) hS2
      intro z
      simp only [List.mem_filter, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
      rw [hap_eq_union, mem_unionSorted]
      constructor
      · rintro ⟨hz1 | hz2, hnot1⟩
        · exact False.elim (hnot1 hz1)
        · exact hz2
      · intro hz2; exact ⟨Or.inr hz2, fun hz1 => hdisj z hz1 hz2⟩
    have hmem_t6 : (i1, i2, i3) ∈ triples6 := by
      have hall : ∀ a b c : Fin 6, a.val < b.val → b.val < c.val → (a.val, b.val, c.val) ∈ triples6 := by
        decide
      exact hall ⟨i1, hi1⟩ ⟨i2, hi2⟩ ⟨i3, hi3⟩ hi12 hi23
    unfold h6Complements
    rw [List.mem_flatMap]
    refine ⟨(i1, i2, i3), hmem_t6, ?_⟩
    unfold h6Item
    have hc1 : (((x1 - x0) * (i3 - i2) == (x2 - x1) * (i2 - i1)) && ((x1 - x0) % (i2 - i1) == 0)) = true := by
      simp [hrat, hmod0]
    have hc2 : (0 < d && decide (i1 * d ≤ x0)) = true := by simp [hd, hle_x0]
    simp only [hc1, ↓reduceIte, hdiv, hc2, ha_eq, List.mem_singleton]
    exact hS2_eq.symm
  | [] => simp at hl1
  | [_] => simp at hl1
  | [_, _] => simp at hl1
  | _ :: _ :: _ :: _ :: _ => simp at hl1

/-- **SHARP `L_3^+(H_6(N)) ≥ (1 / 3) * N` THEOREM (All `N : Nat`):**
    Using the exact 6-AP triple-pinning multiplicity ceiling `≤ 6 < 8 = 2^3` at `(a, b) = (1, 2)`
    (scale `D = 3^6 = 729`), Order-3 Lasserre on 6-APs stays strictly above `N / 3` for ALL `N`! -/
theorem lasserre3_H6_one_third_all_N (N : Nat) :
    let μ := muTrunc 3 6 1 2
    FeasibleLtPos N 3 6 729 μ ∧
    3 * sumObjLt N μ = (N : Int) * 729 := by
  intro μ
  have hk2 : 2 ≤ 6 := by decide
  have ht : 2 ≤ 3 := by decide
  have hnorm : μ [] = 729 := by
    dsimp only [μ, muTrunc, muBern]
    have hno : hasKAPBool 6 [] = false := by decide
    simp [hno]
  have hnn : ∀ S : List Nat, 0 ≤ μ S := by
    intro S; dsimp only [μ, muTrunc, muBern]
    split
    · decide
    · exact Int.mul_nonneg (int_pow_nonneg (by decide) _) (int_pow_nonneg (by decide) _)
  have hobj : 3 * sumObjLt N μ = (N : Int) * 729 := by
    unfold sumObjLt
    have heach : ∀ i ∈ List.range N, μ [i] = 243 := by
      intro i _; dsimp only [μ, muTrunc, muBern]
      have hno : hasKAPBool 6 [i] = false := by
        cases hb : hasKAPBool 6 [i]
        · rfl
        · exfalso; rcases (hasKAPBool_eq_true_iff hk2 [i]).mp hb with ⟨a0, d, hd, hAP⟩
          have h0 := hAP 0 (by omega); have h1 := hAP 1 (by omega); simp at h0 h1; omega
      simp [hno]
    rw [sumList_congr heach, sumList_const, List.length_range]
    omega
  have hpsd : ∀ v : List Nat → Int, 0 ≤ quadLt N 3 μ v := by
    intro v
    rw [quad_trunc_eq_walsh_minus_err]
    let F := walshF N 3 1 2 v
    have herr_lb :
        -(sumList (rowsOf N 3) (fun S1 => sumList (rowsOf N 3) (fun S2 =>
            ((walshErr 6 1 2 S1 S2).natAbs : Int) * (F S1 * F S1 + F S2 * F S2)))) ≤
        -(2 * sumList (rowsOf N 3) (fun S1 => sumList (rowsOf N 3) (fun S2 =>
            F S1 * F S2 * walshErr 6 1 2 S1 S2))) := by
      have hpull :
          -(2 * sumList (rowsOf N 3) (fun S1 => sumList (rowsOf N 3) (fun S2 =>
            F S1 * F S2 * walshErr 6 1 2 S1 S2))) =
          sumList (rowsOf N 3) (fun S1 => sumList (rowsOf N 3) (fun S2 =>
            2 * (F S1 * F S2 * (-walshErr 6 1 2 S1 S2)))) := by
        have h1 := sumList_mul_left (rowsOf N 3) (-2) (fun S1 => sumList (rowsOf N 3) (fun S2 =>
          F S1 * F S2 * walshErr 6 1 2 S1 S2))
        have hneg : (-2 : Int) * sumList (rowsOf N 3) (fun S1 => sumList (rowsOf N 3) (fun S2 =>
          F S1 * F S2 * walshErr 6 1 2 S1 S2)) =
          -(2 * sumList (rowsOf N 3) (fun S1 => sumList (rowsOf N 3) (fun S2 =>
          F S1 * F S2 * walshErr 6 1 2 S1 S2))) := Int.neg_mul 2 _
        rw [← hneg, ← h1]
        apply sumList_congr; intro S1 _
        rw [← sumList_mul_left]
        apply sumList_congr; intro S2 _
        rw [Int.mul_neg, Int.mul_neg]
        exact Int.neg_mul 2 _
      have hneg_l :
          -(sumList (rowsOf N 3) (fun S1 => sumList (rowsOf N 3) (fun S2 =>
            ((walshErr 6 1 2 S1 S2).natAbs : Int) * (F S1 * F S1 + F S2 * F S2)))) =
          sumList (rowsOf N 3) (fun S1 => sumList (rowsOf N 3) (fun S2 =>
            -(((walshErr 6 1 2 S1 S2).natAbs : Int) * (F S1 * F S1 + F S2 * F S2)))) := by
        have h1 := sumList_mul_left (rowsOf N 3) (-1) (fun S1 => sumList (rowsOf N 3) (fun S2 =>
          ((walshErr 6 1 2 S1 S2).natAbs : Int) * (F S1 * F S1 + F S2 * F S2)))
        simp only [Int.neg_mul, Int.one_mul] at h1
        rw [← h1]
        apply sumList_congr; intro S1 _
        have h2 := sumList_mul_left (rowsOf N 3) (-1) (fun S2 =>
          ((walshErr 6 1 2 S1 S2).natAbs : Int) * (F S1 * F S1 + F S2 * F S2))
        simp only [Int.neg_mul, Int.one_mul] at h2
        exact h2.symm
      rw [hpull, hneg_l]
      apply sumList_le; intro S1 _
      apply sumList_le; intro S2 _
      have hcs := two_mul_ge_neg_abs_sq (-walshErr 6 1 2 S1 S2) (F S1) (F S2)
      rw [Int.natAbs_neg] at hcs
      exact hcs
    have hsym :
        sumList (rowsOf N 3) (fun S1 => sumList (rowsOf N 3) (fun S2 =>
          ((walshErr 6 1 2 S1 S2).natAbs : Int) * (F S1 * F S1 + F S2 * F S2))) =
        2 * sumList (rowsOf N 3) (fun S1 =>
          (F S1 * F S1) * sumList (rowsOf N 3) (fun S2 => ((walshErr 6 1 2 S1 S2).natAbs : Int))) := by
      have hsplit :
          sumList (rowsOf N 3) (fun S1 => sumList (rowsOf N 3) (fun S2 =>
            ((walshErr 6 1 2 S1 S2).natAbs : Int) * (F S1 * F S1 + F S2 * F S2))) =
          sumList (rowsOf N 3) (fun S1 => sumList (rowsOf N 3) (fun S2 =>
            ((walshErr 6 1 2 S1 S2).natAbs : Int) * (F S1 * F S1))) +
          sumList (rowsOf N 3) (fun S1 => sumList (rowsOf N 3) (fun S2 =>
            ((walshErr 6 1 2 S1 S2).natAbs : Int) * (F S2 * F S2))) := by
        rw [← sumList_add]
        apply sumList_congr; intro S1 _
        rw [← sumList_add]
        apply sumList_congr; intro S2 _; rw [Int.mul_add]
      rw [hsplit]
      have hsw :
          sumList (rowsOf N 3) (fun S1 => sumList (rowsOf N 3) (fun S2 =>
            ((walshErr 6 1 2 S1 S2).natAbs : Int) * (F S2 * F S2))) =
          sumList (rowsOf N 3) (fun S1 => sumList (rowsOf N 3) (fun S2 =>
            ((walshErr 6 1 2 S1 S2).natAbs : Int) * (F S1 * F S1))) := by
        rw [sumList_swap]
        apply sumList_congr; intro S1 _
        apply sumList_congr; intro S2 _
        rw [walshErr_symm 6 1 2 S2 S1]
      rw [hsw]
      have hf :
          sumList (rowsOf N 3) (fun S1 => sumList (rowsOf N 3) (fun S2 =>
            ((walshErr 6 1 2 S1 S2).natAbs : Int) * (F S1 * F S1))) =
          sumList (rowsOf N 3) (fun S1 =>
            (F S1 * F S1) * sumList (rowsOf N 3) (fun S2 => ((walshErr 6 1 2 S1 S2).natAbs : Int))) := by
        apply sumList_congr; intro S1 _
        rw [← sumList_mul_left]
        apply sumList_congr; intro S2 _; ac_rfl
      rw [hf]; omega
    have hrow : ∀ S1 ∈ rowsOf N 3,
        sumList (rowsOf N 3) (fun S2 => ((walshErr 6 1 2 S1 S2).natAbs : Int)) ≤
        ((1 : Int) * 2) ^ S1.length := by
      intro S1 hS1
      rcases mem_rowsOf_iff.mp hS1 with ⟨hS1s, _, hS1len⟩
      by_cases hlt : S1.length = 3
      · let cs := (h6Complements S1).filter (fun L => L.length == 3)
        have hcs_sorted : ∀ L ∈ cs, StrictSorted L ∧ L.length = 3 := by
          intro L hL
          simp only [cs, List.mem_filter, beq_iff_eq] at hL
          refine ⟨?_, hL.2⟩
          have hmem := hL.1
          unfold h6Complements at hmem
          match S1 with
          | [x0, x1, x2] =>
            rcases List.mem_flatMap.mp hmem with ⟨⟨i1, i2, i3⟩, _, hmem2⟩
            unfold h6Item at hmem2
            dsimp only at hmem2
            split at hmem2
            · split at hmem2
              · next _ hcond2 =>
                simp only [List.mem_singleton] at hmem2
                subst hmem2
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond2
                apply strictSorted_filter
                have hd : 0 < (x1 - x0) / (i2 - i1) := hcond2.1
                have aux : ∀ a0 k : Nat, StrictSorted ((List.range k).map (fun j => a0 + j * ((x1 - x0) / (i2 - i1)))) := by
                  intro a0 k
                  induction k generalizing a0 with
                  | zero => trivial
                  | succ k ih =>
                    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
                    simp only [Function.comp_def, Nat.succ_eq_add_one]
                    have hconv : (List.range k).map (fun j => a0 + (j + 1) * ((x1 - x0) / (i2 - i1))) =
                                 (List.range k).map (fun j => (a0 + (x1 - x0) / (i2 - i1)) + j * ((x1 - x0) / (i2 - i1))) := by
                      apply List.map_congr_left; intro j _; rw [Nat.add_mul, Nat.one_mul]; omega
                    rw [hconv]
                    cases k with
                    | zero => trivial
                    | succ k' =>
                      have hih := ih (a0 + (x1 - x0) / (i2 - i1))
                      rw [List.range_succ_eq_map, List.map_cons] at hih ⊢
                      refine ⟨?_, hih⟩
                      rw [Nat.zero_mul, Nat.add_zero, Nat.add_zero]
                      exact Nat.lt_add_of_pos_right hd
                exact aux _ 6
              · cases hmem2
            · cases hmem2
          | [] => cases hmem
          | [_] => cases hmem
          | [_, _] => cases hmem
          | _ :: _ :: _ :: _ :: _ => cases hmem
        have hcov := sumList_nonneg_le_cover (rowsOf_nodup N 3) (cs := cs)
          (fun S2 => ((walshErr 6 1 2 S1 S2).natAbs : Int))
          (fun _ => Int.natCast_nonneg _)
          (fun S2 hS2 hnz => by
            rcases mem_rowsOf_iff.mp hS2 with ⟨hS2s, _, hS2len⟩
            have heq := walshErr_H2t_eq (t := 3) ht 1 2 hS1s hS2s hS1len hS2len
            rw [heq] at hnz
            by_cases hc : S1.length = 3 ∧ S2.length = 3 ∧ interSorted S1 S2 = [] ∧ hasKAPBool 6 (unionSorted S1 S2) = true
            · simp only [cs, List.mem_filter, beq_iff_eq]
              exact ⟨mem_h6Complements hS1s hS2s hc.1 hc.2.1 hc.2.2.1 ((hasKAPBool_eq_true_iff hk2 _).mp hc.2.2.2), hc.2.1⟩
            · simp only [hc, ↓reduceIte, Int.natAbs_zero, Int.ofNat_zero] at hnz
              exact False.elim (hnz rfl))
        have hle_each : sumList cs (fun S2 => ((walshErr 6 1 2 S1 S2).natAbs : Int)) ≤ (cs.length : Int) := by
          have h1 : (cs.length : Int) = sumList cs (fun _ => (1 : Int)) := by
            rw [sumList_const, Int.mul_one]
          rw [h1]
          apply sumList_le; intro S2 hS2
          have ⟨hS2s, hS2len⟩ := hcs_sorted S2 hS2
          rw [walshErr_H2t_eq (t := 3) ht 1 2 hS1s hS2s hS1len (by omega)]
          split <;> decide
        have hcs_len : cs.length ≤ 6 :=
          Nat.le_trans (List.length_filter_le _ _) (h6Complements_length_le_6 S1 hS1s)
        rw [hlt]; omega
      · have hz : sumList (rowsOf N 3) (fun S2 => ((walshErr 6 1 2 S1 S2).natAbs : Int)) = 0 := by
          apply sumList_eq_zero; intro S2 hS2
          rcases mem_rowsOf_iff.mp hS2 with ⟨hS2s, _, hS2len⟩
          rw [walshErr_H2t_eq (t := 3) ht 1 2 hS1s hS2s hS1len hS2len]
          simp only [hlt, false_and, ↓reduceIte, Int.natAbs_zero, Int.ofNat_zero]
        rw [hz]; exact int_pow_nonneg (by decide) _
    have hdiag_ge :
        sumList (rowsOf N 3) (fun S1 =>
          (F S1 * F S1) * sumList (rowsOf N 3) (fun S2 => ((walshErr 6 1 2 S1 S2).natAbs : Int))) ≤
        sumList (rowsOf N 3) (fun S => ((1 : Int) * 2) ^ S.length * (F S * F S)) := by
      apply sumList_le; intro S1 hS1
      have h1 := Int.mul_le_mul_of_nonneg_left (hrow S1 hS1) (sq_nonneg_int (F S1))
      calc (F S1 * F S1) * sumList (rowsOf N 3) (fun S2 => ((walshErr 6 1 2 S1 S2).natAbs : Int))
        _ ≤ (F S1 * F S1) * ((1 : Int) * 2) ^ S1.length := h1
        _ = ((1 : Int) * 2) ^ S1.length * (F S1 * F S1) := Int.mul_comm _ _
    rw [hsym] at herr_lb
    have hfin2 : 0 ≤ 2 * (sumList (rowsOf N 3) (fun S => ((1 : Int) * 2) ^ S.length * (F S * F S)) -
        sumList (rowsOf N 3) (fun S1 => sumList (rowsOf N 3) (fun S2 =>
          F S1 * F S2 * walshErr 6 1 2 S1 S2))) := by
      rw [Int.mul_sub]; omega
    dsimp only [F] at hfin2
    omega
  exact ⟨⟨⟨by decide, hnorm, fun S hkap => by
      dsimp only [μ, muTrunc]; simp [(hasKAPBool_eq_true_iff hk2 S).mpr hkap], hpsd⟩, hnn⟩, hobj⟩

/-- **Corollary (`L_3^+(H_5(N)) ≥ c * N`, All `N : Nat`):**
    Order-3 Lasserre (degree-6 Sum-of-Squares) on 5-APs is unconditionally linear `Ω(N)` for all `N`. -/
theorem lasserre3_H5_linear_all_N (N : Nat) :
    let M := M_of 3 5
    let D : Int := (1 + (M : Int) * M) ^ 6
    ∃ μ : List Nat → Int,
      FeasibleLtPos N 3 5 D μ ∧
      ((M * M + 1 : Nat) : Int) * sumObjLt N μ = (N : Int) * D :=
  ⟨muTrunc 3 5 1 ((M_of 3 5 : Int) * M_of 3 5),
   lasserre_all_order_linear_blindness 3 5 N (by decide) (by decide)⟩

end LasserreAllOrderBarrier
