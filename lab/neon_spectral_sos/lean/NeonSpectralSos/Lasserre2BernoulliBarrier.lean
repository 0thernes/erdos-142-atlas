/-!
# All-`N` Biased-Fourier Order-2 Lasserre Barrier on `H_3(N)`: `L_2(H_3(N)) = Ω(N^{2/3})`

Pure zero-Mathlib Lean 4.35.0 proof (standard axioms `[propext, Classical.choice, Quot.sound]`,
with `integral_L2Interval_feasible` strictly `[propext, Quot.sound]`, zero `sorry`, zero custom axioms) of an
unconditional all-`N` polynomial lower bound for the Order-2 Lasserre / Sum-of-Squares
SDP relaxation of 3-AP-free subsets on the integer interval `[0, N)`.

## Main Results
1. `integral_L2Interval_feasible`: every 3-AP-free subset `A ⊆ [0, N)` defines a feasible
   Order-2 Lasserre moment functional with `D = 1` and objective `|A|` (statement fidelity:
   `L_2(H_3(N)) ≥ r_3(N)`).
2. `lasserre2_bernoulli_feasible`: for ALL `N ≥ 1` and ALL `a, b : Nat` with `0 < a`,
   `2 * a ≤ b`, and `3 * N * a^3 + 6 * a * (b - a) * (b + a) ≤ (b - a)^3`, the truncated
   Bernoulli(`a/b`) moment functional `muBern a b` is Order-2 Lasserre feasible on `[0, N)`
   with denominator `b^4` and objective `N * a * b^3` (normalized value `(a / b) * N`).
3. `lasserre2_interval_cubic_barrier`: for ALL `N ≥ 1000`, there exist `D > 0` and `μ`
   satisfying `FeasibleL2Interval N D μ` and
     `8 * (sumObjInterval N μ)^3 ≥ N^2 * D^3`
   (i.e. `L_2(H_3(N)) ≥ (1/2) * N^{2/3}`, beating the random-alteration bound `Θ(N^{1/2})`
   by a polynomial factor `N^{1/6}` and attacking the open SDP half of Erdős #142 `Q7`).
4. `lasserre2_interval_asymptotic_const`: for every integer `c ≥ 4`, there exists `N₀`
   such that for all `N ≥ N₀`, `c * (sumObjInterval N μ)^3 ≥ N^2 * D^3` (approaching
   `3^{-1/3} * N^{2/3} ≈ 0.69336 * N^{2/3}`).

## Proof Mechanism (Biased-Fourier Cancellation Identity)
In the integer-scaled biased-Fourier basis `{1, b x_i - a, (b x_i - a)(b x_j - a)}`:
- The unconstrained i.i.d. Bernoulli(`a/b`) moment matrix is strictly diagonal with
  entries `b^4`, `a b^4 (b - a)`, `a^2 b^4 (b - a)^2`.
- Subtracting 3-AP moments vanishes identically on all degree `≤ 2` entries AND
  cancels identically (`1 - 1 = 0`) on all `Θ(N^3)` disjoint single-3-AP quadruples!
- The only surviving error entries are:
  (i) degree `(1, 2)` 3-AP pairs (`deg_1 ≤ N`, `deg_2 ≤ 3`),
  (ii) overlapping degree `(2, 2)` 3-AP pairs (`deg ≤ 6`, independent of `N`), and
  (iii) disjoint double-3-AP quadruples (exact affine shapes `1:1:1`, `1:1:2`, `2:1:1`,
        `deg ≤ 18`, independent of `N`).
Weighted integer AM-GM closes PSD-ness for all `N ≥ 1` with zero fractions and zero axioms.
-/

namespace NeonSpectralSos

/-! ### 1. Basic Sum Helpers & 3-AP / Set-Cardinality Definitions on `[0, N)` -/

def bSum (L : List Int) : Int :=
  match L with
  | [] => 0
  | x :: xs => x + bSum xs

theorem bSum_nil : bSum [] = 0 := rfl
theorem bSum_cons (x : Int) (xs : List Int) : bSum (x :: xs) = x + bSum xs := rfl

theorem bSum_append (L₁ L₂ : List Int) : bSum (L₁ ++ L₂) = bSum L₁ + bSum L₂ := by
  induction L₁ with
  | nil => simp [bSum]
  | cons x xs ih => simp [bSum, ih]; omega

theorem bSum_map_add {α : Type} (L : List α) (f g : α → Int) :
    bSum (L.map (fun x => f x + g x)) = bSum (L.map f) + bSum (L.map g) := by
  induction L with
  | nil => simp [bSum]
  | cons x xs ih => simp [bSum, ih]; omega

theorem bSum_map_sub {α : Type} (L : List α) (f g : α → Int) :
    bSum (L.map (fun x => f x - g x)) = bSum (L.map f) - bSum (L.map g) := by
  induction L with
  | nil => simp [bSum]
  | cons x xs ih => simp [bSum, ih]; omega

theorem bSum_map_mul_left {α : Type} (L : List α) (c : Int) (f : α → Int) :
    bSum (L.map (fun x => c * f x)) = c * bSum (L.map f) := by
  induction L with
  | nil => simp [bSum]
  | cons x xs ih => simp [bSum, ih, Int.mul_add]

theorem bSum_map_mul_right {α : Type} (L : List α) (f : α → Int) (c : Int) :
    bSum (L.map (fun x => f x * c)) = bSum (L.map f) * c := by
  induction L with
  | nil => simp [bSum]
  | cons x xs ih => simp [bSum, ih, Int.add_mul]

theorem bSum_map_congr {α : Type} (L : List α) (f g : α → Int)
    (h : ∀ x ∈ L, f x = g x) : bSum (L.map f) = bSum (L.map g) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, bSum]
    rw [h x (List.Mem.head xs), ih (fun y hy => h y (List.Mem.tail x hy))]

theorem bSum_map_le {α : Type} (L : List α) (f g : α → Int)
    (h : ∀ x ∈ L, f x ≤ g x) : bSum (L.map f) ≤ bSum (L.map g) := by
  induction L with
  | nil => simp [bSum]
  | cons x xs ih =>
    simp only [List.map_cons, bSum]
    have h1 := h x (List.Mem.head xs)
    have h2 := ih (fun y hy => h y (List.Mem.tail x hy))
    omega

theorem bSum_map_nonneg {α : Type} (L : List α) (f : α → Int)
    (h : ∀ x ∈ L, 0 ≤ f x) : 0 ≤ bSum (L.map f) := by
  induction L with
  | nil => simp [bSum]
  | cons x xs ih =>
    simp only [List.map_cons, bSum]
    have h1 := h x (List.Mem.head xs)
    have h2 := ih (fun y hy => h y (List.Mem.tail x hy))
    omega

theorem bSum_map_const {α : Type} (L : List α) (c : Int) :
    bSum (L.map (fun _ => c)) = (L.length : Int) * c := by
  induction L with
  | nil => simp [bSum]
  | cons x xs ih =>
    simp only [List.map_cons, bSum, List.length_cons, ih]
    push_cast
    rw [Int.add_mul, Int.one_mul]
    omega

theorem bSum_swap {α β : Type} (L₁ : List α) (L₂ : List β) (f : α → β → Int) :
    bSum (L₁.map (fun x => bSum (L₂.map (fun y => f x y)))) =
    bSum (L₂.map (fun y => bSum (L₁.map (fun x => f x y)))) := by
  induction L₁ with
  | nil =>
    simp only [List.map_nil, bSum]
    have h0 : bSum (L₂.map (fun _ => (0 : Int))) = 0 := by
      rw [bSum_map_const, Int.mul_zero]
    exact h0.symm
  | cons x xs ih =>
    simp only [List.map_cons, bSum]
    rw [ih, ← bSum_map_add]

theorem bSum_filter_add {α : Type} (L : List α) (p : α → Bool) (f : α → Int) :
    bSum (L.map (fun x => if p x then f x else 0)) = bSum ((L.filter p).map f) := by
  induction L with
  | nil => simp [bSum]
  | cons x xs ih =>
    simp only [List.map_cons, List.filter_cons]
    cases hp : p x with
    | false => simp [bSum, ih]
    | true => simp [bSum, ih]

theorem bSum_const_le_of_sublist_nodup {α : Type} [DecidableEq α]
    (L C : List α) (hnd : L.Nodup) (hsub : ∀ x ∈ L, x ∈ C) :
    L.length ≤ C.length := by
  induction L generalizing C with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have hxC : x ∈ C := hsub x (List.Mem.head xs)
    have hlen_erase : (C.erase x).length + 1 = C.length := by
      rw [List.length_erase_of_mem hxC]
      have hpos : 0 < C.length := List.length_pos_of_mem hxC
      omega
    have hsub' : ∀ y ∈ xs, y ∈ C.erase x := by
      intro y hy
      have hne : y ≠ x := fun heq => hnd.1 (heq ▸ hy)
      exact List.mem_erase_of_ne hne |>.mpr (hsub y (List.Mem.tail x hy))
    have hle := ih (C.erase x) hnd.2 hsub'
    simp only [List.length_cons]
    omega

theorem bSum_map_zero_of_all {α : Type} (L : List α) (f : α → Int)
    (h : ∀ x ∈ L, f x = 0) : bSum (L.map f) = 0 := by
  rw [bSum_map_congr L f (fun _ => 0) h, bSum_map_const, Int.mul_zero]

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have h2 := Int.mul_nonneg hn hn
    rw [Int.neg_mul_neg] at h2
    exact h2

private theorem nodup_map_on {α β : Type} {f : α → β} {L : List α}
    (hinj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) (hnd : L.Nodup) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih (fun x hx y hy hxy => hinj x (List.Mem.tail a hx) y (List.Mem.tail a hy) hxy) hnd.2⟩
    intro ⟨b, hb, hfb⟩
    have hba : b = a := hinj b (List.Mem.tail a hb) a (List.Mem.head as) hfb
    exact hnd.1 (hba ▸ hb)

private theorem bne_nat_comm (x y : Nat) : (x != y) = (y != x) := by
  by_cases h : x = y
  · subst h; rfl
  · have h1 : (x == y) = false := beq_false_of_ne h
    have h2 : (y == x) = false := beq_false_of_ne (Ne.symm h)
    simp [bne, h1, h2]

/-! ### 2. 3-AP Predicates, Set Cardinality, and `FeasibleL2Interval` -/

/-- Symmetric 3-AP predicate on three natural numbers. -/
def Is3APTriple (x y z : Nat) : Prop :=
  x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ (x + z = 2 * y ∨ x + y = 2 * z ∨ y + z = 2 * x)

def is3APTripleBool (x y z : Nat) : Bool :=
  (x != y) && (y != z) && (x != z) &&
  ((x + z == 2 * y) || (x + y == 2 * z) || (y + z == 2 * x))

theorem is3APTripleBool_eq_true_iff (x y z : Nat) :
    is3APTripleBool x y z = true ↔ Is3APTriple x y z := by
  unfold is3APTripleBool Is3APTriple
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
  constructor
  · intro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨h1, h2, h3, by rcases h4 with (h | h) | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)⟩
  · intro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨⟨h1, h2⟩, h3⟩, by rcases h4 with h | h | h; exact Or.inl (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr h⟩

def Has3AP (U : List Nat) : Prop :=
  ∃ x y z, x ∈ U ∧ y ∈ U ∧ z ∈ U ∧ Is3APTriple x y z

def has3APBool (U : List Nat) : Bool :=
  U.any (fun x => U.any (fun y => U.any (fun z => is3APTripleBool x y z)))

theorem has3APBool_eq_true_iff (U : List Nat) :
    has3APBool U = true ↔ Has3AP U := by
  unfold has3APBool Has3AP
  simp only [List.any_eq_true, is3APTripleBool_eq_true_iff]
  constructor
  · intro ⟨x, hx, y, hy, z, hz, hap⟩; exact ⟨x, y, z, hx, hy, hz, hap⟩
  · intro ⟨x, y, z, hx, hy, hz, hap⟩; exact ⟨x, hx, y, hy, z, hz, hap⟩

theorem has3AP_iff_of_mem_iff {U V : List Nat} (h : ∀ x, x ∈ U ↔ x ∈ V) :
    Has3AP U ↔ Has3AP V := by
  unfold Has3AP
  constructor
  · intro ⟨x, y, z, hx, hy, hz, hap⟩; exact ⟨x, y, z, (h x).1 hx, (h y).1 hy, (h z).1 hz, hap⟩
  · intro ⟨x, y, z, hx, hy, hz, hap⟩; exact ⟨x, y, z, (h x).2 hx, (h y).2 hy, (h z).2 hz, hap⟩

theorem has3APBool_eq_of_mem_iff {U V : List Nat} (h : ∀ x, x ∈ U ↔ x ∈ V) :
    has3APBool U = has3APBool V := by
  cases hU : has3APBool U <;> cases hV : has3APBool V
  · rfl
  · exfalso
    have := (has3AP_iff_of_mem_iff h).mpr ((has3APBool_eq_true_iff V).mp hV)
    have := (has3APBool_eq_true_iff U).mpr this
    rw [hU] at this; exact Bool.noConfusion this
  · exfalso
    have := (has3AP_iff_of_mem_iff h).mp ((has3APBool_eq_true_iff U).mp hU)
    have := (has3APBool_eq_true_iff V).mpr this
    rw [hV] at this; exact Bool.noConfusion this
  · rfl

/-- Deduplicate a list of `Nat` preserving membership. -/
def dedupNat : List Nat → List Nat
  | [] => []
  | x :: xs =>
    let rest := dedupNat xs
    if x ∈ rest then rest else x :: rest

theorem mem_dedupNat (U : List Nat) (x : Nat) : x ∈ dedupNat U ↔ x ∈ U := by
  induction U with
  | nil => simp [dedupNat]
  | cons y ys ih =>
    simp only [dedupNat]
    split
    · rename_i hy
      rw [ih]
      constructor
      · intro hx; exact List.Mem.tail y hx
      · intro hx
        cases hx with
        | head => exact (ih).mp hy
        | tail _ h => exact h
    · simp only [List.mem_cons, ih]

theorem nodup_dedupNat (U : List Nat) : (dedupNat U).Nodup := by
  induction U with
  | nil => simp [dedupNat]
  | cons y ys ih =>
    simp only [dedupNat]
    split
    · exact ih
    · rename_i hny
      exact List.nodup_cons.mpr ⟨hny, ih⟩

def setCard (U : List Nat) : Nat := (dedupNat U).length

theorem setCard_eq_of_mem_iff {U V : List Nat} (h : ∀ x, x ∈ U ↔ x ∈ V) :
    setCard U = setCard V := by
  unfold setCard
  have h1 : (dedupNat U).length ≤ (dedupNat V).length :=
    bSum_const_le_of_sublist_nodup (dedupNat U) (dedupNat V) (nodup_dedupNat U)
      (fun x hx => (mem_dedupNat V x).mpr ((h x).mp ((mem_dedupNat U x).mp hx)))
  have h2 : (dedupNat V).length ≤ (dedupNat U).length :=
    bSum_const_le_of_sublist_nodup (dedupNat V) (dedupNat U) (nodup_dedupNat V)
      (fun x hx => (mem_dedupNat U x).mpr ((h x).mpr ((mem_dedupNat V x).mp hx)))
  omega

/-- All ordered pairs `(i, j)` with `i < j < N`. -/
def pairsNat (N : Nat) : List (Nat × Nat) :=
  (List.range N).flatMap (fun i =>
    ((List.range N).filter (fun j => decide (i < j))).map (fun j => (i, j)))

theorem mem_pairsNat {N i j : Nat} : (i, j) ∈ pairsNat N ↔ i < j ∧ j < N := by
  unfold pairsNat
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · intro ⟨i', hi', j', ⟨hj', hij'⟩, heq⟩
    injection heq with h1 h2
    subst h1; subst h2; exact ⟨hij', hj'⟩
  · intro ⟨hij, hj⟩
    exact ⟨i, by omega, j, ⟨hj, hij⟩, rfl⟩

theorem nodup_pairsNat (N : Nat) : (pairsNat N).Nodup := by
  unfold pairsNat
  have hgen : ∀ L : List Nat, L.Nodup →
      (L.flatMap (fun i => ((List.range N).filter (fun j => decide (i < j))).map (fun j => (i, j)))).Nodup := by
    intro L hnd
    induction L with
    | nil => simp
    | cons i is ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.flatMap_cons]
      rw [List.nodup_append]
      refine ⟨?_, ih hnd.2, ?_⟩
      · exact nodup_map_on (fun a _ b _ h => by injection h) (List.nodup_range.filter _)
      · intro p hp q hq heq
        subst heq
        simp only [List.mem_map, List.mem_filter] at hp
        rcases hp with ⟨j1, _, rfl⟩
        simp only [List.mem_flatMap, List.mem_map, List.mem_filter] at hq
        rcases hq with ⟨i', hi', j2, _, heq2⟩
        injection heq2 with hfst _
        exact hnd.1 (hfst ▸ hi')
  exact hgen (List.range N) List.nodup_range

/-- Canonical Order-2 basis `B_N` of subsets of `[0, N)` of size `≤ 2`. -/
def basisL2 (N : Nat) : List (List Nat) :=
  [] :: (List.range N).map (fun i => [i]) ++ (pairsNat N).map (fun p => [p.1, p.2])

/-- Order-2 Lasserre SDP feasibility on `H_3(N)` with denominator `D > 0`. -/
structure FeasibleL2Interval (N D : Nat) (μ : List Nat → Int) : Prop where
  hD : 0 < D
  hnorm : μ [] = (D : Int)
  hset : ∀ U V, (∀ x, x ∈ U ↔ x ∈ V) → μ U = μ V
  hap : ∀ U, Has3AP U → μ U = 0
  hpsd : ∀ f : List Nat → Int,
    0 ≤ bSum ((basisL2 N).map (fun S => bSum ((basisL2 N).map (fun T => f S * f T * μ (S ++ T)))))

/-- Total objective `∑_{i < N} μ({i})` (equals `D * L_2` objective). -/
def sumObjInterval (N : Nat) (μ : List Nat → Int) : Int :=
  bSum ((List.range N).map (fun i => μ [i]))

/-- Statement fidelity: every 3-AP-free subset `A ⊆ [0, N)` induces an integral feasible
    Order-2 Lasserre point with `D = 1` and objective equal to `|A|`. -/
def Interval3APFree (N : Nat) (A : Nat → Bool) : Prop :=
  ∀ x y z, x < N → y < N → z < N → A x = true → A y = true → A z = true → ¬ Is3APTriple x y z

def muIntegral (N : Nat) (A : Nat → Bool) (U : List Nat) : Int :=
  if U.all (fun x => decide (x < N) && A x) then 1 else 0

theorem integral_L2Interval_feasible {N : Nat} {A : Nat → Bool}
    (hfree : Interval3APFree N A) :
    FeasibleL2Interval N 1 (muIntegral N A) := by
  refine ⟨by omega, rfl, ?_, ?_, ?_⟩
  · intro U V h
    unfold muIntegral
    have hall : U.all (fun x => decide (x < N) && A x) = V.all (fun x => decide (x < N) && A x) := by
      cases hU : U.all (fun x => decide (x < N) && A x) <;>
      cases hV : V.all (fun x => decide (x < N) && A x)
      · rfl
      · exfalso
        have hV' := List.all_eq_true.mp hV
        have hU' : U.all (fun x => decide (x < N) && A x) = true :=
          List.all_eq_true.mpr (fun x hx => hV' x ((h x).mp hx))
        rw [hU] at hU'; exact Bool.noConfusion hU'
      · exfalso
        have hU' := List.all_eq_true.mp hU
        have hV' : V.all (fun x => decide (x < N) && A x) = true :=
          List.all_eq_true.mpr (fun x hx => hU' x ((h x).mpr hx))
        rw [hV] at hV'; exact Bool.noConfusion hV'
      · rfl
    rw [hall]
  · intro U ⟨x, y, z, hx, hy, hz, hap⟩
    unfold muIntegral
    cases hall : U.all (fun u => decide (u < N) && A u)
    · rfl
    · exfalso
      have h' := List.all_eq_true.mp hall
      have hx' := h' x hx; simp only [Bool.and_eq_true, decide_eq_true_eq] at hx'
      have hy' := h' y hy; simp only [Bool.and_eq_true, decide_eq_true_eq] at hy'
      have hz' := h' z hz; simp only [Bool.and_eq_true, decide_eq_true_eq] at hz'
      exact hfree x y z hx'.1 hy'.1 hz'.1 hx'.2 hy'.2 hz'.2 hap
  · intro f
    have hmul : ∀ S T : List Nat,
        muIntegral N A (S ++ T) = muIntegral N A S * muIntegral N A T := by
      intro S T
      unfold muIntegral
      rw [List.all_append]
      cases S.all (fun x => decide (x < N) && A x) <;>
      cases T.all (fun x => decide (x < N) && A x) <;> rfl
    have hrew :
        bSum ((basisL2 N).map (fun S => bSum ((basisL2 N).map (fun T => f S * f T * muIntegral N A (S ++ T))))) =
        (bSum ((basisL2 N).map (fun S => f S * muIntegral N A S))) *
        (bSum ((basisL2 N).map (fun T => f T * muIntegral N A T))) := by
      have h1 : ∀ S ∈ basisL2 N,
          bSum ((basisL2 N).map (fun T => f S * f T * muIntegral N A (S ++ T))) =
          (f S * muIntegral N A S) * bSum ((basisL2 N).map (fun T => f T * muIntegral N A T)) := by
        intro S _
        rw [← bSum_map_mul_left]
        refine bSum_map_congr _ _ _ (fun T _ => ?_)
        rw [hmul S T]; ac_rfl
      rw [bSum_map_congr _ _ _ h1, bSum_map_mul_right]
    rw [hrew]
    exact int_sq_nonneg _

theorem sumObjInterval_integral (N : Nat) (A : Nat → Bool) :
    sumObjInterval N (muIntegral N A) =
      (((List.range N).filter (fun i => A i)).length : Int) := by
  unfold sumObjInterval
  have h1 : ∀ i ∈ List.range N, muIntegral N A [i] = if A i then 1 else 0 := by
    intro i hi
    have hlt : i < N := List.mem_range.mp hi
    unfold muIntegral
    simp [hlt]
  rw [bSum_map_congr _ _ _ h1, bSum_filter_add, bSum_map_const, Int.mul_one]

/-! ### 3. Truncated Bernoulli Moment Functional `muBern a b` -/

def pBern (a b : Nat) (U : List Nat) : Int :=
  let k := setCard U
  if k > 4 then 0
  else ((a ^ k * b ^ (4 - k) : Nat) : Int)

def delta3AP (a b : Nat) (U : List Nat) : Int :=
  let k := setCard U
  if has3APBool U && decide (k ≤ 4) then ((a ^ k * b ^ (4 - k) : Nat) : Int)
  else 0

def muBern (a b : Nat) (U : List Nat) : Int :=
  let k := setCard U
  if has3APBool U || decide (k > 4) then 0
  else ((a ^ k * b ^ (4 - k) : Nat) : Int)

theorem muBern_eq_sub (a b : Nat) (U : List Nat) :
    muBern a b U = pBern a b U - delta3AP a b U := by
  unfold muBern pBern delta3AP
  by_cases hk : setCard U > 4
  · have hle : ¬ (setCard U ≤ 4) := by omega
    simp [hk, hle]
  · have hle : setCard U ≤ 4 := by omega
    cases has3APBool U <;> simp [hk, hle]

theorem muBern_nil (a b : Nat) : muBern a b [] = ((b ^ 4 : Nat) : Int) := by
  unfold muBern setCard dedupNat has3APBool
  simp

theorem muBern_singleton (a b i : Nat) : muBern a b [i] = ((a * b ^ 3 : Nat) : Int) := by
  unfold muBern setCard has3APBool is3APTripleBool
  simp [dedupNat]

theorem muBern_set_invariant (a b : Nat) {U V : List Nat} (h : ∀ x, x ∈ U ↔ x ∈ V) :
    muBern a b U = muBern a b V := by
  unfold muBern
  rw [setCard_eq_of_mem_iff h, has3APBool_eq_of_mem_iff h]

theorem muBern_hap (a b : Nat) {U : List Nat} (h : Has3AP U) : muBern a b U = 0 := by
  unfold muBern
  rw [(has3APBool_eq_true_iff U).mpr h]
  simp

theorem sumObjInterval_muBern (N a b : Nat) :
    sumObjInterval N (muBern a b) = (N : Int) * ((a * b ^ 3 : Nat) : Int) := by
  unfold sumObjInterval
  rw [bSum_map_congr _ _ _ (fun i _ => muBern_singleton a b i), bSum_map_const, List.length_range]

/-! ### 4. Integer-Scaled Biased-Fourier Change of Basis Identity -/

/-- Expand `ψ_S(x) = ∏_{u ∈ S} (b x_u - a)` as signed monomials for `S` of size `≤ 2`. -/
def psiExpand (a b : Int) : List Nat → List (List Nat × Int)
  | [] => [([], 1)]
  | [i] => [([i], b), ([], -a)]
  | [i, j] => [([i, j], b * b), ([i], -(a * b)), ([j], -(a * b)), ([], a * a)]
  | _ => []

/-- Expand `b^2 x_S` in the `ψ` basis (`b^2 = b^2 ψ_∅`, `b^2 x_i = b ψ_i + ab ψ_∅`,
    `b^2 x_i x_j = ψ_{i,j} + a ψ_i + a ψ_j + a^2 ψ_∅`). -/
def xToPsi (a b : Int) : List Nat → List (List Nat × Int)
  | [] => [([], b * b)]
  | [i] => [([i], b), ([], a * b)]
  | [i, j] => [([i, j], 1), ([i], a), ([j], a), ([], a * a)]
  | _ => []

/-- Evaluate any functional `E` on `ψ_S * T_monomial` (linear in `ψ_S`). -/
def evalPsiLeft (a b : Int) (E : List Nat → Int) (S T : List Nat) : Int :=
  bSum ((psiExpand a b S).map (fun kv => kv.2 * E (kv.1 ++ T)))

/-- Evaluate any functional `E` on `ψ_S * ψ_T`. -/
def evalPsi (a b : Int) (E : List Nat → Int) (S T : List Nat) : Int :=
  bSum ((psiExpand a b S).map (fun kv1 =>
    bSum ((psiExpand a b T).map (fun kv2 => kv1.2 * kv2.2 * E (kv1.1 ++ kv2.1)))))

theorem evalPsi_eq_sub (a b : Nat) (S T : List Nat) :
    evalPsi (a : Int) (b : Int) (muBern a b) S T =
    evalPsi (a : Int) (b : Int) (pBern a b) S T -
    evalPsi (a : Int) (b : Int) (delta3AP a b) S T := by
  unfold evalPsi
  rw [← bSum_map_sub]
  refine bSum_map_congr _ _ _ (fun kv1 _ => ?_)
  rw [← bSum_map_sub]
  refine bSum_map_congr _ _ _ (fun kv2 _ => ?_)
  rw [muBern_eq_sub, Int.mul_sub]

/-- Helper: `b^2 * E(S ++ U) = ∑_{(S', c) ∈ xToPsi S} c * evalPsiLeft E S' U` for `S` of len `≤ 2`. -/
theorem xToPsi_left_id (a b : Int) (E : List Nat → Int)
    (S U : List Nat) (hlen : S.length ≤ 2) :
    b * b * E (S ++ U) =
      bSum ((xToPsi a b S).map (fun kv => kv.2 * evalPsiLeft a b E kv.1 U)) := by
  match S with
  | [] =>
    simp [xToPsi, evalPsiLeft, psiExpand, bSum]
  | [i] =>
    simp only [xToPsi, evalPsiLeft, psiExpand, List.map_cons, List.map_nil, bSum,
               List.singleton_append, List.nil_append, Int.add_zero]
    have h1 : b * (b * E (i :: U) + -a * E U) + a * b * (1 * E U) = b * b * E (i :: U) := by
      rw [Int.one_mul, Int.mul_add, Int.neg_mul, Int.mul_neg, ← Int.mul_assoc, ← Int.mul_assoc]
      have hc : b * a = a * b := Int.mul_comm b a
      rw [hc]; omega
    exact h1.symm
  | [i, j] =>
    simp only [xToPsi, evalPsiLeft, psiExpand, List.map_cons, List.map_nil, bSum,
               List.cons_append, List.nil_append, Int.add_zero, Int.one_mul]
    have h1 :
      (b * b * E (i :: j :: U) + (-(a * b) * E (i :: U) + (-(a * b) * E (j :: U) + a * a * E U))) +
      (a * (b * E (i :: U) + -a * E U) + (a * (b * E (j :: U) + -a * E U) + a * a * E U)) =
      b * b * E (i :: j :: U) := by
      simp only [Int.mul_add, Int.neg_mul, Int.mul_neg, Int.mul_assoc]
      omega
    exact h1.symm
  | _ :: _ :: _ :: _ => simp at hlen

/-- Right-side change-of-basis identity for `evalPsiLeft`. -/
theorem xToPsi_right_id (a b : Int) (E : List Nat → Int)
    (S T : List Nat) (hT : T.length ≤ 2) :
    b * b * evalPsiLeft a b E S T =
      bSum ((xToPsi a b T).map (fun kv => kv.2 * evalPsi a b E S kv.1)) := by
  unfold evalPsiLeft evalPsi
  rw [← bSum_map_mul_left]
  have h1 : ∀ kv1 ∈ psiExpand a b S,
      b * b * (kv1.2 * E (kv1.1 ++ T)) =
      kv1.2 * bSum ((xToPsi a b T).map (fun kv2 =>
        kv2.2 * bSum ((psiExpand a b kv2.1).map (fun kv3 => kv3.2 * E (kv1.1 ++ kv3.1))))) := by
    intro kv1 _
    have hinner : b * b * E (kv1.1 ++ T) =
        bSum ((xToPsi a b T).map (fun kv2 =>
          kv2.2 * bSum ((psiExpand a b kv2.1).map (fun kv3 => kv3.2 * E (kv1.1 ++ kv3.1))))) := by
      -- Apply `xToPsi_left_id` to the shifted functional `V ↦ E (kv1.1 ++ V)`!
      let E' : List Nat → Int := fun V => E (kv1.1 ++ V)
      have hL := xToPsi_left_id a b E' T [] hT
      simp only [List.append_nil] at hL
      rw [hL]
      refine bSum_map_congr _ _ _ (fun kv2 _ => ?_)
      congr 1
      unfold evalPsiLeft
      refine bSum_map_congr _ _ _ (fun kv3 _ => ?_)
      simp [E']
    calc b * b * (kv1.2 * E (kv1.1 ++ T))
        = kv1.2 * (b * b * E (kv1.1 ++ T)) := by ac_rfl
      _ = kv1.2 * _ := by rw [hinner]
  rw [bSum_map_congr _ _ _ h1]
  have h2 :
      bSum ((psiExpand a b S).map (fun kv1 =>
        kv1.2 * bSum ((xToPsi a b T).map (fun kv2 =>
          kv2.2 * bSum ((psiExpand a b kv2.1).map (fun kv3 => kv3.2 * E (kv1.1 ++ kv3.1))))))) =
      bSum ((psiExpand a b S).map (fun kv1 =>
        bSum ((xToPsi a b T).map (fun kv2 =>
          kv2.2 * bSum ((psiExpand a b kv2.1).map (fun kv3 => kv1.2 * kv3.2 * E (kv1.1 ++ kv3.1))))))) := by
    refine bSum_map_congr _ _ _ (fun kv1 _ => ?_)
    rw [← bSum_map_mul_left]
    refine bSum_map_congr _ _ _ (fun kv2 _ => ?_)
    have : kv1.2 * (kv2.2 * bSum ((psiExpand a b kv2.1).map (fun kv3 => kv3.2 * E (kv1.1 ++ kv3.1)))) =
           kv2.2 * (kv1.2 * bSum ((psiExpand a b kv2.1).map (fun kv3 => kv3.2 * E (kv1.1 ++ kv3.1)))) := by ac_rfl
    rw [this, ← bSum_map_mul_left]
    congr 1
    refine bSum_map_congr _ _ _ (fun kv3 _ => by ac_rfl)
  rw [h2, bSum_swap]
  refine bSum_map_congr _ _ _ (fun kv2 _ => ?_)
  rw [← bSum_map_mul_left]

/-- Centered coordinates `g(U)` computed from arbitrary `f : List Nat → Int`. -/
def centeredCoef (N : Nat) (a b : Int) (f : List Nat → Int) (U : List Nat) : Int :=
  match U with
  | [] =>
      b * b * f [] +
      a * b * bSum ((List.range N).map (fun i => f [i])) +
      a * a * bSum ((pairsNat N).map (fun p => f [p.1, p.2]))
  | [i] =>
      b * f [i] +
      a * bSum ((pairsNat N).map (fun p => if p.1 == i || p.2 == i then f [p.1, p.2] else 0))
  | [i, j] => f [i, j]
  | _ => 0

/-- Helper: extracting the coefficient of `U ∈ basisL2 N` in `xToPsi a b S`. -/
def xToPsiCoeff (a b : Int) (S U : List Nat) : Int :=
  match S, U with
  | [], [] => b * b
  | [_], [] => a * b
  | [i], [u] => if i == u then b else 0
  | [_, _], [] => a * a
  | [i, j], [u] => (if i == u then a else 0) + (if j == u then a else 0)
  | [i, j], [u, v] => if i == u && j == v then 1 else 0
  | _, _ => 0

theorem sum_xToPsiCoeff_eq_centered (N : Nat) (a b : Int) (f : List Nat → Int)
    {U : List Nat} (hU : U ∈ basisL2 N) :
    bSum ((basisL2 N).map (fun S => f S * xToPsiCoeff a b S U)) = centeredCoef N a b f U := by
  unfold basisL2 at hU ⊢
  simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hU
  simp only [List.cons_append, List.map_cons, List.map_append, List.map_map, bSum, bSum_append]
  rcases hU with rfl | ⟨u, hu, rfl⟩ | ⟨⟨u, v⟩, huv, rfl⟩
  · -- U = []
    simp only [xToPsiCoeff, centeredCoef, Function.comp_def]
    have h1 : bSum ((List.range N).map (fun i => f [i] * (a * b))) =
        a * b * bSum ((List.range N).map (fun i => f [i])) := by
      rw [← bSum_map_mul_left]; refine bSum_map_congr _ _ _ (fun i _ => by ac_rfl)
    have h2 : bSum ((pairsNat N).map (fun p => f [p.1, p.2] * (a * a))) =
        a * a * bSum ((pairsNat N).map (fun p => f [p.1, p.2])) := by
      rw [← bSum_map_mul_left]; refine bSum_map_congr _ _ _ (fun p _ => by ac_rfl)
    rw [h1, h2]; have h0 : f [] * (b * b) = b * b * f [] := by ac_rfl
    omega
  · -- U = [u], u < N
    simp only [xToPsiCoeff, centeredCoef, Function.comp_def, Int.mul_zero, Int.zero_add]
    have h1 : bSum ((List.range N).map (fun i => f [i] * if i == u then b else 0)) = b * f [u] := by
      have hkr : ∀ (L : List Nat), L.Nodup → u ∈ L →
          bSum (L.map (fun i => f [i] * if i == u then b else 0)) = b * f [u] := by
        intro L hnd hmem
        induction L with
        | nil => simp at hmem
        | cons x xs ih =>
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons, bSum]
          by_cases hxu : x = u
          · subst hxu
            have hrest : bSum (xs.map (fun i => f [i] * if i == x then b else 0)) = 0 := by
              refine bSum_map_zero_of_all _ _ (fun y hy => ?_)
              have hne : y ≠ x := fun heq => hnd.1 (heq ▸ hy)
              simp [hne]
            rw [hrest]; simp [Int.mul_comm]
          · have hmem' : u ∈ xs := by
              cases hmem with
              | head => exact False.elim (hxu rfl)
              | tail _ h => exact h
            have hbeq : (x == u) = false := beq_false_of_ne hxu
            rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_zero, Int.zero_add]
            exact ih hnd.2 hmem'
      exact hkr (List.range N) List.nodup_range (List.mem_range.mpr hu)
    have h2 : bSum ((pairsNat N).map (fun p =>
        f [p.1, p.2] * ((if p.1 == u then a else 0) + (if p.2 == u then a else 0)))) =
        a * bSum ((pairsNat N).map (fun p => if p.1 == u || p.2 == u then f [p.1, p.2] else 0)) := by
      rw [← bSum_map_mul_left]
      refine bSum_map_congr _ _ _ (fun p hp => ?_)
      have hlt : p.1 < p.2 := (mem_pairsNat.mp hp).1
      by_cases h1u : p.1 = u
      · subst h1u
        have h2u : p.2 ≠ p.1 := by omega
        simp [beq_false_of_ne h2u, Int.mul_comm]
      · by_cases h2u : p.2 = u
        · subst h2u
          simp [beq_false_of_ne h1u, Int.mul_comm]
        · simp [beq_false_of_ne h1u, beq_false_of_ne h2u]
    rw [h1, h2]
  · -- U = [u, v], (u, v) ∈ pairsNat N
    simp only [xToPsiCoeff, centeredCoef, Function.comp_def, Int.mul_zero, Int.zero_add]
    have h0 : bSum ((List.range N).map (fun _ => (0 : Int))) = 0 := by
      rw [bSum_map_const, Int.mul_zero]
    rw [h0, Int.zero_add]
    have hkr : ∀ (L : List (Nat × Nat)), L.Nodup → (u, v) ∈ L →
        bSum (L.map (fun p => f [p.1, p.2] * if p.1 == u && p.2 == v then 1 else 0)) = f [u, v] := by
      intro L hnd hmem
      induction L with
      | nil => simp at hmem
      | cons x xs ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, bSum]
        by_cases hxu : x = (u, v)
        · subst hxu
          have hrest : bSum (xs.map (fun p => f [p.1, p.2] * if p.1 == u && p.2 == v then 1 else 0)) = 0 := by
            refine bSum_map_zero_of_all _ _ (fun p hp => ?_)
            have hne : p ≠ (u, v) := fun heq => hnd.1 (heq ▸ hp)
            have hbf : (p.1 == u && p.2 == v) = false := by
              cases h1 : (p.1 == u) <;> cases h2 : (p.2 == v) <;> try rfl
              exfalso; apply hne
              rcases p with ⟨p1, p2⟩
              simp only [beq_iff_eq] at h1 h2; subst h1; subst h2; rfl
            simp [hbf]
          rw [hrest]; simp
        · have hmem' : (u, v) ∈ xs := by
            cases hmem with
            | head => exact False.elim (hxu rfl)
            | tail _ h => exact h
          have hbf : (x.1 == u && x.2 == v) = false := by
            cases h1 : (x.1 == u) <;> cases h2 : (x.2 == v) <;> try rfl
            exfalso; apply hxu
            rcases x with ⟨x1, x2⟩
            simp only [beq_iff_eq] at h1 h2; subst h1; subst h2; rfl
          rw [hbf]; simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_zero, Int.zero_add]
          exact ih hnd.2 hmem'
    exact hkr (pairsNat N) (nodup_pairsNat N) huv

theorem sum_xToPsi_eq_basis (N : Nat) (a b : Int) (S : List Nat) (hS : S ∈ basisL2 N)
    (F : List Nat → Int) :
    bSum ((xToPsi a b S).map (fun kv => kv.2 * F kv.1)) =
    bSum ((basisL2 N).map (fun U => xToPsiCoeff a b S U * F U)) := by
  unfold basisL2 at hS ⊢
  simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hS
  simp only [List.cons_append, List.map_cons, List.map_append, List.map_map, bSum, bSum_append]
  rcases hS with rfl | ⟨i, hi, rfl⟩ | ⟨⟨i, j⟩, hij, rfl⟩
  · simp only [xToPsi, xToPsiCoeff, Function.comp_def, List.map_cons, List.map_nil, bSum,
               Int.zero_mul, Int.add_zero]
    have h1 : bSum ((List.range N).map (fun _ => (0 : Int))) = 0 := by rw [bSum_map_const, Int.mul_zero]
    have h2 : bSum ((pairsNat N).map (fun _ => (0 : Int))) = 0 := by rw [bSum_map_const, Int.mul_zero]
    rw [h1, h2]; omega
  · simp only [xToPsi, xToPsiCoeff, Function.comp_def, List.map_cons, List.map_nil, bSum,
               Int.zero_mul, Int.add_zero]
    have h2 : bSum ((pairsNat N).map (fun _ => (0 : Int))) = 0 := by rw [bSum_map_const, Int.mul_zero]
    rw [h2]
    have h1 : bSum ((List.range N).map (fun u => (if i == u then b else 0) * F [u])) = b * F [i] := by
      have hkr : ∀ (L : List Nat), L.Nodup → i ∈ L →
          bSum (L.map (fun u => (if i == u then b else 0) * F [u])) = b * F [i] := by
        intro L hnd hmem
        induction L with
        | nil => simp at hmem
        | cons x xs ih =>
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons, bSum]
          by_cases hix : i = x
          · subst hix
            have hrest : bSum (xs.map (fun u => (if i == u then b else 0) * F [u])) = 0 := by
              refine bSum_map_zero_of_all _ _ (fun y hy => ?_)
              have hne : i ≠ y := fun heq => hnd.1 (heq ▸ hy)
              simp [beq_false_of_ne hne]
            rw [hrest]; simp
          · have hmem' : i ∈ xs := by
              cases hmem with
              | head => exact False.elim (hix rfl)
              | tail _ h => exact h
            simp only [beq_false_of_ne hix, Bool.false_eq_true, ↓reduceIte, Int.zero_mul, Int.zero_add]
            exact ih hnd.2 hmem'
      exact hkr (List.range N) List.nodup_range (List.mem_range.mpr hi)
    rw [h1]; omega
  · have ⟨hij_lt, hjN⟩ := mem_pairsNat.mp hij
    have hiN : i < N := by omega
    simp only [xToPsi, xToPsiCoeff, Function.comp_def, List.map_cons, List.map_nil, bSum, Int.add_zero]
    have hkr1 : ∀ (v : Nat) (L : List Nat), L.Nodup → v ∈ L →
        bSum (L.map (fun u => (if v == u then a else 0) * F [u])) = a * F [v] := by
      intro v L hnd hmem
      induction L with
      | nil => simp at hmem
      | cons x xs ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, bSum]
        by_cases hvx : v = x
        · subst hvx
          have hrest : bSum (xs.map (fun u => (if v == u then a else 0) * F [u])) = 0 := by
            refine bSum_map_zero_of_all _ _ (fun y hy => ?_)
            have hne : v ≠ y := fun heq => hnd.1 (heq ▸ hy)
            simp [beq_false_of_ne hne]
          rw [hrest]; simp
        · have hmem' : v ∈ xs := by
            cases hmem with
            | head => exact False.elim (hvx rfl)
            | tail _ h => exact h
          simp only [beq_false_of_ne hvx, Bool.false_eq_true, ↓reduceIte, Int.zero_mul, Int.zero_add]
          exact ih hnd.2 hmem'
    have h1 : bSum ((List.range N).map (fun u =>
        ((if i == u then a else 0) + (if j == u then a else 0)) * F [u])) =
        a * F [i] + a * F [j] := by
      have hsplit : bSum ((List.range N).map (fun u =>
          ((if i == u then a else 0) + (if j == u then a else 0)) * F [u])) =
          bSum ((List.range N).map (fun u => (if i == u then a else 0) * F [u])) +
          bSum ((List.range N).map (fun u => (if j == u then a else 0) * F [u])) := by
        rw [← bSum_map_add]
        refine bSum_map_congr _ _ _ (fun u _ => Int.add_mul _ _ _)
      rw [hsplit, hkr1 i _ List.nodup_range (List.mem_range.mpr hiN),
          hkr1 j _ List.nodup_range (List.mem_range.mpr hjN)]
    have h2 : bSum ((pairsNat N).map (fun p => (if i == p.1 && j == p.2 then 1 else 0) * F [p.1, p.2])) =
        F [i, j] := by
      have hkr2 : ∀ (L : List (Nat × Nat)), L.Nodup → (i, j) ∈ L →
          bSum (L.map (fun p => (if i == p.1 && j == p.2 then 1 else 0) * F [p.1, p.2])) = F [i, j] := by
        intro L hnd hmem
        induction L with
        | nil => simp at hmem
        | cons x xs ih =>
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons, bSum]
          by_cases hix : (i, j) = x
          · subst hix
            have hrest : bSum (xs.map (fun p => (if i == p.1 && j == p.2 then 1 else 0) * F [p.1, p.2])) = 0 := by
              refine bSum_map_zero_of_all _ _ (fun p hp => ?_)
              have hne : (i, j) ≠ p := fun heq => hnd.1 (heq ▸ hp)
              have hbf : (i == p.1 && j == p.2) = false := by
                cases h1 : (i == p.1) <;> cases h2 : (j == p.2) <;> try rfl
                exfalso; apply hne
                rcases p with ⟨p1, p2⟩
                simp only [beq_iff_eq] at h1 h2; subst h1; subst h2; rfl
              simp [hbf]
            rw [hrest]; simp
          · have hmem' : (i, j) ∈ xs := by
              cases hmem with
              | head => exact False.elim (hix rfl)
              | tail _ h => exact h
            have hbf : (i == x.1 && j == x.2) = false := by
              cases h1 : (i == x.1) <;> cases h2 : (j == x.2) <;> try rfl
              exfalso; apply hix
              rcases x with ⟨x1, x2⟩
              simp only [beq_iff_eq] at h1 h2; subst h1; subst h2; rfl
            rw [hbf]; simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_mul, Int.zero_add]
            exact ih hnd.2 hmem'
      exact hkr2 (pairsNat N) (nodup_pairsNat N) hij
    rw [h1, h2, Int.one_mul]; omega

/-- Master Exact Integer Biased-Fourier Change-of-Basis Identity:
    `b^4 * Q_E(f) = ∑_{U, V ∈ B_N} g(U) g(V) evalPsi(a, b, E, U, V)`. -/
theorem biased_fourier_quad_id (N : Nat) (a b : Int) (E : List Nat → Int) (f : List Nat → Int) :
    (b * b) * (b * b) *
      bSum ((basisL2 N).map (fun S => bSum ((basisL2 N).map (fun T => f S * f T * E (S ++ T))))) =
    bSum ((basisL2 N).map (fun U => bSum ((basisL2 N).map (fun V =>
      centeredCoef N a b f U * centeredCoef N a b f V * evalPsi a b E U V)))) := by
  have hlen : ∀ S ∈ basisL2 N, S.length ≤ 2 := by
    intro S hS
    unfold basisL2 at hS
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at hS
    rcases hS with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
  -- Step 1: push first b^2 into the outer S-sum and replace E(S ++ T) via xToPsi_left_id
  have step1 :
      (b * b) * bSum ((basisL2 N).map (fun S => bSum ((basisL2 N).map (fun T => f S * f T * E (S ++ T))))) =
      bSum ((basisL2 N).map (fun U => centeredCoef N a b f U *
        bSum ((basisL2 N).map (fun T => f T * evalPsiLeft a b E U T)))) := by
    rw [← bSum_map_mul_left]
    have hA : ∀ S ∈ basisL2 N,
        b * b * bSum ((basisL2 N).map (fun T => f S * f T * E (S ++ T))) =
        bSum ((basisL2 N).map (fun U =>
          f S * xToPsiCoeff a b S U * bSum ((basisL2 N).map (fun T => f T * evalPsiLeft a b E U T)))) := by
      intro S hS
      rw [← bSum_map_mul_left]
      have hT : ∀ T ∈ basisL2 N,
          b * b * (f S * f T * E (S ++ T)) =
          f S * f T * bSum ((basisL2 N).map (fun U => xToPsiCoeff a b S U * evalPsiLeft a b E U T)) := by
        intro T _
        calc b * b * (f S * f T * E (S ++ T))
            = f S * f T * (b * b * E (S ++ T)) := by ac_rfl
          _ = f S * f T * bSum ((xToPsi a b S).map (fun kv => kv.2 * evalPsiLeft a b E kv.1 T)) := by
                rw [xToPsi_left_id a b E S T (hlen S hS)]
          _ = f S * f T * bSum ((basisL2 N).map (fun U => xToPsiCoeff a b S U * evalPsiLeft a b E U T)) := by
                rw [sum_xToPsi_eq_basis N a b S hS (fun U => evalPsiLeft a b E U T)]
      rw [bSum_map_congr _ _ _ hT]
      have hpush :
          bSum ((basisL2 N).map (fun T =>
            f S * f T * bSum ((basisL2 N).map (fun U => xToPsiCoeff a b S U * evalPsiLeft a b E U T)))) =
          bSum ((basisL2 N).map (fun T =>
            bSum ((basisL2 N).map (fun U => f S * xToPsiCoeff a b S U * (f T * evalPsiLeft a b E U T))))) := by
        refine bSum_map_congr _ _ _ (fun T _ => ?_)
        rw [← bSum_map_mul_left]
        refine bSum_map_congr _ _ _ (fun U _ => by ac_rfl)
      rw [hpush, bSum_swap]
      refine bSum_map_congr _ _ _ (fun U _ => ?_)
      rw [← bSum_map_mul_left]
    rw [bSum_map_congr _ _ _ hA, bSum_swap]
    refine bSum_map_congr _ _ _ (fun U hU => ?_)
    rw [bSum_map_mul_right, sum_xToPsiCoeff_eq_centered N a b f hU]
  -- Step 2: push second b^2 into the inner T-sum and apply xToPsi_right_id
  calc (b * b) * (b * b) *
        bSum ((basisL2 N).map (fun S => bSum ((basisL2 N).map (fun T => f S * f T * E (S ++ T)))))
      = (b * b) * ((b * b) *
          bSum ((basisL2 N).map (fun S => bSum ((basisL2 N).map (fun T => f S * f T * E (S ++ T)))))) := by ac_rfl
    _ = (b * b) * bSum ((basisL2 N).map (fun U => centeredCoef N a b f U *
          bSum ((basisL2 N).map (fun T => f T * evalPsiLeft a b E U T)))) := by rw [step1]
    _ = bSum ((basisL2 N).map (fun U => bSum ((basisL2 N).map (fun V =>
          centeredCoef N a b f U * centeredCoef N a b f V * evalPsi a b E U V)))) := by
        rw [← bSum_map_mul_left]
        refine bSum_map_congr _ _ _ (fun U _ => ?_)
        have hB :
            b * b * (centeredCoef N a b f U * bSum ((basisL2 N).map (fun T => f T * evalPsiLeft a b E U T))) =
            centeredCoef N a b f U * (b * b * bSum ((basisL2 N).map (fun T => f T * evalPsiLeft a b E U T))) := by
          ac_rfl
        rw [hB, ← bSum_map_mul_left]
        have hT2 : ∀ T ∈ basisL2 N,
            b * b * (f T * evalPsiLeft a b E U T) =
            bSum ((basisL2 N).map (fun V => f T * xToPsiCoeff a b T V * evalPsi a b E U V)) := by
          intro T hT
          calc b * b * (f T * evalPsiLeft a b E U T)
              = f T * (b * b * evalPsiLeft a b E U T) := by ac_rfl
            _ = f T * bSum ((xToPsi a b T).map (fun kv => kv.2 * evalPsi a b E U kv.1)) := by
                  rw [xToPsi_right_id a b E U T (hlen T hT)]
            _ = f T * bSum ((basisL2 N).map (fun V => xToPsiCoeff a b T V * evalPsi a b E U V)) := by
                  rw [sum_xToPsi_eq_basis N a b T hT (fun V => evalPsi a b E U V)]
            _ = bSum ((basisL2 N).map (fun V => f T * xToPsiCoeff a b T V * evalPsi a b E U V)) := by
                  rw [← bSum_map_mul_left]
                  refine bSum_map_congr _ _ _ (fun V _ => by ac_rfl)
        rw [bSum_map_congr _ _ _ hT2, bSum_swap, ← bSum_map_mul_left]
        refine bSum_map_congr _ _ _ (fun V hV => ?_)
        rw [bSum_map_mul_right, sum_xToPsiCoeff_eq_centered N a b f hV]
        ac_rfl

/-! ### 5. Exact Evaluation of `evalPsi pBern` (Diagonal!) and `evalPsi delta3AP` -/

private theorem setCard_nil : setCard [] = 0 := rfl
private theorem setCard_one (x : Nat) : setCard [x] = 1 := rfl

private theorem setCard_cons_of_not_mem (u : Nat) (W : List Nat) (h : u ∉ W) :
    setCard (u :: W) = setCard W + 1 := by
  have hnd : u ∉ dedupNat W := fun hm => h ((mem_dedupNat W u).mp hm)
  simp [setCard, dedupNat, hnd]

private theorem setCard_cons_le (u : Nat) (W : List Nat) :
    setCard (u :: W) ≤ setCard W + 1 := by
  simp only [setCard, dedupNat]
  by_cases h : u ∈ dedupNat W <;> simp [h]

private theorem setCard_two (x y : Nat) : setCard [x, y] = if x = y then 1 else 2 := by
  by_cases h : x = y <;> simp [setCard, dedupNat, h]

private theorem setCard_three {x y z : Nat} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    setCard [x, y, z] = 3 := by
  simp [setCard, dedupNat, hxy, hxz, hyz]

private theorem setCard_four {w x y z : Nat}
    (hwx : w ≠ x) (hwy : w ≠ y) (hwz : w ≠ z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    setCard [w, x, y, z] = 4 := by
  simp [setCard, dedupNat, hwx, hwy, hwz, hxy, hxz, hyz]

private theorem pBern_nil (a b : Nat) : pBern a b [] = (b : Int) * b * b * b := by
  unfold pBern; rw [setCard_nil]; simp [Nat.pow_succ]

private theorem pBern_one (a b x : Nat) : pBern a b [x] = (a : Int) * b * b * b := by
  unfold pBern; rw [setCard_one]; simp [Nat.pow_succ]; ac_rfl

private theorem pBern_two_ne (a b : Nat) {x y : Nat} (h : x ≠ y) :
    pBern a b [x, y] = (a : Int) * a * b * b := by
  unfold pBern; rw [setCard_two]; simp [h, Nat.pow_succ]; ac_rfl

private theorem pBern_two_eq (a b x : Nat) : pBern a b [x, x] = (a : Int) * b * b * b := by
  unfold pBern; rw [setCard_two]; simp [Nat.pow_succ]; ac_rfl

private theorem pBern_set_invariant (a b : Nat) {U V : List Nat} (h : ∀ x, x ∈ U ↔ x ∈ V) :
    pBern a b U = pBern a b V := by
  unfold pBern; rw [setCard_eq_of_mem_iff h]

private theorem delta3AP_set_invariant (a b : Nat) {U V : List Nat} (h : ∀ x, x ∈ U ↔ x ∈ V) :
    delta3AP a b U = delta3AP a b V := by
  unfold delta3AP; rw [setCard_eq_of_mem_iff h, has3APBool_eq_of_mem_iff h]

private theorem delta3AP_of_card_le2 (a b : Nat) {U : List Nat} (hc : setCard U ≤ 2) :
    delta3AP a b U = 0 := by
  unfold delta3AP
  have hno : ¬ Has3AP U := by
    intro ⟨x, y, z, hx, hy, hz, hxy, hyz, hxz, _⟩
    have hsub : ∀ u ∈ ([x, y, z] : List Nat), u ∈ dedupNat U := by
      intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl <;> exact (mem_dedupNat U _).mpr ‹_›
    have hnd : ([x, y, z] : List Nat).Nodup := by simp [hxy, hxz, hyz]
    have hle := bSum_const_le_of_sublist_nodup [x, y, z] (dedupNat U) hnd hsub
    unfold setCard at hc; simp at hle; omega
  have hbf : has3APBool U = false := by
    cases hb : has3APBool U
    · rfl
    · exact False.elim (hno ((has3APBool_eq_true_iff U).mp hb))
  simp [hbf]

private theorem delta3AP_nil (a b : Nat) : delta3AP a b [] = 0 :=
  delta3AP_of_card_le2 a b (by rw [setCard_nil]; omega)

private theorem delta3AP_one (a b x : Nat) : delta3AP a b [x] = 0 :=
  delta3AP_of_card_le2 a b (by rw [setCard_one]; omega)

private theorem delta3AP_two (a b x y : Nat) : delta3AP a b [x, y] = 0 :=
  delta3AP_of_card_le2 a b (by rw [setCard_two]; split <;> omega)

private theorem has3AP_three {x y z : Nat} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Has3AP [x, y, z] ↔ Is3APTriple x y z := by
  constructor
  · intro ⟨u, v, w, hu, hv, hw, huv, hvw, huw, hsum⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv hw
    refine ⟨hxy, hyz, hxz, ?_⟩
    rcases hu with rfl | rfl | rfl <;>
    rcases hv with rfl | rfl | rfl <;>
    rcases hw with rfl | rfl | rfl <;>
    first | exact False.elim (huv rfl) | exact False.elim (hvw rfl) | exact False.elim (huw rfl) | omega
  · intro h
    exact ⟨x, y, z, by simp, by simp, by simp, h⟩

private theorem delta3AP_three (a b : Nat) {x y z : Nat} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    delta3AP a b [x, y, z] = if is3APTripleBool x y z then (a : Int) * a * a * b else 0 := by
  unfold delta3AP
  rw [setCard_three hxy hxz hyz]
  have heq : has3APBool [x, y, z] = is3APTripleBool x y z := by
    cases h1 : has3APBool [x, y, z] <;> cases h2 : is3APTripleBool x y z
    · rfl
    · exfalso
      have := (has3AP_three hxy hxz hyz).mpr ((is3APTripleBool_eq_true_iff x y z).mp h2)
      have := (has3APBool_eq_true_iff _).mpr this
      rw [h1] at this; exact Bool.noConfusion this
    · exfalso
      have := (has3AP_three hxy hxz hyz).mp ((has3APBool_eq_true_iff _).mp h1)
      have := (is3APTripleBool_eq_true_iff x y z).mpr this
      rw [h2] at this; exact Bool.noConfusion this
    · rfl
  rw [heq]
  cases is3APTripleBool x y z
  · simp
  · simp [Nat.pow_succ]

/-- Elementary ring identity helper for `evalPsi pBern`: exact orthogonality! -/
theorem evalPsi_pBern_diag_nil (a b : Nat) :
    evalPsi (a : Int) (b : Int) (pBern a b) [] [] = (b : Int) * b * b * b := by
  simp [evalPsi, psiExpand, bSum, pBern_nil]

theorem evalPsi_pBern_nil_one (a b i : Nat) :
    evalPsi (a : Int) (b : Int) (pBern a b) [] [i] = 0 := by
  simp only [evalPsi, psiExpand, List.map_cons, List.map_nil, bSum, List.nil_append,
             Int.add_zero, Int.one_mul, pBern_one, pBern_nil]
  have h1 : (b : Int) * ((a : Int) * b * b * b) = (a : Int) * ((b : Int) * b * b * b) := by ac_rfl
  rw [Int.neg_mul, h1]; omega

theorem evalPsi_pBern_one_nil (a b i : Nat) :
    evalPsi (a : Int) (b : Int) (pBern a b) [i] [] = 0 := by
  simp only [evalPsi, psiExpand, List.map_cons, List.map_nil, bSum, List.append_nil,
             Int.add_zero, Int.mul_one, pBern_one, pBern_nil]
  have h1 : (b : Int) * ((a : Int) * b * b * b) = (a : Int) * ((b : Int) * b * b * b) := by ac_rfl
  rw [Int.neg_mul, h1]; omega

theorem evalPsi_pBern_nil_two (a b : Nat) {i j : Nat} (hij : i ≠ j) :
    evalPsi (a : Int) (b : Int) (pBern a b) [] [i, j] = 0 := by
  simp only [evalPsi, psiExpand, List.map_cons, List.map_nil, bSum, List.nil_append,
             Int.add_zero, Int.one_mul, pBern_two_ne a b hij, pBern_one, pBern_nil]
  have h1 : (b : Int) * b * ((a : Int) * a * b * b) = (a : Int) * a * ((b : Int) * b * b * b) := by ac_rfl
  have h2 : (a : Int) * b * ((a : Int) * b * b * b) = (a : Int) * a * ((b : Int) * b * b * b) := by ac_rfl
  rw [Int.neg_mul, h1, h2]; omega

theorem evalPsi_pBern_two_nil (a b : Nat) {i j : Nat} (hij : i ≠ j) :
    evalPsi (a : Int) (b : Int) (pBern a b) [i, j] [] = 0 := by
  simp only [evalPsi, psiExpand, List.map_cons, List.map_nil, bSum, List.append_nil,
             Int.add_zero, Int.mul_one, pBern_two_ne a b hij, pBern_one, pBern_nil]
  have h1 : (b : Int) * b * ((a : Int) * a * b * b) = (a : Int) * a * ((b : Int) * b * b * b) := by ac_rfl
  have h2 : (a : Int) * b * ((a : Int) * b * b * b) = (a : Int) * a * ((b : Int) * b * b * b) := by ac_rfl
  rw [Int.neg_mul, h1, h2]; omega

theorem evalPsi_pBern_one_one (a b i j : Nat) :
    evalPsi (a : Int) (b : Int) (pBern a b) [i] [j] =
      if i = j then (a : Int) * ((b : Int) - a) * ((b : Int) * b * b * b) else 0 := by
  simp only [evalPsi, psiExpand, List.map_cons, List.map_nil, bSum,
             List.singleton_append, List.nil_append, Int.add_zero]
  by_cases h : i = j
  · subst h
    simp only [↓reduceIte, pBern_two_eq, pBern_one, pBern_nil]
    have e1 : (b : Int) * b * ((a : Int) * b * b * b) = (a : Int) * b * ((b : Int) * b * b * b) := by ac_rfl
    have e2 : (b : Int) * -(a : Int) * ((a : Int) * b * b * b) = -((a : Int) * a * ((b : Int) * b * b * b)) := by
      rw [Int.mul_neg, Int.neg_mul]; congr 1; ac_rfl
    have e3 : -(a : Int) * b * ((a : Int) * b * b * b) = -((a : Int) * a * ((b : Int) * b * b * b)) := by
      rw [Int.neg_mul, Int.neg_mul]; congr 1; ac_rfl
    have e4 : -(a : Int) * -(a : Int) * ((b : Int) * b * b * b) = (a : Int) * a * ((b : Int) * b * b * b) := by
      rw [Int.neg_mul_neg]
    have eR : (a : Int) * ((b : Int) - a) * ((b : Int) * b * b * b) =
        (a : Int) * b * ((b : Int) * b * b * b) - (a : Int) * a * ((b : Int) * b * b * b) := by
      rw [Int.mul_sub, Int.sub_mul]
    rw [e1, e2, e3, e4, eR]; omega
  · simp only [h, ↓reduceIte, pBern_two_ne a b h, pBern_one, pBern_nil]
    have e1 : (b : Int) * b * ((a : Int) * a * b * b) = (a : Int) * a * ((b : Int) * b * b * b) := by ac_rfl
    have e2 : (b : Int) * -(a : Int) * ((a : Int) * b * b * b) = -((a : Int) * a * ((b : Int) * b * b * b)) := by
      rw [Int.mul_neg, Int.neg_mul]; congr 1; ac_rfl
    have e3 : -(a : Int) * b * ((a : Int) * b * b * b) = -((a : Int) * a * ((b : Int) * b * b * b)) := by
      rw [Int.neg_mul, Int.neg_mul]; congr 1; ac_rfl
    have e4 : -(a : Int) * -(a : Int) * ((b : Int) * b * b * b) = (a : Int) * a * ((b : Int) * b * b * b) := by
      rw [Int.neg_mul_neg]
    rw [e1, e2, e3, e4]; omega

/-- Product factoring of `pBern` for disjoint supports (gives instant orthogonality for size `≥ 2`!). -/
private theorem evalPsi_pBern_factor_one (a b : Nat) (u : Nat) (T : List Nat) (hnot : u ∉ T)
    (hT : setCard T ≤ 3) :
    evalPsi (a : Int) (b : Int) (pBern a b) [u] T = 0 := by
  unfold evalPsi psiExpand
  simp only [List.map_cons, List.map_nil, bSum, List.singleton_append, List.nil_append, Int.add_zero]
  rw [← bSum_map_add]
  refine bSum_map_zero_of_all _ _ (fun kv hkv => ?_)
  -- Every element of `kv.1` is in `T` (so `u ∉ kv.1`) and `setCard kv.1 ≤ 3`
  have hsub : ∀ x ∈ kv.1, x ∈ T := by
    cases T with
    | nil => simp at hkv; rcases hkv with rfl; intro x hx; exact hx
    | cons t1 ts =>
      cases ts with
      | nil =>
        simp at hkv
        rcases hkv with rfl | rfl <;> intro x hx <;> simp at hx ⊢ <;> exact hx
      | cons t2 ts2 =>
        cases ts2 with
        | nil =>
          simp at hkv
          rcases hkv with rfl | rfl | rfl | rfl
          · intro x hx; exact hx
          · intro x hx; simp at hx ⊢; left; exact hx
          · intro x hx; simp at hx ⊢; right; exact hx
          · intro x hx; simp at hx
        | cons _ _ => simp at hkv
  have hu_not : u ∉ kv.1 := fun hm => hnot (hsub u hm)
  have hcard_le : setCard kv.1 ≤ 3 := by
    have hle := bSum_const_le_of_sublist_nodup (dedupNat kv.1) (dedupNat T) (nodup_dedupNat _)
      (fun x hx => (mem_dedupNat T x).mpr (hsub x ((mem_dedupNat kv.1 x).mp hx)))
    unfold setCard at hT ⊢; omega
  have hcard_cons : setCard (u :: kv.1) = setCard kv.1 + 1 :=
    setCard_cons_of_not_mem u kv.1 hu_not
  have hp_ratio : (b : Int) * pBern a b (u :: kv.1) = (a : Int) * pBern a b kv.1 := by
    unfold pBern
    rw [hcard_cons]
    have h1 : ¬ (setCard kv.1 + 1 > 4) := by omega
    have h2 : ¬ (setCard kv.1 > 4) := by omega
    simp only [h1, h2, ↓reduceIte]
    have hexp : 4 - setCard kv.1 = (4 - (setCard kv.1 + 1)) + 1 := by omega
    rw [hexp, Nat.pow_succ, Nat.pow_succ]
    push_cast; ac_rfl
  calc (b : Int) * kv.2 * pBern a b (u :: kv.1) + -(a : Int) * kv.2 * pBern a b kv.1
      = kv.2 * ((b : Int) * pBern a b (u :: kv.1)) - kv.2 * ((a : Int) * pBern a b kv.1) := by
          rw [Int.neg_mul, Int.neg_mul]; have : (b : Int) * kv.2 * pBern a b (u :: kv.1) =
            kv.2 * ((b : Int) * pBern a b (u :: kv.1)) := by ac_rfl
          have : (a : Int) * kv.2 * pBern a b kv.1 = kv.2 * ((a : Int) * pBern a b kv.1) := by ac_rfl
          omega
    _ = 0 := by rw [hp_ratio]; omega

/-- Symmetry of `evalPsi` for set-invariant `E`. -/
theorem evalPsi_symm (a b : Int) (E : List Nat → Int)
    (hset : ∀ U V, (∀ x, x ∈ U ↔ x ∈ V) → E U = E V) (S T : List Nat) :
    evalPsi a b E S T = evalPsi a b E T S := by
  unfold evalPsi
  rw [bSum_swap]
  refine bSum_map_congr _ _ _ (fun kv2 _ => ?_)
  refine bSum_map_congr _ _ _ (fun kv1 _ => ?_)
  have hmem : ∀ x, x ∈ kv1.1 ++ kv2.1 ↔ x ∈ kv2.1 ++ kv1.1 := by
    intro x; simp only [List.mem_append, or_comm]
  rw [hset _ _ hmem]; ac_rfl

/-- Factoring out an independent element `u ∉ V` from `evalPsi pBern [u, v] T`! -/
private theorem evalPsi_pBern_factor_two (a b : Nat) {u v : Nat} (huv : u ≠ v)
    (T : List Nat) (hnot : u ∉ T) (hT : setCard T ≤ 2) :
    evalPsi (a : Int) (b : Int) (pBern a b) [u, v] T = 0 := by
  -- Expand `[u, v]` as `(b x_u - a) * (b x_v - a)` and observe for each term `(S', c)` of `ψ_v * ψ_T`,
  -- `u ∉ S'` and `setCard S' ≤ 3`, so `(b * pBern (u :: S') - a * pBern S') = 0`!
  have hTsub : ∀ kv ∈ psiExpand (a : Int) (b : Int) T, (∀ x ∈ kv.1, x ∈ T) ∧ setCard kv.1 ≤ 2 := by
    intro kv hkv
    cases T with
    | nil => simp [psiExpand] at hkv; rcases hkv with rfl; exact ⟨fun _ h => h, by simp [setCard, dedupNat]⟩
    | cons t1 ts =>
      cases ts with
      | nil =>
        simp [psiExpand] at hkv
        rcases hkv with rfl | rfl
        · exact ⟨fun _ h => h, by simp [setCard, dedupNat]⟩
        · exact ⟨fun _ h => by simp at h, by simp [setCard, dedupNat]⟩
      | cons t2 ts2 =>
        cases ts2 with
        | nil =>
          simp [psiExpand] at hkv
          rcases hkv with rfl | rfl | rfl | rfl
          · exact ⟨fun _ h => h, by rw [setCard_two]; split <;> omega⟩
          · exact ⟨fun x h => by simp at h ⊢; left; exact h, by simp [setCard, dedupNat]⟩
          · exact ⟨fun x h => by simp at h ⊢; right; exact h, by simp [setCard, dedupNat]⟩
          · exact ⟨fun _ h => by simp at h, by simp [setCard, dedupNat]⟩
        | cons _ _ => simp [psiExpand] at hkv
  have hcancel : ∀ W : List Nat, u ∉ W → setCard W ≤ 3 →
      (b : Int) * pBern a b (u :: W) - (a : Int) * pBern a b W = 0 := by
    intro W huW hW
    have hcard_cons : setCard (u :: W) = setCard W + 1 :=
      setCard_cons_of_not_mem u W huW
    unfold pBern
    rw [hcard_cons]
    have h1 : ¬ (setCard W + 1 > 4) := by omega
    have h2 : ¬ (setCard W > 4) := by omega
    simp only [h1, h2, ↓reduceIte]
    have hexp : 4 - setCard W = (4 - (setCard W + 1)) + 1 := by omega
    rw [hexp, Nat.pow_succ, Nat.pow_succ]
    push_cast
    have heq : (b : Int) * ((a : Int) ^ setCard W * (a : Int) * (b : Int) ^ (3 - setCard W)) =
               (a : Int) * ((a : Int) ^ setCard W * ((b : Int) ^ (3 - setCard W) * (b : Int))) := by ac_rfl
    rw [heq]; omega
  unfold evalPsi
  rw [bSum_swap]
  refine bSum_map_zero_of_all _ _ (fun kv hkv => ?_)
  obtain ⟨hsub, hcard⟩ := hTsub kv hkv
  have hu_kv : u ∉ kv.1 := fun hm => hnot (hsub u hm)
  have hu_vkv : u ∉ (v :: kv.1) := by
    simp only [List.mem_cons, not_or]; exact ⟨huv, hu_kv⟩
  have hcard_vkv : setCard (v :: kv.1) ≤ 3 := by
    have := setCard_cons_le v kv.1; omega
  have hcard_kv3 : setCard kv.1 ≤ 3 := by omega
  have hc1 := hcancel (v :: kv.1) hu_vkv hcard_vkv
  have hc2 := hcancel kv.1 hu_kv hcard_kv3
  simp only [psiExpand, List.map_cons, List.map_nil, bSum, List.cons_append, List.nil_append, Int.add_zero]
  have e1 : (b : Int) * b * kv.2 * pBern a b (u :: v :: kv.1) + -(a * b) * kv.2 * pBern a b (v :: kv.1) =
      b * kv.2 * ((b : Int) * pBern a b (u :: v :: kv.1) - (a : Int) * pBern a b (v :: kv.1)) := by
    rw [Int.mul_sub, Int.neg_mul, Int.neg_mul]
    have p1 : (b : Int) * b * kv.2 * pBern a b (u :: v :: kv.1) =
        b * kv.2 * ((b : Int) * pBern a b (u :: v :: kv.1)) := by ac_rfl
    have p2 : (a : Int) * b * kv.2 * pBern a b (v :: kv.1) =
        b * kv.2 * ((a : Int) * pBern a b (v :: kv.1)) := by ac_rfl
    omega
  have e2 : -((a : Int) * b) * kv.2 * pBern a b (u :: kv.1) + a * a * kv.2 * pBern a b kv.1 =
      -(a * kv.2) * ((b : Int) * pBern a b (u :: kv.1) - (a : Int) * pBern a b kv.1) := by
    rw [Int.mul_sub, Int.neg_mul, Int.neg_mul, Int.neg_mul, Int.neg_mul, Int.sub_eq_add_neg, Int.neg_neg]
    have p1 : (a : Int) * b * kv.2 * pBern a b (u :: kv.1) =
        a * kv.2 * ((b : Int) * pBern a b (u :: kv.1)) := by ac_rfl
    have p2 : (a : Int) * a * kv.2 * pBern a b kv.1 =
        a * kv.2 * ((a : Int) * pBern a b kv.1) := by ac_rfl
    omega
  have hsum :
      (b : Int) * b * kv.2 * pBern a b (u :: v :: kv.1) +
      (-((a : Int) * b) * kv.2 * pBern a b (u :: kv.1) +
      (-((a : Int) * b) * kv.2 * pBern a b (v :: kv.1) +
       (a : Int) * a * kv.2 * pBern a b kv.1)) =
      ((b : Int) * b * kv.2 * pBern a b (u :: v :: kv.1) + -((a : Int) * b) * kv.2 * pBern a b (v :: kv.1)) +
      (-((a : Int) * b) * kv.2 * pBern a b (u :: kv.1) + (a : Int) * a * kv.2 * pBern a b kv.1) := by omega
  rw [hsum, e1, e2, hc1, hc2]; simp

theorem evalPsi_pBern_one_two (a b u : Nat) {v w : Nat} (hvw : v < w) :
    evalPsi (a : Int) (b : Int) (pBern a b) [u] [v, w] = 0 := by
  by_cases huv : u = v
  · subst huv
    rw [evalPsi_symm _ _ _ (fun _ _ h => pBern_set_invariant a b h)]
    have hsw : evalPsi (a : Int) (b : Int) (pBern a b) [u, w] [u] =
               evalPsi (a : Int) (b : Int) (pBern a b) [w, u] [u] := by
      unfold evalPsi psiExpand
      simp only [List.map_cons, List.map_nil, bSum, List.cons_append, List.nil_append, Int.add_zero]
      have hcomm : ∀ x, x ∈ ([u, w, u] : List Nat) ↔ x ∈ ([w, u, u] : List Nat) := by intro x; simp [or_comm]
      have hcomm2 : ∀ x, x ∈ ([u, w] : List Nat) ↔ x ∈ ([w, u] : List Nat) := by intro x; simp [or_comm]
      rw [pBern_set_invariant a b hcomm, pBern_set_invariant a b hcomm2]; omega
    rw [hsw]
    exact evalPsi_pBern_factor_two a b (by omega : w ≠ u) [u] (by simp; omega) (by rw [setCard_one]; omega)
  · by_cases huw : u = w
    · subst huw
      rw [evalPsi_symm _ _ _ (fun _ _ h => pBern_set_invariant a b h)]
      exact evalPsi_pBern_factor_two a b (by omega : v ≠ u) [u] (by simp; omega) (by rw [setCard_one]; omega)
    · exact evalPsi_pBern_factor_one a b u [v, w] (by simp [huv, huw]) (by rw [setCard_two]; split <;> omega)

theorem evalPsi_pBern_two_one (a b : Nat) {v w : Nat} (hvw : v < w) (u : Nat) :
    evalPsi (a : Int) (b : Int) (pBern a b) [v, w] [u] = 0 := by
  rw [evalPsi_symm _ _ _ (fun _ _ h => pBern_set_invariant a b h)]
  exact evalPsi_pBern_one_two a b u hvw

theorem evalPsi_pBern_two_two (a b : Nat) {i j k l : Nat} (hij : i < j) (hkl : k < l) :
    evalPsi (a : Int) (b : Int) (pBern a b) [i, j] [k, l] =
      if i = k ∧ j = l then (a : Int) * a * ((b : Int) - a) * ((b : Int) - a) * ((b : Int) * b * b * b)
      else 0 := by
  by_cases heq : i = k ∧ j = l
  · rcases heq with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    unfold evalPsi psiExpand
    have hne : i ≠ j := by omega
    have p_ijij : pBern a b [i, j, i, j] = (a : Int) * a * b * b := by
      rw [pBern_set_invariant a b (V := [i, j]) (by
        intro x; simp only [List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨fun h => by rcases h with h|h|h|h <;> simp [h], fun h => by rcases h with h|h <;> simp [h]⟩)]
      exact pBern_two_ne a b hne
    have p_iji : pBern a b [i, j, i] = (a : Int) * a * b * b := by
      rw [pBern_set_invariant a b (V := [i, j]) (by intro x; simp [or_comm])]
      exact pBern_two_ne a b hne
    have p_ijj : pBern a b [i, j, j] = (a : Int) * a * b * b := by
      rw [pBern_set_invariant a b (V := [i, j]) (by intro x; simp [or_comm])]
      exact pBern_two_ne a b hne
    have p_iij : pBern a b [i, i, j] = (a : Int) * a * b * b := by
      rw [pBern_set_invariant a b (V := [i, j]) (by intro x; simp)]
      exact pBern_two_ne a b hne
    have p_jij : pBern a b [j, i, j] = (a : Int) * a * b * b := by
      rw [pBern_set_invariant a b (V := [i, j]) (by
        intro x; simp only [List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨fun h => by rcases h with h|h|h <;> simp [h], fun h => by rcases h with h|h <;> simp [h]⟩)]
      exact pBern_two_ne a b hne
    have p_ji : pBern a b [j, i] = (a : Int) * a * b * b := by
      rw [pBern_set_invariant a b (V := [i, j]) (by intro x; simp [or_comm])]
      exact pBern_two_ne a b hne
    simp only [List.map_cons, List.map_nil, bSum, List.cons_append, List.nil_append, Int.add_zero,
               p_ijij, p_iji, p_ijj, p_iij, p_jij, p_ji,
               pBern_two_ne a b hne, pBern_two_eq, pBern_one, pBern_nil]
    -- All 16 terms are monomials in a, b; express in basis {a^2 b^6, a^3 b^5, a^4 b^4}!
    let A : Int := a
    let B : Int := b
    change
      (B * B * (B * B) * (A * A * B * B) + (B * B * -(A * B) * (A * A * B * B) +
       (B * B * -(A * B) * (A * A * B * B) + B * B * (A * A) * (A * A * B * B)))) +
      ((-(A * B) * (B * B) * (A * A * B * B) + (-(A * B) * -(A * B) * (A * B * B * B) +
       (-(A * B) * -(A * B) * (A * A * B * B) + -(A * B) * (A * A) * (A * B * B * B)))) +
      ((-(A * B) * (B * B) * (A * A * B * B) + (-(A * B) * -(A * B) * (A * A * B * B) +
       (-(A * B) * -(A * B) * (A * B * B * B) + -(A * B) * (A * A) * (A * B * B * B)))) +
      (A * A * (B * B) * (A * A * B * B) + (A * A * -(A * B) * (A * B * B * B) +
       (A * A * -(A * B) * (A * B * B * B) + A * A * (A * A) * (B * B * B * B)))))) =
      A * A * (B - A) * (B - A) * (B * B * B * B)
    let m2 : Int := A * A * B * B * B * B * B * B
    let m3 : Int := A * A * A * B * B * B * B * B
    let m4 : Int := A * A * A * A * B * B * B * B
    have t1 : B * B * (B * B) * (A * A * B * B) = m2 := by dsimp [m2]; ac_rfl
    have t2 : B * B * -(A * B) * (A * A * B * B) = -m3 := by rw [Int.mul_neg, Int.neg_mul]; congr 1; dsimp [m3]; ac_rfl
    have t3 : B * B * (A * A) * (A * A * B * B) = m4 := by dsimp [m4]; ac_rfl
    have t4 : -(A * B) * (B * B) * (A * A * B * B) = -m3 := by rw [Int.neg_mul, Int.neg_mul]; congr 1; dsimp [m3]; ac_rfl
    have t5 : -(A * B) * -(A * B) * (A * B * B * B) = m3 := by rw [Int.neg_mul_neg]; dsimp [m3]; ac_rfl
    have t6 : -(A * B) * -(A * B) * (A * A * B * B) = m4 := by rw [Int.neg_mul_neg]; dsimp [m4]; ac_rfl
    have t7 : -(A * B) * (A * A) * (A * B * B * B) = -m4 := by rw [Int.neg_mul, Int.neg_mul]; congr 1; dsimp [m4]; ac_rfl
    have t8 : A * A * (B * B) * (A * A * B * B) = m4 := by dsimp [m4]; ac_rfl
    have t9 : A * A * -(A * B) * (A * B * B * B) = -m4 := by rw [Int.mul_neg, Int.neg_mul]; congr 1; dsimp [m4]; ac_rfl
    have t10 : A * A * (A * A) * (B * B * B * B) = m4 := by dsimp [m4]; ac_rfl
    have tR : A * A * (B - A) * (B - A) * (B * B * B * B) = m2 - 2 * m3 + m4 := by
      have hsq : (B - A) * (B - A) = B * B - 2 * (A * B) + A * A := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have : B * A = A * B := Int.mul_comm B A
        omega
      rw [Int.mul_assoc (A * A) (B - A) (B - A), hsq, Int.mul_add, Int.mul_sub, Int.add_mul, Int.sub_mul]
      have r1 : A * A * (B * B) * (B * B * B * B) = m2 := by dsimp [m2]; ac_rfl
      have r2 : A * A * (2 * (A * B)) * (B * B * B * B) = 2 * m3 := by dsimp [m3]; ac_rfl
      have r3 : A * A * (A * A) * (B * B * B * B) = m4 := by dsimp [m4]; ac_rfl
      rw [r1, r2, r3]
    rw [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, tR]; omega
  · simp only [heq, ↓reduceIte]
    -- Since `[i, j] ≠ [k, l]` with `i < j` and `k < l`, either `i ∉ [k, l]` or `j ∉ [k, l]`!
    have hnot : i ∉ ([k, l] : List Nat) ∨ j ∉ ([k, l] : List Nat) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    rcases hnot with hi | hj
    · exact evalPsi_pBern_factor_two a b (by omega) [k, l] hi (by rw [setCard_two]; split <;> omega)
    · have hsw : evalPsi (a : Int) (b : Int) (pBern a b) [i, j] [k, l] =
                 evalPsi (a : Int) (b : Int) (pBern a b) [j, i] [k, l] := by
        unfold evalPsi psiExpand
        simp only [List.map_cons, List.map_nil, bSum, List.cons_append, List.nil_append, Int.add_zero]
        have h1 : ∀ V, pBern a b (i :: j :: V) = pBern a b (j :: i :: V) := fun V =>
          pBern_set_invariant a b (by intro x; simp [or_left_comm])
        simp only [h1]; omega
      rw [hsw]
      exact evalPsi_pBern_factor_two a b (by omega) [k, l] hj (by rw [setCard_two]; split <;> omega)

/-! ### 6. Exact Evaluation of `evalPsi delta3AP` (Including Exact Quadruple Cancellation!) -/

theorem evalPsi_delta_nil_left (a b : Nat) (T : List Nat) (hT : setCard T ≤ 2) :
    evalPsi (a : Int) (b : Int) (delta3AP a b) [] T = 0 := by
  unfold evalPsi psiExpand
  simp only [List.map_cons, List.map_nil, bSum, List.nil_append, Int.add_zero]
  refine bSum_map_zero_of_all _ _ (fun kv hkv => ?_)
  have hc : setCard kv.1 ≤ 2 := by
    cases T with
    | nil => simp at hkv; rcases hkv with rfl; simp [setCard, dedupNat]
    | cons t1 ts =>
      cases ts with
      | nil => simp at hkv; rcases hkv with rfl | rfl <;> simp [setCard, dedupNat]
      | cons t2 ts2 =>
        cases ts2 with
        | nil =>
          simp at hkv
          rcases hkv with rfl | rfl | rfl | rfl
          · rw [setCard_two]; split <;> omega
          · simp [setCard, dedupNat]
          · simp [setCard, dedupNat]
          · simp [setCard, dedupNat]
        | cons _ _ => simp at hkv
  rw [delta3AP_of_card_le2 a b hc, Int.mul_zero]

theorem evalPsi_delta_nil_right (a b : Nat) (S : List Nat) (hS : setCard S ≤ 2) :
    evalPsi (a : Int) (b : Int) (delta3AP a b) S [] = 0 := by
  rw [evalPsi_symm _ _ _ (fun _ _ h => delta3AP_set_invariant a b h)]
  exact evalPsi_delta_nil_left a b S hS

theorem evalPsi_delta_one_one (a b i j : Nat) :
    evalPsi (a : Int) (b : Int) (delta3AP a b) [i] [j] = 0 := by
  unfold evalPsi psiExpand
  simp only [List.map_cons, List.map_nil, bSum, List.singleton_append, List.nil_append, Int.add_zero]
  rw [delta3AP_of_card_le2 a b (by rw [setCard_two]; split <;> omega),
      delta3AP_of_card_le2 a b (by rw [setCard_one]; omega),
      delta3AP_of_card_le2 a b (by rw [setCard_one]; omega),
      delta3AP_of_card_le2 a b (by rw [setCard_nil]; omega)]
  simp

theorem evalPsi_delta_one_two (a b u : Nat) {v w : Nat} (hvw : v < w) :
    evalPsi (a : Int) (b : Int) (delta3AP a b) [u] [v, w] =
      if is3APTripleBool u v w then (a : Int) * a * a * ((b : Int) * b * b * b) else 0 := by
  unfold evalPsi psiExpand
  simp only [List.map_cons, List.map_nil, bSum, List.singleton_append, List.nil_append, Int.add_zero,
             delta3AP_nil, delta3AP_one, delta3AP_two]
  simp only [Int.mul_zero, Int.add_zero]
  by_cases huv : u = v
  · subst huv
    have hbf : is3APTripleBool u u w = false := by unfold is3APTripleBool; simp
    rw [hbf]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hc : setCard [u, u, w] ≤ 2 := by
      rw [setCard_eq_of_mem_iff (V := [u, w]) (by intro x; simp), setCard_two]; split <;> omega
    rw [delta3AP_of_card_le2 a b hc, Int.mul_zero]
  · by_cases huw : u = w
    · subst huw
      have hbf : is3APTripleBool u v u = false := by unfold is3APTripleBool; simp
      rw [hbf]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hc : setCard [u, v, u] ≤ 2 := by
        rw [setCard_eq_of_mem_iff (V := [u, v]) (by intro x; simp [or_comm]), setCard_two]; split <;> omega
      rw [delta3AP_of_card_le2 a b hc, Int.mul_zero]
    · rw [delta3AP_three a b huv huw (by omega)]
      cases is3APTripleBool u v w
      · simp
      · simp only [↓reduceIte]; ac_rfl

theorem evalPsi_delta_two_one (a b : Nat) {v w : Nat} (hvw : v < w) (u : Nat) :
    evalPsi (a : Int) (b : Int) (delta3AP a b) [v, w] [u] =
      if is3APTripleBool u v w then (a : Int) * a * a * ((b : Int) * b * b * b) else 0 := by
  rw [evalPsi_symm _ _ _ (fun _ _ h => delta3AP_set_invariant a b h)]
  exact evalPsi_delta_one_two a b u hvw

/-- Helper for overlapping `(2, 2)` pairs sharing one element `v`, with distinct `u, v, w`. -/
private theorem evalPsi_delta_overlap_core (a b : Nat) {u v w : Nat}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    evalPsi (a : Int) (b : Int) (delta3AP a b) [u, v] [v, w] =
      if is3APTripleBool u v w then (a : Int) * a * a * ((b : Int) - 2 * a) * ((b : Int) * b * b * b) else 0 := by
  unfold evalPsi psiExpand
  simp only [List.map_cons, List.map_nil, bSum, List.cons_append, List.nil_append, Int.add_zero]
  have d_uvvw : delta3AP a b [u, v, v, w] = delta3AP a b [u, v, w] :=
    delta3AP_set_invariant a b (by intro x; simp [or_comm])
  have d_uvv : delta3AP a b [u, v, v] = 0 :=
    delta3AP_of_card_le2 a b (by rw [setCard_eq_of_mem_iff (V := [u, v]) (by intro x; simp), setCard_two]; split <;> omega)
  have d_vvw : delta3AP a b [v, v, w] = 0 :=
    delta3AP_of_card_le2 a b (by rw [setCard_eq_of_mem_iff (V := [v, w]) (by intro x; simp), setCard_two]; split <;> omega)
  simp only [d_uvvw, d_uvv, d_vvw, delta3AP_nil, delta3AP_one, delta3AP_two]
  have d_uvw := delta3AP_three a b huv huw hvw
  have d_uwv : delta3AP a b [u, v, w] = if is3APTripleBool u v w then (a : Int) * a * a * b else 0 := d_uvw
  rw [d_uwv]
  cases is3APTripleBool u v w
  · simp
  · simp only [↓reduceIte, Int.mul_zero, Int.add_zero, Int.zero_add]
    let A : Int := a
    let B : Int := b
    change B * B * (B * B) * (A * A * A * B) + B * B * -(A * B) * (A * A * A * B) +
           -(A * B) * (B * B) * (A * A * A * B) =
           A * A * A * (B - 2 * A) * (B * B * B * B)
    have e1 : B * B * (B * B) * (A * A * A * B) = A * A * A * B * (B * B * B * B) := by ac_rfl
    have e2 : B * B * -(A * B) * (A * A * A * B) = -(A * A * A * A * (B * B * B * B)) := by
      rw [Int.mul_neg, Int.neg_mul]; congr 1; ac_rfl
    have e3 : -(A * B) * (B * B) * (A * A * A * B) = -(A * A * A * A * (B * B * B * B)) := by
      rw [Int.neg_mul, Int.neg_mul]; congr 1; ac_rfl
    have eR : A * A * A * (B - 2 * A) * (B * B * B * B) =
        A * A * A * B * (B * B * B * B) - 2 * (A * A * A * A * (B * B * B * B)) := by
      rw [Int.mul_sub, Int.sub_mul]
      congr 1; ac_rfl
    rw [e1, e2, e3, eR]; omega

/-- Counting 3-APs inside a 4-element set `{w, x, y, z}` with all 4 distinct! -/
def count3AP4 (w x y z : Nat) : Nat :=
  (if is3APTripleBool w x y then 1 else 0) +
  (if is3APTripleBool w x z then 1 else 0) +
  (if is3APTripleBool w y z then 1 else 0) +
  (if is3APTripleBool x y z then 1 else 0)

/-- No 4 distinct natural numbers can contain 3 or more 3-APs! -/
theorem count3AP4_le_two {w x y z : Nat}
    (_hwx : w ≠ x) (_hwy : w ≠ y) (_hwz : w ≠ z) (_hxy : x ≠ y) (_hxz : x ≠ z) (_hyz : y ≠ z) :
    count3AP4 w x y z ≤ 2 := by
  unfold count3AP4
  cases h1 : is3APTripleBool w x y <;>
  cases h2 : is3APTripleBool w x z <;>
  cases h3 : is3APTripleBool w y z <;>
  cases h4 : is3APTripleBool x y z <;>
  try (simp; done)
  all_goals
    try (have p1 := (is3APTripleBool_eq_true_iff w x y).mp h1; unfold Is3APTriple at p1)
    try (have p2 := (is3APTripleBool_eq_true_iff w x z).mp h2; unfold Is3APTriple at p2)
    try (have p3 := (is3APTripleBool_eq_true_iff w y z).mp h3; unfold Is3APTriple at p3)
    try (have p4 := (is3APTripleBool_eq_true_iff x y z).mp h4; unfold Is3APTriple at p4)
    omega

private theorem has3AP_four_iff {w x y z : Nat}
    (hwx : w ≠ x) (hwy : w ≠ y) (hwz : w ≠ z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Has3AP [w, x, y, z] ↔ count3AP4 w x y z ≥ 1 := by
  unfold count3AP4
  constructor
  · intro ⟨u, v, t, hu, hv, ht, huv, hvt, hut, hsum⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv ht
    have htri : Is3APTriple w x y ∨ Is3APTriple w x z ∨ Is3APTriple w y z ∨ Is3APTriple x y z := by
      rcases hu with rfl | rfl | rfl | rfl <;>
      rcases hv with rfl | rfl | rfl | rfl <;>
      rcases ht with rfl | rfl | rfl | rfl <;>
      first
      | exact False.elim (huv rfl)
      | exact False.elim (hvt rfl)
      | exact False.elim (hut rfl)
      | (left; exact ⟨hwx, hxy, hwy, by omega⟩)
      | (right; left; exact ⟨hwx, hxz, hwz, by omega⟩)
      | (right; right; left; exact ⟨hwy, hyz, hwz, by omega⟩)
      | (right; right; right; exact ⟨hxy, hyz, hxz, by omega⟩)
    rcases htri with h | h | h | h
    · rw [(is3APTripleBool_eq_true_iff _ _ _).mpr h]; simp only [↓reduceIte]; omega
    · rw [(is3APTripleBool_eq_true_iff _ _ _).mpr h]; simp only [↓reduceIte]; omega
    · rw [(is3APTripleBool_eq_true_iff _ _ _).mpr h]; simp only [↓reduceIte]; omega
    · rw [(is3APTripleBool_eq_true_iff _ _ _).mpr h]; simp only [↓reduceIte]; omega
  · intro hc
    cases h1 : is3APTripleBool w x y
    · cases h2 : is3APTripleBool w x z
      · cases h3 : is3APTripleBool w y z
        · cases h4 : is3APTripleBool x y z
          · simp [h1, h2, h3, h4] at hc
          · exact ⟨x, y, z, by simp, by simp, by simp, (is3APTripleBool_eq_true_iff _ _ _).mp h4⟩
        · exact ⟨w, y, z, by simp, by simp, by simp, (is3APTripleBool_eq_true_iff _ _ _).mp h3⟩
      · exact ⟨w, x, z, by simp, by simp, by simp, (is3APTripleBool_eq_true_iff _ _ _).mp h2⟩
    · exact ⟨w, x, y, by simp, by simp, by simp, (is3APTripleBool_eq_true_iff _ _ _).mp h1⟩

/-- THE QUADRUPLE CANCELLATION MIRACLE:
    For any 4 distinct elements `i, j, k, l`, ALL single-3-AP quadruples cancel IDENTICALLY (`0`),
    and ONLY double-3-AP quadruples (`count3AP4 = 2`) survive with value `-a^4 b^4`! -/
theorem evalPsi_delta_disjoint_four (a b : Nat) {i j k l : Nat}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    evalPsi (a : Int) (b : Int) (delta3AP a b) [i, j] [k, l] =
      if count3AP4 i j k l == 2 then -((a : Int) * a * a * a * ((b : Int) * b * b * b)) else 0 := by
  unfold evalPsi psiExpand
  simp only [List.map_cons, List.map_nil, bSum, List.cons_append, List.nil_append, Int.add_zero,
             delta3AP_nil, delta3AP_one, delta3AP_two]
  simp only [Int.mul_zero, Int.add_zero]
  have d4 : delta3AP a b [i, j, k, l] =
      if decide (count3AP4 i j k l ≥ 1) then (a : Int) * a * a * a else 0 := by
    unfold delta3AP
    rw [setCard_four hij hik hil hjk hjl hkl]
    have heq : has3APBool [i, j, k, l] = decide (count3AP4 i j k l ≥ 1) := by
      cases h1 : has3APBool [i, j, k, l] <;> cases h2 : decide (count3AP4 i j k l ≥ 1)
      · rfl
      · exfalso
        have := (has3AP_four_iff hij hik hil hjk hjl hkl).mpr (of_decide_eq_true h2)
        have := (has3APBool_eq_true_iff _).mpr this
        rw [h1] at this; exact Bool.noConfusion this
      · exfalso
        have := (has3AP_four_iff hij hik hil hjk hjl hkl).mp ((has3APBool_eq_true_iff _).mp h1)
        have := decide_eq_true this
        rw [h2] at this; exact Bool.noConfusion this
      · rfl
    rw [heq]
    cases decide (count3AP4 i j k l ≥ 1)
    · simp
    · simp [Nat.pow_succ]
  rw [d4, delta3AP_three a b hij hik hjk, delta3AP_three a b hij hil hjl,
      delta3AP_three a b hik hil hkl, delta3AP_three a b hjk hjl hkl]
  have hle2 := count3AP4_le_two hij hik hil hjk hjl hkl
  have c4 : (b : Int) * b * ((b : Int) * b) * ((a : Int) * a * a * a) =
      (a : Int) * a * a * a * ((b : Int) * b * b * b) := by ac_rfl
  have c3a : (b : Int) * b * -((a : Int) * b) * ((a : Int) * a * a * b) =
      -((a : Int) * a * a * a * ((b : Int) * b * b * b)) := by rw [Int.mul_neg, Int.neg_mul]; congr 1; ac_rfl
  have c3b : -((a : Int) * b) * ((b : Int) * b) * ((a : Int) * a * a * b) =
      -((a : Int) * a * a * a * ((b : Int) * b * b * b)) := by rw [Int.neg_mul, Int.neg_mul]; congr 1; ac_rfl
  unfold count3AP4 at hle2 ⊢
  cases h1 : is3APTripleBool i j k <;>
  cases h2 : is3APTripleBool i j l <;>
  cases h3 : is3APTripleBool i k l <;>
  cases h4 : is3APTripleBool j k l <;>
  simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte, Int.mul_zero, Int.add_zero, Int.zero_add] at hle2 ⊢
  all_goals
    first
    | omega
    | (split <;> split <;>
       (first
        | (exfalso; simp_all; done)
        | ((try simp only [Int.mul_zero]); (try rw [c4]); (try rw [c3a]); (try rw [c3b]); (try omega); done)))

/-- Unified `(2, 2)` classification of `evalPsi delta3AP [i, j] [k, l]` for `i < j, k < l`. -/
def isOverlap3AP (i j k l : Nat) : Bool :=
  (i == k && j != l && is3APTripleBool j i l) ||
  (i == l && j != k && is3APTripleBool j i k) ||
  (j == k && i != l && is3APTripleBool i j l) ||
  (j == l && i != k && is3APTripleBool i j k)

def isDisjointDouble3AP (i j k l : Nat) : Bool :=
  (i != k) && (i != l) && (j != k) && (j != l) && (count3AP4 i j k l == 2)

theorem evalPsi_delta_two_two (a b : Nat) {i j k l : Nat} (hij : i < j) (hkl : k < l) :
    evalPsi (a : Int) (b : Int) (delta3AP a b) [i, j] [k, l] =
      if isOverlap3AP i j k l then
        (a : Int) * a * a * ((b : Int) - 2 * a) * ((b : Int) * b * b * b)
      else if isDisjointDouble3AP i j k l then
        -((a : Int) * a * a * a * ((b : Int) * b * b * b))
      else 0 := by
  have hswap : ∀ u v w t : Nat,
      evalPsi (a : Int) (b : Int) (delta3AP a b) [u, v] [w, t] =
      evalPsi (a : Int) (b : Int) (delta3AP a b) [v, u] [w, t] := by
    intro u v w t
    unfold evalPsi psiExpand
    simp only [List.map_cons, List.map_nil, bSum, List.cons_append, List.nil_append, Int.add_zero]
    have h1 : ∀ V, delta3AP a b (u :: v :: V) = delta3AP a b (v :: u :: V) := fun V =>
      delta3AP_set_invariant a b (by intro x; simp [or_left_comm])
    simp only [h1]; omega
  have hswapR : ∀ u v w t : Nat,
      evalPsi (a : Int) (b : Int) (delta3AP a b) [u, v] [w, t] =
      evalPsi (a : Int) (b : Int) (delta3AP a b) [u, v] [t, w] := by
    intro u v w t
    rw [evalPsi_symm _ _ _ (fun _ _ h => delta3AP_set_invariant a b h), hswap w t u v,
        evalPsi_symm _ _ _ (fun _ _ h => delta3AP_set_invariant a b h)]
  by_cases hik : i = k
  · subst hik
    by_cases hjl : j = l
    · subst hjl
      have ho : isOverlap3AP i j i j = false := by unfold isOverlap3AP; simp; omega
      have hd : isDisjointDouble3AP i j i j = false := by unfold isDisjointDouble3AP; simp
      rw [ho, hd]; simp only [Bool.false_eq_true, ↓reduceIte]
      unfold evalPsi psiExpand
      refine bSum_map_zero_of_all _ _ (fun kv1 hkv1 => ?_)
      refine bSum_map_zero_of_all _ _ (fun kv2 hkv2 => ?_)
      have hsub : ∀ x ∈ kv1.1 ++ kv2.1, x ∈ ([i, j] : List Nat) := by
        intro x hx
        simp only [List.mem_append] at hx
        rcases hx with h1 | h2
        · simp at hkv1
          rcases hkv1 with rfl | rfl | rfl | rfl <;> simp at h1 ⊢ <;> omega
        · simp at hkv2
          rcases hkv2 with rfl | rfl | rfl | rfl <;> simp at h2 ⊢ <;> omega
      have hc : setCard (kv1.1 ++ kv2.1) ≤ 2 := by
        have hle := bSum_const_le_of_sublist_nodup (dedupNat (kv1.1 ++ kv2.1)) [i, j]
          (nodup_dedupNat _) (fun x hx => hsub x ((mem_dedupNat _ x).mp hx))
        unfold setCard; simp at hle; exact hle
      rw [delta3AP_of_card_le2 a b hc, Int.mul_zero]
    · have ho : isOverlap3AP i j i l = is3APTripleBool j i l := by
        unfold isOverlap3AP
        have h1 : (i == l) = false := beq_false_of_ne (by omega)
        have h2 : (j == i) = false := beq_false_of_ne (by omega)
        have h3 : (j == l) = false := beq_false_of_ne hjl
        simp [h1, h2, h3, hjl]
      have hd : isDisjointDouble3AP i j i l = false := by unfold isDisjointDouble3AP; simp
      rw [ho, hd, hswap i j i l, evalPsi_delta_overlap_core a b (by omega) hjl (by omega)]
      cases is3APTripleBool j i l <;> simp
  · by_cases hil : i = l
    · subst hil
      have ho : isOverlap3AP i j k i = is3APTripleBool j i k := by
        unfold isOverlap3AP
        have h1 : (i == k) = false := beq_false_of_ne (by omega)
        have h2 : (j == k) = false := beq_false_of_ne (by omega)
        have h3 : (j == i) = false := beq_false_of_ne (by omega)
        simp [h1, h2, h3]; omega
      have hd : isDisjointDouble3AP i j k i = false := by unfold isDisjointDouble3AP; simp
      rw [ho, hd, hswap i j k i, hswapR j i k i, evalPsi_delta_overlap_core a b (by omega) (by omega) (by omega)]
      cases is3APTripleBool j i k <;> simp
    · by_cases hjk : j = k
      · subst hjk
        have ho : isOverlap3AP i j j l = is3APTripleBool i j l := by
          unfold isOverlap3AP
          have h1 : (i == j) = false := beq_false_of_ne (by omega)
          have h2 : (i == l) = false := beq_false_of_ne (by omega)
          have h3 : (j == l) = false := beq_false_of_ne (by omega)
          simp [h1, h2, h3]; omega
        have hd : isDisjointDouble3AP i j j l = false := by unfold isDisjointDouble3AP; simp
        rw [ho, hd, evalPsi_delta_overlap_core a b (by omega) (by omega) (by omega)]
        cases is3APTripleBool i j l <;> simp
      · by_cases hjl : j = l
        · subst hjl
          have ho : isOverlap3AP i j k j = is3APTripleBool i j k := by
            unfold isOverlap3AP
            have h1 : (i == k) = false := beq_false_of_ne hik
            have h2 : (i == j) = false := beq_false_of_ne (by omega)
            have h3 : (j == k) = false := beq_false_of_ne hjk
            simp [h1, h2, h3, hik]
          have hd : isDisjointDouble3AP i j k j = false := by unfold isDisjointDouble3AP; simp
          rw [ho, hd, hswapR i j k j, evalPsi_delta_overlap_core a b (by omega) hik (by omega)]
          cases is3APTripleBool i j k <;> simp
        · -- Disjoint 4-element case!
          have ho : isOverlap3AP i j k l = false := by
            unfold isOverlap3AP
            simp [beq_false_of_ne hik, beq_false_of_ne hil, beq_false_of_ne hjk, beq_false_of_ne hjl]
          have hd : isDisjointDouble3AP i j k l = (count3AP4 i j k l == 2) := by
            unfold isDisjointDouble3AP
            simp [hik, hil, hjk, hjl]
          rw [ho, hd]; simp only [Bool.false_eq_true, ↓reduceIte]
          exact evalPsi_delta_disjoint_four a b (by omega) hik hil hjk hjl (by omega)

/-! ### 7. The Four Universal Combinatorial Degree Bounds (for ALL `N ≥ 1`) -/

/-- Cleaner version of Bound 1 explicitly taking `u < N`. -/
theorem deg1_3ap_le_of_lt {N u : Nat} (hu : u < N) :
    ((pairsNat N).filter (fun p => is3APTripleBool u p.1 p.2)).length ≤ N := by
  let S := (pairsNat N).filter (fun p => is3APTripleBool u p.1 p.2)
  have hSnd : S.Nodup := (nodup_pairsNat N).filter _
  let S1 := S.filter (fun p => decide (u < p.1))
  let S2 := S.filter (fun p => decide (p.2 < u))
  let S3 := S.filter (fun p => decide (p.1 < u ∧ u < p.2))
  have hpart : S.length ≤ S1.length + S2.length + S3.length := by
    have hsub : ∀ p ∈ S, p ∈ S1 ++ S2 ++ S3 := by
      intro p hp
      have hmem := List.mem_filter.mp hp
      have hlt := (mem_pairsNat.mp hmem.1).1
      have hap := (is3APTripleBool_eq_true_iff u p.1 p.2).mp hmem.2
      have hne1 : u ≠ p.1 := hap.1
      have hne2 : u ≠ p.2 := hap.2.2.1
      simp only [List.mem_append, S1, S2, S3, List.mem_filter, decide_eq_true_eq]
      by_cases h1 : u < p.1
      · left; left; exact ⟨hp, h1⟩
      · by_cases h2 : p.2 < u
        · left; right; exact ⟨hp, h2⟩
        · right; exact ⟨hp, by omega, by omega⟩
    have hle := bSum_const_le_of_sublist_nodup S (S1 ++ S2 ++ S3) hSnd hsub
    simp only [List.length_append] at hle; exact hle
  have hS1 : S1.length ≤ (N - u) / 2 := by
    let f1 : Nat × Nat → Nat := fun p => p.1 - u - 1
    have hnd1 : (S1.map f1).Nodup := by
      refine nodup_map_on ?_ (hSnd.filter _)
      intro p hp q hq hfeq
      have hp' := List.mem_filter.mp hp; have hq' := List.mem_filter.mp hq
      have hpS := List.mem_filter.mp hp'.1; have hqS := List.mem_filter.mp hq'.1
      have hp_lt := (mem_pairsNat.mp hpS.1).1; have hq_lt := (mem_pairsNat.mp hqS.1).1
      have hp_ap := (is3APTripleBool_eq_true_iff u p.1 p.2).mp hpS.2
      have hq_ap := (is3APTripleBool_eq_true_iff u q.1 q.2).mp hqS.2
      have hp_u : u < p.1 := of_decide_eq_true hp'.2; have hq_u : u < q.1 := of_decide_eq_true hq'.2
      rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩; simp only [f1] at hfeq
      have heq1 : p1 = q1 := by omega
      have heq2 : p2 = q2 := by unfold Is3APTriple at hp_ap hq_ap; omega
      rw [heq1, heq2]
    have hsub1 : ∀ x ∈ S1.map f1, x ∈ List.range ((N - u) / 2) := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
      have hp' := List.mem_filter.mp hp; have hpS := List.mem_filter.mp hp'.1
      have ⟨hp_lt, hpN⟩ := mem_pairsNat.mp hpS.1
      have hp_ap := (is3APTripleBool_eq_true_iff u p.1 p.2).mp hpS.2
      have hp_u : u < p.1 := of_decide_eq_true hp'.2
      rw [List.mem_range]; simp only [f1]; unfold Is3APTriple at hp_ap; omega
    have hle := bSum_const_le_of_sublist_nodup (S1.map f1) (List.range ((N - u) / 2)) hnd1 hsub1
    simp only [List.length_map, List.length_range] at hle; exact hle
  have hS2 : S2.length ≤ u / 2 := by
    let f2 : Nat × Nat → Nat := fun p => u - p.2 - 1
    have hnd2 : (S2.map f2).Nodup := by
      refine nodup_map_on ?_ (hSnd.filter _)
      intro p hp q hq hfeq
      have hp' := List.mem_filter.mp hp; have hq' := List.mem_filter.mp hq
      have hpS := List.mem_filter.mp hp'.1; have hqS := List.mem_filter.mp hq'.1
      have hp_lt := (mem_pairsNat.mp hpS.1).1; have hq_lt := (mem_pairsNat.mp hqS.1).1
      have hp_ap := (is3APTripleBool_eq_true_iff u p.1 p.2).mp hpS.2
      have hq_ap := (is3APTripleBool_eq_true_iff u q.1 q.2).mp hqS.2
      have hp_u : p.2 < u := of_decide_eq_true hp'.2; have hq_u : q.2 < u := of_decide_eq_true hq'.2
      rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩; simp only [f2] at hfeq
      have heq2 : p2 = q2 := by omega
      have heq1 : p1 = q1 := by unfold Is3APTriple at hp_ap hq_ap; omega
      rw [heq1, heq2]
    have hsub2 : ∀ x ∈ S2.map f2, x ∈ List.range (u / 2) := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
      have hp' := List.mem_filter.mp hp; have hpS := List.mem_filter.mp hp'.1
      have ⟨hp_lt, _⟩ := mem_pairsNat.mp hpS.1
      have hp_ap := (is3APTripleBool_eq_true_iff u p.1 p.2).mp hpS.2
      have hp_u : p.2 < u := of_decide_eq_true hp'.2
      rw [List.mem_range]; simp only [f2]; unfold Is3APTriple at hp_ap; omega
    have hle := bSum_const_le_of_sublist_nodup (S2.map f2) (List.range (u / 2)) hnd2 hsub2
    simp only [List.length_map, List.length_range] at hle; exact hle
  have hS3 : S3.length ≤ min u (N - u) := by
    let f3 : Nat × Nat → Nat := fun p => u - p.1 - 1
    have hnd3 : (S3.map f3).Nodup := by
      refine nodup_map_on ?_ (hSnd.filter _)
      intro p hp q hq hfeq
      have hp' := List.mem_filter.mp hp; have hq' := List.mem_filter.mp hq
      have hpS := List.mem_filter.mp hp'.1; have hqS := List.mem_filter.mp hq'.1
      have hp_ap := (is3APTripleBool_eq_true_iff u p.1 p.2).mp hpS.2
      have hq_ap := (is3APTripleBool_eq_true_iff u q.1 q.2).mp hqS.2
      have ⟨hp1, hp2⟩ := of_decide_eq_true hp'.2; have ⟨hq1, hq2⟩ := of_decide_eq_true hq'.2
      rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩; simp only [f3] at hfeq
      have heq1 : p1 = q1 := by omega
      have heq2 : p2 = q2 := by unfold Is3APTriple at hp_ap hq_ap; omega
      rw [heq1, heq2]
    have hsub3 : ∀ x ∈ S3.map f3, x ∈ List.range (min u (N - u)) := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
      have hp' := List.mem_filter.mp hp; have hpS := List.mem_filter.mp hp'.1
      have ⟨_, hpN⟩ := mem_pairsNat.mp hpS.1
      have hp_ap := (is3APTripleBool_eq_true_iff u p.1 p.2).mp hpS.2
      have ⟨hp1, hp2⟩ := of_decide_eq_true hp'.2
      rw [List.mem_range]; simp only [f3]; unfold Is3APTriple at hp_ap; omega
    have hle := bSum_const_le_of_sublist_nodup (S3.map f3) (List.range (min u (N - u))) hnd3 hsub3
    simp only [List.length_map, List.length_range] at hle; exact hle
  change S.length ≤ N
  omega

/-- Bound 2: For any fixed pair `(v, w)` with `v < w`, at most 3 elements `u < N` form a 3-AP with `{v, w}`. -/
theorem deg2_3ap_le (N v w : Nat) :
    ((List.range N).filter (fun u => is3APTripleBool u v w)).length ≤ 3 := by
  let C : List Nat := [2 * v - w, 2 * w - v, (v + w) / 2]
  have hsub : ∀ u ∈ (List.range N).filter (fun u => is3APTripleBool u v w), u ∈ C := by
    intro u hu
    have hmem := List.mem_filter.mp hu
    have hap := (is3APTripleBool_eq_true_iff u v w).mp hmem.2
    unfold Is3APTriple at hap
    simp only [C, List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hle := bSum_const_le_of_sublist_nodup _ C (List.nodup_range.filter _) hsub
  simp [C] at hle
  exact hle

/-- Helper: canonical ordered pair `(min a b, max a b)`. -/
def ordPair (a b : Nat) : Nat × Nat := if a < b then (a, b) else (b, a)

/-- Bound 3: For any fixed pair `(i, j)` with `i < j`, at most 6 overlapping pairs `(k, l)`
    satisfy `isOverlap3AP i j k l = true`! -/
theorem deg_overlap_3ap_le (N i j : Nat) (hij : i < j) :
    ((pairsNat N).filter (fun q => isOverlap3AP i j q.1 q.2)).length ≤ 6 := by
  let u1 := 2 * i - j
  let u2 := 2 * j - i
  let u3 := (i + j) / 2
  let C : List (Nat × Nat) :=
    [ordPair i u1, ordPair i u2, ordPair i u3,
     ordPair j u1, ordPair j u2, ordPair j u3]
  have hsub : ∀ q ∈ (pairsNat N).filter (fun q => isOverlap3AP i j q.1 q.2), q ∈ C := by
    intro ⟨k, l⟩ hq
    have hmem := List.mem_filter.mp hq
    have hkl : k < l := (mem_pairsNat.mp hmem.1).1
    have ho := hmem.2
    unfold isOverlap3AP at ho
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
               is3APTripleBool_eq_true_iff] at ho
    simp only [C, ordPair, u1, u2, u3, List.mem_cons, List.not_mem_nil, or_false]
    rcases ho with (((⟨⟨rfl, _⟩, hap⟩ | ⟨⟨rfl, _⟩, hap⟩) | ⟨⟨rfl, _⟩, hap⟩) | ⟨⟨rfl, _⟩, hap⟩)
    · unfold Is3APTriple at hap
      rcases hap.2.2.2 with h | h | h
      · left; split <;> (ext <;> omega)
      · right; right; left; split <;> (ext <;> omega)
      · right; left; split <;> (ext <;> omega)
    · unfold Is3APTriple at hap
      rcases hap.2.2.2 with h | h | h
      · left; split <;> (ext <;> omega)
      · right; right; left; split <;> (ext <;> omega)
      · right; left; split <;> (ext <;> omega)
    · unfold Is3APTriple at hap
      rcases hap.2.2.2 with h | h | h
      · right; right; right; right; left; split <;> (ext <;> omega)
      · right; right; right; right; right; split <;> (ext <;> omega)
      · right; right; right; left; split <;> (ext <;> omega)
    · unfold Is3APTriple at hap
      rcases hap.2.2.2 with h | h | h
      · right; right; right; right; left; split <;> (ext <;> omega)
      · right; right; right; right; right; split <;> (ext <;> omega)
      · right; right; right; left; split <;> (ext <;> omega)
  have hle := bSum_const_le_of_sublist_nodup _ C ((nodup_pairsNat N).filter _) hsub
  simp [C] at hle
  exact hle

/-- Explicit 18-element list of all possible disjoint double-3-AP partners `(k, l)` (`k < l`)
    for a fixed pair `(i, j)` (`i < j`), covering all 6 slot assignments across the 3 exact
    double-3-AP affine shapes (`1:1:1`, `1:1:2`, `2:1:1`). -/
def doubleAPCandidates (i j : Nat) : List (Nat × Nat) :=
  let d := j - i
  let d2 := d / 2
  let d3 := d / 3
  let d4 := d / 4
  [ -- Shape A (1:1:1)
    (i + 2 * d, i + 3 * d),
    (i + d2, i + 3 * d2),
    (i + d3, i + 2 * d3),
    (i - d, i + 2 * d),
    (i - d2, i + d2),
    (i - 2 * d, i - d),
    -- Shape B (1:1:2)
    (i + 2 * d, i + 4 * d),
    (i + d2, i + 4 * d2),
    (i + d4, i + 2 * d4),
    (i - d, i + 3 * d),
    (i - d3, i + d3),
    (i - 2 * d2, i - d2),
    -- Shape C (2:1:1)
    (i + 3 * d2, i + 4 * d2),
    (i + 2 * d3, i + 4 * d3),
    (i + 2 * d4, i + 3 * d4),
    (i - 2 * d, i + 2 * d),
    (i - 2 * d2, i + d2),
    (i - 3 * d, i - d) ]

/-- Classification of any sorted 4-tuple `w1 < w2 < w3 < w4` containing `≥ 2` 3-APs:
    its gap tuple `(w2 - w1, w3 - w2, w4 - w3)` MUST be `(δ, δ, δ)`, `(δ, δ, 2δ)`, or `(2δ, δ, δ)`! -/
private theorem sorted_double_3ap_shapes {w1 w2 w3 w4 : Nat}
    (h12 : w1 < w2) (h23 : w2 < w3) (h34 : w3 < w4)
    (hc : count3AP4 w1 w2 w3 w4 = 2) :
    (w2 - w1 = w3 - w2 ∧ w3 - w2 = w4 - w3) ∨
    (w2 - w1 = w3 - w2 ∧ w4 - w3 = 2 * (w2 - w1)) ∨
    (w3 - w2 = w4 - w3 ∧ w2 - w1 = 2 * (w3 - w2)) := by
  unfold count3AP4 at hc
  cases b1 : is3APTripleBool w1 w2 w3 <;>
  cases b2 : is3APTripleBool w1 w2 w4 <;>
  cases b3 : is3APTripleBool w1 w3 w4 <;>
  cases b4 : is3APTripleBool w2 w3 w4 <;>
  simp only [b1, b2, b3, b4, Bool.false_eq_true, ↓reduceIte] at hc
  all_goals
    first
    | (exfalso; omega)
    | (try (have p1 := (is3APTripleBool_eq_true_iff w1 w2 w3).mp b1; unfold Is3APTriple at p1);
       try (have p2 := (is3APTripleBool_eq_true_iff w1 w2 w4).mp b2; unfold Is3APTriple at p2);
       try (have p3 := (is3APTripleBool_eq_true_iff w1 w3 w4).mp b3; unfold Is3APTriple at p3);
       try (have p4 := (is3APTripleBool_eq_true_iff w2 w3 w4).mp b4; unfold Is3APTriple at p4);
       omega)

/-- Invariance of `count3AP4` under swapping any two adjacent arguments. -/
private theorem is3APTripleBool_comm12 (a b c : Nat) :
    is3APTripleBool a b c = is3APTripleBool b a c := by
  cases h1 : is3APTripleBool a b c <;> cases h2 : is3APTripleBool b a c
  · rfl
  · exfalso
    have p := (is3APTripleBool_eq_true_iff b a c).mp h2; unfold Is3APTriple at p
    have q : Is3APTriple a b c := ⟨p.1.symm, p.2.2.1, p.2.1, by omega⟩
    have := (is3APTripleBool_eq_true_iff a b c).mpr q; rw [h1] at this; exact Bool.noConfusion this
  · exfalso
    have p := (is3APTripleBool_eq_true_iff a b c).mp h1; unfold Is3APTriple at p
    have q : Is3APTriple b a c := ⟨p.1.symm, p.2.2.1, p.2.1, by omega⟩
    have := (is3APTripleBool_eq_true_iff b a c).mpr q; rw [h2] at this; exact Bool.noConfusion this
  · rfl

private theorem is3APTripleBool_comm23 (a b c : Nat) :
    is3APTripleBool a b c = is3APTripleBool a c b := by
  cases h1 : is3APTripleBool a b c <;> cases h2 : is3APTripleBool a c b
  · rfl
  · exfalso
    have p := (is3APTripleBool_eq_true_iff a c b).mp h2; unfold Is3APTriple at p
    have q : Is3APTriple a b c := ⟨p.2.2.1, p.2.1.symm, p.1, by omega⟩
    have := (is3APTripleBool_eq_true_iff a b c).mpr q; rw [h1] at this; exact Bool.noConfusion this
  · exfalso
    have p := (is3APTripleBool_eq_true_iff a b c).mp h1; unfold Is3APTriple at p
    have q : Is3APTriple a c b := ⟨p.2.2.1, p.2.1.symm, p.1, by omega⟩
    have := (is3APTripleBool_eq_true_iff a c b).mpr q; rw [h2] at this; exact Bool.noConfusion this
  · rfl

private theorem count3AP4_swap23 (a b c d : Nat) : count3AP4 a b c d = count3AP4 a c b d := by
  unfold count3AP4
  rw [is3APTripleBool_comm23 a b c, is3APTripleBool_comm12 b c d]; omega

private theorem count3AP4_swap12 (a b c d : Nat) : count3AP4 a b c d = count3AP4 b a c d := by
  unfold count3AP4
  rw [is3APTripleBool_comm12 a b c, is3APTripleBool_comm12 a b d]; omega

private theorem count3AP4_swap34 (a b c d : Nat) : count3AP4 a b c d = count3AP4 a b d c := by
  unfold count3AP4
  rw [is3APTripleBool_comm23 a c d, is3APTripleBool_comm23 b c d]; omega

/-- Bound 4: For any fixed pair `(i, j)` with `i < j`, at most 18 disjoint pairs `(k, l)`
    form a double-3-AP quadruple with `{i, j}` — INDEPENDENT OF `N`! -/
theorem deg_double_3ap_le (N i j : Nat) (hij : i < j) :
    ((pairsNat N).filter (fun q => isDisjointDouble3AP i j q.1 q.2)).length ≤ 18 := by
  have hsub : ∀ q ∈ (pairsNat N).filter (fun q => isDisjointDouble3AP i j q.1 q.2),
      q ∈ doubleAPCandidates i j := by
    intro ⟨k, l⟩ hq
    have hmem := List.mem_filter.mp hq
    have hkl : k < l := (mem_pairsNat.mp hmem.1).1
    have hd := hmem.2
    unfold isDisjointDouble3AP at hd
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hd
    obtain ⟨⟨⟨⟨hik, hil⟩, hjk⟩, hjl⟩, hc⟩ := hd
    simp only [doubleAPCandidates, List.mem_cons, List.not_mem_nil, or_false]
    -- There are exactly 6 interleavings of `i < j` and `k < l`:
    -- (1) i < j < k < l, (2) i < k < j < l, (3) i < k < l < j,
    -- (4) k < i < j < l, (5) k < i < l < j, (6) k < l < i < j
    by_cases h1 : j < k
    · -- (1) i < j < k < l
      have hs := sorted_double_3ap_shapes hij h1 hkl hc
      rcases hs with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
      · left; ext <;> omega
      · right; right; right; right; right; right; left; ext <;> omega
      · right; right; right; right; right; right; right; right; right; right; right; right; left; ext <;> omega
    · by_cases h2 : i < k
      · by_cases h3 : j < l
        · -- (2) i < k < j < l
          have hc' : count3AP4 i k j l = 2 := by rw [← count3AP4_swap23]; exact hc
          have hs := sorted_double_3ap_shapes h2 (by omega) h3 hc'
          rcases hs with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
          · right; left; ext <;> omega
          · right; right; right; right; right; right; right; left; ext <;> omega
          · right; right; right; right; right; right; right; right; right; right; right; right; right; left; ext <;> omega
        · -- (3) i < k < l < j
          have hc' : count3AP4 i k l j = 2 := by
            rw [← count3AP4_swap34, ← count3AP4_swap23]; exact hc
          have hs := sorted_double_3ap_shapes h2 hkl (by omega) hc'
          rcases hs with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
          · right; right; left; ext <;> omega
          · right; right; right; right; right; right; right; right; left; ext <;> omega
          · right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; ext <;> omega
      · by_cases h4 : l < i
        · -- (6) k < l < i < j
          have hc' : count3AP4 k l i j = 2 := by
            rw [← count3AP4_swap23 k i l j, ← count3AP4_swap12 i k l j,
                ← count3AP4_swap34 i k j l, ← count3AP4_swap23 i j k l]; exact hc
          have hs := sorted_double_3ap_shapes hkl h4 hij hc'
          rcases hs with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
          · right; right; right; right; right; left; ext <;> omega
          · right; right; right; right; right; right; right; right; right; right; right; left; ext <;> omega
          · right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; ext <;> omega
        · by_cases h5 : j < l
          · -- (4) k < i < j < l
            have hc' : count3AP4 k i j l = 2 := by
              rw [← count3AP4_swap12 i k j l, ← count3AP4_swap23 i j k l]; exact hc
            have hs := sorted_double_3ap_shapes (by omega) hij h5 hc'
            rcases hs with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
            · right; right; right; left; ext <;> omega
            · right; right; right; right; right; right; right; right; right; left; ext <;> omega
            · right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; ext <;> omega
          · -- (5) k < i < l < j
            have hc' : count3AP4 k i l j = 2 := by
              rw [← count3AP4_swap12 i k l j, ← count3AP4_swap34 i k j l, ← count3AP4_swap23 i j k l]; exact hc
            have hs := sorted_double_3ap_shapes (by omega) (by omega) (by omega) hc'
            rcases hs with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
            · right; right; right; right; left; ext <;> omega
            · right; right; right; right; right; right; right; right; right; right; left; ext <;> omega
            · right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; ext <;> omega
  have hle := bSum_const_le_of_sublist_nodup _ (doubleAPCandidates i j) ((nodup_pairsNat N).filter _) hsub
  simp [doubleAPCandidates] at hle
  exact hle

/-! ### 8. Weighted Integer AM-GM & Master PSD Theorem `lasserre2_bernoulli_feasible` -/

/-- Pure integer AM-GM: `2 * |x * y|` bounded by weighted squares. -/
private theorem am_gm_weighted (w1 w2 x y : Int) :
    2 * (w1 * x) * (w2 * y) ≤ w1 * w1 * (x * x) + w2 * w2 * (y * y) := by
  have h : 0 ≤ (w1 * x - w2 * y) * (w1 * x - w2 * y) := int_sq_nonneg _
  have hexp : (w1 * x - w2 * y) * (w1 * x - w2 * y) =
      w1 * w1 * (x * x) - 2 * (w1 * x) * (w2 * y) + w2 * w2 * (y * y) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have e1 : w1 * x * (w1 * x) = w1 * w1 * (x * x) := by ac_rfl
    have e2 : w2 * y * (w2 * y) = w2 * w2 * (y * y) := by ac_rfl
    have e3 : w2 * y * (w1 * x) = w1 * x * (w2 * y) := by ac_rfl
    have e4 : 2 * (w1 * x) * (w2 * y) = 2 * (w1 * x * (w2 * y)) := by ac_rfl
    rw [e1, e2, e3, e4]; omega
  omega

private theorem am_gm_sym (x y : Int) : 2 * (x * y) ≤ x * x + y * y := by
  have h := am_gm_weighted 1 1 x y
  simp only [Int.one_mul] at h
  have e : 2 * x * y = 2 * (x * y) := by ac_rfl
  omega

private theorem am_gm_sym_neg (x y : Int) : -(2 * (x * y)) ≤ x * x + y * y := by
  have h := am_gm_sym (-x) y
  have e1 : (-x) * (-x) = x * x := Int.neg_mul_neg x x
  have e2 : 2 * (-x * y) = -(2 * (x * y)) := by rw [Int.neg_mul, Int.mul_neg]
  rw [e1, e2] at h; exact h

/-- Helper: cancellation of positive left factor on `Int` inequalities. -/
private theorem int_nonneg_of_mul_pos {c x : Int} (hc : 0 < c) (h : 0 ≤ c * x) : 0 ≤ x := by
  by_cases hx : 0 ≤ x
  · exact hx
  · exfalso
    have hneg : 0 < -x := by omega
    have hmul : 0 < c * (-x) := Int.mul_pos hc hneg
    rw [Int.mul_neg] at hmul
    omega

/-- Unfold double sum over `basisL2 N` into the explicit 3x3 block decomposition (0, 1, 2). -/
private theorem bSum_basisL2 (N : Nat) (F : List Nat → Int) :
    bSum ((basisL2 N).map F) =
      F [] +
      bSum ((List.range N).map (fun i => F [i])) +
      bSum ((pairsNat N).map (fun p => F [p.1, p.2])) := by
  unfold basisL2
  simp only [List.cons_append, List.map_cons, List.map_append, List.map_map, bSum, bSum_append,
             Function.comp_def]
  omega

/-- Symmetry of `isOverlap3AP` and `isDisjointDouble3AP` on ordered pairs. -/
private theorem isOverlap3AP_symm {i j k l : Nat} (hij : i < j) (hkl : k < l) :
    isOverlap3AP i j k l = isOverlap3AP k l i j := by
  unfold isOverlap3AP
  have c1 : is3APTripleBool j i l = is3APTripleBool l i j := by
    rw [is3APTripleBool_comm12, is3APTripleBool_comm23, is3APTripleBool_comm12]
  have c2 : is3APTripleBool j i k = is3APTripleBool k i j := by
    rw [is3APTripleBool_comm12, is3APTripleBool_comm23, is3APTripleBool_comm12]
  have c3 : is3APTripleBool i j l = is3APTripleBool l j i := by
    rw [is3APTripleBool_comm12, is3APTripleBool_comm23, is3APTripleBool_comm12]
  have c4 : is3APTripleBool i j k = is3APTripleBool k j i := by
    rw [is3APTripleBool_comm12, is3APTripleBool_comm23, is3APTripleBool_comm12]
  by_cases hik : i = k
  · subst hik
    by_cases hjl : j = l
    · subst hjl
      simp [beq_false_of_ne (by omega : i ≠ j), beq_false_of_ne (by omega : j ≠ i)]
    · simp [beq_false_of_ne (by omega : i ≠ j), beq_false_of_ne (by omega : j ≠ i),
            beq_false_of_ne (by omega : i ≠ l), beq_false_of_ne (by omega : l ≠ i),
            beq_false_of_ne hjl, beq_false_of_ne (Ne.symm hjl), c1, bne_nat_comm]
  · by_cases hil : i = l
    · subst hil
      simp [beq_false_of_ne (by omega : i ≠ k), beq_false_of_ne (by omega : k ≠ i),
            beq_false_of_ne (by omega : j ≠ k), beq_false_of_ne (by omega : k ≠ j),
            beq_false_of_ne (by omega : j ≠ i), beq_false_of_ne (by omega : i ≠ j), c2, bne_nat_comm]
    · by_cases hjk : j = k
      · subst hjk
        simp [beq_false_of_ne (by omega : i ≠ j), beq_false_of_ne (by omega : j ≠ i),
              beq_false_of_ne (by omega : i ≠ l), beq_false_of_ne (by omega : l ≠ i),
              beq_false_of_ne (by omega : j ≠ l), beq_false_of_ne (by omega : l ≠ j), c3, bne_nat_comm]
      · by_cases hjl : j = l
        · subst hjl
          simp [beq_false_of_ne hik, beq_false_of_ne (Ne.symm hik),
                beq_false_of_ne (by omega : i ≠ j), beq_false_of_ne (by omega : j ≠ i),
                beq_false_of_ne (by omega : j ≠ k), beq_false_of_ne (by omega : k ≠ j), c4, bne_nat_comm]
        · simp [beq_false_of_ne hik, beq_false_of_ne (Ne.symm hik),
                beq_false_of_ne hil, beq_false_of_ne (Ne.symm hil),
                beq_false_of_ne hjk, beq_false_of_ne (Ne.symm hjk),
                beq_false_of_ne hjl, beq_false_of_ne (Ne.symm hjl)]

private theorem isDisjointDouble3AP_symm (i j k l : Nat) :
    isDisjointDouble3AP i j k l = isDisjointDouble3AP k l i j := by
  unfold isDisjointDouble3AP
  have hc : count3AP4 i j k l = count3AP4 k l i j := by
    rw [count3AP4_swap23 i j k l, count3AP4_swap12 i k j l,
        count3AP4_swap34 k i j l, count3AP4_swap23 k i l j]
  rw [hc, bne_nat_comm i k, bne_nat_comm i l, bne_nat_comm j k, bne_nat_comm j l]
  cases (k != i) <;> cases (l != i) <;> cases (k != j) <;> cases (l != j) <;> simp

/-- MASTER PARAMETRIC THEOREM:
    For ALL `N ≥ 1` and ALL integers `a, b` with `0 < a`, `2 * a ≤ b`, and
      `3 * N * a^3 + 6 * a * (b - a) * (b + a) ≤ (b - a)^3`,
    the truncated Bernoulli(`a/b`) moment functional `muBern a b` is Order-2 Lasserre feasible
    on `H_3(N)` with denominator `b^4` and objective `N * a * b^3` (`= (a / b) * N * D`)! -/
theorem lasserre2_bernoulli_feasible {N a b : Nat}
    (hN : 1 ≤ N) (ha : 0 < a) (h2ab : 2 * a ≤ b)
    (hcond : 3 * N * a ^ 3 + 6 * a * (b - a) * (b + a) ≤ (b - a) ^ 3) :
    FeasibleL2Interval N (b ^ 4) (muBern a b) := by
  have hb : 0 < b := by omega
  have hD : 0 < b ^ 4 := Nat.pow_pos hb
  refine ⟨hD, muBern_nil a b, fun _ _ h => muBern_set_invariant a b h, fun _ h => muBern_hap a b h, ?_⟩
  intro f
  let A : Int := a
  let B : Int := b
  let B4 : Int := B * B * B * B
  have hB4 : 0 < B4 := by
    have hB : 0 < B := by omega
    have hB2 : 0 < B * B := Int.mul_pos hB hB
    exact Int.mul_pos (Int.mul_pos hB2 hB) hB
  -- Multiply quadratic form by B^4 > 0 and apply the Exact Biased-Fourier Change-of-Basis Identity!
  suffices hQ : 0 ≤ B4 * bSum ((basisL2 N).map (fun S => bSum ((basisL2 N).map (fun T => f S * f T * muBern a b (S ++ T))))) by
    exact int_nonneg_of_mul_pos hB4 hQ
  have hB4_eq : B4 = (B * B) * (B * B) := by dsimp [B4]; ac_rfl
  rw [hB4_eq, biased_fourier_quad_id N A B (muBern a b) f]
  let g : List Nat → Int := centeredCoef N A B f
  -- Split into `pBern - delta3AP` and factor out `B4` from EVERY single entry!
  have hsplit :
      bSum ((basisL2 N).map (fun U => bSum ((basisL2 N).map (fun V =>
        g U * g V * evalPsi A B (muBern a b) U V)))) =
      B4 * (
        g [] * g [] +
        A * (B - A) * bSum ((List.range N).map (fun i => g [i] * g [i])) +
        A * A * (B - A) * (B - A) * bSum ((pairsNat N).map (fun p => g [p.1, p.2] * g [p.1, p.2])) -
        2 * (A * A * A) * bSum ((List.range N).map (fun u =>
          bSum ((pairsNat N).map (fun p =>
            if is3APTripleBool u p.1 p.2 then g [u] * g [p.1, p.2] else 0)))) -
        A * A * A * (B - 2 * A) * bSum ((pairsNat N).map (fun p =>
          bSum ((pairsNat N).map (fun q =>
            if isOverlap3AP p.1 p.2 q.1 q.2 then g [p.1, p.2] * g [q.1, q.2] else 0)))) +
        A * A * A * A * bSum ((pairsNat N).map (fun p =>
          bSum ((pairsNat N).map (fun q =>
            if isDisjointDouble3AP p.1 p.2 q.1 q.2 then g [p.1, p.2] * g [q.1, q.2] else 0))))
      ) := by
    -- Expand `evalPsi (muBern a b) = evalPsi (pBern a b) - evalPsi (delta3AP a b)`
    have hsub :
        bSum ((basisL2 N).map (fun U => bSum ((basisL2 N).map (fun V =>
          g U * g V * evalPsi A B (muBern a b) U V)))) =
        bSum ((basisL2 N).map (fun U => bSum ((basisL2 N).map (fun V =>
          g U * g V * evalPsi A B (pBern a b) U V)))) -
        bSum ((basisL2 N).map (fun U => bSum ((basisL2 N).map (fun V =>
          g U * g V * evalPsi A B (delta3AP a b) U V)))) := by
      rw [← bSum_map_sub]
      refine bSum_map_congr _ _ _ (fun U _ => ?_)
      rw [← bSum_map_sub]
      refine bSum_map_congr _ _ _ (fun V _ => ?_)
      rw [evalPsi_eq_sub, Int.mul_sub]
    rw [hsub]
    -- Evaluate the `pBern` double sum (strictly diagonal!)
    have hP :
        bSum ((basisL2 N).map (fun U => bSum ((basisL2 N).map (fun V =>
          g U * g V * evalPsi A B (pBern a b) U V)))) =
        B4 * (g [] * g [] +
              A * (B - A) * bSum ((List.range N).map (fun i => g [i] * g [i])) +
              A * A * (B - A) * (B - A) * bSum ((pairsNat N).map (fun p => g [p.1, p.2] * g [p.1, p.2]))) := by
      rw [bSum_basisL2]
      -- Block 0: U = []
      have hP0 : bSum ((basisL2 N).map (fun V => g [] * g V * evalPsi A B (pBern a b) [] V)) =
          B4 * (g [] * g []) := by
        rw [bSum_basisL2, evalPsi_pBern_diag_nil]
        have z1 : bSum ((List.range N).map (fun i => g [] * g [i] * evalPsi A B (pBern a b) [] [i])) = 0 :=
          bSum_map_zero_of_all _ _ (fun i _ => by rw [evalPsi_pBern_nil_one, Int.mul_zero])
        have z2 : bSum ((pairsNat N).map (fun p => g [] * g [p.1, p.2] * evalPsi A B (pBern a b) [] [p.1, p.2])) = 0 :=
          bSum_map_zero_of_all _ _ (fun p hp => by
            rw [evalPsi_pBern_nil_two a b (by have := (mem_pairsNat.mp hp).1; omega), Int.mul_zero])
        rw [z1, z2]; dsimp [B4, B]; ac_rfl
      -- Block 1: U = [i]
      have hP1 : bSum ((List.range N).map (fun i =>
          bSum ((basisL2 N).map (fun V => g [i] * g V * evalPsi A B (pBern a b) [i] V)))) =
          B4 * (A * (B - A) * bSum ((List.range N).map (fun i => g [i] * g [i]))) := by
        rw [← bSum_map_mul_left, ← bSum_map_mul_left]
        refine bSum_map_congr _ _ _ (fun i hi => ?_)
        rw [bSum_basisL2, evalPsi_pBern_one_nil, Int.mul_zero, Int.zero_add]
        have z2 : bSum ((pairsNat N).map (fun p => g [i] * g [p.1, p.2] * evalPsi A B (pBern a b) [i] [p.1, p.2])) = 0 :=
          bSum_map_zero_of_all _ _ (fun p hp => by
            rw [evalPsi_pBern_one_two a b i (mem_pairsNat.mp hp).1, Int.mul_zero])
        rw [z2, Int.add_zero]
        have hkr : ∀ (L : List Nat), L.Nodup → i ∈ L →
            bSum (L.map (fun j => g [i] * g [j] * evalPsi A B (pBern a b) [i] [j])) =
            B4 * (A * (B - A) * (g [i] * g [i])) := by
          intro L hnd hmem
          induction L with
          | nil => simp at hmem
          | cons x xs ih =>
            rw [List.nodup_cons] at hnd
            simp only [List.map_cons, bSum]
            by_cases hix : i = x
            · subst hix
              have hrest : bSum (xs.map (fun j => g [i] * g [j] * evalPsi A B (pBern a b) [i] [j])) = 0 := by
                refine bSum_map_zero_of_all _ _ (fun y hy => ?_)
                have hne : i ≠ y := fun heq => hnd.1 (heq ▸ hy)
                rw [evalPsi_pBern_one_one]; simp [hne]
              rw [hrest, evalPsi_pBern_one_one]; simp only [↓reduceIte, Int.add_zero]
              dsimp [A, B, B4]; ac_rfl
            · have hmem' : i ∈ xs := by
                cases hmem with
                | head => exact False.elim (hix rfl)
                | tail _ h => exact h
              rw [evalPsi_pBern_one_one]; simp [hix, ih hnd.2 hmem']
        exact hkr (List.range N) List.nodup_range hi
      -- Block 2: U = [p.1, p.2]
      have hP2 : bSum ((pairsNat N).map (fun p =>
          bSum ((basisL2 N).map (fun V => g [p.1, p.2] * g V * evalPsi A B (pBern a b) [p.1, p.2] V)))) =
          B4 * (A * A * (B - A) * (B - A) * bSum ((pairsNat N).map (fun p => g [p.1, p.2] * g [p.1, p.2]))) := by
        rw [← bSum_map_mul_left, ← bSum_map_mul_left]
        refine bSum_map_congr _ _ _ (fun p hp => ?_)
        have hp_lt := (mem_pairsNat.mp hp).1
        rw [bSum_basisL2, evalPsi_pBern_two_nil a b (by omega), Int.mul_zero, Int.zero_add]
        have z1 : bSum ((List.range N).map (fun i => g [p.1, p.2] * g [i] * evalPsi A B (pBern a b) [p.1, p.2] [i])) = 0 :=
          bSum_map_zero_of_all _ _ (fun i _ => by rw [evalPsi_pBern_two_one a b hp_lt i, Int.mul_zero])
        rw [z1, Int.zero_add]
        have hkr : ∀ (L : List (Nat × Nat)), L.Nodup → p ∈ L → (∀ q ∈ L, q.1 < q.2) →
            bSum (L.map (fun q => g [p.1, p.2] * g [q.1, q.2] * evalPsi A B (pBern a b) [p.1, p.2] [q.1, q.2])) =
            B4 * (A * A * (B - A) * (B - A) * (g [p.1, p.2] * g [p.1, p.2])) := by
          intro L hnd hmem hall
          induction L with
          | nil => simp at hmem
          | cons x xs ih =>
            rw [List.nodup_cons] at hnd
            simp only [List.map_cons, bSum]
            have hxlt := hall x (List.Mem.head xs)
            by_cases hpx : p = x
            · subst hpx
              have hrest : bSum (xs.map (fun q => g [p.1, p.2] * g [q.1, q.2] * evalPsi A B (pBern a b) [p.1, p.2] [q.1, q.2])) = 0 := by
                refine bSum_map_zero_of_all _ _ (fun q hq => ?_)
                have hne : ¬ (p.1 = q.1 ∧ p.2 = q.2) := by
                  intro ⟨e1, e2⟩; apply hnd.1
                  have : p = q := by rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩; simp at e1 e2; rw [e1, e2]
                  exact this ▸ hq
                rw [evalPsi_pBern_two_two a b hp_lt (hall q (List.Mem.tail p hq))]
                simp [hne]
              rw [hrest, evalPsi_pBern_two_two a b hp_lt hp_lt]; simp only [and_self, ↓reduceIte, Int.add_zero]
              dsimp [A, B, B4]; ac_rfl
            · have hmem' : p ∈ xs := by
                cases hmem with
                | head => exact False.elim (hpx rfl)
                | tail _ h => exact h
              have hne : ¬ (p.1 = x.1 ∧ p.2 = x.2) := by
                intro ⟨e1, e2⟩; apply hpx
                rcases p with ⟨p1, p2⟩; rcases x with ⟨x1, x2⟩; simp at e1 e2; rw [e1, e2]
              rw [evalPsi_pBern_two_two a b hp_lt hxlt]; simp [hne, ih hnd.2 hmem' (fun q hq => hall q (List.Mem.tail x hq))]
        exact hkr (pairsNat N) (nodup_pairsNat N) hp (fun q hq => (mem_pairsNat.mp hq).1)
      rw [hP0, hP1, hP2, Int.mul_add, Int.mul_add]
    -- Evaluate the `delta3AP` double sum!
    have hDel :
        bSum ((basisL2 N).map (fun U => bSum ((basisL2 N).map (fun V =>
          g U * g V * evalPsi A B (delta3AP a b) U V)))) =
        B4 * (
          2 * (A * A * A) * bSum ((List.range N).map (fun u =>
            bSum ((pairsNat N).map (fun p =>
              if is3APTripleBool u p.1 p.2 then g [u] * g [p.1, p.2] else 0)))) +
          A * A * A * (B - 2 * A) * bSum ((pairsNat N).map (fun p =>
            bSum ((pairsNat N).map (fun q =>
              if isOverlap3AP p.1 p.2 q.1 q.2 then g [p.1, p.2] * g [q.1, q.2] else 0)))) -
          A * A * A * A * bSum ((pairsNat N).map (fun p =>
            bSum ((pairsNat N).map (fun q =>
              if isDisjointDouble3AP p.1 p.2 q.1 q.2 then g [p.1, p.2] * g [q.1, q.2] else 0))))
        ) := by
      rw [bSum_basisL2]
      have hD0 : bSum ((basisL2 N).map (fun V => g [] * g V * evalPsi A B (delta3AP a b) [] V)) = 0 := by
        refine bSum_map_zero_of_all _ _ (fun V hV => ?_)
        have hc : setCard V ≤ 2 := by
          unfold basisL2 at hV
          simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at hV
          rcases hV with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
          · rw [setCard_nil]; omega
          · rw [setCard_one]; omega
          · rw [setCard_two]; split <;> omega
        rw [evalPsi_delta_nil_left a b V hc, Int.mul_zero]
      have hD1 : bSum ((List.range N).map (fun u =>
          bSum ((basisL2 N).map (fun V => g [u] * g V * evalPsi A B (delta3AP a b) [u] V)))) =
          B4 * (A * A * A) * bSum ((List.range N).map (fun u =>
            bSum ((pairsNat N).map (fun p =>
              if is3APTripleBool u p.1 p.2 then g [u] * g [p.1, p.2] else 0)))) := by
        rw [← bSum_map_mul_left]
        refine bSum_map_congr _ _ _ (fun u _ => ?_)
        rw [bSum_basisL2, evalPsi_delta_nil_right a b [u] (by rw [setCard_one]; omega), Int.mul_zero, Int.zero_add]
        have z1 : bSum ((List.range N).map (fun j => g [u] * g [j] * evalPsi A B (delta3AP a b) [u] [j])) = 0 :=
          bSum_map_zero_of_all _ _ (fun j _ => by rw [evalPsi_delta_one_one, Int.mul_zero])
        rw [z1, Int.zero_add, ← bSum_map_mul_left]
        refine bSum_map_congr _ _ _ (fun p hp => ?_)
        rw [evalPsi_delta_one_two a b u (mem_pairsNat.mp hp).1]
        cases is3APTripleBool u p.1 p.2
        · simp
        · simp only [↓reduceIte]; dsimp [A, B, B4]; ac_rfl
      have hD2 : bSum ((pairsNat N).map (fun p =>
          bSum ((basisL2 N).map (fun V => g [p.1, p.2] * g V * evalPsi A B (delta3AP a b) [p.1, p.2] V)))) =
          B4 * (A * A * A) * bSum ((List.range N).map (fun u =>
            bSum ((pairsNat N).map (fun p =>
              if is3APTripleBool u p.1 p.2 then g [u] * g [p.1, p.2] else 0)))) +
          B4 * (A * A * A * (B - 2 * A)) * bSum ((pairsNat N).map (fun p =>
            bSum ((pairsNat N).map (fun q =>
              if isOverlap3AP p.1 p.2 q.1 q.2 then g [p.1, p.2] * g [q.1, q.2] else 0)))) -
          B4 * (A * A * A * A) * bSum ((pairsNat N).map (fun p =>
            bSum ((pairsNat N).map (fun q =>
              if isDisjointDouble3AP p.1 p.2 q.1 q.2 then g [p.1, p.2] * g [q.1, q.2] else 0)))) := by
        have hstep :
            bSum ((pairsNat N).map (fun p =>
              bSum ((basisL2 N).map (fun V => g [p.1, p.2] * g V * evalPsi A B (delta3AP a b) [p.1, p.2] V)))) =
            bSum ((pairsNat N).map (fun p =>
              bSum ((List.range N).map (fun u => g [p.1, p.2] * g [u] * evalPsi A B (delta3AP a b) [p.1, p.2] [u])))) +
            bSum ((pairsNat N).map (fun p =>
              bSum ((pairsNat N).map (fun q => g [p.1, p.2] * g [q.1, q.2] * evalPsi A B (delta3AP a b) [p.1, p.2] [q.1, q.2])))) := by
          rw [← bSum_map_add]
          refine bSum_map_congr _ _ _ (fun p hp => ?_)
          rw [bSum_basisL2, evalPsi_delta_nil_right a b [p.1, p.2] (by rw [setCard_two]; split <;> omega),
              Int.mul_zero, Int.zero_add]
        rw [hstep]
        have h21 :
            bSum ((pairsNat N).map (fun p =>
              bSum ((List.range N).map (fun u => g [p.1, p.2] * g [u] * evalPsi A B (delta3AP a b) [p.1, p.2] [u])))) =
            B4 * (A * A * A) * bSum ((List.range N).map (fun u =>
              bSum ((pairsNat N).map (fun p =>
                if is3APTripleBool u p.1 p.2 then g [u] * g [p.1, p.2] else 0)))) := by
          rw [bSum_swap, ← bSum_map_mul_left]
          refine bSum_map_congr _ _ _ (fun u _ => ?_)
          rw [← bSum_map_mul_left]
          refine bSum_map_congr _ _ _ (fun p hp => ?_)
          rw [evalPsi_delta_two_one a b (mem_pairsNat.mp hp).1 u]
          cases is3APTripleBool u p.1 p.2
          · simp
          · simp only [↓reduceIte]; dsimp [A, B, B4]; ac_rfl
        have h22 :
            bSum ((pairsNat N).map (fun p =>
              bSum ((pairsNat N).map (fun q => g [p.1, p.2] * g [q.1, q.2] * evalPsi A B (delta3AP a b) [p.1, p.2] [q.1, q.2])))) =
            B4 * (A * A * A * (B - 2 * A)) * bSum ((pairsNat N).map (fun p =>
              bSum ((pairsNat N).map (fun q =>
                if isOverlap3AP p.1 p.2 q.1 q.2 then g [p.1, p.2] * g [q.1, q.2] else 0)))) -
            B4 * (A * A * A * A) * bSum ((pairsNat N).map (fun p =>
              bSum ((pairsNat N).map (fun q =>
                if isDisjointDouble3AP p.1 p.2 q.1 q.2 then g [p.1, p.2] * g [q.1, q.2] else 0)))) := by
          rw [← bSum_map_mul_left, ← bSum_map_mul_left, ← bSum_map_sub]
          refine bSum_map_congr _ _ _ (fun p hp => ?_)
          rw [← bSum_map_mul_left, ← bSum_map_mul_left, ← bSum_map_sub]
          refine bSum_map_congr _ _ _ (fun q hq => ?_)
          rw [evalPsi_delta_two_two a b (mem_pairsNat.mp hp).1 (mem_pairsNat.mp hq).1]
          by_cases ho : isOverlap3AP p.1 p.2 q.1 q.2 = true
          · have hd : isDisjointDouble3AP p.1 p.2 q.1 q.2 = false := by
              unfold isOverlap3AP at ho; unfold isDisjointDouble3AP
              simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at ho
              rcases ho with (((⟨⟨e, _⟩, _⟩ | ⟨⟨e, _⟩, _⟩) | ⟨⟨e, _⟩, _⟩) | ⟨⟨e, _⟩, _⟩) <;> simp [e]
            simp only [ho, hd, Bool.false_eq_true, ↓reduceIte, Int.mul_zero, Int.sub_zero]
            dsimp [A, B, B4]; ac_rfl
          · have hof : isOverlap3AP p.1 p.2 q.1 q.2 = false := Bool.eq_false_iff.mpr ho
            simp only [hof, Bool.false_eq_true, ↓reduceIte]
            by_cases hd : isDisjointDouble3AP p.1 p.2 q.1 q.2 = true
            · simp only [hd, ↓reduceIte, Int.mul_zero, Int.zero_sub, Int.mul_neg]
              congr 1; dsimp [A, B, B4]; ac_rfl
            · have hdf : isDisjointDouble3AP p.1 p.2 q.1 q.2 = false := Bool.eq_false_iff.mpr hd
              simp only [hdf, Bool.false_eq_true, ↓reduceIte, Int.mul_zero, Int.sub_zero]
        rw [h21, h22]; omega
      rw [hD0, hD1, hD2, Int.zero_add]
      rw [Int.mul_sub B4, Int.mul_add B4]
      have e1 : B4 * (2 * (A * A * A) * bSum ((List.range N).map (fun u =>
            bSum ((pairsNat N).map (fun p =>
              if is3APTripleBool u p.1 p.2 then g [u] * g [p.1, p.2] else 0))))) =
          B4 * (A * A * A) * bSum ((List.range N).map (fun u =>
            bSum ((pairsNat N).map (fun p =>
              if is3APTripleBool u p.1 p.2 then g [u] * g [p.1, p.2] else 0)))) +
          B4 * (A * A * A) * bSum ((List.range N).map (fun u =>
            bSum ((pairsNat N).map (fun p =>
              if is3APTripleBool u p.1 p.2 then g [u] * g [p.1, p.2] else 0)))) := by
        have : B4 * (2 * (A * A * A) * bSum ((List.range N).map (fun u =>
            bSum ((pairsNat N).map (fun p =>
              if is3APTripleBool u p.1 p.2 then g [u] * g [p.1, p.2] else 0))))) =
            2 * (B4 * (A * A * A) * bSum ((List.range N).map (fun u =>
            bSum ((pairsNat N).map (fun p =>
              if is3APTripleBool u p.1 p.2 then g [u] * g [p.1, p.2] else 0))))) := by ac_rfl
        omega
      have e2 : B4 * (A * A * A * (B - 2 * A) * bSum ((pairsNat N).map (fun p =>
            bSum ((pairsNat N).map (fun q =>
              if isOverlap3AP p.1 p.2 q.1 q.2 then g [p.1, p.2] * g [q.1, q.2] else 0))))) =
          B4 * (A * A * A * (B - 2 * A)) * bSum ((pairsNat N).map (fun p =>
            bSum ((pairsNat N).map (fun q =>
              if isOverlap3AP p.1 p.2 q.1 q.2 then g [p.1, p.2] * g [q.1, q.2] else 0)))) := by ac_rfl
      have e3 : B4 * (A * A * A * A * bSum ((pairsNat N).map (fun p =>
            bSum ((pairsNat N).map (fun q =>
              if isDisjointDouble3AP p.1 p.2 q.1 q.2 then g [p.1, p.2] * g [q.1, q.2] else 0))))) =
          B4 * (A * A * A * A) * bSum ((pairsNat N).map (fun p =>
            bSum ((pairsNat N).map (fun q =>
              if isDisjointDouble3AP p.1 p.2 q.1 q.2 then g [p.1, p.2] * g [q.1, q.2] else 0)))) := by ac_rfl
      rw [e1, e2, e3]; omega
    rw [hP, hDel, ← Int.mul_sub]
    congr 1; omega
  rw [hsplit]
  -- Now prove the core B4-stripped quadratic form is ≥ 0!
  refine Int.mul_nonneg (by omega) ?_
  -- Multiply by `2 * N * (B - A) > 0` to keep ALL AM-GM weights pure integers!
  let M : Int := 2 * (N : Int) * (B - A)
  have hM : 0 < M := by
    have hN1 : (0 : Int) < (N : Int) := by omega
    have hBA : (0 : Int) < B - A := by omega
    exact Int.mul_pos (Int.mul_pos (by omega : (0 : Int) < 2) hN1) hBA
  suffices hscaled : 0 ≤ M * (
        g [] * g [] +
        A * (B - A) * bSum ((List.range N).map (fun i => g [i] * g [i])) +
        A * A * (B - A) * (B - A) * bSum ((pairsNat N).map (fun p => g [p.1, p.2] * g [p.1, p.2])) -
        2 * (A * A * A) * bSum ((List.range N).map (fun u =>
          bSum ((pairsNat N).map (fun p =>
            if is3APTripleBool u p.1 p.2 then g [u] * g [p.1, p.2] else 0)))) -
        A * A * A * (B - 2 * A) * bSum ((pairsNat N).map (fun p =>
          bSum ((pairsNat N).map (fun q =>
            if isOverlap3AP p.1 p.2 q.1 q.2 then g [p.1, p.2] * g [q.1, q.2] else 0)))) +
        A * A * A * A * bSum ((pairsNat N).map (fun p =>
          bSum ((pairsNat N).map (fun q =>
            if isDisjointDouble3AP p.1 p.2 q.1 q.2 then g [p.1, p.2] * g [q.1, q.2] else 0))))) by
    exact int_nonneg_of_mul_pos hM hscaled
  let S1sq : Int := bSum ((List.range N).map (fun i => g [i] * g [i]))
  let S2sq : Int := bSum ((pairsNat N).map (fun p => g [p.1, p.2] * g [p.1, p.2]))
  have hS1nn : 0 ≤ S1sq := bSum_map_nonneg _ _ (fun _ _ => int_sq_nonneg _)
  have hS2nn : 0 ≤ S2sq := bSum_map_nonneg _ _ (fun _ _ => int_sq_nonneg _)
  have hg0nn : 0 ≤ M * (g [] * g []) := Int.mul_nonneg (by omega) (int_sq_nonneg _)
  -- Term 1: Type (1, 2) AM-GM with weights `(B - A)` on `g[u]` and `(N * A^2)` on `g[p]`!
  have hT12 :
      M * (2 * (A * A * A) * bSum ((List.range N).map (fun u =>
        bSum ((pairsNat N).map (fun p =>
          if is3APTripleBool u p.1 p.2 then g [u] * g [p.1, p.2] else 0))))) ≤
      2 * (N : Int) * A * (B - A) * (B - A) * S1sq +
      6 * (N : Int) * (N : Int) * (A * A * A * A * A) * S2sq := by
    have hcoeff : M * (2 * (A * A * A)) = 2 * A * (2 * (B - A) * ((N : Int) * (A * A))) := by
      dsimp [M]; ac_rfl
    rw [← Int.mul_assoc, hcoeff]
    have hstep :
        2 * A * (2 * (B - A) * ((N : Int) * (A * A))) *
          bSum ((List.range N).map (fun u =>
            bSum ((pairsNat N).map (fun p =>
              if is3APTripleBool u p.1 p.2 then g [u] * g [p.1, p.2] else 0)))) =
        2 * A * bSum ((List.range N).map (fun u =>
          bSum ((pairsNat N).map (fun p =>
            if is3APTripleBool u p.1 p.2 then
              2 * ((B - A) * g [u]) * (((N : Int) * (A * A)) * g [p.1, p.2])
            else 0)))) := by
      rw [Int.mul_assoc]; congr 1
      rw [← bSum_map_mul_left]
      refine bSum_map_congr _ _ _ (fun u _ => ?_)
      rw [← bSum_map_mul_left]
      refine bSum_map_congr _ _ _ (fun p _ => ?_)
      cases is3APTripleBool u p.1 p.2
      · simp
      · simp only [↓reduceIte]; ac_rfl
    rw [hstep]
    have hpt :
        bSum ((List.range N).map (fun u =>
          bSum ((pairsNat N).map (fun p =>
            if is3APTripleBool u p.1 p.2 then
              2 * ((B - A) * g [u]) * (((N : Int) * (A * A)) * g [p.1, p.2])
            else 0)))) ≤
        bSum ((List.range N).map (fun u =>
          bSum ((pairsNat N).map (fun p =>
            if is3APTripleBool u p.1 p.2 then
              (B - A) * (B - A) * (g [u] * g [u]) +
              ((N : Int) * (A * A)) * ((N : Int) * (A * A)) * (g [p.1, p.2] * g [p.1, p.2])
            else 0)))) := by
      refine bSum_map_le _ _ _ (fun u _ => ?_)
      refine bSum_map_le _ _ _ (fun p _ => ?_)
      cases is3APTripleBool u p.1 p.2
      · exact Int.le_refl 0
      · exact am_gm_weighted (B - A) ((N : Int) * (A * A)) (g [u]) (g [p.1, p.2])
    have hmulA := Int.mul_le_mul_of_nonneg_left hpt (by omega : 0 ≤ 2 * A)
    -- Split the RHS sum into u-part (`deg1 ≤ N`) and p-part (`deg2 ≤ 3`)!
    have hsplitR :
        bSum ((List.range N).map (fun u =>
          bSum ((pairsNat N).map (fun p =>
            if is3APTripleBool u p.1 p.2 then
              (B - A) * (B - A) * (g [u] * g [u]) +
              ((N : Int) * (A * A)) * ((N : Int) * (A * A)) * (g [p.1, p.2] * g [p.1, p.2])
            else 0)))) =
        bSum ((List.range N).map (fun u =>
          (((pairsNat N).filter (fun p => is3APTripleBool u p.1 p.2)).length : Int) *
            ((B - A) * (B - A) * (g [u] * g [u])))) +
        bSum ((pairsNat N).map (fun p =>
          (((List.range N).filter (fun u => is3APTripleBool u p.1 p.2)).length : Int) *
            (((N : Int) * (A * A)) * ((N : Int) * (A * A)) * (g [p.1, p.2] * g [p.1, p.2])))) := by
      have hadd :
          bSum ((List.range N).map (fun u =>
            bSum ((pairsNat N).map (fun p =>
              if is3APTripleBool u p.1 p.2 then
                (B - A) * (B - A) * (g [u] * g [u]) +
                ((N : Int) * (A * A)) * ((N : Int) * (A * A)) * (g [p.1, p.2] * g [p.1, p.2])
              else 0)))) =
          bSum ((List.range N).map (fun u =>
            bSum ((pairsNat N).map (fun p =>
              if is3APTripleBool u p.1 p.2 then (B - A) * (B - A) * (g [u] * g [u]) else 0)))) +
          bSum ((List.range N).map (fun u =>
            bSum ((pairsNat N).map (fun p =>
              if is3APTripleBool u p.1 p.2 then
                ((N : Int) * (A * A)) * ((N : Int) * (A * A)) * (g [p.1, p.2] * g [p.1, p.2])
              else 0)))) := by
        rw [← bSum_map_add]
        refine bSum_map_congr _ _ _ (fun u _ => ?_)
        rw [← bSum_map_add]
        refine bSum_map_congr _ _ _ (fun p _ => ?_)
        cases is3APTripleBool u p.1 p.2 <;> simp
      rw [hadd]
      congr 1
      · refine bSum_map_congr _ _ _ (fun u _ => ?_)
        rw [bSum_filter_add, bSum_map_const]
      · rw [bSum_swap]
        refine bSum_map_congr _ _ _ (fun p _ => ?_)
        rw [bSum_filter_add, bSum_map_const]
    have hbd1 :
        bSum ((List.range N).map (fun u =>
          (((pairsNat N).filter (fun p => is3APTripleBool u p.1 p.2)).length : Int) *
            ((B - A) * (B - A) * (g [u] * g [u])))) ≤
        (N : Int) * ((B - A) * (B - A)) * S1sq := by
      dsimp [S1sq]
      rw [← bSum_map_mul_left]
      refine bSum_map_le _ _ _ (fun u hu => ?_)
      have hdeg := deg1_3ap_le_of_lt (List.mem_range.mp hu)
      have hnn : 0 ≤ (B - A) * (B - A) * (g [u] * g [u]) :=
        Int.mul_nonneg (int_sq_nonneg _) (int_sq_nonneg _)
      have h1 := Int.mul_le_mul_of_nonneg_right (by omega : (((pairsNat N).filter (fun p => is3APTripleBool u p.1 p.2)).length : Int) ≤ (N : Int)) hnn
      have e : (N : Int) * ((B - A) * (B - A) * (g [u] * g [u])) = (N : Int) * ((B - A) * (B - A)) * (g [u] * g [u]) := by ac_rfl
      omega
    have hbd2 :
        bSum ((pairsNat N).map (fun p =>
          (((List.range N).filter (fun u => is3APTripleBool u p.1 p.2)).length : Int) *
            (((N : Int) * (A * A)) * ((N : Int) * (A * A)) * (g [p.1, p.2] * g [p.1, p.2])))) ≤
        3 * (((N : Int) * (A * A)) * ((N : Int) * (A * A))) * S2sq := by
      dsimp [S2sq]
      rw [← bSum_map_mul_left]
      refine bSum_map_le _ _ _ (fun p _ => ?_)
      have hdeg := deg2_3ap_le N p.1 p.2
      have hnn : 0 ≤ ((N : Int) * (A * A)) * ((N : Int) * (A * A)) * (g [p.1, p.2] * g [p.1, p.2]) :=
        Int.mul_nonneg (int_sq_nonneg _) (int_sq_nonneg _)
      have h1 := Int.mul_le_mul_of_nonneg_right (by omega : (((List.range N).filter (fun u => is3APTripleBool u p.1 p.2)).length : Int) ≤ 3) hnn
      have e : 3 * (((N : Int) * (A * A)) * ((N : Int) * (A * A)) * (g [p.1, p.2] * g [p.1, p.2])) =
               3 * (((N : Int) * (A * A)) * ((N : Int) * (A * A))) * (g [p.1, p.2] * g [p.1, p.2]) := by ac_rfl
      omega
    have hcomb := Int.mul_le_mul_of_nonneg_left (Int.add_le_add hbd1 hbd2) (by omega : 0 ≤ 2 * A)
    rw [hsplitR] at hmulA
    have htrans := Int.le_trans hmulA hcomb
    rw [Int.mul_add] at htrans
    have e1 : 2 * A * ((N : Int) * ((B - A) * (B - A)) * S1sq) =
              2 * (N : Int) * A * (B - A) * (B - A) * S1sq := by ac_rfl
    have e2 : 2 * A * (3 * (((N : Int) * (A * A)) * ((N : Int) * (A * A))) * S2sq) =
              6 * (N : Int) * (N : Int) * (A * A * A * A * A) * S2sq := by ac_rfl
    rw [e1, e2] at htrans
    exact htrans
  -- Term 2: Type (2, 2) overlap bound (`deg ≤ 6`!)
  have hT22_ov :
      M * (A * A * A * (B - 2 * A) * bSum ((pairsNat N).map (fun p =>
        bSum ((pairsNat N).map (fun q =>
          if isOverlap3AP p.1 p.2 q.1 q.2 then g [p.1, p.2] * g [q.1, q.2] else 0))))) ≤
      12 * (N : Int) * (A * A * A) * (B - A) * (B - 2 * A) * S2sq := by
    have hcoeff_nn : 0 ≤ (N : Int) * (A * A * A) * (B - A) * (B - 2 * A) := by
      have h1 : 0 ≤ (N : Int) := by omega
      have h2 : 0 ≤ A * A * A := Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
      have h3 : 0 ≤ B - A := by omega
      have h4 : 0 ≤ B - 2 * A := by omega
      exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg h1 h2) h3) h4
    have hfac : M * (A * A * A * (B - 2 * A) * bSum ((pairsNat N).map (fun p =>
        bSum ((pairsNat N).map (fun q =>
          if isOverlap3AP p.1 p.2 q.1 q.2 then g [p.1, p.2] * g [q.1, q.2] else 0))))) =
        ((N : Int) * (A * A * A) * (B - A) * (B - 2 * A)) *
        bSum ((pairsNat N).map (fun p =>
          bSum ((pairsNat N).map (fun q =>
            if isOverlap3AP p.1 p.2 q.1 q.2 then 2 * (g [p.1, p.2] * g [q.1, q.2]) else 0)))) := by
      have hpull :
          bSum ((pairsNat N).map (fun p =>
            bSum ((pairsNat N).map (fun q =>
              if isOverlap3AP p.1 p.2 q.1 q.2 then 2 * (g [p.1, p.2] * g [q.1, q.2]) else 0)))) =
          2 * bSum ((pairsNat N).map (fun p =>
            bSum ((pairsNat N).map (fun q =>
              if isOverlap3AP p.1 p.2 q.1 q.2 then g [p.1, p.2] * g [q.1, q.2] else 0)))) := by
        rw [← bSum_map_mul_left]
        refine bSum_map_congr _ _ _ (fun p _ => ?_)
        rw [← bSum_map_mul_left]
        refine bSum_map_congr _ _ _ (fun q _ => ?_)
        cases isOverlap3AP p.1 p.2 q.1 q.2 <;> simp
      rw [hpull]; dsimp [M]; ac_rfl
    rw [hfac]
    have hsum_le :
        bSum ((pairsNat N).map (fun p =>
          bSum ((pairsNat N).map (fun q =>
            if isOverlap3AP p.1 p.2 q.1 q.2 then 2 * (g [p.1, p.2] * g [q.1, q.2]) else 0)))) ≤
        12 * S2sq := by
      have h1 :
          bSum ((pairsNat N).map (fun p =>
            bSum ((pairsNat N).map (fun q =>
              if isOverlap3AP p.1 p.2 q.1 q.2 then 2 * (g [p.1, p.2] * g [q.1, q.2]) else 0)))) ≤
          bSum ((pairsNat N).map (fun p =>
            bSum ((pairsNat N).map (fun q =>
              if isOverlap3AP p.1 p.2 q.1 q.2 then g [p.1, p.2] * g [p.1, p.2] + g [q.1, q.2] * g [q.1, q.2] else 0)))) := by
        refine bSum_map_le _ _ _ (fun p _ => ?_)
        refine bSum_map_le _ _ _ (fun q _ => ?_)
        cases isOverlap3AP p.1 p.2 q.1 q.2
        · exact Int.le_refl 0
        · exact am_gm_sym (g [p.1, p.2]) (g [q.1, q.2])
      have h2 :
          bSum ((pairsNat N).map (fun p =>
            bSum ((pairsNat N).map (fun q =>
              if isOverlap3AP p.1 p.2 q.1 q.2 then g [p.1, p.2] * g [p.1, p.2] + g [q.1, q.2] * g [q.1, q.2] else 0)))) =
          2 * bSum ((pairsNat N).map (fun p =>
            (((pairsNat N).filter (fun q => isOverlap3AP p.1 p.2 q.1 q.2)).length : Int) * (g [p.1, p.2] * g [p.1, p.2]))) := by
        have hadd :
            bSum ((pairsNat N).map (fun p =>
              bSum ((pairsNat N).map (fun q =>
                if isOverlap3AP p.1 p.2 q.1 q.2 then g [p.1, p.2] * g [p.1, p.2] + g [q.1, q.2] * g [q.1, q.2] else 0)))) =
            bSum ((pairsNat N).map (fun p =>
              bSum ((pairsNat N).map (fun q =>
                if isOverlap3AP p.1 p.2 q.1 q.2 then g [p.1, p.2] * g [p.1, p.2] else 0)))) +
            bSum ((pairsNat N).map (fun p =>
              bSum ((pairsNat N).map (fun q =>
                if isOverlap3AP p.1 p.2 q.1 q.2 then g [q.1, q.2] * g [q.1, q.2] else 0)))) := by
          rw [← bSum_map_add]
          refine bSum_map_congr _ _ _ (fun p _ => ?_)
          rw [← bSum_map_add]
          refine bSum_map_congr _ _ _ (fun q _ => ?_)
          cases isOverlap3AP p.1 p.2 q.1 q.2 <;> simp
        rw [hadd]
        have hL :
            bSum ((pairsNat N).map (fun p =>
              bSum ((pairsNat N).map (fun q =>
                if isOverlap3AP p.1 p.2 q.1 q.2 then g [p.1, p.2] * g [p.1, p.2] else 0)))) =
            bSum ((pairsNat N).map (fun p =>
              (((pairsNat N).filter (fun q => isOverlap3AP p.1 p.2 q.1 q.2)).length : Int) * (g [p.1, p.2] * g [p.1, p.2]))) := by
          refine bSum_map_congr _ _ _ (fun p _ => ?_)
          rw [bSum_filter_add, bSum_map_const]
        have hR :
            bSum ((pairsNat N).map (fun p =>
              bSum ((pairsNat N).map (fun q =>
                if isOverlap3AP p.1 p.2 q.1 q.2 then g [q.1, q.2] * g [q.1, q.2] else 0)))) =
            bSum ((pairsNat N).map (fun p =>
              (((pairsNat N).filter (fun q => isOverlap3AP p.1 p.2 q.1 q.2)).length : Int) * (g [p.1, p.2] * g [p.1, p.2]))) := by
          rw [bSum_swap]
          refine bSum_map_congr _ _ _ (fun q hq => ?_)
          have hsymm :
              bSum ((pairsNat N).map (fun p =>
                if isOverlap3AP p.1 p.2 q.1 q.2 then g [q.1, q.2] * g [q.1, q.2] else 0)) =
              bSum ((pairsNat N).map (fun p =>
                if isOverlap3AP q.1 q.2 p.1 p.2 then g [q.1, q.2] * g [q.1, q.2] else 0)) := by
            refine bSum_map_congr _ _ _ (fun p hp => ?_)
            rw [isOverlap3AP_symm (mem_pairsNat.mp hp).1 (mem_pairsNat.mp hq).1]
          rw [hsymm, bSum_filter_add, bSum_map_const]
        rw [hL, hR]; omega
      have h3 :
          bSum ((pairsNat N).map (fun p =>
            (((pairsNat N).filter (fun q => isOverlap3AP p.1 p.2 q.1 q.2)).length : Int) * (g [p.1, p.2] * g [p.1, p.2]))) ≤
          6 * S2sq := by
        dsimp [S2sq]
        rw [← bSum_map_mul_left]
        refine bSum_map_le _ _ _ (fun p hp => ?_)
        have hdeg := deg_overlap_3ap_le N p.1 p.2 (mem_pairsNat.mp hp).1
        exact Int.mul_le_mul_of_nonneg_right (by omega) (int_sq_nonneg _)
      omega
    have hmul := Int.mul_le_mul_of_nonneg_left hsum_le hcoeff_nn
    have e : ((N : Int) * (A * A * A) * (B - A) * (B - 2 * A)) * (12 * S2sq) =
             12 * (N : Int) * (A * A * A) * (B - A) * (B - 2 * A) * S2sq := by ac_rfl
    omega
  -- Term 3: Type (2, 2) disjoint double-3-AP lower bound (`-term ≤ 36 * N * A^4 * (B - A) * S2sq`)!
  have hT22_dbl :
      -(M * (A * A * A * A * bSum ((pairsNat N).map (fun p =>
        bSum ((pairsNat N).map (fun q =>
          if isDisjointDouble3AP p.1 p.2 q.1 q.2 then g [p.1, p.2] * g [q.1, q.2] else 0)))))) ≤
      36 * (N : Int) * (A * A * A * A) * (B - A) * S2sq := by
    have hcoeff_nn : 0 ≤ (N : Int) * (A * A * A * A) * (B - A) := by
      have h1 : 0 ≤ (N : Int) := by omega
      have h2 : 0 ≤ A * A * A * A := Int.mul_nonneg (Int.mul_nonneg (int_sq_nonneg A) (by omega)) (by omega)
      have h3 : 0 ≤ B - A := by omega
      exact Int.mul_nonneg (Int.mul_nonneg h1 h2) h3
    have hfac : -(M * (A * A * A * A * bSum ((pairsNat N).map (fun p =>
        bSum ((pairsNat N).map (fun q =>
          if isDisjointDouble3AP p.1 p.2 q.1 q.2 then g [p.1, p.2] * g [q.1, q.2] else 0)))))) =
        ((N : Int) * (A * A * A * A) * (B - A)) *
        bSum ((pairsNat N).map (fun p =>
          bSum ((pairsNat N).map (fun q =>
            if isDisjointDouble3AP p.1 p.2 q.1 q.2 then -(2 * (g [p.1, p.2] * g [q.1, q.2])) else 0)))) := by
      have hpull :
          bSum ((pairsNat N).map (fun p =>
            bSum ((pairsNat N).map (fun q =>
              if isDisjointDouble3AP p.1 p.2 q.1 q.2 then -(2 * (g [p.1, p.2] * g [q.1, q.2])) else 0)))) =
          (-2) * bSum ((pairsNat N).map (fun p =>
            bSum ((pairsNat N).map (fun q =>
              if isDisjointDouble3AP p.1 p.2 q.1 q.2 then g [p.1, p.2] * g [q.1, q.2] else 0)))) := by
        rw [← bSum_map_mul_left]
        refine bSum_map_congr _ _ _ (fun p _ => ?_)
        rw [← bSum_map_mul_left]
        refine bSum_map_congr _ _ _ (fun q _ => ?_)
        cases isDisjointDouble3AP p.1 p.2 q.1 q.2
        · simp
        · simp only [↓reduceIte]; rw [Int.neg_mul]
      rw [hpull, Int.neg_mul, Int.mul_neg]
      congr 1; dsimp [M]; ac_rfl
    rw [hfac]
    have hsum_le :
        bSum ((pairsNat N).map (fun p =>
          bSum ((pairsNat N).map (fun q =>
            if isDisjointDouble3AP p.1 p.2 q.1 q.2 then -(2 * (g [p.1, p.2] * g [q.1, q.2])) else 0)))) ≤
        36 * S2sq := by
      have h1 :
          bSum ((pairsNat N).map (fun p =>
            bSum ((pairsNat N).map (fun q =>
              if isDisjointDouble3AP p.1 p.2 q.1 q.2 then -(2 * (g [p.1, p.2] * g [q.1, q.2])) else 0)))) ≤
          bSum ((pairsNat N).map (fun p =>
            bSum ((pairsNat N).map (fun q =>
              if isDisjointDouble3AP p.1 p.2 q.1 q.2 then g [p.1, p.2] * g [p.1, p.2] + g [q.1, q.2] * g [q.1, q.2] else 0)))) := by
        refine bSum_map_le _ _ _ (fun p _ => ?_)
        refine bSum_map_le _ _ _ (fun q _ => ?_)
        cases isDisjointDouble3AP p.1 p.2 q.1 q.2
        · exact Int.le_refl 0
        · exact am_gm_sym_neg (g [p.1, p.2]) (g [q.1, q.2])
      have h2 :
          bSum ((pairsNat N).map (fun p =>
            bSum ((pairsNat N).map (fun q =>
              if isDisjointDouble3AP p.1 p.2 q.1 q.2 then g [p.1, p.2] * g [p.1, p.2] + g [q.1, q.2] * g [q.1, q.2] else 0)))) =
          2 * bSum ((pairsNat N).map (fun p =>
            (((pairsNat N).filter (fun q => isDisjointDouble3AP p.1 p.2 q.1 q.2)).length : Int) * (g [p.1, p.2] * g [p.1, p.2]))) := by
        have hadd :
            bSum ((pairsNat N).map (fun p =>
              bSum ((pairsNat N).map (fun q =>
                if isDisjointDouble3AP p.1 p.2 q.1 q.2 then g [p.1, p.2] * g [p.1, p.2] + g [q.1, q.2] * g [q.1, q.2] else 0)))) =
            bSum ((pairsNat N).map (fun p =>
              bSum ((pairsNat N).map (fun q =>
                if isDisjointDouble3AP p.1 p.2 q.1 q.2 then g [p.1, p.2] * g [p.1, p.2] else 0)))) +
            bSum ((pairsNat N).map (fun p =>
              bSum ((pairsNat N).map (fun q =>
                if isDisjointDouble3AP p.1 p.2 q.1 q.2 then g [q.1, q.2] * g [q.1, q.2] else 0)))) := by
          rw [← bSum_map_add]
          refine bSum_map_congr _ _ _ (fun p _ => ?_)
          rw [← bSum_map_add]
          refine bSum_map_congr _ _ _ (fun q _ => ?_)
          cases isDisjointDouble3AP p.1 p.2 q.1 q.2 <;> simp
        rw [hadd]
        have hL :
            bSum ((pairsNat N).map (fun p =>
              bSum ((pairsNat N).map (fun q =>
                if isDisjointDouble3AP p.1 p.2 q.1 q.2 then g [p.1, p.2] * g [p.1, p.2] else 0)))) =
            bSum ((pairsNat N).map (fun p =>
              (((pairsNat N).filter (fun q => isDisjointDouble3AP p.1 p.2 q.1 q.2)).length : Int) * (g [p.1, p.2] * g [p.1, p.2]))) := by
          refine bSum_map_congr _ _ _ (fun p _ => ?_)
          rw [bSum_filter_add, bSum_map_const]
        have hR :
            bSum ((pairsNat N).map (fun p =>
              bSum ((pairsNat N).map (fun q =>
                if isDisjointDouble3AP p.1 p.2 q.1 q.2 then g [q.1, q.2] * g [q.1, q.2] else 0)))) =
            bSum ((pairsNat N).map (fun p =>
              (((pairsNat N).filter (fun q => isDisjointDouble3AP p.1 p.2 q.1 q.2)).length : Int) * (g [p.1, p.2] * g [p.1, p.2]))) := by
          rw [bSum_swap]
          refine bSum_map_congr _ _ _ (fun q _ => ?_)
          have hsymm :
              bSum ((pairsNat N).map (fun p =>
                if isDisjointDouble3AP p.1 p.2 q.1 q.2 then g [q.1, q.2] * g [q.1, q.2] else 0)) =
              bSum ((pairsNat N).map (fun p =>
                if isDisjointDouble3AP q.1 q.2 p.1 p.2 then g [q.1, q.2] * g [q.1, q.2] else 0)) := by
            refine bSum_map_congr _ _ _ (fun p _ => ?_)
            rw [isDisjointDouble3AP_symm]
          rw [hsymm, bSum_filter_add, bSum_map_const]
        rw [hL, hR]; omega
      have h3 :
          bSum ((pairsNat N).map (fun p =>
            (((pairsNat N).filter (fun q => isDisjointDouble3AP p.1 p.2 q.1 q.2)).length : Int) * (g [p.1, p.2] * g [p.1, p.2]))) ≤
          18 * S2sq := by
        dsimp [S2sq]
        rw [← bSum_map_mul_left]
        refine bSum_map_le _ _ _ (fun p hp => ?_)
        have hdeg := deg_double_3ap_le N p.1 p.2 (mem_pairsNat.mp hp).1
        exact Int.mul_le_mul_of_nonneg_right (by omega) (int_sq_nonneg _)
      omega
    have hmul := Int.mul_le_mul_of_nonneg_left hsum_le hcoeff_nn
    have e : ((N : Int) * (A * A * A * A) * (B - A)) * (36 * S2sq) =
             36 * (N : Int) * (A * A * A * A) * (B - A) * S2sq := by ac_rfl
    omega
  -- Combine ALL diagonal and error bounds using the hypothesis `hcond`!
  have hcond_int :
      3 * (N : Int) * (A * A * A) + 6 * A * (B - A) * (B + A) ≤ (B - A) * (B - A) * (B - A) := by
    have hle : ((3 * N * a ^ 3 + 6 * a * (b - a) * (b + a) : Nat) : Int) ≤ (((b - a) ^ 3 : Nat) : Int) :=
      Int.ofNat_le.mpr hcond
    have hba : ((b - a : Nat) : Int) = B - A := by omega
    have ha3 : (a : Int) ^ 3 = A * A * A := by simp [Int.pow_succ]; dsimp [A]
    have hba3 : (B - A) ^ 3 = (B - A) * (B - A) * (B - A) := by simp [Int.pow_succ]
    push_cast at hle
    rw [hba, ha3, hba3] at hle
    exact hle
  have hS2_coeff :
      6 * (N : Int) * (N : Int) * (A * A * A * A * A) +
      12 * (N : Int) * (A * A * A) * (B - A) * (B - 2 * A) +
      36 * (N : Int) * (A * A * A * A) * (B - A) ≤
      2 * (N : Int) * (A * A) * (B - A) * (B - A) * (B - A) := by
    have hfac_nn : 0 ≤ 2 * (N : Int) * (A * A) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (int_sq_nonneg A)
    have hmul := Int.mul_le_mul_of_nonneg_left hcond_int hfac_nn
    have eL : 2 * (N : Int) * (A * A) * (3 * (N : Int) * (A * A * A) + 6 * A * (B - A) * (B + A)) =
        6 * (N : Int) * (N : Int) * (A * A * A * A * A) +
        12 * (N : Int) * (A * A * A) * (B - A) * (B - 2 * A) +
        36 * (N : Int) * (A * A * A * A) * (B - A) := by
      rw [Int.mul_add]
      have p1 : 2 * (N : Int) * (A * A) * (3 * (N : Int) * (A * A * A)) =
                6 * (N : Int) * (N : Int) * (A * A * A * A * A) := by
        have h23 : (2 : Int) * 3 = 6 := rfl
        have : 2 * (N : Int) * (A * A) * (3 * (N : Int) * (A * A * A)) =
               ((2 : Int) * 3) * ((N : Int) * (N : Int) * (A * A * A * A * A)) := by ac_rfl
        rw [this, h23]; ac_rfl
      have p2 : 2 * (N : Int) * (A * A) * (6 * A * (B - A) * (B + A)) =
                12 * (N : Int) * (A * A * A) * (B - A) * (B - 2 * A) +
                36 * (N : Int) * (A * A * A * A) * (B - A) := by
        have hlin : (B + A) = (B - 2 * A) + 3 * A := by omega
        rw [hlin, Int.mul_add, Int.mul_add]
        have q1 : 2 * (N : Int) * (A * A) * (6 * A * (B - A) * (B - 2 * A)) =
                  12 * (N : Int) * (A * A * A) * (B - A) * (B - 2 * A) := by
          have h26 : (2 : Int) * 6 = 12 := rfl
          have : 2 * (N : Int) * (A * A) * (6 * A * (B - A) * (B - 2 * A)) =
                 ((2 : Int) * 6) * ((N : Int) * (A * A * A) * (B - A) * (B - 2 * A)) := by ac_rfl
          rw [this, h26]; ac_rfl
        have q2 : 2 * (N : Int) * (A * A) * (6 * A * (B - A) * (3 * A)) =
                  36 * (N : Int) * (A * A * A * A) * (B - A) := by
          have h263 : (2 : Int) * 6 * 3 = 36 := rfl
          have : 2 * (N : Int) * (A * A) * (6 * A * (B - A) * (3 * A)) =
                 ((2 : Int) * 6 * 3) * ((N : Int) * (A * A * A * A) * (B - A)) := by ac_rfl
          rw [this, h263]; ac_rfl
        rw [q1, q2]
      rw [p1, p2]; omega
    have eR : 2 * (N : Int) * (A * A) * ((B - A) * (B - A) * (B - A)) =
              2 * (N : Int) * (A * A) * (B - A) * (B - A) * (B - A) := by ac_rfl
    omega
  have hS2_tot := Int.mul_le_mul_of_nonneg_right hS2_coeff hS2nn
  have eD1 : M * (A * (B - A) * S1sq) = 2 * (N : Int) * A * (B - A) * (B - A) * S1sq := by
    dsimp [M]; ac_rfl
  have eD2 : M * (A * A * (B - A) * (B - A) * S2sq) =
             2 * (N : Int) * (A * A) * (B - A) * (B - A) * (B - A) * S2sq := by
    dsimp [M]; ac_rfl
  rw [Int.mul_add, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add, eD1, eD2]
  rw [Int.add_mul, Int.add_mul] at hS2_tot
  omega

/-! ### 9. Constructive Cube-Root Witness & Explicit All-`N` `Ω(N^{2/3})` Corollaries -/

/-- Constructive ceiling integer cube root `natCbrtUp m`: smallest `k ≤ m` with `m ≤ k^3`. -/
def natCbrtUpAux (m : Nat) : Nat → Nat → Nat
  | 0, k => k
  | fuel + 1, k => if m ≤ k * k * k then k else natCbrtUpAux m fuel (k + 1)

def natCbrtUp (m : Nat) : Nat := natCbrtUpAux m m 0

private theorem natCbrtUpAux_spec (m : Nat) :
    ∀ fuel k, m ≤ (k + fuel) * (k + fuel) * (k + fuel) →
      (∀ j < k, j * j * j < m) →
      let r := natCbrtUpAux m fuel k
      m ≤ r * r * r ∧ ∀ j < r, j * j * j < m := by
  intro fuel
  induction fuel with
  | zero =>
    intro k hbound hlt
    simp only [natCbrtUpAux, Nat.add_zero] at hbound ⊢
    exact ⟨hbound, hlt⟩
  | succ f ih =>
    intro k hbound hlt
    simp only [natCbrtUpAux]
    by_cases h : m ≤ k * k * k
    · have hite : (if m ≤ k * k * k then k else natCbrtUpAux m f (k + 1)) = k := by simp [h]
      rw [hite]; exact ⟨h, hlt⟩
    · have hite : (if m ≤ k * k * k then k else natCbrtUpAux m f (k + 1)) = natCbrtUpAux m f (k + 1) := by simp [h]
      rw [hite]
      have hbound' : m ≤ (k + 1 + f) * (k + 1 + f) * (k + 1 + f) := by
        have heq : k + 1 + f = k + (f + 1) := by omega
        rw [heq]; exact hbound
      have hlt' : ∀ j < k + 1, j * j * j < m := by
        intro j hj
        by_cases hjk : j < k
        · exact hlt j hjk
        · have heq : j = k := by omega
          subst heq; omega
      exact ih (k + 1) hbound' hlt'

theorem natCbrtUp_spec (m : Nat) :
    m ≤ (natCbrtUp m) ^ 3 ∧ (0 < natCbrtUp m → (natCbrtUp m - 1) ^ 3 < m) := by
  have h0 : m ≤ (0 + m) * (0 + m) * (0 + m) := by
    simp only [Nat.zero_add]
    cases m with
    | zero => omega
    | succ n =>
      have h1 : 1 ≤ n + 1 := by omega
      have h2 : n + 1 ≤ (n + 1) * (n + 1) := Nat.le_mul_of_pos_right _ (by omega)
      have h3 : (n + 1) * (n + 1) ≤ (n + 1) * (n + 1) * (n + 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
  have ⟨hge, hlt⟩ := natCbrtUpAux_spec m m 0 h0 (fun j hj => by omega)
  have hpow : ∀ x : Nat, x ^ 3 = x * x * x := fun x => by simp [Nat.pow_succ]
  refine ⟨?_, ?_⟩
  · rw [hpow]; exact hge
  · intro hpos; rw [hpow]; dsimp only [natCbrtUp] at hpos ⊢; exact hlt (natCbrtUpAux m m 0 - 1) (by omega)

/-- Helper polynomial inequality: for all `b ≥ 16`, `(b - 4)^3 + 6*(b - 1)*(b + 1) ≤ (b - 1)^3`. -/
private theorem nat_cube_add (m c : Nat) :
    (m + c) * (m + c) * (m + c) = m * m * m + 3 * c * (m * m) + 3 * c * c * m + c * c * c := by
  have hsq : (m + c) * (m + c) = m * m + 2 * c * m + c * c := by
    simp only [Nat.mul_add, Nat.add_mul]
    have h1 : m * c = c * m := Nat.mul_comm m c
    have h2 : 2 * c * m = c * m + c * m := by
      have : 2 * c = c + c := by omega
      rw [this, Nat.add_mul]
    rw [h1, h2]; omega
  rw [hsq]
  simp only [Nat.mul_add, Nat.add_mul]
  have e1 : 2 * c * m * m = 2 * c * (m * m) := by ac_rfl
  have e2 : m * m * c = c * (m * m) := by ac_rfl
  have e3 : 2 * c * m * c = 2 * c * c * m := by ac_rfl
  have e4 : c * c * m = c * c * m := rfl
  have e5 : 3 * c * (m * m) = c * (m * m) + 2 * c * (m * m) := by
    rw [← Nat.add_mul]; congr 1; omega
  have e6 : 3 * c * c * m = 2 * c * c * m + c * c * m := by
    have : 3 * c * c = 2 * c * c + c * c := by
      have : 3 * c = 2 * c + c := by omega
      rw [this, Nat.add_mul]
    rw [this, Nat.add_mul]
  rw [e1, e2, e3, e5, e6]; omega

private theorem poly_slack_ge16 {b : Nat} (hb : 16 ≤ b) :
    (b - 4) ^ 3 + 6 * (b - 1) * (b + 1) ≤ (b - 1) ^ 3 := by
  have hpow : ∀ x : Nat, x ^ 3 = x * x * x := fun x => by simp [Nat.pow_succ]
  rw [hpow, hpow]
  obtain ⟨m, rfl⟩ : ∃ m, b = m + 16 := ⟨b - 16, by omega⟩
  have e1 : m + 16 - 4 = m + 12 := by omega
  have e2 : m + 16 - 1 = m + 15 := by omega
  have e3 : m + 16 + 1 = m + 17 := by omega
  rw [e1, e2, e3, nat_cube_add m 12, nat_cube_add m 15]
  have hquad : 6 * (m + 15) * (m + 17) = 6 * (m * m) + 192 * m + 1530 := by
    simp only [Nat.mul_add, Nat.add_mul]
    have c1 : 6 * m * m = 6 * (m * m) := by ac_rfl
    have c2 : 6 * m * 17 = 102 * m := by
      have : 6 * m * 17 = (6 * 17) * m := by ac_rfl
      rw [this]
    have c3 : 6 * 15 * m = 90 * m := rfl
    rw [c1, c2, c3]; omega
  rw [hquad]; omega

/-- UNCONDITIONAL ALL-`N ≥ 1000` ORDER-2 LASSERRE `Ω(N^{2/3})` BARRIER THEOREM:
    For EVERY `N ≥ 1000`, there exist `D > 0` and an Order-2 Lasserre feasible moment
    functional `μ` on `H_3(N)` satisfying:
      `8 * (sumObjInterval N μ)^3 ≥ N^2 * D^3`
    (equivalently, `L_2(H_3(N)) ≥ (1/2) * N^{2/3}` for EVERY `N ≥ 1000`!). -/
theorem lasserre2_interval_cubic_barrier {N : Nat} (hN : 1000 ≤ N) :
    ∃ D : Nat, ∃ μ : List Nat → Int,
      FeasibleL2Interval N D μ ∧
      (N : Int) * (N : Int) * ((D : Int) * (D : Int) * (D : Int)) ≤
        8 * (sumObjInterval N μ * sumObjInterval N μ * sumObjInterval N μ) := by
  have ⟨hk_ge, hk_lt⟩ := natCbrtUp_spec (3 * N)
  generalize hkdef : natCbrtUp (3 * N) = k at hk_ge hk_lt
  have hk15 : 15 ≤ k := by
    by_cases h : k < 15
    · exfalso
      have hk14 : k ≤ 14 := by omega
      have hpow : k ^ 3 ≤ 14 ^ 3 := Nat.pow_le_pow_left hk14 3
      have h14 : 14 ^ 3 = 2744 := by decide
      omega
    · omega
  let b := k + 4
  have hb16 : 16 ≤ b := by omega
  have hcond : 3 * N * 1 ^ 3 + 6 * 1 * (b - 1) * (b + 1) ≤ (b - 1) ^ 3 := by
    have hs := poly_slack_ge16 hb16
    have hb4 : b - 4 = k := by omega
    rw [hb4] at hs
    simp only [Nat.one_pow, Nat.mul_one]
    omega
  have hfeas := lasserre2_bernoulli_feasible (N := N) (a := 1) (b := b) (by omega) (by omega) (by omega) hcond
  refine ⟨b ^ 4, muBern 1 b, hfeas, ?_⟩
  rw [sumObjInterval_muBern]
  have hb3_le : b ^ 3 ≤ 8 * N := by
    have hlt3 : (k - 1) ^ 3 < 3 * N := hk_lt (by omega)
    obtain ⟨m, hm⟩ : ∃ m, k = m + 15 := ⟨k - 15, by omega⟩
    have hpow : ∀ x : Nat, x ^ 3 = x * x * x := fun x => by simp [Nat.pow_succ]
    have he1 : k - 1 = m + 14 := by omega
    have he2 : b = m + 19 := by omega
    rw [he1, hpow, nat_cube_add m 14] at hlt3
    rw [he2, hpow, nat_cube_add m 19]
    omega
  have hb3_int : ((b : Int) * b * b) ≤ 8 * (N : Int) := by
    have h1 := Int.ofNat_le.mpr hb3_le
    push_cast at h1
    have hpow : (b : Int) ^ 3 = (b : Int) * b * b := by simp [Int.pow_succ]
    omega
  have hNN : (0 : Int) ≤ (N : Int) * (N : Int) * ((b : Int) ^ 9) := by
    have h1 : (0 : Int) ≤ (N : Int) * (N : Int) := Int.mul_nonneg (by omega) (by omega)
    have h2 : (0 : Int) ≤ ((b ^ 9 : Nat) : Int) := Int.natCast_nonneg _
    have h3 : ((b ^ 9 : Nat) : Int) = (b : Int) ^ 9 := by push_cast; rfl
    rw [← h3]; exact Int.mul_nonneg h1 h2
  have hmul := Int.mul_le_mul_of_nonneg_left hb3_int hNN
  have hb4_eq : ((b ^ 4 : Nat) : Int) = (b : Int) * b * b * b := by simp [Nat.pow_succ]
  have hb3_eq : ((1 * b ^ 3 : Nat) : Int) = (b : Int) * b * b := by simp [Nat.pow_succ]
  have hb9_eq : (b : Int) ^ 9 = ((b : Int) * b * b) * ((b : Int) * b * b) * ((b : Int) * b * b) := by
    simp [Int.pow_succ]; ac_rfl
  rw [hb4_eq, hb3_eq]
  rw [hb9_eq] at hmul
  have eL : (N : Int) * (N : Int) * (((b : Int) * b * b * b) * ((b : Int) * b * b * b) * ((b : Int) * b * b * b)) =
      (N : Int) * (N : Int) * (((b : Int) * b * b) * ((b : Int) * b * b) * ((b : Int) * b * b)) * ((b : Int) * b * b) := by
    ac_rfl
  have eR : 8 * (((N : Int) * ((b : Int) * b * b)) * ((N : Int) * ((b : Int) * b * b)) * ((N : Int) * ((b : Int) * b * b))) =
      (N : Int) * (N : Int) * (((b : Int) * b * b) * ((b : Int) * b * b) * ((b : Int) * b * b)) * (8 * (N : Int)) := by
    ac_rfl
  rw [eL, eR]; exact hmul

/-- UNIVERSAL ALL-`N ≥ 1` EXPLICIT LOWER BOUND (no `N ≥ 1000` cutoff needed):
    For EVERY `N ≥ 1`, there exist `D > 0` and `μ` with `FeasibleL2Interval N D μ` such that
      `sumObjInterval N μ * (natCbrtUp (3 * N) + 16) ≥ N * D`. -/
theorem lasserre2_interval_all_N {N : Nat} (hN : 1 ≤ N) :
    ∃ D : Nat, ∃ μ : List Nat → Int,
      FeasibleL2Interval N D μ ∧
      (N : Int) * (D : Int) ≤ sumObjInterval N μ * ((natCbrtUp (3 * N) + 16 : Nat) : Int) := by
  have ⟨hk_ge, _⟩ := natCbrtUp_spec (3 * N)
  generalize hkdef : natCbrtUp (3 * N) = k at hk_ge ⊢
  let b := k + 16
  have hb16 : 16 ≤ b := by omega
  have hcond : 3 * N * 1 ^ 3 + 6 * 1 * (b - 1) * (b + 1) ≤ (b - 1) ^ 3 := by
    have hs := poly_slack_ge16 hb16
    have hk_le : k ^ 3 ≤ (b - 4) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    simp only [Nat.one_pow, Nat.mul_one]
    omega
  have hfeas := lasserre2_bernoulli_feasible (N := N) (a := 1) (b := b) hN (by omega) (by omega) hcond
  refine ⟨b ^ 4, muBern 1 b, hfeas, ?_⟩
  rw [sumObjInterval_muBern]
  have hb4 : ((b ^ 4 : Nat) : Int) = ((1 * b ^ 3 : Nat) : Int) * (b : Int) := by
    simp only [Nat.one_mul, Nat.pow_succ]; push_cast; rfl
  rw [hb4]
  have e : (N : Int) * (((1 * b ^ 3 : Nat) : Int) * (b : Int)) =
           (N : Int) * ((1 * b ^ 3 : Nat) : Int) * (b : Int) := by ac_rfl
  exact Int.le_of_eq e

end NeonSpectralSos
