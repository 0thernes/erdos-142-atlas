module

/-!
# Order-2 Lasserre (Degree-4 Boolean Sum-of-Squares) Spectral Duality on Cyclic Groups `ℤ_p`

Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, zero-`Classical.choice`
(`propext` and `Quot.sound` only) Lean 4.35.0 formalization of:

1. **Exact Cyclic 3-AP-Free Capacity (`Cyclic3APFree p S`, `cyclicCard p S`)** and
   **Order-2 Boolean Lasserre Feasibility (`FeasibleL2Cyclic p D μ`)** on `ℤ / pℤ` (`p ≥ 3`).
2. **Unconditional Derived Moment Bounds** (`row_nonneg`, `row_le_D`, `abs_le_D`,
   `integral_L2Cyclic_feasible`): every feasible Order-2 Lasserre moment functional satisfies
   `0 ≤ μ(I) ≤ D` for `|I| ≤ 2` and `|μ(U)| ≤ D` for `|U| ≤ 4`; every `Cyclic3APFree p S`
   lifts to a rank-1 `FeasibleL2Cyclic p 1` point with objective `cyclicCard p S`.
3. **Exact `AGL(1, ℤ_p)` Symmetry Averaging (`μAvg`)**:
   For any prime modulus `p` (verified via a modular inverse table `ValidInvTab p invTab`),
   averaging `μ` over all `p * (p - 1)` affine maps `x ↦ (a * x + s) % p` (`1 ≤ a < p`, `s < p`)
   preserves `FeasibleL2Cyclic`, multiplies the scale by `p * (p - 1)`, makes every singleton
   equal `(p - 1) * sumObj p μ`, and renders `μAvg` strictly `AGL(1, ℤ_p)`-invariant.
4. **Zero-Float Integer-Cosine Sum-of-Squares Soundness (`agl_sos_bound_L2`, `agl_sos_bound_cap3`)**:
   Eliminates all floating-point numbers and irrational `cos(2πm/p)` / `√p` values by replacing
   exact Fourier modes with integer-rounded cosine vectors `cVec : Array Int` and autocorrelation
   tables `R_c[t] = ∑_m c_m c_{m+t}`. Proves that any certificate passing the O(p · H²) exact
   integer orbit-accumulation check yields an UNCONDITIONAL upper bound on:
   - `sumObj p μ` for EVERY `FeasibleL2Cyclic p D μ`, and
   - `cyclicCard p S` for EVERY `Cyclic3APFree p S` (zero combinatorial search!).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace NeonSpectralSos

/-! ### 1. Pure Core Integer Helpers & Finite Sums -/

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [heq] at hmul
    exact hmul

theorem int_le_of_mul_pos_left {c a b : Int} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · exfalso
    have hlt : 0 < a - b := by omega
    have hpos : 0 < c * (a - b) := Int.mul_pos hc hlt
    rw [Int.mul_sub] at hpos
    omega

theorem int_lt_of_mul_pos_left {c a b : Int} (hc : 0 < c) (h : c * a < c * b) : a < b := by
  by_cases hab : a < b
  · exact hab
  · exfalso
    have hge : 0 ≤ a - b := by omega
    have hnn : 0 ≤ c * (a - b) := Int.mul_nonneg (by omega) hge
    rw [Int.mul_sub] at hnn
    omega

def sumNat : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumNat n f + f n

theorem sumNat_zero (f : Nat → Int) : sumNat 0 f = 0 := rfl

theorem sumNat_succ (n : Nat) (f : Nat → Int) :
    sumNat (n + 1) f = sumNat n f + f n := rfl

theorem sumNat_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumNat_succ, sumNat_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),
      h k (Nat.lt_succ_self k)]

theorem sumNat_add (n : Nat) (f g : Nat → Int) :
    sumNat n (fun i => f i + g i) = sumNat n f + sumNat n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumNat_succ, sumNat_succ, sumNat_succ, ih]
    omega

theorem sumNat_const (n : Nat) (c : Int) :
    sumNat n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih =>
    rw [sumNat_succ, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]

theorem sumNat_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumNat n (fun i => c * f i) = c * sumNat n f := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih =>
    rw [sumNat_succ, sumNat_succ, ih, Int.mul_add]

theorem sumNat_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    sumNat n (fun i => f i * c) = sumNat n f * c := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih =>
    rw [sumNat_succ, sumNat_succ, ih, Int.add_mul]

theorem sumNat_nonneg {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sumNat n f := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih =>
    rw [sumNat_succ]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem sumNat_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumNat m (fun i => sumNat n (fun j => f i j)) =
      sumNat n (fun j => sumNat m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumNat_zero]
    rw [sumNat_congr (g := fun _ => (0 : Int)) (fun _ _ => rfl), sumNat_const, Int.mul_zero]
  | succ k ih =>
    rw [sumNat_succ, ih, ← sumNat_add]
    exact sumNat_congr (fun j _ => (sumNat_succ k (fun i => f i j)).symm)

theorem sumNat_le_sumNat {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i ≤ g i) :
    sumNat n f ≤ sumNat n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    rw [sumNat_succ, sumNat_succ]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

/-- Bijection invariance for finite `sumNat n` via an explicit inverse on `[0, n)`. -/
theorem sumNat_bij {n : Nat} (φ ψ : Nat → Nat) (f : Nat → Int)
    (hφ : ∀ i, i < n → φ i < n)
    (hψ : ∀ j, j < n → ψ j < n)
    (hleft : ∀ i, i < n → ψ (φ i) = i)
    (hright : ∀ j, j < n → φ (ψ j) = j) :
    sumNat n (fun i => f (φ i)) = sumNat n f := by
  have hL : sumNat n (fun i => f (φ i)) =
      sumNat n (fun i => sumNat n (fun k => if φ i = k then f k else 0)) := by
    refine sumNat_congr (fun i hi => ?_)
    have hsingle : ∀ m, m ≤ n →
        sumNat m (fun k => if φ i = k then f k else 0) = if φ i < m then f (φ i) else 0 := by
      intro m
      induction m with
      | zero => intro _; simp [sumNat]
      | succ m ih =>
        intro hm
        rw [sumNat_succ, ih (by omega)]
        by_cases hlt : φ i < m
        · have hne : φ i ≠ m := by omega
          have hlt2 : φ i < m + 1 := by omega
          simp [hlt, hne, hlt2]
        · by_cases heq : φ i = m
          · simp [heq]
          · have hnot : ¬ (φ i < m + 1) := by omega
            simp [hlt, heq, hnot]
    have h1 := hsingle n (Nat.le_refl n)
    have hlt := hφ i hi
    simp [hlt] at h1
    exact h1.symm
  rw [hL, sumNat_swap]
  refine sumNat_congr (fun k hk => ?_)
  have hsingle2 : ∀ m, m ≤ n →
      sumNat m (fun i => if φ i = k then f k else 0) = if ψ k < m then f k else 0 := by
    intro m
    induction m with
    | zero => intro _; simp [sumNat]
    | succ m ih =>
      intro hm
      rw [sumNat_succ, ih (by omega)]
      have hiff : φ m = k ↔ m = ψ k := by
        constructor
        · intro heq
          have := congrArg ψ heq
          rw [hleft m (by omega)] at this
          exact this
        · intro heq
          subst heq
          exact hright k hk
      by_cases hlt : ψ k < m
      · have hne : m ≠ ψ k := by omega
        have hne2 : φ m ≠ k := fun h => hne (hiff.mp h)
        have hlt2 : ψ k < m + 1 := by omega
        simp [hlt, hne2, hlt2]
      · by_cases heq : ψ k = m
        · have hphi : φ m = k := hiff.mpr heq.symm
          have hlt2 : ψ k < m + 1 := by omega
          simp [hlt, hphi, hlt2]
        · have hne2 : φ m ≠ k := fun h => heq (hiff.mp h).symm
          have hnot : ¬ (ψ k < m + 1) := by omega
          simp [hlt, hne2, hnot]
  have h2 := hsingle2 n (Nat.le_refl n)
  have hlt := hψ k hk
  simp [hlt] at h2
  exact h2

def listSumInt : List Int → Int
  | [] => 0
  | x :: xs => x + listSumInt xs

theorem listSumInt_append (l1 l2 : List Int) :
    listSumInt (l1 ++ l2) = listSumInt l1 + listSumInt l2 := by
  induction l1 with
  | nil => simp [listSumInt]
  | cons x xs ih => simp [listSumInt, ih]; omega

theorem listSumInt_map_add {α : Type} (l : List α) (f g : α → Int) :
    listSumInt (l.map (fun x => f x + g x)) = listSumInt (l.map f) + listSumInt (l.map g) := by
  induction l with
  | nil => simp [listSumInt]
  | cons x xs ih => simp [listSumInt, ih]; omega

theorem listSumInt_map_mul_left {α : Type} (c : Int) (l : List α) (f : α → Int) :
    listSumInt (l.map (fun x => c * f x)) = c * listSumInt (l.map f) := by
  induction l with
  | nil => simp [listSumInt]
  | cons x xs ih => simp [listSumInt, ih, Int.mul_add]

theorem listSumInt_map_mul_right {α : Type} (c : Int) (l : List α) (f : α → Int) :
    listSumInt (l.map (fun x => f x * c)) = listSumInt (l.map f) * c := by
  induction l with
  | nil => simp [listSumInt]
  | cons x xs ih => simp [listSumInt, ih, Int.add_mul]

theorem listSumInt_map_nonneg {α : Type} (l : List α) (f : α → Int)
    (h : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ listSumInt (l.map f) := by
  induction l with
  | nil => simp [listSumInt]
  | cons x xs ih =>
    simp only [List.map_cons, listSumInt]
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

theorem listSumInt_map_congr {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ x ∈ l, f x = g x) : listSumInt (l.map f) = listSumInt (l.map g) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, listSumInt]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem listSumInt_sumNat_swap {α : Type} (l : List α) (n : Nat) (f : α → Nat → Int) :
    listSumInt (l.map (fun x => sumNat n (fun i => f x i))) =
      sumNat n (fun i => listSumInt (l.map (fun x => f x i))) := by
  induction l with
  | nil =>
    simp only [List.map_nil, listSumInt]
    rw [sumNat_const, Int.mul_zero]
  | cons x xs ih =>
    simp only [List.map_cons, listSumInt, ih, ← sumNat_add]

theorem listSumInt_range (n : Nat) (f : Nat → Int) :
    listSumInt ((List.range n).map f) = sumNat n f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, listSumInt_append, ih]
    simp [listSumInt, sumNat]

private theorem listSumInt_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → Int) :
    listSumInt ((l.flatMap g).map f) = listSumInt (l.map (fun a => listSumInt ((g a).map f))) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons, List.map_append, listSumInt_append, List.map_cons, listSumInt, ih]

/-! ### 2. Cyclic 3-AP-Free Sets and Order-2 Boolean Lasserre Model on `ℤ_p` -/

/-- A subset `S : Fin p → Bool` of `ℤ / pℤ` is cyclically 3-AP-free if it contains no
    nonconstant 3-term arithmetic progression `a, a+d, a+2d (mod p)` with `0 < d < p`. -/
def Cyclic3APFree (p : Nat) (S : Fin p → Bool) : Prop :=
  ∀ a d : Nat, (ha : a < p) → 0 < d → d < p →
    ¬ (S ⟨a, ha⟩ = true ∧
       S ⟨(a + d) % p, Nat.mod_lt _ (by omega)⟩ = true ∧
       S ⟨(a + 2 * d) % p, Nat.mod_lt _ (by omega)⟩ = true)

/-- Cardinality of `S : Fin p → Bool` as an integer sum over `0..p-1`. -/
def cyclicCardInt (p : Nat) (S : Fin p → Bool) : Int :=
  sumNat p (fun i => if h : i < p then (if S ⟨i, h⟩ then 1 else 0) else 0)

/-- Cardinality of `S : Fin p → Bool` as a `Nat`. -/
def cyclicCard (p : Nat) (S : Fin p → Bool) : Nat :=
  ((List.finRange p).filter S).length

private theorem count_range_eq_sumNat (p : Nat) (S : Fin p → Bool) :
    ∀ k, k ≤ p →
      (((List.range k).filter (fun i => if h : i < p then S ⟨i, h⟩ else false)).length : Int) =
      sumNat k (fun i => if h : i < p then (if S ⟨i, h⟩ then 1 else 0) else 0) := by
  intro k
  induction k with
  | zero => intro _; simp [sumNat]
  | succ m ih =>
    intro hm
    rw [List.range_succ, List.filter_append, List.length_append, Int.natCast_add, ih (by omega), sumNat_succ]
    have hlt : m < p := by omega
    simp only [List.filter_cons, List.filter_nil, hlt, ↓reduceDIte]
    cases S ⟨m, hlt⟩ <;> simp

private theorem finRange_filter_length (p : Nat) (S : Fin p → Bool) :
    ((List.finRange p).filter S).length =
      ((List.range p).filter (fun i => if h : i < p then S ⟨i, h⟩ else false)).length := by
  have hmap : ((List.finRange p).filter S).map Fin.val =
      (List.range p).filter (fun i => if h : i < p then S ⟨i, h⟩ else false) := by
    have h1 : (List.finRange p).map Fin.val = List.range p := by
      apply List.ext_getElem
      · simp
      · intro i _ _; simp
    have haux : ∀ (l : List (Fin p)),
        (l.filter S).map Fin.val =
        (l.map Fin.val).filter (fun i => if h : i < p then S ⟨i, h⟩ else false) := by
      intro l
      induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.filter_cons, List.map_cons, x.isLt, ↓reduceDIte]
        cases hx : S x
        · simp [ih]
        · simp [ih]
    rw [haux, h1]
  have := congrArg List.length hmap
  simpa [List.length_map] using this

theorem cyclicCard_eq_int (p : Nat) (S : Fin p → Bool) :
    (cyclicCard p S : Int) = cyclicCardInt p S := by
  unfold cyclicCard cyclicCardInt
  rw [finRange_filter_length p S]
  exact count_range_eq_sumNat p S p (Nat.le_refl p)

/-- Residue membership of `r < p` in a list `U : List Nat` modulo `p`. -/
def memMod (p r : Nat) (U : List Nat) : Prop :=
  ∃ x ∈ U, x % p = r

/-- Two lists have the same residue set modulo `p`. -/
def sameRes (p : Nat) (U V : List Nat) : Prop :=
  ∀ r, r < p → (memMod p r U ↔ memMod p r V)

theorem sameRes_refl (p : Nat) (U : List Nat) : sameRes p U U :=
  fun _ _ => Iff.rfl

theorem sameRes_symm {p : Nat} {U V : List Nat} (h : sameRes p U V) : sameRes p V U :=
  fun r hr => (h r hr).symm

theorem sameRes_trans {p : Nat} {U V W : List Nat} (h1 : sameRes p U V) (h2 : sameRes p V W) :
    sameRes p U W :=
  fun r hr => (h1 r hr).trans (h2 r hr)

theorem sameRes_append_self (p : Nat) (U : List Nat) : sameRes p (U ++ U) U := by
  intro r _
  constructor
  · rintro ⟨x, hx, hr⟩
    rcases List.mem_append.mp hx with h | h <;> exact ⟨x, h, hr⟩
  · rintro ⟨x, hx, hr⟩
    exact ⟨x, List.mem_append_left U hx, hr⟩

theorem sameRes_append_comm (p : Nat) (U V : List Nat) : sameRes p (U ++ V) (V ++ U) := by
  intro r _
  constructor
  · rintro ⟨x, hx, hr⟩
    rcases List.mem_append.mp hx with h | h
    · exact ⟨x, List.mem_append_right V h, hr⟩
    · exact ⟨x, List.mem_append_left U h, hr⟩
  · rintro ⟨x, hx, hr⟩
    rcases List.mem_append.mp hx with h | h
    · exact ⟨x, List.mem_append_right U h, hr⟩
    · exact ⟨x, List.mem_append_left V h, hr⟩

/-- `HasCyclic3AP p U` holds if `U` contains three residues `a, a+d, a+2d (mod p)` with `0 < d < p`. -/
def HasCyclic3AP (p : Nat) (U : List Nat) : Prop :=
  ∃ a d : Nat, a < p ∧ 0 < d ∧ d < p ∧
    memMod p a U ∧ memMod p ((a + d) % p) U ∧ memMod p ((a + 2 * d) % p) U

/-- Quadratic form `∑_{t1 ∈ f} ∑_{t2 ∈ f} t1.1 * t2.1 * μ (t1.2 ++ t2.2)` for a degree-≤2 polynomial `f`. -/
def quadForm (μ : List Nat → Int) (f : List (Int × List Nat)) : Int :=
  listSumInt (f.map (fun t1 =>
    listSumInt (f.map (fun t2 => t1.1 * t2.1 * μ (t1.2 ++ t2.2)))))

/-- Exact integer-scaled Order-2 Boolean Lasserre moment functional on `ℤ_p`. -/
structure FeasibleL2Cyclic (p D : Nat) (μ : List Nat → Int) : Prop where
  hp : 3 ≤ p
  D_pos : 0 < D
  norm : μ [] = (D : Int)
  set_inv : ∀ U V, sameRes p U V → μ U = μ V
  ap_zero : ∀ U, HasCyclic3AP p U → μ U = 0
  psd : ∀ f : List (Int × List Nat), (∀ t ∈ f, t.2.length ≤ 2) → 0 ≤ quadForm μ f

/-- Linear objective `∑_{i < p} μ [i]`. -/
def sumObj (p : Nat) (μ : List Nat → Int) : Int :=
  sumNat p (fun i => μ [i])

/-! ### 3. Unconditional Derived Moment Bounds (`0 ≤ μ(I) ≤ D`, `|μ(U)| ≤ D`) -/

theorem row_nonneg {p D : Nat} {μ : List Nat → Int} (h : FeasibleL2Cyclic p D μ)
    {I : List Nat} (hI : I.length ≤ 2) : 0 ≤ μ I := by
  have hpsd := h.psd [(1, I)] (by intro t ht; simp at ht; rw [ht]; exact hI)
  simp only [quadForm, List.map_cons, List.map_nil, listSumInt, Int.one_mul, Int.add_zero] at hpsd
  rw [h.set_inv (I ++ I) I (sameRes_append_self p I)] at hpsd
  exact hpsd

theorem row_le_D {p D : Nat} {μ : List Nat → Int} (h : FeasibleL2Cyclic p D μ)
    {I : List Nat} (hI : I.length ≤ 2) : μ I ≤ (D : Int) := by
  have hpsd := h.psd [(1, []), (-1, I)] (by
    intro t ht; simp at ht; rcases ht with rfl | rfl
    · decide
    · exact hI)
  simp only [quadForm, List.map_cons, List.map_nil, listSumInt,
    List.nil_append, List.append_nil] at hpsd
  rw [h.norm, h.set_inv (I ++ I) I (sameRes_append_self p I)] at hpsd
  omega

theorem union_abs_le_D {p D : Nat} {μ : List Nat → Int} (h : FeasibleL2Cyclic p D μ)
    {I J : List Nat} (hI : I.length ≤ 2) (hJ : J.length ≤ 2) :
    -(D : Int) ≤ μ (I ++ J) ∧ μ (I ++ J) ≤ (D : Int) := by
  have hI_le := row_le_D h hI
  have hJ_le := row_le_D h hJ
  have hp1 := h.psd [(1, I), (1, J)] (by
    intro t ht; simp at ht; rcases ht with rfl | rfl <;> assumption)
  have hm1 := h.psd [(1, I), (-1, J)] (by
    intro t ht; simp at ht; rcases ht with rfl | rfl <;> assumption)
  simp only [quadForm, List.map_cons, List.map_nil, listSumInt] at hp1 hm1
  rw [h.set_inv (I ++ I) I (sameRes_append_self p I),
      h.set_inv (J ++ J) J (sameRes_append_self p J),
      h.set_inv (J ++ I) (I ++ J) (sameRes_append_comm p J I)] at hp1 hm1
  omega

theorem abs_le_D {p D : Nat} {μ : List Nat → Int} (h : FeasibleL2Cyclic p D μ)
    {U : List Nat} (hU : U.length ≤ 4) :
    -(D : Int) ≤ μ U ∧ μ U ≤ (D : Int) := by
  have hsplit : U = U.take 2 ++ U.drop 2 := (List.take_append_drop 2 U).symm
  rw [hsplit]
  exact union_abs_le_D h (by simp; omega) (by simp; omega)

/-! ### 4. Integral Lifting: Every `Cyclic3APFree p S` Gives a Rank-1 `FeasibleL2Cyclic p 1` -/

def indVal (p : Nat) (S : Fin p → Bool) (U : List Nat) : Int :=
  if U.all (fun x => if h : x % p < p then S ⟨x % p, h⟩ else false) then 1 else 0

private theorem indVal_append (p : Nat) (S : Fin p → Bool) (U V : List Nat) :
    indVal p S (U ++ V) = indVal p S U * indVal p S V := by
  unfold indVal
  rw [List.all_append]
  cases U.all (fun x => if h : x % p < p then S ⟨x % p, h⟩ else false) <;>
  cases V.all (fun x => if h : x % p < p then S ⟨x % p, h⟩ else false) <;> rfl

theorem indVal_bounds (p : Nat) (S : Fin p → Bool) (U : List Nat) :
    0 ≤ indVal p S U ∧ indVal p S U ≤ 1 := by
  unfold indVal
  split <;> omega

theorem integral_L2Cyclic_feasible {p : Nat} (hp : 3 ≤ p) {S : Fin p → Bool}
    (hfree : Cyclic3APFree p S) :
    FeasibleL2Cyclic p 1 (indVal p S) := by
  have hp0 : 0 < p := by omega
  refine
    { hp := hp
      D_pos := by decide
      norm := rfl
      set_inv := ?_
      ap_zero := ?_
      psd := ?_ }
  · intro U V hsame
    unfold indVal
    have hiff : U.all (fun x => if h : x % p < p then S ⟨x % p, h⟩ else false) =
                V.all (fun x => if h : x % p < p then S ⟨x % p, h⟩ else false) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true]
      constructor
      · intro hU y hy
        have hyr : y % p < p := Nat.mod_lt y hp0
        obtain ⟨x, hx, hxr⟩ := (hsame (y % p) hyr).mpr ⟨y, hy, rfl⟩
        have h1 := hU x hx
        simp only [Nat.mod_lt x hp0, ↓reduceDIte] at h1
        simp only [hyr, ↓reduceDIte]
        have hfin : (⟨x % p, Nat.mod_lt x hp0⟩ : Fin p) = ⟨y % p, hyr⟩ := Fin.ext hxr
        rwa [← hfin]
      · intro hV x hx
        have hxr : x % p < p := Nat.mod_lt x hp0
        obtain ⟨y, hy, hyr⟩ := (hsame (x % p) hxr).mp ⟨x, hx, rfl⟩
        have h1 := hV y hy
        simp only [Nat.mod_lt y hp0, ↓reduceDIte] at h1
        simp only [hxr, ↓reduceDIte]
        have hfin : (⟨y % p, Nat.mod_lt y hp0⟩ : Fin p) = ⟨x % p, hxr⟩ := Fin.ext hyr
        rwa [← hfin]
    rw [hiff]
  · intro U ⟨a, d, ha, hd0, hdp, ⟨x0, hx0, h0⟩, ⟨x1, hx1, h1⟩, ⟨x2, hx2, h2⟩⟩
    unfold indVal
    cases hall : U.all (fun x => if h : x % p < p then S ⟨x % p, h⟩ else false)
    · rfl
    · exfalso
      have hall' := List.all_eq_true.mp hall
      have s0 := hall' x0 hx0
      have s1 := hall' x1 hx1
      have s2 := hall' x2 hx2
      simp only [Nat.mod_lt _ hp0, ↓reduceDIte] at s0 s1 s2
      have e0 : (⟨x0 % p, Nat.mod_lt x0 hp0⟩ : Fin p) = ⟨a, ha⟩ := Fin.ext h0
      have e1 : (⟨x1 % p, Nat.mod_lt x1 hp0⟩ : Fin p) = ⟨(a + d) % p, Nat.mod_lt _ hp0⟩ := Fin.ext h1
      have e2 : (⟨x2 % p, Nat.mod_lt x2 hp0⟩ : Fin p) = ⟨(a + 2 * d) % p, Nat.mod_lt _ hp0⟩ := Fin.ext h2
      rw [e0] at s0; rw [e1] at s1; rw [e2] at s2
      exact hfree a d ha hd0 hdp ⟨s0, s1, s2⟩
  · intro f _
    let val : Int := listSumInt (f.map (fun t => t.1 * indVal p S t.2))
    have hsq : quadForm (indVal p S) f = val * val := by
      unfold quadForm
      have h1 : ∀ t1 ∈ f,
          listSumInt (f.map (fun t2 => t1.1 * t2.1 * indVal p S (t1.2 ++ t2.2))) =
          (t1.1 * indVal p S t1.2) * val := by
        intro t1 _
        have h2 : ∀ t2 ∈ f,
            t1.1 * t2.1 * indVal p S (t1.2 ++ t2.2) =
            (t1.1 * indVal p S t1.2) * (t2.1 * indVal p S t2.2) := by
          intro t2 _
          rw [indVal_append p S t1.2 t2.2]
          ac_rfl
        rw [listSumInt_map_congr f _ _ h2, listSumInt_map_mul_left]
      rw [listSumInt_map_congr f _ _ h1, listSumInt_map_mul_right]
    rw [hsq]
    exact int_sq_nonneg val

theorem sumObj_indVal (p : Nat) (S : Fin p → Bool) :
    sumObj p (indVal p S) = (cyclicCard p S : Int) := by
  rw [cyclicCard_eq_int]
  unfold sumObj cyclicCardInt indVal
  refine sumNat_congr (fun i hi => ?_)
  have hmod : i % p = i := Nat.mod_eq_of_lt hi
  simp only [List.all_cons, List.all_nil, Bool.and_true, hi, ↓reduceDIte, hmod]

/-! ### 5. Exact `AGL(1, ℤ_p)` Symmetry Averaging (`μAvg`) -/

/-- Verified modular inverse table for prime `p ≥ 3`. -/
def ValidInvTab (p : Nat) (invTab : Array Nat) : Prop :=
  3 ≤ p ∧ invTab.size = p ∧
    ∀ a, 1 ≤ a → a < p →
      (a * invTab[a]!) % p = 1 ∧ 1 ≤ invTab[a]! ∧ invTab[a]! < p

/-- Decidable check for `ValidInvTab`. -/
def checkInvTab (p : Nat) (invTab : Array Nat) : Bool :=
  (3 ≤ p) && (invTab.size == p) &&
    ((List.range p).all (fun a =>
      if a == 0 then true
      else
        let inv := invTab[a]!
        ((a * inv) % p == 1) && (1 ≤ inv) && (inv < p)))

theorem validInvTab_of_check {p : Nat} {invTab : Array Nat}
    (hc : checkInvTab p invTab = true) : ValidInvTab p invTab := by
  unfold checkInvTab at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hc
  refine ⟨hc.1.1, hc.1.2, ?_⟩
  intro a ha1 hap
  have hmem := hc.2 a (List.mem_range.mpr hap)
  have hne : a ≠ 0 := by omega
  simp only [hne, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hmem
  exact ⟨hmem.1.1, hmem.1.2, hmem.2⟩

/-- Affine map `x ↦ (a * x + s) % p` applied elementwise to a list of residues. -/
def affMap (p a s : Nat) (U : List Nat) : List Nat :=
  U.map (fun x => (a * x + s) % p)

private theorem affMap_mod (p a s x : Nat) :
    (a * (x % p) + s) % p = (a * x + s) % p := by
  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]

private theorem mod_add_mod_left (x y p : Nat) : (x % p + y) % p = (x + y) % p := by
  rw [Nat.add_mod (x % p), Nat.mod_mod, ← Nat.add_mod]

private theorem mod_add_mod_right (x y p : Nat) : (x + y % p) % p = (x + y) % p := by
  rw [Nat.add_mod x (y % p), Nat.mod_mod, ← Nat.add_mod]

private theorem affMap_comp (p a1 s1 a2 s2 : Nat) (U : List Nat) :
    affMap p a1 s1 (affMap p a2 s2 U) = affMap p ((a1 * a2) % p) ((a1 * s2 + s1) % p) U := by
  unfold affMap
  rw [List.map_map]
  refine List.map_congr_left (fun x _ => ?_)
  dsimp only [Function.comp]
  rw [affMap_mod]
  have h1 : a1 * (a2 * x + s2) + s1 = (a1 * a2) * x + (a1 * s2 + s1) := by
    rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
  rw [h1]
  calc ((a1 * a2) * x + (a1 * s2 + s1)) % p
      = (((a1 * a2) * x) % p + (a1 * s2 + s1) % p) % p := Nat.add_mod _ _ _
    _ = (((a1 * a2) % p * (x % p)) % p + (a1 * s2 + s1) % p) % p := by rw [Nat.mul_mod]
    _ = ((((a1 * a2) % p * x) % p) + (a1 * s2 + s1) % p) % p := by
          rw [Nat.mul_mod ((a1 * a2) % p) x, Nat.mod_mod]
    _ = ((a1 * a2) % p * x + (a1 * s2 + s1) % p) % p := mod_add_mod_left _ _ _

theorem affMap_sameRes {p a s : Nat} {U V : List Nat} (h : sameRes p U V) :
    sameRes p (affMap p a s U) (affMap p a s V) := by
  intro r hr
  have hp0 : 0 < p := by omega
  constructor
  · rintro ⟨y, hy, hyr⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    obtain ⟨z, hz, hzr⟩ := (h (x % p) (Nat.mod_lt x hp0)).mp ⟨x, hx, rfl⟩
    refine ⟨(a * z + s) % p, List.mem_map.mpr ⟨z, hz, rfl⟩, ?_⟩
    rw [Nat.mod_mod] at hyr ⊢
    rw [← affMap_mod p a s z, hzr, affMap_mod, hyr]
  · rintro ⟨y, hy, hyr⟩
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    obtain ⟨x, hx, hxr⟩ := (h (z % p) (Nat.mod_lt z hp0)).mpr ⟨z, hz, rfl⟩
    refine ⟨(a * x + s) % p, List.mem_map.mpr ⟨x, hx, rfl⟩, ?_⟩
    rw [Nat.mod_mod] at hyr ⊢
    rw [← affMap_mod p a s x, hxr, affMap_mod, hyr]

/-- `AGL(1, ℤ_p)`-averaged moment functional: sum of `μ ∘ T_{a,s}` over `a ∈ 1..p-1`, `s ∈ 0..p-1`. -/
def μAvg (p : Nat) (μ : List Nat → Int) (U : List Nat) : Int :=
  sumNat (p - 1) (fun a0 => sumNat p (fun s => μ (affMap p (a0 + 1) s U)))

theorem μAvg_feasible {p D : Nat} {invTab : Array Nat} {μ : List Nat → Int}
    (hinv : ValidInvTab p invTab) (h : FeasibleL2Cyclic p D μ) :
    FeasibleL2Cyclic p (p * (p - 1) * D) (μAvg p μ) := by
  have hp : 3 ≤ p := hinv.1
  have hp0 : 0 < p := by omega
  have hp1 : 0 < p - 1 := by omega
  refine
    { hp := hp
      D_pos := Nat.mul_pos (Nat.mul_pos hp0 hp1) h.D_pos
      norm := ?_
      set_inv := ?_
      ap_zero := ?_
      psd := ?_ }
  · unfold μAvg affMap
    simp only [List.map_nil, h.norm, sumNat_const]
    have e : ((p - 1 : Nat) : Int) * ((p : Int) * (D : Int)) = ((p * (p - 1) * D : Nat) : Int) := by
      push_cast; ac_rfl
    exact e
  · intro U V hsame
    unfold μAvg
    refine sumNat_congr (fun a0 _ => sumNat_congr (fun s _ => ?_))
    exact h.set_inv _ _ (affMap_sameRes hsame)
  · intro U hap
    unfold μAvg
    have hzero : ∀ a0, a0 < p - 1 → ∀ s, s < p → μ (affMap p (a0 + 1) s U) = 0 := by
      intro a0 ha0 s _
      apply h.ap_zero
      obtain ⟨a, d, ha, hd0, hdp, ⟨x0, hx0, h0⟩, ⟨x1, hx1, h1⟩, ⟨x2, hx2, h2⟩⟩ := hap
      have ha1 : 1 ≤ a0 + 1 := by omega
      have hap1 : a0 + 1 < p := by omega
      obtain ⟨hinv1, _, _⟩ := hinv.2.2 (a0 + 1) ha1 hap1
      have hd'_pos : 0 < ((a0 + 1) * d) % p := by
        by_cases hz : ((a0 + 1) * d) % p = 0
        · exfalso
          have h1' : (invTab[a0 + 1]! * (((a0 + 1) * d) % p)) % p = 0 := by
            rw [hz, Nat.mul_zero, Nat.zero_mod]
          have h2' : (invTab[a0 + 1]! * (((a0 + 1) * d) % p)) % p = d % p := by
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
                Nat.mul_comm (invTab[a0 + 1]!) (a0 + 1),
                Nat.mul_mod ((a0 + 1) * invTab[a0 + 1]!), hinv1, Nat.one_mul, Nat.mod_mod]
          rw [h2', Nat.mod_eq_of_lt hdp] at h1'
          omega
        · omega
      refine ⟨((a0 + 1) * a + s) % p, ((a0 + 1) * d) % p,
              Nat.mod_lt _ hp0, hd'_pos, Nat.mod_lt _ hp0, ?_, ?_, ?_⟩
      · refine ⟨((a0 + 1) * x0 + s) % p, List.mem_map.mpr ⟨x0, hx0, rfl⟩, ?_⟩
        rw [Nat.mod_mod, ← affMap_mod p (a0 + 1) s x0, h0]
      · refine ⟨((a0 + 1) * x1 + s) % p, List.mem_map.mpr ⟨x1, hx1, rfl⟩, ?_⟩
        rw [Nat.mod_mod, ← affMap_mod p (a0 + 1) s x1, h1, affMap_mod]
        calc ((a0 + 1) * (a + d) + s) % p
            = (((a0 + 1) * a + s) + (a0 + 1) * d) % p := by
                congr 1; rw [Nat.mul_add]; omega
          _ = (((a0 + 1) * a + s) % p + ((a0 + 1) * d) % p) % p := Nat.add_mod _ _ _
      · refine ⟨((a0 + 1) * x2 + s) % p, List.mem_map.mpr ⟨x2, hx2, rfl⟩, ?_⟩
        rw [Nat.mod_mod, ← affMap_mod p (a0 + 1) s x2, h2, affMap_mod]
        calc ((a0 + 1) * (a + 2 * d) + s) % p
            = (((a0 + 1) * a + s) + 2 * ((a0 + 1) * d)) % p := by
                congr 1; rw [Nat.mul_add, Nat.mul_left_comm]; omega
          _ = (((a0 + 1) * a + s) % p + (2 * ((a0 + 1) * d)) % p) % p := Nat.add_mod _ _ _
          _ = (((a0 + 1) * a + s) % p + (2 * (((a0 + 1) * d) % p)) % p) % p := by
                rw [Nat.mul_mod 2 ((a0 + 1) * d), Nat.mul_mod 2 (((a0 + 1) * d) % p), Nat.mod_mod]
          _ = (((a0 + 1) * a + s) % p + 2 * (((a0 + 1) * d) % p)) % p := by
                rw [← Nat.add_mod, Nat.add_mod (((a0 + 1) * a + s) % p), Nat.mod_mod, ← Nat.add_mod]
    rw [sumNat_congr (g := fun _ => (0 : Int)) (fun a0 ha0 => by
      rw [sumNat_congr (g := fun _ => (0 : Int)) (fun s hs => hzero a0 ha0 s hs),
          sumNat_const, Int.mul_zero]), sumNat_const, Int.mul_zero]
  · intro f hf
    have hswap : quadForm (μAvg p μ) f =
        sumNat (p - 1) (fun a0 => sumNat p (fun s =>
          quadForm μ (f.map (fun t => (t.1, affMap p (a0 + 1) s t.2))))) := by
      unfold quadForm μAvg
      have h1 : ∀ t1 ∈ f,
          listSumInt (f.map (fun t2 =>
            t1.1 * t2.1 * sumNat (p - 1) (fun a0 => sumNat p (fun s => μ (affMap p (a0 + 1) s (t1.2 ++ t2.2)))))) =
          sumNat (p - 1) (fun a0 => sumNat p (fun s =>
            listSumInt (f.map (fun t2 => t1.1 * t2.1 * μ (affMap p (a0 + 1) s t1.2 ++ affMap p (a0 + 1) s t2.2))))) := by
        intro t1 _
        have hm : ∀ t2 ∈ f,
            t1.1 * t2.1 * sumNat (p - 1) (fun a0 => sumNat p (fun s => μ (affMap p (a0 + 1) s (t1.2 ++ t2.2)))) =
            sumNat (p - 1) (fun a0 => sumNat p (fun s => t1.1 * t2.1 * μ (affMap p (a0 + 1) s t1.2 ++ affMap p (a0 + 1) s t2.2))) := by
          intro t2 _
          rw [← sumNat_mul_left]
          refine sumNat_congr (fun a0 _ => ?_)
          rw [← sumNat_mul_left]
          refine sumNat_congr (fun s _ => ?_)
          unfold affMap
          rw [List.map_append]
        rw [listSumInt_map_congr f _ _ hm, listSumInt_sumNat_swap]
        refine sumNat_congr (fun a0 _ => listSumInt_sumNat_swap f p _)
      rw [listSumInt_map_congr f _ _ h1, listSumInt_sumNat_swap]
      refine sumNat_congr (fun a0 _ => ?_)
      rw [listSumInt_sumNat_swap]
      refine sumNat_congr (fun s _ => ?_)
      rw [List.map_map]
      refine listSumInt_map_congr f _ _ (fun t1 _ => ?_)
      dsimp only [Function.comp]
      rw [List.map_map]
      rfl
    rw [hswap]
    refine sumNat_nonneg (fun a0 _ => sumNat_nonneg (fun s _ => ?_))
    apply h.psd
    intro t ht
    obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht
    simp only [affMap, List.length_map]
    exact hf t0 ht0

/-- For every `i`, `μAvg p μ [i] = (p - 1) * sumObj p μ`. -/
theorem μAvg_singleton {p D : Nat} {μ : List Nat → Int} (h : FeasibleL2Cyclic p D μ) (i : Nat) :
    μAvg p μ [i] = ((p - 1 : Nat) : Int) * sumObj p μ := by
  have hp : 3 ≤ p := h.hp
  have hp0 : 0 < p := by omega
  unfold μAvg sumObj
  have hinner : ∀ a0, a0 < p - 1 →
      sumNat p (fun s => μ (affMap p (a0 + 1) s [i])) = sumNat p (fun j => μ [j]) := by
    intro a0 _
    let c := ((a0 + 1) * i) % p
    have hc : c < p := Nat.mod_lt _ hp0
    let φ : Nat → Nat := fun s => (c + s) % p
    let ψ : Nat → Nat := fun j => (j + (p - c)) % p
    have heq : ∀ s, s < p → μ (affMap p (a0 + 1) s [i]) = μ [φ s] := by
      intro s _
      unfold affMap
      simp only [List.map_cons, List.map_nil]
      have h1 : ((a0 + 1) * i + s) % p = (c + s) % p := by
        dsimp only [c]
        exact (mod_add_mod_left _ _ _).symm
      rw [h1]
    rw [sumNat_congr heq]
    apply sumNat_bij φ ψ (fun j => μ [j])
    · intro s _; exact Nat.mod_lt _ hp0
    · intro j _; exact Nat.mod_lt _ hp0
    · intro s hs
      dsimp only [φ, ψ]
      calc ((c + s) % p + (p - c)) % p
          = (c + s + (p - c)) % p := mod_add_mod_left _ _ _
        _ = (s + p) % p := by congr 1; omega
        _ = s % p := Nat.add_mod_right s p
        _ = s := Nat.mod_eq_of_lt hs
    · intro j hj
      dsimp only [φ, ψ]
      calc (c + (j + (p - c)) % p) % p
          = (c + (j + (p - c))) % p := mod_add_mod_right _ _ _
        _ = (j + p) % p := by congr 1; omega
        _ = j % p := Nat.add_mod_right j p
        _ = j := Nat.mod_eq_of_lt hj
  rw [sumNat_congr hinner, sumNat_const]

/-- Strict `AGL(1, ℤ_p)` invariance of `μAvg`: for any `1 ≤ a₀ < p` and any `s₀`,
    `μAvg p μ (affMap p a₀ s₀ U) = μAvg p μ U`. -/
theorem μAvg_aff_invariant {p D : Nat} {invTab : Array Nat} {μ : List Nat → Int}
    (hinv : ValidInvTab p invTab) (_h : FeasibleL2Cyclic p D μ)
    (a0 s0 : Nat) (ha0_lo : 1 ≤ a0) (ha0_hi : a0 < p) (U : List Nat) :
    μAvg p μ (affMap p a0 s0 U) = μAvg p μ U := by
  have hp : 3 ≤ p := hinv.1
  have hp0 : 0 < p := by omega
  obtain ⟨hinv0, _, _⟩ := hinv.2.2 a0 ha0_lo ha0_hi
  let invA0 := invTab[a0]!
  have hinv0_comm : (invA0 * a0) % p = 1 := by rw [Nat.mul_comm]; exact hinv0
  unfold μAvg
  have hcomp : ∀ a, a < p - 1 → ∀ s, s < p →
      μ (affMap p (a + 1) s (affMap p a0 s0 U)) =
      μ (affMap p (((a + 1) * a0) % p) (((a + 1) * s0 + s) % p) U) := by
    intro a _ s _
    rw [affMap_comp]
  rw [sumNat_congr (fun a ha => sumNat_congr (fun s hs => hcomp a ha s hs))]
  have hshift : ∀ a, a < p - 1 →
      sumNat p (fun s => μ (affMap p (((a + 1) * a0) % p) (((a + 1) * s0 + s) % p) U)) =
      sumNat p (fun s => μ (affMap p (((a + 1) * a0) % p) s U)) := by
    intro a _
    let c := ((a + 1) * s0) % p
    have hc : c < p := Nat.mod_lt _ hp0
    let φ : Nat → Nat := fun s => (c + s) % p
    let ψ : Nat → Nat := fun j => (j + (p - c)) % p
    have heq : ∀ s, s < p →
        μ (affMap p (((a + 1) * a0) % p) (((a + 1) * s0 + s) % p) U) =
        μ (affMap p (((a + 1) * a0) % p) (φ s) U) := by
      intro s _
      have h1 : ((a + 1) * s0 + s) % p = (c + s) % p := by
        dsimp only [c]
        exact (mod_add_mod_left _ _ _).symm
      rw [h1]
    rw [sumNat_congr heq]
    apply sumNat_bij φ ψ (fun j => μ (affMap p (((a + 1) * a0) % p) j U))
    · intro s _; exact Nat.mod_lt _ hp0
    · intro j _; exact Nat.mod_lt _ hp0
    · intro s hs
      dsimp only [φ, ψ]
      calc ((c + s) % p + (p - c)) % p
          = (c + s + (p - c)) % p := mod_add_mod_left _ _ _
        _ = (s + p) % p := by congr 1; omega
        _ = s % p := Nat.add_mod_right s p
        _ = s := Nat.mod_eq_of_lt hs
    · intro j hj
      dsimp only [φ, ψ]
      calc (c + (j + (p - c)) % p) % p
          = (c + (j + (p - c))) % p := mod_add_mod_right _ _ _
        _ = (j + p) % p := by congr 1; omega
        _ = j % p := Nat.add_mod_right j p
        _ = j := Nat.mod_eq_of_lt hj
  rw [sumNat_congr hshift]
  let φ : Nat → Nat := fun a => ((a + 1) * a0) % p - 1
  let ψ : Nat → Nat := fun b => ((b + 1) * invA0) % p - 1
  have hmul_pos : ∀ (x : Nat), 1 ≤ x → x < p → 0 < (x * a0) % p := by
    intro x hx1 hxp
    by_cases hz : (x * a0) % p = 0
    · exfalso
      have h1 : (((x * a0) % p) * invA0) % p = 0 := by rw [hz, Nat.zero_mul, Nat.zero_mod]
      have h2 : (((x * a0) % p) * invA0) % p = x % p := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc,
            Nat.mul_mod x (a0 * invA0), hinv0, Nat.mul_one, Nat.mod_mod]
      rw [h2, Nat.mod_eq_of_lt hxp] at h1
      omega
    · omega
  have hmul_pos_inv : ∀ (x : Nat), 1 ≤ x → x < p → 0 < (x * invA0) % p := by
    intro x hx1 hxp
    by_cases hz : (x * invA0) % p = 0
    · exfalso
      have h1 : (((x * invA0) % p) * a0) % p = 0 := by rw [hz, Nat.zero_mul, Nat.zero_mod]
      have h2 : (((x * invA0) % p) * a0) % p = x % p := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc,
            Nat.mul_mod x (invA0 * a0), hinv0_comm, Nat.mul_one, Nat.mod_mod]
      rw [h2, Nat.mod_eq_of_lt hxp] at h1
      omega
    · omega
  have hphi_succ : ∀ a, a < p - 1 → φ a + 1 = ((a + 1) * a0) % p := by
    intro a ha
    have hpos := hmul_pos (a + 1) (by omega) (by omega)
    dsimp only [φ]; omega
  have hpsi_succ : ∀ b, b < p - 1 → ψ b + 1 = ((b + 1) * invA0) % p := by
    intro b hb
    have hpos := hmul_pos_inv (b + 1) (by omega) (by omega)
    dsimp only [ψ]; omega
  have heq2 : ∀ a, a < p - 1 →
      sumNat p (fun s => μ (affMap p (((a + 1) * a0) % p) s U)) =
      sumNat p (fun s => μ (affMap p (φ a + 1) s U)) := by
    intro a ha; rw [hphi_succ a ha]
  rw [sumNat_congr heq2]
  apply sumNat_bij φ ψ (fun b => sumNat p (fun s => μ (affMap p (b + 1) s U)))
  · intro a ha
    have hlt := Nat.mod_lt ((a + 1) * a0) hp0
    have hpos := hmul_pos (a + 1) (by omega) (by omega)
    dsimp only [φ]; omega
  · intro b hb
    have hlt := Nat.mod_lt ((b + 1) * invA0) hp0
    have hpos := hmul_pos_inv (b + 1) (by omega) (by omega)
    dsimp only [ψ]; omega
  · intro a ha
    have hphi_lt : φ a < p - 1 := by
      have hlt := Nat.mod_lt ((a + 1) * a0) hp0
      have hpos := hmul_pos (a + 1) (by omega) (by omega)
      dsimp only [φ]; omega
    have h1 : ψ (φ a) + 1 = a + 1 := by
      rw [hpsi_succ (φ a) hphi_lt, hphi_succ a ha]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc,
          Nat.mul_mod (a + 1) (a0 * invA0), hinv0, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    omega
  · intro b hb
    have hpsi_lt : ψ b < p - 1 := by
      have hlt := Nat.mod_lt ((b + 1) * invA0) hp0
      have hpos := hmul_pos_inv (b + 1) (by omega) (by omega)
      dsimp only [ψ]; omega
    have h1 : φ (ψ b) + 1 = b + 1 := by
      rw [hphi_succ (ψ b) hpsi_lt, hpsi_succ b hb]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc,
          Nat.mul_mod (b + 1) (invA0 * a0), hinv0_comm, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    omega

/-- Nonnegative bounds on `μAvg` when `μ` itself takes values in `[0, 1]` (e.g., `indVal p S`). -/
theorem μAvg_nonneg_of_bounds {p : Nat} {μ : List Nat → Int}
    (hlo : ∀ U, 0 ≤ μ U) (hhi : ∀ U, μ U ≤ 1) (U : List Nat) :
    0 ≤ μAvg p μ U ∧ μAvg p μ U ≤ ((p * (p - 1) : Nat) : Int) := by
  unfold μAvg
  constructor
  · exact sumNat_nonneg (fun _ _ => sumNat_nonneg (fun _ _ => hlo _))
  · have hle : sumNat (p - 1) (fun a0 => sumNat p (fun s => μ (affMap p (a0 + 1) s U))) ≤
        sumNat (p - 1) (fun _ => sumNat p (fun _ => (1 : Int))) :=
      sumNat_le_sumNat (fun _ _ => sumNat_le_sumNat (fun _ _ => hhi _))
    rw [sumNat_congr (fun _ _ => sumNat_const p 1), sumNat_const] at hle
    have e : ((p - 1 : Nat) : Int) * ((p : Int) * 1) = ((p * (p - 1) : Nat) : Int) := by
      push_cast; ac_rfl
    omega

/-! ### 6. Decidable `AGL(1, ℤ_p)` Canonical Orbit Reduction -/

def insertSortedUnique (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
    if x < y then x :: y :: ys
    else if x == y then y :: ys
    else y :: insertSortedUnique x ys

def normRes (p : Nat) (U : List Nat) : List Nat :=
  U.foldl (fun acc x => insertSortedUnique (x % p) acc) []

private theorem mem_insertSortedUnique (x z : Nat) (l : List Nat) :
    z ∈ insertSortedUnique x l ↔ z = x ∨ z ∈ l := by
  induction l with
  | nil => simp [insertSortedUnique]
  | cons y ys ih =>
    unfold insertSortedUnique
    split
    · simp [List.mem_cons]
    · split
      · next _ h2 =>
        have hxy : x = y := beq_iff_eq.mp h2
        subst hxy
        simp only [List.mem_cons]
        constructor
        · intro h; exact Or.inr h
        · intro h; rcases h with rfl | h2; exact Or.inl rfl; exact h2
      · simp only [List.mem_cons, ih]
        constructor
        · rintro (rfl | rfl | h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)
        · rintro (rfl | rfl | h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)

private theorem normRes_fold_mem (p : Nat) (U acc : List Nat) (z : Nat) :
    z ∈ U.foldl (fun a x => insertSortedUnique (x % p) a) acc ↔
      (∃ x ∈ U, x % p = z) ∨ z ∈ acc := by
  induction U generalizing acc with
  | nil => simp
  | cons u us ih =>
    simp only [List.foldl_cons, ih, mem_insertSortedUnique, List.mem_cons]
    constructor
    · rintro (⟨x, hx, rfl⟩ | rfl | hacc)
      · exact Or.inl ⟨x, Or.inr hx, rfl⟩
      · exact Or.inl ⟨u, Or.inl rfl, rfl⟩
      · exact Or.inr hacc
    · rintro (⟨x, rfl | hx, rfl⟩ | hacc)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl ⟨x, hx, rfl⟩
      · exact Or.inr (Or.inr hacc)

theorem normRes_sameRes {p : Nat} (_hp0 : 0 < p) (U : List Nat) :
    sameRes p (normRes p U) U := by
  intro r _
  unfold normRes memMod
  constructor
  · rintro ⟨y, hy, hyr⟩
    have hmem := (normRes_fold_mem p U [] y).mp hy
    rcases hmem with ⟨x, hx, rfl⟩ | hnil
    · rw [Nat.mod_mod] at hyr
      exact ⟨x, hx, hyr⟩
    · exact False.elim (List.not_mem_nil hnil)
  · rintro ⟨x, hx, hxr⟩
    refine ⟨x % p, (normRes_fold_mem p U [] (x % p)).mpr (Or.inl ⟨x, hx, rfl⟩), ?_⟩
    rw [Nat.mod_mod, hxr]

theorem normRes_mem_lt {p : Nat} (hp0 : 0 < p) (U : List Nat) {z : Nat} (hz : z ∈ normRes p U) :
    z < p := by
  have hmem := (normRes_fold_mem p U [] z).mp hz
  rcases hmem with ⟨x, _, rfl⟩ | hnil
  · exact Nat.mod_lt x hp0
  · exact False.elim (List.not_mem_nil hnil)

theorem normRes_length_le (p : Nat) (U : List Nat) : (normRes p U).length ≤ U.length := by
  have hins : ∀ x l, (insertSortedUnique x l).length ≤ l.length + 1 := by
    intro x l
    induction l with
    | nil => simp [insertSortedUnique]
    | cons y ys ih =>
      unfold insertSortedUnique
      split
      · simp
      · split
        · simp
        · simp; omega
  have hfold : ∀ (L acc : List Nat),
      (L.foldl (fun a x => insertSortedUnique (x % p) a) acc).length ≤ acc.length + L.length := by
    intro L
    induction L with
    | nil => intro acc; simp
    | cons u us ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons]
      have h1 := ih (insertSortedUnique (u % p) acc)
      have h2 := hins (u % p) acc
      omega
  simpa [normRes] using hfold U []

def hasCyclic3APBool (p : Nat) (L : List Nat) : Bool :=
  L.any (fun a =>
    L.any (fun b =>
      (a != b) && L.elem ((2 * b + p - a) % p)))

theorem hasCyclic3AP_of_bool {p : Nat} (hp : 3 ≤ p) {U : List Nat}
    (hb : hasCyclic3APBool p (normRes p U) = true) : HasCyclic3AP p U := by
  have hp0 : 0 < p := by omega
  unfold hasCyclic3APBool at hb
  simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne] at hb
  obtain ⟨a, haL, b, hbL, hab, hcL⟩ := hb
  have hcMem : (2 * b + p - a) % p ∈ normRes p U := List.mem_of_elem_eq_true hcL
  have ha_lt : a < p := normRes_mem_lt hp0 U haL
  have hb_lt : b < p := normRes_mem_lt hp0 U hbL
  let d := (b + p - a) % p
  have hd_lt : d < p := Nat.mod_lt _ hp0
  have hd_pos : 0 < d := by
    by_cases hz : d = 0
    · exfalso
      dsimp only [d] at hz
      have hdiv := Nat.div_add_mod (b + p - a) p
      rw [hz, Nat.add_zero] at hdiv
      cases hq : (b + p - a) / p with
      | zero => rw [hq, Nat.mul_zero] at hdiv; omega
      | succ k =>
        cases k with
        | zero => rw [hq, Nat.mul_one] at hdiv; omega
        | succ m =>
          have hmul := Nat.mul_le_mul_left p (show 2 ≤ m + 2 by omega)
          rw [← hq, hdiv] at hmul
          omega
    · omega
  have hsame := normRes_sameRes hp0 U
  have hma : memMod p a U := (hsame a ha_lt).mp ⟨a, haL, Nat.mod_eq_of_lt ha_lt⟩
  have hmb : memMod p ((a + d) % p) U := by
    have heq : (a + d) % p = b := by
      dsimp only [d]
      calc (a + (b + p - a) % p) % p
          = (a + (b + p - a)) % p := by rw [Nat.add_mod a ((b + p - a) % p), Nat.mod_mod, ← Nat.add_mod]
        _ = (b + p) % p := by congr 1; omega
        _ = b % p := Nat.add_mod_right b p
        _ = b := Nat.mod_eq_of_lt hb_lt
    rw [heq]
    exact (hsame b hb_lt).mp ⟨b, hbL, Nat.mod_eq_of_lt hb_lt⟩
  have hmc : memMod p ((a + 2 * d) % p) U := by
    have heq : (a + 2 * d) % p = (2 * b + p - a) % p := by
      dsimp only [d]
      calc (a + 2 * ((b + p - a) % p)) % p
          = (a + 2 * (b + p - a)) % p := by
              rw [Nat.add_mod a, Nat.mul_mod 2 ((b + p - a) % p), Nat.mod_mod,
                  ← Nat.mul_mod 2 (b + p - a), ← Nat.add_mod]
        _ = ((2 * b + p - a) + p) % p := by congr 1; omega
        _ = (2 * b + p - a) % p := Nat.add_mod_right _ p
    rw [heq]
    have hc_lt : (2 * b + p - a) % p < p := Nat.mod_lt _ hp0
    exact (hsame _ hc_lt).mp ⟨(2 * b + p - a) % p, hcMem, Nat.mod_eq_of_lt hc_lt⟩
  exact ⟨a, d, ha_lt, hd_pos, hd_lt, hma, hmb, hmc⟩

def listLexLt : List Nat → List Nat → Bool
  | [], _ :: _ => true
  | x :: xs, y :: ys => if x < y then true else if x == y then listLexLt xs ys else false
  | _, _ => false

def canonOrbWithWitness (p : Nat) (invTab : Array Nat) (U : List Nat) :
    Option (List Nat × Nat × Nat) :=
  let L := normRes p U
  if hasCyclic3APBool p L then none
  else match L with
  | [] => some ([], 1, 0)
  | [x0] =>
    let s := (p - x0 % p) % p
    some (normRes p (affMap p 1 s L), 1, s)
  | _ :: _ :: _ =>
    let cand := L.foldl (fun best xi =>
      L.foldl (fun best2 xj =>
        if xi == xj then best2
        else
          let diff := (xj + p - xi) % p
          let a := invTab[diff]!
          let s := (p - (a * xi) % p) % p
          let img := normRes p (affMap p a s L)
          match best2 with
          | none => some (img, a, s)
          | some (bimg, ba, bs) =>
            if listLexLt img bimg then some (img, a, s) else some (bimg, ba, bs)
      ) best) none
    match cand with
    | some res => some res
    | none => some (L, 1, 0)

def canonOrb (p : Nat) (invTab : Array Nat) (U : List Nat) : Option (List Nat) :=
  (canonOrbWithWitness p invTab U).map Prod.fst

theorem canonOrbWithWitness_sound {p : Nat} {invTab : Array Nat}
    (hinv : ValidInvTab p invTab) (U : List Nat) :
    match canonOrbWithWitness p invTab U with
    | none => HasCyclic3AP p U
    | some (R, a, s) => 1 ≤ a ∧ a < p ∧ s < p ∧ sameRes p (affMap p a s U) R := by
  have hp : 3 ≤ p := hinv.1
  have hp0 : 0 < p := by omega
  unfold canonOrbWithWitness
  dsimp only
  cases hap : hasCyclic3APBool p (normRes p U)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hL_same : sameRes p (normRes p U) U := normRes_sameRes hp0 U
    cases hL : normRes p U with
    | nil =>
      refine ⟨by omega, by omega, by omega, ?_⟩
      have h1 : sameRes p (affMap p 1 0 U) (affMap p 1 0 (normRes p U)) :=
        affMap_sameRes (sameRes_symm hL_same)
      rw [hL] at h1
      exact h1
    | cons x0 xs =>
      cases xs with
      | nil =>
        let s := (p - x0 % p) % p
        refine ⟨by omega, by omega, Nat.mod_lt _ hp0, ?_⟩
        have h1 : sameRes p (affMap p 1 s U) (affMap p 1 s (normRes p U)) :=
          affMap_sameRes (sameRes_symm hL_same)
        rw [hL] at h1
        exact sameRes_trans h1 (sameRes_symm (normRes_sameRes hp0 _))
      | cons x1 rest =>
        let L := x0 :: x1 :: rest
        have hL_lt : ∀ z ∈ L, z < p := fun z hz => normRes_mem_lt hp0 U (hL ▸ hz)
        let P : Option (List Nat × Nat × Nat) → Prop
          | none => True
          | some (R, a, s) => 1 ≤ a ∧ a < p ∧ s < p ∧ sameRes p (affMap p a s U) R
        have hstep : ∀ (xi xj : Nat), xi ∈ L → xj ∈ L → ∀ acc, P acc →
            P (if xi == xj then acc
               else
                 let diff := (xj + p - xi) % p
                 let a := invTab[diff]!
                 let s := (p - (a * xi) % p) % p
                 let img := normRes p (affMap p a s L)
                 match acc with
                 | none => some (img, a, s)
                 | some (bimg, ba, bs) =>
                   if listLexLt img bimg then some (img, a, s) else some (bimg, ba, bs)) := by
          intro xi xj hxi hxj acc hacc
          by_cases heq : (xi == xj) = true
          · rw [heq]; exact hacc
          · have hne : xi ≠ xj := fun h => heq (beq_iff_eq.mpr h)
            have hxi_lt := hL_lt xi hxi
            have hxj_lt := hL_lt xj hxj
            have hdiff_lt : (xj + p - xi) % p < p := Nat.mod_lt _ hp0
            have hdiff_pos : 1 ≤ (xj + p - xi) % p := by
              by_cases hz : (xj + p - xi) % p = 0
              · exfalso
                have hdiv := Nat.div_add_mod (xj + p - xi) p
                rw [hz, Nat.add_zero] at hdiv
                cases hq : (xj + p - xi) / p with
                | zero => rw [hq, Nat.mul_zero] at hdiv; omega
                | succ k =>
                  cases k with
                  | zero => rw [hq, Nat.mul_one] at hdiv; omega
                  | succ m =>
                    have hmul := Nat.mul_le_mul_left p (show 2 ≤ m + 2 by omega)
                    rw [← hq, hdiv] at hmul
                    omega
              · omega
            obtain ⟨_, ha_lo, ha_hi⟩ := hinv.2.2 ((xj + p - xi) % p) hdiff_pos hdiff_lt
            have hnew : 1 ≤ invTab[(xj + p - xi) % p]! ∧
                        invTab[(xj + p - xi) % p]! < p ∧
                        (p - (invTab[(xj + p - xi) % p]! * xi) % p) % p < p ∧
                        sameRes p (affMap p (invTab[(xj + p - xi) % p]!)
                                    ((p - (invTab[(xj + p - xi) % p]! * xi) % p) % p) U)
                                  (normRes p (affMap p (invTab[(xj + p - xi) % p]!)
                                    ((p - (invTab[(xj + p - xi) % p]! * xi) % p) % p) L)) := by
              refine ⟨ha_lo, ha_hi, Nat.mod_lt _ hp0, ?_⟩
              let a_w := invTab[(xj + p - xi) % p]!
              let s_w := (p - (a_w * xi) % p) % p
              have h1 : sameRes p (affMap p a_w s_w U) (affMap p a_w s_w (normRes p U)) :=
                affMap_sameRes (sameRes_symm hL_same)
              rw [hL] at h1
              exact sameRes_trans h1 (sameRes_symm (normRes_sameRes hp0 _))
            have hne_b : (xi == xj) = false := by
              cases h : (xi == xj)
              · rfl
              · exact False.elim (heq h)
            rw [hne_b]
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases acc with
            | none => exact hnew
            | some b =>
              rcases b with ⟨bimg, ba, bs⟩
              dsimp only
              split
              · exact hnew
              · exact hacc
        have hinner : ∀ (xi : Nat), xi ∈ L → ∀ (xs2 : List Nat), (∀ z ∈ xs2, z ∈ L) →
            ∀ acc, P acc →
            P (xs2.foldl (fun best2 xj =>
              if xi == xj then best2
              else
                let diff := (xj + p - xi) % p
                let a := invTab[diff]!
                let s := (p - (a * xi) % p) % p
                let img := normRes p (affMap p a s L)
                match best2 with
                | none => some (img, a, s)
                | some (bimg, ba, bs) =>
                  if listLexLt img bimg then some (img, a, s) else some (bimg, ba, bs)) acc) := by
          intro xi hxi xs2
          induction xs2 with
          | nil => intro _ acc hacc; exact hacc
          | cons y ys ih =>
            intro hsub acc hacc
            simp only [List.foldl_cons]
            exact ih (fun z hz => hsub z (List.mem_cons_of_mem y hz)) _
              (hstep xi y hxi (hsub y (List.mem_cons_self ..)) acc hacc)
        have houter : ∀ (xs1 : List Nat), (∀ z ∈ xs1, z ∈ L) → ∀ acc, P acc →
            P (xs1.foldl (fun best xi =>
              L.foldl (fun best2 xj =>
                if xi == xj then best2
                else
                  let diff := (xj + p - xi) % p
                  let a := invTab[diff]!
                  let s := (p - (a * xi) % p) % p
                  let img := normRes p (affMap p a s L)
                  match best2 with
                  | none => some (img, a, s)
                  | some (bimg, ba, bs) =>
                    if listLexLt img bimg then some (img, a, s) else some (bimg, ba, bs)) best) acc) := by
          intro xs1
          induction xs1 with
          | nil => intro _ acc hacc; exact hacc
          | cons y ys ih =>
            intro hsub acc hacc
            simp only [List.foldl_cons]
            exact ih (fun z hz => hsub z (List.mem_cons_of_mem y hz)) _
              (hinner y (hsub y (List.mem_cons_self ..)) L (fun z hz => hz) acc hacc)
        have hP := houter L (fun z hz => hz) none trivial
        generalize hcand : L.foldl _ none = cand at hP ⊢
        cases cand with
        | some res => exact hP
        | none =>
          refine ⟨by omega, by omega, by omega, ?_⟩
          have h1 : sameRes p (affMap p 1 0 U) (affMap p 1 0 (normRes p U)) :=
            affMap_sameRes (sameRes_symm hL_same)
          rw [hL] at h1
          have h2 : sameRes p (affMap p 1 0 L) L := by
            intro r _
            constructor
            · rintro ⟨y, hy, hyr⟩
              obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
              rw [Nat.one_mul, Nat.add_zero, Nat.mod_mod] at hyr
              exact ⟨x, hx, hyr⟩
            · rintro ⟨x, hx, hxr⟩
              refine ⟨(1 * x + 0) % p, List.mem_map.mpr ⟨x, hx, rfl⟩, ?_⟩
              rw [Nat.one_mul, Nat.add_zero, Nat.mod_mod, hxr]
          exact sameRes_trans h1 h2
  · simp only [↓reduceIte]
    exact hasCyclic3AP_of_bool hp hap

theorem μAvg_eq_canonOrb {p D : Nat} {invTab : Array Nat} {μ : List Nat → Int}
    (hinv : ValidInvTab p invTab) (h : FeasibleL2Cyclic p D μ) (U : List Nat) :
    match canonOrb p invTab U with
    | none => μAvg p μ U = 0
    | some R => μAvg p μ U = μAvg p μ R := by
  have havg := μAvg_feasible hinv h
  have hs := canonOrbWithWitness_sound hinv U
  unfold canonOrb
  cases hcw : canonOrbWithWitness p invTab U with
  | none =>
    rw [hcw] at hs
    exact havg.ap_zero U hs
  | some w =>
    rcases w with ⟨R, a, s⟩
    rw [hcw] at hs
    obtain ⟨ha1, hap, _, hsame⟩ := hs
    rw [← μAvg_aff_invariant hinv h a s ha1 hap U]
    exact havg.set_inv _ _ hsame

/-! ### 7. Shift-Collapsed Zero-Float Integer-Cosine SoS Verifier and Soundness Theorems -/

def shiftRes (p s : Nat) (U : List Nat) : List Nat :=
  U.map (fun x => (x + s) % p)

private theorem shiftRes_eq_affMap (p s : Nat) (U : List Nat) :
    shiftRes p s U = affMap p 1 s U := by
  unfold shiftRes affMap
  refine List.map_congr_left (fun x _ => ?_)
  rw [Nat.one_mul]

private theorem shiftRes_append (p s : Nat) (U V : List Nat) :
    shiftRes p s (U ++ V) = shiftRes p s U ++ shiftRes p s V :=
  List.map_append

private theorem shiftRes_comp (p s1 s2 : Nat) (U : List Nat) :
    shiftRes p s1 (shiftRes p s2 U) = shiftRes p ((s1 + s2) % p) U := by
  unfold shiftRes
  rw [List.map_map]
  refine List.map_congr_left (fun x _ => ?_)
  dsimp only [Function.comp]
  calc ((x + s2) % p + s1) % p
      = (x + s2 + s1) % p := mod_add_mod_left _ _ _
    _ = (x + (s1 + s2)) % p := by congr 1; omega
    _ = (x + (s1 + s2) % p) % p := (mod_add_mod_right _ _ _).symm

private theorem shiftRes_zero_sameRes (p : Nat) (U : List Nat) :
    sameRes p (shiftRes p 0 U) U := by
  intro r _
  constructor
  · rintro ⟨y, hy, hyr⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    rw [Nat.add_zero, Nat.mod_mod] at hyr
    exact ⟨x, hx, hyr⟩
  · rintro ⟨x, hx, hxr⟩
    refine ⟨(x + 0) % p, List.mem_map.mpr ⟨x, hx, rfl⟩, ?_⟩
    rw [Nat.add_zero, Nat.mod_mod, hxr]

private theorem shiftRes_mod (p s : Nat) (U : List Nat) :
    shiftRes p (s % p) U = shiftRes p s U := by
  unfold shiftRes
  refine List.map_congr_left (fun x _ => ?_)
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem μAvg_shift {p D : Nat} {invTab : Array Nat} {μ : List Nat → Int}
    (hinv : ValidInvTab p invTab) (h : FeasibleL2Cyclic p D μ) (s : Nat) (U : List Nat) :
    μAvg p μ (shiftRes p s U) = μAvg p μ U := by
  have hp : 3 ≤ p := hinv.1
  rw [shiftRes_eq_affMap]
  exact μAvg_aff_invariant hinv h 1 s (by omega) (by omega) U

def baseTerms (p : Nat) (w : Array Int) (off : Nat) : List (Int × List Nat) :=
  let H := (p - 1) / 2
  (w[off]!, [0]) :: (List.range H).map (fun hi =>
    let h := hi + 1
    (w[off + 1 + hi]!, [(p - h) % p, h % p]))

theorem baseTerms_len_le2 (p : Nat) (w : Array Int) (off : Nat) :
    ∀ t ∈ baseTerms p w off, t.2.length ≤ 2 := by
  intro t ht
  unfold baseTerms at ht
  simp only [List.mem_cons, List.mem_map] at ht
  rcases ht with rfl | ⟨hi, _, rfl⟩
  · simp
  · simp

def shiftedPoly (p : Nat) (c : Nat → Int) (B : List (Int × List Nat)) : List (Int × List Nat) :=
  (List.range p).flatMap (fun m =>
    B.map (fun t => (c m * t.1, shiftRes p m t.2)))

theorem shiftedPoly_len_le2 (p : Nat) (c : Nat → Int) (B : List (Int × List Nat))
    (hB : ∀ t ∈ B, t.2.length ≤ 2) :
    ∀ t ∈ shiftedPoly p c B, t.2.length ≤ 2 := by
  intro t ht
  unfold shiftedPoly at ht
  obtain ⟨m, _, hm⟩ := List.mem_flatMap.mp ht
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
  simp only [shiftRes, List.length_map]
  exact hB b hb

def autoCorr (p : Nat) (cVec : Array Int) : Array Int :=
  ((List.range p).map (fun t =>
    sumNat p (fun m => cVec[m]! * cVec[(m + t) % p]!))).toArray

theorem quadForm_shiftedPoly_collapse {p : Nat} (hp : 3 ≤ p)
    (ν : List Nat → Int)
    (hset : ∀ U V, sameRes p U V → ν U = ν V)
    (hshift : ∀ s U, ν (shiftRes p s U) = ν U)
    (c : Nat → Int) (B : List (Int × List Nat)) :
    quadForm ν (shiftedPoly p c B) =
      listSumInt (B.map (fun t1 =>
        listSumInt (B.map (fun t2 =>
          sumNat p (fun t =>
            (t1.1 * t2.1 * sumNat p (fun m => c m * c ((m + t) % p))) *
              ν (t1.2 ++ shiftRes p t t2.2)))))) := by
  have hp0 : 0 < p := by omega
  unfold quadForm shiftedPoly
  rw [listSumInt_flatMap, listSumInt_range]
  have h1 : ∀ m1, m1 < p →
      listSumInt ((B.map (fun t => (c m1 * t.1, shiftRes p m1 t.2))).map (fun s1 =>
        listSumInt (((List.range p).flatMap (fun m2 =>
          B.map (fun t => (c m2 * t.1, shiftRes p m2 t.2)))).map (fun s2 =>
            s1.1 * s2.1 * ν (s1.2 ++ s2.2))))) =
      listSumInt (B.map (fun t1 =>
        listSumInt (B.map (fun t2 =>
          sumNat p (fun t =>
            (t1.1 * t2.1 * (c m1 * c ((m1 + t) % p))) *
              ν (t1.2 ++ shiftRes p t t2.2)))))) := by
    intro m1 hm1
    rw [List.map_map]
    refine listSumInt_map_congr B _ _ (fun t1 _ => ?_)
    dsimp only [Function.comp]
    rw [listSumInt_flatMap, listSumInt_range]
    let φ : Nat → Nat := fun t => (m1 + t) % p
    let ψ : Nat → Nat := fun m2 => (m2 + (p - m1)) % p
    rw [← sumNat_bij φ ψ (fun m2 =>
      listSumInt ((B.map (fun t => (c m2 * t.1, shiftRes p m2 t.2))).map (fun s2 =>
        (c m1 * t1.1) * s2.1 * ν (shiftRes p m1 t1.2 ++ s2.2))))
      (fun t _ => Nat.mod_lt _ hp0)
      (fun m2 _ => Nat.mod_lt _ hp0)
      (fun t ht => by
        dsimp only [φ, ψ]
        calc ((m1 + t) % p + (p - m1)) % p
            = (m1 + t + (p - m1)) % p := by rw [Nat.add_mod ((m1 + t) % p), Nat.mod_mod, ← Nat.add_mod]
          _ = (t + p) % p := by congr 1; omega
          _ = t % p := Nat.add_mod_right t p
          _ = t := Nat.mod_eq_of_lt ht)
      (fun m2 hm2 => by
        dsimp only [φ, ψ]
        calc (m1 + (m2 + (p - m1)) % p) % p
            = (m1 + (m2 + (p - m1))) % p := by rw [Nat.add_mod m1 ((m2 + (p - m1)) % p), Nat.mod_mod, ← Nat.add_mod]
          _ = (m2 + p) % p := by congr 1; omega
          _ = m2 % p := Nat.add_mod_right m2 p
          _ = m2 := Nat.mod_eq_of_lt hm2)]
    have h2 : ∀ t, t < p →
        listSumInt ((B.map (fun t2 => (c (φ t) * t2.1, shiftRes p (φ t) t2.2))).map (fun s2 =>
          (c m1 * t1.1) * s2.1 * ν (shiftRes p m1 t1.2 ++ s2.2))) =
        listSumInt (B.map (fun t2 =>
          (t1.1 * t2.1 * (c m1 * c ((m1 + t) % p))) * ν (t1.2 ++ shiftRes p t t2.2))) := by
      intro t ht
      rw [List.map_map]
      refine listSumInt_map_congr B _ _ (fun t2 _ => ?_)
      dsimp only [Function.comp, φ]
      have hν : ν (shiftRes p m1 t1.2 ++ shiftRes p ((m1 + t) % p) t2.2) =
                ν (t1.2 ++ shiftRes p t t2.2) := by
        rw [← hshift (p - m1), shiftRes_append, shiftRes_comp, shiftRes_comp]
        have e1 : (p - m1 + m1) % p = 0 := by
          have : p - m1 + m1 = p := by omega
          rw [this, Nat.mod_self]
        have e2 : (p - m1 + (m1 + t) % p) % p = t % p := by
          calc (p - m1 + (m1 + t) % p) % p
              = (p - m1 + (m1 + t)) % p := by rw [Nat.add_mod (p - m1), Nat.mod_mod, ← Nat.add_mod]
            _ = (t + p) % p := by congr 1; omega
            _ = t % p := Nat.add_mod_right t p
        rw [e1, e2, shiftRes_mod]
        apply hset
        intro r hr
        constructor
        · rintro ⟨x, hx, hxr⟩
          rcases List.mem_append.mp hx with hL | hR
          · obtain ⟨y, hy, hyr⟩ := (shiftRes_zero_sameRes p t1.2 r hr).mp ⟨x, hL, hxr⟩
            exact ⟨y, List.mem_append_left _ hy, hyr⟩
          · exact ⟨x, List.mem_append_right _ hR, hxr⟩
        · rintro ⟨x, hx, hxr⟩
          rcases List.mem_append.mp hx with hL | hR
          · obtain ⟨y, hy, hyr⟩ := (shiftRes_zero_sameRes p t1.2 r hr).mpr ⟨x, hL, hxr⟩
            exact ⟨y, List.mem_append_left _ hy, hyr⟩
          · exact ⟨x, List.mem_append_right _ hR, hxr⟩
      rw [hν]
      have hmul : (c m1 * t1.1) * (c ((m1 + t) % p) * t2.1) =
                  t1.1 * t2.1 * (c m1 * c ((m1 + t) % p)) := by ac_rfl
      rw [hmul]
    rw [sumNat_congr h2, ← listSumInt_sumNat_swap]
  rw [sumNat_congr h1, ← listSumInt_sumNat_swap]
  refine listSumInt_map_congr B _ _ (fun t1 _ => ?_)
  rw [← listSumInt_sumNat_swap]
  refine listSumInt_map_congr B _ _ (fun t2 _ => ?_)
  rw [sumNat_swap]
  refine sumNat_congr (fun t _ => ?_)
  have hmul_out : ∀ m, m < p →
      t1.1 * t2.1 * (c m * c ((m + t) % p)) * ν (t1.2 ++ shiftRes p t t2.2) =
      (t1.1 * t2.1 * ν (t1.2 ++ shiftRes p t t2.2)) * (c m * c ((m + t) % p)) := by
    intro m _; ac_rfl
  rw [sumNat_congr hmul_out, sumNat_mul_left]
  ac_rfl

theorem quadForm_blk0_collapse {p : Nat} (hp : 3 ≤ p)
    (ν : List Nat → Int)
    (hset : ∀ U V, sameRes p U V → ν U = ν V)
    (hshift : ∀ s U, ν (shiftRes p s U) = ν U)
    (v0 : Int) (B : List (Int × List Nat)) :
    quadForm ν ((v0, []) :: shiftedPoly p (fun _ => 1) B) =
      v0 * v0 * ν [] +
      listSumInt (B.map (fun t => (2 * v0 * (p : Int) * t.1) * ν t.2)) +
      listSumInt (B.map (fun t1 =>
        listSumInt (B.map (fun t2 =>
          sumNat p (fun t =>
            (t1.1 * t2.1 * (p : Int)) * ν (t1.2 ++ shiftRes p t t2.2)))))) := by
  let P := shiftedPoly p (fun _ => 1) B
  have hcons : quadForm ν ((v0, []) :: P) =
      v0 * v0 * ν [] +
      2 * v0 * listSumInt (P.map (fun s => s.1 * ν s.2)) +
      quadForm ν P := by
    unfold quadForm
    simp only [List.map_cons, listSumInt, List.nil_append, List.append_nil]
    have hcross1 : listSumInt (P.map (fun s => v0 * s.1 * ν s.2)) =
        v0 * listSumInt (P.map (fun s => s.1 * ν s.2)) := by
      rw [← listSumInt_map_mul_left]
      exact listSumInt_map_congr P _ _ (fun s _ => by ac_rfl)
    have hcross2 : listSumInt (P.map (fun s1 =>
          s1.1 * v0 * ν s1.2 + listSumInt (P.map (fun s2 => s1.1 * s2.1 * ν (s1.2 ++ s2.2))))) =
        v0 * listSumInt (P.map (fun s => s.1 * ν s.2)) +
        listSumInt (P.map (fun s1 => listSumInt (P.map (fun s2 => s1.1 * s2.1 * ν (s1.2 ++ s2.2))))) := by
      rw [listSumInt_map_add]
      congr 1
      rw [← listSumInt_map_mul_left]
      exact listSumInt_map_congr P _ _ (fun s _ => by ac_rfl)
    rw [hcross1, hcross2]
    have hmul2 : 2 * v0 * listSumInt (P.map (fun s => s.1 * ν s.2)) =
                 v0 * listSumInt (P.map (fun s => s.1 * ν s.2)) +
                 v0 * listSumInt (P.map (fun s => s.1 * ν s.2)) := by
      rw [← Int.add_mul]; congr 1; omega
    omega
  rw [hcons]
  have hlin : 2 * v0 * listSumInt (P.map (fun s => s.1 * ν s.2)) =
      listSumInt (B.map (fun t => (2 * v0 * (p : Int) * t.1) * ν t.2)) := by
    dsimp only [P, shiftedPoly]
    rw [listSumInt_flatMap, listSumInt_range]
    have hm : ∀ m, m < p →
        listSumInt ((B.map (fun t => (1 * t.1, shiftRes p m t.2))).map (fun s => s.1 * ν s.2)) =
        listSumInt (B.map (fun t => t.1 * ν t.2)) := by
      intro m _
      rw [List.map_map]
      refine listSumInt_map_congr B _ _ (fun t _ => ?_)
      dsimp only [Function.comp]
      rw [Int.one_mul, hshift m t.2]
    rw [sumNat_congr hm, sumNat_const, ← listSumInt_map_mul_left, ← listSumInt_map_mul_left]
    refine listSumInt_map_congr B _ _ (fun t _ => by ac_rfl)
  rw [hlin]
  have hquad := quadForm_shiftedPoly_collapse hp ν hset hshift (fun _ => 1) B
  have hquad' : quadForm ν P =
      listSumInt (B.map (fun t1 =>
        listSumInt (B.map (fun t2 =>
          sumNat p (fun t =>
            (t1.1 * t2.1 * (p : Int)) * ν (t1.2 ++ shiftRes p t t2.2)))))) := by
    rw [hquad]
    refine listSumInt_map_congr B _ _ (fun t1 _ =>
      listSumInt_map_congr B _ _ (fun t2 _ =>
        sumNat_congr (fun t _ => by
          have hc : sumNat p (fun _ => (1 : Int) * 1) = (p : Int) := by
            rw [sumNat_const]; omega
          rw [hc])))
  rw [hquad']

/-! ### 8. Association-List Orbit Accumulator and Certified Upper Bounds -/

def evalAssoc (acc : List (List Nat × Int)) (ν : List Nat → Int) : Int :=
  listSumInt (acc.map (fun kv => kv.2 * ν kv.1))

def addAssoc (k : List Nat) (v : Int) : List (List Nat × Int) → List (List Nat × Int)
  | [] => if v == 0 then [] else [(k, v)]
  | (k', v') :: rest =>
    if k == k' then (k', v' + v) :: rest
    else (k', v') :: addAssoc k v rest

theorem evalAssoc_addAssoc (k : List Nat) (v : Int) (acc : List (List Nat × Int))
    (ν : List Nat → Int) :
    evalAssoc (addAssoc k v acc) ν = v * ν k + evalAssoc acc ν := by
  induction acc with
  | nil =>
    unfold addAssoc evalAssoc
    by_cases hv : (v == 0) = true
    · have hv0 : v = 0 := beq_iff_eq.mp hv
      rw [hv, hv0]; simp [listSumInt]
    · have hvf : (v == 0) = false := by
        cases h : (v == 0)
        · rfl
        · exact False.elim (hv h)
      rw [hvf]; simp [listSumInt]
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    unfold addAssoc
    by_cases hk : (k == k') = true
    · have hkeq : k = k' := beq_iff_eq.mp hk
      subst hkeq
      rw [hk]
      simp only [↓reduceIte, evalAssoc, List.map_cons, listSumInt, Int.add_mul]
      omega
    · have hkf : (k == k') = false := by
        cases h : (k == k')
        · rfl
        · exact False.elim (hk h)
      rw [hkf]
      simp only [Bool.false_eq_true, ↓reduceIte, evalAssoc, List.map_cons, listSumInt]
      have ih' : evalAssoc (addAssoc k v rest) ν = v * ν k + evalAssoc rest ν := ih
      unfold evalAssoc at ih'
      omega

def addTerm (p : Nat) (invTab : Array Nat) (acc : List (List Nat × Int))
    (coeff : Int) (U : List Nat) : List (List Nat × Int) :=
  if coeff == 0 then acc
  else match canonOrb p invTab U with
  | none => acc
  | some R => addAssoc R coeff acc

theorem evalAssoc_addTerm {p D : Nat} {invTab : Array Nat} {μ : List Nat → Int}
    (hinv : ValidInvTab p invTab) (h : FeasibleL2Cyclic p D μ)
    (acc : List (List Nat × Int)) (coeff : Int) (U : List Nat) :
    evalAssoc (addTerm p invTab acc coeff U) (μAvg p μ) =
      coeff * μAvg p μ U + evalAssoc acc (μAvg p μ) := by
  unfold addTerm
  by_cases hc : (coeff == 0) = true
  · have hc0 : coeff = 0 := beq_iff_eq.mp hc
    rw [hc, hc0]; simp
  · have hcf : (coeff == 0) = false := by
      cases h0 : (coeff == 0)
      · rfl
      · exact False.elim (hc h0)
    rw [hcf]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have heq := μAvg_eq_canonOrb hinv h U
    cases hco : canonOrb p invTab U with
    | none =>
      rw [hco] at heq
      rw [heq, Int.mul_zero, Int.zero_add]
    | some R =>
      rw [hco] at heq
      rw [evalAssoc_addAssoc, heq]

def foldNat (n : Nat) (acc : List (List Nat × Int))
    (step : List (List Nat × Int) → Nat → List (List Nat × Int)) : List (List Nat × Int) :=
  match n with
  | 0 => acc
  | k + 1 => step (foldNat k acc step) k

theorem evalAssoc_foldNat (n : Nat) (acc : List (List Nat × Int))
    (step : List (List Nat × Int) → Nat → List (List Nat × Int))
    (f : Nat → Int) (ν : List Nat → Int)
    (hstep : ∀ a i, i < n → evalAssoc (step a i) ν = f i + evalAssoc a ν) :
    evalAssoc (foldNat n acc step) ν = sumNat n f + evalAssoc acc ν := by
  induction n with
  | zero => simp [foldNat, sumNat]
  | succ k ih =>
    simp only [foldNat, sumNat_succ]
    rw [hstep _ k (Nat.lt_succ_self k), ih (fun a i hi => hstep a i (Nat.lt_succ_of_lt hi))]
    omega

theorem evalAssoc_foldl {α : Type} (l : List α) (acc : List (List Nat × Int))
    (step : List (List Nat × Int) → α → List (List Nat × Int))
    (f : α → Int) (ν : List Nat → Int)
    (hstep : ∀ a x, x ∈ l → evalAssoc (step a x) ν = f x + evalAssoc a ν) :
    evalAssoc (l.foldl step acc) ν = listSumInt (l.map f) + evalAssoc acc ν := by
  induction l generalizing acc with
  | nil => simp [listSumInt]
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, listSumInt]
    rw [ih (step acc x) (fun a y hy => hstep a y (List.mem_cons_of_mem x hy)),
        hstep acc x (List.mem_cons_self ..)]
    omega

def accumBlk0 (p : Nat) (invTab : Array Nat) (iv : Array Int)
    (acc : List (List Nat × Int)) : List (List Nat × Int) :=
  let v0 := iv[0]!
  let B := baseTerms p iv 1
  let acc1 := addTerm p invTab acc (v0 * v0) []
  let acc2 := B.foldl (fun a t =>
    addTerm p invTab a ((2 : Int) * v0 * (p : Int) * t.1) t.2) acc1
  B.foldl (fun a1 t1 =>
    B.foldl (fun a2 t2 =>
      foldNat p a2 (fun a3 t =>
        addTerm p invTab a3 (t1.1 * t2.1 * (p : Int)) (t1.2 ++ shiftRes p t t2.2))) a1) acc2

theorem evalAssoc_accumBlk0 {p D : Nat} {invTab : Array Nat} {μ : List Nat → Int}
    (hinv : ValidInvTab p invTab) (h : FeasibleL2Cyclic p D μ)
    (iv : Array Int) (acc : List (List Nat × Int)) :
    evalAssoc (accumBlk0 p invTab iv acc) (μAvg p μ) =
      quadForm (μAvg p μ) ((iv[0]!, []) :: shiftedPoly p (fun _ => 1) (baseTerms p iv 1)) +
      evalAssoc acc (μAvg p μ) := by
  have havg := μAvg_feasible hinv h
  have hcol := quadForm_blk0_collapse hinv.1 (μAvg p μ) havg.set_inv (μAvg_shift hinv h) iv[0]! (baseTerms p iv 1)
  unfold accumBlk0
  dsimp only
  let B := baseTerms p iv 1
  rw [evalAssoc_foldl B _ _ (fun t1 =>
        listSumInt (B.map (fun t2 =>
          sumNat p (fun t =>
            (t1.1 * t2.1 * (p : Int)) * μAvg p μ (t1.2 ++ shiftRes p t t2.2)))))
      (μAvg p μ)
      (fun a1 t1 _ =>
        evalAssoc_foldl B a1 _ (fun t2 =>
          sumNat p (fun t =>
            (t1.1 * t2.1 * (p : Int)) * μAvg p μ (t1.2 ++ shiftRes p t t2.2)))
          (μAvg p μ)
          (fun a2 t2 _ =>
            evalAssoc_foldNat p a2 _ (fun t =>
              (t1.1 * t2.1 * (p : Int)) * μAvg p μ (t1.2 ++ shiftRes p t t2.2))
              (μAvg p μ)
              (fun a3 t _ => evalAssoc_addTerm hinv h a3 _ _)))]
  have hstep2 := evalAssoc_foldl (baseTerms p iv 1)
      (addTerm p invTab acc (iv[0]! * iv[0]!) [])
      (fun a t => addTerm p invTab a ((2 : Int) * iv[0]! * (p : Int) * t.1) t.2)
      (fun t => ((2 : Int) * iv[0]! * (p : Int) * t.1) * μAvg p μ t.2)
      (μAvg p μ)
      (fun a t _ => evalAssoc_addTerm hinv h a _ _)
  rw [hstep2]
  rw [evalAssoc_addTerm hinv h acc _ _]
  rw [hcol]
  dsimp only [B]
  omega

def accumBlk1 (p : Nat) (invTab : Array Nat) (rc : Array Int) (iw : Array Int)
    (acc : List (List Nat × Int)) : List (List Nat × Int) :=
  let B := baseTerms p iw 0
  B.foldl (fun a1 t1 =>
    B.foldl (fun a2 t2 =>
      foldNat p a2 (fun a3 t =>
        addTerm p invTab a3 (t1.1 * t2.1 * rc[t]!) (t1.2 ++ shiftRes p t t2.2))) a1) acc

theorem evalAssoc_accumBlk1 {p D : Nat} {invTab : Array Nat} {μ : List Nat → Int}
    (hinv : ValidInvTab p invTab) (h : FeasibleL2Cyclic p D μ)
    (cVec iw : Array Int) (acc : List (List Nat × Int)) :
    evalAssoc (accumBlk1 p invTab (autoCorr p cVec) iw acc) (μAvg p μ) =
      quadForm (μAvg p μ) (shiftedPoly p (fun m => cVec[m]!) (baseTerms p iw 0)) +
      evalAssoc acc (μAvg p μ) := by
  have havg := μAvg_feasible hinv h
  have hcol := quadForm_shiftedPoly_collapse hinv.1 (μAvg p μ) havg.set_inv (μAvg_shift hinv h)
    (fun m => cVec[m]!) (baseTerms p iw 0)
  unfold accumBlk1
  dsimp only
  let B := baseTerms p iw 0
  rw [evalAssoc_foldl B _ _ (fun t1 =>
        listSumInt (B.map (fun t2 =>
          sumNat p (fun t =>
            (t1.1 * t2.1 * (autoCorr p cVec)[t]!) * μAvg p μ (t1.2 ++ shiftRes p t t2.2)))))
      (μAvg p μ)
      (fun a1 t1 _ =>
        evalAssoc_foldl B a1 _ (fun t2 =>
          sumNat p (fun t =>
            (t1.1 * t2.1 * (autoCorr p cVec)[t]!) * μAvg p μ (t1.2 ++ shiftRes p t t2.2)))
          (μAvg p μ)
          (fun a2 t2 _ =>
            evalAssoc_foldNat p a2 _ (fun t =>
              (t1.1 * t2.1 * (autoCorr p cVec)[t]!) * μAvg p μ (t1.2 ++ shiftRes p t t2.2))
              (μAvg p μ)
              (fun a3 t _ => evalAssoc_addTerm hinv h a3 _ _)))]
  rw [hcol]
  congr 1
  refine listSumInt_map_congr B _ _ (fun t1 _ =>
    listSumInt_map_congr B _ _ (fun t2 _ =>
      sumNat_congr (fun t ht => ?_)))
  have hrc : (autoCorr p cVec)[t]! = sumNat p (fun m => cVec[m]! * cVec[(m + t) % p]!) := by
    unfold autoCorr
    rw [getElem!_pos _ t (by simp; exact ht)]
    simp
  rw [hrc]

structure CyclicSosCert where
  p : Nat
  invTab : Array Nat
  cVec : Array Int
  blk0 : List (Array Int)
  blk1 : List (Array Int)

def accumCert (cert : CyclicSosCert) : List (List Nat × Int) :=
  let rc := autoCorr cert.p cert.cVec
  let acc0 := cert.blk0.foldl (fun a iv => accumBlk0 cert.p cert.invTab iv a) []
  cert.blk1.foldl (fun a iw => accumBlk1 cert.p cert.invTab rc iw a) acc0

theorem evalAssoc_accumCert_nonneg {D : Nat} {μ : List Nat → Int}
    (cert : CyclicSosCert)
    (hinv : ValidInvTab cert.p cert.invTab)
    (h : FeasibleL2Cyclic cert.p D μ) :
    0 ≤ evalAssoc (accumCert cert) (μAvg cert.p μ) := by
  have havg := μAvg_feasible hinv h
  have hblk0_nn : ∀ iv : Array Int,
      0 ≤ quadForm (μAvg cert.p μ)
            ((iv[0]!, []) :: shiftedPoly cert.p (fun _ => 1) (baseTerms cert.p iv 1)) := by
    intro iv
    apply havg.psd
    intro t ht
    simp only [List.mem_cons] at ht
    rcases ht with rfl | ht'
    · simp
    · exact shiftedPoly_len_le2 cert.p _ _ (baseTerms_len_le2 cert.p iv 1) t ht'
  have hblk1_nn : ∀ iw : Array Int,
      0 ≤ quadForm (μAvg cert.p μ)
            (shiftedPoly cert.p (fun m => cert.cVec[m]!) (baseTerms cert.p iw 0)) := by
    intro iw
    apply havg.psd
    exact shiftedPoly_len_le2 cert.p _ _ (baseTerms_len_le2 cert.p iw 0)
  unfold accumCert
  dsimp only
  rw [evalAssoc_foldl cert.blk1 _ _ (fun iw =>
        quadForm (μAvg cert.p μ)
          (shiftedPoly cert.p (fun m => cert.cVec[m]!) (baseTerms cert.p iw 0)))
      (μAvg cert.p μ)
      (fun a iw _ => evalAssoc_accumBlk1 hinv h cert.cVec iw a)]
  rw [evalAssoc_foldl cert.blk0 [] _ (fun iv =>
        quadForm (μAvg cert.p μ)
          ((iv[0]!, []) :: shiftedPoly cert.p (fun _ => 1) (baseTerms cert.p iv 1)))
      (μAvg cert.p μ)
      (fun a iv _ => evalAssoc_accumBlk0 hinv h iv a)]
  have h1 := listSumInt_map_nonneg cert.blk1 _ (fun iw _ => hblk1_nn iw)
  have h0 := listSumInt_map_nonneg cert.blk0 _ (fun iv _ => hblk0_nn iv)
  have hnil : evalAssoc [] (μAvg cert.p μ) = 0 := rfl
  rw [hnil]
  omega

def summarizeAcc (acc : List (List Nat × Int)) : Bool × Int × Int × Int × Int :=
  acc.foldl (fun st kv =>
    let (ok, c0, c1, sL2, sCap) := st
    let (R, c) := kv
    if R.isEmpty then (ok, c0 + c, c1, sL2, sCap)
    else if R == [0] then (ok, c0, c1 + c, sL2, sCap)
    else
      let ok' := ok && (R.length ≤ 4)
      let posC := if 0 < c then c else 0
      let addL2 := if R.length ≤ 2 then posC else (Int.natAbs c : Int)
      (ok', c0, c1, sL2 + addL2, sCap + posC)) (true, 0, 0, 0, 0)

theorem summarizeAcc_bound_L2 {p D : Nat} {invTab : Array Nat} {μ : List Nat → Int}
    (hinv : ValidInvTab p invTab) (h : FeasibleL2Cyclic p D μ)
    (acc : List (List Nat × Int)) :
    let (ok, c0, c1, sL2, _) := summarizeAcc acc
    ok = true →
    evalAssoc acc (μAvg p μ) ≤
      (c0 + sL2) * ((p * (p - 1) * D : Nat) : Int) +
      c1 * (((p - 1 : Nat) : Int) * sumObj p μ) := by
  have havg := μAvg_feasible hinv h
  let Davg : Int := ((p * (p - 1) * D : Nat) : Int)
  have hfold : ∀ (L : List (List Nat × Int)) (ok0 : Bool) (c00 c10 sL20 sCap0 : Int),
      let (ok, c0, c1, sL2, _) := L.foldl (fun st kv =>
        let (ok, c0, c1, sL2, sCap) := st
        let (R, c) := kv
        if R.isEmpty then (ok, c0 + c, c1, sL2, sCap)
        else if R == [0] then (ok, c0, c1 + c, sL2, sCap)
        else
          let ok' := ok && (R.length ≤ 4)
          let posC := if 0 < c then c else 0
          let addL2 := if R.length ≤ 2 then posC else (Int.natAbs c : Int)
          (ok', c0, c1, sL2 + addL2, sCap + posC)) (ok0, c00, c10, sL20, sCap0)
      ok = true →
      ok0 = true ∧
      evalAssoc L (μAvg p μ) + (c00 + sL20) * Davg + c10 * (((p - 1 : Nat) : Int) * sumObj p μ) ≤
        (c0 + sL2) * Davg + c1 * (((p - 1 : Nat) : Int) * sumObj p μ) := by
    intro L
    induction L with
    | nil =>
      intro ok0 c00 c10 sL20 sCap0 hok
      exact ⟨hok, by simp [evalAssoc, listSumInt]⟩
    | cons kv rest ih =>
      intro ok0 c00 c10 sL20 sCap0
      rcases kv with ⟨R, c⟩
      simp only [List.foldl_cons]
      by_cases hE : R.isEmpty = true
      · have hRnil : R = [] := List.isEmpty_iff.mp hE
        subst hRnil
        simp only [List.isEmpty_nil, ↓reduceIte]
        intro hok
        have ⟨hok0, hrest⟩ := ih ok0 (c00 + c) c10 sL20 sCap0 hok
        refine ⟨hok0, ?_⟩
        simp only [evalAssoc, List.map_cons, listSumInt] at hrest ⊢
        have hDavg_eq : ((p * (p - 1) * D : Nat) : Int) = Davg := rfl
        rw [havg.norm, hDavg_eq]
        have he : c * Davg + (c00 + sL20) * Davg = (c00 + c + sL20) * Davg := by
          rw [← Int.add_mul]; congr 1; omega
        omega
      · have hEf : R.isEmpty = false := by
          cases h0 : R.isEmpty
          · rfl
          · exact False.elim (hE h0)
        rw [hEf]
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases h0 : (R == [0]) = true
        · have hR0 : R = [0] := beq_iff_eq.mp h0
          subst hR0
          simp only [beq_self_eq_true, ↓reduceIte]
          intro hok
          have ⟨hok0, hrest⟩ := ih ok0 c00 (c10 + c) sL20 sCap0 hok
          refine ⟨hok0, ?_⟩
          simp only [evalAssoc, List.map_cons, listSumInt] at hrest ⊢
          rw [μAvg_singleton h 0]
          have he : c * (((p - 1 : Nat) : Int) * sumObj p μ) +
                    c10 * (((p - 1 : Nat) : Int) * sumObj p μ) =
                    (c10 + c) * (((p - 1 : Nat) : Int) * sumObj p μ) := by
            rw [← Int.add_mul]; congr 1; omega
          omega
        · have h0f : (R == [0]) = false := by
            cases h1 : (R == [0])
            · rfl
            · exact False.elim (h0 h1)
          rw [h0f]
          simp only [Bool.false_eq_true, ↓reduceIte]
          intro hok
          have ⟨hok', hrest⟩ := ih (ok0 && decide (R.length ≤ 4)) c00 c10
            (sL20 + if R.length ≤ 2 then (if 0 < c then c else 0) else (Int.natAbs c : Int))
            (sCap0 + if 0 < c then c else 0) hok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hok'
          refine ⟨hok'.1, ?_⟩
          have hR4 : R.length ≤ 4 := hok'.2
          have hterm : c * μAvg p μ R ≤
              (if R.length ≤ 2 then (if 0 < c then c else 0) else (Int.natAbs c : Int)) * Davg := by
            by_cases hR2 : R.length ≤ 2
            · simp only [hR2, ↓reduceIte]
              have hnn := row_nonneg havg hR2
              have hle := row_le_D havg hR2
              by_cases hc : 0 < c
              · simp only [hc, ↓reduceIte]
                exact Int.mul_le_mul_of_nonneg_left hle (by omega)
              · simp only [hc, ↓reduceIte, Int.zero_mul]
                have hneg : 0 ≤ (-c) * μAvg p μ R := Int.mul_nonneg (by omega) hnn
                have : c * μAvg p μ R = -((-c) * μAvg p μ R) := by
                  rw [Int.neg_mul, Int.neg_neg]
                omega
            · simp only [hR2, ↓reduceIte]
              have ⟨hlo, hhi⟩ := abs_le_D havg hR4
              by_cases hc : 0 ≤ c
              · have habs : (Int.natAbs c : Int) = c := Int.natAbs_of_nonneg hc
                rw [habs]
                exact Int.mul_le_mul_of_nonneg_left hhi hc
              · have habs : (Int.natAbs c : Int) = -c := by omega
                rw [habs]
                have h1 := Int.mul_le_mul_of_nonneg_left (show -μAvg p μ R ≤ Davg by omega) (show 0 ≤ -c by omega)
                have h2 : (-c) * (-μAvg p μ R) = c * μAvg p μ R := by
                  rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
                omega
          simp only [evalAssoc, List.map_cons, listSumInt] at hrest ⊢
          have he : (c00 + (sL20 + (if R.length ≤ 2 then (if 0 < c then c else 0) else (Int.natAbs c : Int)))) * Davg =
                    (c00 + sL20) * Davg + (if R.length ≤ 2 then (if 0 < c then c else 0) else (Int.natAbs c : Int)) * Davg := by
            rw [← Int.add_mul]; congr 1; omega
          rw [he] at hrest
          omega
  intro hok
  have h1 := (hfold acc true 0 0 0 0 hok).2
  simp only [Int.add_zero, Int.zero_mul] at h1
  exact h1

theorem summarizeAcc_bound_cap3 {p : Nat} {invTab : Array Nat} {S : Fin p → Bool}
    (hinv : ValidInvTab p invTab) (hfree : Cyclic3APFree p S)
    (acc : List (List Nat × Int)) :
    let (_, c0, c1, _, sCap) := summarizeAcc acc
    evalAssoc acc (μAvg p (indVal p S)) ≤
      (c0 + sCap) * ((p * (p - 1) : Nat) : Int) +
      c1 * (((p - 1 : Nat) : Int) * (cyclicCard p S : Int)) := by
  have h := integral_L2Cyclic_feasible hinv.1 hfree
  have havg := μAvg_feasible hinv h
  let Davg : Int := ((p * (p - 1) : Nat) : Int)
  have hDavg_eq : ((p * (p - 1) * 1 : Nat) : Int) = Davg := by simp [Davg]
  have hfold : ∀ (L : List (List Nat × Int)) (ok0 : Bool) (c00 c10 sL20 sCap0 : Int),
      let (_, c0, c1, _, sCap) := L.foldl (fun st kv =>
        let (ok, c0, c1, sL2, sCap) := st
        let (R, c) := kv
        if R.isEmpty then (ok, c0 + c, c1, sL2, sCap)
        else if R == [0] then (ok, c0, c1 + c, sL2, sCap)
        else
          let ok' := ok && (R.length ≤ 4)
          let posC := if 0 < c then c else 0
          let addL2 := if R.length ≤ 2 then posC else (Int.natAbs c : Int)
          (ok', c0, c1, sL2 + addL2, sCap + posC)) (ok0, c00, c10, sL20, sCap0)
      evalAssoc L (μAvg p (indVal p S)) + (c00 + sCap0) * Davg +
          c10 * (((p - 1 : Nat) : Int) * (cyclicCard p S : Int)) ≤
        (c0 + sCap) * Davg + c1 * (((p - 1 : Nat) : Int) * (cyclicCard p S : Int)) := by
    intro L
    induction L with
    | nil =>
      intro ok0 c00 c10 sL20 sCap0
      simp [evalAssoc, listSumInt]
    | cons kv rest ih =>
      intro ok0 c00 c10 sL20 sCap0
      rcases kv with ⟨R, c⟩
      simp only [List.foldl_cons]
      by_cases hE : R.isEmpty = true
      · have hRnil : R = [] := List.isEmpty_iff.mp hE
        subst hRnil
        simp only [List.isEmpty_nil, ↓reduceIte]
        have hrest := ih ok0 (c00 + c) c10 sL20 sCap0
        simp only [evalAssoc, List.map_cons, listSumInt] at hrest ⊢
        rw [havg.norm, hDavg_eq]
        have he : c * Davg + (c00 + sCap0) * Davg = (c00 + c + sCap0) * Davg := by
          rw [← Int.add_mul]; congr 1; omega
        omega
      · have hEf : R.isEmpty = false := by
          cases h0 : R.isEmpty
          · rfl
          · exact False.elim (hE h0)
        rw [hEf]
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases h0 : (R == [0]) = true
        · have hR0 : R = [0] := beq_iff_eq.mp h0
          subst hR0
          simp only [beq_self_eq_true, ↓reduceIte]
          have hrest := ih ok0 c00 (c10 + c) sL20 sCap0
          simp only [evalAssoc, List.map_cons, listSumInt] at hrest ⊢
          rw [μAvg_singleton h 0, sumObj_indVal]
          have he : c * (((p - 1 : Nat) : Int) * (cyclicCard p S : Int)) +
                    c10 * (((p - 1 : Nat) : Int) * (cyclicCard p S : Int)) =
                    (c10 + c) * (((p - 1 : Nat) : Int) * (cyclicCard p S : Int)) := by
            rw [← Int.add_mul]; congr 1; omega
          omega
        · have h0f : (R == [0]) = false := by
            cases h1 : (R == [0])
            · rfl
            · exact False.elim (h0 h1)
          rw [h0f]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hrest := ih (ok0 && decide (R.length ≤ 4)) c00 c10
            (sL20 + if R.length ≤ 2 then (if 0 < c then c else 0) else (Int.natAbs c : Int))
            (sCap0 + if 0 < c then c else 0)
          have ⟨hnn, hle⟩ := μAvg_nonneg_of_bounds (p := p)
            (fun U => (indVal_bounds p S U).1) (fun U => (indVal_bounds p S U).2) R
          have hterm : c * μAvg p (indVal p S) R ≤ (if 0 < c then c else 0) * Davg := by
            by_cases hc : 0 < c
            · simp only [hc, ↓reduceIte]
              exact Int.mul_le_mul_of_nonneg_left hle (by omega)
            · simp only [hc, ↓reduceIte, Int.zero_mul]
              have hneg : 0 ≤ (-c) * μAvg p (indVal p S) R := Int.mul_nonneg (by omega) hnn
              have : c * μAvg p (indVal p S) R = -((-c) * μAvg p (indVal p S) R) := by
                rw [Int.neg_mul, Int.neg_neg]
              omega
          simp only [evalAssoc, List.map_cons, listSumInt] at hrest ⊢
          have he : (c00 + (sCap0 + (if 0 < c then c else 0))) * Davg =
                    (c00 + sCap0) * Davg + (if 0 < c then c else 0) * Davg := by
            rw [← Int.add_mul]; congr 1; omega
          rw [he] at hrest
          omega
  have h1 := hfold acc true 0 0 0 0
  simp only [Int.add_zero, Int.zero_mul] at h1
  exact h1

def verifyCertL2 (cert : CyclicSosCert) (num den : Int) : Bool :=
  if !checkInvTab cert.p cert.invTab then false
  else if !(0 < den) then false
  else
    let (ok, c0, c1, sL2, _) := summarizeAcc (accumCert cert)
    let dLin := -c1
    ok && decide (0 < dLin) && decide ((cert.p : Int) * (c0 + sL2) * den ≤ num * dLin)

def verifyCertCap3 (cert : CyclicSosCert) (cap : Nat) : Bool :=
  if !checkInvTab cert.p cert.invTab then false
  else
    let (_, c0, c1, _, sCap) := summarizeAcc (accumCert cert)
    let dLin := -c1
    decide (0 < dLin) && decide ((cert.p : Int) * (c0 + sCap) < ((cap + 1 : Nat) : Int) * dLin)

/-- **MASTER SOUNDNESS THEOREM 1 (Order-2 Lasserre `L_2(ℤ_p)` Rational Upper Bound):**
    If `verifyCertL2 cert num den = true`, then EVERY `FeasibleL2Cyclic cert.p D μ` satisfies
    `den * sumObj cert.p μ ≤ num * D`. Zero `Classical.choice`, zero floats! -/
theorem agl_sos_bound_L2 (cert : CyclicSosCert) (num den : Int)
    (hcheck : verifyCertL2 cert num den = true)
    {D : Nat} {μ : List Nat → Int} (h : FeasibleL2Cyclic cert.p D μ) :
    den * sumObj cert.p μ ≤ num * (D : Int) := by
  unfold verifyCertL2 at hcheck
  cases hinvb : checkInvTab cert.p cert.invTab
  · rw [hinvb] at hcheck; simp at hcheck
  · rw [hinvb] at hcheck
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck
    have hinv := validInvTab_of_check hinvb
    have hp : 3 ≤ cert.p := hinv.1
    by_cases hden : (0 < den)
    · simp only [hden, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck
      have hnn := evalAssoc_accumCert_nonneg cert hinv h
      have hbd := summarizeAcc_bound_L2 hinv h (accumCert cert)
      generalize hs : summarizeAcc (accumCert cert) = s at hcheck hbd
      rcases s with ⟨ok, c0, c1, sL2, sCap⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
      obtain ⟨⟨hok, hdLin⟩, hineq⟩ := hcheck
      have hbd' := hbd hok
      have hcomb : 0 ≤ (c0 + sL2) * ((cert.p * (cert.p - 1) * D : Nat) : Int) +
                       c1 * (((cert.p - 1 : Nat) : Int) * sumObj cert.p μ) := Int.le_trans hnn hbd'
      have hp1 : (0 : Int) < ((cert.p - 1 : Nat) : Int) := by omega
      have hfac : ((cert.p - 1 : Nat) : Int) * ((-c1) * sumObj cert.p μ) ≤
                  ((cert.p - 1 : Nat) : Int) * ((cert.p : Int) * (c0 + sL2) * (D : Int)) := by
        have eL : ((cert.p - 1 : Nat) : Int) * ((-c1) * sumObj cert.p μ) =
                  -(c1 * (((cert.p - 1 : Nat) : Int) * sumObj cert.p μ)) := by
          rw [Int.neg_mul, Int.mul_neg]; congr 1; ac_rfl
        have eR : ((cert.p - 1 : Nat) : Int) * ((cert.p : Int) * (c0 + sL2) * (D : Int)) =
                  (c0 + sL2) * ((cert.p * (cert.p - 1) * D : Nat) : Int) := by
          push_cast; ac_rfl
        rw [eL, eR]; omega
      have hcore : (-c1) * sumObj cert.p μ ≤ (cert.p : Int) * (c0 + sL2) * (D : Int) :=
        int_le_of_mul_pos_left hp1 hfac
      have h1 := Int.mul_le_mul_of_nonneg_left hcore (by omega : 0 ≤ den)
      have h2 := Int.mul_le_mul_of_nonneg_right hineq (Int.natCast_nonneg D)
      have h3 : (-c1) * (den * sumObj cert.p μ) ≤ (-c1) * (num * (D : Int)) := by
        have eA : (-c1) * (den * sumObj cert.p μ) = den * ((-c1) * sumObj cert.p μ) := by ac_rfl
        have eB : den * ((cert.p : Int) * (c0 + sL2) * (D : Int)) =
                  (cert.p : Int) * (c0 + sL2) * den * (D : Int) := by ac_rfl
        have eC : (-c1) * (num * (D : Int)) = num * (-c1) * (D : Int) := by ac_rfl
        rw [eA, eC]; rw [eB] at h1; exact Int.le_trans h1 h2
      exact int_le_of_mul_pos_left hdLin h3
    · simp only [hden, decide_false, Bool.not_false, ↓reduceIte] at hcheck
      exact Bool.noConfusion hcheck

/-- **MASTER SOUNDNESS THEOREM 2 (Zero-Search Pure Algebraic SoS Proof of `cap_3(ℤ_p) ≤ cap`):**
    If `verifyCertCap3 cert cap = true`, then EVERY cyclically 3-AP-free subset `S : Fin cert.p → Bool`
    satisfies `cyclicCard cert.p S ≤ cap`. Zero combinatorial search, zero `Classical.choice`! -/
theorem agl_sos_bound_cap3 (cert : CyclicSosCert) (cap : Nat)
    (hcheck : verifyCertCap3 cert cap = true)
    {S : Fin cert.p → Bool} (hfree : Cyclic3APFree cert.p S) :
    cyclicCard cert.p S ≤ cap := by
  unfold verifyCertCap3 at hcheck
  cases hinvb : checkInvTab cert.p cert.invTab
  · rw [hinvb] at hcheck; simp at hcheck
  · rw [hinvb] at hcheck
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck
    have hinv := validInvTab_of_check hinvb
    have hp : 3 ≤ cert.p := hinv.1
    have h := integral_L2Cyclic_feasible hp hfree
    have hnn := evalAssoc_accumCert_nonneg cert hinv h
    have hbd := summarizeAcc_bound_cap3 hinv hfree (accumCert cert)
    generalize hs : summarizeAcc (accumCert cert) = s at hcheck hbd
    rcases s with ⟨ok, c0, c1, sL2, sCap⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
    obtain ⟨hdLin, hineq⟩ := hcheck
    have hcomb : 0 ≤ (c0 + sCap) * ((cert.p * (cert.p - 1) : Nat) : Int) +
                     c1 * (((cert.p - 1 : Nat) : Int) * (cyclicCard cert.p S : Int)) :=
      Int.le_trans hnn hbd
    have hp1 : (0 : Int) < ((cert.p - 1 : Nat) : Int) := by omega
    have hfac : ((cert.p - 1 : Nat) : Int) * ((-c1) * (cyclicCard cert.p S : Int)) ≤
                ((cert.p - 1 : Nat) : Int) * ((cert.p : Int) * (c0 + sCap)) := by
      have eL : ((cert.p - 1 : Nat) : Int) * ((-c1) * (cyclicCard cert.p S : Int)) =
                -(c1 * (((cert.p - 1 : Nat) : Int) * (cyclicCard cert.p S : Int))) := by
        rw [Int.neg_mul, Int.mul_neg]; congr 1; ac_rfl
      have eR : ((cert.p - 1 : Nat) : Int) * ((cert.p : Int) * (c0 + sCap)) =
                (c0 + sCap) * ((cert.p * (cert.p - 1) : Nat) : Int) := by
        push_cast; ac_rfl
      rw [eL, eR]; omega
    have hcore : (-c1) * (cyclicCard cert.p S : Int) ≤ (cert.p : Int) * (c0 + sCap) :=
      int_le_of_mul_pos_left hp1 hfac
    have hlt : (-c1) * (cyclicCard cert.p S : Int) < (-c1) * ((cap + 1 : Nat) : Int) := by
      have eR : (-c1) * ((cap + 1 : Nat) : Int) = ((cap + 1 : Nat) : Int) * (-c1) := by ac_rfl
      rw [eR]; exact Int.lt_of_le_of_lt hcore hineq
    have hlt_int : (cyclicCard cert.p S : Int) < ((cap + 1 : Nat) : Int) :=
      int_lt_of_mul_pos_left hdLin hlt
    omega

/-- Decidable verifier for explicit cyclic 3-AP-free lower witnesses on `ℤ_p`. -/
def listToFinSet (p : Nat) (W : List Nat) : Fin p → Bool :=
  fun i => W.elem i.val

def checkCyclicWitness (p : Nat) (W : List Nat) (sz : Nat) : Bool :=
  (3 ≤ p) &&
  (cyclicCard p (listToFinSet p W) == sz) &&
  ((List.range p).all (fun a =>
    (List.range (p - 1)).all (fun d0 =>
      let d := d0 + 1
      !(W.elem a && W.elem ((a + d) % p) && W.elem ((a + 2 * d) % p)))))

theorem cyclicWitness_sound {p sz : Nat} {W : List Nat}
    (hc : checkCyclicWitness p W sz = true) :
    Cyclic3APFree p (listToFinSet p W) ∧ cyclicCard p (listToFinSet p W) = sz := by
  unfold checkCyclicWitness at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
             Bool.not_eq_true'] at hc
  refine ⟨?_, hc.1.2⟩
  intro a d ha hd0 hdp ⟨h0, h1, h2⟩
  have hmem := hc.2 a (List.mem_range.mpr ha) (d - 1) (List.mem_range.mpr (by omega))
  have hd_eq : d - 1 + 1 = d := by omega
  rw [hd_eq] at hmem
  unfold listToFinSet at h0 h1 h2
  simp only [h0, h1, h2, Bool.and_true] at hmem
  exact Bool.noConfusion hmem

end NeonSpectralSos
