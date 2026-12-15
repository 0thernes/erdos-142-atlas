/-!
# JamisonBrouwerSchrijver.lean — First-Principles Proof of Jamison–Brouwer–Schrijver (`|B| ≥ 2q - 1`)

Zero-Mathlib Lean 4.35.0 formalization of the Jamison (1977) / Brouwer–Schrijver (1978)
polynomial-method lower bound for affine line-blocking sets over EVERY finite field `F`:

  If `B ⊆ F × F` intersects every affine line in `AG(2, F)`, then `|B| ≥ 2q - 1`
  where `q = |F|`.

Proof structure (100% self-contained, zero Mathlib, zero `sorry`, zero custom axioms):
1. Axiomatic finite field `FiniteField F` (any prime power `q = |F| ≥ 2`, even or odd).
2. Fermat's Little Theorem `x^(q-1) = 1` (`x ≠ 0`) and `x^q = x` via `List.Perm` on `F \ {0}`.
3. Univariate polynomial Horner factor theorem (`quotLinear`) and root counting:
   any univariate polynomial of length `≤ q` vanishing on all of `F` is identically zero.
4. Bivariate exponent reduction `redExp q k` (`< q`, `≤ k`, preserving evaluation on `F × F`)
   and uniqueness of reduced bivariate polynomials on `F × F`.
5. Brouwer–Schrijver (1978) polynomial `P(X, Y) = ∏_{(a,b) ∈ B'} (a X + b Y - 1)`:
   comparing `redPoly q P` against `(-1)^|B'| (1 - X^{q-1})(1 - Y^{q-1})` forces
   `coeff (q-1, q-1) ≠ 0`, hence `|B'| ≥ 2q - 2` and `|B| ≥ 2q - 1`.
6. Concrete non-vacuity instantiation of `FiniteField (Fin p)` for primes (`p = 2, 3, 5, 7, ...`).

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington
-/

namespace AG3Q

/-! ## Section 1: Finite Fields (`FiniteField F`) and Elementary Field Algebra -/

class FiniteField (F : Type) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  decEq : DecidableEq F
  add_assoc : ∀ a b c : F, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : F, add a b = add b a
  zero_add : ∀ a : F, add zero a = a
  add_left_neg : ∀ a : F, add (neg a) a = zero
  mul_assoc : ∀ a b c : F, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : F, mul a b = mul b a
  one_mul : ∀ a : F, mul one a = a
  left_distrib : ∀ a b c : F, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a : F, a ≠ zero → mul a (inv a) = one
  elems : List F
  elems_nodup : elems.Nodup
  elems_mem : ∀ x : F, x ∈ elems

@[instance_reducible]
instance instDecidableEqFiniteField {F : Type} [FiniteField F] : DecidableEq F := FiniteField.decEq

def f0 {F : Type} [FiniteField F] : F := FiniteField.zero
def f1 {F : Type} [FiniteField F] : F := FiniteField.one
def fadd {F : Type} [FiniteField F] (a b : F) : F := FiniteField.add a b
def fneg {F : Type} [FiniteField F] (a : F) : F := FiniteField.neg a
def fsub {F : Type} [FiniteField F] (a b : F) : F := fadd a (fneg b)
def fmul {F : Type} [FiniteField F] (a b : F) : F := FiniteField.mul a b
def finv {F : Type} [FiniteField F] (a : F) : F := FiniteField.inv a

def fpow {F : Type} [FiniteField F] (x : F) : Nat → F
  | 0 => f1
  | n + 1 => fmul x (fpow x n)

def fOrder (F : Type) [FiniteField F] : Nat := (FiniteField.elems (F := F)).length

scoped infixl:65 " +ᶠ " => fadd
scoped infixl:65 " -ᶠ " => fsub
scoped infixl:70 " *ᶠ " => fmul
scoped prefix:75 "-ᶠ" => fneg
scoped infixr:80 " ^ᶠ " => fpow

section FieldAlgebra

variable {F : Type} [FiniteField F]

theorem fadd_assoc (a b c : F) : (a +ᶠ b) +ᶠ c = a +ᶠ (b +ᶠ c) := FiniteField.add_assoc a b c
theorem fadd_comm (a b : F) : a +ᶠ b = b +ᶠ a := FiniteField.add_comm a b
theorem fzero_add (a : F) : f0 +ᶠ a = a := FiniteField.zero_add a
theorem fadd_zero (a : F) : a +ᶠ f0 = a := by rw [fadd_comm, fzero_add]
theorem fadd_left_neg (a : F) : (-ᶠa) +ᶠ a = f0 := FiniteField.add_left_neg a
theorem fadd_right_neg (a : F) : a +ᶠ (-ᶠa) = f0 := by rw [fadd_comm, fadd_left_neg]
theorem fmul_assoc (a b c : F) : (a *ᶠ b) *ᶠ c = a *ᶠ (b *ᶠ c) := FiniteField.mul_assoc a b c
theorem fmul_comm (a b : F) : a *ᶠ b = b *ᶠ a := FiniteField.mul_comm a b
theorem fone_mul (a : F) : f1 *ᶠ a = a := FiniteField.one_mul a
theorem fmul_one (a : F) : a *ᶠ f1 = a := by rw [fmul_comm, fone_mul]
theorem fleft_distrib (a b c : F) : a *ᶠ (b +ᶠ c) = a *ᶠ b +ᶠ a *ᶠ c := FiniteField.left_distrib a b c
theorem fright_distrib (a b c : F) : (a +ᶠ b) *ᶠ c = a *ᶠ c +ᶠ b *ᶠ c := by
  rw [fmul_comm, fleft_distrib, fmul_comm c a, fmul_comm c b]
theorem fzero_ne_one : (f0 : F) ≠ f1 := FiniteField.zero_ne_one
theorem fone_ne_zero : (f1 : F) ≠ f0 := Ne.symm FiniteField.zero_ne_one
theorem fmul_inv_cancel {a : F} (ha : a ≠ f0) : a *ᶠ finv a = f1 := FiniteField.mul_inv_cancel a ha
theorem finv_mul_cancel {a : F} (ha : a ≠ f0) : finv a *ᶠ a = f1 := by rw [fmul_comm, fmul_inv_cancel ha]

theorem fadd_left_cancel {a b c : F} (h : a +ᶠ b = a +ᶠ c) : b = c := by
  have h1 : (-ᶠa) +ᶠ (a +ᶠ b) = (-ᶠa) +ᶠ (a +ᶠ c) := congrArg ((-ᶠa) +ᶠ ·) h
  rw [← fadd_assoc, ← fadd_assoc, fadd_left_neg, fzero_add, fzero_add] at h1
  exact h1

theorem fadd_right_cancel {a b c : F} (h : a +ᶠ c = b +ᶠ c) : a = b := by
  rw [fadd_comm a c, fadd_comm b c] at h
  exact fadd_left_cancel h

theorem fadd_left_comm (a b c : F) : a +ᶠ (b +ᶠ c) = b +ᶠ (a +ᶠ c) := by
  rw [← fadd_assoc, fadd_comm a b, fadd_assoc]

theorem fmul_left_comm (a b c : F) : a *ᶠ (b *ᶠ c) = b *ᶠ (a *ᶠ c) := by
  rw [← fmul_assoc, fmul_comm a b, fmul_assoc]

theorem fneg_eq_of_add_eq_zero {a b : F} (h : a +ᶠ b = f0) : -ᶠa = b := by
  apply fadd_left_cancel (a := a)
  rw [fadd_right_neg, h]

theorem fneg_zero : (-ᶠ(f0 : F)) = f0 :=
  fneg_eq_of_add_eq_zero (fzero_add f0)

theorem fneg_neg (a : F) : -ᶠ(-ᶠa) = a :=
  fneg_eq_of_add_eq_zero (fadd_left_neg a)

theorem fneg_add (a b : F) : -ᶠ(a +ᶠ b) = (-ᶠa) +ᶠ (-ᶠb) := by
  apply fneg_eq_of_add_eq_zero
  calc (a +ᶠ b) +ᶠ ((-ᶠa) +ᶠ (-ᶠb))
      = (a +ᶠ (-ᶠa)) +ᶠ (b +ᶠ (-ᶠb)) := by
          rw [fadd_assoc, fadd_left_comm b (-ᶠa), ← fadd_assoc]
    _ = f0 +ᶠ f0 := by rw [fadd_right_neg, fadd_right_neg]
    _ = f0 := fzero_add f0

theorem fmul_zero (a : F) : a *ᶠ f0 = f0 := by
  have h : a *ᶠ f0 +ᶠ a *ᶠ f0 = a *ᶠ f0 +ᶠ f0 := by
    rw [← fleft_distrib, fzero_add, fadd_zero]
  exact fadd_left_cancel h

theorem fzero_mul (a : F) : f0 *ᶠ a = f0 := by rw [fmul_comm, fmul_zero]

theorem fmul_neg (a b : F) : a *ᶠ (-ᶠb) = -ᶠ(a *ᶠ b) := by
  symm
  apply fneg_eq_of_add_eq_zero
  rw [← fleft_distrib, fadd_right_neg, fmul_zero]

theorem fneg_mul (a b : F) : (-ᶠa) *ᶠ b = -ᶠ(a *ᶠ b) := by
  rw [fmul_comm, fmul_neg, fmul_comm]

theorem fneg_one_mul (a : F) : (-ᶠ(f1 : F)) *ᶠ a = -ᶠa := by
  rw [fneg_mul, fone_mul]

theorem fsub_self (a : F) : a -ᶠ a = f0 := fadd_right_neg a
theorem fsub_zero (a : F) : a -ᶠ f0 = a := by unfold fsub; rw [fneg_zero, fadd_zero]
theorem fzero_sub (a : F) : f0 -ᶠ a = -ᶠa := by unfold fsub; rw [fzero_add]
theorem fsub_add_cancel (a b : F) : (a -ᶠ b) +ᶠ b = a := by
  unfold fsub; rw [fadd_assoc, fadd_left_neg, fadd_zero]
theorem fadd_sub_cancel (a b : F) : (a +ᶠ b) -ᶠ b = a := by
  unfold fsub; rw [fadd_assoc, fadd_right_neg, fadd_zero]

theorem fsub_eq_zero {a b : F} : a -ᶠ b = f0 ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (· +ᶠ b) h
    rw [fsub_add_cancel, fzero_add] at h1
    exact h1
  · intro h; subst h; exact fsub_self a

theorem fmul_sub (a b c : F) : a *ᶠ (b -ᶠ c) = a *ᶠ b -ᶠ a *ᶠ c := by
  unfold fsub; rw [fleft_distrib, fmul_neg]

theorem fsub_mul (a b c : F) : (a -ᶠ b) *ᶠ c = a *ᶠ c -ᶠ b *ᶠ c := by
  unfold fsub; rw [fright_distrib, fneg_mul]

theorem fmul_eq_zero {a b : F} (h : a *ᶠ b = f0) : a = f0 ∨ b = f0 := by
  by_cases ha : a = f0
  · exact Or.inl ha
  · right
    have h1 := congrArg (finv a *ᶠ ·) h
    rw [← fmul_assoc, finv_mul_cancel ha, fone_mul, fmul_zero] at h1
    exact h1

theorem fmul_ne_zero {a b : F} (ha : a ≠ f0) (hb : b ≠ f0) : a *ᶠ b ≠ f0 := by
  intro h
  rcases fmul_eq_zero h with rfl | rfl
  · exact ha rfl
  · exact hb rfl

theorem fmul_left_cancel {a b c : F} (ha : a ≠ f0) (h : a *ᶠ b = a *ᶠ c) : b = c := by
  have h1 := congrArg (finv a *ᶠ ·) h
  rw [← fmul_assoc, ← fmul_assoc, finv_mul_cancel ha, fone_mul, fone_mul] at h1
  exact h1

theorem finv_ne_zero {a : F} (ha : a ≠ f0) : finv a ≠ f0 := by
  intro h0
  have h1 := fmul_inv_cancel ha
  rw [h0, fmul_zero] at h1
  exact fzero_ne_one h1

theorem fneg_ne_zero {a : F} (ha : a ≠ f0) : -ᶠa ≠ f0 := by
  intro h0
  have h1 := congrArg (-ᶠ·) h0
  rw [fneg_neg, fneg_zero] at h1
  exact ha h1

theorem fpow_zero (x : F) : x ^ᶠ 0 = f1 := rfl
theorem fpow_succ (x : F) (n : Nat) : x ^ᶠ (n + 1) = x *ᶠ (x ^ᶠ n) := rfl
theorem fpow_one (x : F) : x ^ᶠ 1 = x := fmul_one x

theorem fpow_add (x : F) (a b : Nat) : x ^ᶠ (a + b) = (x ^ᶠ a) *ᶠ (x ^ᶠ b) := by
  induction a with
  | zero => simp only [Nat.zero_add, fpow_zero, fone_mul]
  | succ a ih =>
    rw [Nat.succ_add, fpow_succ, fpow_succ, ih, fmul_assoc]

theorem fpow_mul (x : F) (a b : Nat) : x ^ᶠ (a * b) = (x ^ᶠ a) ^ᶠ b := by
  induction b with
  | zero => simp only [Nat.mul_zero, fpow_zero]
  | succ b ih =>
    rw [Nat.mul_succ, Nat.add_comm, fpow_add, fpow_succ, ih]

theorem fpow_one_base (n : Nat) : (f1 : F) ^ᶠ n = f1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fpow_succ, fone_mul, ih]

theorem fpow_zero_pos {n : Nat} (hn : 0 < n) : (f0 : F) ^ᶠ n = f0 := by
  cases n with
  | zero => omega
  | succ k => rw [fpow_succ, fzero_mul]

theorem fpow_ne_zero {x : F} (hx : x ≠ f0) (n : Nat) : x ^ᶠ n ≠ f0 := by
  induction n with
  | zero => exact fone_ne_zero
  | succ n ih => rw [fpow_succ]; exact fmul_ne_zero hx ih

/-! ## Section 2: `List` Permutation / Bijection Toolkit & Fermat's Little Theorem -/

def extractMem {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | x :: xs => if x = a then xs else x :: extractMem a xs

theorem extractMem_perm {α : Type} [DecidableEq α] {a : α} {xs : List α} (h : a ∈ xs) :
    xs.Perm (a :: extractMem a xs) := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    simp only [extractMem]
    by_cases hxa : x = a
    · subst hxa; simp only [↓reduceIte]; exact List.Perm.refl _
    · simp only [hxa, ↓reduceIte]
      have ha : a ∈ xs := by
        cases h with
        | head => exact absurd rfl hxa
        | tail _ h' => exact h'
      exact (List.Perm.cons x (ih ha)).trans (List.Perm.swap a x _)

theorem extractMem_mem_iff {α : Type} [DecidableEq α] {a b : α} {xs : List α} (hnd : xs.Nodup) :
    b ∈ extractMem a xs ↔ b ≠ a ∧ b ∈ xs := by
  induction xs with
  | nil => simp [extractMem]
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [extractMem]
    by_cases hxa : x = a
    · subst hxa
      simp only [↓reduceIte, List.mem_cons]
      constructor
      · intro hb
        exact ⟨fun h => by subst h; exact hnd.1 hb, Or.inr hb⟩
      · rintro ⟨hba, rfl | hb⟩
        · exact absurd rfl hba
        · exact hb
    · simp only [hxa, ↓reduceIte, List.mem_cons, ih hnd.2]
      constructor
      · rintro (rfl | ⟨hba, hb⟩)
        · exact ⟨hxa, Or.inl rfl⟩
        · exact ⟨hba, Or.inr hb⟩
      · rintro ⟨hba, rfl | hb⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hba, hb⟩

theorem extractMem_nodup {α : Type} [DecidableEq α] (a : α) {xs : List α} (hnd : xs.Nodup) :
    (extractMem a xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [extractMem]
    by_cases hxa : x = a
    · simp only [hxa, ↓reduceIte]; exact hnd.2
    · simp only [hxa, ↓reduceIte]
      rw [List.nodup_cons]
      refine ⟨?_, ih hnd.2⟩
      intro hx
      rw [extractMem_mem_iff hnd.2] at hx
      exact hnd.1 hx.2

theorem nodup_perm_of_mem_iff {α : Type} [DecidableEq α] {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) (hiff : ∀ a, a ∈ xs ↔ a ∈ ys) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact List.Perm.nil
    | cons b bs =>
      have : b ∈ ([] : List α) := (hiff b).mpr (List.mem_cons_self ..)
      cases this
  | cons a as ih =>
    rw [List.nodup_cons] at hx
    have ha_ys : a ∈ ys := (hiff a).mp (List.mem_cons_self ..)
    have hperm_ys : ys.Perm (a :: extractMem a ys) := extractMem_perm ha_ys
    have hsub : as.Perm (extractMem a ys) :=
      ih hx.2 (extractMem_nodup a hy) (fun b => by
        rw [extractMem_mem_iff hy, ← hiff b, List.mem_cons]
        constructor
        · intro hb
          exact ⟨fun hba => by subst hba; exact hx.1 hb, Or.inr hb⟩
        · rintro ⟨hba, rfl | hb⟩
          · exact absurd rfl hba
          · exact hb)
    exact (List.Perm.cons a hsub).trans hperm_ys.symm

theorem nodup_map_of_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y)
    {xs : List α} (hnd : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨b, hb, hfb⟩
    have := hinj b a hfb
    subst this
    exact hnd.1 hb

theorem fOrder_ge_two : 2 ≤ fOrder F := by
  have h0 : (f0 : F) ∈ FiniteField.elems := FiniteField.elems_mem f0
  have h1 : (f1 : F) ∈ FiniteField.elems := FiniteField.elems_mem f1
  have hperm := extractMem_perm h0
  have h1' : (f1 : F) ∈ extractMem (f0 : F) FiniteField.elems :=
    (extractMem_mem_iff FiniteField.elems_nodup).mpr ⟨fone_ne_zero, h1⟩
  have hpos : 0 < (extractMem (f0 : F) FiniteField.elems).length :=
    List.length_pos_of_mem h1'
  have hlen : fOrder F = 1 + (extractMem (f0 : F) FiniteField.elems).length := by
    unfold fOrder
    rw [hperm.length_eq, List.length_cons]
    omega
  omega

def prodF (xs : List F) : F := xs.foldr fmul f1

@[simp] theorem prodF_nil : prodF ([] : List F) = f1 := rfl
@[simp] theorem prodF_cons (a : F) (xs : List F) : prodF (a :: xs) = a *ᶠ prodF xs := rfl

theorem prodF_perm {xs ys : List F} (h : xs.Perm ys) : prodF xs = prodF ys := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [prodF_cons, ih]
  | swap a b xs => simp only [prodF_cons, fmul_left_comm]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem prodF_map_mul (x : F) (xs : List F) :
    prodF (xs.map (fun y => x *ᶠ y)) = (x ^ᶠ xs.length) *ᶠ prodF xs := by
  induction xs with
  | nil => simp only [List.map_nil, List.length_nil, fpow_zero, prodF_nil, fone_mul]
  | cons a xs ih =>
    simp only [List.map_cons, prodF_cons, List.length_cons, fpow_succ, ih]
    rw [fmul_assoc, fmul_left_comm a (x ^ᶠ xs.length), ← fmul_assoc, ← fmul_assoc]

theorem prodF_ne_zero {xs : List F} (h : ∀ y ∈ xs, y ≠ f0) : prodF xs ≠ f0 := by
  induction xs with
  | nil => exact fone_ne_zero
  | cons a xs ih =>
    rw [prodF_cons]
    exact fmul_ne_zero (h a (List.mem_cons_self ..)) (ih (fun y hy => h y (List.mem_cons_of_mem a hy)))

/-- **Fermat's Little Theorem** in any finite field `F`: `x^(q-1) = 1` for all `x ≠ 0`. -/
theorem fermat_pow_pred {x : F} (hx : x ≠ f0) : x ^ᶠ (fOrder F - 1) = f1 := by
  let nz : List F := extractMem f0 FiniteField.elems
  have hnd_nz : nz.Nodup := extractMem_nodup f0 FiniteField.elems_nodup
  have hmem_nz : ∀ y : F, y ∈ nz ↔ y ≠ f0 := fun y => by
    rw [extractMem_mem_iff FiniteField.elems_nodup]
    exact ⟨fun h => h.1, fun h => ⟨h, FiniteField.elems_mem y⟩⟩
  have hlen_nz : nz.length = fOrder F - 1 := by
    have hp := extractMem_perm (FiniteField.elems_mem (f0 : F))
    have hl : fOrder F = nz.length + 1 := by
      unfold fOrder; rw [hp.length_eq, List.length_cons]
    omega
  have hmap_nd : (nz.map (fun y => x *ᶠ y)).Nodup :=
    nodup_map_of_inj (fun y1 y2 h => fmul_left_cancel hx h) hnd_nz
  have hmap_perm : (nz.map (fun y => x *ᶠ y)).Perm nz := by
    apply nodup_perm_of_mem_iff hmap_nd hnd_nz
    intro z
    rw [List.mem_map, hmem_nz]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact fmul_ne_zero hx ((hmem_nz y).mp hy)
    · intro hz
      refine ⟨finv x *ᶠ z, (hmem_nz _).mpr (fmul_ne_zero (finv_ne_zero hx) hz), ?_⟩
      rw [← fmul_assoc, fmul_inv_cancel hx, fone_mul]
  have hprod : (x ^ᶠ nz.length) *ᶠ prodF nz = prodF nz := by
    rw [← prodF_map_mul x nz]
    exact prodF_perm hmap_perm
  have hpnz : prodF nz ≠ f0 := prodF_ne_zero (fun y hy => (hmem_nz y).mp hy)
  have hmul_eq : prodF nz *ᶠ (x ^ᶠ nz.length) = prodF nz *ᶠ f1 := by
    rw [fmul_comm, hprod, fmul_one]
  rw [← hlen_nz]
  exact fmul_left_cancel hpnz hmul_eq

/-- `x^q = x` for every element `x` of any finite field `F` of order `q`. -/
theorem fermat_pow_q (x : F) : x ^ᶠ (fOrder F) = x := by
  have hq := fOrder_ge_two (F := F)
  by_cases hx : x = f0
  · subst hx; exact fpow_zero_pos (by omega)
  · have hq1 : fOrder F = (fOrder F - 1) + 1 := by omega
    rw [hq1, fpow_add, fermat_pow_pred hx, fpow_one, fone_mul]

/-! ## Section 3: Univariate Polynomials over `F` and Root Counting -/

def eval1 (p : List F) (x : F) : F :=
  match p with
  | [] => f0
  | c :: cs => c +ᶠ x *ᶠ eval1 cs x

def quotLinear (r : F) : List F → List F
  | [] => []
  | [_] => []
  | _ :: d :: ds => eval1 (d :: ds) r :: quotLinear r (d :: ds)

theorem quotLinear_len (r : F) (p : List F) : (quotLinear r p).length = p.length - 1 := by
  match p with
  | [] => rfl
  | [_] => rfl
  | _ :: d :: ds =>
    simp only [quotLinear, List.length_cons]
    have ih := quotLinear_len r (d :: ds)
    simp only [List.length_cons] at ih ⊢
    omega

theorem eval1_sub_eq_mul_quotLinear (r : F) (p : List F) (x : F) :
    eval1 p x -ᶠ eval1 p r = (x -ᶠ r) *ᶠ eval1 (quotLinear r p) x := by
  match p with
  | [] =>
    simp only [eval1, quotLinear, fsub_self, fmul_zero]
  | [c] =>
    simp only [eval1, quotLinear, fmul_zero, fadd_zero, fsub_self]
  | c :: d :: ds =>
    have ih := eval1_sub_eq_mul_quotLinear r (d :: ds) x
    change (c +ᶠ x *ᶠ eval1 (d :: ds) x) -ᶠ (c +ᶠ r *ᶠ eval1 (d :: ds) r) =
      (x -ᶠ r) *ᶠ (eval1 (d :: ds) r +ᶠ x *ᶠ eval1 (quotLinear r (d :: ds)) x)
    have hdiff :
        (c +ᶠ x *ᶠ eval1 (d :: ds) x) -ᶠ (c +ᶠ r *ᶠ eval1 (d :: ds) r) =
        x *ᶠ eval1 (d :: ds) x -ᶠ r *ᶠ eval1 (d :: ds) r := by
      unfold fsub
      rw [fneg_add, fadd_assoc c, fadd_left_comm (x *ᶠ eval1 (d :: ds) x) (-ᶠc),
          ← fadd_assoc c (-ᶠc), fadd_right_neg, fzero_add]
    rw [hdiff]
    have hsplit :
        x *ᶠ eval1 (d :: ds) x -ᶠ r *ᶠ eval1 (d :: ds) r =
        (x -ᶠ r) *ᶠ eval1 (d :: ds) r +ᶠ x *ᶠ (eval1 (d :: ds) x -ᶠ eval1 (d :: ds) r) := by
      rw [fsub_mul, fmul_sub]
      let A := x *ᶠ eval1 (d :: ds) x
      let B := r *ᶠ eval1 (d :: ds) r
      let C := x *ᶠ eval1 (d :: ds) r
      show A -ᶠ B = (C -ᶠ B) +ᶠ (A -ᶠ C)
      unfold fsub
      calc A +ᶠ (-ᶠB)
          = (C +ᶠ (-ᶠC)) +ᶠ (A +ᶠ (-ᶠB)) := by rw [fadd_right_neg, fzero_add]
        _ = C +ᶠ ((-ᶠC) +ᶠ (A +ᶠ (-ᶠB))) := by rw [fadd_assoc]
        _ = C +ᶠ ((A +ᶠ (-ᶠC)) +ᶠ (-ᶠB)) := by rw [fadd_left_comm (-ᶠC) A, ← fadd_assoc A (-ᶠC)]
        _ = C +ᶠ ((-ᶠB) +ᶠ (A +ᶠ (-ᶠC))) := by rw [fadd_comm (A +ᶠ (-ᶠC)) (-ᶠB)]
        _ = (C +ᶠ (-ᶠB)) +ᶠ (A +ᶠ (-ᶠC)) := by rw [← fadd_assoc]
    rw [hsplit, ih, ← fmul_assoc, fmul_comm x (x -ᶠ r), fmul_assoc, ← fleft_distrib]

theorem all_zero_of_quotLinear_zero (r : F) (p : List F)
    (hroot : eval1 p r = f0) (hq : ∀ a ∈ quotLinear r p, a = f0) :
    ∀ a ∈ p, a = f0 := by
  match p with
  | [] => intro a ha; cases ha
  | [c] =>
    intro a ha
    simp only [List.mem_singleton] at ha
    subst ha
    simp only [eval1, fmul_zero, fadd_zero] at hroot
    exact hroot
  | c :: d :: ds =>
    simp only [quotLinear] at hq
    have htail_root : eval1 (d :: ds) r = f0 := hq _ (List.mem_cons_self ..)
    have htail_zero : ∀ a ∈ d :: ds, a = f0 :=
      all_zero_of_quotLinear_zero r (d :: ds) htail_root
        (fun a ha => hq a (List.mem_cons_of_mem _ ha))
    change c +ᶠ r *ᶠ eval1 (d :: ds) r = f0 at hroot
    rw [htail_root, fmul_zero, fadd_zero] at hroot
    intro a ha
    cases ha with
    | head => exact hroot
    | tail _ ha' => exact htail_zero a ha'

/-- **Univariate Root Counting:** any polynomial `p : List F` of length `≤ roots.length`
    vanishing on a duplicate-free list `roots` has all coefficients equal to `0`. -/
theorem univar_zero_of_vanish_list (roots : List F) (hnd : roots.Nodup) :
    ∀ (p : List F), p.length ≤ roots.length → (∀ r ∈ roots, eval1 p r = f0) →
    ∀ a ∈ p, a = f0 := by
  induction roots with
  | nil =>
    intro p hlen _
    cases p with
    | nil => intro a ha; cases ha
    | cons _ _ => simp at hlen
  | cons r rs ih =>
    rw [List.nodup_cons] at hnd
    intro p hlen hvan
    have hr : eval1 p r = f0 := hvan r (List.mem_cons_self ..)
    have hq_len : (quotLinear r p).length ≤ rs.length := by
      rw [quotLinear_len]; simp only [List.length_cons] at hlen; omega
    have hq_van : ∀ s ∈ rs, eval1 (quotLinear r p) s = f0 := by
      intro s hs
      have hsr : s -ᶠ r ≠ f0 := by
        intro h0
        have heq := fsub_eq_zero.mp h0
        subst heq
        exact hnd.1 hs
      have hfac := eval1_sub_eq_mul_quotLinear r p s
      rw [hvan s (List.mem_cons_of_mem r hs), hr, fsub_self] at hfac
      rcases fmul_eq_zero hfac.symm with h1 | h2
      · exact absurd h1 hsr
      · exact h2
    exact all_zero_of_quotLinear_zero r p hr (ih hnd.2 (quotLinear r p) hq_len hq_van)

/-- Any univariate polynomial of length `≤ q` vanishing on all of `F` has every coefficient `0`. -/
theorem univar_zero_of_vanish_all (p : List F) (hlen : p.length ≤ fOrder F)
    (hvan : ∀ x : F, eval1 p x = f0) : ∀ a ∈ p, a = f0 :=
  univar_zero_of_vanish_list FiniteField.elems FiniteField.elems_nodup p hlen
    (fun r _ => hvan r)

/-! ## Section 4: Bivariate Polynomials, Degree-Preserving Exponent Reduction & Uniqueness -/

abbrev Poly2 (F : Type) := List (F × Nat × Nat)

def eval2 (P : Poly2 F) (x y : F) : F :=
  P.foldr (fun m acc => m.1 *ᶠ (x ^ᶠ m.2.1) *ᶠ (y ^ᶠ m.2.2) +ᶠ acc) f0

@[simp] theorem eval2_nil (x y : F) : eval2 ([] : Poly2 F) x y = f0 := rfl
@[simp] theorem eval2_cons (m : F × Nat × Nat) (P : Poly2 F) (x y : F) :
    eval2 (m :: P) x y = m.1 *ᶠ (x ^ᶠ m.2.1) *ᶠ (y ^ᶠ m.2.2) +ᶠ eval2 P x y := rfl

theorem eval2_append (P Q : Poly2 F) (x y : F) :
    eval2 (P ++ Q) x y = eval2 P x y +ᶠ eval2 Q x y := by
  induction P with
  | nil => simp only [List.nil_append, eval2_nil, fzero_add]
  | cons m P ih => simp only [List.cons_append, eval2_cons, ih, fadd_assoc]

def negPoly2 (P : Poly2 F) : Poly2 F :=
  P.map (fun m => (-ᶠm.1, m.2.1, m.2.2))

theorem eval2_negPoly2 (P : Poly2 F) (x y : F) :
    eval2 (negPoly2 P) x y = -ᶠ(eval2 P x y) := by
  induction P with
  | nil => simp only [negPoly2, List.map_nil, eval2_nil, fneg_zero]
  | cons m P ih =>
    simp only [negPoly2, List.map_cons, eval2_cons, fneg_mul, fneg_add]
    have : P.map (fun m => (-ᶠm.1, m.2.1, m.2.2)) = negPoly2 P := rfl
    rw [this, ih]

def mulLinear (a b c : F) (P : Poly2 F) : Poly2 F :=
  P.flatMap (fun m =>
    [(m.1 *ᶠ a, m.2.1 + 1, m.2.2),
     (m.1 *ᶠ b, m.2.1, m.2.2 + 1),
     (m.1 *ᶠ c, m.2.1, m.2.2)])

theorem eval2_mulLinear (a b c : F) (P : Poly2 F) (x y : F) :
    eval2 (mulLinear a b c P) x y = (a *ᶠ x +ᶠ b *ᶠ y +ᶠ c) *ᶠ eval2 P x y := by
  induction P with
  | nil => simp only [mulLinear, List.flatMap_nil, eval2_nil, fmul_zero]
  | cons m P ih =>
    simp only [mulLinear, List.flatMap_cons, eval2_append, eval2_cons, eval2_nil, fadd_zero]
    have hrec : P.flatMap (fun m =>
        [(m.1 *ᶠ a, m.2.1 + 1, m.2.2),
         (m.1 *ᶠ b, m.2.1, m.2.2 + 1),
         (m.1 *ᶠ c, m.2.1, m.2.2)]) = mulLinear a b c P := rfl
    rw [hrec, ih, fleft_distrib]
    congr 1
    rw [fright_distrib, fright_distrib, fpow_succ, fpow_succ]
    have t1 : (m.1 *ᶠ a) *ᶠ (x *ᶠ (x ^ᶠ m.2.1)) *ᶠ (y ^ᶠ m.2.2) =
              a *ᶠ x *ᶠ (m.1 *ᶠ (x ^ᶠ m.2.1) *ᶠ (y ^ᶠ m.2.2)) := by
      calc (m.1 *ᶠ a) *ᶠ (x *ᶠ (x ^ᶠ m.2.1)) *ᶠ (y ^ᶠ m.2.2)
          = (m.1 *ᶠ ((a *ᶠ x) *ᶠ (x ^ᶠ m.2.1))) *ᶠ (y ^ᶠ m.2.2) := by
              rw [fmul_assoc m.1 a, ← fmul_assoc a x]
        _ = ((m.1 *ᶠ (a *ᶠ x)) *ᶠ (x ^ᶠ m.2.1)) *ᶠ (y ^ᶠ m.2.2) := by
              rw [← fmul_assoc m.1 (a *ᶠ x)]
        _ = ((a *ᶠ x) *ᶠ m.1 *ᶠ (x ^ᶠ m.2.1)) *ᶠ (y ^ᶠ m.2.2) := by
              rw [fmul_comm m.1 (a *ᶠ x)]
        _ = (a *ᶠ x) *ᶠ (m.1 *ᶠ (x ^ᶠ m.2.1) *ᶠ (y ^ᶠ m.2.2)) := by
              rw [fmul_assoc (a *ᶠ x) m.1, fmul_assoc (a *ᶠ x)]
    have t2 : (m.1 *ᶠ b) *ᶠ (x ^ᶠ m.2.1) *ᶠ (y *ᶠ (y ^ᶠ m.2.2)) =
              b *ᶠ y *ᶠ (m.1 *ᶠ (x ^ᶠ m.2.1) *ᶠ (y ^ᶠ m.2.2)) := by
      calc (m.1 *ᶠ b) *ᶠ (x ^ᶠ m.2.1) *ᶠ (y *ᶠ (y ^ᶠ m.2.2))
          = ((m.1 *ᶠ (b *ᶠ (x ^ᶠ m.2.1))) *ᶠ y) *ᶠ (y ^ᶠ m.2.2) := by
              rw [fmul_assoc m.1 b, ← fmul_assoc]
        _ = (m.1 *ᶠ ((b *ᶠ y) *ᶠ (x ^ᶠ m.2.1))) *ᶠ (y ^ᶠ m.2.2) := by
              rw [fmul_assoc m.1 (b *ᶠ (x ^ᶠ m.2.1)) y, fmul_assoc b (x ^ᶠ m.2.1) y,
                  fmul_comm (x ^ᶠ m.2.1) y, ← fmul_assoc b y]
        _ = ((b *ᶠ y) *ᶠ (m.1 *ᶠ (x ^ᶠ m.2.1))) *ᶠ (y ^ᶠ m.2.2) := by
              rw [fmul_left_comm m.1 (b *ᶠ y)]
        _ = (b *ᶠ y) *ᶠ (m.1 *ᶠ (x ^ᶠ m.2.1) *ᶠ (y ^ᶠ m.2.2)) := by
              rw [fmul_assoc (b *ᶠ y)]
    have t3 : (m.1 *ᶠ c) *ᶠ (x ^ᶠ m.2.1) *ᶠ (y ^ᶠ m.2.2) =
              c *ᶠ (m.1 *ᶠ (x ^ᶠ m.2.1) *ᶠ (y ^ᶠ m.2.2)) := by
      rw [← fmul_assoc, ← fmul_assoc, fmul_comm c m.1]
    rw [t1, t2, t3, ← fadd_assoc]

theorem mulLinear_deg {a b c : F} {P : Poly2 F} {d : Nat}
    (hdeg : ∀ m ∈ P, m.2.1 + m.2.2 ≤ d) :
    ∀ m ∈ mulLinear a b c P, m.2.1 + m.2.2 ≤ d + 1 := by
  intro m hm
  rw [mulLinear, List.mem_flatMap] at hm
  rcases hm with ⟨m0, hm0, hm1⟩
  have hd := hdeg m0 hm0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1
  rcases hm1 with rfl | rfl | rfl <;> dsimp only <;> omega

def redExp (q : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (k % (q - 1)) + 1

theorem redExp_lt {q : Nat} (hq : 2 ≤ q) (k : Nat) : redExp q k < q := by
  cases k with
  | zero => simp only [redExp]; omega
  | succ k =>
    simp only [redExp]
    have hmod := Nat.mod_lt k (by omega : 0 < q - 1)
    omega

theorem redExp_le (q k : Nat) : redExp q k ≤ k := by
  cases k with
  | zero => exact Nat.le_refl 0
  | succ k =>
    simp only [redExp]
    have hle := Nat.mod_le k (q - 1)
    omega

theorem fpow_redExp (x : F) (k : Nat) : x ^ᶠ (redExp (fOrder F) k) = x ^ᶠ k := by
  have hq := fOrder_ge_two (F := F)
  cases k with
  | zero => rfl
  | succ k =>
    simp only [redExp]
    by_cases hx : x = f0
    · subst hx
      rw [fpow_zero_pos (by omega), fpow_zero_pos (by omega)]
    · have hdiv : k = (fOrder F - 1) * (k / (fOrder F - 1)) + k % (fOrder F - 1) :=
        (Nat.div_add_mod k (fOrder F - 1)).symm
      calc x ^ᶠ (k % (fOrder F - 1) + 1)
          = x *ᶠ (x ^ᶠ (k % (fOrder F - 1))) := rfl
        _ = x *ᶠ (f1 *ᶠ (x ^ᶠ (k % (fOrder F - 1)))) := by rw [fone_mul]
        _ = x *ᶠ (((x ^ᶠ (fOrder F - 1)) ^ᶠ (k / (fOrder F - 1))) *ᶠ (x ^ᶠ (k % (fOrder F - 1)))) := by
            rw [fermat_pow_pred hx, fpow_one_base]
        _ = x *ᶠ (x ^ᶠ ((fOrder F - 1) * (k / (fOrder F - 1)) + k % (fOrder F - 1))) := by
            rw [← fpow_mul, ← fpow_add]
        _ = x *ᶠ (x ^ᶠ k) := by rw [← hdiv]
        _ = x ^ᶠ (k + 1) := rfl

def redPoly (q : Nat) (P : Poly2 F) : Poly2 F :=
  P.map (fun m => (m.1, redExp q m.2.1, redExp q m.2.2))

theorem eval2_redPoly (P : Poly2 F) (x y : F) :
    eval2 (redPoly (fOrder F) P) x y = eval2 P x y := by
  induction P with
  | nil => rfl
  | cons m P ih =>
    simp only [redPoly, List.map_cons, eval2_cons, fpow_redExp]
    have : P.map (fun m => (m.1, redExp (fOrder F) m.2.1, redExp (fOrder F) m.2.2)) = redPoly (fOrder F) P := rfl
    rw [this, ih]

def coeffAt (P : Poly2 F) (i j : Nat) : F :=
  P.foldr (fun m acc => if m.2.1 = i ∧ m.2.2 = j then m.1 +ᶠ acc else acc) f0

@[simp] theorem coeffAt_nil (i j : Nat) : coeffAt ([] : Poly2 F) i j = f0 := rfl

theorem coeffAt_cons (m : F × Nat × Nat) (P : Poly2 F) (i j : Nat) :
    coeffAt (m :: P) i j = if m.2.1 = i ∧ m.2.2 = j then m.1 +ᶠ coeffAt P i j else coeffAt P i j := rfl

theorem coeffAt_append (P Q : Poly2 F) (i j : Nat) :
    coeffAt (P ++ Q) i j = coeffAt P i j +ᶠ coeffAt Q i j := by
  induction P with
  | nil => simp only [List.nil_append, coeffAt_nil, fzero_add]
  | cons m P ih =>
    simp only [List.cons_append, coeffAt_cons, ih]
    by_cases h : m.2.1 = i ∧ m.2.2 = j
    · simp only [h.1, h.2, and_self, ↓reduceIte, fadd_assoc]
    · simp only [h, ↓reduceIte]

theorem coeffAt_negPoly2 (P : Poly2 F) (i j : Nat) :
    coeffAt (negPoly2 P) i j = -ᶠ(coeffAt P i j) := by
  induction P with
  | nil => simp only [negPoly2, List.map_nil, coeffAt_nil, fneg_zero]
  | cons m P ih =>
    simp only [negPoly2, List.map_cons, coeffAt_cons]
    have : P.map (fun m => (-ᶠm.1, m.2.1, m.2.2)) = negPoly2 P := rfl
    rw [this, ih]
    by_cases h : m.2.1 = i ∧ m.2.2 = j
    · simp only [h.1, h.2, and_self, ↓reduceIte, fneg_add]
    · simp only [h, ↓reduceIte]

theorem coeffAt_zero_of_absent {P : Poly2 F} {i j : Nat}
    (habs : ∀ m ∈ P, ¬(m.2.1 = i ∧ m.2.2 = j)) : coeffAt P i j = f0 := by
  induction P with
  | nil => rfl
  | cons m P ih =>
    simp only [coeffAt_cons]
    have hm := habs m (List.mem_cons_self ..)
    simp only [hm, ↓reduceIte]
    exact ih (fun m' hm' => habs m' (List.mem_cons_of_mem m hm'))

/-- Sum over `List.range n` in `F`. -/
def sumF (xs : List F) : F := xs.foldr fadd f0

@[simp] theorem sumF_nil : sumF ([] : List F) = f0 := rfl
@[simp] theorem sumF_cons (a : F) (xs : List F) : sumF (a :: xs) = a +ᶠ sumF xs := rfl

theorem sumF_append (xs ys : List F) : sumF (xs ++ ys) = sumF xs +ᶠ sumF ys := by
  induction xs with
  | nil => simp only [List.nil_append, sumF_nil, fzero_add]
  | cons a xs ih => simp only [List.cons_append, sumF_cons, ih, fadd_assoc]

theorem sumF_map_add {α : Type} (xs : List α) (f g : α → F) :
    sumF (xs.map (fun a => f a +ᶠ g a)) = sumF (xs.map f) +ᶠ sumF (xs.map g) := by
  induction xs with
  | nil => simp only [List.map_nil, sumF_nil, fzero_add]
  | cons a xs ih =>
    simp only [List.map_cons, sumF_cons, ih]
    rw [fadd_assoc, fadd_left_comm (g a), ← fadd_assoc, ← fadd_assoc]

theorem sumF_map_mul_left {α : Type} (xs : List α) (c : F) (f : α → F) :
    sumF (xs.map (fun a => c *ᶠ f a)) = c *ᶠ sumF (xs.map f) := by
  induction xs with
  | nil => simp only [List.map_nil, sumF_nil, fmul_zero]
  | cons a xs ih => simp only [List.map_cons, sumF_cons, ih, fleft_distrib]

theorem sumF_map_mul_right {α : Type} (xs : List α) (f : α → F) (c : F) :
    sumF (xs.map (fun a => f a *ᶠ c)) = sumF (xs.map f) *ᶠ c := by
  induction xs with
  | nil => simp only [List.map_nil, sumF_nil, fzero_mul]
  | cons a xs ih => simp only [List.map_cons, sumF_cons, ih, fright_distrib]

theorem sumF_map_zero {α : Type} (xs : List α) : sumF (xs.map (fun _ => (f0 : F))) = f0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons, sumF_cons, ih, fzero_add]

theorem eval1_eq_sumF_range (n : Nat) (f : Nat → F) (x : F) :
    eval1 ((List.range n).map f) x = sumF ((List.range n).map (fun i => f i *ᶠ (x ^ᶠ i))) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have hrange : List.range (n + 1) = 0 :: (List.range n).map Nat.succ := List.range_succ_eq_map
    rw [hrange, List.map_cons, List.map_cons, eval1, sumF_cons, fpow_zero, fmul_one]
    congr 1
    rw [List.map_map, List.map_map]
    have hcomp : (f ∘ Nat.succ) = (fun k => f (k + 1)) := rfl
    rw [hcomp, ih (fun k => f (k + 1)), ← sumF_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro k _
    change x *ᶠ (f (k + 1) *ᶠ (x ^ᶠ k)) = f (k + 1) *ᶠ (x ^ᶠ (k + 1))
    rw [fpow_succ, fmul_left_comm]

theorem sumF_range_ite (n k : Nat) (v : F) (hk : k < n) :
    sumF ((List.range n).map (fun i => if k = i then v else (f0 : F))) = v := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, sumF_append, sumF_cons, sumF_nil, fadd_zero]
    by_cases hkn : k = n
    · subst hkn
      have hzero : sumF ((List.range k).map (fun i => if k = i then v else (f0 : F))) = f0 := by
        have : (List.range k).map (fun i => if k = i then v else (f0 : F)) =
               (List.range k).map (fun _ => (f0 : F)) := by
          apply List.map_congr_left
          intro i hi
          have hlt := List.mem_range.mp hi
          have hne : k ≠ i := by omega
          simp only [hne, ↓reduceIte]
        rw [this, sumF_map_zero]
      rw [hzero, fzero_add]; simp only [↓reduceIte]
    · have hlt : k < n := by omega
      rw [ih hlt]; simp only [hkn, ↓reduceIte, fadd_zero]

theorem eval2_eq_double_sum (P : Poly2 F) (n : Nat)
    (hbnd : ∀ m ∈ P, m.2.1 < n ∧ m.2.2 < n) (x y : F) :
    eval2 P x y =
    sumF ((List.range n).map (fun i =>
      sumF ((List.range n).map (fun j => coeffAt P i j *ᶠ (x ^ᶠ i) *ᶠ (y ^ᶠ j))))) := by
  induction P with
  | nil =>
    simp only [eval2_nil, coeffAt_nil, fzero_mul]
    have h1 : (List.range n).map (fun _ => sumF ((List.range n).map (fun _ => (f0 : F)))) =
              (List.range n).map (fun _ => (f0 : F)) := by
      apply List.map_congr_left; intro i _; exact sumF_map_zero _
    rw [h1, sumF_map_zero]
  | cons m P ih =>
    have hm := hbnd m (List.mem_cons_self ..)
    have hP := ih (fun m' hm' => hbnd m' (List.mem_cons_of_mem m hm'))
    simp only [eval2_cons, hP]
    have hsplit_inner : ∀ i : Nat,
        sumF ((List.range n).map (fun j => coeffAt (m :: P) i j *ᶠ (x ^ᶠ i) *ᶠ (y ^ᶠ j))) =
        (if m.2.1 = i then m.1 *ᶠ (x ^ᶠ m.2.1) *ᶠ (y ^ᶠ m.2.2) else f0) +ᶠ
        sumF ((List.range n).map (fun j => coeffAt P i j *ᶠ (x ^ᶠ i) *ᶠ (y ^ᶠ j))) := by
      intro i
      have hterm :
          (List.range n).map (fun j => coeffAt (m :: P) i j *ᶠ (x ^ᶠ i) *ᶠ (y ^ᶠ j)) =
          (List.range n).map (fun j =>
            (if m.2.1 = i ∧ m.2.2 = j then m.1 *ᶠ (x ^ᶠ i) *ᶠ (y ^ᶠ j) else f0) +ᶠ
            (coeffAt P i j *ᶠ (x ^ᶠ i) *ᶠ (y ^ᶠ j))) := by
        apply List.map_congr_left
        intro j _
        rw [coeffAt_cons]
        by_cases hc : m.2.1 = i ∧ m.2.2 = j
        · simp only [hc.1, hc.2, and_self, ↓reduceIte, fright_distrib]
        · simp only [hc, ↓reduceIte, fzero_add]
      rw [hterm, sumF_map_add]
      congr 1
      by_cases hi : m.2.1 = i
      · subst hi
        have h2 : (List.range n).map (fun j => if m.2.1 = m.2.1 ∧ m.2.2 = j then m.1 *ᶠ (x ^ᶠ m.2.1) *ᶠ (y ^ᶠ j) else f0) =
                  (List.range n).map (fun j => if m.2.2 = j then m.1 *ᶠ (x ^ᶠ m.2.1) *ᶠ (y ^ᶠ m.2.2) else f0) := by
          apply List.map_congr_left
          intro j _
          by_cases hj : m.2.2 = j
          · subst hj; simp only [and_self, ↓reduceIte]
          · simp only [hj, and_false, ↓reduceIte]
        rw [h2, sumF_range_ite n m.2.2 _ hm.2]
        simp only [↓reduceIte]
      · simp only [hi, false_and, ↓reduceIte, sumF_map_zero]
    have hmap_eq :
        (List.range n).map (fun i => sumF ((List.range n).map (fun j => coeffAt (m :: P) i j *ᶠ (x ^ᶠ i) *ᶠ (y ^ᶠ j)))) =
        (List.range n).map (fun i =>
          (if m.2.1 = i then m.1 *ᶠ (x ^ᶠ m.2.1) *ᶠ (y ^ᶠ m.2.2) else f0) +ᶠ
          sumF ((List.range n).map (fun j => coeffAt P i j *ᶠ (x ^ᶠ i) *ᶠ (y ^ᶠ j)))) := by
      apply List.map_congr_left; intro i _; exact hsplit_inner i
    rw [hmap_eq, sumF_map_add, sumF_range_ite n m.2.1 _ hm.1]

theorem eval2_eq_horner (P : Poly2 F) (n : Nat)
    (hbnd : ∀ m ∈ P, m.2.1 < n ∧ m.2.2 < n) (x y : F) :
    eval2 P x y =
    eval1 ((List.range n).map (fun i => eval1 ((List.range n).map (fun j => coeffAt P i j)) y)) x := by
  rw [eval1_eq_sumF_range]
  have hrw :
      (List.range n).map (fun i => eval1 ((List.range n).map (fun j => coeffAt P i j)) y *ᶠ (x ^ᶠ i)) =
      (List.range n).map (fun i => sumF ((List.range n).map (fun j => coeffAt P i j *ᶠ (x ^ᶠ i) *ᶠ (y ^ᶠ j)))) := by
    apply List.map_congr_left
    intro i _
    rw [eval1_eq_sumF_range, ← sumF_map_mul_right]
    congr 1
    apply List.map_congr_left
    intro j _
    rw [fmul_assoc, fmul_comm (y ^ᶠ j) (x ^ᶠ i), ← fmul_assoc]
  rw [hrw]
  exact eval2_eq_double_sum P n hbnd x y

/-- **Bivariate Reduced Polynomial Uniqueness:** any bivariate polynomial `D` with
    `deg_X < q` and `deg_Y < q` vanishing on all of `F × F` has `coeffAt D i j = 0`
    for all `i < q, j < q`. -/
theorem bivar_coeff_zero_of_vanish_all (D : Poly2 F)
    (hbnd : ∀ m ∈ D, m.2.1 < fOrder F ∧ m.2.2 < fOrder F)
    (hvan : ∀ x y : F, eval2 D x y = f0) :
    ∀ i j : Nat, i < fOrder F → j < fOrder F → coeffAt D i j = f0 := by
  intro i j hi hj
  have hinner_van : ∀ y : F, eval1 ((List.range (fOrder F)).map (fun j' => coeffAt D i j')) y = f0 := by
    intro y
    let px : List F := (List.range (fOrder F)).map (fun i' => eval1 ((List.range (fOrder F)).map (fun j' => coeffAt D i' j')) y)
    have hlen : px.length ≤ fOrder F := by simp [px]
    have hpx_van : ∀ x : F, eval1 px x = f0 := fun x => by
      rw [← eval2_eq_horner D (fOrder F) hbnd x y]
      exact hvan x y
    have hall := univar_zero_of_vanish_all px hlen hpx_van
    apply hall
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  let py : List F := (List.range (fOrder F)).map (fun j' => coeffAt D i j')
  have hlen_y : py.length ≤ fOrder F := by simp [py]
  have hall_y := univar_zero_of_vanish_all py hlen_y hinner_van
  exact hall_y (coeffAt D i j) (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)

/-! ## Section 5: Brouwer–Schrijver (1978) Proof of Jamison–Brouwer–Schrijver (`|B| ≥ 2q - 1`) -/

def blockingPoly : List (F × F) → Poly2 F
  | [] => [(f1, 0, 0)]
  | (a, b) :: rest => mulLinear a b (-ᶠf1) (blockingPoly rest)

theorem blockingPoly_deg (pts : List (F × F)) :
    ∀ m ∈ blockingPoly pts, m.2.1 + m.2.2 ≤ pts.length := by
  induction pts with
  | nil =>
    intro m hm
    simp only [blockingPoly, List.mem_singleton] at hm
    subst hm; simp
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    exact mulLinear_deg ih

theorem eval2_blockingPoly_zero (pts : List (F × F)) :
    eval2 (blockingPoly pts) f0 f0 = (-ᶠ(f1 : F)) ^ᶠ pts.length := by
  induction pts with
  | nil => simp only [blockingPoly, eval2_cons, eval2_nil, fpow_zero, fmul_one, fadd_zero, List.length_nil]
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [blockingPoly, eval2_mulLinear, ih, List.length_cons, fpow_succ, fmul_zero, fzero_add]

theorem eval2_blockingPoly_vanish (pts : List (F × F)) (u v : F)
    (hmem : ∃ p ∈ pts, p.1 *ᶠ u +ᶠ p.2 *ᶠ v = f1) :
    eval2 (blockingPoly pts) u v = f0 := by
  induction pts with
  | nil => rcases hmem with ⟨_, hp, _⟩; cases hp
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [blockingPoly, eval2_mulLinear]
    rcases hmem with ⟨q, hq, hdot⟩
    cases hq with
    | head =>
      dsimp only at hdot
      rw [hdot, fadd_right_neg, fzero_mul]
    | tail _ hq' =>
      rw [ih ⟨q, hq', hdot⟩, fmul_zero]

def targetPoly (q : Nat) (c0 : F) : Poly2 F :=
  [(c0, 0, 0), (-ᶠc0, q - 1, 0), (-ᶠc0, 0, q - 1), (c0, q - 1, q - 1)]

theorem eval2_targetPoly_zero (c0 : F) :
    eval2 (targetPoly (fOrder F) c0) f0 f0 = c0 := by
  have hq := fOrder_ge_two (F := F)
  have hq1 : 0 < fOrder F - 1 := by omega
  simp only [targetPoly, eval2_cons, eval2_nil, fpow_zero, fpow_zero_pos hq1,
    fmul_one, fmul_zero, fadd_zero]

theorem eval2_targetPoly_nonzero (c0 u v : F) (huv : u ≠ f0 ∨ v ≠ f0) :
    eval2 (targetPoly (fOrder F) c0) u v = f0 := by
  simp only [targetPoly, eval2_cons, eval2_nil, fpow_zero, fmul_one, fadd_zero]
  rcases huv with hu | hv
  · rw [fermat_pow_pred hu, fmul_one, fmul_one]
    have h1 : c0 +ᶠ (-ᶠc0 +ᶠ (-ᶠc0 *ᶠ (v ^ᶠ (fOrder F - 1)) +ᶠ c0 *ᶠ (v ^ᶠ (fOrder F - 1)))) =
              (c0 +ᶠ (-ᶠc0)) +ᶠ ((-ᶠc0) *ᶠ (v ^ᶠ (fOrder F - 1)) +ᶠ c0 *ᶠ (v ^ᶠ (fOrder F - 1))) := by
      rw [fadd_assoc]
    rw [h1, fadd_right_neg, fzero_add, ← fright_distrib, fadd_left_neg, fzero_mul]
  · rw [fermat_pow_pred hv, fmul_one, fmul_one]
    have h1 : c0 +ᶠ ((-ᶠc0) *ᶠ (u ^ᶠ (fOrder F - 1)) +ᶠ (-ᶠc0 +ᶠ c0 *ᶠ (u ^ᶠ (fOrder F - 1)))) =
              (c0 +ᶠ (-ᶠc0)) +ᶠ ((-ᶠc0) *ᶠ (u ^ᶠ (fOrder F - 1)) +ᶠ c0 *ᶠ (u ^ᶠ (fOrder F - 1))) := by
      calc c0 +ᶠ ((-ᶠc0) *ᶠ (u ^ᶠ (fOrder F - 1)) +ᶠ (-ᶠc0 +ᶠ c0 *ᶠ (u ^ᶠ (fOrder F - 1))))
          = c0 +ᶠ (-ᶠc0 +ᶠ ((-ᶠc0) *ᶠ (u ^ᶠ (fOrder F - 1)) +ᶠ c0 *ᶠ (u ^ᶠ (fOrder F - 1)))) := by
              rw [fadd_left_comm ((-ᶠc0) *ᶠ (u ^ᶠ (fOrder F - 1))) (-ᶠc0)]
        _ = (c0 +ᶠ (-ᶠc0)) +ᶠ ((-ᶠc0) *ᶠ (u ^ᶠ (fOrder F - 1)) +ᶠ c0 *ᶠ (u ^ᶠ (fOrder F - 1))) := by
              rw [fadd_assoc]
    rw [h1, fadd_right_neg, fzero_add, ← fright_distrib, fadd_left_neg, fzero_mul]

theorem coeffAt_targetPoly_top (c0 : F) :
    coeffAt (targetPoly (fOrder F) c0) (fOrder F - 1) (fOrder F - 1) = c0 := by
  have hq := fOrder_ge_two (F := F)
  have hne : 0 ≠ fOrder F - 1 := by omega
  simp only [targetPoly, coeffAt_cons, coeffAt_nil, hne, false_and, and_false, and_self,
    ↓reduceIte, fadd_zero]

/-- Core algebraic step of Brouwer–Schrijver: any list `B'` of nonzero points hitting every
    affine line `u*x + v*y = 1` (`(u,v) ≠ (0,0)`) has `2 * (q - 1) ≤ B'.length`. -/
theorem brouwer_schrijver_nonzero (pts : List (F × F))
    (hhit : ∀ u v : F, (u ≠ f0 ∨ v ≠ f0) → ∃ p ∈ pts, p.1 *ᶠ u +ᶠ p.2 *ᶠ v = f1) :
    2 * (fOrder F - 1) ≤ pts.length := by
  have hq := fOrder_ge_two (F := F)
  by_cases hge : 2 * (fOrder F - 1) ≤ pts.length
  · exact hge
  · exfalso
    let q := fOrder F
    let c0 : F := (-ᶠ(f1 : F)) ^ᶠ pts.length
    let R : Poly2 F := redPoly q (blockingPoly pts)
    let T : Poly2 F := targetPoly q c0
    let D : Poly2 F := R ++ negPoly2 T
    have hR_bnd : ∀ m ∈ R, m.2.1 < q ∧ m.2.2 < q := by
      intro m hm
      dsimp only [R, redPoly] at hm
      rw [List.mem_map] at hm
      rcases hm with ⟨m0, _, rfl⟩
      exact ⟨redExp_lt hq m0.2.1, redExp_lt hq m0.2.2⟩
    have hT_bnd : ∀ m ∈ T, m.2.1 < q ∧ m.2.2 < q := by
      intro m hm
      simp only [T, targetPoly, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> dsimp only <;> omega
    have hD_bnd : ∀ m ∈ D, m.2.1 < q ∧ m.2.2 < q := by
      intro m hm
      rw [List.mem_append] at hm
      rcases hm with hmR | hmT
      · exact hR_bnd m hmR
      · rw [negPoly2, List.mem_map] at hmT
        rcases hmT with ⟨m0, hm0, rfl⟩
        exact hT_bnd m0 hm0
    have hD_van : ∀ u v : F, eval2 D u v = f0 := by
      intro u v
      simp only [D, eval2_append, eval2_negPoly2]
      have hR_eq : eval2 R u v = eval2 (blockingPoly pts) u v := eval2_redPoly (blockingPoly pts) u v
      rw [hR_eq]
      by_cases huv : u = f0 ∧ v = f0
      · rcases huv with ⟨rfl, rfl⟩
        rw [eval2_blockingPoly_zero, eval2_targetPoly_zero]
        exact fadd_right_neg c0
      · have hne : u ≠ f0 ∨ v ≠ f0 := by
          by_cases hu : u = f0
          · right; intro hv; exact huv ⟨hu, hv⟩
          · exact Or.inl hu
        rw [eval2_blockingPoly_vanish pts u v (hhit u v hne),
            eval2_targetPoly_nonzero c0 u v hne, fneg_zero, fzero_add]
    have hcoeff0 : coeffAt D (q - 1) (q - 1) = f0 :=
      bivar_coeff_zero_of_vanish_all D hD_bnd hD_van (q - 1) (q - 1) (by omega) (by omega)
    have hR_top : coeffAt R (q - 1) (q - 1) = f0 := by
      apply coeffAt_zero_of_absent
      intro m hm
      dsimp only [R, redPoly] at hm
      rw [List.mem_map] at hm
      rcases hm with ⟨m0, hm0, rfl⟩
      have hd := blockingPoly_deg pts m0 hm0
      have h1 := redExp_le q m0.2.1
      have h2 := redExp_le q m0.2.2
      dsimp only
      omega
    rw [coeffAt_append, coeffAt_negPoly2, hR_top, coeffAt_targetPoly_top, fzero_add] at hcoeff0
    have hc0_ne : c0 ≠ f0 := fpow_ne_zero (fneg_ne_zero fone_ne_zero) pts.length
    exact fneg_ne_zero hc0_ne hcoeff0

/-- All `q^2` points of the affine plane `F × F`. -/
def pts2 (F : Type) [FiniteField F] : List (F × F) :=
  FiniteField.elems.flatMap (fun x => FiniteField.elems.map (fun y => (x, y)))

theorem pts2_mem (p : F × F) : p ∈ pts2 F := by
  rcases p with ⟨x, y⟩
  rw [pts2, List.mem_flatMap]
  exact ⟨x, FiniteField.elems_mem x, List.mem_map.mpr ⟨y, FiniteField.elems_mem y, rfl⟩⟩

theorem nodup_flatMap_pair {α β : Type} {xs : List α} {ys : List β}
    (hx : xs.Nodup) (hy : ys.Nodup) :
    (xs.flatMap (fun x => ys.map (fun y => (x, y)))).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    rw [List.nodup_cons] at hx
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨nodup_map_of_inj (fun y1 y2 h => by cases h; rfl) hy, ih hx.2, ?_⟩
    intro p hp1 p' hp2 heq
    subst heq
    rw [List.mem_map] at hp1
    rw [List.mem_flatMap] at hp2
    rcases hp1 with ⟨y1, _, rfl⟩
    rcases hp2 with ⟨x2, hx2, hy2⟩
    rw [List.mem_map] at hy2
    rcases hy2 with ⟨y2, _, hpair⟩
    cases hpair
    exact hx.1 hx2

theorem pts2_nodup : (pts2 F).Nodup :=
  nodup_flatMap_pair FiniteField.elems_nodup FiniteField.elems_nodup

theorem length_flatMap_const {α β : Type} (xs : List α) (f : α → List β) (k : Nat)
    (hk : ∀ x ∈ xs, (f x).length = k) :
    (xs.flatMap f).length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons,
        hk a (List.mem_cons_self ..), ih (fun x hx => hk x (List.mem_cons_of_mem a hx)),
        Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem pts2_len : (pts2 F).length = fOrder F * fOrder F := by
  unfold pts2 fOrder
  exact length_flatMap_const _ _ _ (fun _ _ => List.length_map ..)

/-- Cardinality of a boolean subset `B : F × F → Bool`. -/
def countBool2 (F : Type) [FiniteField F] (B : F × F → Bool) : Nat :=
  ((pts2 F).filter B).length

/-- Predicate: `B ⊆ F × F` blocks every affine line in `AG(2, F)`. -/
def IsLineBlocker2 (F : Type) [FiniteField F] (B : F × F → Bool) : Prop :=
  ∀ p v : F × F, v ≠ (f0, f0) → ∃ t : F, B (p.1 +ᶠ t *ᶠ v.1, p.2 +ᶠ t *ᶠ v.2) = true

theorem countBool2_translate (B : F × F → Bool) (p0 : F × F) :
    countBool2 F (fun p => B (p0.1 +ᶠ p.1, p0.2 +ᶠ p.2)) = countBool2 F B := by
  let f : F × F → F × F := fun p => (p0.1 +ᶠ p.1, p0.2 +ᶠ p.2)
  have hfinj : ∀ x y, f x = f y → x = y := by
    rintro ⟨x1, x2⟩ ⟨y1, y2⟩ h
    simp only [f, Prod.mk.injEq] at h
    exact Prod.ext (fadd_left_cancel h.1) (fadd_left_cancel h.2)
  have hnd1 : (((pts2 F).filter (fun p => B (f p))).map f).Nodup :=
    nodup_map_of_inj hfinj (pts2_nodup.filter _)
  have hnd2 : ((pts2 F).filter B).Nodup := pts2_nodup.filter _
  have hperm : (((pts2 F).filter (fun p => B (f p))).map f).Perm ((pts2 F).filter B) := by
    apply nodup_perm_of_mem_iff hnd1 hnd2
    intro z
    rw [List.mem_map, List.mem_filter]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [List.mem_filter] at hw
      exact ⟨pts2_mem _, hw.2⟩
    · rintro ⟨_, hBz⟩
      let w : F × F := (z.1 -ᶠ p0.1, z.2 -ᶠ p0.2)
      have hfw : f w = z := by
        rcases z with ⟨z1, z2⟩
        simp only [f, w, Prod.mk.injEq]
        exact ⟨by rw [fadd_comm, fsub_add_cancel], by rw [fadd_comm, fsub_add_cancel]⟩
      refine ⟨w, ?_, hfw⟩
      rw [List.mem_filter]
      exact ⟨pts2_mem w, by rw [hfw]; exact hBz⟩
  unfold countBool2
  rw [← hperm.length_eq, List.length_map]

/-- **Theorem (Jamison 1977; Brouwer–Schrijver 1978):**
    Every affine line-blocking set `B ⊆ F × F` over any finite field `F` of order `q`
    has cardinality at least `2q - 1`. -/
theorem jbs_2d_blocking (B : F × F → Bool) (hblock : IsLineBlocker2 F B) :
    2 * fOrder F - 1 ≤ countBool2 F B := by
  have hq := fOrder_ge_two (F := F)
  -- Pick a point `p0 ∈ B` using the line `(0, 0) + t * (1, 0)`
  have hdir10 : ((f1 : F), (f0 : F)) ≠ (f0, f0) := by
    intro h; injection h with h1 _; exact fone_ne_zero h1
  obtain ⟨t0, ht0⟩ := hblock (f0, f0) (f1, f0) hdir10
  let p0 : F × F := (f0 +ᶠ t0 *ᶠ f1, f0 +ᶠ t0 *ᶠ f0)
  let B0 : F × F → Bool := fun p => B (p0.1 +ᶠ p.1, p0.2 +ᶠ p.2)
  have hB0_zero : B0 (f0, f0) = true := by
    dsimp only [B0]; rw [fadd_zero, fadd_zero]; exact ht0
  have hB0_block : IsLineBlocker2 F B0 := by
    intro p v hv
    obtain ⟨t, ht⟩ := hblock (p0.1 +ᶠ p.1, p0.2 +ᶠ p.2) v hv
    refine ⟨t, ?_⟩
    dsimp only [B0]
    rw [← fadd_assoc, ← fadd_assoc]
    exact ht
  let allB0 : List (F × F) := (pts2 F).filter B0
  let pts : List (F × F) := extractMem (f0, f0) allB0
  have h0_mem : (f0, f0) ∈ allB0 := List.mem_filter.mpr ⟨pts2_mem _, hB0_zero⟩
  have hperm := extractMem_perm h0_mem
  have hlen : allB0.length = pts.length + 1 := by
    rw [hperm.length_eq, List.length_cons]
  have hhit : ∀ u v : F, (u ≠ f0 ∨ v ≠ f0) → ∃ p ∈ pts, p.1 *ᶠ u +ᶠ p.2 *ᶠ v = f1 := by
    intro u v huv
    have hex : ∃ p : F × F, B0 p = true ∧ p.1 *ᶠ u +ᶠ p.2 *ᶠ v = f1 := by
      by_cases hu : u = f0
      · have hv : v ≠ f0 := huv.resolve_left (fun h => h hu)
        have hdir : ((f1 : F), (f0 : F)) ≠ (f0, f0) := hdir10
        obtain ⟨t, ht⟩ := hB0_block (f0, finv v) (f1, f0) hdir
        refine ⟨(f0 +ᶠ t *ᶠ f1, finv v +ᶠ t *ᶠ f0), ht, ?_⟩
        rw [hu, fmul_zero, fzero_add, fmul_zero, fadd_zero, finv_mul_cancel hv]
      · have hdir : (-ᶠ(finv u *ᶠ v), (f1 : F)) ≠ (f0, f0) := by
          intro h; injection h with _ h2; exact fone_ne_zero h2
        obtain ⟨t, ht⟩ := hB0_block (finv u, f0) (-ᶠ(finv u *ᶠ v), f1) hdir
        refine ⟨(finv u +ᶠ t *ᶠ (-ᶠ(finv u *ᶠ v)), f0 +ᶠ t *ᶠ f1), ht, ?_⟩
        rw [fzero_add, fmul_one, fright_distrib, finv_mul_cancel hu,
            fmul_neg, fneg_mul, fmul_assoc t, fmul_assoc (finv u), fmul_comm v u,
            ← fmul_assoc (finv u), finv_mul_cancel hu, fone_mul,
            fadd_assoc, fadd_left_neg, fadd_zero]
    rcases hex with ⟨p, hBp, hdot⟩
    have hp_ne : p ≠ (f0, f0) := by
      intro h0
      rw [h0] at hdot
      simp only [fzero_mul, fzero_add] at hdot
      exact fzero_ne_one hdot
    have hp_all : p ∈ allB0 := List.mem_filter.mpr ⟨pts2_mem p, hBp⟩
    have hp_pts : p ∈ pts :=
      (extractMem_mem_iff (pts2_nodup.filter B0)).mpr ⟨hp_ne, hp_all⟩
    exact ⟨p, hp_pts, hdot⟩
  have hbs := brouwer_schrijver_nonzero pts hhit
  have hcnt : countBool2 F B = allB0.length := (countBool2_translate B p0).symm
  omega

end FieldAlgebra

/-! ## Section 6: Concrete Non-Vacuity Instantiation of `FiniteField (Fin p)` for Prime `p` -/

def modInvAux (p a : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if (a * k) % p = 1 then k else modInvAux p a k

theorem modInvAux_spec (p a : Nat) (n : Nat) (h : ∃ b < n, (a * b) % p = 1) :
    modInvAux p a n < n ∧ (a * modInvAux p a n) % p = 1 := by
  induction n with
  | zero => rcases h with ⟨b, hb, _⟩; omega
  | succ k ih =>
    simp only [modInvAux]
    by_cases hk : (a * k) % p = 1
    · simp only [hk, ↓reduceIte]; exact ⟨by omega, trivial⟩
    · simp only [hk, ↓reduceIte]
      have h' : ∃ b < k, (a * b) % p = 1 := by
        rcases h with ⟨b, hb, hbmod⟩
        by_cases hbk : b = k
        · subst hbk; exact absurd hbmod hk
        · exact ⟨b, by omega, hbmod⟩
      obtain ⟨h1, h2⟩ := ih h'
      exact ⟨by omega, h2⟩

/-- Construct a concrete `FiniteField (Fin p)` for any `p ≥ 2` where every nonzero residue
    has a multiplicative inverse modulo `p` (verified by `decide` for any concrete prime `p`). -/
@[instance_reducible]
def mkPrimeField (p : Nat) (hp2 : 2 ≤ p)
    (hinv : (List.range (p - 1)).all (fun i =>
      (List.range p).any (fun b => ((i + 1) * b) % p == 1)) = true) :
    FiniteField (Fin p) where
  zero := ⟨0, by omega⟩
  one := ⟨1, by omega⟩
  add a b := ⟨(a.val + b.val) % p, Nat.mod_lt _ (by omega)⟩
  neg a := ⟨(p - a.val) % p, Nat.mod_lt _ (by omega)⟩
  mul a b := ⟨(a.val * b.val) % p, Nat.mod_lt _ (by omega)⟩
  inv a := ⟨modInvAux p a.val p,
    by
      by_cases ha : a.val = 0
      · have hle : ∀ n, modInvAux p a.val n ≤ n := by
          intro n; induction n with
          | zero => simp [modInvAux]
          | succ k ih =>
            simp only [modInvAux]; split <;> omega
        have : modInvAux p 0 p = 0 := by
          clear hinv hle
          have h0 : ∀ n, modInvAux p 0 n = 0 := by
            intro n; induction n with
            | zero => rfl
            | succ k ih => simp [modInvAux, ih]
          exact h0 p
        rw [ha, this]; omega
      · have hmem : a.val - 1 ∈ List.range (p - 1) := List.mem_range.mpr (by omega)
        have hall := List.all_eq_true.mp hinv (a.val - 1) hmem
        obtain ⟨b, hbmem, hbeq⟩ := List.any_eq_true.mp hall
        have hblt : b < p := List.mem_range.mp hbmem
        have hb1 : (a.val * b) % p = 1 := by
          have hsub : a.val - 1 + 1 = a.val := by omega
          simp only [beq_iff_eq, hsub] at hbeq
          exact hbeq
        exact (modInvAux_spec p a.val p ⟨b, hblt, hb1⟩).1⟩
  decEq := inferInstance
  add_assoc a b c := by
    apply Fin.ext; dsimp only
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  add_comm a b := by
    apply Fin.ext; dsimp only; rw [Nat.add_comm]
  zero_add a := by
    apply Fin.ext; dsimp only; rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  add_left_neg a := by
    apply Fin.ext; dsimp only
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt a.isLt), Nat.mod_self]
  mul_assoc a b c := by
    apply Fin.ext; dsimp only
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]
  mul_comm a b := by
    apply Fin.ext; dsimp only; rw [Nat.mul_comm]
  one_mul a := by
    apply Fin.ext; dsimp only; rw [Nat.one_mul, Nat.mod_eq_of_lt a.isLt]
  left_distrib a b c := by
    apply Fin.ext; dsimp only
    rw [Nat.mul_mod_mod, Nat.mul_add, Nat.mod_add_mod, Nat.add_mod_mod]
  zero_ne_one := by intro h; injection h with h0; omega
  mul_inv_cancel a ha := by
    apply Fin.ext; dsimp only
    have ha0 : a.val ≠ 0 := by intro h0; exact ha (Fin.ext h0)
    have hmem : a.val - 1 ∈ List.range (p - 1) := List.mem_range.mpr (by omega)
    have hall := List.all_eq_true.mp hinv (a.val - 1) hmem
    obtain ⟨b, hbmem, hbeq⟩ := List.any_eq_true.mp hall
    have hblt : b < p := List.mem_range.mp hbmem
    have hb1 : (a.val * b) % p = 1 := by
      have hsub : a.val - 1 + 1 = a.val := by omega
      simp only [beq_iff_eq, hsub] at hbeq
      exact hbeq
    exact (modInvAux_spec p a.val p ⟨b, hblt, hb1⟩).2
  elems := List.finRange p
  elems_nodup := List.nodup_finRange p
  elems_mem := List.mem_finRange

theorem fOrder_mkPrimeField (p : Nat) (hp2 : 2 ≤ p) (hinv) :
    @fOrder (Fin p) (mkPrimeField p hp2 hinv) = p :=
  List.length_finRange

/-- Concrete prime-field instances confirming non-vacuity of `FiniteField`. -/
@[instance_reducible] def ff5  : FiniteField (Fin 5)  := mkPrimeField 5  (by decide) (by decide)
@[instance_reducible] def ff7  : FiniteField (Fin 7)  := mkPrimeField 7  (by decide) (by decide)
@[instance_reducible] def ff11 : FiniteField (Fin 11) := mkPrimeField 11 (by decide) (by decide)
@[instance_reducible] def ff13 : FiniteField (Fin 13) := mkPrimeField 13 (by decide) (by decide)
@[instance_reducible] def ff17 : FiniteField (Fin 17) := mkPrimeField 17 (by decide) (by decide)
@[instance_reducible] def ff19 : FiniteField (Fin 19) := mkPrimeField 19 (by decide) (by decide)
@[instance_reducible] def ff23 : FiniteField (Fin 23) := mkPrimeField 23 (by decide) (by decide)

end AG3Q
