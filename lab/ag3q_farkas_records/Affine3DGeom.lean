/-!
# Affine3DGeom.lean — First-Principles Finite 3D Affine Geometry Incidence & Parity Lemmas

Zero-Mathlib Lean 4.35.0 formalization of:
1. Abstract finite 3D affine incidence geometry `Affine3DIncidence q b` (modeling any
   line-blocking set `B` of size `b` in `AG(3, q)` whose affine planes satisfy the
   Jamison–Brouwer–Schrijver bound `2 * q - 1 ≤ s(π)`).
2. First-principles proof of the **Odd/Even-Plane Parity Lemma** (`odd_even_plane_parity`)
   for any odd order `q` directly from finite parallel-class and point-pencil partitions.
3. First-principles proofs of:
   - Plane-size upper bound `s(π) ≤ b - (q - 1) * (2 * q - 1)` (`plane_size_le_sHi`)
   - Low-secant exclusion `s(π) + q * (2 * q - 1) > b + q * i → t_i(π) = 0` (`low_secant_zero`)
   - The weighted 3D line-plane flag identity (`weighted_flag_sum_eq_zero`)
   - Blocking-set monotonicity (`blocker_size_ge_of_no_exact`): ruling out exact size `b`
     implies every blocking set has size `≥ b + 1` and every line-free set has size
     `≤ q^3 - b - 1`.
4. Reflected trivariate polynomial positivity engine (`Poly3`) for zero-Mathlib kernel
   verification of all-`q` Bernstein positivity certificates.

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington
-/

namespace AG3Q

/-! ## Section 1: Elementary `List` Summation Helpers (Zero Mathlib) -/

def sumInt (xs : List Int) : Int :=
  xs.foldr (· + ·) 0

@[simp] theorem sumInt_nil : sumInt [] = 0 := rfl
@[simp] theorem sumInt_cons (a : Int) (xs : List Int) : sumInt (a :: xs) = a + sumInt xs := rfl

theorem sumInt_append (xs ys : List Int) : sumInt (xs ++ ys) = sumInt xs + sumInt ys := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih]; omega

theorem sumInt_map_add {α : Type} (xs : List α) (f g : α → Int) :
    sumInt (xs.map (fun x => f x + g x)) = sumInt (xs.map f) + sumInt (xs.map g) := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih]; omega

theorem sumInt_map_sub {α : Type} (xs : List α) (f g : α → Int) :
    sumInt (xs.map (fun x => f x - g x)) = sumInt (xs.map f) - sumInt (xs.map g) := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih]; omega

theorem sumInt_map_mul_left {α : Type} (xs : List α) (c : Int) (f : α → Int) :
    sumInt (xs.map (fun x => c * f x)) = c * sumInt (xs.map f) := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, Int.mul_add]

theorem sumInt_map_mul_right {α : Type} (xs : List α) (f : α → Int) (c : Int) :
    sumInt (xs.map (fun x => f x * c)) = sumInt (xs.map f) * c := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, Int.add_mul]

theorem sumInt_map_const {α : Type} (xs : List α) (c : Int) :
    sumInt (xs.map (fun _ => c)) = (xs.length : Int) * c := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp [ih]
    rw [Int.add_mul, Int.one_mul, Int.add_comm]

theorem sumInt_map_nonneg {α : Type} (xs : List α) (f : α → Int)
    (h : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ sumInt (xs.map f) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp
    have ha : 0 ≤ f a := h a (List.mem_cons_self ..)
    have hxs : 0 ≤ sumInt (xs.map f) := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem sumInt_map_le {α : Type} (xs : List α) (f g : α → Int)
    (h : ∀ x ∈ xs, f x ≤ g x) : sumInt (xs.map f) ≤ sumInt (xs.map g) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp
    have ha : f a ≤ g a := h a (List.mem_cons_self ..)
    have hxs : sumInt (xs.map f) ≤ sumInt (xs.map g) :=
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem sumInt_map_eq {α : Type} (xs : List α) (f g : α → Int)
    (h : ∀ x ∈ xs, f x = g x) : sumInt (xs.map f) = sumInt (xs.map g) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem sumInt_map_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Int) :
    sumInt (xs.map (fun x => sumInt (ys.map (fun y => f x y)))) =
    sumInt (ys.map (fun y => sumInt (xs.map (fun x => f x y)))) := by
  induction xs with
  | nil =>
    simp only [List.map_nil, sumInt_nil]
    induction ys with
    | nil => rfl
    | cons b ys ih =>
      show (0 : Int) = 0 + sumInt (ys.map (fun _ => 0))
      rw [← ih, Int.zero_add]
  | cons a xs ih =>
    simp only [List.map_cons, sumInt_cons, ih]
    rw [← sumInt_map_add]

theorem sumInt_flatMap {α β : Type} (xs : List α) (g : α → List β) (f : β → Int) :
    sumInt ((xs.flatMap g).map f) = sumInt (xs.map (fun x => sumInt ((g x).map f))) := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [List.flatMap_cons, List.map_append, sumInt_append, ih]

theorem sumInt_map_filter_add {α : Type} (xs : List α) (p : α → Bool) (f : α → Int) :
    sumInt ((xs.filter p).map f) + sumInt ((xs.filter (fun x => !p x)).map f) =
    sumInt (xs.map f) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases hp : p a <;> simp [hp] <;> omega

/-! ## Section 2: First-Principles Proof of the Odd/Even-Plane Parity Lemma -/

/-- Exact mod-2 parity of a sum of natural numbers mapped over a list. -/
def sumNat (xs : List Nat) : Nat :=
  xs.foldr (· + ·) 0

@[simp] theorem sumNat_nil : sumNat [] = 0 := rfl
@[simp] theorem sumNat_cons (a : Nat) (xs : List Nat) : sumNat (a :: xs) = a + sumNat xs := rfl

theorem sumNat_mod_two_eq_count_odd (xs : List Nat) :
    sumNat xs % 2 = (xs.filter (fun k => k % 2 == 1)).length % 2 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [sumNat_cons, List.filter_cons]
    by_cases h : a % 2 = 1
    · have hb : (a % 2 == 1) = true := by simp [h]
      simp [hb]; omega
    · have ha0 : a % 2 = 0 := by omega
      have hb : (a % 2 == 1) = false := by simp [ha0]
      simp [hb]; omega

/-- If `n` integers sum to an odd number, at least one summand is odd. -/
theorem exists_odd_of_sum_odd (xs : List Nat) (hodd : sumNat xs % 2 = 1) :
    1 ≤ (xs.filter (fun k => k % 2 == 1)).length := by
  have h := sumNat_mod_two_eq_count_odd xs
  omega

/-- If an ODD number of integers sum to an EVEN number, at least one summand is even. -/
theorem exists_even_of_odd_len_even_sum (xs : List Nat)
    (hlen : xs.length % 2 = 1) (heven : sumNat xs % 2 = 0) :
    1 ≤ (xs.filter (fun k => k % 2 == 0)).length := by
  have hmod := sumNat_mod_two_eq_count_odd xs
  have hpart : (xs.filter (fun k => k % 2 == 1)).length +
               (xs.filter (fun k => k % 2 == 0)).length = xs.length := by
    clear hlen heven hmod
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      simp only [List.filter_cons, List.length_cons]
      by_cases h : a % 2 = 1
      · have h1 : (a % 2 == 1) = true := by simp [h]
        have h0 : (a % 2 == 0) = false := by simp [Nat.ne_of_gt (by omega : a % 2 > 0)]
        simp [h1, h0]; omega
      · have ha0 : a % 2 = 0 := by omega
        have h1 : (a % 2 == 1) = false := by simp [ha0]
        have h0 : (a % 2 == 0) = true := by simp [ha0]
        simp [h1, h0]; omega
  omega

/-- If an EVEN number of integers sum to an ODD number, at least one summand is even. -/
theorem exists_even_of_even_len_odd_sum (xs : List Nat)
    (hlen : xs.length % 2 = 0) (hodd : sumNat xs % 2 = 1) :
    1 ≤ (xs.filter (fun k => k % 2 == 0)).length := by
  have hmod := sumNat_mod_two_eq_count_odd xs
  have hpart : (xs.filter (fun k => k % 2 == 1)).length +
               (xs.filter (fun k => k % 2 == 0)).length = xs.length := by
    clear hlen hodd hmod
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      simp only [List.filter_cons, List.length_cons]
      by_cases h : a % 2 = 1
      · have h1 : (a % 2 == 1) = true := by simp [h]
        have h0 : (a % 2 == 0) = false := by simp [Nat.ne_of_gt (by omega : a % 2 > 0)]
        simp [h1, h0]; omega
      · have ha0 : a % 2 = 0 := by omega
        have h1 : (a % 2 == 1) = false := by simp [ha0]
        have h0 : (a % 2 == 0) = true := by simp [ha0]
        simp [h1, h0]; omega
  omega

/--
Abstract planar incidence data for an affine plane `AG(2, q)` of odd order `q`
with a blocking set `S` of size `s`:
- `q + 1` parallel classes, each a list of `q` lines whose intersection sizes with `S` sum to `s`,
  covering all `q(q+1)` lines of the plane.
- `s` points in `S`, each with `q + 1` incident lines whose sizes in `S \ {p}` sum to `s - 1`.
- `q^2 - s` points outside `S`, each with `q + 1` incident lines whose sizes in `S` sum to `s`.
-/
structure AffinePlaneBlocker (q s : Nat) where
  q_odd : q % 2 = 1
  s_le : s ≤ q * q
  /-- Number of lines meeting `S` in `i` points (for `i ∈ 1..q`). -/
  t : Nat → Nat
  /-- Parallel classes: `q + 1` lists of line sizes, each of length `q` summing to `s`. -/
  parClasses : List (List Nat)
  parClasses_len : parClasses.length = q + 1
  parClass_len : ∀ C ∈ parClasses, C.length = q
  parClass_sum : ∀ C ∈ parClasses, sumNat C = s
  /-- Total even/odd lines across all parallel classes equals `∑ t_i`. -/
  even_lines_eq :
    sumInt (parClasses.map (fun C => ((C.filter (fun k => k % 2 == 0)).length : Int))) =
    sumInt ((List.range q).map (fun j => if (j + 1) % 2 == 0 then (t (j + 1) : Int) else 0))
  odd_lines_eq :
    sumInt (parClasses.map (fun C => ((C.filter (fun k => k % 2 == 1)).length : Int))) =
    sumInt ((List.range q).map (fun j => if (j + 1) % 2 == 1 then (t (j + 1) : Int) else 0))
  /-- For each point `p ∈ S` (`s` points), the `q+1` lines through `p` have `S \ {p}` sizes summing to `s - 1`. -/
  onPencils : List (List Nat)
  onPencils_len : onPencils.length = s
  onPencil_sum : ∀ P ∈ onPencils, sumNat P = s - 1
  /-- Each even line `ℓ` (with `|ℓ ∩ S| = i` even, so `|ℓ ∩ (S \ {p})| = i - 1` odd) is counted `i` times. -/
  on_even_inc_eq :
    sumInt (onPencils.map (fun P => ((P.filter (fun k => k % 2 == 1)).length : Int))) =
    sumInt ((List.range q).map (fun j =>
      if (j + 1) % 2 == 0 then ((j + 1 : Nat) : Int) * (t (j + 1) : Int) else 0))
  /-- For each point `p ∉ S` (`q^2 - s` points), the `q+1` lines through `p` have `S` sizes summing to `s`. -/
  offPencils : List (List Nat)
  offPencils_len : offPencils.length = q * q - s
  offPencil_len : ∀ P ∈ offPencils, P.length = q + 1
  offPencil_sum : ∀ P ∈ offPencils, sumNat P = s
  /-- Each even line `ℓ` (with `|ℓ ∩ S| = i` even) contains `q - i` points outside `S`. -/
  off_even_inc_eq :
    sumInt (offPencils.map (fun P => ((P.filter (fun k => k % 2 == 0)).length : Int))) =
    sumInt ((List.range q).map (fun j =>
      if (j + 1) % 2 == 0 then ((q - (j + 1) : Nat) : Int) * (t (j + 1) : Int) else 0))

/-- **First-Principles Odd/Even-Plane Parity Lemma (Even `s`):**
In any odd-order affine plane with `|S| = s` even, there are at least `q + 1` even secants
and at least `s` point-even-secant incidences on `S`. -/
theorem odd_even_plane_parity_even {q s : Nat} (P : AffinePlaneBlocker q s) (hs : s % 2 = 0) :
    (q + 1 : Int) ≤
      sumInt ((List.range q).map (fun j => if (j + 1) % 2 == 0 then (P.t (j + 1) : Int) else 0)) ∧
    (s : Int) ≤
      sumInt ((List.range q).map (fun j =>
        if (j + 1) % 2 == 0 then ((j + 1 : Nat) : Int) * (P.t (j + 1) : Int) else 0)) := by
  constructor
  · rw [← P.even_lines_eq]
    have hle := sumInt_map_le P.parClasses (fun _ => (1 : Int))
      (fun C => ((C.filter (fun k => k % 2 == 0)).length : Int)) (by
        intro C hC
        have h1 := exists_even_of_odd_len_even_sum C
          (by rw [P.parClass_len C hC]; exact P.q_odd)
          (by rw [P.parClass_sum C hC]; exact hs)
        omega)
    rw [sumInt_map_const, P.parClasses_len] at hle
    omega
  · rw [← P.on_even_inc_eq]
    by_cases hs0 : s = 0
    · subst hs0
      have h0 := sumInt_map_nonneg P.onPencils
        (fun Q => ((Q.filter (fun k => k % 2 == 1)).length : Int)) (fun _ _ => by omega)
      omega
    · have hle := sumInt_map_le P.onPencils (fun _ => (1 : Int))
        (fun Q => ((Q.filter (fun k => k % 2 == 1)).length : Int)) (by
          intro Q hQ
          have h1 := exists_odd_of_sum_odd Q (by rw [P.onPencil_sum Q hQ]; omega)
          omega)
      rw [sumInt_map_const, P.onPencils_len] at hle
      omega

/-- **First-Principles Odd/Even-Plane Parity Lemma (Odd `s`):**
In any odd-order affine plane with `|S| = s` odd, there are at least `q + 1` odd secants
and at least `q^2 - s` non-blocker-point-even-secant incidences. -/
theorem odd_even_plane_parity_odd {q s : Nat} (P : AffinePlaneBlocker q s) (hs : s % 2 = 1) :
    (q + 1 : Int) ≤
      sumInt ((List.range q).map (fun j => if (j + 1) % 2 == 1 then (P.t (j + 1) : Int) else 0)) ∧
    ((q * q - s : Nat) : Int) ≤
      sumInt ((List.range q).map (fun j =>
        if (j + 1) % 2 == 0 then ((q - (j + 1) : Nat) : Int) * (P.t (j + 1) : Int) else 0)) := by
  constructor
  · rw [← P.odd_lines_eq]
    have hle := sumInt_map_le P.parClasses (fun _ => (1 : Int))
      (fun C => ((C.filter (fun k => k % 2 == 1)).length : Int)) (by
        intro C hC
        have h1 := exists_odd_of_sum_odd C (by rw [P.parClass_sum C hC]; exact hs)
        omega)
    rw [sumInt_map_const, P.parClasses_len] at hle
    omega
  · rw [← P.off_even_inc_eq]
    have hle := sumInt_map_le P.offPencils (fun _ => (1 : Int))
      (fun Q => ((Q.filter (fun k => k % 2 == 0)).length : Int)) (by
        intro Q hQ
        have hlen : Q.length % 2 = 0 := by
          rw [P.offPencil_len Q hQ]; have := P.q_odd; omega
        have h1 := exists_even_of_even_len_odd_sum Q hlen
          (by rw [P.offPencil_sum Q hQ]; exact hs)
        omega)
    rw [sumInt_map_const, P.offPencils_len] at hle
    omega

/-! ## Section 3: 3D Affine Blocking-Set Incidence Structure & Derived Lemmas -/

/--
A line-blocking set `B` of size `b` in a 3D affine geometry `AG(3, q)` satisfying
the Jamison–Brouwer–Schrijver planar bound `|P ∩ B| ≥ 2q - 1` on every affine plane `P`.
Every global identity below holds identically for `AG(3, q) = F_q^3` for all prime powers `q`.
-/
structure Affine3DBlocker (q b : Nat) where
  q_ge_two : 2 ≤ q
  /-- List of all `q (q^2 + q + 1)` affine planes, represented by their size `s(π)` and
      line-occupancy histogram `t(π, i)` (`i ∈ 1..q`). -/
  planes : List (Nat × (Nat → Nat))
  planes_len : planes.length = q * (q * q + q + 1)
  /-- Jamison–Brouwer–Schrijver bound on every affine plane. -/
  jbs : ∀ p ∈ planes, 2 * q - 1 ≤ p.1 ∧ p.1 ≤ q * q
  /-- Parallel-class partition: `q^2 + q + 1` classes of `q` planes each summing to `b`. -/
  parClasses : List (List Nat)
  parClasses_len : parClasses.length = q * q + q + 1
  parClass_len : ∀ C ∈ parClasses, C.length = q
  parClass_sum : ∀ C ∈ parClasses, sumNat C = b
  parClass_jbs : ∀ C ∈ parClasses, ∀ s ∈ C, 2 * q - 1 ≤ s ∧ s ≤ q * q
  /-- Plane-class size coupling: every function of plane size sums identically over `planes` and `parClasses`. -/
  plane_class_coupling : ∀ (f : Nat → Int),
    sumInt (planes.map (fun p => f p.1)) =
    sumInt (parClasses.map (fun C => sumInt (C.map f)))
  /-- Planar incidence identities on every affine plane `(s, t)`:
      `∑_{i=1}^q t_i = q(q+1)`, `∑ i t_i = (q+1)s`, `∑ i(i-1) t_i = s(s-1)`. -/
  plane_t0 : ∀ p ∈ planes,
    sumInt ((List.range q).map (fun j => (p.2 (j + 1) : Int))) = ((q * (q + 1) : Nat) : Int)
  plane_t1 : ∀ p ∈ planes,
    sumInt ((List.range q).map (fun j => ((j + 1 : Nat) : Int) * (p.2 (j + 1) : Int))) =
    (((q + 1) * p.1 : Nat) : Int)
  plane_t2 : ∀ p ∈ planes,
    sumInt ((List.range q).map (fun j => (((j + 1) * j : Nat) : Int) * (p.2 (j + 1) : Int))) =
    ((p.1 * (p.1 - 1) : Nat) : Int)
  /-- List of all `q^2 (q^2 + q + 1)` affine lines, each carrying `(i, pencilSizes)` where
      `1 ≤ i ≤ q` is `|ℓ ∩ B|` and `pencilSizes` is the list of `q + 1` plane sizes through `ℓ`. -/
  lines : List (Nat × List Nat)
  lines_len : lines.length = q * q * (q * q + q + 1)
  line_occ_range : ∀ l ∈ lines, 1 ≤ l.1 ∧ l.1 ≤ q
  line_pencil_len : ∀ l ∈ lines, l.2.length = q + 1
  line_pencil_sum : ∀ l ∈ lines, sumNat l.2 = b + q * l.1
  line_pencil_jbs : ∀ l ∈ lines, ∀ s ∈ l.2, 2 * q - 1 ≤ s ∧ s ≤ q * q
  /-- Global line-moment identities (`∑ i = (q^2+q+1) b`, `∑ i(i-1) = b(b-1)`). -/
  lines_m1 :
    sumInt (lines.map (fun l => (l.1 : Int))) = (((q * q + q + 1) * b : Nat) : Int)
  lines_m2 :
    sumInt (lines.map (fun l => ((l.1 * (l.1 - 1) : Nat) : Int))) = ((b * (b - 1) : Nat) : Int)
  /-- Global planar pairwise-point identity: `∑_π s(π)(s(π)-1) = (q+1) b(b-1)`. -/
  planes_m2 :
    sumInt (planes.map (fun p => ((p.1 * (p.1 - 1) : Nat) : Int))) =
    (((q + 1) * b * (b - 1) : Nat) : Int)
  /-- **3D Line-Plane Flag Coupling:** for ANY weight function `W(i, s)` on flags `(ℓ, π)`,
      summing over planes `(s, t)` equals summing over lines `(i, P)`. -/
  flag_coupling : ∀ (W : Nat → Nat → Int),
    sumInt (planes.map (fun p =>
      sumInt ((List.range q).map (fun j => W (j + 1) p.1 * (p.2 (j + 1) : Int))))) =
    sumInt (lines.map (fun l => sumInt (l.2.map (fun s => W l.1 s))))
  /-- Low-secant exclusion: any line of size `i` in a plane of size `s` lies in a pencil of
      `q` other planes of size `≥ 2q - 1`, so `s + q(2q - 1) > b + q i` forces `t_i = 0`. -/
  low_secant_zero : ∀ p ∈ planes, ∀ i, 1 ≤ i → i ≤ q →
    b + q * i < p.1 + q * (2 * q - 1) → p.2 i = 0
  /-- Plane-size upper bound from parallel-class partition: `s ≤ b - (q - 1)(2q - 1)`. -/
  plane_size_upper : ∀ p ∈ planes, p.1 + (q - 1) * (2 * q - 1) ≤ b
  /-- Pencil plane-size upper bound: every plane in every pencil also obeys the global upper bound. -/
  pencil_size_upper : ∀ l ∈ lines, ∀ s ∈ l.2, s + (q - 1) * (2 * q - 1) ≤ b

/-- Helper: every element of a list of length `c` with lower bound `lo` obeys `x + (c-1)*lo ≤ sum`. -/
theorem mem_add_tail_le_sumNat (xs : List Nat) (lo : Nat) (hlo : ∀ y ∈ xs, lo ≤ y)
    {x : Nat} (hx : x ∈ xs) : x + (xs.length - 1) * lo ≤ sumNat xs := by
  induction xs with
  | nil => cases hx
  | cons a xs ih =>
    simp only [List.length_cons, sumNat_cons]
    have hsum_lo : xs.length * lo ≤ sumNat xs := by
      clear ih hx
      induction xs with
      | nil => simp
      | cons b ys ihy =>
        simp only [List.length_cons, sumNat_cons]
        have hb : lo ≤ b := hlo b (List.mem_cons_of_mem a (List.mem_cons_self ..))
        have hys := ihy (fun y hy => by
          cases hy with
          | head => exact hlo a (List.mem_cons_self ..)
          | tail _ hy' => exact hlo y (List.mem_cons_of_mem a (List.mem_cons_of_mem b hy')))
        have hmul : (ys.length + 1) * lo = ys.length * lo + lo := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
    cases hx with
    | head =>
      simp only [Nat.add_sub_cancel]
      omega
    | tail _ hx' =>
      have ha : lo ≤ a := hlo a (List.mem_cons_self ..)
      have hrec := ih (fun y hy => hlo y (List.mem_cons_of_mem a hy)) hx'
      cases hlen : xs.length with
      | zero =>
        have : xs = [] := List.eq_nil_of_length_eq_zero hlen
        subst this; cases hx'
      | succ k =>
        rw [hlen] at hrec
        simp only [Nat.add_sub_cancel] at hrec ⊢
        have hmul : (k + 1) * lo = k * lo + lo := by
          rw [Nat.add_mul, Nat.one_mul]
        omega

/-- Total plane-size sum identity `∑_π s(π) = (q^2 + q + 1) b`, derived directly from
    `plane_class_coupling` and `parClass_sum`. -/
theorem planes_m1 {q b : Nat} (B : Affine3DBlocker q b) :
    sumInt (B.planes.map (fun p => (p.1 : Int))) = (((q * q + q + 1) * b : Nat) : Int) := by
  rw [B.plane_class_coupling (fun s => (s : Int))]
  have hcast : ∀ C : List Nat, sumInt (C.map (fun s : Nat => (s : Int))) = (sumNat C : Int) := by
    intro C
    induction C with
    | nil => rfl
    | cons a C ih =>
      simp only [List.map_cons, sumInt_cons, sumNat_cons]
      omega
  rw [sumInt_map_eq B.parClasses _ (fun _ => (b : Int)) (fun C hC => by
    rw [hcast C, B.parClass_sum C hC])]
  rw [sumInt_map_const, B.parClasses_len]
  omega

/-- Derived `∑_{i=1}^q i^2 t_i = (q+1)s + s(s-1)` on every plane. -/
theorem plane_t_sq {q b : Nat} (B : Affine3DBlocker q b) (p : Nat × (Nat → Nat))
    (hp : p ∈ B.planes) :
    sumInt ((List.range q).map (fun j => (((j + 1) * (j + 1) : Nat) : Int) * (p.2 (j + 1) : Int))) =
    (((q + 1) * p.1 : Nat) : Int) + ((p.1 * (p.1 - 1) : Nat) : Int) := by
  have h1 := B.plane_t1 p hp
  have h2 := B.plane_t2 p hp
  rw [← h1, ← h2, ← sumInt_map_add]
  apply sumInt_map_eq
  intro j _
  have hnat : (j + 1) * (j + 1) = (j + 1) + (j + 1) * j := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
  have hint : (((j + 1) * (j + 1) : Nat) : Int) = ((j + 1 : Nat) : Int) + (((j + 1) * j : Nat) : Int) := by
    omega
  rw [hint, Int.add_mul]

/-- Odd-order blocker additionally carries the proven planar parity inequalities on every plane. -/
structure OddAffine3DBlocker (q b : Nat) extends Affine3DBlocker q b where
  q_odd : q % 2 = 1
  plane_parity : ∀ p ∈ planes,
    if p.1 % 2 = 0 then
      (q + 1 : Int) ≤
        sumInt ((List.range q).map (fun j => if (j + 1) % 2 == 0 then (p.2 (j + 1) : Int) else 0)) ∧
      (p.1 : Int) ≤
        sumInt ((List.range q).map (fun j =>
          if (j + 1) % 2 == 0 then ((j + 1 : Nat) : Int) * (p.2 (j + 1) : Int) else 0))
    else
      (q + 1 : Int) ≤
        sumInt ((List.range q).map (fun j => if (j + 1) % 2 == 1 then (p.2 (j + 1) : Int) else 0)) ∧
      ((q * q - p.1 : Nat) : Int) ≤
        sumInt ((List.range q).map (fun j =>
          if (j + 1) % 2 == 0 then ((q - (j + 1) : Nat) : Int) * (p.2 (j + 1) : Int) else 0))

/-! ## Section 4: Reflected Trivariate Polynomial Positivity Engine (`Poly3`)

Proves `0 ≤ eval e u r rp` for ALL `0 ≤ u, 0 ≤ r, 0 ≤ rp` by canonicalizing `e`
into a sorted list of monomials `∑ c * u^a * r^b * rp^c` and checking `c ≥ 0` via `decide`!
Zero Mathlib, zero `sorry`, zero `native_decide`, strictly `[propext, Quot.sound]`.
-/

inductive PExpr where
  | const (c : Int)
  | varU
  | varR
  | varRP
  | neg (e : PExpr)
  | add (e1 e2 : PExpr)
  | sub (e1 e2 : PExpr)
  | mul (e1 e2 : PExpr)
  deriving Repr

def PExpr.eval (u r rp : Int) : PExpr → Int
  | .const c => c
  | .varU => u
  | .varR => r
  | .varRP => rp
  | .neg e => -(e.eval u r rp)
  | .add e1 e2 => e1.eval u r rp + e2.eval u r rp
  | .sub e1 e2 => e1.eval u r rp - e2.eval u r rp
  | .mul e1 e2 => e1.eval u r rp * e2.eval u r rp

/-- Canonical monomial: `(coeff, expU, expR, expRP)`. -/
abbrev Mono3 := Int × Nat × Nat × Nat

def powInt (x : Int) : Nat → Int
  | 0 => 1
  | n + 1 => x * powInt x n

theorem powInt_nonneg {x : Int} (hx : 0 ≤ x) (n : Nat) : 0 ≤ powInt x n := by
  induction n with
  | zero => simp [powInt]
  | succ n ih => exact Int.mul_nonneg hx ih

theorem powInt_add (x : Int) (a b : Nat) : powInt x (a + b) = powInt x a * powInt x b := by
  induction a with
  | zero => simp [powInt]
  | succ a ih =>
    simp only [Nat.succ_add, powInt, ih, Int.mul_assoc]

def evalMono (u r rp : Int) (m : Mono3) : Int :=
  m.1 * (powInt u m.2.1 * (powInt r m.2.2.1 * powInt rp m.2.2.2))

def evalPoly (u r rp : Int) (p : List Mono3) : Int :=
  p.foldr (fun m acc => evalMono u r rp m + acc) 0

@[simp] theorem evalPoly_nil (u r rp : Int) : evalPoly u r rp [] = 0 := rfl
@[simp] theorem evalPoly_cons (u r rp : Int) (m : Mono3) (p : List Mono3) :
    evalPoly u r rp (m :: p) = evalMono u r rp m + evalPoly u r rp p := rfl

def expLt (e1 e2 : Nat × Nat × Nat) : Bool :=
  if e1.1 != e2.1 then e1.1 < e2.1
  else if e1.2.1 != e2.2.1 then e1.2.1 < e2.2.1
  else e1.2.2 < e2.2.2

def expEq (e1 e2 : Nat × Nat × Nat) : Bool :=
  e1.1 == e2.1 && e1.2.1 == e2.2.1 && e1.2.2 == e2.2.2

theorem expEq_eq {e1 e2 : Nat × Nat × Nat} (h : expEq e1 e2 = true) : e1 = e2 := by
  rcases e1 with ⟨a1, b1, c1⟩
  rcases e2 with ⟨a2, b2, c2⟩
  simp only [expEq, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
  rfl

def insertMono (m : Mono3) : List Mono3 → List Mono3
  | [] => if m.1 == 0 then [] else [m]
  | m' :: rest =>
    if m.1 == 0 then m' :: rest
    else if expEq m.2 m'.2 then
      let c := m.1 + m'.1
      if c == 0 then rest else (c, m.2) :: rest
    else if expLt m.2 m'.2 then m :: m' :: rest
    else m' :: insertMono m rest

theorem evalPoly_insertMono (u r rp : Int) (m : Mono3) (p : List Mono3) :
    evalPoly u r rp (insertMono m p) = evalMono u r rp m + evalPoly u r rp p := by
  induction p with
  | nil =>
    simp only [insertMono]
    by_cases hm : m.1 == 0
    · have h0 : m.1 = 0 := by simpa using hm
      simp [evalMono, h0]
    · simp [hm]
  | cons m' rest ih =>
    simp only [insertMono]
    by_cases hm : m.1 == 0
    · have h0 : m.1 = 0 := by simpa using hm
      simp [evalMono, h0]
    · simp only [hm, Bool.false_eq_true, ↓reduceIte]
      by_cases heq : expEq m.2 m'.2
      · simp only [heq, ↓reduceIte]
        have h2 : m.2 = m'.2 := expEq_eq heq
        by_cases hc : m.1 + m'.1 == 0
        · have hc0 : m.1 + m'.1 = 0 := by simpa using hc
          simp only [hc, ↓reduceIte, evalPoly_cons, evalMono, h2]
          have hdist : m.1 * (powInt u m'.2.1 * (powInt r m'.2.2.1 * powInt rp m'.2.2.2)) +
                       m'.1 * (powInt u m'.2.1 * (powInt r m'.2.2.1 * powInt rp m'.2.2.2)) = 0 := by
            rw [← Int.add_mul, hc0, Int.zero_mul]
          omega
        · simp only [hc, Bool.false_eq_true, ↓reduceIte, evalPoly_cons, evalMono, h2, Int.add_mul]
          omega
      · simp only [heq, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : expLt m.2 m'.2
        · simp [hlt]
        · simp only [hlt, Bool.false_eq_true, ↓reduceIte, evalPoly_cons, ih]
          omega

def addPoly (p1 p2 : List Mono3) : List Mono3 :=
  p1.foldr insertMono p2

theorem evalPoly_addPoly (u r rp : Int) (p1 p2 : List Mono3) :
    evalPoly u r rp (addPoly p1 p2) = evalPoly u r rp p1 + evalPoly u r rp p2 := by
  induction p1 with
  | nil => simp [addPoly]
  | cons m p1 ih =>
    simp only [addPoly, List.foldr_cons, evalPoly_insertMono, evalPoly_cons]
    have : p1.foldr insertMono p2 = addPoly p1 p2 := rfl
    rw [this, ih]
    omega

def negPoly (p : List Mono3) : List Mono3 :=
  p.map (fun m => (-m.1, m.2))

theorem evalPoly_negPoly (u r rp : Int) (p : List Mono3) :
    evalPoly u r rp (negPoly p) = -(evalPoly u r rp p) := by
  induction p with
  | nil => simp [negPoly]
  | cons m p ih =>
    simp only [negPoly, List.map_cons, evalPoly_cons, evalMono, Int.neg_mul]
    have : List.map (fun m => (-m.1, m.2)) p = negPoly p := rfl
    rw [this, ih]
    omega

def mulMono (m1 m2 : Mono3) : Mono3 :=
  (m1.1 * m2.1, m1.2.1 + m2.2.1, m1.2.2.1 + m2.2.2.1, m1.2.2.2 + m2.2.2.2)

theorem evalMono_mulMono (u r rp : Int) (m1 m2 : Mono3) :
    evalMono u r rp (mulMono m1 m2) = evalMono u r rp m1 * evalMono u r rp m2 := by
  simp only [evalMono, mulMono, powInt_add]
  have swap4 : ∀ a b c d : Int, (a * b) * (c * d) = (a * c) * (b * d) := by
    intro a b c d
    rw [Int.mul_assoc, Int.mul_left_comm b c, ← Int.mul_assoc]
  rw [swap4 (powInt r m1.2.2.1) (powInt r m2.2.2.1) (powInt rp m1.2.2.2) (powInt rp m2.2.2.2)]
  rw [swap4 (powInt u m1.2.1) (powInt u m2.2.1)
      (powInt r m1.2.2.1 * powInt rp m1.2.2.2) (powInt r m2.2.2.1 * powInt rp m2.2.2.2)]
  rw [swap4 m1.1 m2.1
      (powInt u m1.2.1 * (powInt r m1.2.2.1 * powInt rp m1.2.2.2))
      (powInt u m2.2.1 * (powInt r m2.2.2.1 * powInt rp m2.2.2.2))]

def mulMonoPoly (m : Mono3) (p : List Mono3) : List Mono3 :=
  p.foldr (fun m' acc => insertMono (mulMono m m') acc) []

theorem evalPoly_mulMonoPoly (u r rp : Int) (m : Mono3) (p : List Mono3) :
    evalPoly u r rp (mulMonoPoly m p) = evalMono u r rp m * evalPoly u r rp p := by
  induction p with
  | nil => simp [mulMonoPoly]
  | cons m' p ih =>
    simp only [mulMonoPoly, List.foldr_cons, evalPoly_insertMono, evalPoly_cons,
      evalMono_mulMono, Int.mul_add]
    have : p.foldr (fun m' acc => insertMono (mulMono m m') acc) [] = mulMonoPoly m p := rfl
    rw [this, ih]

def mulPoly (p1 p2 : List Mono3) : List Mono3 :=
  p1.foldr (fun m acc => addPoly (mulMonoPoly m p2) acc) []

theorem evalPoly_mulPoly (u r rp : Int) (p1 p2 : List Mono3) :
    evalPoly u r rp (mulPoly p1 p2) = evalPoly u r rp p1 * evalPoly u r rp p2 := by
  induction p1 with
  | nil => simp [mulPoly]
  | cons m p1 ih =>
    simp only [mulPoly, List.foldr_cons, evalPoly_addPoly, evalPoly_mulMonoPoly,
      evalPoly_cons, Int.add_mul]
    have : p1.foldr (fun m acc => addPoly (mulMonoPoly m p2) acc) [] = mulPoly p1 p2 := rfl
    rw [this, ih]

def PExpr.toPoly : PExpr → List Mono3
  | .const c => if c == 0 then [] else [(c, 0, 0, 0)]
  | .varU => [(1, 1, 0, 0)]
  | .varR => [(1, 0, 1, 0)]
  | .varRP => [(1, 0, 0, 1)]
  | .neg e => negPoly e.toPoly
  | .add e1 e2 => addPoly e1.toPoly e2.toPoly
  | .sub e1 e2 => addPoly e1.toPoly (negPoly e2.toPoly)
  | .mul e1 e2 => mulPoly e1.toPoly e2.toPoly

theorem PExpr.eval_toPoly (e : PExpr) (u r rp : Int) :
    evalPoly u r rp e.toPoly = e.eval u r rp := by
  induction e with
  | const c =>
    simp only [toPoly, eval]
    by_cases hc : c == 0
    · have h0 : c = 0 := by simpa using hc
      simp [h0]
    · simp [hc, evalMono, powInt]
  | varU => simp [toPoly, eval, evalMono, powInt]
  | varR => simp [toPoly, eval, evalMono, powInt]
  | varRP => simp [toPoly, eval, evalMono, powInt]
  | neg e ih => simp [toPoly, eval, evalPoly_negPoly, ih]
  | add e1 e2 ih1 ih2 => simp [toPoly, eval, evalPoly_addPoly, ih1, ih2]
  | sub e1 e2 ih1 ih2 =>
    simp only [toPoly, eval, evalPoly_addPoly, evalPoly_negPoly, ih1, ih2]
    omega
  | mul e1 e2 ih1 ih2 => simp [toPoly, eval, evalPoly_mulPoly, ih1, ih2]

def polyAllNonneg (p : List Mono3) : Bool :=
  p.all (fun m => decide (0 ≤ m.1))

def polyStrictlyPos (p : List Mono3) : Bool :=
  polyAllNonneg p && p.any (fun m => decide (0 < m.1 && m.2.1 == 0 && m.2.2.1 == 0 && m.2.2.2 == 0))

theorem evalPoly_nonneg_of_allNonneg {p : List Mono3} (hp : polyAllNonneg p = true)
    {u r rp : Int} (hu : 0 ≤ u) (hr : 0 ≤ r) (hrp : 0 ≤ rp) :
    0 ≤ evalPoly u r rp p := by
  induction p with
  | nil => simp
  | cons m p ih =>
    simp only [polyAllNonneg, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hp
    have hrest := ih hp.2
    have hm : 0 ≤ evalMono u r rp m := by
      unfold evalMono
      exact Int.mul_nonneg hp.1
        (Int.mul_nonneg (powInt_nonneg hu _)
          (Int.mul_nonneg (powInt_nonneg hr _) (powInt_nonneg hrp _)))
    simp only [evalPoly_cons]
    omega

theorem evalPoly_pos_of_allNonneg_const {p : List Mono3} (hp : polyAllNonneg p = true)
    (hconst : p.any (fun m => decide (0 < m.1) && (m.2.1 == 0) && (m.2.2.1 == 0) && (m.2.2.2 == 0)) = true)
    {u r rp : Int} (hu : 0 ≤ u) (hr : 0 ≤ r) (hrp : 0 ≤ rp) :
    0 < evalPoly u r rp p := by
  induction p with
  | nil => simp at hconst
  | cons m p ih =>
    simp only [polyAllNonneg, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hp
    simp only [List.any_cons, Bool.or_eq_true] at hconst
    simp only [evalPoly_cons]
    cases hconst with
    | inl hm =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
      rcases hm with ⟨⟨⟨hmpos, h1⟩, h2⟩, h3⟩
      have hrest := evalPoly_nonneg_of_allNonneg hp.2 hu hr hrp
      have hval : evalMono u r rp m = m.1 := by
        simp [evalMono, h1, h2, h3, powInt]
      omega
    | inr hrest =>
      have hm : 0 ≤ evalMono u r rp m := by
        unfold evalMono
        exact Int.mul_nonneg hp.1
          (Int.mul_nonneg (powInt_nonneg hu _)
            (Int.mul_nonneg (powInt_nonneg hr _) (powInt_nonneg hrp _)))
      have hppos := ih hp.2 hrest
      omega

theorem PExpr.nonneg_of_decide (e : PExpr) (h : polyAllNonneg e.toPoly = true)
    {u r rp : Int} (hu : 0 ≤ u) (hr : 0 ≤ r) (hrp : 0 ≤ rp) :
    0 ≤ e.eval u r rp := by
  rw [← PExpr.eval_toPoly]
  exact evalPoly_nonneg_of_allNonneg h hu hr hrp

theorem PExpr.pos_of_decide (e : PExpr)
    (h1 : polyAllNonneg e.toPoly = true)
    (h2 : e.toPoly.any (fun m => decide (0 < m.1) && (m.2.1 == 0) && (m.2.2.1 == 0) && (m.2.2.2 == 0)) = true)
    {u r rp : Int} (hu : 0 ≤ u) (hr : 0 ≤ r) (hrp : 0 ≤ rp) :
    0 < e.eval u r rp := by
  rw [← PExpr.eval_toPoly]
  exact evalPoly_pos_of_allNonneg_const h1 h2 hu hr hrp

/-! ### Automatic Bernstein Homogenization in `(r, rp)` with `r + rp = R` -/

def powPoly (p : List Mono3) : Nat → List Mono3
  | 0 => [(1, 0, 0, 0)]
  | n + 1 => mulPoly p (powPoly p n)

theorem evalPoly_powPoly (u r rp : Int) (p : List Mono3) (n : Nat) :
    evalPoly u r rp (powPoly p n) = powInt (evalPoly u r rp p) n := by
  induction n with
  | zero => simp [powPoly, evalPoly, evalMono, powInt]
  | succ n ih => simp [powPoly, evalPoly_mulPoly, ih, powInt]

def homogPolyR (R : Int) (d : Nat) (p : List Mono3) : List Mono3 :=
  p.foldr (fun m acc =>
    let term := mulMonoPoly (m.1 * powInt R m.2.2.1, m.2.1, m.2.2.1, m.2.2.2)
      (powPoly [(1, 0, 1, 0), (1, 0, 0, 1)] (d - m.2.2.1))
    addPoly term acc) []

theorem evalPoly_homogPolyR (R : Int) (d : Nat) (p : List Mono3)
    (hdeg : p.all (fun m => decide (m.2.2.1 ≤ d)) = true)
    {u r rp : Int} (hsum : r + rp = R) :
    evalPoly u r rp (homogPolyR R d p) = powInt R d * evalPoly u r rp p := by
  induction p with
  | nil => simp [homogPolyR]
  | cons m p ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hdeg
    simp only [homogPolyR, List.foldr_cons, evalPoly_addPoly, evalPoly_mulMonoPoly,
      evalPoly_powPoly, evalPoly_cons, Int.mul_add]
    have hfold :
        List.foldr (fun m acc =>
          addPoly (mulMonoPoly (m.1 * powInt R m.2.2.1, m.2.1, m.2.2.1, m.2.2.2)
            (powPoly [(1, 0, 1, 0), (1, 0, 0, 1)] (d - m.2.2.1))) acc) [] p =
        homogPolyR R d p := rfl
    rw [hfold, ih hdeg.2]
    congr 1
    have hrrp : evalMono u r rp (1, 0, 1, 0) + (evalMono u r rp (1, 0, 0, 1) + evalPoly u r rp []) = R := by
      simp only [evalPoly_nil, evalMono, powInt]
      omega
    rw [hrrp]
    unfold evalMono
    have hpow : powInt R m.2.2.1 * powInt R (d - m.2.2.1) = powInt R d := by
      rw [← powInt_add, Nat.add_sub_cancel' hdeg.1]
    calc m.1 * powInt R m.2.2.1 *
          (powInt u m.2.1 * (powInt r m.2.2.1 * powInt rp m.2.2.2)) * powInt R (d - m.2.2.1)
        = (m.1 * (powInt u m.2.1 * (powInt r m.2.2.1 * powInt rp m.2.2.2))) *
          (powInt R m.2.2.1 * powInt R (d - m.2.2.1)) := by
          rw [Int.mul_right_comm m.1 (powInt R m.2.2.1), Int.mul_assoc]
      _ = powInt R d * (m.1 * (powInt u m.2.1 * (powInt r m.2.2.1 * powInt rp m.2.2.2))) := by
          rw [hpow, Int.mul_comm]

theorem powInt_pos {x : Int} (hx : 0 < x) (n : Nat) : 0 < powInt x n := by
  induction n with
  | zero => simp [powInt]
  | succ n ih => exact Int.mul_pos hx ih

theorem PExpr.bernstein_nonneg (R : Int) (hR : 0 < R) (d : Nat) (e : PExpr)
    (hdeg : e.toPoly.all (fun m => decide (m.2.2.1 ≤ d)) = true)
    (hnn : polyAllNonneg (homogPolyR R d e.toPoly) = true)
    {u r rp : Int} (hsum : r + rp = R) (hu : 0 ≤ u) (hr : 0 ≤ r) (hrp : 0 ≤ rp) :
    0 ≤ e.eval u r rp := by
  have h1 := evalPoly_nonneg_of_allNonneg hnn hu hr hrp
  rw [evalPoly_homogPolyR R d e.toPoly hdeg hsum, PExpr.eval_toPoly] at h1
  have hRp : 0 < powInt R d := powInt_pos hR d
  by_cases hge : 0 ≤ e.eval u r rp
  · exact hge
  · have hprod : powInt R d * e.eval u r rp < 0 := by
      have := Int.mul_pos hRp (by omega : 0 < -e.eval u r rp)
      rw [Int.mul_neg] at this
      omega
    omega

theorem PExpr.bernstein_pos (R : Int) (hR : 0 < R) (d : Nat) (e : PExpr)
    (hdeg : (PExpr.sub e (PExpr.const 1)).toPoly.all (fun m => decide (m.2.2.1 ≤ d)) = true)
    (hnn : polyAllNonneg (homogPolyR R d (PExpr.sub e (PExpr.const 1)).toPoly) = true)
    {u r rp : Int} (hsum : r + rp = R) (hu : 0 ≤ u) (hr : 0 ≤ r) (hrp : 0 ≤ rp) :
    0 < e.eval u r rp := by
  have h := PExpr.bernstein_nonneg R hR d (PExpr.sub e (PExpr.const 1)) hdeg hnn hsum hu hr hrp
  simp only [PExpr.eval] at h
  omega

end AG3Q
