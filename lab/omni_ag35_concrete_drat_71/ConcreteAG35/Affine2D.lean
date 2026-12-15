/-!
# Concrete Finite Geometry `AG(2, 5)` on `Fin 5 × Fin 5` (Zero-Mathlib, Zero `Classical.choice`)

Discharges EVERY abstract planar incidence, moment, parity, and lower-bound assumption of
`Pencil54.lean` directly on concrete `Fin 5 × Fin 5` (`25` points, `30` lines, `6` parallel classes):
  * `plane2_moments`: `t₁ + t₂ + t₃ + t₄ + t₅ = 30`, `t₁ + 2*t₂ + 3*t₃ + 4*t₄ + 5*t₅ = 6*s`,
    `2*t₂ + 6*t₃ + 12*t₄ + 20*t₅ = s*(s-1)` for every concrete blocker `B : Pt2 → Bool`.
  * `plane2_evenData` and `plane2_oddData`: concrete parity degree constraints for even/odd `s`.
  * `ag25_blocker_ge_9`: EVERY concrete line-hitting subset `B` of `Fin 5 × Fin 5` has size `≥ 9`!
-/

namespace ConcreteAG35

abbrev F5 := Fin 5
abbrev Pt2 := F5 × F5

def allF5 : List F5 := [0, 1, 2, 3, 4]

def allPt2 : List Pt2 :=
  allF5.flatMap (fun x => allF5.map (fun y => (x, y)))

/-- The 6 projective normal directions in `P¹(F₅)` defining the 6 parallel classes of `AG(2, 5)`. -/
def dir2 : Fin 6 → F5 × F5
  | ⟨0, _⟩ => (1, 0)
  | ⟨1, _⟩ => (0, 1)
  | ⟨2, _⟩ => (1, 1)
  | ⟨3, _⟩ => (1, 2)
  | ⟨4, _⟩ => (1, 3)
  | ⟨5, _⟩ => (1, 4)

/-- A line of `AG(2, 5)` is specified by its parallel class `d : Fin 6` and affine offset `c : F5`. -/
abbrev Line2 := Fin 6 × F5

def allDir2 : List (Fin 6) := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩]

def allLine2 : List Line2 :=
  allDir2.flatMap (fun d => allF5.map (fun c => (d, c)))

/-- Incidence predicate: point `(x, y)` lies on line `(d, c)` iff `a*x + b*y = c` in `F₅`. -/
def onLine2 (p : Pt2) (L : Line2) : Bool :=
  let (a, b) := dir2 L.1
  a * p.1 + b * p.2 == L.2

/-- General finite-list sum helper (`Nat`). -/
def sumNat {α : Type} (xs : List α) (f : α → Nat) : Nat :=
  xs.foldl (fun acc x => acc + f x) 0

theorem sumNat_nil {α : Type} (f : α → Nat) : sumNat [] f = 0 := rfl

private theorem foldl_add_shift {α : Type} (xs : List α) (f : α → Nat) (init : Nat) :
    xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f x), ih (f x), Nat.add_assoc]

theorem sumNat_cons {α : Type} (x : α) (xs : List α) (f : α → Nat) :
    sumNat (x :: xs) f = f x + sumNat xs f := by
  unfold sumNat
  simp only [List.foldl_cons, Nat.zero_add]
  exact foldl_add_shift xs f (f x)

theorem sumNat_add {α : Type} (xs : List α) (f g : α → Nat) :
    sumNat xs (fun x => f x + g x) = sumNat xs f + sumNat xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [sumNat_cons, sumNat_cons, sumNat_cons, ih]; omega

theorem sumNat_mul_left {α : Type} (xs : List α) (c : Nat) (f : α → Nat) :
    sumNat xs (fun x => c * f x) = c * sumNat xs f := by
  induction xs with
  | nil => simp [sumNat]
  | cons x xs ih => rw [sumNat_cons, sumNat_cons, ih, Nat.mul_add]

theorem sumNat_mul_right {α : Type} (xs : List α) (f : α → Nat) (c : Nat) :
    sumNat xs (fun x => f x * c) = sumNat xs f * c := by
  induction xs with
  | nil => simp [sumNat]
  | cons x xs ih => rw [sumNat_cons, sumNat_cons, ih, Nat.add_mul]

theorem sumNat_const {α : Type} (xs : List α) (c : Nat) :
    sumNat xs (fun _ => c) = xs.length * c := by
  induction xs with
  | nil => simp [sumNat]
  | cons x xs ih => rw [sumNat_cons, ih, List.length_cons, Nat.succ_mul]; omega

theorem sumNat_append {α : Type} (xs ys : List α) (f : α → Nat) :
    sumNat (xs ++ ys) f = sumNat xs f + sumNat ys f := by
  induction xs with
  | nil => simp [sumNat]
  | cons x xs ih => rw [List.cons_append, sumNat_cons, sumNat_cons, ih, Nat.add_assoc]

theorem sumNat_map {α β : Type} (xs : List α) (g : α → β) (f : β → Nat) :
    sumNat (xs.map g) f = sumNat xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, sumNat_cons, sumNat_cons, ih]

theorem sumNat_flatMap {α β : Type} (xs : List α) (g : α → List β) (f : β → Nat) :
    sumNat (xs.flatMap g) f = sumNat xs (fun x => sumNat (g x) f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, sumNat_append, sumNat_cons, ih]

theorem sumNat_le {α : Type} (xs : List α) (f g : α → Nat) (h : ∀ x ∈ xs, f x ≤ g x) :
    sumNat xs f ≤ sumNat xs g := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    rw [sumNat_cons, sumNat_cons]
    exact Nat.add_le_add (h x (List.mem_cons_self ..)) (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem sumNat_congr {α : Type} (xs : List α) (f g : α → Nat) (h : ∀ x ∈ xs, f x = g x) :
    sumNat xs f = sumNat xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [sumNat_cons, sumNat_cons, h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem sumNat_sq {α : Type} (xs : List α) (f : α → Nat) :
    sumNat xs f * sumNat xs f = sumNat xs (fun x => sumNat xs (fun y => f x * f y)) := by
  induction xs with
  | nil => simp [sumNat]
  | cons x xs ih =>
    rw [sumNat_cons, Nat.add_mul, sumNat_cons, Nat.mul_add, ← sumNat_mul_left,
        Nat.mul_add, ← sumNat_mul_right, ih, ← sumNat_add]
    congr 1
    · rw [sumNat_cons]
    · exact sumNat_congr xs _ _ (fun y _ => (sumNat_cons x xs (fun z => f y * f z)).symm)

theorem sumNat_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    sumNat xs (fun x => sumNat ys (fun y => f x y)) =
    sumNat ys (fun y => sumNat xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    rw [sumNat_nil]
    have : sumNat ys (fun _ => 0) = 0 := by rw [sumNat_const, Nat.mul_zero]
    exact this.symm
  | cons x xs ih =>
    rw [sumNat_cons, ih]
    have : sumNat ys (fun y => sumNat (x :: xs) (fun z => f z y)) =
        sumNat ys (fun y => f x y + sumNat xs (fun z => f z y)) :=
      sumNat_congr ys _ _ (fun y _ => sumNat_cons x xs (fun z => f z y))
    rw [this, sumNat_add]

/-- Indicator `1` if `b = true`, `0` otherwise. -/
def b2n (b : Bool) : Nat := if b then 1 else 0

theorem b2n_and (a b : Bool) : b2n (a && b) = b2n a * b2n b := by
  cases a <;> cases b <;> rfl

/-- Size of `B : Pt2 → Bool` in `AG(2, 5)`. -/
def count2 (B : Pt2 → Bool) : Nat := sumNat allPt2 (fun p => b2n (B p))

/-- Occupancy of a line `L` by `B`. -/
def occ2 (B : Pt2 → Bool) (L : Line2) : Nat :=
  sumNat allPt2 (fun p => b2n (B p && onLine2 p L))

/-- Count of lines with occupancy `i`. -/
def tLine2 (B : Pt2 → Bool) (i : Nat) : Nat :=
  sumNat allLine2 (fun L => b2n (occ2 B L == i))

/-- `B` is a concrete blocker of `AG(2, 5)` iff every line has occupancy `≥ 1`. -/
def IsBlocker2 (B : Pt2 → Bool) : Prop :=
  ∀ L : Line2, 1 ≤ occ2 B L

/-! ### Kernel-Verified Concrete Incidence Axioms of `AG(2, 5)` -/

theorem ag25_allPt2_len : allPt2.length = 25 := by decide
theorem ag25_allLine2_len : allLine2.length = 30 := by decide

theorem ag25_line_size :
    allLine2.all (fun L => sumNat allPt2 (fun p => b2n (onLine2 p L)) == 5) = true := by decide

theorem ag25_point_deg :
    allPt2.all (fun p => sumNat allLine2 (fun L => b2n (onLine2 p L)) == 6) = true := by decide

theorem ag25_pair_lines :
    allPt2.all (fun p => allPt2.all (fun q =>
      sumNat allLine2 (fun L => b2n (onLine2 p L && onLine2 q L)) == if p == q then 6 else 1)) = true := by decide

theorem ag25_lines_meet_le_one :
    allLine2.all (fun L1 => allLine2.all (fun L2 =>
      (L1 == L2) || decide (sumNat allPt2 (fun p => b2n (onLine2 p L1 && onLine2 p L2)) ≤ 1))) = true := by decide

theorem ag25_parallel_partition :
    allDir2.all (fun d => allPt2.all (fun p =>
      sumNat allF5 (fun c => b2n (onLine2 p (d, c))) == 1)) = true := by decide

theorem ag25_lines_through_point_partition :
    allPt2.all (fun p => allPt2.all (fun q =>
      sumNat allLine2 (fun L => b2n (onLine2 p L && onLine2 q L)) == if p == q then 6 else 1)) = true :=
  ag25_pair_lines

theorem occ2_le_5 (B : Pt2 → Bool) (L : Line2) (hL : L ∈ allLine2) : occ2 B L ≤ 5 := by
  have h5 : sumNat allPt2 (fun p => b2n (onLine2 p L)) = 5 :=
    of_decide_eq_true (by
      have := List.all_eq_true.mp ag25_line_size L hL
      simpa using this)
  unfold occ2
  calc sumNat allPt2 (fun p => b2n (B p && onLine2 p L))
      ≤ sumNat allPt2 (fun p => b2n (onLine2 p L)) :=
        sumNat_le allPt2 _ _ (fun p _ => by cases B p <;> cases onLine2 p L <;> decide)
    _ = 5 := h5

theorem mem_allLine2 (L : Line2) : L ∈ allLine2 := by
  rcases L with ⟨d, c⟩
  revert d c
  decide

theorem mem_allPt2 (p : Pt2) : p ∈ allPt2 := by
  rcases p with ⟨x, y⟩
  revert x y
  decide

/-! ### Exact Concrete Moment Identities for Any `B : Pt2 → Bool` -/

theorem sum_occ2 (B : Pt2 → Bool) :
    sumNat allLine2 (fun L => occ2 B L) = 6 * count2 B := by
  unfold occ2 count2
  rw [sumNat_swap]
  have hpt : ∀ p ∈ allPt2, sumNat allLine2 (fun L => b2n (B p && onLine2 p L)) = 6 * b2n (B p) := by
    intro p hp
    have h6 : sumNat allLine2 (fun L => b2n (onLine2 p L)) = 6 := by
      have := List.all_eq_true.mp ag25_point_deg p hp
      simpa using this
    calc sumNat allLine2 (fun L => b2n (B p && onLine2 p L))
        = sumNat allLine2 (fun L => b2n (B p) * b2n (onLine2 p L)) :=
          sumNat_congr allLine2 _ _ (fun L _ => b2n_and _ _)
      _ = b2n (B p) * sumNat allLine2 (fun L => b2n (onLine2 p L)) := sumNat_mul_left _ _ _
      _ = 6 * b2n (B p) := by rw [h6, Nat.mul_comm]
  rw [sumNat_congr allPt2 _ _ hpt, sumNat_mul_left]

theorem sum_occ2_pairs (B : Pt2 → Bool) :
    sumNat allLine2 (fun L => occ2 B L * (occ2 B L - 1)) = count2 B * (count2 B - 1) := by
  -- Use `k * (k - 1) = k * k - k` via `sum (occ^2) = sum (occ) + s*(s - 1) = 6*s + s^2 - s = s^2 + 5*s`!
  have hsq : sumNat allLine2 (fun L => occ2 B L * occ2 B L) =
      count2 B * count2 B + 5 * count2 B := by
    have hL : ∀ L ∈ allLine2, occ2 B L * occ2 B L =
        sumNat allPt2 (fun p => sumNat allPt2 (fun q =>
          b2n (B p) * b2n (B q) * b2n (onLine2 p L && onLine2 q L))) := by
      intro L _
      unfold occ2
      rw [sumNat_sq]
      refine sumNat_congr allPt2 _ _ (fun p _ => sumNat_congr allPt2 _ _ (fun q _ => ?_))
      cases B p <;> cases B q <;> cases onLine2 p L <;> cases onLine2 q L <;> decide
    rw [sumNat_congr allLine2 _ _ hL, sumNat_swap]
    have hswap2 : sumNat allPt2 (fun p => sumNat allLine2 (fun L => sumNat allPt2 (fun q =>
        b2n (B p) * b2n (B q) * b2n (onLine2 p L && onLine2 q L)))) =
        sumNat allPt2 (fun p => sumNat allPt2 (fun q =>
          b2n (B p) * b2n (B q) * sumNat allLine2 (fun L => b2n (onLine2 p L && onLine2 q L)))) := by
      refine sumNat_congr allPt2 _ _ (fun p _ => ?_)
      rw [sumNat_swap]
      refine sumNat_congr allPt2 _ _ (fun q _ => ?_)
      rw [sumNat_mul_left]
    rw [hswap2]
    have hpair : ∀ p ∈ allPt2, ∀ q ∈ allPt2,
        b2n (B p) * b2n (B q) * sumNat allLine2 (fun L => b2n (onLine2 p L && onLine2 q L)) =
        b2n (B p) * b2n (B q) + if p == q then 5 * b2n (B p) else 0 := by
      intro p hp q hq
      have hcnt : sumNat allLine2 (fun L => b2n (onLine2 p L && onLine2 q L)) = if p == q then 6 else 1 := by
        have := List.all_eq_true.mp (List.all_eq_true.mp ag25_pair_lines p hp) q hq
        simpa using this
      rw [hcnt]
      cases hpeq : (p == q)
      · simp
      · have hpq : p = q := eq_of_beq hpeq
        subst hpq
        cases B p <;> decide
    have hrew : sumNat allPt2 (fun p => sumNat allPt2 (fun q =>
        b2n (B p) * b2n (B q) * sumNat allLine2 (fun L => b2n (onLine2 p L && onLine2 q L)))) =
        sumNat allPt2 (fun p => sumNat allPt2 (fun q => b2n (B p) * b2n (B q)) +
          sumNat allPt2 (fun q => if p == q then 5 * b2n (B p) else 0)) := by
      refine sumNat_congr allPt2 _ _ (fun p hp => ?_)
      rw [← sumNat_add]
      exact sumNat_congr allPt2 _ _ (fun q hq => hpair p hp q hq)
    rw [hrew, sumNat_add]
    have hdiag : ∀ p ∈ allPt2, sumNat allPt2 (fun q => if p == q then 5 * b2n (B p) else 0) = 5 * b2n (B p) := by
      intro p hp
      have h1 : sumNat allPt2 (fun q => b2n (p == q)) = 1 := by
        have hcheck : allPt2.all (fun p => sumNat allPt2 (fun q => b2n (p == q)) == 1) = true := by decide
        have := List.all_eq_true.mp hcheck p hp
        simpa using this
      have heq : sumNat allPt2 (fun q => if p == q then 5 * b2n (B p) else 0) =
          sumNat allPt2 (fun q => (5 * b2n (B p)) * b2n (p == q)) :=
        sumNat_congr allPt2 _ _ (fun q _ => by cases (p == q) <;> simp [b2n])
      rw [heq, sumNat_mul_left, h1, Nat.mul_one]
    rw [sumNat_congr allPt2 _ _ hdiag, sumNat_mul_left]
    have hprod2 : sumNat allPt2 (fun p => sumNat allPt2 (fun q => b2n (B p) * b2n (B q))) =
        count2 B * count2 B := by
      unfold count2
      rw [sumNat_sq]
    rw [hprod2]
    rfl
  -- Now relate `k * (k - 1) + k = k * k`:
  have haddL : sumNat allLine2 (fun L => occ2 B L * (occ2 B L - 1)) + sumNat allLine2 (fun L => occ2 B L) =
      sumNat allLine2 (fun L => occ2 B L * occ2 B L) := by
    rw [← sumNat_add]
    refine sumNat_congr allLine2 _ _ (fun L _ => ?_)
    cases hk : occ2 B L with
    | zero => simp
    | succ k => rw [Nat.succ_sub_one, Nat.mul_succ]
  have haddR : count2 B * (count2 B - 1) + count2 B = count2 B * count2 B := by
    cases hs : count2 B with
    | zero => simp
    | succ s => rw [Nat.succ_sub_one, Nat.mul_succ]
  have hs1 := sum_occ2 B
  omega

/-- Moment equations in terms of `tLine2 B i` (`i = 1..5`) for any concrete blocker `B` of `AG(2, 5)`. -/
theorem blocker2_moments {B : Pt2 → Bool} (hB : IsBlocker2 B) :
    tLine2 B 1 + tLine2 B 2 + tLine2 B 3 + tLine2 B 4 + tLine2 B 5 = 30 ∧
    tLine2 B 1 + 2 * tLine2 B 2 + 3 * tLine2 B 3 + 4 * tLine2 B 4 + 5 * tLine2 B 5 = 6 * count2 B ∧
    2 * tLine2 B 2 + 6 * tLine2 B 3 + 12 * tLine2 B 4 + 20 * tLine2 B 5 = count2 B * (count2 B - 1) := by
  have hrange : ∀ L ∈ allLine2, occ2 B L = 1 ∨ occ2 B L = 2 ∨ occ2 B L = 3 ∨ occ2 B L = 4 ∨ occ2 B L = 5 := by
    intro L hL
    have h1 := hB L
    have h5 := occ2_le_5 B L hL
    omega
  refine ⟨?_, ?_, ?_⟩
  · unfold tLine2
    simp only [← sumNat_add]
    calc sumNat allLine2 (fun L => b2n (occ2 B L == 1) + b2n (occ2 B L == 2) +
            b2n (occ2 B L == 3) + b2n (occ2 B L == 4) + b2n (occ2 B L == 5))
        = sumNat allLine2 (fun _ => 1) := by
          refine sumNat_congr allLine2 _ _ (fun L hL => ?_)
          rcases hrange L hL with h | h | h | h | h <;> simp [h, b2n]
      _ = 30 := by rw [sumNat_const, ag25_allLine2_len, Nat.mul_one]
  · rw [← sum_occ2 B]
    unfold tLine2
    simp only [← sumNat_mul_left, ← sumNat_add]
    refine sumNat_congr allLine2 _ _ (fun L hL => ?_)
    rcases hrange L hL with h | h | h | h | h <;> simp [h, b2n]
  · rw [← sum_occ2_pairs B]
    unfold tLine2
    simp only [← sumNat_mul_left, ← sumNat_add]
    refine sumNat_congr allLine2 _ _ (fun L hL => ?_)
    rcases hrange L hL with h | h | h | h | h <;> simp [h, b2n]

/-! ### Concrete Parity & Even/Odd Line-Degree Data in `AG(2, 5)` -/

def isEvenLine (B : Pt2 → Bool) (L : Line2) : Bool :=
  (occ2 B L == 2) || (occ2 B L == 4)

def degEven (B : Pt2 → Bool) (p : Pt2) : Nat :=
  sumNat allLine2 (fun L => b2n (onLine2 p L && isEvenLine B L))

theorem sum_parallel_class (B : Pt2 → Bool) (d : Fin 6) (hd : d ∈ allDir2) :
    sumNat allF5 (fun c => occ2 B (d, c)) = count2 B := by
  unfold occ2 count2
  rw [sumNat_swap]
  refine sumNat_congr allPt2 _ _ (fun p hp => ?_)
  have h1 : sumNat allF5 (fun c => b2n (onLine2 p (d, c))) = 1 := by
    have := List.all_eq_true.mp (List.all_eq_true.mp ag25_parallel_partition d hd) p hp
    simpa using this
  calc sumNat allF5 (fun c => b2n (B p && onLine2 p (d, c)))
      = sumNat allF5 (fun c => b2n (B p) * b2n (onLine2 p (d, c))) :=
        sumNat_congr allF5 _ _ (fun c _ => b2n_and _ _)
    _ = b2n (B p) * sumNat allF5 (fun c => b2n (onLine2 p (d, c))) := sumNat_mul_left _ _ _
    _ = b2n (B p) := by rw [h1, Nat.mul_one]

/-- Every parallel class has at least one line whose occupancy has the same parity as `count2 B`. -/
theorem exists_parity_in_class {B : Pt2 → Bool} (d : Fin 6) (hd : d ∈ allDir2) :
    1 ≤ sumNat allF5 (fun c => b2n (occ2 B (d, c) % 2 == count2 B % 2)) := by
  have hsum := sum_parallel_class B d hd
  have hmod : ∀ (xs : List F5) (f : F5 → Nat),
      (∀ c ∈ xs, f c % 2 ≠ count2 B % 2) →
      sumNat xs f % 2 = (xs.length * (1 - count2 B % 2)) % 2 := by
    intro xs f hall
    induction xs with
    | nil => simp [sumNat]
    | cons x xs ih =>
      rw [sumNat_cons, List.length_cons, Nat.succ_mul]
      have hx := hall x (List.mem_cons_self ..)
      have hrest := ih (fun y hy => hall y (List.mem_cons_of_mem x hy))
      omega
  by_cases h0 : sumNat allF5 (fun c => b2n (occ2 B (d, c) % 2 == count2 B % 2)) = 0
  · exfalso
    have hall : ∀ c ∈ allF5, occ2 B (d, c) % 2 ≠ count2 B % 2 := by
      intro c hc heq
      have hle : b2n (occ2 B (d, c) % 2 == count2 B % 2) ≤
          sumNat allF5 (fun c => b2n (occ2 B (d, c) % 2 == count2 B % 2)) := by
        have hmem_le : ∀ xs (f : F5 → Nat) a, a ∈ xs → f a ≤ sumNat xs f := by
          intro xs f a ha
          induction xs with
          | nil => cases ha
          | cons y ys ih =>
            rw [sumNat_cons]
            cases ha with
            | head => omega
            | tail _ ht => have := ih ht; omega
        exact hmem_le allF5 (fun c => b2n (occ2 B (d, c) % 2 == count2 B % 2)) c hc
      rw [heq, beq_self_eq_true, h0] at hle
      exact absurd hle (by decide)
    have hm := hmod allF5 (fun c => occ2 B (d, c)) hall
    rw [hsum] at hm
    have hlen : allF5.length = 5 := by decide
    rw [hlen] at hm
    omega
  · omega

/-- Sum of occupancies of the 6 lines through a fixed point `p` is `count2 B + 5 * b2n (B p)`. -/
theorem sum_occ_through_point (B : Pt2 → Bool) (p : Pt2) :
    sumNat allLine2 (fun L => b2n (onLine2 p L) * occ2 B L) = count2 B + 5 * b2n (B p) := by
  have hp := mem_allPt2 p
  unfold occ2
  have h1 : sumNat allLine2 (fun L => b2n (onLine2 p L) * sumNat allPt2 (fun q => b2n (B q && onLine2 q L))) =
      sumNat allLine2 (fun L => sumNat allPt2 (fun q => b2n (B q) * b2n (onLine2 p L && onLine2 q L))) := by
    refine sumNat_congr allLine2 _ _ (fun L _ => ?_)
    rw [← sumNat_mul_left]
    refine sumNat_congr allPt2 _ _ (fun q _ => ?_)
    cases B q <;> cases onLine2 p L <;> cases onLine2 q L <;> decide
  rw [h1, sumNat_swap]
  have hq : ∀ q ∈ allPt2,
      sumNat allLine2 (fun L => b2n (B q) * b2n (onLine2 p L && onLine2 q L)) =
      b2n (B q) + if p == q then 5 * b2n (B p) else 0 := by
    intro q hq
    rw [sumNat_mul_left]
    have hcnt : sumNat allLine2 (fun L => b2n (onLine2 p L && onLine2 q L)) = if p == q then 6 else 1 := by
      have := List.all_eq_true.mp (List.all_eq_true.mp ag25_pair_lines p hp) q hq
      simpa using this
    rw [hcnt]
    cases hpeq : (p == q)
    · simp
    · have hpq : p = q := eq_of_beq hpeq
      subst hpq; cases B p <;> decide
  rw [sumNat_congr allPt2 _ _ hq, sumNat_add]
  have hdiag : sumNat allPt2 (fun q => if p == q then 5 * b2n (B p) else 0) = 5 * b2n (B p) := by
    have hcheck : allPt2.all (fun p => sumNat allPt2 (fun q => b2n (p == q)) == 1) = true := by decide
    have h1' : sumNat allPt2 (fun q => b2n (p == q)) = 1 := by
      have := List.all_eq_true.mp hcheck p hp; simpa using this
    have heq : sumNat allPt2 (fun q => if p == q then 5 * b2n (B p) else 0) =
        sumNat allPt2 (fun q => (5 * b2n (B p)) * b2n (p == q)) :=
      sumNat_congr allPt2 _ _ (fun q _ => by cases (p == q) <;> simp [b2n])
    rw [heq, sumNat_mul_left, h1', Nat.mul_one]
  rw [hdiag]
  rfl

/-- Parity of `degEven B p`: modulo 2, `degEven B p ≡ (count2 B + b2n (B p)) % 2`! -/
theorem degEven_mod2 {B : Pt2 → Bool} (hB : IsBlocker2 B) (p : Pt2) :
    degEven B p % 2 = (count2 B + b2n (B p)) % 2 := by
  -- Every line through `p` has occupancy in `{1..5}`, so `b2n (onLine2 p L) * occ2 B L`
  -- has the same parity as `b2n (onLine2 p L) - b2n (onLine2 p L && isEvenLine B L)`!
  -- Sum over all 30 lines: `sum (onLine2 p L) = 6 ≡ 0 (mod 2)`, so
  -- `(count2 B + 5 * b2n (B p)) + degEven B p = sum (b2n (onLine2 p L) * (occ2 B L + b2n (isEvenLine B L)))`
  -- Wait: for EVERY `L`, `occ2 B L + b2n (isEvenLine B L)` is ODD (`1+0=1, 2+1=3, 3+0=3, 4+1=5, 5+0=5`),
  -- so `b2n (onLine2 p L) * (occ2 B L + b2n (isEvenLine B L)) ≡ b2n (onLine2 p L) (mod 2)`!
  -- Summing over all 30 lines gives `6 ≡ 0 (mod 2)`!
  have hsum_even : (sumNat allLine2 (fun L => b2n (onLine2 p L) * occ2 B L) + degEven B p) % 2 = 0 := by
    unfold degEven
    rw [← sumNat_add]
    have h6 : sumNat allLine2 (fun L => b2n (onLine2 p L)) = 6 := by
      have := List.all_eq_true.mp ag25_point_deg p (mem_allPt2 p); simpa using this
    have hmod_eq : ∀ xs : List Line2, (∀ L ∈ xs, L ∈ allLine2) →
        sumNat xs (fun L => b2n (onLine2 p L) * occ2 B L + b2n (onLine2 p L && isEvenLine B L)) % 2 =
        sumNat xs (fun L => b2n (onLine2 p L)) % 2 := by
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons L Ls ih =>
        rw [sumNat_cons, sumNat_cons]
        have hL := hxs L (List.mem_cons_self ..)
        have h1 := hB L
        have h5 := occ2_le_5 B L hL
        have hrest := ih (fun M hM => hxs M (List.mem_cons_of_mem L hM))
        have hterm : (b2n (onLine2 p L) * occ2 B L + b2n (onLine2 p L && isEvenLine B L)) % 2 =
            b2n (onLine2 p L) % 2 := by
          cases onLine2 p L
          · simp [b2n]
          · simp only [b2n, Bool.true_and]
            unfold isEvenLine
            have hc : occ2 B L = 1 ∨ occ2 B L = 2 ∨ occ2 B L = 3 ∨ occ2 B L = 4 ∨ occ2 B L = 5 := by omega
            rcases hc with h | h | h | h | h <;> simp [h]
        omega
    rw [hmod_eq allLine2 (fun _ h => h), h6]
  rw [sum_occ_through_point B p] at hsum_even
  omega

/-- Concrete `EvenData` bound (discharging `Pencil54.EvenData` directly on `Fin 5 × Fin 5`!):
    when `count2 B` is even, `6 ≤ t₂ + t₄` and `9*t₂ + 13*t₄ ≤ 3*s + (t₂ + t₄)*(t₂ + t₄ - 1)`. -/
theorem blocker2_evenData {B : Pt2 → Bool} (hB : IsBlocker2 B) (heven : count2 B % 2 = 0) :
    6 ≤ tLine2 B 2 + tLine2 B 4 ∧
    9 * tLine2 B 2 + 13 * tLine2 B 4 ≤
      3 * count2 B + (tLine2 B 2 + tLine2 B 4) * (tLine2 B 2 + tLine2 B 4 - 1) := by
  have hrange : ∀ L ∈ allLine2, occ2 B L = 1 ∨ occ2 B L = 2 ∨ occ2 B L = 3 ∨ occ2 B L = 4 ∨ occ2 B L = 5 := by
    intro L hL; have := hB L; have := occ2_le_5 B L hL; omega
  have hE_eq : tLine2 B 2 + tLine2 B 4 = sumNat allLine2 (fun L => b2n (isEvenLine B L)) := by
    unfold tLine2; rw [← sumNat_add]
    refine sumNat_congr allLine2 _ _ (fun L hL => ?_)
    unfold isEvenLine
    rcases hrange L hL with h | h | h | h | h <;> simp [h, b2n]
  -- Part 1: `6 ≤ t₂ + t₄` (at least 1 even line in each of the 6 parallel classes!)
  have hge6 : 6 ≤ tLine2 B 2 + tLine2 B 4 := by
    rw [hE_eq]
    have hflat : sumNat allLine2 (fun L => b2n (isEvenLine B L)) =
        sumNat allDir2 (fun d => sumNat allF5 (fun c => b2n (isEvenLine B (d, c)))) := by
      unfold allLine2
      rw [sumNat_flatMap]
      exact sumNat_congr allDir2 _ _ (fun d _ => sumNat_map allF5 _ _)
    rw [hflat]
    calc 6 = sumNat allDir2 (fun _ => 1) := by decide
      _ ≤ sumNat allDir2 (fun d => sumNat allF5 (fun c => b2n (isEvenLine B (d, c)))) := by
          refine sumNat_le allDir2 _ _ (fun d hd => ?_)
          have hp := exists_parity_in_class (B := B) d hd
          refine Nat.le_trans hp (sumNat_le allF5 _ _ (fun c _ => ?_))
          have h1 := hB (d, c)
          have h5 := occ2_le_5 B (d, c) (mem_allLine2 (d, c))
          rw [heven]
          unfold isEvenLine
          have hc : occ2 B (d, c) = 1 ∨ occ2 B (d, c) = 2 ∨ occ2 B (d, c) = 3 ∨
              occ2 B (d, c) = 4 ∨ occ2 B (d, c) = 5 := by omega
          rcases hc with h | h | h | h | h <;> simp [h, b2n]
  -- Part 2: Double-count ordered pairs of distinct even lines meeting at a point `p`:
  -- `∑_p degEven(p) * (degEven(p) - 1) ≤ (t₂ + t₄) * (t₂ + t₄ - 1)`!
  have hpair_le : sumNat allPt2 (fun p => degEven B p * (degEven B p - 1)) ≤
      (tLine2 B 2 + tLine2 B 4) * (tLine2 B 2 + tLine2 B 4 - 1) := by
    have hE_sum : sumNat allPt2 (fun p => degEven B p * (degEven B p - 1)) =
        sumNat allLine2 (fun L1 => sumNat allLine2 (fun L2 =>
          if L1 == L2 then 0 else
            b2n (isEvenLine B L1) * b2n (isEvenLine B L2) *
            sumNat allPt2 (fun p => b2n (onLine2 p L1 && onLine2 p L2)))) := by
      have hpt : ∀ p ∈ allPt2, degEven B p * (degEven B p - 1) =
          sumNat allLine2 (fun L1 => sumNat allLine2 (fun L2 =>
            if L1 == L2 then 0 else
              b2n (isEvenLine B L1) * b2n (isEvenLine B L2) * b2n (onLine2 p L1 && onLine2 p L2))) := by
        intro p _
        -- `k*(k-1) + k = k^2`: prove `degEven^2 = degEven + off-diag sum`!
        have hsq : degEven B p * degEven B p =
            sumNat allLine2 (fun L1 => sumNat allLine2 (fun L2 =>
              b2n (onLine2 p L1 && isEvenLine B L1) * b2n (onLine2 p L2 && isEvenLine B L2))) := by
          unfold degEven
          exact sumNat_sq allLine2 _
        have hsplit : sumNat allLine2 (fun L1 => sumNat allLine2 (fun L2 =>
              b2n (onLine2 p L1 && isEvenLine B L1) * b2n (onLine2 p L2 && isEvenLine B L2))) =
            sumNat allLine2 (fun L1 => sumNat allLine2 (fun L2 =>
              if L1 == L2 then 0 else
                b2n (isEvenLine B L1) * b2n (isEvenLine B L2) * b2n (onLine2 p L1 && onLine2 p L2))) +
            degEven B p := by
          unfold degEven
          rw [← sumNat_add]
          refine sumNat_congr allLine2 _ _ (fun L1 hL1 => ?_)
          have hdiag1 : sumNat allLine2 (fun L2 => b2n (L1 == L2)) = 1 := by
            have hc : allLine2.all (fun L1 => sumNat allLine2 (fun L2 => b2n (L1 == L2)) == 1) = true := by decide
            have := List.all_eq_true.mp hc L1 hL1; simpa using this
          have hd : b2n (onLine2 p L1 && isEvenLine B L1) =
              sumNat allLine2 (fun L2 => if L1 == L2 then b2n (onLine2 p L1 && isEvenLine B L1) else 0) := by
            have he : sumNat allLine2 (fun L2 => if L1 == L2 then b2n (onLine2 p L1 && isEvenLine B L1) else 0) =
                sumNat allLine2 (fun L2 => b2n (onLine2 p L1 && isEvenLine B L1) * b2n (L1 == L2)) :=
              sumNat_congr allLine2 _ _ (fun L2 _ => by cases (L1 == L2) <;> simp [b2n])
            rw [he, sumNat_mul_left, hdiag1, Nat.mul_one]
          conv => rhs; rw [hd]
          rw [← sumNat_add]
          refine sumNat_congr allLine2 _ _ (fun L2 _ => ?_)
          cases heq : (L1 == L2)
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            cases onLine2 p L1 <;> cases isEvenLine B L1 <;> cases onLine2 p L2 <;> cases isEvenLine B L2 <;> decide
          · have hll : L1 = L2 := eq_of_beq heq
            subst hll
            simp only [↓reduceIte, Nat.zero_add]
            cases onLine2 p L1 <;> cases isEvenLine B L1 <;> decide
        have hk : degEven B p * (degEven B p - 1) + degEven B p = degEven B p * degEven B p := by
          cases h : degEven B p with
          | zero => simp
          | succ k => rw [Nat.succ_sub_one, Nat.mul_succ]
        omega
      rw [sumNat_congr allPt2 _ _ hpt, sumNat_swap]
      refine sumNat_congr allLine2 _ _ (fun L1 _ => ?_)
      rw [sumNat_swap]
      refine sumNat_congr allLine2 _ _ (fun L2 _ => ?_)
      cases (L1 == L2)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [sumNat_mul_left]
      · simp only [↓reduceIte, sumNat_const, Nat.mul_zero]
    rw [hE_sum]
    have hbound : sumNat allLine2 (fun L1 => sumNat allLine2 (fun L2 =>
        if L1 == L2 then 0 else
          b2n (isEvenLine B L1) * b2n (isEvenLine B L2) *
          sumNat allPt2 (fun p => b2n (onLine2 p L1 && onLine2 p L2)))) ≤
        sumNat allLine2 (fun L1 => sumNat allLine2 (fun L2 =>
          if L1 == L2 then 0 else b2n (isEvenLine B L1) * b2n (isEvenLine B L2))) := by
      refine sumNat_le allLine2 _ _ (fun L1 hL1 => sumNat_le allLine2 _ _ (fun L2 hL2 => ?_))
      cases heq : (L1 == L2)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hmeet : sumNat allPt2 (fun p => b2n (onLine2 p L1 && onLine2 p L2)) ≤ 1 := by
          have := List.all_eq_true.mp (List.all_eq_true.mp ag25_lines_meet_le_one L1 hL1) L2 hL2
          rw [heq] at this
          exact of_decide_eq_true (by simpa using this)
        exact Nat.le_trans (Nat.mul_le_mul_left _ hmeet) (by rw [Nat.mul_one]; exact Nat.le_refl _)
      · exact Nat.le_refl 0
    refine Nat.le_trans hbound ?_
    -- And the RHS equals `E * (E - 1)` where `E = t₂ + t₄`!
    have hE2 : sumNat allLine2 (fun L1 => sumNat allLine2 (fun L2 =>
          if L1 == L2 then 0 else b2n (isEvenLine B L1) * b2n (isEvenLine B L2))) +
        (tLine2 B 2 + tLine2 B 4) = (tLine2 B 2 + tLine2 B 4) * (tLine2 B 2 + tLine2 B 4) := by
      rw [hE_eq]
      have hsq : sumNat allLine2 (fun L => b2n (isEvenLine B L)) *
          sumNat allLine2 (fun L => b2n (isEvenLine B L)) =
          sumNat allLine2 (fun L1 => sumNat allLine2 (fun L2 =>
            b2n (isEvenLine B L1) * b2n (isEvenLine B L2))) :=
        sumNat_sq allLine2 _
      rw [hsq, ← sumNat_add]
      refine sumNat_congr allLine2 _ _ (fun L1 hL1 => ?_)
      have hdiag1 : sumNat allLine2 (fun L2 => b2n (L1 == L2)) = 1 := by
        have hc : allLine2.all (fun L1 => sumNat allLine2 (fun L2 => b2n (L1 == L2)) == 1) = true := by decide
        have := List.all_eq_true.mp hc L1 hL1; simpa using this
      have hd : b2n (isEvenLine B L1) =
          sumNat allLine2 (fun L2 => if L1 == L2 then b2n (isEvenLine B L1) else 0) := by
        have he : sumNat allLine2 (fun L2 => if L1 == L2 then b2n (isEvenLine B L1) else 0) =
            sumNat allLine2 (fun L2 => b2n (isEvenLine B L1) * b2n (L1 == L2)) :=
          sumNat_congr allLine2 _ _ (fun L2 _ => by cases (L1 == L2) <;> simp [b2n])
        rw [he, sumNat_mul_left, hdiag1, Nat.mul_one]
      conv => lhs; arg 2; rw [hd]
      rw [← sumNat_add]
      refine sumNat_congr allLine2 _ _ (fun L2 _ => ?_)
      cases heq : (L1 == L2)
      · simp
      · have hll : L1 = L2 := eq_of_beq heq
        subst hll; cases isEvenLine B L1 <;> decide
    have hEk : (tLine2 B 2 + tLine2 B 4) * (tLine2 B 2 + tLine2 B 4 - 1) + (tLine2 B 2 + tLine2 B 4) =
        (tLine2 B 2 + tLine2 B 4) * (tLine2 B 2 + tLine2 B 4) := by
      cases h : tLine2 B 2 + tLine2 B 4 with
      | zero => simp
      | succ k => rw [Nat.succ_sub_one, Nat.mul_succ]
    omega
  -- Part 3: Pointwise parity lower bound on `degEven B p * (degEven B p - 1)`:
  --   * If `p ∈ B`: `degEven B p` is ODD (`1, 3, 5`), so `degEven*(degEven - 1) + 3 ≥ 3 * degEven`!
  --     (Check: `k=1: 0+3=3 ≥ 3; k=3: 6+3=9 ≥ 9; k=5: 20+3=23 ≥ 15`!)
  --   * If `p ∉ B`: `degEven B p` is EVEN (`0, 2, 4, 6`), so `degEven*(degEven - 1) ≥ degEven`!
  --     (Check: `k=0: 0 ≥ 0; k=2: 2 ≥ 2; k=4: 12 ≥ 4; k=6: 30 ≥ 6`!)
  -- Summing over ALL `p ∈ allPt2`:
  --   `3 * (sum_{p ∈ B} degEven p) + 1 * (sum_{p ∉ B} degEven p) ≤ 3 * s + sum_p degEven*(degEven - 1)`!
  -- And:
  --   * `sum_{p ∈ B} degEven p = 2 * t₂ + 4 * t₄`!
  --   * `sum_{p ∉ B} degEven p = 3 * t₂ + 1 * t₄`!
  -- Therefore: `3*(2*t₂ + 4*t₄) + (3*t₂ + t₄) = 9*t₂ + 13*t₄ ≤ 3*s + (t₂ + t₄)*(t₂ + t₄ - 1)`!!
  have hpt_ineq : ∀ p ∈ allPt2,
      (if B p then 3 * degEven B p else degEven B p) ≤
      3 * b2n (B p) + degEven B p * (degEven B p - 1) := by
    intro p _
    have hpar := degEven_mod2 hB p
    cases hBp : B p
    · rw [hBp] at hpar
      simp only [b2n, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.mul_zero, Nat.zero_add] at hpar ⊢
      have h02 : degEven B p = 0 ∨ 2 ≤ degEven B p := by omega
      rcases h02 with h0 | h2
      · simp [h0]
      · have : 1 ≤ degEven B p - 1 := by omega
        calc degEven B p = degEven B p * 1 := (Nat.mul_one _).symm
          _ ≤ degEven B p * (degEven B p - 1) := Nat.mul_le_mul_left _ this
    · rw [hBp] at hpar
      simp only [b2n, ↓reduceIte, Nat.mul_one] at hpar ⊢
      have h13 : degEven B p = 1 ∨ 3 ≤ degEven B p := by omega
      rcases h13 with h1 | h3
      · simp [h1]
      · have hle : 3 * degEven B p ≤ degEven B p * (degEven B p - 1) + 3 := by
          have : 2 ≤ degEven B p - 1 := by omega
          have hmul : degEven B p * 2 ≤ degEven B p * (degEven B p - 1) := Nat.mul_le_mul_left _ this
          have h3ge : degEven B p = 3 ∨ 4 ≤ degEven B p := by omega
          rcases h3ge with h3' | h4
          · simp [h3']
          · have : 3 ≤ degEven B p - 1 := by omega
            have := Nat.mul_le_mul_left (degEven B p) this
            rw [Nat.mul_comm] at this
            omega
        omega
  have hsum_even_on : sumNat allPt2 (fun p => if B p then 3 * degEven B p else degEven B p) =
      9 * tLine2 B 2 + 13 * tLine2 B 4 := by
    have hrew : ∀ p ∈ allPt2, (if B p then 3 * degEven B p else degEven B p) =
        sumNat allLine2 (fun L => b2n (onLine2 p L && isEvenLine B L) * (1 + 2 * b2n (B p))) := by
      intro p _
      unfold degEven
      cases hBp : B p
      · simp only [Bool.false_eq_true, ↓reduceIte, b2n, Nat.mul_zero, Nat.add_zero, Nat.mul_one]
      · simp only [↓reduceIte, b2n, Nat.mul_one, show 1 + 2 = 3 by decide]
        rw [← sumNat_mul_left]
        refine sumNat_congr allLine2 _ _ (fun L _ => Nat.mul_comm _ _)
    rw [sumNat_congr allPt2 _ _ hrew, sumNat_swap]
    have hline : ∀ L ∈ allLine2,
        sumNat allPt2 (fun p => b2n (onLine2 p L && isEvenLine B L) * (1 + 2 * b2n (B p))) =
        9 * b2n (occ2 B L == 2) + 13 * b2n (occ2 B L == 4) := by
      intro L hL
      have h5 : sumNat allPt2 (fun p => b2n (onLine2 p L)) = 5 := by
        have := List.all_eq_true.mp ag25_line_size L hL; simpa using this
      cases hevL : isEvenLine B L
      · unfold isEvenLine at hevL
        have hne2 : (occ2 B L == 2) = false := by cases h : (occ2 B L == 2) <;> simp_all
        have hne4 : (occ2 B L == 4) = false := by cases h : (occ2 B L == 4) <;> simp_all
        simp [Bool.and_false, b2n, hne2, hne4, sumNat_const]
      · have hsplit : sumNat allPt2 (fun p => b2n (onLine2 p L && true) * (1 + 2 * b2n (B p))) =
            sumNat allPt2 (fun p => b2n (onLine2 p L)) + 2 * occ2 B L := by
          unfold occ2
          rw [← sumNat_mul_left, ← sumNat_add]
          refine sumNat_congr allPt2 _ _ (fun p _ => ?_)
          cases onLine2 p L <;> cases B p <;> decide
        rw [hsplit, h5]
        unfold isEvenLine at hevL
        simp only [Bool.or_eq_true, beq_iff_eq] at hevL
        rcases hevL with h2 | h4
        · rw [h2]; decide
        · rw [h4]; decide
    rw [sumNat_congr allLine2 _ _ hline, sumNat_add, sumNat_mul_left, sumNat_mul_left]
    rfl
  have hcomb := sumNat_le allPt2 _ _ hpt_ineq
  rw [hsum_even_on, sumNat_add, sumNat_mul_left] at hcomb
  exact ⟨hge6, Nat.le_trans hcomb (Nat.add_le_add_left hpair_le _)⟩

/-- Concrete `OddData` bound (discharging `Pencil54.OddData` directly on `Fin 5 × Fin 5`!):
    when `count2 B` is odd, `6 ≤ 30 - t₂ - t₄` and `25 - s ≤ 3 * t₂ + t₄`. -/
theorem blocker2_oddData {B : Pt2 → Bool} (hB : IsBlocker2 B) (hodd : count2 B % 2 = 1) :
    6 ≤ 30 - tLine2 B 2 - tLine2 B 4 ∧
    25 - count2 B ≤ 3 * tLine2 B 2 + tLine2 B 4 := by
  have hrange : ∀ L ∈ allLine2, occ2 B L = 1 ∨ occ2 B L = 2 ∨ occ2 B L = 3 ∨ occ2 B L = 4 ∨ occ2 B L = 5 := by
    intro L hL; have := hB L; have := occ2_le_5 B L hL; omega
  have hmom := blocker2_moments hB
  -- Part 1: `6 ≤ t₁ + t₃ + t₅ = 30 - t₂ - t₄` (at least 1 odd line in each of the 6 parallel classes!)
  have hO_eq : tLine2 B 1 + tLine2 B 3 + tLine2 B 5 = sumNat allLine2 (fun L => b2n (!isEvenLine B L)) := by
    unfold tLine2; simp only [← sumNat_add]
    refine sumNat_congr allLine2 _ _ (fun L hL => ?_)
    unfold isEvenLine
    rcases hrange L hL with h | h | h | h | h <;> simp [h, b2n]
  have hge6 : 6 ≤ 30 - tLine2 B 2 - tLine2 B 4 := by
    have h6_odd : 6 ≤ tLine2 B 1 + tLine2 B 3 + tLine2 B 5 := by
      rw [hO_eq]
      have hflat : sumNat allLine2 (fun L => b2n (!isEvenLine B L)) =
          sumNat allDir2 (fun d => sumNat allF5 (fun c => b2n (!isEvenLine B (d, c)))) := by
        unfold allLine2
        rw [sumNat_flatMap]
        exact sumNat_congr allDir2 _ _ (fun d _ => sumNat_map allF5 _ _)
      rw [hflat]
      calc 6 = sumNat allDir2 (fun _ => 1) := by decide
        _ ≤ sumNat allDir2 (fun d => sumNat allF5 (fun c => b2n (!isEvenLine B (d, c)))) := by
            refine sumNat_le allDir2 _ _ (fun d hd => ?_)
            have hp := exists_parity_in_class (B := B) d hd
            refine Nat.le_trans hp (sumNat_le allF5 _ _ (fun c _ => ?_))
            have h1 := hB (d, c)
            have h5 := occ2_le_5 B (d, c) (mem_allLine2 (d, c))
            rw [hodd]
            unfold isEvenLine
            have hc : occ2 B (d, c) = 1 ∨ occ2 B (d, c) = 2 ∨ occ2 B (d, c) = 3 ∨
                occ2 B (d, c) = 4 ∨ occ2 B (d, c) = 5 := by omega
            rcases hc with h | h | h | h | h <;> simp [h, b2n]
    omega
  -- Part 2: Every `p ∉ B` has `degEven B p % 2 = 1`, hence `1 ≤ degEven B p`!
  -- Summing over `p ∉ B`: `25 - count2 B ≤ sum_{p ∉ B} degEven B p = 3 * t₂ + t₄`!
  have hoff_sum : sumNat allPt2 (fun p => b2n (!B p)) = 25 - count2 B := by
    have htot : sumNat allPt2 (fun p => b2n (!B p)) + count2 B = 25 := by
      unfold count2
      rw [← sumNat_add]
      calc sumNat allPt2 (fun p => b2n (!B p) + b2n (B p))
          = sumNat allPt2 (fun _ => 1) := sumNat_congr allPt2 _ _ (fun p _ => by cases B p <;> decide)
        _ = 25 := by rw [sumNat_const, ag25_allPt2_len, Nat.mul_one]
    omega
  have hoff_deg : sumNat allPt2 (fun p => b2n (!B p) * degEven B p) = 3 * tLine2 B 2 + tLine2 B 4 := by
    have h1 : sumNat allPt2 (fun p => b2n (!B p) * degEven B p) =
        sumNat allPt2 (fun p => sumNat allLine2 (fun L => b2n (!B p) * b2n (onLine2 p L && isEvenLine B L))) :=
      sumNat_congr allPt2 _ _ (fun p _ => (sumNat_mul_left _ _ _).symm)
    rw [h1, sumNat_swap]
    have hL : ∀ L ∈ allLine2,
        sumNat allPt2 (fun p => b2n (!B p) * b2n (onLine2 p L && isEvenLine B L)) =
        3 * b2n (occ2 B L == 2) + b2n (occ2 B L == 4) := by
      intro L hL
      have h5 : sumNat allPt2 (fun p => b2n (onLine2 p L)) = 5 := by
        have := List.all_eq_true.mp ag25_line_size L hL; simpa using this
      cases hevL : isEvenLine B L
      · unfold isEvenLine at hevL
        have hne2 : (occ2 B L == 2) = false := by cases h : (occ2 B L == 2) <;> simp_all
        have hne4 : (occ2 B L == 4) = false := by cases h : (occ2 B L == 4) <;> simp_all
        simp [Bool.and_false, b2n, hne2, hne4, sumNat_const]
      · have hcompl : sumNat allPt2 (fun p => b2n (!B p) * b2n (onLine2 p L && true)) + occ2 B L = 5 := by
          unfold occ2
          rw [← sumNat_add, ← h5]
          refine sumNat_congr allPt2 _ _ (fun p _ => by cases B p <;> cases onLine2 p L <;> decide)
        unfold isEvenLine at hevL
        simp only [Bool.or_eq_true, beq_iff_eq] at hevL
        rcases hevL with h2 | h4
        · rw [h2] at hcompl ⊢
          have hval : 3 * b2n (2 == 2) + b2n (2 == 4) = 3 := by decide
          omega
        · rw [h4] at hcompl ⊢
          have hval : 3 * b2n (4 == 2) + b2n (4 == 4) = 1 := by decide
          omega
    rw [sumNat_congr allLine2 _ _ hL, sumNat_add, sumNat_mul_left]
    rfl
  have hle_off : 25 - count2 B ≤ 3 * tLine2 B 2 + tLine2 B 4 := by
    rw [← hoff_sum, ← hoff_deg]
    refine sumNat_le allPt2 _ _ (fun p _ => ?_)
    cases hBp : B p
    · have hpar := degEven_mod2 hB p
      rw [hBp] at hpar
      simp only [b2n, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.one_mul] at hpar ⊢
      omega
    · simp [b2n]
  exact ⟨hge6, hle_off⟩

/-! ### Concrete Proof of `ag25_blocker_ge_9`: Every Blocker of `AG(2, 5)` Has Size `≥ 9`! -/

/-- Helper: extending any `B : Pt2 → Bool` of size `< 8` by one point increases `count2` by `1`
    while preserving `IsBlocker2`. -/
private theorem exists_extend_to_8 {B : Pt2 → Bool} (hB : IsBlocker2 B) (hle : count2 B ≤ 8) :
    ∃ B' : Pt2 → Bool, IsBlocker2 B' ∧ count2 B' = 8 := by
  generalize hk : 8 - count2 B = k
  induction k generalizing B with
  | zero => exact ⟨B, hB, by omega⟩
  | succ k ih =>
    -- Since `count2 B < 8 < 25`, some point `p₀ ∈ allPt2` has `B p₀ = false`!
    have hex : ∃ p₀ ∈ allPt2, B p₀ = false := by
      have htot : sumNat allPt2 (fun p => b2n (!B p)) + count2 B = 25 := by
        unfold count2; rw [← sumNat_add]
        calc sumNat allPt2 (fun p => b2n (!B p) + b2n (B p))
            = sumNat allPt2 (fun _ => 1) := sumNat_congr allPt2 _ _ (fun p _ => by cases B p <;> decide)
          _ = 25 := by rw [sumNat_const, ag25_allPt2_len, Nat.mul_one]
      have hpos : 0 < sumNat allPt2 (fun p => b2n (!B p)) := by omega
      have hfind : ∀ xs : List Pt2, 0 < sumNat xs (fun p => b2n (!B p)) → ∃ p ∈ xs, B p = false := by
        intro xs hxs
        induction xs with
        | nil => simp [sumNat] at hxs
        | cons x xs ihx =>
          rw [sumNat_cons] at hxs
          cases hBx : B x
          · exact ⟨x, List.mem_cons_self .., hBx⟩
          · have h0 : b2n (!true) = 0 := rfl
            rw [hBx, h0, Nat.zero_add] at hxs
            obtain ⟨y, hy, hBy⟩ := ihx hxs
            exact ⟨y, List.mem_cons_of_mem x hy, hBy⟩
      exact hfind allPt2 hpos
    obtain ⟨p₀, hp₀, hBp₀⟩ := hex
    let B1 : Pt2 → Bool := fun p => if p == p₀ then true else B p
    have hB1_blk : IsBlocker2 B1 := by
      intro L
      have h := hB L
      refine Nat.le_trans h (sumNat_le allPt2 _ _ (fun p _ => ?_))
      unfold B1
      cases (p == p₀) <;> cases B p <;> cases onLine2 p L <;> decide
    have hB1_cnt : count2 B1 = count2 B + 1 := by
      unfold count2
      have hdiag : sumNat allPt2 (fun p => b2n (p == p₀)) = 1 := by
        have hc : allPt2.all (fun p₀ => sumNat allPt2 (fun p => b2n (p == p₀)) == 1) = true := by decide
        have := List.all_eq_true.mp hc p₀ hp₀; simpa using this
      rw [← hdiag, ← sumNat_add]
      refine sumNat_congr allPt2 _ _ (fun p _ => ?_)
      unfold B1
      cases heq : (p == p₀)
      · simp [b2n]
      · have hp : p = p₀ := eq_of_beq heq
        subst hp; simp [hBp₀, b2n]
    exact ih hB1_blk (by omega) (by omega)

/-- **CONCRETE `AG(2, 5)` LOWER BOUND (`|B| ≥ 9`)**:
    Every concrete line-hitting subset `B : Fin 5 × Fin 5 → Bool` has cardinality at least `9`! -/
theorem ag25_blocker_ge_9 {B : Pt2 → Bool} (hB : IsBlocker2 B) : 9 ≤ count2 B := by
  by_cases hge : 9 ≤ count2 B
  · exact hge
  · exfalso
    obtain ⟨B8, hB8, hs8⟩ := exists_extend_to_8 hB (by omega)
    have hmom := blocker2_moments hB8
    have hev := blocker2_evenData hB8 (by omega)
    rw [hs8] at hmom hev
    -- First show `tLine2 B8 5 = 0` (a 5-line leaves 4 parallel lines each needing `≥ 1` point, total `≥ 9 > 8`)!
    have ht5 : tLine2 B8 5 = 0 := by
      by_cases h0 : tLine2 B8 5 = 0
      · exact h0
      · exfalso
        have hex5 : ∃ L ∈ allLine2, occ2 B8 L = 5 := by
          have hpos : 0 < sumNat allLine2 (fun L => b2n (occ2 B8 L == 5)) := by unfold tLine2 at h0; omega
          have hfind : ∀ xs : List Line2, 0 < sumNat xs (fun L => b2n (occ2 B8 L == 5)) → ∃ L ∈ xs, occ2 B8 L = 5 := by
            intro xs hxs
            induction xs with
            | nil => simp [sumNat] at hxs
            | cons x xs ihx =>
              rw [sumNat_cons] at hxs
              cases heq : (occ2 B8 x == 5)
              · have h0 : b2n false = 0 := rfl
                rw [heq, h0, Nat.zero_add] at hxs
                obtain ⟨y, hy, h5y⟩ := ihx hxs
                exact ⟨y, List.mem_cons_of_mem x hy, h5y⟩
              · exact ⟨x, List.mem_cons_self .., of_decide_eq_true (by simpa using heq)⟩
          exact hfind allLine2 hpos
        obtain ⟨⟨d, c₀⟩, _, hocc5⟩ := hex5
        have hd_mem : d ∈ allDir2 := (by decide : ∀ d : Fin 6, d ∈ allDir2) d
        have hcls := sum_parallel_class B8 d hd_mem
        rw [hs8] at hcls
        have hge9 : 9 ≤ sumNat allF5 (fun c => occ2 B8 (d, c)) := by
          have hlow : sumNat allF5 (fun c => if c == c₀ then 5 else 1) ≤
              sumNat allF5 (fun c => occ2 B8 (d, c)) := by
            refine sumNat_le allF5 _ _ (fun c _ => ?_)
            cases hc : (c == c₀)
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact hB8 (d, c)
            · have hceq : c = c₀ := eq_of_beq hc; subst hceq; simp [hocc5]
          have hval : sumNat allF5 (fun c => if c == c₀ then 5 else 1) = 9 :=
            (by decide : ∀ c₀ : F5, sumNat allF5 (fun c => if c == c₀ then 5 else 1) = 9) c₀
          omega
        omega
    -- Next show `tLine2 B8 4 ≤ 2`: from `t1+t2+t3+t4=30`, `t1+2t2+3t3+4t4=48`, `2t2+6t3+12t4=56`:
    -- Notice: `(2t2+6t3+12t4) - 2*(t1+2t2+3t3+4t4) + 2*(t1+t2+t3+t4) = 2*t3 + 6*t4 = 56 - 96 + 60 = 20`,
    -- WAIT: `t3 + 3*t4 = 10` ALREADY gives `t4 ≤ 3`! And if `t4 = 3`: `t3 = 1`, `t2 = 56/2 - 3 - 18 = 7`? No:
    -- `t2 + t4 = 10`? Wait check: `t4 = 3, t3 = 1` => `2*t2 + 6 + 36 = 56 => t2 = 7` => `t1 = 19` =>
    -- `t1 + 2*t2 + 3*t3 + 4*t4 = 19 + 14 + 3 + 12 = 48`!
    -- Why is `t4 = 3` impossible for `s = 8`? Because ANY 3 distinct 4-lines cover at least `4 + 3 + 2 = 9 > 8` points!
    -- Even better: let's prove `t4 ≤ 2` directly by inclusion-exclusion on 3 distinct 4-lines!
    have ht4 : tLine2 B8 4 ≤ 2 := by
      by_cases hle2 : tLine2 B8 4 ≤ 2
      · exact hle2
      · exfalso
        -- Extract 3 distinct lines `L1, L2, L3` with `occ2 B8 = 4`:
        let fours := allLine2.filter (fun L => occ2 B8 L == 4)
        have hlen : fours.length = tLine2 B8 4 := by
          unfold fours tLine2
          have hgen : ∀ xs : List Line2, (xs.filter (fun L => occ2 B8 L == 4)).length =
              sumNat xs (fun L => b2n (occ2 B8 L == 4)) := by
            intro xs
            induction xs with
            | nil => rfl
            | cons x xs ih =>
              rw [List.filter_cons, sumNat_cons]
              cases (occ2 B8 x == 4) <;> simp [b2n, ih] <;> omega
          exact hgen allLine2
        have hnd : fours.Nodup := (by decide : allLine2.Nodup).filter _
        have hlen3 : 3 ≤ fours.length := by omega
        match hf : fours with
        | L1 :: L2 :: L3 :: _ =>
          have h12 : L1 ≠ L2 := by
            have := (List.nodup_cons.mp hnd).1; intro h; subst h; exact this (List.mem_cons_self ..)
          have h13 : L1 ≠ L3 := by
            have := (List.nodup_cons.mp hnd).1; intro h; subst h
            exact this (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          have h23 : L2 ≠ L3 := by
            have := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1; intro h; subst h
            exact this (List.mem_cons_self ..)
          have hmem1 : L1 ∈ fours := by rw [hf]; exact List.mem_cons_self ..
          have hmem2 : L2 ∈ fours := by rw [hf]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
          have hmem3 : L3 ∈ fours := by rw [hf]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          have ho1 : occ2 B8 L1 = 4 := of_decide_eq_true (by simpa using (List.mem_filter.mp hmem1).2)
          have ho2 : occ2 B8 L2 = 4 := of_decide_eq_true (by simpa using (List.mem_filter.mp hmem2).2)
          have ho3 : occ2 B8 L3 = 4 := of_decide_eq_true (by simpa using (List.mem_filter.mp hmem3).2)
          -- Inclusion-exclusion: for every `p ∈ allPt2`,
          -- `b2n(B8 p && on L1) + b2n(B8 p && on L2) + b2n(B8 p && on L3) ≤
          --   b2n(B8 p) + b2n(on L1 && on L2) + b2n(on L1 && on L3) + b2n(on L2 && on L3)`!
          have hpt_ie : ∀ p ∈ allPt2,
              b2n (B8 p && onLine2 p L1) + b2n (B8 p && onLine2 p L2) + b2n (B8 p && onLine2 p L3) ≤
              b2n (B8 p) + b2n (onLine2 p L1 && onLine2 p L2) +
              b2n (onLine2 p L1 && onLine2 p L3) + b2n (onLine2 p L2 && onLine2 p L3) := by
            intro p _
            cases B8 p <;> cases onLine2 p L1 <;> cases onLine2 p L2 <;> cases onLine2 p L3 <;> decide
          have hsum_ie := sumNat_le allPt2 _ _ hpt_ie
          simp only [sumNat_add] at hsum_ie
          have hm12 : sumNat allPt2 (fun p => b2n (onLine2 p L1 && onLine2 p L2)) ≤ 1 := by
            have := List.all_eq_true.mp (List.all_eq_true.mp ag25_lines_meet_le_one L1 (mem_allLine2 L1)) L2 (mem_allLine2 L2)
            have hne : (L1 == L2) = false := beq_false_of_ne h12
            rw [hne] at this; exact of_decide_eq_true (by simpa using this)
          have hm13 : sumNat allPt2 (fun p => b2n (onLine2 p L1 && onLine2 p L3)) ≤ 1 := by
            have := List.all_eq_true.mp (List.all_eq_true.mp ag25_lines_meet_le_one L1 (mem_allLine2 L1)) L3 (mem_allLine2 L3)
            have hne : (L1 == L3) = false := beq_false_of_ne h13
            rw [hne] at this; exact of_decide_eq_true (by simpa using this)
          have hm23 : sumNat allPt2 (fun p => b2n (onLine2 p L2 && onLine2 p L3)) ≤ 1 := by
            have := List.all_eq_true.mp (List.all_eq_true.mp ag25_lines_meet_le_one L2 (mem_allLine2 L2)) L3 (mem_allLine2 L3)
            have hne : (L2 == L3) = false := beq_false_of_ne h23
            rw [hne] at this; exact of_decide_eq_true (by simpa using this)
          change occ2 B8 L1 + occ2 B8 L2 + occ2 B8 L3 ≤ count2 B8 + _ + _ + _ at hsum_ie
          omega
        | [] | [_] | [_, _] => simp at hlen3
    -- Now `t5 = 0`, `t4 ≤ 2`, `t1+t2+t3+t4 = 30`, `t1+2t2+3t3+4t4 = 48`, `2t2+6t3+12t4 = 56`,
    -- `6 ≤ t2 + t4`, `9*t2 + 13*t4 ≤ 24 + (t2 + t4)*(t2 + t4 - 1)` =>
    -- From the 3 moment equations, `t2 + t4 = 2*t4 + 2`? Wait:
    -- `t3 + 3*t4 = 10` => `t3 = 10 - 3*t4`, `2*t2 = 56 - 6*(10-3*t4) - 12*t4 = 6*t4 - 4` => `t2 = 3*t4 - 2`!
    -- So `t2 + t4 = 4*t4 - 2`, and `t4 ≤ 2` + `6 ≤ t2 + t4` FORCES `t4 = 2`, `t2 = 4`, `t2 + t4 = 6`!
    -- Then `9*4 + 13*2 = 62 ≤ 24 + 6*5 = 54` — CONTRADICTION!!
    have h6 : tLine2 B8 2 + tLine2 B8 4 = 6 := by omega
    rw [h6] at hev
    omega

end ConcreteAG35
