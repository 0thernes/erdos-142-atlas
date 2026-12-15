import ConcreteAG35.Affine2D

/-!
# Concrete 3D Finite Geometry `AG(3, 5)` on `Fin 5 × Fin 5 × Fin 5` (Zero-Mathlib, Zero `Classical.choice`)

Constructs the concrete 3-dimensional affine space `AG(3, 5)` (`125` points, `155` planes in
`31` parallel classes of `5`, `775` lines, `4,650` incident line-plane flags) directly on
`Fin 5 × Fin 5 × Fin 5`, proving with ZERO abstract geometry assumptions:

1. Concrete plane bijection `planeIso π : Pt2 → Pt3` and line bijection `lineEmbed π : Line2 → Line3`
   pulling every plane restriction of a concrete 3D blocker `B : Pt3 → Bool` back to a concrete
   2D blocker `restrictPlane B π : Pt2 → Bool` of `AG(2, 5)`, inheriting:
   * `9 ≤ planeSize B π` (`ag25_blocker_ge_9`),
   * exact planar moments `t₁..t₅`,
   * concrete `EvenData` and `OddData` parity bounds.
2. Concrete 6-plane pencil identity for EVERY line `L ∈ allLine3`:
   `∑_{π ∋ L} planeSize B π = count3 B + 5 * occ3 B L`.
3. Concrete singleton-line pencil bound: if plane `π` contains a 1-line, then
   `planeSize B π + 45 ≤ count3 B + 5`.
4. Concrete vanishing of the 4,650-flag double sum:
   `∑_π ∑_{L ⊂ π} (6 * planeSize B π - count3 B - 5 * occ3 B L) * k (occ3 B L) = 0`.
5. **Theorem `ag35_B53_forced_large_plane`**: Every concrete 53-point blocker of `AG(3, 5)`
   contains a plane of size `≥ 16`, forcing its parallel class to have sorted profile
   `(9, 9, 9, 9, 17)` or `(9, 9, 9, 10, 16)` (certified by weight vector `k = (3, 4, 2, -1, -4)`,
   minimum class weight `+73 > 0`).
6. **Theorem `ag35_B54_forced_large_plane`**: Every concrete 54-point blocker of `AG(3, 5)`
   contains a plane of size `≥ 16`, forcing the four profiles `(9,9,9,9,18)`, `(9,9,9,10,17)`,
   `(9,9,9,11,16)`, `(9,9,10,10,16)` (certified by weight vector `k = (6, 9, 7, 0, -7)`,
   minimum class weight `+5 > 0`, discharging EVERY abstract assumption of `Pencil54.lean`!).
-/

namespace ConcreteAG35

/-! ### `Int` Finite-List Sum Helpers & General Bijection Lemma -/

def sumInt {α : Type} (xs : List α) (f : α → Int) : Int :=
  xs.foldl (fun acc x => acc + f x) 0

theorem sumInt_nil {α : Type} (f : α → Int) : sumInt [] f = 0 := rfl

private theorem foldl_add_shift_int {α : Type} (xs : List α) (f : α → Int) (init : Int) :
    xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [ih (init + f x), ih (f x), Int.add_assoc]

theorem sumInt_cons {α : Type} (x : α) (xs : List α) (f : α → Int) :
    sumInt (x :: xs) f = f x + sumInt xs f := by
  unfold sumInt
  simp only [List.foldl_cons, Int.zero_add]
  exact foldl_add_shift_int xs f (f x)

theorem sumInt_add {α : Type} (xs : List α) (f g : α → Int) :
    sumInt xs (fun x => f x + g x) = sumInt xs f + sumInt xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [sumInt_cons, sumInt_cons, sumInt_cons, ih]; omega

theorem sumInt_sub {α : Type} (xs : List α) (f g : α → Int) :
    sumInt xs (fun x => f x - g x) = sumInt xs f - sumInt xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [sumInt_cons, sumInt_cons, sumInt_cons, ih]; omega

theorem sumInt_mul_left {α : Type} (xs : List α) (c : Int) (f : α → Int) :
    sumInt xs (fun x => c * f x) = c * sumInt xs f := by
  induction xs with
  | nil => simp [sumInt]
  | cons x xs ih => rw [sumInt_cons, sumInt_cons, ih, Int.mul_add]

theorem sumInt_mul_right {α : Type} (xs : List α) (f : α → Int) (c : Int) :
    sumInt xs (fun x => f x * c) = sumInt xs f * c := by
  induction xs with
  | nil => simp [sumInt]
  | cons x xs ih => rw [sumInt_cons, sumInt_cons, ih, Int.add_mul]

theorem sumInt_const {α : Type} (xs : List α) (c : Int) :
    sumInt xs (fun _ => c) = (xs.length : Int) * c := by
  induction xs with
  | nil => simp [sumInt]
  | cons x xs ih =>
    rw [sumInt_cons, ih, List.length_cons, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    omega

theorem sumInt_le {α : Type} (xs : List α) (f g : α → Int) (h : ∀ x ∈ xs, f x ≤ g x) :
    sumInt xs f ≤ sumInt xs g := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    rw [sumInt_cons, sumInt_cons]
    exact Int.add_le_add (h x (List.mem_cons_self ..)) (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem sumInt_congr {α : Type} (xs : List α) (f g : α → Int) (h : ∀ x ∈ xs, f x = g x) :
    sumInt xs f = sumInt xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [sumInt_cons, sumInt_cons, h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem sumInt_append {α : Type} (xs ys : List α) (f : α → Int) :
    sumInt (xs ++ ys) f = sumInt xs f + sumInt ys f := by
  induction xs with
  | nil => simp [sumInt]
  | cons x xs ih => rw [List.cons_append, sumInt_cons, sumInt_cons, ih, Int.add_assoc]

theorem sumInt_map {α β : Type} (xs : List α) (g : α → β) (f : β → Int) :
    sumInt (xs.map g) f = sumInt xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, sumInt_cons, sumInt_cons, ih]

theorem sumInt_flatMap {α β : Type} (xs : List α) (g : α → List β) (f : β → Int) :
    sumInt (xs.flatMap g) f = sumInt xs (fun x => sumInt (g x) f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, sumInt_append, sumInt_cons, ih]

theorem sumInt_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Int) :
    sumInt xs (fun x => sumInt ys (fun y => f x y)) =
    sumInt ys (fun y => sumInt xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    rw [sumInt_nil]
    have : sumInt ys (fun _ => (0 : Int)) = 0 := by rw [sumInt_const, Int.mul_zero]
    exact this.symm
  | cons x xs ih =>
    rw [sumInt_cons, ih]
    have : sumInt ys (fun y => sumInt (x :: xs) (fun z => f z y)) =
        sumInt ys (fun y => f x y + sumInt xs (fun z => f z y)) :=
      sumInt_congr ys _ _ (fun y _ => sumInt_cons x xs (fun z => f z y))
    rw [this, sumInt_add]

theorem sumInt_ofNat {α : Type} (xs : List α) (f : α → Nat) :
    sumInt xs (fun x => (f x : Int)) = (sumNat xs f : Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [sumInt_cons, sumNat_cons, ih, Int.natCast_add]

theorem sumNat_single {α : Type} [BEq α] [LawfulBEq α] (xs : List α) (hnd : xs.Nodup)
    (y : α) (hy : y ∈ xs) (c : Nat) :
    sumNat xs (fun x => if x == y then c else 0) = c := by
  induction xs with
  | nil => cases hy
  | cons x xs ih =>
    rw [sumNat_cons]
    have ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    cases hy with
    | head =>
      have hzero : sumNat xs (fun z => if z == y then c else 0) = 0 := by
        calc sumNat xs (fun z => if z == y then c else 0)
            = sumNat xs (fun _ => 0) := by
              refine sumNat_congr xs _ _ (fun z hz => ?_)
              have hne : z ≠ y := fun h => hnot (h ▸ hz)
              simp [beq_false_of_ne hne]
          _ = 0 := by rw [sumNat_const, Nat.mul_zero]
      simp [hzero]
    | tail _ ht =>
      have hne : x ≠ y := fun h => hnot (h ▸ ht)
      rw [beq_false_of_ne hne]
      simp [ih hnd' ht]

theorem sumInt_single {α : Type} [BEq α] [LawfulBEq α] (xs : List α) (hnd : xs.Nodup)
    (y : α) (hy : y ∈ xs) (c : Int) :
    sumInt xs (fun x => if x == y then c else 0) = c := by
  induction xs with
  | nil => cases hy
  | cons x xs ih =>
    rw [sumInt_cons]
    have ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    cases hy with
    | head =>
      have hzero : sumInt xs (fun z => if z == y then c else 0) = 0 := by
        calc sumInt xs (fun z => if z == y then c else 0)
            = sumInt xs (fun _ => (0 : Int)) := by
              refine sumInt_congr xs _ _ (fun z hz => ?_)
              have hne : z ≠ y := fun h => hnot (h ▸ hz)
              simp [beq_false_of_ne hne]
          _ = 0 := by rw [sumInt_const, Int.mul_zero]
      simp [hzero]
    | tail _ ht =>
      have hne : x ≠ y := fun h => hnot (h ▸ ht)
      rw [beq_false_of_ne hne]
      simp [ih hnd' ht]

/-- General finite-list sum bijection (`Nat`) using ONLY `sumNat_swap` + `sumNat_single`. -/
theorem sumNat_bij {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (xs : List α) (ys : List β) (hndx : xs.Nodup) (hndy : ys.Nodup)
    (P : α → Bool) (Q : β → Bool) (toB : α → β) (toA : β → α)
    (f : α → Nat) (g : β → Nat)
    (h1 : ∀ a ∈ xs, P a = true → toB a ∈ ys ∧ Q (toB a) = true ∧ toA (toB a) = a)
    (h2 : ∀ b ∈ ys, Q b = true → toA b ∈ xs ∧ P (toA b) = true ∧ toB (toA b) = b)
    (hfg : ∀ a ∈ xs, P a = true → f a = g (toB a)) :
    sumNat xs (fun a => if P a then f a else 0) =
    sumNat ys (fun b => if Q b then g b else 0) := by
  have hL : sumNat xs (fun a => if P a then f a else 0) =
      sumNat xs (fun a => sumNat ys (fun b => if P a && Q b && (b == toB a) then f a else 0)) := by
    refine sumNat_congr xs _ _ (fun a ha => ?_)
    cases hPa : P a
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
      rw [sumNat_const, Nat.mul_zero]
    · simp only [↓reduceIte, Bool.true_and]
      obtain ⟨hmem, hQ, _⟩ := h1 a ha hPa
      have hrew : sumNat ys (fun b => if Q b && (b == toB a) then f a else 0) =
          sumNat ys (fun b => if b == toB a then f a else 0) := by
        refine sumNat_congr ys _ _ (fun b _ => ?_)
        cases heq : (b == toB a)
        · simp
        · have hb : b = toB a := eq_of_beq heq
          subst hb; simp [hQ]
      rw [hrew, sumNat_single ys hndy (toB a) hmem (f a)]
  have hR : sumNat ys (fun b => if Q b then g b else 0) =
      sumNat ys (fun b => sumNat xs (fun a => if P a && Q b && (b == toB a) then f a else 0)) := by
    refine sumNat_congr ys _ _ (fun b hb => ?_)
    cases hQb : Q b
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_and]
      rw [sumNat_const, Nat.mul_zero]
    · simp only [↓reduceIte, Bool.and_true]
      obtain ⟨hmem, hP, hBA⟩ := h2 b hb hQb
      have hrew : sumNat xs (fun a => if P a && (b == toB a) then f a else 0) =
          sumNat xs (fun a => if a == toA b then g b else 0) := by
        refine sumNat_congr xs _ _ (fun a ha => ?_)
        cases hPa : P a
        · have hne : a ≠ toA b := fun h => by subst h; rw [hP] at hPa; cases hPa
          simp [beq_false_of_ne hne]
        · simp only [Bool.true_and]
          cases heq : (b == toB a)
          · have hne : a ≠ toA b := fun h => by subst h; rw [hBA, beq_self_eq_true] at heq; cases heq
            simp [beq_false_of_ne hne]
          · have hb_eq : b = toB a := eq_of_beq heq
            have ha_eq : a = toA b := by rw [hb_eq]; exact (h1 a ha hPa).2.2.symm
            rw [ha_eq, beq_self_eq_true, hfg (toA b) hmem hP, hBA]
      rw [hrew, sumNat_single xs hndx (toA b) hmem (g b)]
  rw [hL, sumNat_swap, ← hR]

/-- General finite-list sum bijection (`Int`) using ONLY `sumInt_swap` + `sumInt_single`. -/
theorem sumInt_bij {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (xs : List α) (ys : List β) (hndx : xs.Nodup) (hndy : ys.Nodup)
    (P : α → Bool) (Q : β → Bool) (toB : α → β) (toA : β → α)
    (f : α → Int) (g : β → Int)
    (h1 : ∀ a ∈ xs, P a = true → toB a ∈ ys ∧ Q (toB a) = true ∧ toA (toB a) = a)
    (h2 : ∀ b ∈ ys, Q b = true → toA b ∈ xs ∧ P (toA b) = true ∧ toB (toA b) = b)
    (hfg : ∀ a ∈ xs, P a = true → f a = g (toB a)) :
    sumInt xs (fun a => if P a then f a else 0) =
    sumInt ys (fun b => if Q b then g b else 0) := by
  have hL : sumInt xs (fun a => if P a then f a else 0) =
      sumInt xs (fun a => sumInt ys (fun b => if P a && Q b && (b == toB a) then f a else 0)) := by
    refine sumInt_congr xs _ _ (fun a ha => ?_)
    cases hPa : P a
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
      rw [sumInt_const, Int.mul_zero]
    · simp only [↓reduceIte, Bool.true_and]
      obtain ⟨hmem, hQ, _⟩ := h1 a ha hPa
      have hrew : sumInt ys (fun b => if Q b && (b == toB a) then f a else 0) =
          sumInt ys (fun b => if b == toB a then f a else 0) := by
        refine sumInt_congr ys _ _ (fun b _ => ?_)
        cases heq : (b == toB a)
        · simp
        · have hb : b = toB a := eq_of_beq heq
          subst hb; simp [hQ]
      rw [hrew, sumInt_single ys hndy (toB a) hmem (f a)]
  have hR : sumInt ys (fun b => if Q b then g b else 0) =
      sumInt ys (fun b => sumInt xs (fun a => if P a && Q b && (b == toB a) then f a else 0)) := by
    refine sumInt_congr ys _ _ (fun b hb => ?_)
    cases hQb : Q b
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_and]
      rw [sumInt_const, Int.mul_zero]
    · simp only [↓reduceIte, Bool.and_true]
      obtain ⟨hmem, hP, hBA⟩ := h2 b hb hQb
      have hrew : sumInt xs (fun a => if P a && (b == toB a) then f a else 0) =
          sumInt xs (fun a => if a == toA b then g b else 0) := by
        refine sumInt_congr xs _ _ (fun a ha => ?_)
        cases hPa : P a
        · have hne : a ≠ toA b := fun h => by subst h; rw [hP] at hPa; cases hPa
          simp [beq_false_of_ne hne]
        · simp only [Bool.true_and]
          cases heq : (b == toB a)
          · have hne : a ≠ toA b := fun h => by subst h; rw [hBA, beq_self_eq_true] at heq; cases heq
            simp [beq_false_of_ne hne]
          · have hb_eq : b = toB a := eq_of_beq heq
            have ha_eq : a = toA b := by rw [hb_eq]; exact (h1 a ha hPa).2.2.symm
            rw [ha_eq, beq_self_eq_true, hfg (toA b) hmem hP, hBA]
      rw [hrew, sumInt_single xs hndx (toA b) hmem (g b)]
  rw [hL, sumInt_swap, ← hR]

/-! ### Concrete Points, Directions, Planes, and Lines of `AG(3, 5)` -/

abbrev Pt3 := F5 × F5 × F5
abbrev Dir3 := Fin 31
abbrev Plane3 := Dir3 × F5
abbrev Line3 := Dir3 × Pt2

def add3 (p q : Pt3) : Pt3 := (p.1 + q.1, p.2.1 + q.2.1, p.2.2 + q.2.2)
def sub3 (p q : Pt3) : Pt3 := (p.1 - q.1, p.2.1 - q.2.1, p.2.2 - q.2.2)
def dot3 (u v : Pt3) : F5 := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2
def add2 (p q : Pt2) : Pt2 := (p.1 + q.1, p.2 + q.2)
def sub2 (p q : Pt2) : Pt2 := (p.1 - q.1, p.2 - q.2)

def inv5 (x : F5) : F5 :=
  match x.1 with
  | 1 => 1
  | 2 => 3
  | 3 => 2
  | 4 => 4
  | _ => 0

def allDir3 : List Dir3 := List.finRange 31

def allPt3 : List Pt3 :=
  allF5.flatMap (fun x => allF5.flatMap (fun y => allF5.map (fun z => (x, y, z))))

def allPlane3 : List Plane3 :=
  allDir3.flatMap (fun n => allF5.map (fun c => (n, c)))

def allLine3 : List Line3 :=
  allDir3.flatMap (fun d => allPt2.map (fun b => (d, b)))

/-- The `31` canonical projective vectors of `P²(F₅)`:
    * `0` => `(0, 0, 1)`
    * `1 + c` (`c < 5`) => `(0, 1, c)`
    * `6 + 5*b + c` (`b, c < 5`) => `(1, b, c)` -/
def vec3 (i : Dir3) : Pt3 :=
  if i.1 = 0 then (0, 0, 1)
  else if h : i.1 < 6 then
    (0, 1, ⟨i.1 - 1, by omega⟩)
  else
    let k := i.1 - 6
    (1, ⟨k / 5, by omega⟩, ⟨k % 5, by omega⟩)

/-- Canonical projective normalizer `F₅³ \ {0} → P²(F₅)`. -/
def normDir3 (v : Pt3) : Option Dir3 :=
  if v.1.1 ≠ 0 then
    let inv := inv5 v.1
    let b := v.2.1 * inv
    let c := v.2.2 * inv
    some ⟨6 + 5 * b.1 + c.1, by omega⟩
  else if v.2.1.1 ≠ 0 then
    let inv := inv5 v.2.1
    let c := v.2.2 * inv
    some ⟨1 + c.1, by omega⟩
  else if v.2.2.1 ≠ 0 then
    some ⟨0, by decide⟩
  else
    none

/-- Point `p` lies in affine plane `(n, c)` iff `vec3 n · p = c`. -/
def onPlane3 (p : Pt3) (π : Plane3) : Bool :=
  dot3 (vec3 π.1) p == π.2

/-- Linear parameterization of the origin plane `{p | vec3 n · p = 0}`. -/
def planeLin (n : Dir3) (q : Pt2) : Pt3 :=
  let v := vec3 n
  if n.1 = 0 then (q.1, q.2, 0)
  else if n.1 < 6 then (q.1, 0 - v.2.2 * q.2, q.2)
  else (0 - v.2.1 * q.1 - v.2.2 * q.2, q.1, q.2)

/-- Affine shift for plane `(n, c)`. -/
def planeShift (π : Plane3) : Pt3 :=
  if π.1.1 = 0 then (0, 0, π.2)
  else if π.1.1 < 6 then (0, π.2, 0)
  else (π.2, 0, 0)

/-- Concrete affine isomorphism `AG(2, 5) ≃ π ⊂ AG(3, 5)`. -/
def planeIso (π : Plane3) (q : Pt2) : Pt3 :=
  add3 (planeShift π) (planeLin π.1 q)

/-- Inverse coordinate projection `π → AG(2, 5)`. -/
def planeProj (π : Plane3) (p : Pt3) : Pt2 :=
  if π.1.1 = 0 then (p.1, p.2.1)
  else if π.1.1 < 6 then (p.1, p.2.2)
  else (p.2.1, p.2.2)

/-- Linear quotient coordinates modulo `vec3 dir`, uniquely identifying the affine line through `p`. -/
def lineCoord3 (dir : Dir3) (p : Pt3) : Pt2 :=
  let v := vec3 dir
  if dir.1 = 0 then (p.1, p.2.1)
  else if dir.1 < 6 then (p.1, p.2.2 - p.2.1 * v.2.2)
  else (p.2.1 - p.1 * v.2.1, p.2.2 - p.1 * v.2.2)

/-- Canonical base point of line `(dir, (u, w))`. -/
def basePt3 (L : Line3) : Pt3 :=
  if L.1.1 = 0 then (L.2.1, L.2.2, 0)
  else if L.1.1 < 6 then (L.2.1, 0, L.2.2)
  else (0, L.2.1, L.2.2)

/-- Point-line incidence in `AG(3, 5)`. -/
def onLine3 (p : Pt3) (L : Line3) : Bool :=
  lineCoord3 L.1 p == L.2

/-- Line-plane incidence in `AG(3, 5)`: `L ⊂ π` iff `n · v = 0` and `n · basePt3(L) = c`. -/
def lineInPlane (L : Line3) (π : Plane3) : Bool :=
  (dot3 (vec3 π.1) (vec3 L.1) == 0) && (dot3 (vec3 π.1) (basePt3 L) == π.2)

/-! ### Embedding `AG(2, 5)` Lines into Any Plane `π` of `AG(3, 5)` -/

def lineCoord2 (d2 : Fin 6) (q : Pt2) : F5 :=
  let (a, b) := dir2 d2
  a * q.1 + b * q.2

/-- Canonical base point on 2D line `(d2, c2)`. -/
def pt2Base (L2 : Line2) : Pt2 :=
  if L2.1.1 = 1 then (0, L2.2) else (L2.2, 0)

/-- Direction vector of 2D parallel class `d2`. -/
def pt2DirVec (d2 : Fin 6) : Pt2 :=
  let (a, b) := dir2 d2
  if a.1 = 0 then (1, 0) else (0 - b, 1)

/-- 3D direction of the image of 2D line class `d2` inside any plane with normal `n`. -/
def dirEmbed (n : Dir3) (d2 : Fin 6) : Dir3 :=
  (normDir3 (planeLin n (pt2DirVec d2))).getD ⟨0, by decide⟩

/-- Inverse: recover the 2D line class `d2` inside a plane of normal `n` from a 3D line direction `dir3`. -/
def dirProj (n : Dir3) (dir3 : Dir3) : Fin 6 :=
  (allDir2.find? (fun d2 => dirEmbed n d2 == dir3)).getD ⟨0, by decide⟩

/-- Embed a 2D line `L2` of `AG(2, 5)` as a concrete 3D line `lineEmbed π L2` inside plane `π`. -/
def lineEmbed (π : Plane3) (L2 : Line2) : Line3 :=
  let d3 := dirEmbed π.1 L2.1
  (d3, lineCoord3 d3 (planeIso π (pt2Base L2)))

/-- Project a 3D line `L3 ⊂ π` back to its 2D line in `AG(2, 5)`. -/
def lineProj (π : Plane3) (L3 : Line3) : Line2 :=
  let d2 := dirProj π.1 L3.1
  (d2, lineCoord2 d2 (planeProj π (basePt3 L3)))

/-! ### Fast Kernel-Verified Linear-Algebra Lemmas (`≤ 30,000` `Fin 5` ops each!) -/

private theorem nodup_flatMap_pair {α β : Type} (xs : List α) (ys : List β)
    (hx : xs.Nodup) (hy : ys.Nodup) :
    (xs.flatMap (fun a => ys.map (fun b => (a, b)))).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    rw [List.flatMap_cons]
    have ⟨hnot, hx'⟩ := List.nodup_cons.mp hx
    refine List.nodup_append.mpr ⟨?_, ih hx', ?_⟩
    · exact List.pairwise_map.mpr (hy.imp (fun h hEq => h (Prod.mk.inj hEq).2))
    · intro p hp1 q hp2 hEq
      subst hEq
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hp1
      obtain ⟨a', ha', hmem⟩ := List.mem_flatMap.mp hp2
      obtain ⟨b', _, heq⟩ := List.mem_map.mp hmem
      have ha : a = a' := (Prod.mk.inj heq).1.symm
      exact hnot (ha ▸ ha')

theorem allPt2_nodup : allPt2.Nodup := by decide
theorem allLine2_nodup : allLine2.Nodup := by decide
theorem allF5_nodup : allF5.Nodup := by decide
theorem allDir3_nodup : allDir3.Nodup := by decide
theorem allPt3_nodup : allPt3.Nodup := by
  have hfm : ∀ (xs : List F5) (f g : F5 → List Pt3),
      (∀ x ∈ xs, f x = g x) → xs.flatMap f = xs.flatMap g := by
    intro xs f g h
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatMap_cons, List.flatMap_cons, h x (List.mem_cons_self ..),
          ih (fun y hy => h y (List.mem_cons_of_mem x hy))]
  have h : allPt3 = allF5.flatMap (fun x => allPt2.map (fun yz => (x, yz))) := by
    unfold allPt3 allPt2
    refine hfm allF5 _ _ (fun x _ => ?_)
    rw [List.map_flatMap]
    refine hfm allF5 _ _ (fun y _ => ?_)
    rw [List.map_map]; rfl
  rw [h]
  exact nodup_flatMap_pair allF5 allPt2 allF5_nodup allPt2_nodup

theorem allPlane3_nodup : allPlane3.Nodup :=
  nodup_flatMap_pair allDir3 allF5 allDir3_nodup allF5_nodup

theorem allLine3_nodup : allLine3.Nodup :=
  nodup_flatMap_pair allDir3 allPt2 allDir3_nodup allPt2_nodup

theorem mem_allF5 : ∀ c : F5, c ∈ allF5 := by decide
theorem mem_allDir3 : ∀ d : Dir3, d ∈ allDir3 := by decide
theorem mem_allPt3 (p : Pt3) : p ∈ allPt3 := by
  rcases p with ⟨x, y, z⟩
  unfold allPt3
  exact List.mem_flatMap.mpr ⟨x, mem_allF5 x, List.mem_flatMap.mpr ⟨y, mem_allF5 y, List.mem_map.mpr ⟨z, mem_allF5 z, rfl⟩⟩⟩
theorem mem_allPlane3 (π : Plane3) : π ∈ allPlane3 := by
  rcases π with ⟨n, c⟩
  unfold allPlane3
  exact List.mem_flatMap.mpr ⟨n, mem_allDir3 n, List.mem_map.mpr ⟨c, mem_allF5 c, rfl⟩⟩
theorem mem_allLine3 (L : Line3) : L ∈ allLine3 := by
  rcases L with ⟨d, b⟩
  unfold allLine3
  exact List.mem_flatMap.mpr ⟨d, mem_allDir3 d, List.mem_map.mpr ⟨b, mem_allPt2 b, rfl⟩⟩

theorem dot3_add_right (u p q : Pt3) : dot3 u (add3 p q) = dot3 u p + dot3 u q := by
  rcases u with ⟨u1, u2, u3⟩; rcases p with ⟨p1, p2, p3⟩; rcases q with ⟨q1, q2, q3⟩
  unfold dot3 add3
  dsimp only
  have hterm : ∀ a b c : F5, a * (b + c) = a * b + a * c := by decide
  have h6 : ∀ a b c d e f : F5, a + b + (c + d) + (e + f) = a + c + e + (b + d + f) := by decide
  rw [hterm, hterm, hterm, h6]

theorem dot3_sub_right (u p q : Pt3) : dot3 u (sub3 p q) = dot3 u p - dot3 u q := by
  rcases u with ⟨u1, u2, u3⟩; rcases p with ⟨p1, p2, p3⟩; rcases q with ⟨q1, q2, q3⟩
  unfold dot3 sub3
  have hterm : ∀ a b c : F5, a * (b - c) = a * b - a * c := by decide
  have hadd : ∀ a b c d : F5, (a - b) + (c - d) = (a + c) - (b + d) := by decide
  rw [hterm, hterm, hterm, hadd, hadd]

theorem f5_eq_iff_sub_zero : ∀ a b : F5, (a == b) = (a - b == 0) := by decide
theorem pt2_eq_iff_sub_zero (a b : Pt2) : (a == b) = (sub2 a b == (0, 0)) := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  exact (by decide : ∀ a1 a2 b1 b2 : F5, ((a1, a2) == (b1, b2)) = (sub2 (a1, a2) (b1, b2) == (0, 0))) a1 a2 b1 b2

theorem lineCoord3_add (d : Dir3) (p q : Pt3) :
    lineCoord3 d (add3 p q) = add2 (lineCoord3 d p) (lineCoord3 d q) := by
  unfold lineCoord3 add3 add2
  split
  · rfl
  · split
    · have h : ∀ a b c d e : F5, (a + b) - (c + d) * e = (a - c * e) + (b - d * e) := by decide
      simp [h]
    · have h : ∀ a b c d e : F5, (a + b) - (c + d) * e = (a - c * e) + (b - d * e) := by decide
      simp [h]

theorem lineCoord3_sub (d : Dir3) (p q : Pt3) :
    lineCoord3 d (sub3 p q) = sub2 (lineCoord3 d p) (lineCoord3 d q) := by
  unfold lineCoord3 sub3 sub2
  split
  · rfl
  · split
    · have h : ∀ a b c d e : F5, (a - b) - (c - d) * e = (a - c * e) - (b - d * e) := by decide
      simp [h]
    · have h : ∀ a b c d e : F5, (a - b) - (c - d) * e = (a - c * e) - (b - d * e) := by decide
      simp [h]

theorem planeLin_sub (n : Dir3) (q1 q2 : Pt2) :
    planeLin n (sub2 q1 q2) = sub3 (planeLin n q1) (planeLin n q2) := by
  unfold planeLin sub2 sub3
  split
  · simp
  · split
    · have h : ∀ a b c : F5, 0 - a * (b - c) = (0 - a * b) - (0 - a * c) := by decide
      simp [h]
    · have h : ∀ a b c d e f : F5,
          0 - a * (b - c) - d * (e - f) = (0 - a * b - d * e) - (0 - a * c - d * f) := by decide
      simp [h]

theorem lineCoord2_sub (d2 : Fin 6) (q1 q2 : Pt2) :
    lineCoord2 d2 (sub2 q1 q2) = lineCoord2 d2 q1 - lineCoord2 d2 q2 := by
  unfold lineCoord2 sub2
  have h : ∀ a b c d e f : F5, a * (c - e) + b * (d - f) = (a * c + b * d) - (a * e + b * f) := by decide
  simp [h]

theorem add3_sub3_cancel (s p q : Pt3) : sub3 (add3 s p) (add3 s q) = sub3 p q := by
  rcases s with ⟨s1, s2, s3⟩; rcases p with ⟨p1, p2, p3⟩; rcases q with ⟨q1, q2, q3⟩
  unfold add3 sub3
  have h : ∀ a b c : F5, (a + b) - (a + c) = b - c := by decide
  simp [h]

/-! #### Fast `decide` Incidence Checks (`≤ 30,000` ops each!) -/

theorem planeIso_spec (n : Dir3) (c : F5) (q : Pt2) :
    onPlane3 (planeIso (n, c) q) (n, c) = true ∧
    planeProj (n, c) (planeIso (n, c) q) = q := by
  rcases q with ⟨q1, q2⟩
  exact (by decide : ∀ (n : Dir3) (c q1 q2 : F5),
    onPlane3 (planeIso (n, c) (q1, q2)) (n, c) = true ∧
    planeProj (n, c) (planeIso (n, c) (q1, q2)) = (q1, q2)) n c q1 q2

theorem planeProj_spec (n : Dir3) (c : F5) (p : Pt3) :
    onPlane3 p (n, c) = true → planeIso (n, c) (planeProj (n, c) p) = p := by
  rcases p with ⟨x, y, z⟩
  exact (by decide : ∀ (n : Dir3) (c x y z : F5),
    onPlane3 (x, y, z) (n, c) = true → planeIso (n, c) (planeProj (n, c) (x, y, z)) = (x, y, z)) n c x y z

theorem pt2Base_onLine2 :
    ∀ (d2 : Fin 6) (c2 : F5), onLine2 (pt2Base (d2, c2)) (d2, c2) = true := by decide

theorem lineCoord2_pt2Base :
    ∀ (d2 : Fin 6) (c2 : F5), lineCoord2 d2 (pt2Base (d2, c2)) = c2 := by decide

theorem dirEmbed_proj_spec :
    ∀ (n : Dir3) (d2 : Fin 6),
      dot3 (vec3 n) (vec3 (dirEmbed n d2)) = 0 ∧ dirProj n (dirEmbed n d2) = d2 := by decide

theorem dirProj_embed_spec :
    ∀ (n : Dir3) (d3 : Dir3),
      dot3 (vec3 n) (vec3 d3) = 0 → dirEmbed n (dirProj n d3) = d3 := by decide

theorem lineEmbed_lin_equiv (n : Dir3) (d2 : Fin 6) (q : Pt2) :
    (lineCoord2 d2 q == 0) = (lineCoord3 (dirEmbed n d2) (planeLin n q) == (0, 0)) := by
  rcases q with ⟨q1, q2⟩
  exact (by decide : ∀ (n : Dir3) (d2 : Fin 6) (q1 q2 : F5),
    (lineCoord2 d2 (q1, q2) == 0) = (lineCoord3 (dirEmbed n d2) (planeLin n (q1, q2)) == (0, 0))) n d2 q1 q2

theorem lineEmbed_inPlane :
    ∀ (n : Dir3) (c : F5) (d2 : Fin 6) (c2 : F5),
      lineInPlane (lineEmbed (n, c) (d2, c2)) (n, c) = true := by decide

theorem lineCoord3_basePt3 :
    ∀ (d : Dir3) (u w : F5), lineCoord3 d (basePt3 (d, (u, w))) = (u, w) := by decide

theorem normDir3_dot3_zero (v : Pt3) (n : Dir3) :
    match normDir3 v with
    | none => v = (0, 0, 0)
    | some d => (dot3 (vec3 n) v == 0) = (dot3 (vec3 n) (vec3 d) == 0) := by
  rcases v with ⟨x, y, z⟩
  have hchk : ∀ (x y z : F5) (n : Dir3),
      (match normDir3 (x, y, z) with
       | none => (x, y, z) == (0, 0, 0)
       | some d => (dot3 (vec3 n) (x, y, z) == 0) == (dot3 (vec3 n) (vec3 d) == 0)) = true := by decide
  have h := hchk x y z n
  cases hnd : normDir3 (x, y, z) with
  | none =>
    rw [hnd] at h; exact eq_of_beq h
  | some d =>
    rw [hnd] at h; exact eq_of_beq h

theorem lineCoord3_zero_iff_normDir3 (d : Dir3) (v : Pt3) :
    (lineCoord3 d v == (0, 0)) =
    match normDir3 v with
    | none => true
    | some d' => d' == d := by
  rcases v with ⟨x, y, z⟩
  exact (by decide : ∀ (d : Dir3) (x y z : F5),
    (lineCoord3 d (x, y, z) == (0, 0)) =
    match normDir3 (x, y, z) with
    | none => true
    | some d' => d' == d) d x y z

theorem pencil_normals_count :
    ∀ (d : Dir3),
      sumNat allDir3 (fun n => b2n (dot3 (vec3 n) (vec3 d) == 0)) = 6 := by decide

theorem pencil_normals_pair_count :
    ∀ (d1 d2 : Dir3),
      sumNat allDir3 (fun n => b2n ((dot3 (vec3 n) (vec3 d1) == 0) && (dot3 (vec3 n) (vec3 d2) == 0))) =
      if d1 == d2 then 6 else 1 := by decide

/-! ### Derived Exact Incidence & Bijection Theorems -/

theorem onLine3_planeIso_lineEmbed (π : Plane3) (L2 : Line2) (q : Pt2) :
    onLine3 (planeIso π q) (lineEmbed π L2) = onLine2 q L2 := by
  unfold onLine3 lineEmbed onLine2
  change (lineCoord3 (dirEmbed π.1 L2.1) (planeIso π q) ==
          lineCoord3 (dirEmbed π.1 L2.1) (planeIso π (pt2Base L2))) =
         (lineCoord2 L2.1 q == L2.2)
  rw [pt2_eq_iff_sub_zero, ← lineCoord3_sub]
  unfold planeIso
  rw [add3_sub3_cancel, ← planeLin_sub, ← lineEmbed_lin_equiv π.1 L2.1 (sub2 q (pt2Base L2))]
  rw [lineCoord2_sub, lineCoord2_pt2Base L2.1 L2.2, ← f5_eq_iff_sub_zero]

theorem lineProj_lineEmbed (π : Plane3) (L2 : Line2) :
    lineProj π (lineEmbed π L2) = L2 := by
  rcases π with ⟨n, c⟩
  rcases L2 with ⟨d2, c2⟩
  unfold lineProj lineEmbed
  dsimp only
  have hd : dirProj n (dirEmbed n d2) = d2 := (dirEmbed_proj_spec n d2).2
  rw [hd]
  congr 1
  -- `basePt3 (lineEmbed (n, c) (d2, c2))` lies in `(n, c)` and on `lineEmbed (n, c) (d2, c2)`!
  let L3 := lineEmbed (n, c) (d2, c2)
  have hL3_in : lineInPlane L3 (n, c) = true := lineEmbed_inPlane n c d2 c2
  have hbase_plane : onPlane3 (basePt3 L3) (n, c) = true := by
    unfold onPlane3
    unfold lineInPlane at hL3_in
    exact (Bool.and_eq_true _ _ |>.mp hL3_in).2
  have hbase_line : onLine3 (basePt3 L3) L3 = true := by
    unfold onLine3
    have := lineCoord3_basePt3 L3.1 L3.2.1 L3.2.2
    simp [this]
  let q := planeProj (n, c) (basePt3 L3)
  have hq_iso : planeIso (n, c) q = basePt3 L3 := planeProj_spec n c (basePt3 L3) hbase_plane
  have h2 : onLine2 q (d2, c2) = true := by
    rw [← onLine3_planeIso_lineEmbed (n, c) (d2, c2) q, hq_iso]
    exact hbase_line
  unfold onLine2 at h2
  exact eq_of_beq h2

theorem lineEmbed_lineProj (π : Plane3) (L3 : Line3) (hin : lineInPlane L3 π = true) :
    lineEmbed π (lineProj π L3) = L3 := by
  rcases π with ⟨n, c⟩
  rcases L3 with ⟨d3, b3⟩
  unfold lineInPlane at hin
  have hdot0 : dot3 (vec3 n) (vec3 d3) = 0 := eq_of_beq (Bool.and_eq_true _ _ |>.mp hin).1
  have hbase_pl : onPlane3 (basePt3 (d3, b3)) (n, c) = true := by
    unfold onPlane3; exact (Bool.and_eq_true _ _ |>.mp hin).2
  let d2 := dirProj n d3
  have hd3 : dirEmbed n d2 = d3 := dirProj_embed_spec n d3 hdot0
  let q := planeProj (n, c) (basePt3 (d3, b3))
  have hq_iso : planeIso (n, c) q = basePt3 (d3, b3) := planeProj_spec n c _ hbase_pl
  let L2 : Line2 := (d2, lineCoord2 d2 q)
  have hq_on2 : onLine2 q L2 = true := by
    unfold onLine2 L2; change (lineCoord2 d2 q == lineCoord2 d2 q) = true; exact beq_self_eq_true _
  have hq_on3 : onLine3 (basePt3 (d3, b3)) (lineEmbed (n, c) L2) = true := by
    rw [← hq_iso, onLine3_planeIso_lineEmbed]
    exact hq_on2
  unfold lineProj
  change lineEmbed (n, c) L2 = (d3, b3)
  unfold lineEmbed
  dsimp only [L2]
  rw [hd3]
  congr 1
  unfold onLine3 lineEmbed at hq_on3
  dsimp only [L2] at hq_on3
  rw [hd3, lineCoord3_basePt3 d3 b3.1 b3.2] at hq_on3
  exact (eq_of_beq hq_on3).symm

/-- **Concrete 6-Plane Pencil Incidence Identity** for EVERY line `L` and EVERY point `p` in `AG(3, 5)`:
    the number of planes containing both `L` and `p` is `6` if `p ∈ L`, and `1` if `p ∉ L`! -/
theorem ag35_pencil_incidence (L : Line3) (p : Pt3) :
    sumNat allPlane3 (fun π => b2n (lineInPlane L π && onPlane3 p π)) =
    if onLine3 p L then 6 else 1 := by
  unfold allPlane3
  rw [sumNat_flatMap]
  have hinner : ∀ n ∈ allDir3,
      sumNat (allF5.map (fun c => (n, c))) (fun π => b2n (lineInPlane L π && onPlane3 p π)) =
      b2n ((dot3 (vec3 n) (vec3 L.1) == 0) && (dot3 (vec3 n) (sub3 p (basePt3 L)) == 0)) := by
    intro n _
    rw [sumNat_map]
    cases hd0 : (dot3 (vec3 n) (vec3 L.1) == 0)
    · simp [lineInPlane, hd0, b2n, sumNat_const]
    · simp only [lineInPlane, onPlane3, hd0, Bool.true_and]
      have hrew : sumNat allF5 (fun c => b2n ((dot3 (vec3 n) (basePt3 L) == c) && (dot3 (vec3 n) p == c))) =
          sumNat allF5 (fun c => if c == dot3 (vec3 n) (basePt3 L) then
            b2n (dot3 (vec3 n) p == dot3 (vec3 n) (basePt3 L)) else 0) := by
        refine sumNat_congr allF5 _ _ (fun c _ => ?_)
        cases heq : (c == dot3 (vec3 n) (basePt3 L))
        · have hne : dot3 (vec3 n) (basePt3 L) ≠ c := fun h => by
            rw [h, beq_self_eq_true] at heq; cases heq
          rw [beq_false_of_ne hne]; simp [b2n]
        · have hc : c = dot3 (vec3 n) (basePt3 L) := eq_of_beq heq
          subst hc; simp
      rw [hrew, sumNat_single allF5 allF5_nodup _ (mem_allF5 _) _]
      rw [f5_eq_iff_sub_zero, ← dot3_sub_right]
  rw [sumNat_congr allDir3 _ _ hinner]
  let v := sub3 p (basePt3 L)
  have hon : onLine3 p L = match normDir3 v with | none => true | some d' => d' == L.1 := by
    unfold onLine3
    rw [pt2_eq_iff_sub_zero]
    have hbase : L.2 = lineCoord3 L.1 (basePt3 L) := (lineCoord3_basePt3 L.1 L.2.1 L.2.2).symm
    rw [hbase, ← lineCoord3_sub]
    exact lineCoord3_zero_iff_normDir3 L.1 v
  rw [hon]
  have hnorm := normDir3_dot3_zero v
  cases hnv : normDir3 v with
  | none =>
    have hv0 : v = (0, 0, 0) := by have := hnorm ⟨0, by decide⟩; rw [hnv] at this; exact this
    have hdot0 : ∀ n : Dir3, dot3 (vec3 n) v = 0 := by rw [hv0]; decide
    have hsimp : sumNat allDir3 (fun n => b2n ((dot3 (vec3 n) (vec3 L.1) == 0) && (dot3 (vec3 n) v == 0))) =
        sumNat allDir3 (fun n => b2n (dot3 (vec3 n) (vec3 L.1) == 0)) :=
      sumNat_congr allDir3 _ _ (fun n _ => by rw [hdot0 n, beq_self_eq_true, Bool.and_true])
    rw [hsimp, pencil_normals_count L.1]
    rfl
  | some d' =>
    have hsimp : sumNat allDir3 (fun n => b2n ((dot3 (vec3 n) (vec3 L.1) == 0) && (dot3 (vec3 n) v == 0))) =
        sumNat allDir3 (fun n => b2n ((dot3 (vec3 n) (vec3 L.1) == 0) && (dot3 (vec3 n) (vec3 d') == 0))) := by
      refine sumNat_congr allDir3 _ _ (fun n _ => ?_)
      have hn := hnorm n; rw [hnv] at hn; rw [hn]
    rw [hsimp, pencil_normals_pair_count L.1 d']
    have hsym : (L.1 == d') = (d' == L.1) := by
      cases h : (d' == L.1)
      · have hne : L.1 ≠ d' := fun he => by subst he; rw [beq_self_eq_true] at h; cases h
        exact beq_false_of_ne hne
      · have he : d' = L.1 := eq_of_beq h; subst he; exact beq_self_eq_true _
    rw [hsym]

theorem ag35_planes_through_line (L : Line3) :
    sumNat allPlane3 (fun π => b2n (lineInPlane L π)) = 6 := by
  unfold allPlane3
  rw [sumNat_flatMap]
  have hinner : ∀ n ∈ allDir3,
      sumNat (allF5.map (fun c => (n, c))) (fun π => b2n (lineInPlane L π)) =
      b2n (dot3 (vec3 n) (vec3 L.1) == 0) := by
    intro n _
    rw [sumNat_map]
    cases hd0 : (dot3 (vec3 n) (vec3 L.1) == 0)
    · simp [lineInPlane, hd0, b2n, sumNat_const]
    · simp only [lineInPlane, hd0, Bool.true_and]
      have hrew : sumNat allF5 (fun c => b2n (dot3 (vec3 n) (basePt3 L) == c)) =
          sumNat allF5 (fun c => if c == dot3 (vec3 n) (basePt3 L) then 1 else 0) := by
        refine sumNat_congr allF5 _ _ (fun c _ => ?_)
        cases heq : (c == dot3 (vec3 n) (basePt3 L))
        · have hne : dot3 (vec3 n) (basePt3 L) ≠ c := fun h => by
            rw [h, beq_self_eq_true] at heq; cases heq
          rw [beq_false_of_ne hne]; rfl
        · have hc : c = dot3 (vec3 n) (basePt3 L) := eq_of_beq heq
          subst hc; simp [b2n]
      rw [hrew, sumNat_single allF5 allF5_nodup _ (mem_allF5 _) 1]
      rfl
  rw [sumNat_congr allDir3 _ _ hinner]
  exact pencil_normals_count L.1

/-! ### Concrete Blockers of `AG(3, 5)` and Pullback to `AG(2, 5)` -/

def count3 (B : Pt3 → Bool) : Nat := sumNat allPt3 (fun p => b2n (B p))

def planeSize (B : Pt3 → Bool) (π : Plane3) : Nat :=
  sumNat allPt3 (fun p => b2n (B p && onPlane3 p π))

def occ3 (B : Pt3 → Bool) (L : Line3) : Nat :=
  sumNat allPt3 (fun p => b2n (B p && onLine3 p L))

def IsBlocker3 (B : Pt3 → Bool) : Prop :=
  ∀ L : Line3, 1 ≤ occ3 B L

def restrictPlane (B : Pt3 → Bool) (π : Plane3) : Pt2 → Bool :=
  fun q => B (planeIso π q)

theorem planeSize_eq_count2 (B : Pt3 → Bool) (π : Plane3) :
    planeSize B π = count2 (restrictPlane B π) := by
  unfold planeSize count2 restrictPlane
  have hL : sumNat allPt3 (fun p => b2n (B p && onPlane3 p π)) =
      sumNat allPt3 (fun p => if onPlane3 p π then b2n (B p) else 0) :=
    sumNat_congr allPt3 _ _ (fun p _ => by cases onPlane3 p π <;> simp [b2n])
  have hR : sumNat allPt2 (fun q => b2n (B (planeIso π q))) =
      sumNat allPt2 (fun q => if true then b2n (B (planeIso π q)) else 0) := rfl
  rw [hL, hR]
  symm
  refine sumNat_bij allPt2 allPt3 allPt2_nodup allPt3_nodup
    (fun _ => true) (fun p => onPlane3 p π) (planeIso π) (planeProj π)
    (fun q => b2n (B (planeIso π q))) (fun p => b2n (B p)) ?_ ?_ ?_
  · intro q _ _
    exact ⟨mem_allPt3 _, (planeIso_spec π.1 π.2 q).1, (planeIso_spec π.1 π.2 q).2⟩
  · intro p _ hp
    exact ⟨mem_allPt2 _, rfl, planeProj_spec π.1 π.2 p hp⟩
  · intro _ _ _; rfl

theorem occ3_lineEmbed_eq_occ2 (B : Pt3 → Bool) (π : Plane3) (L2 : Line2) :
    occ3 B (lineEmbed π L2) = occ2 (restrictPlane B π) L2 := by
  unfold occ3 occ2 restrictPlane
  -- Every point on `lineEmbed π L2` lies in `π`!
  have hsub : ∀ p : Pt3, onLine3 p (lineEmbed π L2) = true → onPlane3 p π = true := by
    intro p hp
    have hin := lineEmbed_inPlane π.1 π.2 L2.1 L2.2
    unfold lineInPlane at hin
    have hdot0 : dot3 (vec3 π.1) (vec3 (lineEmbed π L2).1) = 0 :=
      eq_of_beq (Bool.and_eq_true _ _ |>.mp hin).1
    have hbase : dot3 (vec3 π.1) (basePt3 (lineEmbed π L2)) = π.2 :=
      eq_of_beq (Bool.and_eq_true _ _ |>.mp hin).2
    unfold onLine3 at hp
    have hdiff_zero : lineCoord3 (lineEmbed π L2).1 (sub3 p (basePt3 (lineEmbed π L2))) = (0, 0) := by
      rw [lineCoord3_sub, eq_of_beq hp, lineCoord3_basePt3]
      unfold sub2; simp
    have hnorm := lineCoord3_zero_iff_normDir3 (lineEmbed π L2).1 (sub3 p (basePt3 (lineEmbed π L2)))
    rw [hdiff_zero, beq_self_eq_true] at hnorm
    have hd := normDir3_dot3_zero (sub3 p (basePt3 (lineEmbed π L2))) π.1
    have hdot_diff : dot3 (vec3 π.1) (sub3 p (basePt3 (lineEmbed π L2))) = 0 := by
      cases hnv : normDir3 (sub3 p (basePt3 (lineEmbed π L2))) with
      | none =>
        rw [hnv] at hd; dsimp only at hd; rw [hd]
        exact (by decide : ∀ n : Dir3, dot3 (vec3 n) (0, 0, 0) = 0) π.1
      | some d' =>
        rw [hnv] at hnorm hd
        dsimp only at hnorm hd
        have heq : d' = (lineEmbed π L2).1 := eq_of_beq hnorm.symm
        subst heq; rw [hdot0, beq_self_eq_true] at hd
        exact eq_of_beq hd
    rw [dot3_sub_right, hbase] at hdot_diff
    unfold onPlane3
    rw [f5_eq_iff_sub_zero, hdot_diff]
    rfl
  have hL : sumNat allPt3 (fun p => b2n (B p && onLine3 p (lineEmbed π L2))) =
      sumNat allPt3 (fun p => if onPlane3 p π then b2n (B p && onLine3 p (lineEmbed π L2)) else 0) := by
    refine sumNat_congr allPt3 _ _ (fun p _ => ?_)
    cases hon : onLine3 p (lineEmbed π L2)
    · cases onPlane3 p π <;> simp [b2n]
    · rw [hsub p hon]; simp
  have hR : sumNat allPt2 (fun q => b2n (B (planeIso π q) && onLine2 q L2)) =
      sumNat allPt2 (fun q => if true then b2n (B (planeIso π q) && onLine2 q L2) else 0) := rfl
  rw [hL, hR]
  symm
  refine sumNat_bij allPt2 allPt3 allPt2_nodup allPt3_nodup
    (fun _ => true) (fun p => onPlane3 p π) (planeIso π) (planeProj π) _ _ ?_ ?_ ?_
  · intro q _ _
    exact ⟨mem_allPt3 _, (planeIso_spec π.1 π.2 q).1, (planeIso_spec π.1 π.2 q).2⟩
  · intro p _ hp
    exact ⟨mem_allPt2 _, rfl, planeProj_spec π.1 π.2 p hp⟩
  · intro q _ _
    rw [onLine3_planeIso_lineEmbed]

theorem restrictPlane_isBlocker2 {B : Pt3 → Bool} (hB : IsBlocker3 B) (π : Plane3) :
    IsBlocker2 (restrictPlane B π) := by
  intro L2
  rw [← occ3_lineEmbed_eq_occ2 B π L2]
  exact hB (lineEmbed π L2)

/-- Every plane in `AG(3, 5)` contains at least `9` points of any concrete blocker `B`! -/
theorem planeSize_ge_9 {B : Pt3 → Bool} (hB : IsBlocker3 B) (π : Plane3) :
    9 ≤ planeSize B π := by
  rw [planeSize_eq_count2]
  exact ag25_blocker_ge_9 (restrictPlane_isBlocker2 hB π)

/-- Parallel class sum: for every normal `n : Dir3`, the 5 parallel planes partition `AG(3, 5)`. -/
theorem sum_parallel_planes (B : Pt3 → Bool) (n : Dir3) :
    sumNat allF5 (fun c => planeSize B (n, c)) = count3 B := by
  unfold planeSize count3
  rw [sumNat_swap]
  refine sumNat_congr allPt3 _ _ (fun p _ => ?_)
  have hrew : sumNat allF5 (fun c => b2n (B p && onPlane3 p (n, c))) =
      sumNat allF5 (fun c => if c == dot3 (vec3 n) p then b2n (B p) else 0) := by
    refine sumNat_congr allF5 _ _ (fun c _ => ?_)
    unfold onPlane3
    cases heq : (c == dot3 (vec3 n) p)
    · have hne : dot3 (vec3 n) p ≠ c := fun h => by rw [h, beq_self_eq_true] at heq; cases heq
      rw [beq_false_of_ne hne]; simp [b2n]
    · have hc : c = dot3 (vec3 n) p := eq_of_beq heq
      subst hc; simp
  rw [hrew, sumNat_single allF5 allF5_nodup _ (mem_allF5 _) _]

/-- **Concrete 6-Plane Pencil Sum**: for every line `L ∈ allLine3`,
    `∑_{π ∋ L} planeSize B π = count3 B + 5 * occ3 B L`! -/
theorem sum_pencil_planeSize (B : Pt3 → Bool) (L : Line3) :
    sumNat allPlane3 (fun π => if lineInPlane L π then planeSize B π else 0) =
    count3 B + 5 * occ3 B L := by
  have h1 : sumNat allPlane3 (fun π => if lineInPlane L π then planeSize B π else 0) =
      sumNat allPlane3 (fun π => sumNat allPt3 (fun p => b2n (B p) * b2n (lineInPlane L π && onPlane3 p π))) := by
    refine sumNat_congr allPlane3 _ _ (fun π _ => ?_)
    cases hin : lineInPlane L π
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, b2n, Nat.mul_zero]
      rw [sumNat_const, Nat.mul_zero]
    · simp only [↓reduceIte, Bool.true_and]
      unfold planeSize
      exact sumNat_congr allPt3 _ _ (fun p _ => b2n_and _ _)
  rw [h1, sumNat_swap]
  have h2 : sumNat allPt3 (fun p => sumNat allPlane3 (fun π => b2n (B p) * b2n (lineInPlane L π && onPlane3 p π))) =
      sumNat allPt3 (fun p => b2n (B p) + 5 * b2n (B p && onLine3 p L)) := by
    refine sumNat_congr allPt3 _ _ (fun p _ => ?_)
    rw [sumNat_mul_left, ag35_pencil_incidence L p]
    cases B p <;> cases onLine3 p L <;> decide
  rw [h2, sumNat_add, sumNat_mul_left]
  rfl

/-- **Concrete Singleton-Line Pencil Bound**: if plane `π` contains a 1-line (`t₁ > 0`),
    then `planeSize B π + 45 ≤ count3 B + 5`! -/
theorem singleton_pencil_bound {B : Pt3 → Bool} (hB : IsBlocker3 B) (π : Plane3)
    (ht1 : 0 < tLine2 (restrictPlane B π) 1) :
    planeSize B π + 45 ≤ count3 B + 5 := by
  -- Extract a 2D line `L2` in `π` with occupancy `1`:
  have hex : ∃ L2 ∈ allLine2, occ2 (restrictPlane B π) L2 = 1 := by
    have hfind : ∀ xs : List Line2, 0 < sumNat xs (fun L2 => b2n (occ2 (restrictPlane B π) L2 == 1)) →
        ∃ L2 ∈ xs, occ2 (restrictPlane B π) L2 = 1 := by
      intro xs hxs
      induction xs with
      | nil => simp [sumNat] at hxs
      | cons x xs ih =>
        rw [sumNat_cons] at hxs
        cases heq : (occ2 (restrictPlane B π) x == 1)
        · have h0 : b2n false = 0 := rfl
          rw [heq, h0, Nat.zero_add] at hxs
          obtain ⟨y, hy, h1y⟩ := ih hxs
          exact ⟨y, List.mem_cons_of_mem x hy, h1y⟩
        · exact ⟨x, List.mem_cons_self .., eq_of_beq heq⟩
    exact hfind allLine2 ht1
  obtain ⟨L2, _, hocc1⟩ := hex
  let L3 := lineEmbed π L2
  have hL3_in : lineInPlane L3 π = true := lineEmbed_inPlane π.1 π.2 L2.1 L2.2
  have hL3_occ : occ3 B L3 = 1 := by rw [occ3_lineEmbed_eq_occ2, hocc1]
  have hpencil := sum_pencil_planeSize B L3
  rw [hL3_occ] at hpencil
  -- Lower bound each of the other 5 planes through `L3` by `9`, and `π` itself by `planeSize B π`:
  have hlow : sumNat allPlane3 (fun π' => if lineInPlane L3 π' then
        (if π' == π then planeSize B π else 9) else 0) ≤
      sumNat allPlane3 (fun π' => if lineInPlane L3 π' then planeSize B π' else 0) := by
    refine sumNat_le allPlane3 _ _ (fun π' _ => ?_)
    cases lineInPlane L3 π'
    · exact Nat.le_refl 0
    · cases heq : (π' == π)
      · exact planeSize_ge_9 hB π'
      · have hEq : π' = π := eq_of_beq heq; subst hEq; exact Nat.le_refl _
  have hval : sumNat allPlane3 (fun π' => if lineInPlane L3 π' then
        (if π' == π then planeSize B π else 9) else 0) + 9 =
      planeSize B π + 9 * sumNat allPlane3 (fun π' => b2n (lineInPlane L3 π')) := by
    have hsplit : sumNat allPlane3 (fun π' => if lineInPlane L3 π' then
          (if π' == π then planeSize B π else 9) else 0) +
        sumNat allPlane3 (fun π' => if π' == π then 9 else 0) =
        sumNat allPlane3 (fun π' => if π' == π then planeSize B π else 0) +
        sumNat allPlane3 (fun π' => 9 * b2n (lineInPlane L3 π')) := by
      rw [← sumNat_add, ← sumNat_add]
      refine sumNat_congr allPlane3 _ _ (fun π' _ => ?_)
      cases heq : (π' == π)
      · cases lineInPlane L3 π' <;> simp [b2n]
      · have hEq : π' = π := eq_of_beq heq
        subst hEq; rw [hL3_in]; simp [b2n]
    rw [sumNat_single allPlane3 allPlane3_nodup π (mem_allPlane3 π) 9,
        sumNat_single allPlane3 allPlane3_nodup π (mem_allPlane3 π) (planeSize B π),
        sumNat_mul_left] at hsplit
    exact hsplit
  rw [ag35_planes_through_line L3] at hval
  omega

/-! ### Exact Vanishing of the 4,650-Flag Double Sum -/

/-- Weighted plane score for any integer multiplicity weight `k : Nat → Int`. -/
def planeWeight (B0 : Nat) (k : Nat → Int) (s t1 t2 t3 t4 t5 : Nat) : Int :=
  (6 * (s : Int) - (B0 : Int) - 5)  * k 1 * (t1 : Int) +
  (6 * (s : Int) - (B0 : Int) - 10) * k 2 * (t2 : Int) +
  (6 * (s : Int) - (B0 : Int) - 15) * k 3 * (t3 : Int) +
  (6 * (s : Int) - (B0 : Int) - 20) * k 4 * (t4 : Int) +
  (6 * (s : Int) - (B0 : Int) - 25) * k 5 * (t5 : Int)

theorem sum_planeWeight_eq_zero {B : Pt3 → Bool} (hB : IsBlocker3 B) (k : Nat → Int) :
    sumInt allDir3 (fun n => sumInt allF5 (fun c =>
      let Bp := restrictPlane B (n, c)
      planeWeight (count3 B) k (planeSize B (n, c))
        (tLine2 Bp 1) (tLine2 Bp 2) (tLine2 Bp 3) (tLine2 Bp 4) (tLine2 Bp 5))) = 0 := by
  -- Step 1: Identify each plane's `planeWeight` with the sum over lines `L ∈ allLine3` lying in `π`!
  have hplane : ∀ π ∈ allPlane3,
      let Bp := restrictPlane B π
      planeWeight (count3 B) k (planeSize B π)
        (tLine2 Bp 1) (tLine2 Bp 2) (tLine2 Bp 3) (tLine2 Bp 4) (tLine2 Bp 5) =
      sumInt allLine3 (fun L => if lineInPlane L π then
        (6 * (planeSize B π : Int) - (count3 B : Int) - 5 * (occ3 B L : Int)) * k (occ3 B L) else 0) := by
    intro π _
    dsimp only
    let Bp := restrictPlane B π
    have hB2 := restrictPlane_isBlocker2 hB π
    -- Rewrite `planeWeight` as a sum over `L2 ∈ allLine2`:
    have h2D : planeWeight (count3 B) k (planeSize B π)
        (tLine2 Bp 1) (tLine2 Bp 2) (tLine2 Bp 3) (tLine2 Bp 4) (tLine2 Bp 5) =
        sumInt allLine2 (fun L2 =>
          (6 * (planeSize B π : Int) - (count3 B : Int) - 5 * (occ2 Bp L2 : Int)) * k (occ2 Bp L2)) := by
      unfold planeWeight tLine2
      simp only [← sumInt_ofNat, ← sumInt_mul_left, ← sumInt_add]
      refine sumInt_congr allLine2 _ _ (fun L2 hL2 => ?_)
      have h1 : 1 ≤ occ2 Bp L2 := hB2 L2
      have h5 : occ2 Bp L2 ≤ 5 := occ2_le_5 Bp L2 hL2
      have hc : occ2 Bp L2 = 1 ∨ occ2 Bp L2 = 2 ∨ occ2 Bp L2 = 3 ∨ occ2 Bp L2 = 4 ∨ occ2 Bp L2 = 5 := by omega
      rcases hc with h | h | h | h | h <;> simp [h, b2n]
    rw [h2D]
    -- Apply `sumInt_bij` between `allLine2` and `{L ∈ allLine3 | lineInPlane L π}`!
    have hR : sumInt allLine2 (fun L2 =>
          (6 * (planeSize B π : Int) - (count3 B : Int) - 5 * (occ2 Bp L2 : Int)) * k (occ2 Bp L2)) =
        sumInt allLine2 (fun L2 => if true then
          (6 * (planeSize B π : Int) - (count3 B : Int) - 5 * (occ2 Bp L2 : Int)) * k (occ2 Bp L2) else 0) := rfl
    rw [hR]
    refine sumInt_bij allLine2 allLine3 allLine2_nodup allLine3_nodup
      (fun _ => true) (fun L => lineInPlane L π) (lineEmbed π) (lineProj π) _ _ ?_ ?_ ?_
    · intro L2 _ _
      exact ⟨mem_allLine3 _, lineEmbed_inPlane π.1 π.2 L2.1 L2.2, lineProj_lineEmbed π L2⟩
    · intro L3 _ hin
      exact ⟨mem_allLine2 _, rfl, lineEmbed_lineProj π L3 hin⟩
    · intro L2 _ _
      rw [occ3_lineEmbed_eq_occ2]
  -- Step 2: Collapse `allDir3 × allF5` to `allPlane3`, substitute `hplane`, and swap sums!
  let planeScore : Plane3 → Int := fun π =>
    let Bp := restrictPlane B π
    planeWeight (count3 B) k (planeSize B π)
      (tLine2 Bp 1) (tLine2 Bp 2) (tLine2 Bp 3) (tLine2 Bp 4) (tLine2 Bp 5)
  have hflat : sumInt allDir3 (fun n => sumInt allF5 (fun c => planeScore (n, c))) =
      sumInt allPlane3 planeScore := by
    unfold allPlane3
    rw [sumInt_flatMap]
    exact sumInt_congr allDir3 _ _ (fun n _ => (sumInt_map allF5 (fun c => (n, c)) planeScore).symm)
  change sumInt allDir3 (fun n => sumInt allF5 (fun c => planeScore (n, c))) = 0
  rw [hflat, sumInt_congr allPlane3 planeScore _ hplane, sumInt_swap]
  -- Step 3: Every line pencil `L ∈ allLine3` cancels identically to `0`!
  have hzero : ∀ L ∈ allLine3,
      sumInt allPlane3 (fun π => if lineInPlane L π then
        (6 * (planeSize B π : Int) - (count3 B : Int) - 5 * (occ3 B L : Int)) * k (occ3 B L) else 0) = 0 := by
    intro L _
    have hsplit : sumInt allPlane3 (fun π => if lineInPlane L π then
          (6 * (planeSize B π : Int) - (count3 B : Int) - 5 * (occ3 B L : Int)) * k (occ3 B L) else 0) =
        (6 * sumInt allPlane3 (fun π => if lineInPlane L π then (planeSize B π : Int) else 0) -
         ((count3 B : Int) + 5 * (occ3 B L : Int)) *
           sumInt allPlane3 (fun π => (b2n (lineInPlane L π) : Int))) * k (occ3 B L) := by
      rw [← sumInt_mul_left, ← sumInt_mul_left, ← sumInt_sub, ← sumInt_mul_right]
      refine sumInt_congr allPlane3 _ _ (fun π _ => ?_)
      cases lineInPlane L π
      · simp [b2n]
      · simp only [↓reduceIte, b2n, Int.natCast_one, Int.mul_one]
        congr 1; omega
    rw [hsplit]
    have hp1 : sumInt allPlane3 (fun π => if lineInPlane L π then (planeSize B π : Int) else 0) =
        ((count3 B + 5 * occ3 B L : Nat) : Int) := by
      rw [← sum_pencil_planeSize B L, ← sumInt_ofNat]
      refine sumInt_congr allPlane3 _ _ (fun π _ => by cases lineInPlane L π <;> rfl)
    have hp2 : sumInt allPlane3 (fun π => (b2n (lineInPlane L π) : Int)) = 6 := by
      rw [sumInt_ofNat, ag35_planes_through_line L]; rfl
    rw [hp1, hp2]
    have h0 : 6 * ((count3 B + 5 * occ3 B L : Nat) : Int) -
        ((count3 B : Int) + 5 * (occ3 B L : Int)) * 6 = 0 := by omega
    rw [h0, Int.zero_mul]
  rw [sumInt_congr allLine3 _ _ hzero, sumInt_const, Int.mul_zero]

/-! ### Concrete Forced Large Plane for `|B| = 53` (Certifying `k = (3, 4, 2, -1, -4)`) -/

def k53 : Nat → Int
  | 1 => 3
  | 2 => 4
  | 3 => 2
  | 4 => -1
  | 5 => -4
  | _ => 0

def minW53 : Nat → Int
  | 9  => -540
  | 10 => -112
  | 11 => 274
  | 12 => 609
  | 13 => 875
  | 14 => 1410
  | 15 => 1419
  | _  => 0

private def checkPlaneBound (B0 : Nat) (k : Nat → Int) (minW : Nat → Int) : Bool :=
  (List.finRange 7).all fun ds =>
    let s := ds.1 + 9
    (List.finRange 18).all fun t4 =>
      (List.finRange 11).all fun t5 =>
        let rhs2 := s * (s - 1) + 60
        let lhs2 := 12 * s + 6 * t4.1 + 12 * t5.1
        if rhs2 < lhs2 then true
        else if (rhs2 - lhs2) % 2 ≠ 0 then true
        else
          let t3 := (rhs2 - lhs2) / 2
          let rhs1 := 6 * s
          let lhs1 := 30 + 2 * t3 + 3 * t4.1 + 4 * t5.1
          if rhs1 < lhs1 then true
          else
            let t2 := rhs1 - lhs1
            let sum25 := t2 + t3 + t4.1 + t5.1
            if 30 < sum25 then true
            else
              let t1 := 30 - sum25
              let okSing := decide (t1 = 0 ∨ s + 45 ≤ B0 + 5)
              let okPar :=
                if s % 2 == 0 then
                  let E := t2 + t4.1
                  decide (6 ≤ E ∧ 9 * t2 + 13 * t4.1 ≤ 3 * s + E * (E - 1))
                else
                  decide (6 ≤ 30 - t2 - t4.1 ∧ 25 - s ≤ 3 * t2 + t4.1)
              if !(okSing && okPar) then true
              else decide (minW s ≤ planeWeight B0 k s t1 t2 t3 t4.1 t5.1)

private theorem checkPlaneBound_sound (B0 : Nat) (k : Nat → Int) (minW : Nat → Int)
    (hchk : checkPlaneBound B0 k minW = true)
    {s t1 t2 t3 t4 t5 : Nat}
    (hs9 : 9 ≤ s) (hs15 : s ≤ 15)
    (hm1 : t1 + t2 + t3 + t4 + t5 = 30)
    (hm2 : t1 + 2 * t2 + 3 * t3 + 4 * t4 + 5 * t5 = 6 * s)
    (hm3 : 2 * t2 + 6 * t3 + 12 * t4 + 20 * t5 = s * (s - 1))
    (hev : s % 2 = 0 → 6 ≤ t2 + t4 ∧ 9 * t2 + 13 * t4 ≤ 3 * s + (t2 + t4) * (t2 + t4 - 1))
    (hodd : s % 2 = 1 → 6 ≤ 30 - t2 - t4 ∧ 25 - s ≤ 3 * t2 + t4)
    (ht1 : 0 < t1 → s + 45 ≤ B0 + 5) :
    minW s ≤ planeWeight B0 k s t1 t2 t3 t4 t5 := by
  have hs_mul : s * (s - 1) ≤ 210 := by
    have h1 : s - 1 ≤ 14 := by omega
    calc s * (s - 1) ≤ 15 * 14 := Nat.mul_le_mul hs15 h1
      _ = 210 := by decide
  have ht4_lt : t4 < 18 := by omega
  have ht5_lt : t5 < 11 := by omega
  let ds : Fin 7 := ⟨s - 9, by omega⟩
  let f4 : Fin 18 := ⟨t4, ht4_lt⟩
  let f5 : Fin 11 := ⟨t5, ht5_lt⟩
  have h1 := List.all_eq_true.mp hchk ds (List.mem_finRange ds)
  have h2 := List.all_eq_true.mp h1 f4 (List.mem_finRange f4)
  have h3 := List.all_eq_true.mp h2 f5 (List.mem_finRange f5)
  have hds : ds.1 + 9 = s := by dsimp [ds]; omega
  have hf4 : f4.1 = t4 := rfl
  have hf5 : f5.1 = t5 := rfl
  dsimp only at h3
  rw [hds, hf4, hf5] at h3
  have hrhs2 : ¬ (s * (s - 1) + 60 < 12 * s + 6 * t4 + 12 * t5) := by omega
  have hmod2 : ¬ ((s * (s - 1) + 60 - (12 * s + 6 * t4 + 12 * t5)) % 2 ≠ 0) := by omega
  have ht3_eq : (s * (s - 1) + 60 - (12 * s + 6 * t4 + 12 * t5)) / 2 = t3 := by omega
  have hrhs1 : ¬ (6 * s < 30 + 2 * t3 + 3 * t4 + 4 * t5) := by omega
  have ht2_eq : 6 * s - (30 + 2 * t3 + 3 * t4 + 4 * t5) = t2 := by omega
  have hsum25 : ¬ (30 < t2 + t3 + t4 + t5) := by omega
  have ht1_eq : 30 - (t2 + t3 + t4 + t5) = t1 := by omega
  have hsing : decide (t1 = 0 ∨ s + 45 ≤ B0 + 5) = true := by
    refine decide_eq_true ?_
    cases t1 with
    | zero => exact Or.inl rfl
    | succ k => exact Or.inr (ht1 (Nat.succ_pos k))
  have hpar : (if s % 2 == 0 then
      decide (6 ≤ t2 + t4 ∧ 9 * t2 + 13 * t4 ≤ 3 * s + (t2 + t4) * (t2 + t4 - 1))
    else decide (6 ≤ 30 - t2 - t4 ∧ 25 - s ≤ 3 * t2 + t4)) = true := by
    cases hm : (s % 2 == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hne : s % 2 ≠ 0 := fun h => by rw [h] at hm; cases hm
      exact decide_eq_true (hodd (by omega))
    · simp only [↓reduceIte]
      exact decide_eq_true (hev (eq_of_beq hm))
  simp only [hrhs2, hmod2, ht3_eq, hrhs1, ht2_eq, hsum25, ht1_eq, hsing, hpar,
    ↓reduceIte, Bool.and_true, Bool.not_true] at h3
  exact of_decide_eq_true h3

theorem checkPlaneBound_53 : checkPlaneBound 53 k53 minW53 = true := by decide

theorem planeWeight53_ge_minW53 {s t1 t2 t3 t4 t5 : Nat}
    (hs9 : 9 ≤ s) (hs15 : s ≤ 15)
    (hm1 : t1 + t2 + t3 + t4 + t5 = 30)
    (hm2 : t1 + 2 * t2 + 3 * t3 + 4 * t4 + 5 * t5 = 6 * s)
    (hm3 : 2 * t2 + 6 * t3 + 12 * t4 + 20 * t5 = s * (s - 1))
    (hev : s % 2 = 0 → 6 ≤ t2 + t4 ∧ 9 * t2 + 13 * t4 ≤ 3 * s + (t2 + t4) * (t2 + t4 - 1))
    (hodd : s % 2 = 1 → 6 ≤ 30 - t2 - t4 ∧ 25 - s ≤ 3 * t2 + t4)
    (ht1 : 0 < t1 → s + 45 ≤ 53 + 5) :
    minW53 s ≤ planeWeight 53 k53 s t1 t2 t3 t4 t5 :=
  checkPlaneBound_sound 53 k53 minW53 checkPlaneBound_53 hs9 hs15 hm1 hm2 hm3 hev hodd ht1

theorem class_minW53_ge_73 :
    ∀ a b c d e : Fin 7,
      a.1 + b.1 + c.1 + d.1 + e.1 = 8 →
      73 ≤ minW53 (a.1 + 9) + minW53 (b.1 + 9) + minW53 (c.1 + 9) + minW53 (d.1 + 9) + minW53 (e.1 + 9) := by
  decide

/-- **BREAKTHROUGH IV MAIN THEOREM A (`|B| = 53` Concrete Large Plane)**:
    Every concrete 53-point blocker of `AG(3, 5)` on `Fin 5 × Fin 5 × Fin 5` contains a plane of
    size `≥ 16`! (Zero abstract geometry assumptions; zero Mathlib; strictly constructive!) -/
theorem ag35_B53_forced_large_plane {B : Pt3 → Bool} (hB : IsBlocker3 B) (hcnt : count3 B = 53) :
    ∃ (n : Dir3) (c : F5), 16 ≤ planeSize B (n, c) := by
  -- Proof by contradiction (constructively via decidability of finite quantifier over `Fin 31 × Fin 5`!):
  cases hdec : allDir3.any (fun n => allF5.any (fun c => decide (16 ≤ planeSize B (n, c))))
  · exfalso
    have hle15 : ∀ (n : Dir3) (c : F5), planeSize B (n, c) ≤ 15 := by
      intro n c
      have h1 : allF5.any (fun c => decide (16 ≤ planeSize B (n, c))) = false := by
        cases h : allF5.any (fun c => decide (16 ≤ planeSize B (n, c)))
        · rfl
        · have : allDir3.any (fun n => allF5.any (fun c => decide (16 ≤ planeSize B (n, c)))) = true :=
            List.any_eq_true.mpr ⟨n, mem_allDir3 n, h⟩
          rw [this] at hdec; cases hdec
      have h2 : decide (16 ≤ planeSize B (n, c)) = false := by
        cases h : decide (16 ≤ planeSize B (n, c))
        · rfl
        · have : allF5.any (fun c => decide (16 ≤ planeSize B (n, c))) = true :=
            List.any_eq_true.mpr ⟨c, mem_allF5 c, h⟩
          rw [this] at h1; cases h1
      have hnot : ¬ (16 ≤ planeSize B (n, c)) := of_decide_eq_false h2
      omega
    -- Every parallel class `n ∈ allDir3` has total weight `≥ 73`:
    have hcls_ge : ∀ n ∈ allDir3,
        73 ≤ sumInt allF5 (fun c =>
          let Bp := restrictPlane B (n, c)
          planeWeight (count3 B) k53 (planeSize B (n, c))
            (tLine2 Bp 1) (tLine2 Bp 2) (tLine2 Bp 3) (tLine2 Bp 4) (tLine2 Bp 5)) := by
      intro n _
      have hplane_ge : ∀ c ∈ allF5,
          minW53 (planeSize B (n, c)) ≤
          let Bp := restrictPlane B (n, c)
          planeWeight (count3 B) k53 (planeSize B (n, c))
            (tLine2 Bp 1) (tLine2 Bp 2) (tLine2 Bp 3) (tLine2 Bp 4) (tLine2 Bp 5) := by
        intro c _
        dsimp only
        rw [hcnt]
        have hB2 := restrictPlane_isBlocker2 hB (n, c)
        have hs9 := planeSize_ge_9 hB (n, c)
        have hs15 := hle15 n c
        have hmom := blocker2_moments hB2
        rw [← planeSize_eq_count2] at hmom
        refine planeWeight53_ge_minW53 hs9 hs15 hmom.1 hmom.2.1 hmom.2.2 ?_ ?_ ?_
        · intro hev; rw [planeSize_eq_count2] at hev ⊢; exact blocker2_evenData hB2 hev
        · intro hodd; rw [planeSize_eq_count2] at hodd ⊢; exact blocker2_oddData hB2 hodd
        · intro ht1; have := singleton_pencil_bound hB (n, c) ht1; omega
      have hsum_le := sumInt_le allF5 _ _ hplane_ge
      have hpar := sum_parallel_planes B n
      rw [hcnt] at hpar
      -- Expand `allF5 = [0, 1, 2, 3, 4]` and apply `class_minW53_ge_73`!
      have h5 : 73 ≤ sumInt allF5 (fun c => minW53 (planeSize B (n, c))) := by
        unfold allF5 at hpar ⊢
        simp only [sumNat_cons, sumNat_nil, Nat.add_zero] at hpar
        simp only [sumInt_cons, sumInt_nil, Int.add_zero]
        have h0_9 := planeSize_ge_9 hB (n, 0); have h0_15 := hle15 n 0
        have h1_9 := planeSize_ge_9 hB (n, 1); have h1_15 := hle15 n 1
        have h2_9 := planeSize_ge_9 hB (n, 2); have h2_15 := hle15 n 2
        have h3_9 := planeSize_ge_9 hB (n, 3); have h3_15 := hle15 n 3
        have h4_9 := planeSize_ge_9 hB (n, 4); have h4_15 := hle15 n 4
        have hc := class_minW53_ge_73
          ⟨planeSize B (n, 0) - 9, by omega⟩
          ⟨planeSize B (n, 1) - 9, by omega⟩
          ⟨planeSize B (n, 2) - 9, by omega⟩
          ⟨planeSize B (n, 3) - 9, by omega⟩
          ⟨planeSize B (n, 4) - 9, by omega⟩
          (by dsimp only; omega)
        dsimp only at hc
        rw [show planeSize B (n, 0) - 9 + 9 = planeSize B (n, 0) by omega,
            show planeSize B (n, 1) - 9 + 9 = planeSize B (n, 1) by omega,
            show planeSize B (n, 2) - 9 + 9 = planeSize B (n, 2) by omega,
            show planeSize B (n, 3) - 9 + 9 = planeSize B (n, 3) by omega,
            show planeSize B (n, 4) - 9 + 9 = planeSize B (n, 4) by omega] at hc
        omega
      exact Int.le_trans h5 hsum_le
    have htot_ge : 31 * (73 : Int) ≤ sumInt allDir3 (fun n => sumInt allF5 (fun c =>
        let Bp := restrictPlane B (n, c)
        planeWeight (count3 B) k53 (planeSize B (n, c))
          (tLine2 Bp 1) (tLine2 Bp 2) (tLine2 Bp 3) (tLine2 Bp 4) (tLine2 Bp 5))) := by
      have hlen : (allDir3.length : Int) = 31 := by decide
      calc 31 * (73 : Int) = sumInt allDir3 (fun _ => (73 : Int)) := by rw [sumInt_const, hlen]
        _ ≤ _ := sumInt_le allDir3 _ _ hcls_ge
    rw [sum_planeWeight_eq_zero hB k53] at htot_ge
    omega
  · obtain ⟨n, _, hc⟩ := List.any_eq_true.mp hdec
    obtain ⟨c, _, hge⟩ := List.any_eq_true.mp hc
    exact ⟨n, c, of_decide_eq_true hge⟩

/-- **Corollary (`|B| = 53` Canonical 2-Transitive Split)**:
    Every concrete 53-point blocker of `AG(3, 5)` has a parallel class `n : Dir3` and an
    affine reindexing `z ↦ a*z + b` (`a ≠ 0` in `F₅`) placing the large plane at `z = 4`
    and any `10`-plane at `z = 3`, so the 5 slices satisfy:
    `|z=0| = 9`, `|z=1| = 9`, `|z=2| = 9`, `|z=3| ≤ 10`, `16 ≤ |z=4|`, `|z=3| + |z=4| = 26`!
    This matches the EXACT starting hypothesis of the 2,759-pair DRAT certification of `r_5(F₅³) ≤ 71`. -/
theorem ag35_B53_canonical_split {B : Pt3 → Bool} (hB : IsBlocker3 B) (hcnt : count3 B = 53) :
    ∃ (n : Dir3) (a b : F5), a ≠ 0 ∧
      planeSize B (n, b) = 9 ∧
      planeSize B (n, a + b) = 9 ∧
      planeSize B (n, 2 * a + b) = 9 ∧
      (planeSize B (n, 3 * a + b) = 9 ∧ planeSize B (n, 4 * a + b) = 17 ∨
       planeSize B (n, 3 * a + b) = 10 ∧ planeSize B (n, 4 * a + b) = 16) := by
  obtain ⟨n, c4, hc4⟩ := ag35_B53_forced_large_plane hB hcnt
  have hsum := sum_parallel_planes B n
  rw [hcnt] at hsum
  have h9 : ∀ c : F5, 9 ≤ planeSize B (n, c) := fun c => planeSize_ge_9 hB (n, c)
  -- Clean 5-slice classification helper (no deep branching!):
  have hex_c3 : ∃ c3 : F5, c3 ≠ c4 ∧
      (∀ c : F5, c ≠ c4 → c ≠ c3 → planeSize B (n, c) = 9) ∧
      ((planeSize B (n, c3) = 9 ∧ planeSize B (n, c4) = 17) ∨
       (planeSize B (n, c3) = 10 ∧ planeSize B (n, c4) = 16)) := by
    have hsplit_sum : ∀ c : F5,
        sumNat allF5 (fun x => planeSize B (n, x)) =
        planeSize B (n, c) + sumNat (allF5.filter (fun x => x != c)) (fun x => planeSize B (n, x)) := by
      intro c
      have h1 : sumNat allF5 (fun x => planeSize B (n, x)) =
          sumNat allF5 (fun x => (if x == c then planeSize B (n, x) else 0) +
                                 (if x != c then planeSize B (n, x) else 0)) := by
        refine sumNat_congr allF5 _ _ (fun x _ => ?_)
        cases h : (x == c)
        · simp [bne, h]
        · simp [bne, h]
      rw [h1, sumNat_add]
      have hleft : sumNat allF5 (fun x => if x == c then planeSize B (n, x) else 0) = planeSize B (n, c) := by
        have hrew : sumNat allF5 (fun x => if x == c then planeSize B (n, x) else 0) =
            sumNat allF5 (fun x => if x == c then planeSize B (n, c) else 0) :=
          sumNat_congr allF5 _ _ (fun x _ => by
            cases h : (x == c)
            · simp only [Bool.false_eq_true, ↓reduceIte]
            · have hx : x = c := eq_of_beq h; subst hx; rfl)
        rw [hrew, sumNat_single allF5 allF5_nodup c (mem_allF5 c)]
      have hright : ∀ xs : List F5, sumNat xs (fun x => if x != c then planeSize B (n, x) else 0) =
          sumNat (xs.filter (fun x => x != c)) (fun x => planeSize B (n, x)) := by
        intro xs
        induction xs with
        | nil => rfl
        | cons x xs ih =>
          rw [sumNat_cons, List.filter_cons]
          cases h : (x != c)
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, ih]
          · simp only [↓reduceIte, sumNat_cons, ih]
      rw [hleft, hright allF5]
    let rest := allF5.filter (fun x => x != c4)
    have hrest_len : rest.length = 4 := (by decide : ∀ c4 : F5, (allF5.filter (fun x => x != c4)).length = 4) c4
    have hrest_nd : rest.Nodup := allF5_nodup.filter _
    have hrest_sum : planeSize B (n, c4) + sumNat rest (fun x => planeSize B (n, x)) = 53 := by
      rw [← hsplit_sum c4]; exact hsum
    match hrm : rest with
    | [r0, r1, r2, r3] =>
      simp only [sumNat_cons, sumNat_nil, Nat.add_zero] at hrest_sum
      have hr0 := h9 r0; have hr1 := h9 r1; have hr2 := h9 r2; have hr3 := h9 r3
      have hmem : ∀ c : F5, c ≠ c4 → c = r0 ∨ c = r1 ∨ c = r2 ∨ c = r3 := by
        intro c hne
        have hinc : c ∈ rest := List.mem_filter.mpr ⟨mem_allF5 c, by simp [bne, hne]⟩
        rw [hrm] at hinc; simpa using hinc
      have hne4 : ∀ r ∈ [r0, r1, r2, r3], r ≠ c4 := by
        intro r hr
        have hinc : r ∈ rest := by rw [hrm]; exact hr
        have hne_b := (List.mem_filter.mp hinc).2
        intro heq; subst heq; simp at hne_b
      have hpick : ∃ c3 ∈ [r0, r1, r2, r3],
          (∀ r ∈ [r0, r1, r2, r3], r ≠ c3 → planeSize B (n, r) = 9) ∧
          ((planeSize B (n, c3) = 9 ∧ planeSize B (n, c4) = 17) ∨
           (planeSize B (n, c3) = 10 ∧ planeSize B (n, c4) = 16)) := by
        have hnd01 : r0 ≠ r1 := fun h => (List.nodup_cons.mp hrest_nd).1 (h ▸ by simp)
        have hnd02 : r0 ≠ r2 := fun h => (List.nodup_cons.mp hrest_nd).1 (h ▸ by simp)
        have hnd03 : r0 ≠ r3 := fun h => (List.nodup_cons.mp hrest_nd).1 (h ▸ by simp)
        have hnd12 : r1 ≠ r2 := fun h => (List.nodup_cons.mp (List.nodup_cons.mp hrest_nd).2).1 (h ▸ by simp)
        have hnd13 : r1 ≠ r3 := fun h => (List.nodup_cons.mp (List.nodup_cons.mp hrest_nd).2).1 (h ▸ by simp)
        have hnd23 : r2 ≠ r3 := fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hrest_nd).2).2).1 (h ▸ by simp)
        by_cases h0 : planeSize B (n, r0) = 10
        · refine ⟨r0, by simp, ?_, Or.inr ⟨h0, by omega⟩⟩
          intro r hr hne; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | omega
        · by_cases h1 : planeSize B (n, r1) = 10
          · refine ⟨r1, by simp, ?_, Or.inr ⟨h1, by omega⟩⟩
            intro r hr hne; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | omega
          · by_cases h2 : planeSize B (n, r2) = 10
            · refine ⟨r2, by simp, ?_, Or.inr ⟨h2, by omega⟩⟩
              intro r hr hne; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | omega
            · by_cases h3 : planeSize B (n, r3) = 10
              · refine ⟨r3, by simp, ?_, Or.inr ⟨h3, by omega⟩⟩
                intro r hr hne; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | omega
              · refine ⟨r0, by simp, ?_, Or.inl ⟨by omega, by omega⟩⟩
                intro r hr hne; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | omega
      obtain ⟨c3, hc3_mem, hrest9, hpair⟩ := hpick
      refine ⟨c3, hne4 c3 hc3_mem, ?_, hpair⟩
      intro c hc4' hc3'
      have hm := hmem c hc4'
      exact hrest9 c (by simpa using hm) hc3'
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      simp at hrest_len
  obtain ⟨c3, hne, hrest, hpair⟩ := hex_c3
  -- Sharp 2-transitivity of `AGL(1, 5)`: `a = c4 - c3`, `b = c4 - 4*a = c4 + a` maps `3 ↦ c3, 4 ↦ c4`!
  let a : F5 := c4 - c3
  let b : F5 := c4 + a
  have hmap : ∀ c3 c4 : F5, c3 ≠ c4 →
      let a := c4 - c3
      let b := c4 + a
      a ≠ 0 ∧ 3 * a + b = c3 ∧ 4 * a + b = c4 ∧
      b ≠ c4 ∧ b ≠ c3 ∧ (a + b) ≠ c4 ∧ (a + b) ≠ c3 ∧ (2 * a + b) ≠ c4 ∧ (2 * a + b) ≠ c3 := by
    decide
  obtain ⟨ha0, h3eq, h4eq, hb4, hb3, h14, h13, h24, h23⟩ := hmap c3 c4 hne
  refine ⟨n, a, b, ha0, hrest b hb4 hb3, hrest (a + b) h14 h13, hrest (2 * a + b) h24 h23, ?_⟩
  rw [h3eq, h4eq]
  exact hpair

/-! ### Concrete Forced Large Plane for `|B| = 54` (Discharging ALL of `Pencil54.lean`!) -/

def k54 : Nat → Int
  | 1 => 6
  | 2 => 9
  | 3 => 7
  | 4 => 0
  | 5 => -7
  | _ => 0

def minW54 : Nat → Int
  | 9  => -1650
  | 10 => -705
  | 11 => 240
  | 12 => 1185
  | 13 => 2121
  | 14 => 2835
  | 15 => 3770
  | _  => 0

theorem checkPlaneBound_54 : checkPlaneBound 54 k54 minW54 = true := by decide

theorem planeWeight54_ge_minW54 {s t1 t2 t3 t4 t5 : Nat}
    (hs9 : 9 ≤ s) (hs15 : s ≤ 15)
    (hm1 : t1 + t2 + t3 + t4 + t5 = 30)
    (hm2 : t1 + 2 * t2 + 3 * t3 + 4 * t4 + 5 * t5 = 6 * s)
    (hm3 : 2 * t2 + 6 * t3 + 12 * t4 + 20 * t5 = s * (s - 1))
    (hev : s % 2 = 0 → 6 ≤ t2 + t4 ∧ 9 * t2 + 13 * t4 ≤ 3 * s + (t2 + t4) * (t2 + t4 - 1))
    (hodd : s % 2 = 1 → 6 ≤ 30 - t2 - t4 ∧ 25 - s ≤ 3 * t2 + t4)
    (ht1 : 0 < t1 → s + 45 ≤ 54 + 5) :
    minW54 s ≤ planeWeight 54 k54 s t1 t2 t3 t4 t5 :=
  checkPlaneBound_sound 54 k54 minW54 checkPlaneBound_54 hs9 hs15 hm1 hm2 hm3 hev hodd ht1

theorem class_minW54_ge_5 :
    ∀ a b c d e : Fin 7,
      a.1 + b.1 + c.1 + d.1 + e.1 = 9 →
      5 ≤ minW54 (a.1 + 9) + minW54 (b.1 + 9) + minW54 (c.1 + 9) + minW54 (d.1 + 9) + minW54 (e.1 + 9) := by
  decide

/-- **BREAKTHROUGH IV MAIN THEOREM B (`|B| = 54` Concrete Large Plane)**:
    Every concrete 54-point blocker of `AG(3, 5)` on `Fin 5 × Fin 5 × Fin 5` contains a plane of
    size `≥ 16`! Discharges EVERY abstract assumption of `Pencil54.lean` directly on concrete `Fin 5³`. -/
theorem ag35_B54_forced_large_plane {B : Pt3 → Bool} (hB : IsBlocker3 B) (hcnt : count3 B = 54) :
    ∃ (n : Dir3) (c : F5), 16 ≤ planeSize B (n, c) := by
  cases hdec : allDir3.any (fun n => allF5.any (fun c => decide (16 ≤ planeSize B (n, c))))
  · exfalso
    have hle15 : ∀ (n : Dir3) (c : F5), planeSize B (n, c) ≤ 15 := by
      intro n c
      have h1 : allF5.any (fun c => decide (16 ≤ planeSize B (n, c))) = false := by
        cases h : allF5.any (fun c => decide (16 ≤ planeSize B (n, c)))
        · rfl
        · have : allDir3.any (fun n => allF5.any (fun c => decide (16 ≤ planeSize B (n, c)))) = true :=
            List.any_eq_true.mpr ⟨n, mem_allDir3 n, h⟩
          rw [this] at hdec; cases hdec
      have h2 : decide (16 ≤ planeSize B (n, c)) = false := by
        cases h : decide (16 ≤ planeSize B (n, c))
        · rfl
        · have : allF5.any (fun c => decide (16 ≤ planeSize B (n, c))) = true :=
            List.any_eq_true.mpr ⟨c, mem_allF5 c, h⟩
          rw [this] at h1; cases h1
      have hnot : ¬ (16 ≤ planeSize B (n, c)) := of_decide_eq_false h2
      omega
    have hcls_ge : ∀ n ∈ allDir3,
        5 ≤ sumInt allF5 (fun c =>
          let Bp := restrictPlane B (n, c)
          planeWeight (count3 B) k54 (planeSize B (n, c))
            (tLine2 Bp 1) (tLine2 Bp 2) (tLine2 Bp 3) (tLine2 Bp 4) (tLine2 Bp 5)) := by
      intro n _
      have hplane_ge : ∀ c ∈ allF5,
          minW54 (planeSize B (n, c)) ≤
          let Bp := restrictPlane B (n, c)
          planeWeight (count3 B) k54 (planeSize B (n, c))
            (tLine2 Bp 1) (tLine2 Bp 2) (tLine2 Bp 3) (tLine2 Bp 4) (tLine2 Bp 5) := by
        intro c _
        dsimp only
        rw [hcnt]
        have hB2 := restrictPlane_isBlocker2 hB (n, c)
        have hs9 := planeSize_ge_9 hB (n, c)
        have hs15 := hle15 n c
        have hmom := blocker2_moments hB2
        rw [← planeSize_eq_count2] at hmom
        refine planeWeight54_ge_minW54 hs9 hs15 hmom.1 hmom.2.1 hmom.2.2 ?_ ?_ ?_
        · intro hev; rw [planeSize_eq_count2] at hev ⊢; exact blocker2_evenData hB2 hev
        · intro hodd; rw [planeSize_eq_count2] at hodd ⊢; exact blocker2_oddData hB2 hodd
        · intro ht1; have := singleton_pencil_bound hB (n, c) ht1; omega
      have hsum_le := sumInt_le allF5 _ _ hplane_ge
      have hpar := sum_parallel_planes B n
      rw [hcnt] at hpar
      have h5 : 5 ≤ sumInt allF5 (fun c => minW54 (planeSize B (n, c))) := by
        unfold allF5 at hpar ⊢
        simp only [sumNat_cons, sumNat_nil, Nat.add_zero] at hpar
        simp only [sumInt_cons, sumInt_nil, Int.add_zero]
        have h0_9 := planeSize_ge_9 hB (n, 0); have h0_15 := hle15 n 0
        have h1_9 := planeSize_ge_9 hB (n, 1); have h1_15 := hle15 n 1
        have h2_9 := planeSize_ge_9 hB (n, 2); have h2_15 := hle15 n 2
        have h3_9 := planeSize_ge_9 hB (n, 3); have h3_15 := hle15 n 3
        have h4_9 := planeSize_ge_9 hB (n, 4); have h4_15 := hle15 n 4
        have hc := class_minW54_ge_5
          ⟨planeSize B (n, 0) - 9, by omega⟩
          ⟨planeSize B (n, 1) - 9, by omega⟩
          ⟨planeSize B (n, 2) - 9, by omega⟩
          ⟨planeSize B (n, 3) - 9, by omega⟩
          ⟨planeSize B (n, 4) - 9, by omega⟩
          (by dsimp only; omega)
        dsimp only at hc
        rw [show planeSize B (n, 0) - 9 + 9 = planeSize B (n, 0) by omega,
            show planeSize B (n, 1) - 9 + 9 = planeSize B (n, 1) by omega,
            show planeSize B (n, 2) - 9 + 9 = planeSize B (n, 2) by omega,
            show planeSize B (n, 3) - 9 + 9 = planeSize B (n, 3) by omega,
            show planeSize B (n, 4) - 9 + 9 = planeSize B (n, 4) by omega] at hc
        omega
      exact Int.le_trans h5 hsum_le
    have htot_ge : 31 * (5 : Int) ≤ sumInt allDir3 (fun n => sumInt allF5 (fun c =>
        let Bp := restrictPlane B (n, c)
        planeWeight (count3 B) k54 (planeSize B (n, c))
          (tLine2 Bp 1) (tLine2 Bp 2) (tLine2 Bp 3) (tLine2 Bp 4) (tLine2 Bp 5))) := by
      have hlen : (allDir3.length : Int) = 31 := by decide
      calc 31 * (5 : Int) = sumInt allDir3 (fun _ => (5 : Int)) := by rw [sumInt_const, hlen]
        _ ≤ _ := sumInt_le allDir3 _ _ hcls_ge
    rw [sum_planeWeight_eq_zero hB k54] at htot_ge
    omega
  · obtain ⟨n, _, hc⟩ := List.any_eq_true.mp hdec
    obtain ⟨c, _, hge⟩ := List.any_eq_true.mp hc
    exact ⟨n, c, of_decide_eq_true hge⟩

end ConcreteAG35
