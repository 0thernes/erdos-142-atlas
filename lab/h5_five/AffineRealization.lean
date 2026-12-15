-- SPDX-License-Identifier: Apache-2.0
import Std

/-!
# Affine Realization & Symmetry Reduction for 54-Point Blockers in AG(3,5)

This module closes the geometric-realization and symmetry-reduction gap between
the abstract integer flag certificate (`Pencil54.lean`) and actual subsets of
`AG(3,5) = (Fin 5)³` (and the exhaustive search in `search.cpp` / `cross.cpp`).

Zero Mathlib, zero `sorry`, zero custom axioms, compiled cleanly in Lean 4.35.0.
-/

namespace AffineRealization

private theorem nodup_filter {xs : List Nat} (p : Nat → Bool) (h : xs.Nodup) : (xs.filter p).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    have ⟨hnot, hnd⟩ := List.nodup_cons.mp h
    rw [List.filter_cons]
    cases p a <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ih hnd
    · rw [List.nodup_cons]
      exact ⟨fun hm => hnot (List.mem_filter.mp hm).1, ih hnd⟩

/-! ## Generic finite-sum utilities -/

private def sumInt (xs : List Nat) (f : Nat → Int) : Int :=
  (xs.map f).sum

private theorem sumInt_nil (f : Nat → Int) : sumInt [] f = 0 := rfl

private theorem sumInt_cons (a : Nat) (xs : List Nat) (f : Nat → Int) :
    sumInt (a :: xs) f = f a + sumInt xs f := rfl

private theorem sumInt_add (xs : List Nat) (f g : Nat → Int) :
    sumInt xs (fun x => f x + g x) = sumInt xs f + sumInt xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [sumInt_cons, ih]; omega

private theorem sumInt_sub (xs : List Nat) (f g : Nat → Int) :
    sumInt xs (fun x => f x - g x) = sumInt xs f - sumInt xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [sumInt_cons, ih]; omega

private theorem sumInt_const (xs : List Nat) (c : Int) :
    sumInt xs (fun _ => c) = (xs.length : Int) * c := by
  induction xs with
  | nil => simp [sumInt]
  | cons a xs ih =>
    simp only [sumInt_cons, ih, List.length_cons, Int.natCast_add, Int.natCast_one]
    have : ((xs.length : Int) + 1) * c = c + (xs.length : Int) * c := by
      rw [Int.add_mul, Int.one_mul, Int.add_comm]
    exact this.symm

private theorem sumInt_zero (xs : List Nat) : sumInt xs (fun _ => 0) = 0 := by
  rw [sumInt_const]; simp

private theorem sumInt_mul_left (xs : List Nat) (c : Int) (f : Nat → Int) :
    sumInt xs (fun x => c * f x) = c * sumInt xs f := by
  induction xs with
  | nil => simp [sumInt]
  | cons a xs ih => simp only [sumInt_cons, ih, Int.mul_add]

private theorem sumInt_mul_right (xs : List Nat) (f : Nat → Int) (c : Int) :
    sumInt xs (fun x => f x * c) = sumInt xs f * c := by
  induction xs with
  | nil => simp [sumInt]
  | cons a xs ih => simp only [sumInt_cons, ih, Int.add_mul]

private theorem sumInt_congr {xs : List Nat} {f g : Nat → Int}
    (h : ∀ x ∈ xs, f x = g x) : sumInt xs f = sumInt xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [sumInt_cons, h a (List.Mem.head _),
      ih (fun x hx => h x (List.Mem.tail _ hx))]

private theorem sumInt_le {xs : List Nat} {f g : Nat → Int}
    (h : ∀ x ∈ xs, f x ≤ g x) : sumInt xs f ≤ sumInt xs g := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons a xs ih =>
    simp only [sumInt_cons]
    have h1 := h a (List.Mem.head _)
    have h2 := ih (fun x hx => h x (List.Mem.tail _ hx))
    omega

private theorem sumInt_swap (xs ys : List Nat) (f : Nat → Nat → Int) :
    sumInt xs (fun x => sumInt ys (fun y => f x y)) =
    sumInt ys (fun y => sumInt xs (fun x => f x y)) := by
  induction xs with
  | nil => simp only [sumInt_nil]; exact (sumInt_zero ys).symm
  | cons a xs ih => simp only [sumInt_cons, ih, ← sumInt_add]

private theorem sumInt_append (xs ys : List Nat) (f : Nat → Int) :
    sumInt (xs ++ ys) f = sumInt xs f + sumInt ys f := by
  induction xs with
  | nil => simp [sumInt]
  | cons a xs ih => simp only [List.cons_append, sumInt_cons, ih]; omega

private theorem sumInt_flatMap (xs : List Nat) (g : Nat → List Nat) (f : Nat → Int) :
    sumInt (xs.flatMap g) f = sumInt xs (fun x => sumInt (g x) f) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.flatMap_cons, sumInt_append, sumInt_cons, ih]

private theorem sumInt_filter (xs : List Nat) (p : Nat → Bool) (f : Nat → Int) :
    sumInt (xs.filter p) f = sumInt xs (fun x => if p x then f x else 0) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.filter_cons, sumInt_cons]
    cases p a <;> simp [sumInt_cons, ih]

private theorem sumInt_range_delta (k x : Nat) (hx : x < k) (c : Int) :
    sumInt (List.range k) (fun p => if p = x then c else 0) = c := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ, sumInt_append, sumInt_cons, sumInt_nil, Int.add_zero]
    by_cases hxk : x = k
    · subst hxk
      have hz : sumInt (List.range x) (fun p => if p = x then c else 0) = 0 :=
        (sumInt_congr fun p hp => by simp [Nat.ne_of_lt (List.mem_range.mp hp)]).trans (sumInt_zero _)
      simp [hz]
    · rw [ih (by omega)]
      have hne : k ≠ x := fun h => hxk h.symm
      simp [hne]

private theorem sumInt_range_delta_sym (k x : Nat) (hx : x < k) (c : Int) :
    sumInt (List.range k) (fun p => if x = p then c else 0) = c := by
  have h : sumInt (List.range k) (fun p => if x = p then c else 0) =
      sumInt (List.range k) (fun p => if p = x then c else 0) :=
    sumInt_congr fun p _ => by by_cases hxp : x = p <;> simp [hxp, eq_comm]
  exact h.trans (sumInt_range_delta k x hx c)

private def ind (b : Bool) : Int := if b then 1 else 0

private theorem sumInt_ind_eq_countP (xs : List Nat) (p : Nat → Bool) :
    sumInt xs (fun x => ind (p x)) = (xs.countP p : Int) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [sumInt_cons, ih, List.countP_cons]
    unfold ind
    cases p a <;> simp <;> omega

private theorem sumInt_count_range (n : Nat) (xs : List Nat) (hxs : ∀ x ∈ xs, x < n) (B : Nat → Bool) :
    (xs.countP B : Int) = sumInt (List.range n) (fun p => (xs.count p : Int) * ind (B p)) := by
  rw [← sumInt_ind_eq_countP]
  induction xs with
  | nil =>
    simp only [sumInt_nil, List.count_nil, Int.natCast_zero, Int.zero_mul]
    exact (sumInt_zero _).symm
  | cons a xs ih =>
    have ha : a < n := hxs a (List.Mem.head _)
    rw [sumInt_cons, ih (fun x hx => hxs x (List.Mem.tail _ hx))]
    have hstep : sumInt (List.range n) (fun p => ((a :: xs).count p : Int) * ind (B p)) =
        sumInt (List.range n) (fun p => (if p = a then ind (B a) else 0) + (xs.count p : Int) * ind (B p)) := by
      apply sumInt_congr; intro p _
      simp only [List.count_cons]
      by_cases hpa : p = a
      · subst hpa; simp [Int.add_mul, Int.one_mul, Int.add_comm]
      · have hne : (a == p) = false := beq_false_of_ne (fun h => hpa h.symm)
        simp [hne, hpa]
    rw [hstep, sumInt_add, sumInt_range_delta n a ha (ind (B a))]

private theorem sumInt_pairs_range (n : Nat) (P : Nat → Bool) :
    sumInt (List.range n) (fun x => sumInt (List.range n) (fun y => ind (decide (x ≠ y) && P x && P y))) =
    ((List.range n).countP P : Int) * (((List.range n).countP P : Int) - 1) := by
  have hsz : ((List.range n).countP P : Int) = sumInt (List.range n) (fun x => ind (P x)) :=
    (sumInt_ind_eq_countP _ _).symm
  have hsq : ((List.range n).countP P : Int) * ((List.range n).countP P : Int) =
      sumInt (List.range n) (fun x => sumInt (List.range n) (fun y => ind (P x) * ind (P y))) := by
    rw [hsz, ← sumInt_mul_right]
    apply sumInt_congr; intro x _; exact (sumInt_mul_left _ _ _).symm
  have hdiag : ((List.range n).countP P : Int) =
      sumInt (List.range n) (fun x => sumInt (List.range n) (fun y => if x = y then ind (P x) else 0)) := by
    rw [hsz]
    apply sumInt_congr; intro x hx
    exact (sumInt_range_delta_sym n x (List.mem_range.mp hx) (ind (P x))).symm
  have hdiff : ((List.range n).countP P : Int) * (((List.range n).countP P : Int) - 1) =
      ((List.range n).countP P : Int) * ((List.range n).countP P : Int) - ((List.range n).countP P : Int) := by
    rw [Int.mul_sub, Int.mul_one]
  rw [hdiff, hsq, hdiag, ← sumInt_sub]
  apply sumInt_congr; intro x _
  rw [← sumInt_sub]
  apply sumInt_congr; intro y _
  by_cases hxy : x = y
  · subst hxy; cases P x <;> simp [ind]
  · simp only [hxy, ↓reduceIte, Int.sub_zero, decide_eq_true hxy, Bool.true_and]
    cases P x <;> cases P y <;> simp [ind]

/-! ## Part 1: Planar AG(2,5) Incidence, Parity, and Lower Bound `9 ≤ s` -/

namespace AG25

abbrev pts : List Nat := List.range 25
abbrev lines : List Nat := List.range 30

def pt (x y : Nat) : Nat := (x % 5) + 5 * (y % 5)

def linePts (L : Nat) : List Nat :=
  let c := L / 5
  let k := L % 5
  if c < 5 then
    [pt 0 k, pt 1 (c + k), pt 2 (2 * c + k), pt 3 (3 * c + k), pt 4 (4 * c + k)]
  else
    [pt k 0, pt k 1, pt k 2, pt k 3, pt k 4]

def onLine (p L : Nat) : Bool := (linePts L).contains p
def ptLines (p : Nat) : List Nat := lines.filter (fun L => onLine p L)

def size (B : Nat → Bool) : Nat := pts.countP B
def occ (B : Nat → Bool) (L : Nat) : Nat := (linePts L).countP B
def Blocker (B : Nat → Bool) : Prop := ∀ L < 30, 1 ≤ occ B L

def tCount (B : Nat → Bool) (k : Nat) : Nat := lines.countP (fun L => occ B L == k)
def isEven (B : Nat → Bool) (L : Nat) : Bool := occ B L == 2 || occ B L == 4
def evenDeg (B : Nat → Bool) (p : Nat) : Nat := (ptLines p).countP (fun L => isEven B L)

-- O(1) algebraic incidence test equivalent to `onLine` on `p < 25, L < 30`
private def onLineFast (p L : Nat) : Bool :=
  let c := L / 5
  let k := L % 5
  if c < 5 then p / 5 == (c * (p % 5) + k) % 5 else p % 5 == k

private theorem checkOnLineFast_ok :
    lines.all (fun L => pts.all fun p => onLine p L == onLineFast p L) = true := by decide +kernel

private theorem onLine_eq_fast (p L : Nat) (hp : p < 25) (hL : L < 30) :
    onLine p L = onLineFast p L :=
  beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp checkOnLineFast_ok L (List.mem_range.mpr hL)) p (List.mem_range.mpr hp))

private theorem ptLines_eq_fast (p : Nat) (hp : p < 25) :
    ptLines p = lines.filter (fun L => onLineFast p L) := by
  unfold ptLines
  have hgo : ∀ xs : List Nat, (∀ L ∈ xs, L < 30) → xs.filter (fun L => onLine p L) = xs.filter (fun L => onLineFast p L) := by
    intro xs hxs; induction xs with
    | nil => rfl
    | cons a rest ih =>
      simp only [List.filter_cons, onLine_eq_fast p a hp (hxs a (List.Mem.head _)),
        ih (fun L hL => hxs L (List.Mem.tail _ hL))]
  exact hgo lines (fun L hL => List.mem_range.mp hL)

private theorem countP_congr_mem {xs : List Nat} {f g : Nat → Bool} (h : ∀ x ∈ xs, f x = g x) :
    xs.countP f = xs.countP g := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.countP_cons, h a (List.Mem.head _), ih (fun x hx => h x (List.Mem.tail _ hx))]

private theorem ck_linePts_lt : lines.all (fun L => (linePts L).all fun p => decide (p < 25)) = true := by decide +kernel
private theorem ck_linePts_len : lines.all (fun L => (linePts L).length == 5) = true := by decide +kernel
private theorem ck_line_cnt : lines.all (fun L => pts.countP (fun p => onLineFast p L) == 5) = true := by decide +kernel
private theorem ck_linePts_nodup : lines.all (fun L => pts.all fun p => (linePts L).count p == if onLineFast p L then 1 else 0) = true := by decide +kernel
private theorem ck_deg_pt : pts.all (fun p => lines.countP (fun L => onLineFast p L) == 6) = true := by decide +kernel
private theorem ck_ptLines_len : pts.all (fun p => (lines.filter (fun L => onLineFast p L)).length == 6) = true := by decide +kernel
private theorem ck_pair_uniq : pts.all (fun p => pts.all fun q => (p == q) || lines.countP (fun L => onLineFast p L && onLineFast q L) == 1) = true := by decide +kernel
private theorem ck_ptLines_cov : pts.all (fun p => let pLs := lines.filter (fun L => onLineFast p L); pts.all fun q => pLs.countP (fun L => onLineFast q L) == if q == p then 6 else 1) = true := by decide +kernel
private theorem ck_two_inter : lines.all (fun L1 => lines.all fun L2 => (L1 == L2) || decide (pts.countP (fun p => onLineFast p L1 && onLineFast p L2) ≤ 1)) = true := by decide +kernel
private theorem ck_parClass : (List.range 6).all (fun c => pts.all fun p => ((List.range 5).map (fun k => c * 5 + k)).countP (fun L => onLineFast p L) == 1) = true := by decide +kernel

theorem linePts_lt : ∀ L < 30, ∀ p ∈ linePts L, p < 25 := fun L hL p hp =>
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ck_linePts_lt L (List.mem_range.mpr hL)) p hp)

theorem linePts_len : ∀ L < 30, (linePts L).length = 5 := fun L hL =>
  beq_iff_eq.mp (List.all_eq_true.mp ck_linePts_len L (List.mem_range.mpr hL))

theorem deg_pt : ∀ p < 25, lines.countP (fun L => onLine p L) = 6 := by
  intro p hp
  rw [countP_congr_mem fun L hL => onLine_eq_fast p L hp (List.mem_range.mp hL)]
  exact beq_iff_eq.mp (List.all_eq_true.mp ck_deg_pt p (List.mem_range.mpr hp))

theorem line_count_on_pts : ∀ L < 30, pts.countP (fun p => onLine p L) = 5 := by
  intro L hL
  rw [countP_congr_mem fun p hp => onLine_eq_fast p L (List.mem_range.mp hp) hL]
  exact beq_iff_eq.mp (List.all_eq_true.mp ck_line_cnt L (List.mem_range.mpr hL))

theorem pair_unique_line : ∀ p < 25, ∀ q < 25, p ≠ q →
    lines.countP (fun L => onLine p L && onLine q L) = 1 := by
  intro p hp q hq hpq
  rw [countP_congr_mem fun L hL => by rw [onLine_eq_fast p L hp (List.mem_range.mp hL), onLine_eq_fast q L hq (List.mem_range.mp hL)]]
  have h := List.all_eq_true.mp (List.all_eq_true.mp ck_pair_uniq p (List.mem_range.mpr hp)) q (List.mem_range.mpr hq)
  simp only [beq_false_of_ne hpq, Bool.false_or, beq_iff_eq] at h; exact h

theorem two_lines_inter_le_one : ∀ L1 < 30, ∀ L2 < 30, L1 ≠ L2 →
    pts.countP (fun p => onLine p L1 && onLine p L2) ≤ 1 := by
  intro L1 hL1 L2 hL2 hne
  rw [countP_congr_mem fun p hp => by rw [onLine_eq_fast p L1 (List.mem_range.mp hp) hL1, onLine_eq_fast p L2 (List.mem_range.mp hp) hL2]]
  have h := List.all_eq_true.mp (List.all_eq_true.mp ck_two_inter L1 (List.mem_range.mpr hL1)) L2 (List.mem_range.mpr hL2)
  simp only [beq_false_of_ne hne, Bool.false_or, decide_eq_true_eq] at h; exact h

theorem ptLines_cover : ∀ p < 25, ∀ q < 25,
    (ptLines p).countP (fun L => onLine q L) = if q = p then 6 else 1 := by
  intro p hp q hq
  rw [ptLines_eq_fast p hp]
  rw [countP_congr_mem fun L hL => onLine_eq_fast q L hq (List.mem_range.mp (List.mem_filter.mp hL).1)]
  have h := List.all_eq_true.mp (List.all_eq_true.mp ck_ptLines_cov p (List.mem_range.mpr hp)) q (List.mem_range.mpr hq)
  simp only [beq_iff_eq] at h
  by_cases hqp : q = p <;> simp [hqp] at h ⊢ <;> exact h

theorem parClass_cover : ∀ c < 6, ∀ p < 25,
    ((List.range 5).map (fun k => c * 5 + k)).countP (fun L => onLine p L) = 1 := by
  intro c hc p hp
  rw [countP_congr_mem fun L hL => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hL
    have := List.mem_range.mp hk
    exact onLine_eq_fast p (c * 5 + k) hp (by omega)]
  exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp ck_parClass c (List.mem_range.mpr hc)) p (List.mem_range.mpr hp))

theorem linePts_nodup : ∀ L < 30,
    ∀ p < 25, (linePts L).count p = if onLine p L then 1 else 0 := by
  intro L hL p hp
  rw [onLine_eq_fast p L hp hL]
  exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp ck_linePts_nodup L (List.mem_range.mpr hL)) p (List.mem_range.mpr hp))

theorem ptLines_len : ∀ p < 25, (ptLines p).length = 6 := by
  intro p hp
  rw [ptLines_eq_fast p hp]
  exact beq_iff_eq.mp (List.all_eq_true.mp ck_ptLines_len p (List.mem_range.mpr hp))

theorem occ_eq_sum_pts (B : Nat → Bool) (L : Nat) (hL : L < 30) :
    (occ B L : Int) = sumInt pts (fun p => ind (onLine p L && B p)) := by
  unfold occ
  rw [sumInt_count_range 25 (linePts L) (linePts_lt L hL) B]
  apply sumInt_congr; intro p hp
  rw [linePts_nodup L hL p (List.mem_range.mp hp)]
  cases onLine p L <;> simp [ind]

theorem occ_le_five (B : Nat → Bool) (L : Nat) (hL : L < 30) : occ B L ≤ 5 := by
  have h := List.countP_le_length (p := B) (l := linePts L)
  rw [linePts_len L hL] at h; exact h

theorem lines_sum (B : Nat → Bool) (hB : Blocker B) :
    (tCount B 1 : Int) + tCount B 2 + tCount B 3 + tCount B 4 + tCount B 5 = 30 := by
  have hsum : sumInt lines (fun L =>
      ind (occ B L == 1) + ind (occ B L == 2) + ind (occ B L == 3) +
      ind (occ B L == 4) + ind (occ B L == 5)) = 30 := by
    have h1 : sumInt lines (fun L =>
        ind (occ B L == 1) + ind (occ B L == 2) + ind (occ B L == 3) +
        ind (occ B L == 4) + ind (occ B L == 5)) = sumInt lines (fun _ => 1) := by
      apply sumInt_congr; intro L hL
      have hL30 := List.mem_range.mp hL
      have hlo := hB L hL30; have hhi := occ_le_five B L hL30
      have hc : occ B L = 1 ∨ occ B L = 2 ∨ occ B L = 3 ∨ occ B L = 4 ∨ occ B L = 5 := by omega
      rcases hc with h | h | h | h | h <;> simp [h, ind]
    rw [h1, sumInt_const]; rfl
  simp only [sumInt_add, sumInt_ind_eq_countP] at hsum
  exact hsum

theorem incidence_sum (B : Nat → Bool) (hB : Blocker B) :
    (tCount B 1 : Int) + 2 * tCount B 2 + 3 * tCount B 3 + 4 * tCount B 4 + 5 * tCount B 5 =
    6 * (size B : Int) := by
  have h1 : sumInt lines (fun L => (occ B L : Int)) =
      (tCount B 1 : Int) + 2 * tCount B 2 + 3 * tCount B 3 + 4 * tCount B 4 + 5 * tCount B 5 := by
    have hpt : sumInt lines (fun L => (occ B L : Int)) =
        sumInt lines (fun L =>
          ind (occ B L == 1) + 2 * ind (occ B L == 2) + 3 * ind (occ B L == 3) +
          4 * ind (occ B L == 4) + 5 * ind (occ B L == 5)) := by
      apply sumInt_congr; intro L hL
      have hL30 := List.mem_range.mp hL
      have hlo := hB L hL30; have hhi := occ_le_five B L hL30
      have hc : occ B L = 1 ∨ occ B L = 2 ∨ occ B L = 3 ∨ occ B L = 4 ∨ occ B L = 5 := by omega
      rcases hc with h | h | h | h | h <;> simp [h, ind]
    rw [hpt]; simp only [sumInt_add, sumInt_mul_left, sumInt_ind_eq_countP]; rfl
  rw [← h1, sumInt_congr (fun L hL => occ_eq_sum_pts B L (List.mem_range.mp hL)), sumInt_swap]
  have h3 : sumInt pts (fun p => sumInt lines (fun L => ind (onLine p L && B p))) =
      sumInt pts (fun p => 6 * ind (B p)) := by
    apply sumInt_congr; intro p hp
    cases hBp : B p
    · simp only [Bool.and_false, ind, Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
      exact sumInt_zero _
    · simp only [Bool.and_true]
      rw [sumInt_ind_eq_countP, deg_pt p (List.mem_range.mp hp)]
      simp [ind]
  rw [h3, sumInt_mul_left, sumInt_ind_eq_countP]; rfl

theorem pairs_sum (B : Nat → Bool) (hB : Blocker B) :
    2 * (tCount B 2 : Int) + 6 * tCount B 3 + 12 * tCount B 4 + 20 * tCount B 5 =
    (size B : Int) * ((size B : Int) - 1) := by
  have hL_side : sumInt lines (fun L => (occ B L : Int) * ((occ B L : Int) - 1)) =
      2 * (tCount B 2 : Int) + 6 * tCount B 3 + 12 * tCount B 4 + 20 * tCount B 5 := by
    have hpt : sumInt lines (fun L => (occ B L : Int) * ((occ B L : Int) - 1)) =
        sumInt lines (fun L =>
          2 * ind (occ B L == 2) + 6 * ind (occ B L == 3) +
          12 * ind (occ B L == 4) + 20 * ind (occ B L == 5)) := by
      apply sumInt_congr; intro L hL
      have hL30 := List.mem_range.mp hL
      have hlo := hB L hL30; have hhi := occ_le_five B L hL30
      have hc : occ B L = 1 ∨ occ B L = 2 ∨ occ B L = 3 ∨ occ B L = 4 ∨ occ B L = 5 := by omega
      rcases hc with h | h | h | h | h <;> simp [h, ind]
    rw [hpt]; simp only [sumInt_add, sumInt_mul_left, sumInt_ind_eq_countP]; rfl
  rw [← hL_side]
  have hexp : ∀ L < 30, (occ B L : Int) * ((occ B L : Int) - 1) =
      sumInt pts (fun p => sumInt pts (fun q => ind (decide (p ≠ q) && onLine p L && onLine q L && B p && B q))) := by
    intro L hL
    have ho : (occ B L : Int) = (pts.countP (fun p => onLine p L && B p) : Int) := by
      rw [occ_eq_sum_pts B L hL, sumInt_ind_eq_countP]
    rw [ho, ← sumInt_pairs_range 25 (fun p => onLine p L && B p)]
    apply sumInt_congr; intro p _; apply sumInt_congr; intro q _
    cases decide (p ≠ q) <;> cases onLine p L <;> cases onLine q L <;> cases B p <;> cases B q <;> rfl
  rw [sumInt_congr (fun L hL => hexp L (List.mem_range.mp hL)), sumInt_swap]
  have hswap2 : sumInt pts (fun p => sumInt lines (fun L => sumInt pts (fun q =>
      ind (decide (p ≠ q) && onLine p L && onLine q L && B p && B q)))) =
      sumInt pts (fun p => sumInt pts (fun q => sumInt lines (fun L =>
        ind (decide (p ≠ q) && onLine p L && onLine q L && B p && B q)))) :=
    sumInt_congr fun p _ => sumInt_swap lines pts _
  rw [hswap2]
  have hcol : sumInt pts (fun p => sumInt pts (fun q => sumInt lines (fun L =>
      ind (decide (p ≠ q) && onLine p L && onLine q L && B p && B q)))) =
      sumInt pts (fun p => sumInt pts (fun q => ind (decide (p ≠ q) && B p && B q))) := by
    apply sumInt_congr; intro p hp
    apply sumInt_congr; intro q hq
    by_cases hpq : p = q
    · subst hpq
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_and, ind, Bool.false_eq_true, ↓reduceIte]
      exact sumInt_zero _
    · cases hBp : B p <;> cases hBq : B q
      · simp only [Bool.and_false, ind, Bool.false_eq_true, ↓reduceIte]; exact sumInt_zero _
      · simp only [Bool.and_false, Bool.false_and, ind, Bool.false_eq_true, ↓reduceIte]; exact sumInt_zero _
      · simp only [Bool.and_false, ind, Bool.false_eq_true, ↓reduceIte]; exact sumInt_zero _
      · simp only [decide_eq_true hpq, Bool.true_and, Bool.and_true]
        rw [sumInt_ind_eq_countP, pair_unique_line p (List.mem_range.mp hp) q (List.mem_range.mp hq) hpq]
        simp [ind]
  rw [hcol, sumInt_pairs_range 25 B]; rfl

private theorem sum_parClass_occ (B : Nat → Bool) (c : Nat) (hc : c < 6) :
    sumInt ((List.range 5).map (fun k => c * 5 + k)) (fun L => (occ B L : Int)) = (size B : Int) := by
  have h1 := sumInt_congr (xs := (List.range 5).map (fun k => c * 5 + k))
    (f := fun L => (occ B L : Int)) (g := fun L => sumInt pts (fun p => ind (onLine p L && B p)))
    fun L hL => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hL
      have := List.mem_range.mp hk
      exact occ_eq_sum_pts B (c * 5 + k) (by omega)
  rw [h1, sumInt_swap]
  have h2 : sumInt pts (fun p => sumInt ((List.range 5).map (fun k => c * 5 + k)) (fun L => ind (onLine p L && B p))) =
      sumInt pts (fun p => ind (B p)) := by
    apply sumInt_congr; intro p hp
    cases hBp : B p
    · simp only [Bool.and_false, ind, Bool.false_eq_true, ↓reduceIte]; exact sumInt_zero _
    · simp only [Bool.and_true]
      rw [sumInt_ind_eq_countP, parClass_cover c hc p (List.mem_range.mp hp)]
      simp [ind]
  rw [h2, sumInt_ind_eq_countP]; rfl

private theorem sum_ptLines_occ (B : Nat → Bool) (p : Nat) (hp : p < 25) :
    sumInt (ptLines p) (fun L => (occ B L : Int)) = (size B : Int) + 5 * ind (B p) := by
  have hmem30 : ∀ L ∈ ptLines p, L < 30 := fun L hL => List.mem_range.mp (List.mem_filter.mp hL).1
  rw [sumInt_congr (fun L hL => occ_eq_sum_pts B L (hmem30 L hL)), sumInt_swap]
  have h2 : sumInt pts (fun q => sumInt (ptLines p) (fun L => ind (onLine q L && B q))) =
      sumInt pts (fun q => ind (B q) + (if q = p then 5 * ind (B p) else 0)) := by
    apply sumInt_congr; intro q hq
    cases hBq : B q
    · simp only [Bool.and_false, ind, Bool.false_eq_true, ↓reduceIte, sumInt_zero]
      by_cases hqp : q = p
      · subst hqp; simp [hBq]
      · simp [hqp]
    · simp only [Bool.and_true, sumInt_ind_eq_countP, ptLines_cover p hp q (List.mem_range.mp hq)]
      by_cases hqp : q = p
      · subst hqp; simp [hBq, ind]
      · simp [hqp, ind]
  rw [h2, sumInt_add, sumInt_ind_eq_countP, sumInt_range_delta 25 p hp]; rfl

private theorem sum_evenDeg_mod2 (B : Nat → Bool) (hB : Blocker B) (p : Nat) (hp : p < 25) :
    (sumInt (ptLines p) (fun L => (occ B L : Int))) % 2 = (6 - (evenDeg B p : Int)) % 2 := by
  have hmem30 : ∀ L ∈ ptLines p, L < 30 := fun L hL => List.mem_range.mp (List.mem_filter.mp hL).1
  have hmod : ∀ xs : List Nat, (∀ L ∈ xs, L < 30) →
      (sumInt xs (fun L => (occ B L : Int))) % 2 = (sumInt xs (fun L => ind (!(isEven B L)))) % 2 := by
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons L rest ih =>
      have hL := hxs L (List.Mem.head _)
      have ih' := ih (fun x hx => hxs x (List.Mem.tail _ hx))
      have hlo := hB L hL; have hhi := occ_le_five B L hL
      have hpar : (occ B L : Int) % 2 = (ind (!(isEven B L))) % 2 := by
        have hc : occ B L = 1 ∨ occ B L = 2 ∨ occ B L = 3 ∨ occ B L = 4 ∨ occ B L = 5 := by omega
        rcases hc with h | h | h | h | h <;> simp [isEven, h, ind]
      simp only [sumInt_cons]; omega
  rw [hmod (ptLines p) hmem30]
  have hcomp : sumInt (ptLines p) (fun L => ind (!(isEven B L))) +
      sumInt (ptLines p) (fun L => ind (isEven B L)) = 6 := by
    rw [← sumInt_add]
    have h1 : sumInt (ptLines p) (fun L => ind (!(isEven B L)) + ind (isEven B L)) = sumInt (ptLines p) (fun _ => 1) := by
      apply sumInt_congr; intro L _; cases isEven B L <;> simp [ind]
    rw [h1, sumInt_const, ptLines_len p hp]; rfl
  rw [sumInt_ind_eq_countP (ptLines p) (fun L => isEven B L)] at hcomp
  have heq : sumInt (ptLines p) (fun L => ind (!(isEven B L))) = 6 - (evenDeg B p : Int) := by
    unfold evenDeg; omega
  rw [heq]

private theorem evenDeg_le_six (B : Nat → Bool) (p : Nat) (hp : p < 25) : evenDeg B p ≤ 6 := by
  have h := List.countP_le_length (p := fun L => isEven B L) (l := ptLines p)
  rw [ptLines_len p hp] at h; exact h

private theorem even_count_eq (B : Nat → Bool) :
    (lines.countP (fun L => isEven B L) : Int) = (tCount B 2 : Int) + tCount B 4 := by
  rw [← sumInt_ind_eq_countP]
  have h : sumInt lines (fun L => ind (isEven B L)) =
      sumInt lines (fun L => ind (occ B L == 2) + ind (occ B L == 4)) := by
    apply sumInt_congr; intro L _
    unfold isEven
    cases h2 : (occ B L == 2) <;> cases h4 : (occ B L == 4)
    · simp [ind]
    · simp [ind]
    · simp [ind]
    · exfalso; have := beq_iff_eq.mp h2; have := beq_iff_eq.mp h4; omega
  rw [h, sumInt_add, sumInt_ind_eq_countP, sumInt_ind_eq_countP]; rfl

private theorem evenDeg_eq_sum (B : Nat → Bool) (p : Nat) :
    (evenDeg B p : Int) = sumInt lines (fun L => ind (onLine p L && isEven B L)) := by
  unfold evenDeg ptLines
  rw [← sumInt_ind_eq_countP, sumInt_filter]
  apply sumInt_congr; intro L _
  cases onLine p L <;> simp [ind]

private theorem sum_evenDeg_on_B (B : Nat → Bool) :
    sumInt pts (fun p => ind (B p) * (evenDeg B p : Int)) = 2 * (tCount B 2 : Int) + 4 * tCount B 4 := by
  have h1 : sumInt pts (fun p => ind (B p) * (evenDeg B p : Int)) =
      sumInt pts (fun p => sumInt lines (fun L => ind (onLine p L && B p && isEven B L))) := by
    apply sumInt_congr; intro p _
    rw [evenDeg_eq_sum B p, ← sumInt_mul_left]
    apply sumInt_congr; intro L _
    cases B p <;> cases onLine p L <;> cases isEven B L <;> simp [ind]
  rw [h1, sumInt_swap]
  have h2 : sumInt lines (fun L => sumInt pts (fun p => ind (onLine p L && B p && isEven B L))) =
      sumInt lines (fun L => 2 * ind (occ B L == 2) + 4 * ind (occ B L == 4)) := by
    apply sumInt_congr; intro L hL
    cases he : isEven B L
    · have h2f : (occ B L == 2) = false := by unfold isEven at he; cases h : (occ B L == 2) <;> simp_all
      have h4f : (occ B L == 4) = false := by unfold isEven at he; cases h : (occ B L == 4) <;> simp_all
      rw [h2f, h4f]
      simp only [Bool.and_false, ind, Bool.false_eq_true, ↓reduceIte, Int.mul_zero, Int.add_zero]
      exact sumInt_zero _
    · simp only [Bool.and_true]
      rw [← occ_eq_sum_pts B L (List.mem_range.mp hL)]
      unfold isEven at he
      rcases Bool.or_eq_true _ _ |>.mp he with h2 | h4
      · rw [beq_iff_eq.mp h2]; simp [ind]
      · rw [beq_iff_eq.mp h4]; simp [ind]
  rw [h2, sumInt_add, sumInt_mul_left, sumInt_mul_left, sumInt_ind_eq_countP, sumInt_ind_eq_countP]; rfl

private theorem sum_evenDeg_off_B (B : Nat → Bool) :
    sumInt pts (fun p => ind (!(B p)) * (evenDeg B p : Int)) = 3 * (tCount B 2 : Int) + tCount B 4 := by
  have h1 : sumInt pts (fun p => ind (!(B p)) * (evenDeg B p : Int)) =
      sumInt pts (fun p => sumInt lines (fun L => ind (onLine p L && !(B p) && isEven B L))) := by
    apply sumInt_congr; intro p _
    rw [evenDeg_eq_sum B p, ← sumInt_mul_left]
    apply sumInt_congr; intro L _
    cases B p <;> cases onLine p L <;> cases isEven B L <;> simp [ind]
  rw [h1, sumInt_swap]
  have h2 : sumInt lines (fun L => sumInt pts (fun p => ind (onLine p L && !(B p) && isEven B L))) =
      sumInt lines (fun L => 3 * ind (occ B L == 2) + ind (occ B L == 4)) := by
    apply sumInt_congr; intro L hL
    have hL30 := List.mem_range.mp hL
    have hcomp : sumInt pts (fun p => ind (onLine p L && !(B p))) = 5 - (occ B L : Int) := by
      have htot : sumInt pts (fun p => ind (onLine p L && !(B p))) +
          sumInt pts (fun p => ind (onLine p L && B p)) = 5 := by
        rw [← sumInt_add]
        have heq : sumInt pts (fun p => ind (onLine p L && !(B p)) + ind (onLine p L && B p)) =
            sumInt pts (fun p => ind (onLine p L)) := by
          apply sumInt_congr; intro p _; cases onLine p L <;> cases B p <;> simp [ind]
        rw [heq, sumInt_ind_eq_countP, line_count_on_pts L hL30]; rfl
      rw [← occ_eq_sum_pts B L hL30] at htot; omega
    cases he : isEven B L
    · have h2f : (occ B L == 2) = false := by unfold isEven at he; cases h : (occ B L == 2) <;> simp_all
      have h4f : (occ B L == 4) = false := by unfold isEven at he; cases h : (occ B L == 4) <;> simp_all
      rw [h2f, h4f]
      simp only [Bool.and_false, ind, Bool.false_eq_true, ↓reduceIte, Int.mul_zero, Int.add_zero]
      exact sumInt_zero _
    · simp only [Bool.and_true]; rw [hcomp]
      unfold isEven at he
      rcases Bool.or_eq_true _ _ |>.mp he with h2 | h4
      · rw [beq_iff_eq.mp h2]; simp [ind]
      · rw [beq_iff_eq.mp h4]; simp [ind]
  rw [h2, sumInt_add, sumInt_mul_left, sumInt_ind_eq_countP, sumInt_ind_eq_countP]; rfl

private theorem sum_evenDeg_pairs_le (B : Nat → Bool) :
    sumInt pts (fun p => (evenDeg B p : Int) * ((evenDeg B p : Int) - 1)) ≤
    ((tCount B 2 : Int) + tCount B 4) * (((tCount B 2 : Int) + tCount B 4) - 1) := by
  have hexp : ∀ p < 25, (evenDeg B p : Int) * ((evenDeg B p : Int) - 1) =
      sumInt lines (fun L1 => sumInt lines (fun L2 =>
        ind (decide (L1 ≠ L2) && isEven B L1 && isEven B L2 && onLine p L1 && onLine p L2))) := by
    intro p _
    have hd : (evenDeg B p : Int) = (lines.countP (fun L => onLine p L && isEven B L) : Int) := by
      rw [evenDeg_eq_sum B p, sumInt_ind_eq_countP]
    rw [hd, ← sumInt_pairs_range 30 (fun L => onLine p L && isEven B L)]
    apply sumInt_congr; intro L1 _; apply sumInt_congr; intro L2 _
    cases decide (L1 ≠ L2) <;> cases onLine p L1 <;> cases onLine p L2 <;> cases isEven B L1 <;> cases isEven B L2 <;> rfl
  have h1 : sumInt pts (fun p => (evenDeg B p : Int) * ((evenDeg B p : Int) - 1)) =
      sumInt lines (fun L1 => sumInt lines (fun L2 => sumInt pts (fun p =>
        ind (decide (L1 ≠ L2) && isEven B L1 && isEven B L2 && onLine p L1 && onLine p L2)))) := by
    rw [sumInt_congr (fun p hp => hexp p (List.mem_range.mp hp)), sumInt_swap]
    exact sumInt_congr fun L1 _ => sumInt_swap pts lines _
  rw [h1]
  have h2 : sumInt lines (fun L1 => sumInt lines (fun L2 => sumInt pts (fun p =>
        ind (decide (L1 ≠ L2) && isEven B L1 && isEven B L2 && onLine p L1 && onLine p L2)))) ≤
      sumInt lines (fun L1 => sumInt lines (fun L2 =>
        ind (decide (L1 ≠ L2) && isEven B L1 && isEven B L2))) := by
    apply sumInt_le; intro L1 hL1
    apply sumInt_le; intro L2 hL2
    by_cases hEq : L1 = L2
    · subst hEq
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_and, ind, Bool.false_eq_true, ↓reduceIte]
      rw [sumInt_zero]; exact Int.le_refl 0
    · cases he1 : isEven B L1 <;> cases he2 : isEven B L2
      · simp only [Bool.and_false, Bool.false_and, ind, Bool.false_eq_true, ↓reduceIte]; rw [sumInt_zero]; exact Int.le_refl 0
      · simp only [Bool.and_false, Bool.false_and, ind, Bool.false_eq_true, ↓reduceIte]; rw [sumInt_zero]; exact Int.le_refl 0
      · simp only [Bool.and_false, Bool.false_and, ind, Bool.false_eq_true, ↓reduceIte]; rw [sumInt_zero]; exact Int.le_refl 0
      · simp only [decide_eq_true hEq, Bool.true_and, Bool.and_true]
        rw [sumInt_ind_eq_countP]
        have hle := two_lines_inter_le_one L1 (List.mem_range.mp hL1) L2 (List.mem_range.mp hL2) hEq
        simp only [ind, ↓reduceIte]; omega
  have hRHS := sumInt_pairs_range 30 (fun L => isEven B L)
  rw [even_count_eq B] at hRHS
  exact Int.le_trans h2 (Int.le_of_eq hRHS)

def EvenData (s t₂ t₄ : Int) : Prop :=
  6 ≤ t₂ + t₄ ∧
  ∃ a b c d e f : Int, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e ∧ 0 ≤ f ∧
    a+b+c = s ∧ a+3*b+5*c = 2*t₂+4*t₄ ∧ 2*d+4*e+6*f = 3*t₂+t₄ ∧
    6*b+20*c+2*d+12*e+30*f ≤ (t₂+t₄)*(t₂+t₄-1)

def OddData (s t₂ t₄ : Int) : Prop :=
  6 ≤ 30-t₂-t₄ ∧ 25-s ≤ 3*t₂+t₄

theorem evenData_of_blocker (B : Nat → Bool) (hB : Blocker B) (heven : (size B : Int) % 2 = 0) :
    EvenData (size B) (tCount B 2) (tCount B 4) := by
  have h6 : 6 ≤ (tCount B 2 : Int) + tCount B 4 := by
    have hsplit : sumInt lines (fun L => ind (isEven B L)) =
        sumInt (List.range 6) (fun c => sumInt ((List.range 5).map (fun k => c * 5 + k)) (fun L => ind (isEven B L))) := by
      have heq : lines = (List.range 6).flatMap (fun c => (List.range 5).map (fun k => c * 5 + k)) := by decide
      rw [heq, sumInt_flatMap]
    rw [← even_count_eq, ← sumInt_ind_eq_countP, hsplit]
    have hge1 : ∀ c ∈ List.range 6,
        (1 : Int) ≤ sumInt ((List.range 5).map (fun k => c * 5 + k)) (fun L => ind (isEven B L)) := by
      intro c hc
      have hc6 := List.mem_range.mp hc
      have hsum := sum_parClass_occ B c hc6
      have hpar : ∀ k < 5, (occ B (c * 5 + k) : Int) % 2 = if isEven B (c * 5 + k) then 0 else 1 := by
        intro k hk
        have hL : c * 5 + k < 30 := by omega
        have hlo := hB (c * 5 + k) hL; have hhi := occ_le_five B (c * 5 + k) hL
        have hc' : occ B (c * 5 + k) = 1 ∨ occ B (c * 5 + k) = 2 ∨ occ B (c * 5 + k) = 3 ∨
          occ B (c * 5 + k) = 4 ∨ occ B (c * 5 + k) = 5 := by omega
        rcases hc' with h | h | h | h | h <;> simp [isEven, h]
      simp only [List.range, List.range.loop, List.map_cons, List.map_nil, sumInt_cons, sumInt_nil, Int.add_zero, Nat.add_zero] at hsum ⊢
      have p0 := hpar 0 (by decide); simp only [Nat.add_zero] at p0; have p1 := hpar 1 (by decide); have p2 := hpar 2 (by decide)
      have p3 := hpar 3 (by decide); have p4 := hpar 4 (by decide)
      cases e0 : isEven B (c * 5) <;> cases e1 : isEven B (c * 5 + 1) <;>
        cases e2 : isEven B (c * 5 + 2) <;> cases e3 : isEven B (c * 5 + 3) <;>
        cases e4 : isEven B (c * 5 + 4) <;> simp only [e0, e1, e2, e3, e4, ind, Bool.false_eq_true, ↓reduceIte] at p0 p1 p2 p3 p4 ⊢ <;> omega
    have hle := sumInt_le hge1
    rw [sumInt_const, List.length_range] at hle; exact hle
  let a : Int := (pts.countP (fun p => B p && (evenDeg B p == 1)) : Int)
  let b : Int := (pts.countP (fun p => B p && (evenDeg B p == 3)) : Int)
  let c : Int := (pts.countP (fun p => B p && (evenDeg B p == 5)) : Int)
  let d : Int := (pts.countP (fun p => !(B p) && (evenDeg B p == 2)) : Int)
  let e : Int := (pts.countP (fun p => !(B p) && (evenDeg B p == 4)) : Int)
  let f : Int := (pts.countP (fun p => !(B p) && (evenDeg B p == 6)) : Int)
  have hon_par : ∀ p < 25, B p = true → evenDeg B p = 1 ∨ evenDeg B p = 3 ∨ evenDeg B p = 5 := by
    intro p hp hBp
    have hsum := sum_ptLines_occ B p hp
    have hmod := sum_evenDeg_mod2 B hB p hp
    have hle := evenDeg_le_six B p hp
    rw [hBp] at hsum; simp [ind] at hsum; omega
  have hoff_par : ∀ p < 25, B p = false → evenDeg B p = 0 ∨ evenDeg B p = 2 ∨ evenDeg B p = 4 ∨ evenDeg B p = 6 := by
    intro p hp hBp
    have hsum := sum_ptLines_occ B p hp
    have hmod := sum_evenDeg_mod2 B hB p hp
    have hle := evenDeg_le_six B p hp
    rw [hBp] at hsum; simp [ind] at hsum; omega
  refine ⟨h6, a, b, c, d, e, f, Int.natCast_nonneg _, Int.natCast_nonneg _, Int.natCast_nonneg _,
    Int.natCast_nonneg _, Int.natCast_nonneg _, Int.natCast_nonneg _, ?_, ?_, ?_, ?_⟩
  · dsimp only [a, b, c]; unfold size
    rw [← sumInt_ind_eq_countP, ← sumInt_ind_eq_countP, ← sumInt_ind_eq_countP, ← sumInt_ind_eq_countP, ← sumInt_add, ← sumInt_add]
    apply sumInt_congr; intro p hp
    cases hBp : B p
    · simp [ind]
    · rcases hon_par p (List.mem_range.mp hp) hBp with h | h | h <;> simp [h, ind]
  · rw [← sum_evenDeg_on_B B]; dsimp only [a, b, c]
    rw [← sumInt_ind_eq_countP, ← sumInt_ind_eq_countP, ← sumInt_ind_eq_countP, ← sumInt_mul_left, ← sumInt_mul_left, ← sumInt_add, ← sumInt_add]
    apply sumInt_congr; intro p hp
    cases hBp : B p
    · simp [ind]
    · rcases hon_par p (List.mem_range.mp hp) hBp with h | h | h <;> simp [h, ind]
  · rw [← sum_evenDeg_off_B B]; dsimp only [d, e, f]
    rw [← sumInt_ind_eq_countP, ← sumInt_ind_eq_countP, ← sumInt_ind_eq_countP, ← sumInt_mul_left, ← sumInt_mul_left, ← sumInt_mul_left, ← sumInt_add, ← sumInt_add]
    apply sumInt_congr; intro p hp
    cases hBp : B p
    · rcases hoff_par p (List.mem_range.mp hp) hBp with h | h | h | h <;> simp [h, ind]
    · simp [ind]
  · have hle := sum_evenDeg_pairs_le B
    have heq : 6 * b + 20 * c + 2 * d + 12 * e + 30 * f =
        sumInt pts (fun p => (evenDeg B p : Int) * ((evenDeg B p : Int) - 1)) := by
      dsimp only [b, c, d, e, f]
      rw [← sumInt_ind_eq_countP, ← sumInt_ind_eq_countP, ← sumInt_ind_eq_countP, ← sumInt_ind_eq_countP, ← sumInt_ind_eq_countP]
      rw [← sumInt_mul_left, ← sumInt_mul_left, ← sumInt_mul_left, ← sumInt_mul_left, ← sumInt_mul_left]
      rw [← sumInt_add, ← sumInt_add, ← sumInt_add, ← sumInt_add]
      apply sumInt_congr; intro p hp
      cases hBp : B p
      · rcases hoff_par p (List.mem_range.mp hp) hBp with h | h | h | h <;> simp [h, ind]
      · rcases hon_par p (List.mem_range.mp hp) hBp with h | h | h <;> simp [h, ind]
    omega

theorem oddData_of_blocker (B : Nat → Bool) (hB : Blocker B) (hodd : (size B : Int) % 2 = 1) :
    OddData (size B) (tCount B 2) (tCount B 4) := by
  constructor
  · have hcomp : sumInt lines (fun L => ind (!(isEven B L))) = 30 - ((tCount B 2 : Int) + tCount B 4) := by
      have htot : sumInt lines (fun L => ind (!(isEven B L))) + sumInt lines (fun L => ind (isEven B L)) = 30 := by
        rw [← sumInt_add]
        have h1 : sumInt lines (fun L => ind (!(isEven B L)) + ind (isEven B L)) = sumInt lines (fun _ => 1) := by
          apply sumInt_congr; intro L _; cases isEven B L <;> simp [ind]
        rw [h1, sumInt_const]; rfl
      rw [sumInt_ind_eq_countP lines (fun L => isEven B L), even_count_eq] at htot; omega
    have hsplit : sumInt lines (fun L => ind (!(isEven B L))) =
        sumInt (List.range 6) (fun c => sumInt ((List.range 5).map (fun k => c * 5 + k)) (fun L => ind (!(isEven B L)))) := by
      have heq : lines = (List.range 6).flatMap (fun c => (List.range 5).map (fun k => c * 5 + k)) := by decide
      rw [heq, sumInt_flatMap]
    have hge1 : ∀ c ∈ List.range 6,
        (1 : Int) ≤ sumInt ((List.range 5).map (fun k => c * 5 + k)) (fun L => ind (!(isEven B L))) := by
      intro c hc
      have hc6 := List.mem_range.mp hc
      have hsum := sum_parClass_occ B c hc6
      have hpar : ∀ k < 5, (occ B (c * 5 + k) : Int) % 2 = if isEven B (c * 5 + k) then 0 else 1 := by
        intro k hk
        have hL : c * 5 + k < 30 := by omega
        have hlo := hB (c * 5 + k) hL; have hhi := occ_le_five B (c * 5 + k) hL
        have hc' : occ B (c * 5 + k) = 1 ∨ occ B (c * 5 + k) = 2 ∨ occ B (c * 5 + k) = 3 ∨
          occ B (c * 5 + k) = 4 ∨ occ B (c * 5 + k) = 5 := by omega
        rcases hc' with h | h | h | h | h <;> simp [isEven, h]
      simp only [List.range, List.range.loop, List.map_cons, List.map_nil, sumInt_cons, sumInt_nil, Int.add_zero, Nat.add_zero] at hsum ⊢
      have p0 := hpar 0 (by decide); simp only [Nat.add_zero] at p0; have p1 := hpar 1 (by decide); have p2 := hpar 2 (by decide)
      have p3 := hpar 3 (by decide); have p4 := hpar 4 (by decide)
      cases e0 : isEven B (c * 5) <;> cases e1 : isEven B (c * 5 + 1) <;>
        cases e2 : isEven B (c * 5 + 2) <;> cases e3 : isEven B (c * 5 + 3) <;>
        cases e4 : isEven B (c * 5 + 4) <;> simp only [e0, e1, e2, e3, e4, ind, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at p0 p1 p2 p3 p4 ⊢ <;> omega
    have hle := sumInt_le hge1
    rw [sumInt_const, List.length_range] at hle; omega
  · rw [← sum_evenDeg_off_B B]
    have hoff : (25 : Int) - size B = sumInt pts (fun p => ind (!(B p))) := by
      have htot : sumInt pts (fun p => ind (!(B p))) + sumInt pts (fun p => ind (B p)) = 25 := by
        rw [← sumInt_add]
        have h1 : sumInt pts (fun p => ind (!(B p)) + ind (B p)) = sumInt pts (fun _ => 1) := by
          apply sumInt_congr; intro p _; cases B p <;> simp [ind]
        rw [h1, sumInt_const]; rfl
      rw [sumInt_ind_eq_countP pts B] at htot; unfold size; omega
    rw [hoff]
    apply sumInt_le; intro p hp
    cases hBp : B p
    · have hsum := sum_ptLines_occ B p (List.mem_range.mp hp)
      have hmod := sum_evenDeg_mod2 B hB p (List.mem_range.mp hp)
      rw [hBp] at hsum; simp [ind] at hsum ⊢; omega
    · simp [ind]

private theorem excludeEight (u v w x : Int) (h4 : x ≤ 2)
    (hlines : u + v + w + x = 30) (hinc : u + 2 * v + 3 * w + 4 * x = 48)
    (hpairs : 2 * v + 6 * w + 12 * x = 56) (hdeg : EvenData 8 v x) : False := by
  obtain ⟨hp, a, b, c, d, e, f, ha, hb, hc, hd, he, hf, hs, hon, hoff, hle⟩ := hdeg
  have h6 : v + x = 6 := by omega
  rw [h6] at hle; omega

theorem size_ge_nine (B : Nat → Bool) (hB : Blocker B) : 9 ≤ size B := by
  have ext : ∀ k : Nat, ∀ C : Nat → Bool, Blocker C → size C + k = 8 →
      ∃ B' : Nat → Bool, Blocker B' ∧ size B' = 8 := by
    intro k
    induction k with
    | zero => intro C hC hsz; exact ⟨C, hC, by omega⟩
    | succ k ih =>
      intro C hC hsz
      have hex : ∃ p ∈ pts, C p = false := by
        cases ha : pts.any (fun p => !(C p))
        · exfalso
          have hall : ∀ p ∈ pts, C p = true := by
            intro p hp
            cases hCp : C p
            · exfalso; have hnot : (!(C p)) = true := by rw [hCp]; rfl
              have := List.any_eq_true (p := fun q => !(C q)) |>.mpr ⟨p, hp, hnot⟩; rw [ha] at this; cases this
            · rfl
          have h25 : size C = 25 := by
            unfold size
            have h1 : sumInt pts (fun p => ind (C p)) = 25 := by
              have hc : sumInt pts (fun p => ind (C p)) = sumInt pts (fun _ => 1) := by
                apply sumInt_congr; intro p hp; simp [hall p hp, ind]
              rw [hc, sumInt_const]; rfl
            rw [sumInt_ind_eq_countP] at h1; omega
          omega
        · obtain ⟨p, hp, hCp⟩ := List.any_eq_true.mp ha
          exact ⟨p, hp, by simpa using hCp⟩
      obtain ⟨p0, hp0, hCp0⟩ := hex
      let C' : Nat → Bool := fun q => if q = p0 then true else C q
      have hC'B : Blocker C' := by
        intro L hL
        have hle : (occ C L : Int) ≤ occ C' L := by
          rw [occ_eq_sum_pts C L hL, occ_eq_sum_pts C' L hL]
          apply sumInt_le; intro q _
          show ind (onLine q L && C q) ≤ ind (onLine q L && (if q = p0 then true else C q))
          by_cases hqp : q = p0 <;> cases onLine q L <;> cases C q <;> simp [hqp, ind]
        have := hC L hL; omega
      have hC'sz : size C' = size C + 1 := by
        have h1 : (size C' : Int) = (size C : Int) + 1 := by
          unfold size
          rw [← sumInt_ind_eq_countP, ← sumInt_ind_eq_countP]
          have hdiff : sumInt pts (fun q => ind (C' q)) =
              sumInt pts (fun q => ind (C q) + if q = p0 then 1 else 0) := by
            apply sumInt_congr; intro q _
            show ind (if q = p0 then true else C q) = _
            by_cases hqp : q = p0
            · subst hqp; simp [hCp0, ind]
            · simp [hqp]
          rw [hdiff, sumInt_add, sumInt_range_delta 25 p0 (List.mem_range.mp hp0) 1]
        omega
      exact ih C' hC'B (by omega)
  by_cases hle8 : size B ≤ 8
  · exfalso
    obtain ⟨B', hB', hsz8⟩ := ext (8 - size B) B hB (by omega)
    have hlines := lines_sum B' hB'
    have hinc := incidence_sum B' hB'
    have hpairs := pairs_sum B' hB'
    have heven := evenData_of_blocker B' hB' (by rw [hsz8]; rfl)
    rw [hsz8] at hinc hpairs heven
    have ht5 : tCount B' 5 = 0 := by
      by_cases hpos : 0 < tCount B' 5
      · exfalso
        have hex : lines.any (fun L => occ B' L == 5) = true := by
          unfold tCount at hpos
          cases ha : lines.any (fun L => occ B' L == 5)
          · exfalso
            have h0 : lines.countP (fun L => occ B' L == 5) = 0 := by
              rw [List.countP_eq_zero]; intro L hL
              cases h : (occ B' L == 5); · simp
              · exfalso; have := List.any_eq_true (p := fun L => occ B' L == 5) |>.mpr ⟨L, hL, h⟩; rw [ha] at this; cases this
            omega
          · rfl
        obtain ⟨L0, hL0, hocc5⟩ := List.any_eq_true.mp hex
        have hL0lt := List.mem_range.mp hL0
        have hocc5' := beq_iff_eq.mp hocc5
        let c := L0 / 5
        have hc6 : c < 6 := by omega
        have hsum := sum_parClass_occ B' c hc6
        rw [hsz8] at hsum
        have hge : ∀ k ∈ List.range 5, (if c * 5 + k = L0 then (5 : Int) else 1) ≤ occ B' (c * 5 + k) := by
          intro k hk
          have hk5 := List.mem_range.mp hk
          by_cases hEq : c * 5 + k = L0
          · rw [hEq]; simp [hocc5']
          · simp only [hEq, ↓reduceIte]; have := hB' (c * 5 + k) (by omega); omega
        have hsum_ge : sumInt (List.range 5) (fun k => if c * 5 + k = L0 then (5 : Int) else 1) ≤
            sumInt ((List.range 5).map (fun k => c * 5 + k)) (fun L => (occ B' L : Int)) := by
          have hmap : sumInt ((List.range 5).map (fun k => c * 5 + k)) (fun L => (occ B' L : Int)) =
              sumInt (List.range 5) (fun k => (occ B' (c * 5 + k) : Int)) := by
            simp [sumInt, List.map_map, Function.comp_def]
          rw [hmap]; exact sumInt_le hge
        have h9 : sumInt (List.range 5) (fun k => if c * 5 + k = L0 then (5 : Int) else 1) = 9 := by
          have hk0 : L0 % 5 < 5 := Nat.mod_lt _ (by decide)
          have hL0eq : L0 = c * 5 + L0 % 5 := by omega
          have hcases : L0 % 5 = 0 ∨ L0 % 5 = 1 ∨ L0 % 5 = 2 ∨ L0 % 5 = 3 ∨ L0 % 5 = 4 := by omega
          rcases hcases with hk | hk | hk | hk | hk
          all_goals
            simp only [List.range, List.range.loop, sumInt_cons, sumInt_nil, Int.add_zero]
            have : L0 = c * 5 + L0 % 5 := hL0eq
            omega
        omega
      · omega
    have ht4 : (tCount B' 4 : Int) ≤ 2 := by
      by_cases hge3 : 3 ≤ tCount B' 4
      · exfalso
        let fours := lines.filter (fun L => occ B' L == 4)
        have hflen : 3 ≤ fours.length := by
          unfold fours; rw [← List.countP_eq_length_filter]; exact hge3
        match hfm : fours with
        | [] => simp at hflen
        | [_] => simp at hflen
        | [_, _] => simp at hflen
        | L1 :: L2 :: L3 :: rest =>
          have hmem1 : L1 ∈ fours := by rw [hfm]; simp
          have hmem2 : L2 ∈ fours := by rw [hfm]; simp
          have hmem3 : L3 ∈ fours := by rw [hfm]; simp
          have hL1lt : L1 < 30 := List.mem_range.mp (List.mem_filter.mp hmem1).1
          have hL2lt : L2 < 30 := List.mem_range.mp (List.mem_filter.mp hmem2).1
          have hL3lt : L3 < 30 := List.mem_range.mp (List.mem_filter.mp hmem3).1
          have ho1 : occ B' L1 = 4 := beq_iff_eq.mp (List.mem_filter.mp hmem1).2
          have ho2 : occ B' L2 = 4 := beq_iff_eq.mp (List.mem_filter.mp hmem2).2
          have ho3 : occ B' L3 = 4 := beq_iff_eq.mp (List.mem_filter.mp hmem3).2
          have hnd : fours.Nodup := nodup_filter _ List.nodup_range
          rw [hfm] at hnd
          have hne12 : L1 ≠ L2 := fun h => by
            subst h; simp only [List.nodup_cons, List.mem_cons, true_or, not_true_eq_false, false_and] at hnd
          have hne13 : L1 ≠ L3 := fun h => by
            subst h; simp only [List.nodup_cons, List.mem_cons, true_or, or_true, not_true_eq_false, false_and] at hnd
          have hne23 : L2 ≠ L3 := fun h => by
            subst h; simp only [List.nodup_cons, List.mem_cons, true_or, not_true_eq_false, false_and, and_false] at hnd
          have hpt : sumInt pts (fun p =>
              ind (onLine p L1 && B' p) + ind (onLine p L2 && B' p) + ind (onLine p L3 && B' p)) ≤
              sumInt pts (fun p =>
                ind (B' p) + ind (onLine p L1 && onLine p L2) +
                ind (onLine p L1 && onLine p L3) + ind (onLine p L2 && onLine p L3)) := by
            apply sumInt_le; intro p _
            cases B' p <;> cases onLine p L1 <;> cases onLine p L2 <;> cases onLine p L3 <;> decide
          simp only [sumInt_add] at hpt
          rw [← occ_eq_sum_pts B' L1 hL1lt, ← occ_eq_sum_pts B' L2 hL2lt, ← occ_eq_sum_pts B' L3 hL3lt,
            ho1, ho2, ho3, sumInt_ind_eq_countP, sumInt_ind_eq_countP, sumInt_ind_eq_countP, sumInt_ind_eq_countP] at hpt
          have hi12 := two_lines_inter_le_one L1 hL1lt L2 hL2lt hne12
          have hi13 := two_lines_inter_le_one L1 hL1lt L3 hL3lt hne13
          have hi23 := two_lines_inter_le_one L2 hL2lt L3 hL3lt hne23
          have hsz' : pts.countP B' = 8 := hsz8
          omega
      · omega
    rw [ht5] at hlines hinc hpairs
    exact excludeEight (tCount B' 1) (tCount B' 2) (tCount B' 3) (tCount B' 4) ht4
      (by omega) (by omega) (by omega) heven
  · omega

end AG25

/-! ## Part 2: 3D AG(3,5) Realization, Flag Double-Count & Large-Class Dichotomy -/

namespace AG35

def pt3 (x y z : Nat) : Nat := (x % 5) + 5 * (y % 5) + 25 * (z % 5)
def xOf (p : Nat) : Nat := p % 5
def yOf (p : Nat) : Nat := (p / 5) % 5
def zOf (p : Nat) : Nat := (p / 25) % 5

abbrev pts3 : List Nat := List.range 125
abbrev lines775 : List Nat := List.range 775
abbrev planes155 : List Nat := List.range 155

def planeChart (nid d : Nat) (p2 : Nat) : Nat :=
  let u := p2 % 5
  let v := p2 / 5
  if nid = 0 then
    pt3 u v d
  else if nid < 6 then
    let c := nid - 1
    pt3 u (d + 4 * c * v) v
  else
    let idx := nid - 6
    let b := idx / 5
    let c := idx % 5
    pt3 (d + 4 * b * u + 4 * c * v) u v

def line3Pts (lid : Nat) : List Nat :=
  let did := lid / 25
  let b := lid % 25
  let u := b % 5
  let v := b / 5
  if did = 0 then
    [pt3 u v 0, pt3 u v 1, pt3 u v 2, pt3 u v 3, pt3 u v 4]
  else if did < 6 then
    let c := did - 1
    [pt3 u 0 v, pt3 u 1 (v + c), pt3 u 2 (v + 2 * c), pt3 u 3 (v + 3 * c), pt3 u 4 (v + 4 * c)]
  else
    let idx := did - 6
    let db := idx / 5
    let dc := idx % 5
    [pt3 0 u v, pt3 1 (u + db) (v + dc), pt3 2 (u + 2 * db) (v + 2 * dc),
     pt3 3 (u + 3 * db) (v + 3 * dc), pt3 4 (u + 4 * db) (v + 4 * dc)]

def planeNormDot (nid p : Nat) : Nat :=
  let x := xOf p; let y := yOf p; let z := zOf p
  if nid = 0 then z % 5
  else if nid < 6 then (y + (nid - 1) * z) % 5
  else
    let idx := nid - 6
    (x + (idx / 5) * y + (idx % 5) * z) % 5

def onPlane (p pid : Nat) : Bool := planeNormDot (pid / 5) p == pid % 5
def lineInPlane (lid pid : Nat) : Bool := (line3Pts lid).all (fun p => onPlane p pid)

def size3 (B : Nat → Bool) : Nat := pts3.countP B
def occ3 (B : Nat → Bool) (lid : Nat) : Nat := (line3Pts lid).countP B
def planeSize (B : Nat → Bool) (pid : Nat) : Nat :=
  AG25.size (fun p2 => B (planeChart (pid / 5) (pid % 5) p2))

def Blocker3 (B : Nat → Bool) : Prop := ∀ lid < 775, 1 ≤ occ3 B lid
def Blocker54 (B : Nat → Bool) : Prop := Blocker3 B ∧ size3 B = 54

def inv5 (a : Nat) : Nat := match a with | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 4 | _ => 0

def canonicalLineId (p0 p1 : Nat) : Nat :=
  let dx := (xOf p1 + 5 - xOf p0) % 5
  let dy := (yOf p1 + 5 - yOf p0) % 5
  let dz := (zOf p1 + 5 - zOf p0) % 5
  if dx ≠ 0 then
    let inv := inv5 dx
    let db := (dy * inv) % 5
    let dc := (dz * inv) % 5
    let did := 6 + 5 * db + dc
    let t := (5 - xOf p0) % 5
    let u := (yOf p0 + t * db) % 5
    let v := (zOf p0 + t * dc) % 5
    did * 25 + (u + 5 * v)
  else if dy ≠ 0 then
    let inv := inv5 dy
    let c := (dz * inv) % 5
    let did := 1 + c
    let t := (5 - yOf p0) % 5
    let u := xOf p0
    let v := (zOf p0 + t * c) % 5
    did * 25 + (u + 5 * v)
  else
    xOf p0 + 5 * yOf p0

def chartLine3Id (pid L2 : Nat) : Nat :=
  match AG25.linePts L2 with
  | p0 :: p1 :: _ => canonicalLineId (planeChart (pid / 5) (pid % 5) p0) (planeChart (pid / 5) (pid % 5) p1)
  | _ => 0

def planeUnchart (nid p3 : Nat) : Nat :=
  if nid = 0 then xOf p3 + 5 * yOf p3
  else if nid < 6 then xOf p3 + 5 * zOf p3
  else yOf p3 + 5 * zOf p3

def canonicalLine2Id (p0 p1 : Nat) : Nat :=
  let x0 := p0 % 5; let y0 := p0 / 5
  let x1 := p1 % 5; let y1 := p1 / 5
  let dx := (x1 + 5 - x0) % 5
  let dy := (y1 + 5 - y0) % 5
  if dx == 0 then 25 + x0
  else
    let c := (dy * inv5 dx) % 5
    let k := (y0 + 5 - (c * x0) % 5) % 5
    c * 5 + k

def unchartLine2Id (pid lid : Nat) : Nat :=
  match line3Pts lid with
  | p0 :: p1 :: _ => canonicalLine2Id (planeUnchart (pid / 5) p0) (planeUnchart (pid / 5) p1)
  | _ => 0

-- Direction vector of each of the 31 line-direction classes in AG(3,5)
def dirVec (did : Nat) : Nat :=
  if did = 0 then pt3 0 0 1
  else if did < 6 then pt3 0 1 (did - 1)
  else
    let idx := did - 6
    pt3 1 (idx / 5) (idx % 5)

def orthNormals (did : Nat) : List Nat :=
  (List.range 31).filter fun nid => planeNormDot nid (dirVec did) == 0

private def linePlanes (lid : Nat) : List Nat :=
  match line3Pts lid with
  | p0 :: _ => (orthNormals (lid / 25)).map fun nid => nid * 5 + planeNormDot nid p0
  | _ => []

def ptSub (p q : Nat) : Nat :=
  pt3 ((xOf p + 5 - xOf q) % 5) ((yOf p + 5 - yOf q) % 5) ((zOf p + 5 - zOf q) % 5)

-- Syntactically unwrapped Bool checks (zero elaboration unfolding!)
set_option maxHeartbeats 8000000 in
private theorem ck_chartBij_fwd :
    (List.range 31).all (fun nid => (List.range 5).all fun d => AG25.pts.all fun p2 =>
      onPlane (planeChart nid d p2) (nid * 5 + d) && planeUnchart nid (planeChart nid d p2) == p2) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem ck_chartBij_bwd :
    (List.range 31).all (fun nid => pts3.all fun p3 =>
      let d := planeNormDot nid p3; let p2 := planeUnchart nid p3
      decide (p2 < 25) && planeChart nid d p2 == p3) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem ck_chartLines_fwd :
    planes155.all (fun pid => AG25.lines.all fun L2 =>
      let lid := chartLine3Id pid L2
      decide (lid < 775) && lineInPlane lid pid && unchartLine2Id pid lid == L2 &&
      let img := (AG25.linePts L2).map (planeChart (pid / 5) (pid % 5))
      let target := line3Pts lid
      img.all (fun p => target.contains p) && target.all (fun p => img.contains p)) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem ck_chartLines_bwd :
    lines775.all (fun lid => (linePlanes lid).all fun pid =>
      let L2 := unchartLine2Id pid lid
      decide (L2 < 30) && chartLine3Id pid L2 == lid) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem ck_line3Nodup :
    lines775.all (fun lid => let ps := line3Pts lid; ps.length == 5 && ps.all (fun p => decide (p < 125) && ps.count p == 1)) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem ck_orthPencil_len :
    (List.range 31).all (fun did => (orthNormals did).length == 6) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem ck_orthPencil_cov :
    (List.range 31).all (fun did =>
      let ons := orthNormals did
      pts3.all fun d =>
        let cnt := ons.countP (fun nid => planeNormDot nid d == 0)
        let onDir := (line3Pts (did * 25)).contains d
        if onDir then cnt == 6 else cnt == 1) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem ck_line3Affine :
    lines775.all (fun lid =>
      match line3Pts lid with
      | p0 :: rest =>
        let dir := dirVec (lid / 25)
        let x0 := xOf p0; let y0 := yOf p0; let z0 := zOf p0
        let dx := xOf dir; let dy := yOf dir; let dz := zOf dir
        rest == [pt3 (x0 + dx) (y0 + dy) (z0 + dz),
                 pt3 (x0 + 2 * dx) (y0 + 2 * dy) (z0 + 2 * dz),
                 pt3 (x0 + 3 * dx) (y0 + 3 * dy) (z0 + 3 * dz),
                 pt3 (x0 + 4 * dx) (y0 + 4 * dy) (z0 + 4 * dz)]
      | _ => false) = true := by decide +kernel

private theorem planeNormDot_lt5 (nid p : Nat) : planeNormDot nid p < 5 := by
  unfold planeNormDot
  split
  · exact Nat.mod_lt _ (by decide)
  · split <;> exact Nat.mod_lt _ (by decide)

private theorem planeNormDot_pt3 (nid x y z : Nat) :
    planeNormDot nid (pt3 x y z) =
      if nid = 0 then z % 5
      else if nid < 6 then (y % 5 + (nid - 1) * (z % 5)) % 5
      else
        let idx := nid - 6
        (x % 5 + (idx / 5) * (y % 5) + (idx % 5) * (z % 5)) % 5 := by
  unfold planeNormDot pt3 xOf yOf zOf
  have hx : (x % 5 + 5 * (y % 5) + 25 * (z % 5)) % 5 = x % 5 := by omega
  have hy : (x % 5 + 5 * (y % 5) + 25 * (z % 5)) / 5 % 5 = y % 5 := by omega
  have hz : (x % 5 + 5 * (y % 5) + 25 * (z % 5)) / 25 % 5 = z % 5 := by omega
  dsimp only; rw [hx, hy, hz, Nat.mod_mod_of_dvd _ (Nat.dvd_refl 5)]

private theorem mod5_add_mul (a b k : Nat) :
    (a + k * b) % 5 = (a % 5 + k * (b % 5)) % 5 := by
  have h5 : 5 ∣ 5 := Nat.dvd_refl 5
  calc (a + k * b) % 5
      = (a % 5 + (k * b) % 5) % 5 := Nat.add_mod _ _ _
    _ = (a % 5 + ((k % 5) * (b % 5)) % 5) % 5 := by rw [Nat.mul_mod k b 5]
    _ = (a % 5 + (k * (b % 5)) % 5) % 5 := by
          have hm : (k * (b % 5)) % 5 = ((k % 5) * (b % 5)) % 5 := by
            rw [Nat.mul_mod k (b % 5) 5, Nat.mod_mod_of_dvd _ h5]
          rw [hm]
    _ = (a % 5 + k * (b % 5)) % 5 := by
          rw [Nat.add_mod (a % 5) (k * (b % 5)) 5, Nat.mod_mod_of_dvd _ h5]

private theorem mod5_scale_add_mul (c a b k : Nat) :
    (c * ((a + k * b) % 5)) % 5 = (c * (a % 5) + k * (c * (b % 5))) % 5 := by
  rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl 5), mod5_add_mul, ← Nat.mul_mod, Nat.mul_add, Nat.mul_left_comm]

private theorem planeNormDot_lin (nid x0 y0 z0 dx dy dz k : Nat) :
    planeNormDot nid (pt3 (x0 + k * dx) (y0 + k * dy) (z0 + k * dz)) =
    (planeNormDot nid (pt3 x0 y0 z0) + k * planeNormDot nid (pt3 dx dy dz)) % 5 := by
  have h5 : 5 ∣ 5 := Nat.dvd_refl 5
  rw [planeNormDot_pt3, planeNormDot_pt3, planeNormDot_pt3]
  split
  · exact mod5_add_mul z0 dz k
  · split
    · have ha : ((y0 + k * dy) % 5 + (nid - 1) * ((z0 + k * dz) % 5)) % 5 =
                ((y0 % 5 + (nid - 1) * (z0 % 5)) + k * (dy % 5 + (nid - 1) * (dz % 5))) % 5 := by
        rw [Nat.add_mod, Nat.mod_mod_of_dvd _ h5, mod5_add_mul, mod5_scale_add_mul, ← Nat.add_mod]
        have hre : y0 % 5 + k * (dy % 5) + ((nid - 1) * (z0 % 5) + k * ((nid - 1) * (dz % 5))) =
            y0 % 5 + (nid - 1) * (z0 % 5) + k * (dy % 5 + (nid - 1) * (dz % 5)) := by
          rw [Nat.mul_add]; omega
        rw [hre]
      exact ha.trans (mod5_add_mul _ _ k)
    · dsimp only
      let b := (nid - 6) / 5
      let c := (nid - 6) % 5
      change ((x0 + k * dx) % 5 + b * ((y0 + k * dy) % 5) + c * ((z0 + k * dz) % 5)) % 5 =
        ((x0 % 5 + b * (y0 % 5) + c * (z0 % 5)) % 5 + k * ((dx % 5 + b * (dy % 5) + c * (dz % 5)) % 5)) % 5
      have hsum : ((x0 + k * dx) % 5 + b * ((y0 + k * dy) % 5) + c * ((z0 + k * dz) % 5)) % 5 =
          ((x0 % 5 + b * (y0 % 5) + c * (z0 % 5)) + k * (dx % 5 + b * (dy % 5) + c * (dz % 5))) % 5 := by
        have hxy : ((x0 + k * dx) % 5 + b * ((y0 + k * dy) % 5)) % 5 =
            ((x0 % 5 + k * (dx % 5)) + (b * (y0 % 5) + k * (b * (dy % 5)))) % 5 := by
          rw [Nat.add_mod, Nat.mod_mod_of_dvd _ h5, mod5_add_mul, mod5_scale_add_mul, ← Nat.add_mod]
        rw [Nat.add_mod, hxy, mod5_scale_add_mul, ← Nat.add_mod]
        have hre : x0 % 5 + k * (dx % 5) + (b * (y0 % 5) + k * (b * (dy % 5))) + (c * (z0 % 5) + k * (c * (dz % 5))) =
            (x0 % 5 + b * (y0 % 5) + c * (z0 % 5)) + k * (dx % 5 + b * (dy % 5) + c * (dz % 5)) := by
          rw [Nat.mul_add, Nat.mul_add]; omega
        rw [hre]
      exact hsum.trans (mod5_add_mul _ _ k)

private theorem pt3_eta (p : Nat) (hp : p < 125) : pt3 (xOf p) (yOf p) (zOf p) = p := by
  unfold pt3 xOf yOf zOf; omega

private theorem planeNormDot_sub_eq_zero (nid p q : Nat) (hp : p < 125) (hq : q < 125) :
    (planeNormDot nid (ptSub p q) == 0) = (planeNormDot nid p == planeNormDot nid q) := by
  have hlin := planeNormDot_lin nid (xOf q) (yOf q) (zOf q) ((xOf p + 5 - xOf q) % 5) ((yOf p + 5 - yOf q) % 5) ((zOf p + 5 - zOf q) % 5) 1
  simp only [Nat.one_mul] at hlin
  have hpx : (xOf q + (xOf p + 5 - xOf q) % 5) % 5 = xOf p % 5 := by unfold xOf; omega
  have hpy : (yOf q + (yOf p + 5 - yOf q) % 5) % 5 = yOf p % 5 := by unfold yOf; omega
  have hpz : (zOf q + (zOf p + 5 - zOf q) % 5) % 5 = zOf p % 5 := by unfold zOf; omega
  have hptp : pt3 (xOf q + (xOf p + 5 - xOf q) % 5) (yOf q + (yOf p + 5 - yOf q) % 5) (zOf q + (zOf p + 5 - zOf q) % 5) = p := by
    have he := pt3_eta p hp; unfold pt3 at he ⊢; rw [hpx, hpy, hpz]; exact he
  rw [hptp, pt3_eta q hq] at hlin
  have hsub : pt3 ((xOf p + 5 - xOf q) % 5) ((yOf p + 5 - yOf q) % 5) ((zOf p + 5 - zOf q) % 5) = ptSub p q := rfl
  rw [hsub] at hlin
  have h1 := planeNormDot_lt5 nid p
  have h2 := planeNormDot_lt5 nid q
  have h3 := planeNormDot_lt5 nid (ptSub p q)
  cases hc : (planeNormDot nid (ptSub p q) == 0) <;> cases he : (planeNormDot nid p == planeNormDot nid q)
  · rfl
  · exfalso; have := beq_iff_eq.mp he; have : planeNormDot nid (ptSub p q) ≠ 0 := by intro h0; rw [beq_iff_eq.mpr h0] at hc; cases hc
    omega
  · exfalso; have h0 := beq_iff_eq.mp hc; rw [h0] at hlin
    have hneq : planeNormDot nid p ≠ planeNormDot nid q := by intro h; rw [beq_iff_eq.mpr h] at he; cases he
    omega
  · rfl

private theorem pt3_xOf (x y z : Nat) : xOf (pt3 x y z) = x % 5 := by unfold pt3 xOf; omega
private theorem pt3_yOf (x y z : Nat) : yOf (pt3 x y z) = y % 5 := by unfold pt3 yOf; omega
private theorem pt3_zOf (x y z : Nat) : zOf (pt3 x y z) = z % 5 := by unfold pt3 zOf; omega

private theorem line3Pts_mem_iff_sub (lid : Nat) (hlid : lid < 775) (p0 : Nat) (rest : List Nat)
    (hps : line3Pts lid = p0 :: rest) (p : Nat) (hp : p < 125) :
    (line3Pts lid).contains p = (line3Pts ((lid / 25) * 25)).contains (ptSub p p0) := by
  have haf := List.all_eq_true.mp ck_line3Affine lid (List.mem_range.mpr hlid)
  rw [hps] at haf
  have hrest : rest =
      [pt3 (xOf p0 + xOf (dirVec (lid / 25))) (yOf p0 + yOf (dirVec (lid / 25))) (zOf p0 + zOf (dirVec (lid / 25))),
       pt3 (xOf p0 + 2 * xOf (dirVec (lid / 25))) (yOf p0 + 2 * yOf (dirVec (lid / 25))) (zOf p0 + 2 * zOf (dirVec (lid / 25))),
       pt3 (xOf p0 + 3 * xOf (dirVec (lid / 25))) (yOf p0 + 3 * yOf (dirVec (lid / 25))) (zOf p0 + 3 * zOf (dirVec (lid / 25))),
       pt3 (xOf p0 + 4 * xOf (dirVec (lid / 25))) (yOf p0 + 4 * yOf (dirVec (lid / 25))) (zOf p0 + 4 * zOf (dirVec (lid / 25)))] :=
    beq_iff_eq.mp haf
  have h0lt : (lid / 25) * 25 < 775 := by omega
  have haf0 := List.all_eq_true.mp ck_line3Affine ((lid / 25) * 25) (List.mem_range.mpr h0lt)
  have h0hd : ∃ r0, line3Pts ((lid / 25) * 25) = 0 :: r0 := by
    unfold line3Pts
    have hd1 : (lid / 25) * 25 / 25 = lid / 25 := by omega
    have hd2 : (lid / 25) * 25 % 25 = 0 := by omega
    dsimp only; rw [hd1, hd2]
    split
    · exact ⟨_, rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
  obtain ⟨r0, hr0⟩ := h0hd
  rw [hr0] at haf0
  have hd_div : (lid / 25) * 25 / 25 = lid / 25 := by omega
  rw [hd_div] at haf0
  have hr0_eq : r0 =
      [pt3 (xOf 0 + xOf (dirVec (lid / 25))) (yOf 0 + yOf (dirVec (lid / 25))) (zOf 0 + zOf (dirVec (lid / 25))),
       pt3 (xOf 0 + 2 * xOf (dirVec (lid / 25))) (yOf 0 + 2 * yOf (dirVec (lid / 25))) (zOf 0 + 2 * zOf (dirVec (lid / 25))),
       pt3 (xOf 0 + 3 * xOf (dirVec (lid / 25))) (yOf 0 + 3 * yOf (dirVec (lid / 25))) (zOf 0 + 3 * zOf (dirVec (lid / 25))),
       pt3 (xOf 0 + 4 * xOf (dirVec (lid / 25))) (yOf 0 + 4 * yOf (dirVec (lid / 25))) (zOf 0 + 4 * zOf (dirVec (lid / 25)))] :=
    beq_iff_eq.mp haf0
  have hp0lt : p0 < 125 := by
    have hnd3 := List.all_eq_true.mp ck_line3Nodup lid (List.mem_range.mpr hlid)
    simp only [Bool.and_eq_true] at hnd3
    have := List.all_eq_true.mp hnd3.2 p0 (by rw [hps]; exact List.Mem.head _)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1
  have hpt_iff : ∀ a b c : Nat,
      (p == pt3 (xOf p0 + a) (yOf p0 + b) (zOf p0 + c)) =
      (ptSub p p0 == pt3 a b c) := by
    intro a b c
    have h1 : xOf p < 5 := Nat.mod_lt _ (by decide)
    have h2 : yOf p < 5 := Nat.mod_lt _ (by decide)
    have h3 : zOf p < 5 := Nat.mod_lt _ (by decide)
    have h4 : xOf p0 < 5 := Nat.mod_lt _ (by decide)
    have h5 : yOf p0 < 5 := Nat.mod_lt _ (by decide)
    have h6 : zOf p0 < 5 := Nat.mod_lt _ (by decide)
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    constructor
    · intro heq
      have hxx : (xOf p0 + a) % 5 = xOf p := by rw [← pt3_xOf (xOf p0 + a) (yOf p0 + b) (zOf p0 + c), ← heq]
      have hyy : (yOf p0 + b) % 5 = yOf p := by rw [← pt3_yOf (xOf p0 + a) (yOf p0 + b) (zOf p0 + c), ← heq]
      have hzz : (zOf p0 + c) % 5 = zOf p := by rw [← pt3_zOf (xOf p0 + a) (yOf p0 + b) (zOf p0 + c), ← heq]
      unfold ptSub pt3
      have ex : (xOf p + 5 - xOf p0) % 5 = a % 5 := by omega
      have ey : (yOf p + 5 - yOf p0) % 5 = b % 5 := by omega
      have ez : (zOf p + 5 - zOf p0) % 5 = c % 5 := by omega
      rw [Nat.mod_mod_of_dvd _ (Nat.dvd_refl 5), Nat.mod_mod_of_dvd _ (Nat.dvd_refl 5), Nat.mod_mod_of_dvd _ (Nat.dvd_refl 5), ex, ey, ez]
    · intro heq
      have hxx : (xOf p + 5 - xOf p0) % 5 = a % 5 := by
        have := congrArg xOf heq; unfold ptSub at this; rw [pt3_xOf, pt3_xOf, Nat.mod_mod_of_dvd _ (Nat.dvd_refl 5)] at this; exact this
      have hyy : (yOf p + 5 - yOf p0) % 5 = b % 5 := by
        have := congrArg yOf heq; unfold ptSub at this; rw [pt3_yOf, pt3_yOf, Nat.mod_mod_of_dvd _ (Nat.dvd_refl 5)] at this; exact this
      have hzz : (zOf p + 5 - zOf p0) % 5 = c % 5 := by
        have := congrArg zOf heq; unfold ptSub at this; rw [pt3_zOf, pt3_zOf, Nat.mod_mod_of_dvd _ (Nat.dvd_refl 5)] at this; exact this
      rw [← pt3_eta p hp]; unfold pt3
      have ex : xOf p % 5 = (xOf p0 + a) % 5 := by omega
      have ey : yOf p % 5 = (yOf p0 + b) % 5 := by omega
      have ez : zOf p % 5 = (zOf p0 + c) % 5 := by omega
      rw [ex, ey, ez]
  rw [hps, hrest, hr0, hr0_eq]
  simp only [List.contains_cons, List.contains_nil, Bool.or_false, xOf, yOf, zOf, Nat.zero_mod, Nat.zero_div, Nat.zero_add]
  have h0eq : (p == p0) = (ptSub p p0 == 0) := by
    have := hpt_iff 0 0 0
    simp only [Nat.add_zero] at this
    have hp0' : pt3 (xOf p0) (yOf p0) (zOf p0) = p0 := pt3_eta p0 hp0lt
    have hzero : pt3 0 0 0 = 0 := rfl
    simpa [hp0', hzero] using this
  have h1eq := hpt_iff (xOf (dirVec (lid / 25))) (yOf (dirVec (lid / 25))) (zOf (dirVec (lid / 25)))
  have h2eq := hpt_iff (2 * xOf (dirVec (lid / 25))) (2 * yOf (dirVec (lid / 25))) (2 * zOf (dirVec (lid / 25)))
  have h3eq := hpt_iff (3 * xOf (dirVec (lid / 25))) (3 * yOf (dirVec (lid / 25))) (3 * zOf (dirVec (lid / 25)))
  have h4eq := hpt_iff (4 * xOf (dirVec (lid / 25))) (4 * yOf (dirVec (lid / 25))) (4 * zOf (dirVec (lid / 25)))
  simp only [xOf, yOf, zOf] at h1eq h2eq h3eq h4eq
  rw [h0eq, h1eq, h2eq, h3eq, h4eq]

private theorem planeSize_eq_onPlane (B : Nat → Bool) (pid : Nat) (hpid : pid < 155) :
    (planeSize B pid : Int) = sumInt pts3 (fun p => ind (onPlane p pid && B p)) := by
  have hfwd := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ck_chartBij_fwd (pid / 5) (List.mem_range.mpr (by omega))) (pid % 5) (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
  have hbwd_raw := List.all_eq_true.mp (List.all_eq_true.mp ck_chartBij_bwd (pid / 5) (List.mem_range.mpr (by omega)))
  unfold planeSize AG25.size
  rw [← sumInt_ind_eq_countP]
  let f := planeChart (pid / 5) (pid % 5)
  have hsum : sumInt AG25.pts (fun p2 => ind (B (f p2))) =
      sumInt AG25.pts (fun p2 => sumInt pts3 (fun p3 => if f p2 = p3 then ind (onPlane p3 pid && B p3) else 0)) := by
    apply sumInt_congr; intro p2 hp2
    have hfp := hfwd p2 hp2
    simp only [Bool.and_eq_true, beq_iff_eq] at hfp
    have hpid_eq : pid / 5 * 5 + pid % 5 = pid := by omega
    have hf_on : onPlane (f p2) pid = true := by simpa [f, hpid_eq] using hfp.1
    have hlt : f p2 < 125 := by unfold f planeChart pt3; dsimp only; split; exact (by omega); split <;> omega
    have hrew : (sumInt pts3 fun p3 => if f p2 = p3 then ind (onPlane p3 pid && B p3) else 0) =
        sumInt pts3 fun p3 => if f p2 = p3 then ind (onPlane (f p2) pid && B (f p2)) else 0 := by
      apply sumInt_congr; intro p3 _
      by_cases hEq : f p2 = p3
      · subst hEq; rfl
      · simp [hEq]
    rw [hrew, sumInt_range_delta_sym 125 (f p2) hlt, hf_on, Bool.true_and]
  rw [hsum, sumInt_swap]
  apply sumInt_congr; intro p3 hp3
  cases hop : onPlane p3 pid
  · simp only [Bool.false_and, ind, Bool.false_eq_true, ↓reduceIte, ite_self]
    exact sumInt_zero _
  · have h2 := hbwd_raw p3 hp3
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
    have hdot_eq : planeNormDot (pid / 5) p3 = pid % 5 := beq_iff_eq.mp hop
    let p2₀ := planeUnchart (pid / 5) p3
    have hp2₀lt : p2₀ < 25 := h2.1
    have hf0' : f p2₀ = p3 := by simpa [f, hdot_eq] using h2.2
    have huniq : ∀ p2 ∈ AG25.pts, f p2 = p3 ↔ p2 = p2₀ := by
      intro p2 hp2
      constructor
      · intro heq
        have hfp := hfwd p2 hp2
        simp only [Bool.and_eq_true, beq_iff_eq] at hfp
        exact hfp.2.symm.trans (congrArg (planeUnchart (pid / 5)) heq)
      · intro h; exact h ▸ hf0'
    have hrew : sumInt AG25.pts (fun p2 => if f p2 = p3 then ind (true && B p3) else 0) =
        sumInt AG25.pts (fun p2 => if p2 = p2₀ then ind (B p3) else 0) := by
      apply sumInt_congr; intro p2 hp2
      by_cases hEq : p2 = p2₀
      · subst hEq; simp [hf0']
      · have : f p2 ≠ p3 := fun h => hEq ((huniq p2 hp2).mp h)
        simp [hEq, this]
    rw [hrew]
    simpa only [Bool.true_and] using sumInt_range_delta 25 p2₀ hp2₀lt (ind (B p3))

private theorem occ_chart_eq_occ3 (B : Nat → Bool) (pid L2 : Nat) (hpid : pid < 155) (hL2 : L2 < 30) :
    AG25.occ (fun p2 => B (planeChart (pid / 5) (pid % 5) p2)) L2 = occ3 B (chartLine3Id pid L2) := by
  have hline := List.all_eq_true.mp (List.all_eq_true.mp ck_chartLines_fwd pid (List.mem_range.mpr hpid)) L2 (List.mem_range.mpr hL2)
  dsimp only at hline
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hline
  have hlid_lt : chartLine3Id pid L2 < 775 := hline.1.1.1
  have himg_sub := List.all_eq_true.mp hline.2.1
  have htgt_sub := List.all_eq_true.mp hline.2.2
  have hnd3 := List.all_eq_true.mp ck_line3Nodup (chartLine3Id pid L2) (List.mem_range.mpr hlid_lt)
  simp only [Bool.and_eq_true, beq_iff_eq] at hnd3
  have hnd3_cnt : ∀ p ∈ line3Pts (chartLine3Id pid L2), p < 125 ∧ (line3Pts (chartLine3Id pid L2)).count p = 1 := by
    intro p hp
    have := List.all_eq_true.mp hnd3.2 p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this; exact this
  let f := planeChart (pid / 5) (pid % 5)
  have hfwd := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ck_chartBij_fwd (pid / 5) (List.mem_range.mpr (by omega))) (pid % 5) (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
  have heq_int : (AG25.occ (fun p2 => B (f p2)) L2 : Int) = (occ3 B (chartLine3Id pid L2) : Int) := by
    unfold AG25.occ occ3
    have hmap_cnt : (AG25.linePts L2).countP (fun p2 => B (f p2)) = ((AG25.linePts L2).map f).countP B := by
      rw [List.countP_map]; rfl
    rw [hmap_cnt]
    have himg_lt : ∀ p ∈ (AG25.linePts L2).map f, p < 125 := fun p hp =>
      (hnd3_cnt p (List.contains_iff_mem.mp (himg_sub p hp))).1
    have htgt_lt : ∀ p ∈ line3Pts (chartLine3Id pid L2), p < 125 := fun p hp => (hnd3_cnt p hp).1
    rw [sumInt_count_range 125 _ himg_lt B, sumInt_count_range 125 _ htgt_lt B]
    apply sumInt_congr; intro p _
    by_cases hmem : p ∈ line3Pts (chartLine3Id pid L2)
    · have hc3 : (line3Pts (chartLine3Id pid L2)).count p = 1 := (hnd3_cnt p hmem).2
      have hmem_img : p ∈ (AG25.linePts L2).map f := List.contains_iff_mem.mp (htgt_sub p hmem)
      have hc_img : ((AG25.linePts L2).map f).count p = 1 := by
        obtain ⟨a, ha_mem, rfl⟩ := List.mem_map.mp hmem_img
        have ha25 : a < 25 := AG25.linePts_lt L2 hL2 a ha_mem
        have ha_cnt : (AG25.linePts L2).count a = 1 := by
          have h := AG25.linePts_nodup L2 hL2 a ha25
          have hon : AG25.onLine a L2 = true := List.contains_iff_mem.mpr ha_mem
          simpa [hon] using h
        have hcnt_map : ∀ xs : List Nat, (∀ x ∈ xs, x < 25) →
            (xs.map f).count (f a) = xs.count a := by
          intro xs hxs
          induction xs with
          | nil => rfl
          | cons x xs ih =>
            have hx25 : x < 25 := hxs x (List.Mem.head _)
            simp only [List.map_cons, List.count_cons, ih (fun y hy => hxs y (List.Mem.tail _ hy))]
            have hiff : (f x == f a) = (x == a) := by
              cases hxa : (x == a)
              · cases hfx : (f x == f a)
                · rfl
                · exfalso
                  have h1 := (Bool.and_eq_true _ _ |>.mp (hfwd x (List.mem_range.mpr hx25))).2
                  have h2 := (Bool.and_eq_true _ _ |>.mp (hfwd a (List.mem_range.mpr ha25))).2
                  have heq_f : f x = f a := beq_iff_eq.mp hfx
                  have hxa_eq : x = a := (beq_iff_eq.mp h1).symm.trans ((congrArg (planeUnchart (pid / 5)) heq_f).trans (beq_iff_eq.mp h2))
                  rw [beq_iff_eq.mpr hxa_eq] at hxa; cases hxa
              · have := beq_iff_eq.mp hxa; subst this; simp
            rw [hiff]
        rw [hcnt_map (AG25.linePts L2) (AG25.linePts_lt L2 hL2), ha_cnt]
      rw [hc_img, hc3]
    · have hnot_img : p ∉ (AG25.linePts L2).map f := fun hm => hmem (List.contains_iff_mem.mp (himg_sub p hm))
      rw [List.count_eq_zero.mpr hnot_img, List.count_eq_zero.mpr hmem]
  exact Int.ofNat.inj heq_int

theorem plane_is_blocker2 (B : Nat → Bool) (hB : Blocker3 B) (pid : Nat) (hpid : pid < 155) :
    AG25.Blocker (fun p2 => B (planeChart (pid / 5) (pid % 5) p2)) := by
  intro L2 hL2
  rw [occ_chart_eq_occ3 B pid L2 hpid hL2]
  have hline := List.all_eq_true.mp (List.all_eq_true.mp ck_chartLines_fwd pid (List.mem_range.mpr hpid)) L2 (List.mem_range.mpr hL2)
  dsimp only at hline
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hline
  exact hB (chartLine3Id pid L2) hline.1.1.1

theorem planeSize_ge_nine (B : Nat → Bool) (hB : Blocker3 B) (pid : Nat) (hpid : pid < 155) :
    9 ≤ planeSize B pid :=
  AG25.size_ge_nine _ (plane_is_blocker2 B hB pid hpid)

private theorem linePlanes_len (lid : Nat) (hlid : lid < 775) : (linePlanes lid).length = 6 := by
  have hnd3 := List.all_eq_true.mp ck_line3Nodup lid (List.mem_range.mpr hlid)
  simp only [Bool.and_eq_true, beq_iff_eq] at hnd3
  unfold linePlanes
  cases hps : line3Pts lid with
  | nil => rw [hps] at hnd3; simp at hnd3
  | cons p0 rest =>
    rw [List.length_map]
    exact beq_iff_eq.mp (List.all_eq_true.mp ck_orthPencil_len (lid / 25) (List.mem_range.mpr (by omega)))

private theorem lineInPlane_iff_mem_linePlanes (lid : Nat) (hlid : lid < 775) (pid : Nat) (hpid : pid < 155) :
    lineInPlane lid pid = (linePlanes lid).contains pid := by
  have hnd3 := List.all_eq_true.mp ck_line3Nodup lid (List.mem_range.mpr hlid)
  simp only [Bool.and_eq_true, beq_iff_eq] at hnd3
  have haf := List.all_eq_true.mp ck_line3Affine lid (List.mem_range.mpr hlid)
  cases hps : line3Pts lid with
  | nil => rw [hps] at hnd3; simp at hnd3
  | cons p0 rest =>
    rw [hps] at haf
    have hrest : rest =
        [pt3 (xOf p0 + xOf (dirVec (lid / 25))) (yOf p0 + yOf (dirVec (lid / 25))) (zOf p0 + zOf (dirVec (lid / 25))),
         pt3 (xOf p0 + 2 * xOf (dirVec (lid / 25))) (yOf p0 + 2 * yOf (dirVec (lid / 25))) (zOf p0 + 2 * zOf (dirVec (lid / 25))),
         pt3 (xOf p0 + 3 * xOf (dirVec (lid / 25))) (yOf p0 + 3 * yOf (dirVec (lid / 25))) (zOf p0 + 3 * zOf (dirVec (lid / 25))),
         pt3 (xOf p0 + 4 * xOf (dirVec (lid / 25))) (yOf p0 + 4 * yOf (dirVec (lid / 25))) (zOf p0 + 4 * zOf (dirVec (lid / 25)))] :=
      beq_iff_eq.mp haf
    have hp0lt : p0 < 125 := by
      have := List.all_eq_true.mp hnd3.2 p0 (by rw [hps]; exact List.Mem.head _)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1
    have hdirlt : dirVec (lid / 25) < 125 := by unfold dirVec pt3; dsimp only; split; exact (by omega); split <;> omega
    apply Bool.eq_iff_iff.mpr
    unfold lineInPlane linePlanes
    rw [hps, hrest]
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, List.contains_iff_mem, List.mem_map,
      onPlane, beq_iff_eq]
    have hl1 := planeNormDot_lin (pid / 5) (xOf p0) (yOf p0) (zOf p0) (xOf (dirVec (lid / 25))) (yOf (dirVec (lid / 25))) (zOf (dirVec (lid / 25))) 1
    have hl2 := planeNormDot_lin (pid / 5) (xOf p0) (yOf p0) (zOf p0) (xOf (dirVec (lid / 25))) (yOf (dirVec (lid / 25))) (zOf (dirVec (lid / 25))) 2
    have hl3 := planeNormDot_lin (pid / 5) (xOf p0) (yOf p0) (zOf p0) (xOf (dirVec (lid / 25))) (yOf (dirVec (lid / 25))) (zOf (dirVec (lid / 25))) 3
    have hl4 := planeNormDot_lin (pid / 5) (xOf p0) (yOf p0) (zOf p0) (xOf (dirVec (lid / 25))) (yOf (dirVec (lid / 25))) (zOf (dirVec (lid / 25))) 4
    simp only [Nat.one_mul, pt3_eta p0 hp0lt, pt3_eta (dirVec (lid / 25)) hdirlt] at hl1 hl2 hl3 hl4
    rw [hl1, hl2, hl3, hl4]
    have hd0 := planeNormDot_lt5 (pid / 5) p0
    have hdd := planeNormDot_lt5 (pid / 5) (dirVec (lid / 25))
    constructor
    · rintro ⟨h0, h1, _, _, _⟩
      refine ⟨pid / 5, ?_, by omega⟩
      unfold orthNormals
      rw [List.mem_filter]
      refine ⟨List.mem_range.mpr (by omega), beq_iff_eq.mpr (by omega)⟩
    · rintro ⟨nid, hnid_mem, heq_pid⟩
      unfold orthNormals at hnid_mem
      rw [List.mem_filter] at hnid_mem
      have hdot_nid := planeNormDot_lt5 nid p0
      have hnid_eq : nid = pid / 5 := by omega
      subst hnid_eq
      have hdd0 : planeNormDot (pid / 5) (dirVec (lid / 25)) = 0 := beq_iff_eq.mp hnid_mem.2
      rw [hdd0]
      refine ⟨by omega, by omega, by omega, by omega, by omega⟩

private theorem linePlanes_lt (lid : Nat) (hlid : lid < 775) :
    ∀ pid ∈ linePlanes lid, pid < 155 ∧ lineInPlane lid pid = true := by
  intro pid hpid
  have hlt : pid < 155 := by
    unfold linePlanes at hpid
    cases hps : line3Pts lid with
    | nil => rw [hps] at hpid; cases hpid
    | cons p0 rest =>
      rw [hps] at hpid
      obtain ⟨nid, hnid, hEq⟩ := List.mem_map.mp hpid
      unfold orthNormals at hnid
      have hnid31 := List.mem_range.mp (List.mem_filter.mp hnid).1
      have hdot := planeNormDot_lt5 nid p0
      omega
  exact ⟨hlt, (lineInPlane_iff_mem_linePlanes lid hlid pid hlt).trans (List.contains_iff_mem.mpr hpid)⟩

private theorem linePlanes_nodup (lid : Nat) : (linePlanes lid).Nodup := by
  unfold linePlanes
  cases line3Pts lid with
  | nil => exact List.nodup_nil
  | cons p0 rest =>
    have hnd_on : (orthNormals (lid / 25)).Nodup := by
      unfold orthNormals
      exact nodup_filter _ List.nodup_range
    have hinj : ∀ a b, a * 5 + planeNormDot a p0 = b * 5 + planeNormDot b p0 → a = b := by
      intro a b heq
      have ha := planeNormDot_lt5 a p0
      have hb := planeNormDot_lt5 b p0
      omega
    have hgo : ∀ xs : List Nat, xs.Nodup → (xs.map fun nid => nid * 5 + planeNormDot nid p0).Nodup := by
      intro xs hnd; induction xs with
      | nil => exact List.nodup_nil
      | cons a xs ih =>
        have ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hnd'⟩
        intro hm; obtain ⟨b, hb, hEq⟩ := List.mem_map.mp hm
        exact hnot (hinj b a hEq ▸ hb)
    exact hgo _ hnd_on

theorem pencil_sum_eq (B : Nat → Bool) (hB : Blocker54 B) (lid : Nat) (hlid : lid < 775) :
    sumInt (linePlanes lid) (fun pid => (planeSize B pid : Int)) =
    54 + 5 * (occ3 B lid : Int) := by
  have hnd3 := List.all_eq_true.mp ck_line3Nodup lid (List.mem_range.mpr hlid)
  simp only [Bool.and_eq_true, beq_iff_eq] at hnd3
  have hnd3_cnt : ∀ p ∈ line3Pts lid, p < 125 ∧ (line3Pts lid).count p = 1 := by
    intro p hp
    have := List.all_eq_true.mp hnd3.2 p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this; exact this
  have h1 : sumInt (linePlanes lid) (fun pid => (planeSize B pid : Int)) =
      sumInt (linePlanes lid) (fun pid => sumInt pts3 (fun p => ind (onPlane p pid && B p))) :=
    sumInt_congr fun pid hpid => planeSize_eq_onPlane B pid (linePlanes_lt lid hlid pid hpid).1
  rw [h1, sumInt_swap]
  have hcov := List.all_eq_true.mp (List.all_eq_true.mp ck_orthPencil_cov (lid / 25) (List.mem_range.mpr (by omega)))
  cases hps : line3Pts lid with
  | nil => rw [hps] at hnd3; simp at hnd3
  | cons p0 rest =>
    have hp0lt : p0 < 125 := (hnd3_cnt p0 (by rw [hps]; exact List.Mem.head _)).1
    have h2 : sumInt pts3 (fun p => sumInt (linePlanes lid) (fun pid => ind (onPlane p pid && B p))) =
        sumInt pts3 (fun p => ind (B p) + 5 * ind ((line3Pts lid).contains p && B p)) := by
      apply sumInt_congr; intro p hp
      have hplt := List.mem_range.mp hp
      cases hBp : B p
      · simp only [Bool.and_false, ind, Bool.false_eq_true, ↓reduceIte, Int.mul_zero, Int.add_zero]
        exact sumInt_zero _
      · simp only [Bool.and_true, sumInt_ind_eq_countP]
        have hcnt_eq : (linePlanes lid).countP (fun pid => onPlane p pid) =
            (orthNormals (lid / 25)).countP (fun nid => planeNormDot nid (ptSub p p0) == 0) := by
          unfold linePlanes; rw [hps, List.countP_map]
          have hfn : (fun nid => onPlane p (nid * 5 + planeNormDot nid p0)) =
              (fun nid => planeNormDot nid (ptSub p p0) == 0) := by
            funext nid
            unfold onPlane
            have hd := planeNormDot_lt5 nid p0
            have hdiv : (nid * 5 + planeNormDot nid p0) / 5 = nid := by omega
            have hmod : (nid * 5 + planeNormDot nid p0) % 5 = planeNormDot nid p0 := by omega
            rw [hdiv, hmod, planeNormDot_sub_eq_zero nid p p0 hplt hp0lt]
          simpa [Function.comp_def] using congrArg (List.countP · (orthNormals (lid / 25))) hfn
        rw [hcnt_eq]
        have hsub_lt : ptSub p p0 < 125 := by unfold ptSub pt3; omega
        have hcp := hcov (ptSub p p0) (List.mem_range.mpr hsub_lt)
        have hmiff := line3Pts_mem_iff_sub lid hlid p0 rest hps p hplt
        rw [hmiff]
        cases hmem : (line3Pts ((lid / 25) * 25)).contains (ptSub p p0)
        · simp only [hmem, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hcp; rw [hcp]; simp [ind]
        · simp only [hmem, ↓reduceIte, beq_iff_eq] at hcp; rw [hcp]; simp [ind]
    rw [h2, sumInt_add, sumInt_mul_left, sumInt_ind_eq_countP]
    have hsz : (pts3.countP B : Int) = 54 := by have := hB.2; unfold size3 at this; omega
    have hocc : sumInt pts3 (fun p => ind ((line3Pts lid).contains p && B p)) = (occ3 B lid : Int) := by
      unfold occ3
      rw [sumInt_count_range 125 (line3Pts lid) (fun p hp => (hnd3_cnt p hp).1) B]
      apply sumInt_congr; intro p _
      cases hmem : (line3Pts lid).contains p
      · have hnm : p ∉ line3Pts lid := fun h => by rw [List.contains_iff_mem.mpr h] at hmem; cases hmem
        rw [List.count_eq_zero.mpr hnm]; simp [ind]
      · rw [(hnd3_cnt p (List.contains_iff_mem.mp hmem)).2]; simp [ind]
    rw [hsz, hocc]

theorem singleton_bound (B : Nat → Bool) (hB : Blocker54 B) (pid : Nat) (hpid : pid < 155)
    (h1 : 0 < AG25.tCount (fun p2 => B (planeChart (pid / 5) (pid % 5) p2)) 1) :
    (planeSize B pid : Int) + 5 * 9 ≤ 54 + 5 := by
  let B2 := fun p2 => B (planeChart (pid / 5) (pid % 5) p2)
  have hex : AG25.lines.any (fun L2 => AG25.occ B2 L2 == 1) = true := by
    have h1' : 0 < AG25.lines.countP (fun L2 => AG25.occ B2 L2 == 1) := h1
    cases ha : AG25.lines.any (fun L2 => AG25.occ B2 L2 == 1)
    · exfalso
      have h0 : AG25.lines.countP (fun L2 => AG25.occ B2 L2 == 1) = 0 := by
        rw [List.countP_eq_zero]; intro L2 hL2
        cases h : (AG25.occ B2 L2 == 1); · simp
        · exfalso; have := (List.any_eq_true (p := fun L => AG25.occ B2 L == 1)).mpr ⟨L2, hL2, h⟩; rw [ha] at this; cases this
      omega
    · rfl
  obtain ⟨L2, hL2, hocc1⟩ := List.any_eq_true.mp hex
  let lid := chartLine3Id pid L2
  have hline := List.all_eq_true.mp (List.all_eq_true.mp ck_chartLines_fwd pid (List.mem_range.mpr hpid)) L2 hL2
  dsimp only at hline
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hline
  have hlid_lt : lid < 775 := hline.1.1.1
  have hin : lineInPlane lid pid = true := hline.1.1.2
  have hocc3_1 : occ3 B lid = 1 := by
    rw [← occ_chart_eq_occ3 B pid L2 hpid (List.mem_range.mp hL2)]
    exact beq_iff_eq.mp hocc1
  have hpencil := pencil_sum_eq B hB lid hlid_lt
  rw [hocc3_1] at hpencil
  have hplen : (linePlanes lid).length = 6 := linePlanes_len lid hlid_lt
  have hpmem : pid ∈ linePlanes lid :=
    List.contains_iff_mem.mp ((lineInPlane_iff_mem_linePlanes lid hlid_lt pid hpid).symm.trans hin)
  have hpnd : (linePlanes lid).Nodup := linePlanes_nodup lid
  have hge : ∀ p ∈ linePlanes lid, (if p = pid then (planeSize B pid : Int) else 9) ≤ (planeSize B p : Int) := by
    intro p hp
    by_cases hEq : p = pid
    · subst hEq; simp
    · simp only [hEq, ↓reduceIte]
      have := planeSize_ge_nine B hB.1 p (linePlanes_lt lid hlid_lt p hp).1
      omega
  have hsum_ge := sumInt_le hge
  have hsum_val : ∀ xs : List Nat, xs.Nodup → pid ∈ xs →
      sumInt xs (fun p => if p = pid then (planeSize B pid : Int) else 9) =
      (planeSize B pid : Int) + ((xs.length : Int) - 1) * 9 := by
    intro xs; induction xs with
    | nil => intro _ hm; nomatch hm
    | cons a rest ih =>
      intro hnd hm
      have ⟨hnot, hnd_r⟩ := List.nodup_cons.mp hnd
      simp only [sumInt_cons, List.length_cons, Int.natCast_add, Int.natCast_one]
      by_cases ha : a = pid
      · subst ha
        have hrest9 : sumInt rest (fun p => if p = a then (planeSize B a : Int) else 9) = (rest.length : Int) * 9 :=
          (sumInt_congr fun p hp => by have : p ≠ a := fun h => hnot (h ▸ hp); simp [this]).trans (sumInt_const rest 9)
        simp only [↓reduceIte, hrest9]; omega
      · have hmr : pid ∈ rest := by cases hm with | head => exact absurd rfl ha | tail _ h => exact h
        simp only [ha, ↓reduceIte, ih hnd_r hmr]
        have hlen_pos : 1 ≤ (rest.length : Int) := by cases rest with | nil => nomatch hmr | cons => simp; omega
        omega
  rw [hsum_val (linePlanes lid) hpnd hpmem, hplen] at hsum_ge
  omega

theorem parallelClass_sum (B : Nat → Bool) (hB : Blocker54 B) (nid : Nat) (hnid : nid < 31) :
    (planeSize B (nid * 5) : Int) + planeSize B (nid * 5 + 1) + planeSize B (nid * 5 + 2) +
    planeSize B (nid * 5 + 3) + planeSize B (nid * 5 + 4) = 54 := by
  have hlist : (planeSize B (nid * 5) : Int) + planeSize B (nid * 5 + 1) + planeSize B (nid * 5 + 2) +
      planeSize B (nid * 5 + 3) + planeSize B (nid * 5 + 4) =
      sumInt (List.range 5) (fun d => (planeSize B (nid * 5 + d) : Int)) := by
    simp [List.range, List.range.loop, sumInt_cons, sumInt_nil]; omega
  rw [hlist, sumInt_congr (fun d hd => planeSize_eq_onPlane B (nid * 5 + d) (by have := List.mem_range.mp hd; omega)), sumInt_swap]
  have h2 : sumInt pts3 (fun p => sumInt (List.range 5) (fun d => ind (onPlane p (nid * 5 + d) && B p))) =
      sumInt pts3 (fun p => ind (B p)) := by
    apply sumInt_congr; intro p _
    have hdot : planeNormDot nid p < 5 := planeNormDot_lt5 nid p
    have hdiv : ∀ d < 5, (nid * 5 + d) / 5 = nid ∧ (nid * 5 + d) % 5 = d := fun d hd => by omega
    cases hBp : B p
    · simp only [Bool.and_false, ind, Bool.false_eq_true, ↓reduceIte]; exact sumInt_zero _
    · simp only [Bool.and_true, ind, ↓reduceIte, List.range, List.range.loop, sumInt_cons, sumInt_nil, Int.add_zero, onPlane]
      have d0 := hdiv 0 (by decide); have d1 := hdiv 1 (by decide); have d2 := hdiv 2 (by decide)
      have d3 := hdiv 3 (by decide); have d4 := hdiv 4 (by decide)
      rw [d0.1, d0.2, d1.1, d1.2, d2.1, d2.2, d3.1, d3.2, d4.1, d4.2]
      have hc : planeNormDot nid p = 0 ∨ planeNormDot nid p = 1 ∨ planeNormDot nid p = 2 ∨
        planeNormDot nid p = 3 ∨ planeNormDot nid p = 4 := by omega
      rcases hc with h | h | h | h | h <;> simp [h]
  rw [h2, sumInt_ind_eq_countP]; have := hB.2; unfold size3 at this; omega

def kCoeff (i : Nat) : Int :=
  match i with | 1 => 6 | 2 => 9 | 3 => 7 | 4 => 0 | 5 => -7 | _ => 0

def planeW (B : Nat → Bool) (pid : Nat) : Int :=
  let B2 := fun p2 => B (planeChart (pid / 5) (pid % 5) p2)
  let s : Int := planeSize B pid
  (6 * s - 59) * 6 * (AG25.tCount B2 1 : Int) +
  (6 * s - 64) * 9 * (AG25.tCount B2 2 : Int) +
  (6 * s - 69) * 7 * (AG25.tCount B2 3 : Int) +
  (6 * s - 74) * 0 * (AG25.tCount B2 4 : Int) -
  (6 * s - 79) * 7 * (AG25.tCount B2 5 : Int)

theorem total_planeW_eq_zero (B : Nat → Bool) (hB : Blocker54 B) :
    sumInt planes155 (fun pid => planeW B pid) = 0 := by
  have hflag : ∀ pid < 155,
      planeW B pid = sumInt lines775 (fun lid =>
        if lineInPlane lid pid then
          kCoeff (occ3 B lid) * (6 * (planeSize B pid : Int) - 54 - 5 * (occ3 B lid : Int))
        else 0) := by
    intro pid hpid
    let B2 := fun p2 => B (planeChart (pid / 5) (pid % 5) p2)
    have hB2 := plane_is_blocker2 B hB.1 pid hpid
    let s : Int := planeSize B pid
    have hL2 : planeW B pid = sumInt AG25.lines (fun L2 =>
        kCoeff (AG25.occ B2 L2) * (6 * s - 54 - 5 * (AG25.occ B2 L2 : Int))) := by
      have h1 : sumInt AG25.lines (fun L2 =>
          kCoeff (AG25.occ B2 L2) * (6 * s - 54 - 5 * (AG25.occ B2 L2 : Int))) =
          sumInt AG25.lines (fun L2 =>
            ((6 * s - 59) * 6) * ind (AG25.occ B2 L2 == 1) +
            ((6 * s - 64) * 9) * ind (AG25.occ B2 L2 == 2) +
            ((6 * s - 69) * 7) * ind (AG25.occ B2 L2 == 3) +
            ((6 * s - 79) * (-7)) * ind (AG25.occ B2 L2 == 5)) := by
        apply sumInt_congr; intro L2 hL2m
        have hL2lt := List.mem_range.mp hL2m
        have hlo : 1 ≤ AG25.occ B2 L2 := hB2 L2 hL2lt
        have hhi : AG25.occ B2 L2 ≤ 5 := AG25.occ_le_five B2 L2 hL2lt
        have hc : AG25.occ B2 L2 = 1 ∨ AG25.occ B2 L2 = 2 ∨ AG25.occ B2 L2 = 3 ∨
          AG25.occ B2 L2 = 4 ∨ AG25.occ B2 L2 = 5 := by omega
        rcases hc with h | h | h | h | h
        · rw [h]; dsimp only [kCoeff, ind]; simp; omega
        · rw [h]; dsimp only [kCoeff, ind]; simp; omega
        · rw [h]; dsimp only [kCoeff, ind]; simp; omega
        · rw [h]; dsimp only [kCoeff, ind]; simp
        · rw [h]; dsimp only [kCoeff, ind]; simp; omega
      rw [h1]; simp only [sumInt_add, sumInt_mul_left, sumInt_ind_eq_countP]
      unfold planeW; dsimp only [B2, s]
      have hz0 : (6 * (planeSize B pid : Int) - 74) * 0 * (AG25.tCount B2 4 : Int) = 0 := by rw [Int.mul_zero, Int.zero_mul]
      change _ + _ + _ + (6 * (planeSize B pid : Int) - 74) * 0 * (AG25.tCount B2 4 : Int) - _ = _
      rw [hz0]
      unfold AG25.tCount
      have hneg : ∀ x y : Int, x * (-7) * y = -(x * 7 * y) := fun x y => by rw [Int.mul_neg, Int.neg_mul]
      rw [hneg]; omega
    rw [hL2]
    have hmap_ok := List.all_eq_true.mp (List.all_eq_true.mp ck_chartLines_fwd pid (List.mem_range.mpr hpid))
    have hbwd_all := List.all_eq_true.mp ck_chartLines_bwd
    let g := fun lid => if lineInPlane lid pid then
      kCoeff (occ3 B lid) * (6 * s - 54 - 5 * (occ3 B lid : Int)) else 0
    have hpush : sumInt AG25.lines (fun L2 => kCoeff (AG25.occ B2 L2) * (6 * s - 54 - 5 * (AG25.occ B2 L2 : Int))) =
        sumInt AG25.lines (fun L2 => sumInt lines775 (fun lid => if chartLine3Id pid L2 = lid then g lid else 0)) := by
      apply sumInt_congr; intro L2 hL2m
      have hl := hmap_ok L2 hL2m
      dsimp only at hl
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hl
      have hrew : sumInt lines775 (fun lid => if chartLine3Id pid L2 = lid then g lid else 0) =
          sumInt lines775 (fun lid => if chartLine3Id pid L2 = lid then g (chartLine3Id pid L2) else 0) :=
        sumInt_congr fun lid _ => by by_cases hEq : chartLine3Id pid L2 = lid <;> simp [hEq]
      rw [hrew, sumInt_range_delta_sym 775 (chartLine3Id pid L2) hl.1.1.1]
      dsimp only [g]; rw [hl.1.1.2]; simp only [↓reduceIte]
      exact congrArg (fun n => kCoeff n * (6 * s - 54 - 5 * (n : Int))) (occ_chart_eq_occ3 B pid L2 hpid (List.mem_range.mp hL2m))
    rw [hpush, sumInt_swap]
    apply sumInt_congr; intro lid hlid
    have hlid_lt := List.mem_range.mp hlid
    cases hin : lineInPlane lid pid
    · dsimp only [g]; simp only [hin, Bool.false_eq_true, ↓reduceIte, ite_self]; exact sumInt_zero _
    · have hpmem : pid ∈ linePlanes lid :=
        List.contains_iff_mem.mp ((lineInPlane_iff_mem_linePlanes lid hlid_lt pid hpid).symm.trans hin)
      have h2 := List.all_eq_true.mp (hbwd_all lid hlid) pid hpmem
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
      let L2₀ := unchartLine2Id pid lid
      have hL2₀lt : L2₀ < 30 := h2.1
      have hEq0' : chartLine3Id pid L2₀ = lid := h2.2
      have huniq : ∀ L2 ∈ AG25.lines, chartLine3Id pid L2 = lid ↔ L2 = L2₀ := by
        intro L2 hL2
        constructor
        · intro heq
          have hl := hmap_ok L2 hL2
          dsimp only at hl
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hl
          exact hl.1.2.symm.trans (congrArg (unchartLine2Id pid) heq)
        · intro h; exact h ▸ hEq0'
      have hrew : sumInt AG25.lines (fun L2 => if chartLine3Id pid L2 = lid then g lid else 0) =
          sumInt AG25.lines (fun L2 => if L2 = L2₀ then g lid else 0) :=
        sumInt_congr fun L2 hL2 => by
          by_cases hEq : L2 = L2₀
          · subst hEq; simp [hEq0']
          · have : chartLine3Id pid L2 ≠ lid := fun h => hEq ((huniq L2 hL2).mp h); simp [hEq, this]
      rw [hrew, sumInt_range_delta 30 L2₀ hL2₀lt]
      dsimp only [g, s]; rw [hin]
  rw [sumInt_congr (fun pid hpid => hflag pid (List.mem_range.mp hpid)), sumInt_swap]
  have hz : sumInt lines775 (fun lid => sumInt planes155 (fun pid =>
      if lineInPlane lid pid then kCoeff (occ3 B lid) * (6 * (planeSize B pid : Int) - 54 - 5 * (occ3 B lid : Int)) else 0)) =
      sumInt lines775 (fun _ => 0) := by
    apply sumInt_congr; intro lid hlid
    have hlid_lt := List.mem_range.mp hlid
    have hplen := linePlanes_len lid hlid_lt
    have hsum_lp : sumInt planes155 (fun pid =>
        if lineInPlane lid pid then kCoeff (occ3 B lid) * (6 * (planeSize B pid : Int) - 54 - 5 * (occ3 B lid : Int)) else 0) =
        sumInt (linePlanes lid) (fun pid =>
          kCoeff (occ3 B lid) * (6 * (planeSize B pid : Int) - 54 - 5 * (occ3 B lid : Int))) := by
      let hfn := fun pid => kCoeff (occ3 B lid) * (6 * (planeSize B pid : Int) - 54 - 5 * (occ3 B lid : Int))
      have h1 : sumInt (linePlanes lid) hfn =
          sumInt (linePlanes lid) (fun pid => sumInt planes155 (fun q => if q = pid then hfn q else 0)) := by
        apply sumInt_congr; intro pid hpid
        have hplt := (linePlanes_lt lid hlid_lt pid hpid).1
        have hr : sumInt planes155 (fun q => if q = pid then hfn q else 0) =
            sumInt planes155 (fun q => if q = pid then hfn pid else 0) :=
          sumInt_congr fun q _ => by by_cases hEq : q = pid <;> simp [hEq]
        rw [hr, sumInt_range_delta 155 pid hplt]
      rw [h1, sumInt_swap]
      apply sumInt_congr; intro q hq
      have hqiff : lineInPlane lid q = (linePlanes lid).contains q :=
        lineInPlane_iff_mem_linePlanes lid hlid_lt q (List.mem_range.mp hq)
      rw [hqiff]
      have hcnt : ∀ xs : List Nat, xs.Nodup →
          sumInt xs (fun pid => if q = pid then hfn q else 0) = if xs.contains q then hfn q else 0 := by
        intro xs hnd; induction xs with
        | nil => rfl
        | cons a rest ih =>
          have ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
          simp only [sumInt_cons, List.contains_cons]
          by_cases hqa : q = a
          · subst hqa
            have hc : rest.contains q = false := by
              cases h : rest.contains q; · rfl
              · exact absurd (List.contains_iff_mem.mp h) hnot
            rw [ih hnd', hc]; simp
          · have hneq : (q == a) = false := beq_false_of_ne hqa
            rw [ih hnd', hneq]; simp [hqa]
      exact (hcnt (linePlanes lid) (linePlanes_nodup lid)).symm
    rw [hsum_lp, sumInt_mul_left]
    have hsum_inner : sumInt (linePlanes lid) (fun pid => 6 * (planeSize B pid : Int) - 54 - 5 * (occ3 B lid : Int)) = 0 := by
      have hrew : sumInt (linePlanes lid) (fun pid => 6 * (planeSize B pid : Int) - 54 - 5 * (occ3 B lid : Int)) =
          sumInt (linePlanes lid) (fun pid => 6 * (planeSize B pid : Int) + (-(54 + 5 * (occ3 B lid : Int)))) :=
        sumInt_congr fun pid _ => by omega
      rw [hrew, sumInt_add, sumInt_mul_left, sumInt_const, hplen, pencil_sum_eq B hB lid hlid_lt]
      omega
    rw [hsum_inner, Int.mul_zero]
  rw [hz, sumInt_zero]

private def envelope (s w : Int) : Prop :=
  9 ≤ s ∧ s ≤ 15 ∧
  (s ≤ 12 → 945 * (s - 9) - 1650 ≤ w) ∧
  (s = 13 → 2121 ≤ w) ∧ (s = 14 → 2835 ≤ w) ∧ (s = 15 → 3770 ≤ w)

set_option maxHeartbeats 2000000 in
private theorem localBound (B : Nat → Bool) (hB : Blocker54 B) (pid : Nat) (hpid : pid < 155)
    (hu : (planeSize B pid : Int) ≤ 15) :
    envelope (planeSize B pid) (planeW B pid) := by
  let B2 := fun p2 => B (planeChart (pid / 5) (pid % 5) p2)
  have hB2 := plane_is_blocker2 B hB.1 pid hpid
  have hlo : (9 : Int) ≤ planeSize B pid := by have := planeSize_ge_nine B hB.1 pid hpid; omega
  have hlines := AG25.lines_sum B2 hB2
  have hinc : (AG25.tCount B2 1 : Int) + 2 * AG25.tCount B2 2 + 3 * AG25.tCount B2 3 + 4 * AG25.tCount B2 4 + 5 * AG25.tCount B2 5 =
      6 * (planeSize B pid : Int) := AG25.incidence_sum B2 hB2
  have hpairs : 2 * (AG25.tCount B2 2 : Int) + 6 * AG25.tCount B2 3 + 12 * AG25.tCount B2 4 + 20 * AG25.tCount B2 5 =
      (planeSize B pid : Int) * ((planeSize B pid : Int) - 1) := AG25.pairs_sum B2 hB2
  have hE : (planeSize B pid : Int) % 2 = 0 →
      6 ≤ (AG25.tCount B2 2 : Int) + AG25.tCount B2 4 ∧
      ((AG25.tCount B2 2 : Int) + AG25.tCount B2 4 = 8 →
        9 * (AG25.tCount B2 2 : Int) + 13 * AG25.tCount B2 4 - 3 * (planeSize B pid : Int) ≤ 56) := by
    intro hev
    obtain ⟨hp, a, b, c, d, e, f, ha, hb, hc, hd, he, hf, hs, hon, hoff, hle⟩ :=
      AG25.evenData_of_blocker B2 hB2 hev
    have hs' : a + b + c = (planeSize B pid : Int) := hs
    refine ⟨hp, fun h8 => ?_⟩
    have hle' : 6 * b + 20 * c + 2 * d + 12 * e + 30 * f ≤ 56 := by rw [h8] at hle; omega
    omega
  have hO : (planeSize B pid : Int) % 2 = 1 →
      6 ≤ 30 - (AG25.tCount B2 2 : Int) - AG25.tCount B2 4 ∧
      25 - (planeSize B pid : Int) ≤ 3 * (AG25.tCount B2 2 : Int) + AG25.tCount B2 4 :=
    fun hodd => AG25.oddData_of_blocker B2 hB2 hodd
  have hsing : 0 < (AG25.tCount B2 1 : Int) → (planeSize B pid : Int) + 5 * 9 ≤ 54 + 5 :=
    fun hpos => singleton_bound B hB pid hpid (Int.ofNat_lt.mp hpos)
  let s : Int := planeSize B pid
  let u : Int := AG25.tCount B2 1
  let v : Int := AG25.tCount B2 2
  let w : Int := AG25.tCount B2 3
  let x : Int := AG25.tCount B2 4
  let y : Int := AG25.tCount B2 5
  have hnn : 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ 0 ≤ x ∧ 0 ≤ y :=
    ⟨Int.natCast_nonneg _, Int.natCast_nonneg _, Int.natCast_nonneg _, Int.natCast_nonneg _, Int.natCast_nonneg _⟩
  change envelope s ((6 * s - 59) * 6 * u + (6 * s - 64) * 9 * v + (6 * s - 69) * 7 * w +
    (6 * s - 74) * 0 * x - (6 * s - 79) * 7 * y)
  have hs : s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 := by omega
  rcases hs with h | h | h | h | h | h | h
  all_goals
    have hlines' : u + v + w + x + y = 30 := hlines
    have hinc' : u + 2 * v + 3 * w + 4 * x + 5 * y = 6 * s := hinc
    have hpairs' : 2 * v + 6 * w + 12 * x + 20 * y = s * (s - 1) := hpairs
    have hE' : s % 2 = 0 → 6 ≤ v + x ∧ (v + x = 8 → 9 * v + 13 * x - 3 * s ≤ 56) := hE
    have hO' : s % 2 = 1 → 6 ≤ 30 - v - x ∧ 25 - s ≤ 3 * v + x := hO
    have hsing' : 0 < u → s + 45 ≤ 59 := hsing
    rw [h] at hinc' hpairs' hE' hO' hsing' ⊢
    simp only [envelope] at *
    first
    | omega
    | have hy : y = 0 ∨ y = 1 ∨ 2 ≤ y := by omega
      rcases hy with hy | hy | hy <;> omega

private def allowance (x d : Int) : Prop :=
  0 ≤ x ∧ d ≤ 250 ∧ (x ≤ 5 → d ≤ 240) ∧ (x ≤ 4 → d ≤ 9) ∧ (x ≤ 3 → d ≤ 0)

private theorem combine {x y u v : Int} (a : allowance x u) (b : allowance y v)
    (h : x + y ≤ 9) : allowance (x + y) (u + v) := by
  unfold allowance at *; omega

private theorem classBound (B : Nat → Bool) (hB : Blocker54 B) (nid : Nat) (hnid : nid < 31)
    (hsmall : ∀ d < 5, planeSize B (nid * 5 + d) ≤ 15) :
    5 ≤ sumInt (List.range 5) (fun d => planeW B (nid * 5 + d)) := by
  have hloss : ∀ d < 5, allowance ((planeSize B (nid * 5 + d) : Int) - 9)
      (945 * ((planeSize B (nid * 5 + d) : Int) - 9) - 1650 - planeW B (nid * 5 + d)) := by
    intro d hd
    have hb := localBound B hB (nid * 5 + d) (by omega) (by have := hsmall d hd; omega)
    unfold envelope at hb; unfold allowance; omega
  have htot := parallelClass_sum B hB nid hnid
  have h0eq : nid * 5 + 0 = nid * 5 := by omega
  have l0 := planeSize_ge_nine B hB.1 (nid * 5 + 0) (by omega)
  rw [h0eq] at l0
  have l1 := planeSize_ge_nine B hB.1 (nid * 5 + 1) (by omega)
  have l2 := planeSize_ge_nine B hB.1 (nid * 5 + 2) (by omega)
  have l3 := planeSize_ge_nine B hB.1 (nid * 5 + 3) (by omega)
  have l4 := planeSize_ge_nine B hB.1 (nid * 5 + 4) (by omega)
  have hl0 := hloss 0 (by decide); rw [h0eq] at hl0
  have ab := combine hl0 (hloss 1 (by decide)) (by omega)
  have abc := combine ab (hloss 2 (by decide)) (by omega)
  have abcd := combine abc (hloss 3 (by decide)) (by omega)
  have allL := (combine abcd (hloss 4 (by decide)) (by omega)).2.1
  simp only [List.range, List.range.loop, sumInt_cons, sumInt_nil, Int.add_zero, Nat.add_zero]
  omega

/-- **End-to-End Geometric Realization Theorem for AG(3,5):** -/
theorem blocker54_exists_large_plane (B : Nat → Bool) (hB : Blocker54 B) :
    ∃ nid < 31, (∃ d < 5, 16 ≤ planeSize B (nid * 5 + d)) ∧
      (∀ d < 5, 9 ≤ planeSize B (nid * 5 + d)) ∧
      (planeSize B (nid * 5) + planeSize B (nid * 5 + 1) + planeSize B (nid * 5 + 2) +
       planeSize B (nid * 5 + 3) + planeSize B (nid * 5 + 4) = 54) := by
  have hex : (List.range 31).any (fun nid => (List.range 5).any (fun d => decide (16 ≤ planeSize B (nid * 5 + d)))) = true := by
    cases ha : (List.range 31).any (fun nid => (List.range 5).any (fun d => decide (16 ≤ planeSize B (nid * 5 + d))))
    · exfalso
      have hsmall : ∀ nid < 31, ∀ d < 5, planeSize B (nid * 5 + d) ≤ 15 := by
        intro nid hnid d hd
        by_cases h16 : 16 ≤ planeSize B (nid * 5 + d)
        · exfalso
          have h1 : (List.range 5).any (fun d => decide (16 ≤ planeSize B (nid * 5 + d))) = true :=
            List.any_eq_true.mpr ⟨d, List.mem_range.mpr hd, decide_eq_true h16⟩
          have h2 := (List.any_eq_true (p := fun nid => (List.range 5).any (fun d => decide (16 ≤ planeSize B (nid * 5 + d))))).mpr ⟨nid, List.mem_range.mpr hnid, h1⟩
          rw [ha] at h2; cases h2
        · omega
      have htot0 := total_planeW_eq_zero B hB
      have hsplit : sumInt planes155 (fun pid => planeW B pid) =
          sumInt (List.range 31) (fun nid => sumInt (List.range 5) (fun d => planeW B (nid * 5 + d))) := by
        have heq : planes155 = (List.range 31).flatMap (fun nid => (List.range 5).map (fun d => nid * 5 + d)) := by decide
        rw [heq, sumInt_flatMap]
        apply sumInt_congr; intro nid _; simp [sumInt, List.map_map, Function.comp_def]
      rw [hsplit] at htot0
      have hge5 : sumInt (List.range 31) (fun _ => (5 : Int)) ≤
          sumInt (List.range 31) (fun nid => sumInt (List.range 5) (fun d => planeW B (nid * 5 + d))) :=
        sumInt_le (fun nid hnid => classBound B hB nid (List.mem_range.mp hnid) (hsmall nid (List.mem_range.mp hnid)))
      rw [sumInt_const, List.length_range] at hge5; omega
    · rfl
  obtain ⟨nid, hnid, hd_any⟩ := List.any_eq_true.mp hex
  obtain ⟨d, hd, h16⟩ := List.any_eq_true.mp hd_any
  have hnid_lt := List.mem_range.mp hnid
  have hd_lt := List.mem_range.mp hd
  refine ⟨nid, hnid_lt, ⟨d, hd_lt, of_decide_eq_true h16⟩,
    fun d' hd' => planeSize_ge_nine B hB.1 (nid * 5 + d') (by omega), ?_⟩
  have := parallelClass_sum B hB nid hnid_lt; omega

/-- Every plane of size `≥ 16` in a 54-point blocker has `≤ 3` holes on every planar line. -/
theorem large_plane_holes_le_three (B : Nat → Bool) (hB : Blocker54 B) (pid : Nat) (hpid : pid < 155)
    (h16 : 16 ≤ planeSize B pid) (L2 : Nat) (hL2 : L2 < 30) :
    (AG25.linePts L2).countP (fun p2 => !(B (planeChart (pid / 5) (pid % 5) p2))) ≤ 3 := by
  let B2 := fun p2 => B (planeChart (pid / 5) (pid % 5) p2)
  have hB2 := plane_is_blocker2 B hB.1 pid hpid
  have hge1 : 1 ≤ AG25.occ B2 L2 := hB2 L2 hL2
  have hne1 : AG25.occ B2 L2 ≠ 1 := by
    intro hocc1
    have ht1 : 0 < AG25.tCount B2 1 := by
      unfold AG25.tCount
      cases h0 : AG25.lines.countP (fun L => AG25.occ B2 L == 1)
      · exfalso
        have := (List.countP_eq_zero.mp h0) L2 (List.mem_range.mpr hL2)
        simp [hocc1] at this
      · omega
    have hsb := singleton_bound B hB pid hpid ht1; omega
  have hge2 : 2 ≤ AG25.occ B2 L2 := by omega
  have hsum5 : (AG25.linePts L2).countP (fun p2 => !(B2 p2)) + AG25.occ B2 L2 = 5 := by
    unfold AG25.occ
    have htot : ∀ xs : List Nat, xs.countP (fun x => !(B2 x)) + xs.countP B2 = xs.length := by
      intro xs; induction xs with
      | nil => rfl
      | cons a xs ih => simp only [List.countP_cons, List.length_cons]; cases B2 a <;> simp <;> omega
    rw [htot, AG25.linePts_len L2 hL2]
  show (AG25.linePts L2).countP (fun p2 => !(B2 p2)) ≤ 3
  omega

-- Fast kernel check for transversal line parameterization (only 625 cases: `(dx, dy, x0, y0) ∈ F_5^4`).
set_option maxHeartbeats 8000000 in
private theorem checkTransversal625_ok :
    ((List.range 5).all fun dx =>
     (List.range 5).all fun dy =>
     (List.range 5).all fun x0 =>
     (List.range 5).all fun y0 =>
       let l' := canonicalLineId (pt3 x0 y0 0) (pt3 (x0 + dx) (y0 + dy) 1)
       decide (l' < 775) && (line3Pts l').all fun p =>
         let z := zOf p
         p == pt3 (x0 + z * dx) (y0 + z * dy) z) = true := by decide +kernel

/-- **Transversal Pruning Soundness (justifying `search.cpp` and `cross.cpp`):** -/
theorem transversal_pruning_sound (B : Nat → Bool) (hB : Blocker3 B)
    (y x : Nat) (hy : y < 5) (hx : x < 5) (hyx : y ≠ x)
    (h q : Nat) (hh : h < 25) (hq : q < 25)
    (hHole : B (pt3 (h % 5) (h / 5) y) = false)
    (hMiss : ∀ z < 5, z ≠ y → z ≠ x →
      let inv := inv5 ((x + 5 - y) % 5)
      let t := ((z + 5 - y) * inv) % 5
      let px := (h % 5 + t * ((q % 5 + 5 - h % 5) % 5)) % 5
      let py := (h / 5 + t * ((q / 5 + 5 - h / 5) % 5)) % 5
      B (pt3 px py z) = false) :
    B (pt3 (q % 5) (q / 5) x) = true := by
  let inv := inv5 ((x + 5 - y) % 5)
  let dx := (((q % 5 + 5 - h % 5) % 5) * inv) % 5
  let dy := (((q / 5 + 5 - h / 5) % 5) * inv) % 5
  let x0 := (h % 5 + (5 - y) * dx) % 5
  let y0 := (h / 5 + (5 - y) * dy) % 5
  have ht1 := List.all_eq_true.mp checkTransversal625_ok dx (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have ht2 := List.all_eq_true.mp ht1 dy (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have ht3 := List.all_eq_true.mp ht2 x0 (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have ht4 := List.all_eq_true.mp ht3 y0 (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ht4
  let lid := canonicalLineId (pt3 x0 y0 0) (pt3 (x0 + dx) (y0 + dy) 1)
  have hblk := hB lid ht4.1
  have hcoord : ∀ z < 5, ∀ a b : Nat, a < 5 → b < 5 →
      ((a + (5 - y) * (((b + 5 - a) % 5 * inv) % 5)) % 5 + z * (((b + 5 - a) % 5 * inv) % 5)) % 5 =
      (a + (((z + 5 - y) * inv) % 5) * ((b + 5 - a) % 5)) % 5 := by
    intro z hz a b ha hb
    have h5 : 5 ∣ 5 := Nat.dvd_refl 5
    let d := (b + 5 - a) % 5
    have hstep1 : ((a + (5 - y) * ((d * inv) % 5)) % 5 + z * ((d * inv) % 5)) % 5 =
        (a + (z + 5 - y) * (d * inv)) % 5 := by
      rw [Nat.add_mod, Nat.mod_mod_of_dvd _ h5, ← Nat.add_mod]
      have hre : a + (5 - y) * ((d * inv) % 5) + z * ((d * inv) % 5) =
          a + (z + 5 - y) * ((d * inv) % 5) := by
        have hzy : (5 - y) + z = z + 5 - y := by omega
        rw [Nat.add_assoc, ← Nat.add_mul, hzy]
      rw [hre, Nat.add_mod, Nat.mul_mod, Nat.mod_mod_of_dvd _ h5, ← Nat.mul_mod, ← Nat.add_mod]
    have hstep2 : (a + (((z + 5 - y) * inv) % 5) * d) % 5 = (a + (z + 5 - y) * (d * inv)) % 5 := by
      rw [Nat.add_mod, Nat.mul_mod (((z + 5 - y) * inv) % 5), Nat.mod_mod_of_dvd _ h5, ← Nat.mul_mod, ← Nat.add_mod]
      have hre : (z + 5 - y) * inv * d = (z + 5 - y) * (d * inv) := by
        rw [Nat.mul_assoc, Nat.mul_comm inv d]
      rw [hre]
    exact hstep1.trans hstep2.symm
  cases hBq : B (pt3 (q % 5) (q / 5) x)
  · exfalso
    have hall_false : ∀ p ∈ line3Pts lid, B p = false := by
      intro p hp
      have heq := beq_iff_eq.mp (List.all_eq_true.mp ht4.2 p hp)
      rw [heq]
      have hz5 : zOf p < 5 := Nat.mod_lt _ (by decide)
      have hcx : (x0 + zOf p * dx) % 5 = (h % 5 + (((zOf p + 5 - y) * inv) % 5) * ((q % 5 + 5 - h % 5) % 5)) % 5 :=
        hcoord (zOf p) hz5 (h % 5) (q % 5) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      have hcy : (y0 + zOf p * dy) % 5 = (h / 5 + (((zOf p + 5 - y) * inv) % 5) * ((q / 5 + 5 - h / 5) % 5)) % 5 :=
        hcoord (zOf p) hz5 (h / 5) (q / 5) (by omega) (by omega)
      have hpt_rew : pt3 (x0 + zOf p * dx) (y0 + zOf p * dy) (zOf p) =
          pt3 ((h % 5 + (((zOf p + 5 - y) * inv) % 5) * ((q % 5 + 5 - h % 5) % 5)) % 5)
              ((h / 5 + (((zOf p + 5 - y) * inv) % 5) * ((q / 5 + 5 - h / 5) % 5)) % 5)
              (zOf p) := by
        unfold pt3; rw [hcx, hcy, Nat.mod_mod_of_dvd _ (Nat.dvd_refl 5), Nat.mod_mod_of_dvd _ (Nat.dvd_refl 5)]
      rw [hpt_rew]
      by_cases hzy : zOf p = y
      · rw [hzy]
        have ht0 : ((y + 5 - y) * inv) % 5 = 0 := by
          have : y + 5 - y = 5 := by omega
          rw [this]; simp
        have hpx : (h % 5 + ((y + 5 - y) * inv % 5) * ((q % 5 + 5 - h % 5) % 5)) % 5 = h % 5 := by rw [ht0]; omega
        have hpy : (h / 5 + ((y + 5 - y) * inv % 5) * ((q / 5 + 5 - h / 5) % 5)) % 5 = h / 5 := by rw [ht0]; omega
        rw [hpx, hpy]; exact hHole
      · by_cases hzx : zOf p = x
        · rw [hzx]
          have ht1' : ((x + 5 - y) * inv) % 5 = 1 := by
            have h1 : ∀ a < 5, ∀ b < 5, a ≠ b → ((b + 5 - a) * inv5 ((b + 5 - a) % 5)) % 5 = 1 := by decide
            exact h1 y hy x hx hyx
          have hqx : (h % 5 + ((x + 5 - y) * inv % 5) * ((q % 5 + 5 - h % 5) % 5)) % 5 = q % 5 := by rw [ht1']; omega
          have hqy : (h / 5 + ((x + 5 - y) * inv % 5) * ((q / 5 + 5 - h / 5) % 5)) % 5 = q / 5 := by rw [ht1']; omega
          rw [hqx, hqy]; exact hBq
        · exact hMiss (zOf p) hz5 hzy hzx
    have h0 : occ3 B lid = 0 := by
      unfold occ3; rw [List.countP_eq_zero]; intro p hp; simp [hall_false p hp]
    omega
  · rfl

/-- **Horizontal Symmetry Group Soundness (justifying `search.cpp`'s 2,759-pair reduction):** -/
def horizSym (a b c d t0x t0y t1x t1y p : Nat) : Nat :=
  let x := xOf p; let y := yOf p; let z := zOf p
  let x' := (a * x + b * y + (5 - z) * t0x + z * t1x) % 5
  let y' := (c * x + d * y + (5 - z) * t0y + z * t1y) % 5
  pt3 x' y' z

private theorem mod5_mul_zero_of_ne (u v : Nat) (hu : u < 5) (hv : v < 5) (hu0 : u ≠ 0) (hm : (u * v) % 5 = 0) : v = 0 := by
  have : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> omega

theorem horizSym_injective (a b c d t0x t0y t1x t1y : Nat)
    (hdet : (a * d + 5 - (b * c) % 5) % 5 ≠ 0) :
    ∀ p q : Nat, p < 125 → q < 125 →
      horizSym a b c d t0x t0y t1x t1y p = horizSym a b c d t0x t0y t1x t1y q → p = q := by
  intro p q hp hq heq
  have hz : zOf p = zOf q := by
    have : zOf (horizSym a b c d t0x t0y t1x t1y p) = zOf (horizSym a b c d t0x t0y t1x t1y q) := congrArg zOf heq
    unfold horizSym at this; rw [pt3_zOf, pt3_zOf] at this
    have hz1 : zOf p < 5 := Nat.mod_lt _ (by decide)
    have hz2 : zOf q < 5 := Nat.mod_lt _ (by decide)
    omega
  have hx : (a * xOf p + b * yOf p + (5 - zOf q) * t0x + zOf q * t1x) % 5 =
            (a * xOf q + b * yOf q + (5 - zOf q) * t0x + zOf q * t1x) % 5 := by
    have := congrArg xOf heq
    unfold horizSym at this; dsimp only at this
    rw [pt3_xOf, pt3_xOf, Nat.mod_mod_of_dvd _ (Nat.dvd_refl 5), Nat.mod_mod_of_dvd _ (Nat.dvd_refl 5), hz] at this
    exact this
  have hy : (c * xOf p + d * yOf p + (5 - zOf q) * t0y + zOf q * t1y) % 5 =
            (c * xOf q + d * yOf q + (5 - zOf q) * t0y + zOf q * t1y) % 5 := by
    have := congrArg yOf heq
    unfold horizSym at this; dsimp only at this
    rw [pt3_yOf, pt3_yOf, Nat.mod_mod_of_dvd _ (Nat.dvd_refl 5), Nat.mod_mod_of_dvd _ (Nat.dvd_refl 5), hz] at this
    exact this
  have hlin : ∀ u v : Nat, (u * xOf p + v * yOf p) % 5 = (u * xOf q + v * yOf q) % 5 →
      ((u % 5) * ((xOf p + 5 - xOf q) % 5) + (v % 5) * ((yOf p + 5 - yOf q) % 5)) % 5 = 0 := by
    intro u v he1
    have hxp : xOf p < 5 := Nat.mod_lt _ (by decide)
    have hxq : xOf q < 5 := Nat.mod_lt _ (by decide)
    have hyp : yOf p < 5 := Nat.mod_lt _ (by decide)
    have hyq : yOf q < 5 := Nat.mod_lt _ (by decide)
    have h2 : (u * xOf p + v * yOf p + 4 * (u * xOf q + v * yOf q)) % 5 = 0 := by omega
    have hm1 : (u * xOf p + 4 * (u * xOf q)) % 5 = ((u % 5) * ((xOf p + 5 - xOf q) % 5)) % 5 := by
      have hs : u * xOf p + 4 * (u * xOf q) = u * (xOf p + 4 * xOf q) := by rw [Nat.mul_add, Nat.mul_left_comm]
      rw [hs, Nat.mul_mod]
      have : (xOf p + 4 * xOf q) % 5 = (xOf p + 5 - xOf q) % 5 := by omega
      rw [this]
    have hm2 : (v * yOf p + 4 * (v * yOf q)) % 5 = ((v % 5) * ((yOf p + 5 - yOf q) % 5)) % 5 := by
      have hs : v * yOf p + 4 * (v * yOf q) = v * (yOf p + 4 * yOf q) := by rw [Nat.mul_add, Nat.mul_left_comm]
      rw [hs, Nat.mul_mod]
      have : (yOf p + 4 * yOf q) % 5 = (yOf p + 5 - yOf q) % 5 := by omega
      rw [this]
    have hre : u * xOf p + v * yOf p + 4 * (u * xOf q + v * yOf q) =
        (u * xOf p + 4 * (u * xOf q)) + (v * yOf p + 4 * (v * yOf q)) := by omega
    rw [hre, Nat.add_mod, hm1, hm2, ← Nat.add_mod] at h2; exact h2
  let a' := a % 5; let b' := b % 5; let c' := c % 5; let d' := d % 5
  let dx := (xOf p + 5 - xOf q) % 5; let dy := (yOf p + 5 - yOf q) % 5
  have hdx : (a' * dx + b' * dy) % 5 = 0 := hlin a b (by omega)
  have hdy : (c' * dx + d' * dy) % 5 = 0 := hlin c d (by omega)
  have hdet' : (a' * d' + 5 - (b' * c') % 5) % 5 ≠ 0 := by
    have h1' : (a' * d') % 5 = (a * d) % 5 := (Nat.mul_mod a d 5).symm
    have h2' : (b' * c') % 5 = (b * c) % 5 := (Nat.mul_mod b c 5).symm
    omega
  let det := (a' * d' + 5 - (b' * c') % 5) % 5
  have hdet_lt : det < 5 := Nat.mod_lt _ (by decide)
  have hdx_lt : dx < 5 := Nat.mod_lt _ (by decide)
  have hdy_lt : dy < 5 := Nat.mod_lt _ (by decide)
  have hdet_dx : (det * dx) % 5 = 0 := by
    have hc1 : (d' * (a' * dx + b' * dy) + 4 * (b' * (c' * dx + d' * dy))) % 5 = 0 := by
      have hm1 : (d' * (a' * dx + b' * dy)) % 5 = 0 := by rw [Nat.mul_mod, hdx]; simp
      have hm2 : (b' * (c' * dx + d' * dy)) % 5 = 0 := by rw [Nat.mul_mod, hdy]; simp
      omega
    have hexp : d' * (a' * dx + b' * dy) + 4 * (b' * (c' * dx + d' * dy)) =
        (a' * d' + 4 * (b' * c')) * dx + 5 * (b' * d' * dy) := by
      have h1 : d' * (a' * dx) = a' * d' * dx := by rw [Nat.mul_left_comm, Nat.mul_assoc]
      have h2 : d' * (b' * dy) = b' * d' * dy := by rw [Nat.mul_left_comm, Nat.mul_assoc]
      have h3 : 4 * (b' * (c' * dx)) = 4 * (b' * c') * dx := by rw [Nat.mul_assoc, Nat.mul_assoc]
      have h4 : 4 * (b' * (d' * dy)) = 4 * (b' * d' * dy) := by rw [Nat.mul_assoc]
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.add_mul, h1, h2, h3, h4]
      omega
    rw [hexp, Nat.add_mul_mod_self_left, Nat.mul_mod] at hc1
    have hdet_eq : (a' * d' + 4 * (b' * c')) % 5 = det := by dsimp only [det]; omega
    rw [hdet_eq] at hc1
    rw [Nat.mul_mod det dx 5, Nat.mod_eq_of_lt hdet_lt]
    exact hc1
  have hdet_dy : (det * dy) % 5 = 0 := by
    have hc1 : (a' * (c' * dx + d' * dy) + 4 * (c' * (a' * dx + b' * dy))) % 5 = 0 := by
      have hm1 : (a' * (c' * dx + d' * dy)) % 5 = 0 := by rw [Nat.mul_mod, hdy]; simp
      have hm2 : (c' * (a' * dx + b' * dy)) % 5 = 0 := by rw [Nat.mul_mod, hdx]; simp
      omega
    have hexp : a' * (c' * dx + d' * dy) + 4 * (c' * (a' * dx + b' * dy)) =
        (a' * d' + 4 * (b' * c')) * dy + 5 * (a' * c' * dx) := by
      have h1 : a' * (c' * dx) = a' * c' * dx := by rw [Nat.mul_assoc]
      have h2 : a' * (d' * dy) = a' * d' * dy := by rw [Nat.mul_assoc]
      have h3 : 4 * (c' * (a' * dx)) = 4 * (a' * c' * dx) := by rw [Nat.mul_left_comm c' a', Nat.mul_assoc]
      have h4 : 4 * (c' * (b' * dy)) = 4 * (b' * c') * dy := by rw [Nat.mul_left_comm c' b', Nat.mul_assoc, Nat.mul_assoc]
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.add_mul, h1, h2, h3, h4]
      omega
    rw [hexp, Nat.add_mul_mod_self_left, Nat.mul_mod] at hc1
    have hdet_eq : (a' * d' + 4 * (b' * c')) % 5 = det := by dsimp only [det]; omega
    rw [hdet_eq] at hc1
    rw [Nat.mul_mod det dy 5, Nat.mod_eq_of_lt hdet_lt]
    exact hc1
  have h0x : (xOf p + 5 - xOf q) % 5 = 0 := mod5_mul_zero_of_ne det dx hdet_lt hdx_lt hdet' hdet_dx
  have h0y : (yOf p + 5 - yOf q) % 5 = 0 := mod5_mul_zero_of_ne det dy hdet_lt hdy_lt hdet' hdet_dy
  unfold xOf at h0x; unfold yOf at h0y; unfold zOf at hz; omega

end AG35

#print axioms AG25.size_ge_nine
#print axioms AG35.blocker54_exists_large_plane
#print axioms AG35.large_plane_holes_le_three
#print axioms AG35.transversal_pruning_sound
#print axioms AG35.horizSym_injective

end AffineRealization
