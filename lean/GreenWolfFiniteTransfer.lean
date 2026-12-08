-- SPDX-License-Identifier: Apache-2.0
import BehrendDigitTransfer

/-!
# A finite Green–Wolf random-dilation transfer: robust 3-AP-free sets in `(ℤ/qℤ)^n` to `r_3(N)`

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)

Zero-Mathlib Lean 4.35.0. No proof placeholders, no `native_decide`, no new axioms.

This module formalizes, in a fully discrete form with explicit constants, the
*wrap-around* half of the transfer in Elsholtz–Roth (arXiv:2611.40206v1, proof of
Prop. 6.2, second paragraph), which follows Green–Wolf and the end of Section 3 of
Elsholtz–Hunter–Proske–Sauermann (arXiv:2406.12290). The continuous torus `[0,1)^n`
with a uniformly random dilation `b` is replaced by the grid `(ℤ/qℤ)^n` for a prime
`q > N`, and the probabilistic choices of `b` and `a` are replaced by an explicit
union bound and an explicit averaging (double counting) argument.

## Main result: `green_wolf_finite_transfer`
Let `q` be prime, `N < q`, `D ≥ 1`. Let `S` be a duplicate-free family of length-`n`
vectors with entries `< q` that is *`D`-robustly* 3-AP-free modulo `q`:
whenever `x + z ≡ 2y (mod q)` coordinatewise with `x, y, z ∈ S`, every coordinate of
`z - x (mod q)` lies in the centred box `(-D, D)`. If
`N * #{v ∈ (ℤ/qℤ)^n : v in the centred box} < q^n`, then
`N * |S| ≤ q^n * r 3 N`.

`box_count_le` bounds the box count by `(2D - 1)^n`, giving the corollary
`green_wolf_finite_transfer_explicit` under `N * (2D-1)^n < q^n`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace GreenWolfFiniteTransfer

open Erdos142Patched BehrendDigitTransfer

/-! ## Section 1. Definitions -/

/-- `q` is prime (stated without Mathlib). -/
def IsPrimeNat (q : Nat) : Prop := 2 ≤ q ∧ ∀ d : Nat, d ∣ q → d = 1 ∨ d = q

/-- Centred box test for one residue `c ∈ [0,q)`: `c ∈ (-D, D) mod q`. -/
def inBox1 (q D c : Nat) : Bool := decide (c < D) || decide (q - D < c)

/-- Centred box test for a vector. -/
def boxB (q D : Nat) (v : List Nat) : Bool := v.all (inBox1 q D)

/-- Coordinatewise relation on three vectors. -/
def Coord3 (P : Nat → Nat → Nat → Prop) : List Nat → List Nat → List Nat → Prop
  | [], [], [] => True
  | a :: xs, b :: ys, c :: zs => P a b c ∧ Coord3 P xs ys zs
  | _, _, _ => False

/-- Coordinatewise relation on two vectors. -/
def Coord2 (P : Nat → Nat → Prop) : List Nat → List Nat → Prop
  | [], [] => True
  | a :: xs, c :: zs => P a c ∧ Coord2 P xs zs
  | _, _ => False

/-- `x + z ≡ 2y (mod q)` coordinatewise. -/
def ModMid (q : Nat) : List Nat → List Nat → List Nat → Prop :=
  Coord3 (fun x y z => (x + z) % q = (2 * y) % q)

/-- Every coordinate of `z - x (mod q)` lies in the centred box `(-D, D)`. -/
def SmallDiff (q D : Nat) : List Nat → List Nat → Prop :=
  Coord2 (fun x z => inBox1 q D ((z + q - x) % q) = true)

/-- `D`-robust 3-AP-freeness modulo `q`. -/
def RobustFree (q D : Nat) (S : List (List Nat)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ModMid q x y z → SmallDiff q D x z

/-- Dilation `v ↦ t v (mod q)`. -/
def smul (q t : Nat) (v : List Nat) : List Nat := v.map (fun y => (t * y) % q)

/-- Point `a + t b (mod q)` of the line through `a` with direction `b`. -/
def line (q t : Nat) (a b : List Nat) : List Nat := List.zipWith (fun x y => (x + t * y) % q) a b

/-- Preimage `x - t b (mod q)`. -/
def unline (q t : Nat) (x b : List Nat) : List Nat :=
  List.zipWith (fun xi y => (xi + q - (t * y) % q) % q) x b

/-- Vector `(length n, entries < q)` membership in `(ℤ/qℤ)^n`. -/
def InGrid (q n : Nat) (v : List Nat) : Prop := v.length = n ∧ DigitsLt q v

/-! ## Section 2. Counting helpers -/

theorem count_le_of_inj {α β : Type} (f : α → β) (A : List α) (B : List β) (hA : A.Nodup)
    (hinj : ∀ x ∈ A, ∀ y ∈ A, f x = f y → x = y) (hmap : ∀ x ∈ A, f x ∈ B) :
    A.length ≤ B.length := by
  have hnd := nodup_map_of_inj f A hA hinj
  have := List.Nodup.length_le_of_subset hnd (fun v hv => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    exact hmap x hx)
  rwa [List.length_map] at this

theorem filter_or_le {α : Type} (p p' : α → Bool) : ∀ (l : List α),
    (l.filter (fun x => p x || p' x)).length ≤ (l.filter p).length + (l.filter p').length := by
  intro l
  induction l with
  | nil => simp
  | cons x t ih =>
    simp only [List.filter_cons]
    cases hp : p x <;> cases hp' : p' x <;> simp <;> omega

theorem filter_false_len {α : Type} (p : α → Bool) (l : List α) (h : ∀ x ∈ l, p x = false) :
    (l.filter p).length = 0 := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    simp only [List.filter_cons, h x (List.mem_cons_self ..)]
    exact ih (fun y hy => h y (List.mem_cons_of_mem x hy))

theorem filter_any_le {α : Type} (P : Nat → α → Bool) (l : List α) : ∀ (ts : List Nat),
    (l.filter (fun x => ts.any (fun s => P s x))).length ≤
      (ts.map (fun s => (l.filter (P s)).length)).sum := by
  intro ts
  induction ts with
  | nil =>
    have : (l.filter (fun x => ([] : List Nat).any (fun s => P s x))).length = 0 :=
      filter_false_len _ l (fun _ _ => rfl)
    simp
  | cons s ts ih =>
    have h := filter_or_le (P s) (fun x => ts.any (fun s => P s x)) l
    simp only [List.any_cons, List.map_cons, List.sum_cons]
    omega

theorem sum_le_const (f : Nat → Nat) (c : Nat) : ∀ (ts : List Nat), (∀ s ∈ ts, f s ≤ c) →
    (ts.map f).sum ≤ ts.length * c := by
  intro ts
  induction ts with
  | nil => intro _; simp
  | cons s ts ih =>
    intro h
    have h1 := h s (List.mem_cons_self ..)
    have h2 := ih (fun u hu => h u (List.mem_cons_of_mem s hu))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem exists_not_of_filter_lt {α : Type} (p : α → Bool) : ∀ (l : List α),
    (l.filter p).length < l.length → ∃ x ∈ l, p x = false := by
  intro l
  induction l with
  | nil => intro h; simp at h
  | cons x t ih =>
    intro h
    cases hp : p x
    · exact ⟨x, List.mem_cons_self .., hp⟩
    · simp only [List.filter_cons, hp, ↓reduceIte, List.length_cons] at h
      obtain ⟨y, hy, hpy⟩ := ih (by omega)
      exact ⟨y, List.mem_cons_of_mem x hy, hpy⟩

theorem count_eq_sum_ind {α : Type} (p : α → Bool) : ∀ (l : List α),
    (l.filter p).length = (l.map (fun x => if p x then 1 else 0)).sum := by
  intro l
  induction l with
  | nil => rfl
  | cons x t ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases p x <;> simp [ih] <;> omega

/-- Double counting: `∑_{a∈U} #{s∈R : P a s} = ∑_{s∈R} #{a∈U : P a s}`. -/
theorem double_count {α : Type} (P : α → Nat → Bool) (R : List Nat) : ∀ (U : List α),
    (U.map (fun a => (R.filter (P a)).length)).sum =
      (R.map (fun s => (U.filter (fun a => P a s)).length)).sum := by
  intro U
  induction U with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.filter_nil, List.length_nil]
    rw [sum_map_const]; simp
  | cons a U ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have hpt : ∀ s, ((a :: U).filter (fun a => P a s)).length =
        (if P a s then 1 else 0) + (U.filter (fun a => P a s)).length := by
      intro s
      simp only [List.filter_cons]
      cases P a s <;> simp <;> omega
    have hsplit : ∀ (L : List Nat),
        (L.map (fun s => ((a :: U).filter (fun a => P a s)).length)).sum =
        (L.map (fun s => if P a s then 1 else 0)).sum +
        (L.map (fun s => (U.filter (fun a => P a s)).length)).sum := by
      intro L
      induction L with
      | nil => rfl
      | cons s L ihL =>
        simp only [List.map_cons, List.sum_cons]
        rw [hpt s, ihL]
        omega
    rw [hsplit, count_eq_sum_ind]

/-! ## Section 3. Modular coordinate lemmas -/

theorem coprime_of_prime {q s : Nat} (hq : IsPrimeNat q) (hs1 : 1 ≤ s) (hsq : s < q) :
    Nat.Coprime q s := by
  rcases hq.2 (Nat.gcd q s) (Nat.gcd_dvd_left q s) with h | h
  · exact h
  · have hdvd : q ∣ s := h ▸ Nat.gcd_dvd_right q s
    have := Nat.le_of_dvd (by omega) hdvd
    omega

theorem mul_mod_inj {q s y y' : Nat} (hq : IsPrimeNat q) (hs1 : 1 ≤ s) (hsq : s < q)
    (hy : y < q) (hy' : y' < q) (h : (s * y) % q = (s * y') % q) : y = y' := by
  have key : ∀ {u v : Nat}, u < q → v ≤ u → (s * u) % q = (s * v) % q → u = v := by
    intro u v hu hvu huv
    have h0 : (s * u - s * v) % q = 0 := Nat.sub_mod_eq_zero_of_mod_eq huv
    rw [← Nat.mul_sub] at h0
    have hd : q ∣ s * (u - v) := Nat.dvd_of_mod_eq_zero h0
    have hd' : q ∣ u - v := Nat.Coprime.dvd_of_dvd_mul_left (coprime_of_prime hq hs1 hsq) hd
    have := Nat.eq_zero_of_dvd_of_lt hd' (by omega)
    omega
  rcases Nat.le_total y' y with hle | hle
  · exact key hy hle h
  · exact (key hy' hle h.symm).symm

theorem mod_sub_add {q x β : Nat} (_hq : 0 < q) (hx : x < q) (hβ : β < q) :
    ((x + q - β) % q + β) % q = x := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have : x + q - β + β = x + q := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

theorem mod_diff {q u w : Nat} (hq : 0 < q) :
    ((u + w) % q + q - u % q) % q = w % q := by
  have hα : u % q < q := Nat.mod_lt _ hq
  have hβ : w % q < q := Nat.mod_lt _ hq
  rw [Nat.add_mod u w q]
  by_cases hlt : u % q + w % q < q
  · rw [Nat.mod_eq_of_lt hlt]
    have : u % q + w % q + q - u % q = w % q + q := by omega
    rw [this, Nat.add_mod_right, Nat.mod_mod]
  · have hge : q ≤ u % q + w % q := by omega
    have e1 : (u % q + w % q) % q = u % q + w % q - q := by
      have : u % q + w % q = (u % q + w % q - q) + q := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    rw [e1]
    have : u % q + w % q - q + q - u % q = w % q := by omega
    rw [this, Nat.mod_mod]

/-! ## Section 4. Vector lemmas -/

theorem smul_grid {q t n : Nat} (hq : 0 < q) {v : List Nat} (hv : InGrid q n v) :
    InGrid q n (smul q t v) := by
  refine ⟨by simp [smul, hv.1], ?_⟩
  intro c hc
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hc
  exact Nat.mod_lt _ hq

theorem smul_inj {q s : Nat} (hq : IsPrimeNat q) (hs1 : 1 ≤ s) (hsq : s < q) :
    ∀ (u v : List Nat), u.length = v.length → DigitsLt q u → DigitsLt q v →
      smul q s u = smul q s v → u = v := by
  intro u
  induction u with
  | nil => intro v hl _ _ _; cases v with | nil => rfl | cons _ _ => simp at hl
  | cons a u ih =>
    intro v hl du dv h
    cases v with
    | nil => simp at hl
    | cons b v =>
      simp only [smul, List.map_cons, List.cons.injEq] at h
      have hab := mul_mod_inj hq hs1 hsq (du a (List.mem_cons_self ..)) (dv b (List.mem_cons_self ..)) h.1
      rw [hab, ih v (by simpa using hl) (fun c hc => du c (List.mem_cons_of_mem a hc))
        (fun c hc => dv c (List.mem_cons_of_mem b hc)) h.2]

theorem zipWith_mod_lt {q : Nat} (hq : 0 < q) (g : Nat → Nat → Nat) : ∀ (a b : List Nat),
    DigitsLt q (List.zipWith (fun x y => g x y % q) a b) := by
  intro a
  induction a with
  | nil => intro b c hc; simp at hc
  | cons x a ih =>
    intro b c hc
    cases b with
    | nil => simp at hc
    | cons y b =>
      rw [List.zipWith_cons_cons, List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact Nat.mod_lt _ hq
      · exact ih b c hc

theorem line_grid {q t n : Nat} (hq : 0 < q) {a b : List Nat} (ha : InGrid q n a) (hb : InGrid q n b) :
    InGrid q n (line q t a b) := by
  refine ⟨by simp [line, List.length_zipWith, ha.1, hb.1], ?_⟩
  exact zipWith_mod_lt hq (fun x y => x + t * y) a b

theorem unline_grid {q t n : Nat} (hq : 0 < q) {x b : List Nat} (hx : InGrid q n x) (hb : InGrid q n b) :
    InGrid q n (unline q t x b) := by
  refine ⟨by simp [unline, List.length_zipWith, hx.1, hb.1], ?_⟩
  exact zipWith_mod_lt hq (fun xi y => xi + q - (t * y) % q) x b

theorem line_unline {q t : Nat} (hq : 0 < q) : ∀ (x b : List Nat), x.length = b.length →
    DigitsLt q x → line q t (unline q t x b) b = x := by
  intro x
  induction x with
  | nil => intro b _ _; rfl
  | cons xi x ih =>
    intro b hl dx
    cases b with
    | nil => simp at hl
    | cons y b =>
      simp only [unline, line, List.zipWith_cons_cons, List.cons.injEq]
      refine ⟨?_, ih b (by simpa using hl) (fun c hc => dx c (List.mem_cons_of_mem xi hc))⟩
      have hxi := dx xi (List.mem_cons_self ..)
      have hβ : (t * y) % q < q := Nat.mod_lt _ hq
      rw [Nat.add_mod ((xi + q - (t * y) % q) % q) (t * y) q]
      simp only [Nat.mod_mod]
      exact mod_sub_add hq hxi hβ

/-- Three equally spaced points of a line form a 3-AP modulo `q`. -/
theorem line_modmid {q t1 t2 t3 : Nat} (h : t1 + t3 = 2 * t2) : ∀ (a b : List Nat),
    a.length = b.length → ModMid q (line q t1 a b) (line q t2 a b) (line q t3 a b) := by
  intro a
  induction a with
  | nil => intro b hl; cases b with | nil => exact True.intro | cons _ _ => simp at hl
  | cons x a ih =>
    intro b hl
    cases b with
    | nil => simp at hl
    | cons y b =>
      refine ⟨?_, ih b (by simpa using hl)⟩
      show ((x + t1 * y) % q + (x + t3 * y) % q) % q = (2 * ((x + t2 * y) % q)) % q
      rw [← Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      congr 1
      have : (t1 + t3) * y = 2 * t2 * y := by rw [h]
      grind

/-- The difference of two line points is the dilated direction. -/
theorem line_smalldiff {q D t1 t3 : Nat} (hq : 0 < q) (h13 : t1 ≤ t3) : ∀ (a b : List Nat),
    a.length = b.length → SmallDiff q D (line q t1 a b) (line q t3 a b) →
      boxB q D (smul q (t3 - t1) b) = true := by
  intro a
  induction a with
  | nil => intro b hl _; cases b with | nil => rfl | cons _ _ => simp at hl
  | cons x a ih =>
    intro b hl hs
    cases b with
    | nil => simp at hl
    | cons y b =>
      obtain ⟨h1, h2⟩ := hs
      simp only [boxB, smul, List.map_cons, List.all_cons, Bool.and_eq_true]
      refine ⟨?_, ih b (by simpa using hl) h2⟩
      have e : x + t3 * y = (x + t1 * y) + (t3 - t1) * y := by
        rw [Nat.sub_mul]; have : t1 * y ≤ t3 * y := Nat.mul_le_mul_right y h13; omega
      have hd := mod_diff (u := x + t1 * y) (w := (t3 - t1) * y) hq
      rw [← e] at hd
      rw [← hd]
      exact h1

/-! ## Section 5. Counting lemmas over the grid -/

theorem grid_mem {q n : Nat} {v : List Nat} : v ∈ allVecs q n ↔ InGrid q n v := by
  constructor
  · intro h; exact mem_allVecs n v h
  · intro h
    revert v
    induction n with
    | zero =>
      intro v hv
      cases v with
      | nil => simp [allVecs]
      | cons _ _ => simp [InGrid] at hv
    | succ n ih =>
      intro v hv
      cases v with
      | nil => simp [InGrid] at hv
      | cons c v =>
        simp only [allVecs, List.mem_flatMap, List.mem_map]
        refine ⟨c, List.mem_range.mpr (hv.2 c (List.mem_cons_self ..)), v, ih ⟨by simpa [InGrid] using hv.1,
          fun u hu => hv.2 u (List.mem_cons_of_mem c hu)⟩, rfl⟩

/-- Dilating by `1 ≤ s < q` maps the "dilate lands in the box" set injectively into the box. -/
theorem dilate_count_le {q n D s : Nat} (hq : IsPrimeNat q) (hsq : s < q) :
    ((allVecs q n).filter (fun b => decide (1 ≤ s) && boxB q D (smul q s b))).length ≤
      ((allVecs q n).filter (boxB q D)).length := by
  by_cases hs : 1 ≤ s
  · refine count_le_of_inj (smul q s) _ _ (nodup_filter _ (nodup_allVecs q n)) ?_ ?_
    · intro u hu v hv huv
      have hu' := grid_mem.mp (List.mem_filter.mp hu).1
      have hv' := grid_mem.mp (List.mem_filter.mp hv).1
      exact smul_inj hq hs hsq u v (by rw [hu'.1, hv'.1]) hu'.2 hv'.2 huv
    · intro u hu
      have hu1 := List.mem_filter.mp hu
      refine List.mem_filter.mpr ⟨grid_mem.mpr (smul_grid (by have := hq.1; omega) (grid_mem.mp hu1.1)), ?_⟩
      simpa [hs] using hu1.2
  · have : ((allVecs q n).filter (fun b => decide (1 ≤ s) && boxB q D (smul q s b))).length = 0 :=
      filter_false_len _ _ (fun b _ => by simp [hs])
    omega

/-- Each translate of `S` is hit by at least `|S|` base points `a`. -/
theorem translate_count_ge {q n t : Nat} (hq : 0 < q) (S : List (List Nat)) (hS : S.Nodup)
    (hSg : ∀ x ∈ S, InGrid q n x) {b : List Nat} (hb : InGrid q n b) :
    S.length ≤ ((allVecs q n).filter (fun a => decide (line q t a b ∈ S))).length := by
  refine count_le_of_inj (fun x => unline q t x b) S _ hS ?_ ?_
  · intro x hx y hy hxy
    have ex := line_unline (t := t) hq x b (by rw [(hSg x hx).1, hb.1]) (hSg x hx).2
    have ey := line_unline (t := t) hq y b (by rw [(hSg y hy).1, hb.1]) (hSg y hy).2
    rw [← ex, ← ey]
    exact congrArg (fun v => line q t v b) hxy
  · intro x hx
    refine List.mem_filter.mpr ⟨grid_mem.mpr (unline_grid hq (hSg x hx) hb), ?_⟩
    rw [line_unline hq x b (by rw [(hSg x hx).1, hb.1]) (hSg x hx).2]
    simpa using hx

/-! ## Section 6. The finite Green–Wolf transfer -/

/-- **THEOREM (`green_wolf_finite_transfer`).** For prime `q > N`, `D ≥ 1`, and a
    duplicate-free `D`-robustly 3-AP-free family `S ⊆ (ℤ/qℤ)^n`, if
    `N * #(box) < q^n` then `N * |S| ≤ q^n * r 3 N`. -/
theorem green_wolf_finite_transfer {q n N D : Nat} (hq : IsPrimeNat q) (hNq : N < q)
    (S : List (List Nat)) (hS : S.Nodup) (hSg : ∀ x ∈ S, InGrid q n x)
    (hrob : RobustFree q D S)
    (hbox : N * ((allVecs q n).filter (boxB q D)).length < q ^ n) :
    N * S.length ≤ q ^ n * r 3 N := by
  have hq0 : 0 < q := by have := hq.1; omega
  -- Step 1: a direction `b` with no dilate `s b`, `1 ≤ s < N`, in the box.
  let bad : List Nat → Bool := fun b =>
    (List.range N).any (fun s => decide (1 ≤ s) && boxB q D (smul q s b))
  have hbad : ((allVecs q n).filter bad).length < (allVecs q n).length := by
    have h1 := filter_any_le (fun s b => decide (1 ≤ s) && boxB q D (smul q s b)) (allVecs q n) (List.range N)
    have h2 := sum_le_const (fun s => ((allVecs q n).filter (fun b => decide (1 ≤ s) && boxB q D (smul q s b))).length)
      (((allVecs q n).filter (boxB q D)).length) (List.range N)
      (fun s hs => dilate_count_le hq (Nat.lt_trans (List.mem_range.mp hs) hNq))
    rw [List.length_range] at h2
    have hU : (allVecs q n).length = q ^ n := length_allVecs q n
    have h3 : ((allVecs q n).filter bad).length ≤ N * ((allVecs q n).filter (boxB q D)).length := Nat.le_trans h1 h2
    omega
  obtain ⟨b, hbU, hbgood⟩ := exists_not_of_filter_lt bad (allVecs q n) hbad
  have hbg : InGrid q n b := grid_mem.mp hbU
  have hgood : ∀ s, 1 ≤ s → s < N → boxB q D (smul q s b) = false := by
    intro s hs1 hsN
    cases hbx : boxB q D (smul q s b)
    · rfl
    · have : bad b = true := List.any_eq_true.mpr ⟨s, List.mem_range.mpr hsN, by simp [hs1, hbx]⟩
      rw [hbgood] at this; exact absurd this (by decide)
  -- Step 2: the sets `A_a = {s < N : a + (s+1) b ∈ S}`.
  let A : List Nat → List Nat := fun a => (List.range N).filter (fun s => decide (line q (s + 1) a b ∈ S))
  have hA_adm : ∀ a ∈ (allVecs q n), IntervalAdmissible 3 N (A a) := by
    intro a haU
    have hag : InGrid q n a := grid_mem.mp haU
    refine ⟨nodup_filter _ (nodup_range' N), fun s hs => List.mem_range.mp (List.mem_filter.mp hs).1, ?_⟩
    intro s0 d hd hall
    have m0 := List.mem_filter.mp (hall 0 (by decide))
    have m1 := List.mem_filter.mp (hall 1 (by decide))
    have m2 := List.mem_filter.mp (hall 2 (by decide))
    simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul, decide_eq_true_eq] at m0 m1 m2
    have hN2 := List.mem_range.mp m2.1
    have hmid := line_modmid (q := q) (t1 := s0 + 1) (t2 := s0 + d + 1) (t3 := s0 + 2 * d + 1)
      (by omega) a b (by rw [hag.1, hbg.1])
    have hsd := hrob _ m0.2 _ m1.2 _ m2.2 hmid
    have hbx := line_smalldiff hq0 (by omega) a b (by rw [hag.1, hbg.1]) hsd
    have : s0 + 2 * d + 1 - (s0 + 1) = 2 * d := by omega
    rw [this] at hbx
    rw [hgood (2 * d) (by omega) (by omega)] at hbx
    exact absurd hbx (by decide)
  -- Step 3: averaging over `a`.
  have hsum : N * S.length ≤ ((allVecs q n).map (fun a => (A a).length)).sum := by
    have hdc := double_count (fun a s => decide (line q (s + 1) a b ∈ S)) (List.range N) (allVecs q n)
    have hge : (List.range N).length * S.length ≤
        ((List.range N).map (fun s => ((allVecs q n).filter (fun a => decide (line q (s + 1) a b ∈ S))).length)).sum := by
      have : ∀ (L : List Nat), L.length * S.length ≤
          (L.map (fun s => ((allVecs q n).filter (fun a => decide (line q (s + 1) a b ∈ S))).length)).sum := by
        intro L
        induction L with
        | nil => simp
        | cons s L ih =>
          simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.succ_mul]
          have := translate_count_ge (t := s + 1) hq0 S hS hSg hbg
          omega
      exact this _
    rw [List.length_range] at hge
    show N * S.length ≤ ((allVecs q n).map (fun a => ((List.range N).filter
      (fun s => decide (line q (s + 1) a b ∈ S))).length)).sum
    rw [hdc]; exact hge
  have hne : (allVecs q n).map (fun a => (A a).length) ≠ [] := by
    intro h
    have : (allVecs q n) = [] := List.map_eq_nil_iff.mp h
    have hl := length_allVecs q n
    have : 0 < q ^ n := Nat.pow_pos (n := n) hq0
    simp_all
  obtain ⟨e, he, hle⟩ := exists_ge_avg _ hne
  obtain ⟨a, haU, rfl⟩ := List.mem_map.mp he
  rw [List.length_map, length_allVecs] at hle
  have hr := interval_length_le_r 3 N (A a) (hA_adm a haU)
  exact Nat.le_trans (Nat.le_trans hsum hle) (Nat.mul_le_mul_left _ hr)

/-! ## Section 7. Box count and the explicit corollary -/

theorem box_layer (q D : Nat) (V : List (List Nat)) : ∀ (L : List Nat),
    ((L.flatMap (fun a => V.map (List.cons a))).filter (boxB q D)).length =
      (L.filter (inBox1 q D)).length * (V.filter (boxB q D)).length := by
  intro L
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.flatMap_cons, List.filter_append, List.length_append, ih, List.filter_map,
      List.length_map, List.filter_cons]
    have hc : (boxB q D ∘ List.cons a) = (fun v => inBox1 q D a && boxB q D v) := by
      funext v; simp [boxB]
    rw [hc]
    cases h : inBox1 q D a
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [filter_false_len _ V (fun _ _ => rfl)]; omega
    · simp only [Bool.true_and, ↓reduceIte, List.length_cons, Nat.succ_mul]
      have e : List.filter (fun v => boxB q D v) V = List.filter (boxB q D) V := rfl
      rw [e]; omega

theorem coord_box_count {q D : Nat} (hD : 1 ≤ D) :
    ((List.range q).filter (inBox1 q D)).length ≤ 2 * D - 1 := by
  have h1 := filter_or_le (fun c => decide (c < D)) (fun c => decide (q - D < c)) (List.range q)
  have h2 : ((List.range q).filter (fun c => decide (c < D))).length ≤ (List.range D).length :=
    count_le_of_inj id _ _ (nodup_filter _ (nodup_range' q)) (fun x _ y _ h => h)
      (fun x hx => List.mem_range.mpr (by simpa using (List.mem_filter.mp hx).2))
  have h3 : ((List.range q).filter (fun c => decide (q - D < c))).length ≤ (List.range (D - 1)).length :=
    count_le_of_inj (fun c => c - (q - D + 1)) _ _ (nodup_filter _ (nodup_range' q))
      (fun x hx y hy h => by
        have hx' := List.mem_filter.mp hx; have hy' := List.mem_filter.mp hy
        simp only [decide_eq_true_eq] at hx' hy'
        omega)
      (fun x hx => by
        have hx' := List.mem_filter.mp hx
        have := List.mem_range.mp hx'.1
        simp only [decide_eq_true_eq] at hx'
        exact List.mem_range.mpr (by omega))
  simp only [List.length_range] at h2 h3
  have : (List.range q).filter (inBox1 q D) =
      (List.range q).filter (fun c => decide (c < D) || decide (q - D < c)) := rfl
  rw [this]; omega

/-- `#{v ∈ (ℤ/qℤ)^n : v in the centred box (-D,D)^n} ≤ (2D-1)^n`. -/
theorem box_count_le {q D : Nat} (hD : 1 ≤ D) : ∀ n : Nat,
    ((allVecs q n).filter (boxB q D)).length ≤ (2 * D - 1) ^ n := by
  intro n
  induction n with
  | zero =>
    show (List.filter (boxB q D) [[]]).length ≤ 1
    have hb : boxB q D [] = true := rfl
    simp [List.filter, hb]
  | succ n ih =>
    show (((List.range q).flatMap (fun a => (allVecs q n).map (List.cons a))).filter (boxB q D)).length ≤ _
    rw [box_layer, Nat.pow_succ, Nat.mul_comm ((2 * D - 1) ^ n)]
    exact Nat.mul_le_mul (coord_box_count hD) ih

/-- **THEOREM (`green_wolf_finite_transfer_explicit`).** Same as
    `green_wolf_finite_transfer` with the box count replaced by `(2D-1)^n`:
    if `q` is prime, `N < q`, `1 ≤ D`, and `N * (2D-1)^n < q^n`, then every duplicate-free
    `D`-robustly 3-AP-free `S ⊆ (ℤ/qℤ)^n` satisfies `N * |S| ≤ q^n * r 3 N`. -/
theorem green_wolf_finite_transfer_explicit {q n N D : Nat} (hq : IsPrimeNat q) (hNq : N < q)
    (hD : 1 ≤ D) (S : List (List Nat)) (hS : S.Nodup) (hSg : ∀ x ∈ S, InGrid q n x)
    (hrob : RobustFree q D S) (hbox : N * (2 * D - 1) ^ n < q ^ n) :
    N * S.length ≤ q ^ n * r 3 N :=
  green_wolf_finite_transfer hq hNq S hS hSg hrob
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left N (box_count_le hD n)) hbox)

/-! ## Section 8. Non-vacuity -/

theorem coord2_refl (q D : Nat) (hD : 1 ≤ D) : ∀ (x : List Nat), SmallDiff q D x x := by
  intro x
  induction x with
  | nil => exact True.intro
  | cons a x ih =>
    refine ⟨?_, ih⟩
    have : (a + q - a) % q = 0 := by rw [show a + q - a = q by omega, Nat.mod_self]
    simp [inBox1]; omega

theorem prime_five : IsPrimeNat 5 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hle := Nat.le_of_dvd (by decide) hd
  have hcases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all <;> omega

/-- **NonVacuity.** The hypotheses of `green_wolf_finite_transfer_explicit` are jointly
    satisfiable: `q = 5`, `n = 1`, `N = 2`, `D = 1`, `S = {(0)}`. -/
theorem green_wolf_nonvacuous : 2 * 1 ≤ 5 ^ 1 * r 3 2 := by
  have h := green_wolf_finite_transfer_explicit (q := 5) (n := 1) (N := 2) (D := 1) prime_five
    (by decide) (by decide) [[0]] (by simp) (fun x hx => by
      simp at hx; subst hx; exact ⟨rfl, fun c hc => by simp at hc; omega⟩)
    (fun x hx y _ z hz _ => by
      simp at hx hz; subst hx; subst hz; exact coord2_refl 5 1 (by decide) [0])
    (by decide)
  simpa using h

end GreenWolfFiniteTransfer

#print axioms GreenWolfFiniteTransfer.green_wolf_finite_transfer
#print axioms GreenWolfFiniteTransfer.box_count_le
#print axioms GreenWolfFiniteTransfer.green_wolf_finite_transfer_explicit
#print axioms GreenWolfFiniteTransfer.green_wolf_nonvacuous
