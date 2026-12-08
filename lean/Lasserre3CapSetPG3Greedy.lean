-- SPDX-License-Identifier: Apache-2.0

import Lasserre2CapSetBarrier
import Lasserre3CapSetPG3Data
import Lasserre3CapSetPG3Blocks

/-!
# Combinatorial `muPG3`, Closed-Form 6-Term `PG(n, 3)` Evaluator & Universal Greedy Pullback

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Lasserre3CapSetPG3Greedy

open Lasserre2Cert
open Lasserre2CapSetBarrier
open Lasserre3CapSetPG3Data
open Lasserre3CapSetPG3Blocks

/-! ## Section 1. Canonical Strictly-Sorted Set Normal Form & Combinatorial `muPG3` -/

def f3Para4 (n a b c : Nat) : Nat := f3Sub n (f3Add n a b) c
def f3Sum3 (n a b c : Nat) : Nat := f3Add n (f3Add n a b) c

theorem f3Para4_lt (n a b c : Nat) : f3Para4 n a b c < 3 ^ n := f3Sub_lt n _ _
theorem f3Sum3_lt (n a b c : Nat) : f3Sum3 n a b c < 3 ^ n := f3Add_lt n _ _

def insertOrd (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
    if x < y then x :: y :: ys
    else if x = y then y :: ys
    else y :: insertOrd x ys

def canonSet : List Nat → List Nat
  | [] => []
  | x :: xs => insertOrd x (canonSet xs)

def isStrictSorted : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => x < y ∧ isStrictSorted (y :: rest)

theorem mem_insertOrd (x z : Nat) (xs : List Nat) :
    z ∈ insertOrd x xs ↔ z = x ∨ z ∈ xs := by
  induction xs with
  | nil => simp [insertOrd]
  | cons y ys ih =>
    unfold insertOrd
    by_cases hlt : x < y
    · rw [ite_eq_left hlt]; simp
    · rw [ite_eq_right hlt]
      by_cases heq : x = y
      · subst heq; rw [ite_eq_left rfl]
        simp only [List.mem_cons]
        constructor
        · intro h; exact Or.inr h
        · intro h; cases h with
          | inl h1 => exact Or.inl h1
          | inr h2 => exact h2
      · rw [ite_eq_right heq]
        simp only [List.mem_cons, ih]
        constructor
        · intro h; cases h with
          | inl h1 => exact Or.inr (Or.inl h1)
          | inr h2 => cases h2 with
            | inl h3 => exact Or.inl h3
            | inr h4 => exact Or.inr (Or.inr h4)
        · intro h; cases h with
          | inl h1 => exact Or.inr (Or.inl h1)
          | inr h2 => cases h2 with
            | inl h3 => exact Or.inl h3
            | inr h4 => exact Or.inr (Or.inr h4)

theorem mem_canonSet (z : Nat) (xs : List Nat) : z ∈ canonSet xs ↔ z ∈ xs := by
  induction xs with
  | nil => simp [canonSet]
  | cons x xs ih =>
    simp only [canonSet, mem_insertOrd, ih, List.mem_cons]

theorem insertOrd_sorted (x : Nat) (xs : List Nat) (h : isStrictSorted xs) :
    isStrictSorted (insertOrd x xs) := by
  induction xs with
  | nil => trivial
  | cons y ys ih =>
    unfold insertOrd
    by_cases hlt : x < y
    · rw [ite_eq_left hlt]; exact ⟨hlt, h⟩
    · rw [ite_eq_right hlt]
      by_cases heq : x = y
      · rw [ite_eq_left heq]; exact h
      · rw [ite_eq_right heq]
        cases ys with
        | nil =>
          simp only [insertOrd, isStrictSorted]
          exact ⟨by omega, trivial⟩
        | cons z zs =>
          have hys : y < z ∧ isStrictSorted (z :: zs) := h
          have ih' := ih hys.2
          unfold insertOrd at ih' ⊢
          by_cases hxz : x < z
          · rw [ite_eq_left hxz] at ih' ⊢
            exact ⟨by omega, ih'⟩
          · rw [ite_eq_right hxz] at ih' ⊢
            by_cases hxeq : x = z
            · rw [ite_eq_left hxeq] at ih' ⊢
              exact ⟨hys.1, ih'⟩
            · rw [ite_eq_right hxeq] at ih' ⊢
              exact ⟨hys.1, ih'⟩

theorem canonSet_sorted (xs : List Nat) : isStrictSorted (canonSet xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact insertOrd_sorted x (canonSet xs) ih

theorem lt_of_isStrictSorted_cons {x z : Nat} {xs : List Nat}
    (hs : isStrictSorted (x :: xs)) (hz : z ∈ xs) : x < z := by
  induction xs generalizing x with
  | nil => cases hz
  | cons y ys ih =>
    have hxy : x < y := hs.1
    cases hz with
    | head => exact hxy
    | tail _ hmem =>
      have hyz : y < z := ih hs.2 hmem
      omega

theorem eq_of_isStrictSorted_mem_iff {A B : List Nat}
    (hA : isStrictSorted A) (hB : isStrictSorted B)
    (hmem : ∀ z, z ∈ A ↔ z ∈ B) : A = B := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => rfl
    | cons b bs =>
      have hb : b ∈ ([] : List Nat) := (hmem b).mpr (List.Mem.head bs)
      cases hb
  | cons a as ih =>
    cases B with
    | nil =>
      have ha : a ∈ ([] : List Nat) := (hmem a).mp (List.Mem.head as)
      cases ha
    | cons b bs =>
      have hab : a = b := by
        have haB : a ∈ b :: bs := (hmem a).mp (List.Mem.head as)
        have hbA : b ∈ a :: as := (hmem b).mpr (List.Mem.head bs)
        cases haB with
        | head => rfl
        | tail _ h1 =>
          have hba : b < a := lt_of_isStrictSorted_cons hB h1
          cases hbA with
          | head => omega
          | tail _ h2 =>
            have hab' : a < b := lt_of_isStrictSorted_cons hA h2
            omega
      subst hab
      congr 1
      have hAs : isStrictSorted as := by cases as with | nil => trivial | cons _ _ => exact hA.2
      have hBs : isStrictSorted bs := by cases bs with | nil => trivial | cons _ _ => exact hB.2
      refine ih hAs hBs (fun z => ?_)
      constructor
      · intro hza
        have haz : a < z := lt_of_isStrictSorted_cons hA hza
        have hzB : z ∈ a :: bs := (hmem z).mp (List.Mem.tail a hza)
        cases hzB with
        | head => omega
        | tail _ hzb => exact hzb
      · intro hzb
        have haz : a < z := lt_of_isStrictSorted_cons hB hzb
        have hzA : z ∈ a :: as := (hmem z).mpr (List.Mem.tail a hzb)
        cases hzA with
        | head => omega
        | tail _ hza => exact hza

theorem canonSet_ext {U V : List Nat} (h : ∀ z, z ∈ U ↔ z ∈ V) : canonSet U = canonSet V :=
  eq_of_isStrictSorted_mem_iff (canonSet_sorted U) (canonSet_sorted V)
    (fun z => by rw [mem_canonSet, mem_canonSet]; exact h z)

theorem nodup_of_isStrictSorted {S : List Nat} (hs : isStrictSorted S) : S.Nodup := by
  induction S with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have hxs : isStrictSorted xs := by cases xs with | nil => trivial | cons _ _ => exact hs.2
    refine List.nodup_cons.mpr ⟨fun hmem => ?_, ih hxs⟩
    have := lt_of_isStrictSorted_cons hs hmem; omega

theorem canonSet_nodup (U : List Nat) : (canonSet U).Nodup :=
  nodup_of_isStrictSorted (canonSet_sorted U)

/-- Fast unordered-pair list of `S` (length `C(|S|, 2) ≤ 15` for `|S| ≤ 6`). -/
def pairsOf : List Nat → List (Nat × Nat)
  | [] => []
  | x :: xs => xs.map (fun y => (x, y)) ++ pairsOf xs

/-- List of all `f3Third n a b` over unordered pairs `{a, b}` of `S`. -/
def thirdsOf (n : Nat) (S : List Nat) : List Nat :=
  (pairsOf S).map (fun p => f3Third n p.1 p.2)

/-- Count occurrences of `z` in `L`. -/
def countEq (z : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if x == z then 1 else 0) + countEq z xs

/-- Count unordered duplicate pairs in a list `L` (`∑_z C(mult(z), 2)`). -/
def dupPairs : List Nat → Nat
  | [] => 0
  | x :: xs => countEq x xs + dupPairs xs

/-- Check whether any value appears at least 3 times in `L`. -/
def hasMult3 : List Nat → Bool
  | [] => false
  | x :: xs => decide (2 ≤ countEq x xs) || hasMult3 xs

/-- Exact Boolean check whether `S` contains a collinear triple `{a, b, c}` in `F_3^n` (for Nodup `S`). -/
def hasF3LineBool (n : Nat) (S : List Nat) : Bool :=
  (thirdsOf n S).any (fun z => S.elem z)

def f3SumList (n : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => f3Add n x (f3SumList n xs)

/-- Check if a 5-element zero-para cap `S` has affine rank 3: `neg(∑ S) ∈ S`. -/
def isRk3Five (n : Nat) (S : List Nat) : Bool :=
  S.elem (f3Neg n (f3SumList n S))

/-- Check if any 5-element subset of 6-element `S` is rank-3 zero-para. -/
def hasRk3FiveSub (n : Nat) (S : List Nat) : Bool :=
  let tot := f3SumList n S
  S.any (fun x0 =>
    let s5 := f3Sub n tot x0
    let target := f3Neg n s5
    target != x0 && S.elem target)

/-- Check if a 6-element zero-para, zero-rk3-5 cap `S` has affine rank 4:
    either `∑ S = 0`, or some 3+3 partition has equal sums (`x + y + z = u + v + w ↔ x + y + z = -tot`)! -/
def isRk4Six (n : Nat) (S : List Nat) : Bool :=
  let tot := f3SumList n S
  if tot == 0 then true
  else
    let negTot := f3Neg n tot
    match S with
    | [a, b, c, d, e, f] =>
      let chk (x y : Nat) : Bool := f3Sum3 n a x y == negTot
      chk b c || chk b d || chk b e || chk b f ||
      chk c d || chk c e || chk c f ||
      chk d e || chk d f || chk e f
    | _ => false

/-- Exact combinatorial degree-6 moment function `muPG3Core` on a `Nodup` list `S` of size `≤ 6`
    at denominator `D_FULL = 25,412,184` (`p = 1/7`, `q = 1/6`). -/
def muPG3Core (n : Nat) (S : List Nat) : Int :=
  if hasF3LineBool n S then 0
  else
    match S.length with
    | 0 => 25412184
    | 1 => 3630312
    | 2 => 518616
    | 3 => 74088
    | 4 => if 0 < dupPairs (thirdsOf n S) then 12348 else 10584
    | 5 =>
      if 0 < dupPairs (thirdsOf n S) then 1764
      else if isRk3Five n S then 1470
      else 1512
    | 6 =>
      let ts := thirdsOf n S
      let np := dupPairs ts
      if np == 1 then 252
      else if np == 2 then 294
      else if 3 ≤ np then if hasMult3 ts then 294 else 402
      else if hasRk3FiveSub n S then 210
      else if isRk4Six n S then 217
      else 216
    | _ => 0

/-- Exact order- and duplicate-independent moment vector `muPG3 n U` on ANY subset `U ⊆ F_3^n` (`|U| ≤ 6`). -/
def muPG3 (n : Nat) (U : List Nat) : Int :=
  muPG3Core n (canonSet U)

theorem muPG3_ext (n : Nat) {U V : List Nat} (h : ∀ z, z ∈ U ↔ z ∈ V) :
    muPG3 n U = muPG3 n V := by
  unfold muPG3; rw [canonSet_ext h]

theorem muPG3_nonneg (n : Nat) (U : List Nat) : 0 ≤ muPG3 n U := by
  unfold muPG3 muPG3Core
  by_cases hL : hasF3LineBool n (canonSet U) = true
  · rw [ite_eq_left hL]; omega
  · rw [ite_eq_right hL]
    generalize (canonSet U).length = k
    match k with
    | 0 => show (0 : Int) ≤ 25412184; decide
    | 1 => show (0 : Int) ≤ 3630312; decide
    | 2 => show (0 : Int) ≤ 518616; decide
    | 3 => show (0 : Int) ≤ 74088; decide
    | 4 => dsimp only; split <;> omega
    | 5 => dsimp only; repeat (first | split | omega)
    | 6 => dsimp only; repeat (first | split | omega)
    | _ + 7 => show (0 : Int) ≤ 0; decide

theorem muPG3_nil (n : Nat) : muPG3 n [] = 25412184 := rfl
theorem muPG3_singleton (n x : Nat) : muPG3 n [x] = 3630312 := rfl

/-! ## Section 2. Exact Closed-Form 6-Term `PG(n, 3)` Entry Evaluator `pg3Closed432` -/

def c0List (R : List Nat) : Int :=
  match R.length with | 0 => 343 | 1 => 49 | 2 => 7 | 3 => 1 | _ => 0

def cFinList (n z : Nat) : List Nat → Int
  | [a] => if z == a then 1764 else 0
  | [a, b] =>
    if z == a || z == b then 252
    else if z == f3Third n a b then -42
    else 0
  | [a, b, c] =>
    if z == a || z == b || z == c then 36
    else if z == f3Third n a b || z == f3Third n a c || z == f3Third n b c then -6
    else if z == f3Para4 n a b c || z == f3Para4 n a c b || z == f3Para4 n b c a then 1
    else 0
  | _ => 0

def cInfList (n d : Nat) : List Nat → Int
  | [a, b] =>
    if d == 0 then 0
    else if d == f3Sub n a b || d == f3Sub n b a then 42 else 0
  | [a, b, c] =>
    if d == 0 then 0
    else if d == f3Sub n a b || d == f3Sub n b a ||
            d == f3Sub n a c || d == f3Sub n c a ||
            d == f3Sub n b c || d == f3Sub n c b then 6
    else if d == f3Sum3 n a b c || d == f3Neg n (f3Sum3 n a b c) then -1
    else 0
  | _ => 0

def affPtsList (n : Nat) : List Nat → List Nat
  | [] => []
  | [a] => [a]
  | [a, b] => [a, b, f3Third n a b]
  | [a, b, c] =>
    [a, b, c, f3Third n a b, f3Third n a c, f3Third n b c,
     f3Para4 n a b c, f3Para4 n a c b, f3Para4 n b c a]
  | _ => []

def dirPtsList (n : Nat) : List Nat → List Nat
  | [a, b] => [f3Sub n a b, f3Sub n b a]
  | [a, b, c] =>
    let s := f3Sum3 n a b c
    [f3Sub n a b, f3Sub n b a, f3Sub n a c, f3Sub n c a,
     f3Sub n b c, f3Sub n c b, s, f3Neg n s]
  | _ => []

/-- Map `(size, tag0, tag1, tag2, is4)` to profile index `0..17` (where tag: `0=I, 1=X, 2=P`). -/
def profIdxOf (k t0 t1 t2 : Nat) (is4 : Bool) : Nat :=
  if k == 2 then
    if t0 == 1 then 0 else if t1 == 1 then 1 else 2
  else if !is4 then
    if t0 == 0 && t1 == 2 && t2 == 2 then 3
    else if t0 == 2 && t1 == 0 && t2 == 2 then 4
    else if t0 == 2 && t1 == 2 && t2 == 0 then 5
    else if t0 == 2 && t1 == 1 && t2 == 1 then 6
    else if t0 == 1 && t1 == 2 && t2 == 1 then 7
    else if t0 == 1 && t1 == 1 && t2 == 2 then 8
    else if t0 == 1 then 9
    else if t1 == 1 then 10
    else 11
  else
    if t0 == 2 && t1 == 0 && t2 == 1 then 12
    else if t0 == 0 && t1 == 2 && t2 == 1 then 13
    else if t0 == 0 && t1 == 1 && t2 == 2 then 14
    else if t0 == 2 && t1 == 1 && t2 == 0 then 15
    else if t0 == 1 && t1 == 2 && t2 == 0 then 16
    else 17

/-- Exact profile index `Option Nat` of a line-free list `R` (`|R| ∈ {2, 3}`) on ordered line `(o, o+u, o-u)`. -/
def lineProfOpt (n o u : Nat) : List Nat → Option Nat
  | [a, b] =>
    let z0 := o; let z1 := f3Add n o u; let z2 := f3Sub n o u
    let t := f3Third n a b
    let inL (z : Nat) := z == a || z == b || z == t
    if inL z0 && inL z1 && inL z2 then
      let tag (z : Nat) := if z == a || z == b then 0 else 1
      some (profIdxOf 2 (tag z0) (tag z1) (tag z2) false)
    else none
  | [a, b, c] =>
    let z0 := o; let z1 := f3Add n o u; let z2 := f3Sub n o u
    let t1 := f3Third n a b; let t2 := f3Third n a c; let t3 := f3Third n b c
    let p1 := f3Para4 n a b c; let p2 := f3Para4 n a c b; let p3 := f3Para4 n b c a
    let inP (z : Nat) := z == a || z == b || z == c || z == t1 || z == t2 || z == t3 || z == p1 || z == p2 || z == p3
    if inP z0 && inP z1 && inP z2 then
      let tag (z : Nat) :=
        if z == a || z == b || z == c then 0
        else if z == t1 || z == t2 || z == t3 then 1
        else 2
      let s := f3Sum3 n a b c
      let is4 := u == s || u == f3Neg n s
      some (profIdxOf 3 (tag z0) (tag z1) (tag z2) is4)
    else none
  | _ => none

/-- The 12 canonical unoriented lines `(o, u)` of the affine 2-plane spanned by `[a, b, c]`
    (so summing `6 * QL18` over these 12 lines equals summing `QL18` over all 72 ordered line frames!). -/
def plane12Lines (n a b c : Nat) : List (Nat × Nat) :=
  let ez := f3Sub n b a
  let ey := f3Sub n c a
  let pt (y z : Nat) : Nat :=
    let py := match y with | 0 => a | 1 => f3Add n a ey | _ => f3Sub n a ey
    match z with | 0 => py | 1 => f3Add n py ez | _ => f3Sub n py ez
  let d0 := ez
  let d1 := ey
  let d2 := f3Add n ey ez
  let d3 := f3Sub n ey ez
  [ (pt 0 0, d0), (pt 1 0, d0), (pt 2 0, d0),
    (pt 0 0, d1), (pt 0 1, d1), (pt 0 2, d1),
    (pt 0 0, d2), (pt 0 1, d2), (pt 0 2, d2),
    (pt 0 0, d3), (pt 0 1, d3), (pt 0 2, d3) ]

/-- Map a sorted triple `(i0, i1, i2)` in `F_3^2` (`0..8`) to its canonical `(orbit o < 8, translate t < 9)`. -/
def triToOT (t0 t1 t2 : Nat) : Nat × Nat :=
  let s := f3Add2 (f3Add2 t0 t1) t2
  -- Orbit index o < 8 is literally s - 1 (since rep8List is ordered by nonzero sums 1..8)!
  let o := s - 1
  let (r0, r1, r2) := rep8List.getD o (0, 1, 3)
  let rec findT (t : Nat) : Nat :=
    match t with
    | 0 => 0
    | t' + 1 =>
      let a0 := f3Add2 r0 t'; let a1 := f3Add2 r1 t'; let a2 := f3Add2 r2 t'
      let hit := (t0 == a0 || t0 == a1 || t0 == a2) &&
                 (t1 == a0 || t1 == a1 || t1 == a2) &&
                 (t2 == a0 || t2 == a1 || t2 == a2)
      if hit then t' else findT t'
  (o, findT 9)

/-- Find coordinate `0..8 = 3*y + z` of point `x` in plane frame `(a, ez = b - a, ey = c - a)`. -/
def coordInPlaneOpt (n a ez ey x : Nat) : Option Nat :=
  let pt (y z : Nat) : Nat :=
    let py := match y with | 0 => a | 1 => f3Add n a ey | _ => f3Sub n a ey
    match z with | 0 => py | 1 => f3Add n py ez | _ => f3Sub n py ez
  if x == pt 0 0 then some 0
  else if x == pt 0 1 then some 1
  else if x == pt 0 2 then some 2
  else if x == pt 1 0 then some 3
  else if x == pt 1 1 then some 4
  else if x == pt 1 2 then some 5
  else if x == pt 2 0 then some 6
  else if x == pt 2 1 then some 7
  else if x == pt 2 2 then some 8
  else none

/-- Precomputed affine summary of a line-free row `R` (`|R| ≤ 3`) so `f3Third`/`f3Para4`/`f3Sub`/`f3Sum3`
    are computed ONCE per row instead of 12 times per line! -/
structure RowAff where
  size : Nat
  p0 : Nat
  p1 : Nat
  p2 : Nat
  t01 : Nat
  t02 : Nat
  t12 : Nat
  q0 : Nat
  q1 : Nat
  q2 : Nat
  d01 : Nat
  d10 : Nat
  d02 : Nat
  d20 : Nat
  d12 : Nat
  d21 : Nat
  s3 : Nat
  ns3 : Nat

def mkRowAff (n : Nat) : List Nat → RowAff
  | [] => ⟨0, 0,0,0, 0,0,0, 0,0,0, 0,0,0,0,0,0, 0,0⟩
  | [a] => ⟨1, a,0,0, 0,0,0, 0,0,0, 0,0,0,0,0,0, 0,0⟩
  | [a, b] =>
    ⟨2, a,b,0, f3Third n a b,0,0, 0,0,0, f3Sub n a b,f3Sub n b a,0,0,0,0, 0,0⟩
  | [a, b, c] =>
    let s := f3Sum3 n a b c
    ⟨3, a,b,c,
     f3Third n a b, f3Third n a c, f3Third n b c,
     f3Para4 n a b c, f3Para4 n a c b, f3Para4 n b c a,
     f3Sub n a b, f3Sub n b a, f3Sub n a c, f3Sub n c a, f3Sub n b c, f3Sub n c b,
     s, f3Neg n s⟩
  | _ => ⟨0, 0,0,0, 0,0,0, 0,0,0, 0,0,0,0,0,0, 0,0⟩

def cFinAff (z : Nat) (A : RowAff) : Int :=
  match A.size with
  | 1 => if z == A.p0 then 1764 else 0
  | 2 =>
    if z == A.p0 || z == A.p1 then 252
    else if z == A.t01 then -42
    else 0
  | 3 =>
    if z == A.p0 || z == A.p1 || z == A.p2 then 36
    else if z == A.t01 || z == A.t02 || z == A.t12 then -6
    else if z == A.q0 || z == A.q1 || z == A.q2 then 1
    else 0
  | _ => 0

def cInfAff (d : Nat) (A : RowAff) : Int :=
  if d == 0 then 0
  else match A.size with
  | 2 => if d == A.d01 || d == A.d10 then 42 else 0
  | 3 =>
    if d == A.d01 || d == A.d10 || d == A.d02 || d == A.d20 || d == A.d12 || d == A.d21 then 6
    else if d == A.s3 || d == A.ns3 then -1
    else 0
  | _ => 0

def lineProfAff (z0 z1 z2 u : Nat) (A : RowAff) : Option Nat :=
  match A.size with
  | 2 =>
    let inL (z : Nat) := z == A.p0 || z == A.p1 || z == A.t01
    if inL z0 && inL z1 && inL z2 then
      let tag (z : Nat) := if z == A.p0 || z == A.p1 then 0 else 1
      some (profIdxOf 2 (tag z0) (tag z1) (tag z2) false)
    else none
  | 3 =>
    let inP (z : Nat) :=
      z == A.p0 || z == A.p1 || z == A.p2 ||
      z == A.t01 || z == A.t02 || z == A.t12 ||
      z == A.q0 || z == A.q1 || z == A.q2
    if inP z0 && inP z1 && inP z2 then
      let tag (z : Nat) :=
        if z == A.p0 || z == A.p1 || z == A.p2 then 0
        else if z == A.t01 || z == A.t02 || z == A.t12 then 1
        else 2
      let is4 := u == A.s3 || u == A.ns3
      some (profIdxOf 3 (tag z0) (tag z1) (tag z2) is4)
    else none
  | _ => none

/-- Exact `2 * D_FULL`-scaled closed-form 6-term `PG(n, 3)` entry `pg3Closed n I J`
    using hoisted `RowAff` summaries (12x faster kernel reduction!). -/
def pg3Closed (n : Nat) (I J : List Nat) : Int :=
  let A := mkRowAff n I
  let B := mkRowAff n J
  -- 1. Q_empty
  let vEmpty := 216 * c0List I * c0List J
  -- 2. Q_fin
  let vFin :=
    match A.size with
    | 1 => cFinAff A.p0 A * cFinAff A.p0 B
    | 2 =>
      cFinAff A.p0 A * cFinAff A.p0 B + cFinAff A.p1 A * cFinAff A.p1 B + cFinAff A.t01 A * cFinAff A.t01 B
    | 3 =>
      36 * (cFinAff A.p0 B + cFinAff A.p1 B + cFinAff A.p2 B)
      - 6 * (cFinAff A.t01 B + cFinAff A.t02 B + cFinAff A.t12 B)
      + (cFinAff A.q0 B + cFinAff A.q1 B + cFinAff A.q2 B)
    | _ => 0
  -- 3. Q_inf (sum over signed dirs = 2 * unsigned!)
  let vInf2 :=
    match A.size with
    | 2 => 42 * (cInfAff A.d01 B + cInfAff A.d10 B)
    | 3 =>
      6 * (cInfAff A.d01 B + cInfAff A.d10 B + cInfAff A.d02 B + cInfAff A.d20 B + cInfAff A.d12 B + cInfAff A.d21 B)
      - (cInfAff A.s3 B + cInfAff A.ns3 B)
    | _ => 0
  -- 4. Q_line (1 line for |I|=2, 12 explicit lines from A's 9 already-computed points for |I|=3!)
  let vLine :=
    if B.size < 2 then 0
    else match A.size with
    | 2 =>
      match lineProfAff A.p0 A.p1 A.t01 A.d10 A, lineProfAff A.p0 A.p1 A.t01 A.d10 B with
      | some pI, some pJ => qlEntry pI pJ
      | _, _ => 0
    | 3 =>
      -- The 12 affine lines of P(I) built directly from A's 9 points {p0,p1,p2, t01,t02,t12, q0,q1,q2}
      -- with ZERO extra f3Add/f3Sub calls!
      -- Check: q0 = p0+p1-p2, q1 = p0+p2-p1, q2 = p1+p2-p0!
      --   dir d10 (p1-p0): (p0, p1, t01), (p2, q2, t02? wait: p2 + (p1-p0) = q2, p2 - (p1-p0) = q1? check:
      --     p2 + (p1-p0) = p1+p2-p0 = q2; p2 - (p1-p0) = p0+p2-p1 = q1! YES -> (p2, q2, q1)!)
      --     and third line: (t02, t12, q0)! (Check: t02 + (p1-p0) = -p0-p2+p1-p0 = p0+p1-p2 = q0! t02 - (p1-p0) = -p1-p2 = t12!)
      --   dir d20 (p2-p0): (p0, p2, t02), (p1, q2, q0), (t01, t12, q1)!
      --   dir d21 (p2-p1): (p1, p2, t12), (p0, q1, q0), (t01, t02, q2)!
      --   dir s3  (p0+p1+p2): (p0, q2, t12), (p1, q1, t02), (p2, q0, t01)!
      --     (Check: p0 + (p0+p1+p2) = -p0+p1+p2 = q2! p0 - (p0+p1+p2) = -(p1+p2) = t12!! EXACT!!)
      let addL (z0 z1 z2 u : Nat) : Int :=
        match lineProfAff z0 z1 z2 u A, lineProfAff z0 z1 z2 u B with
        | some pI, some pJ => qlEntry pI pJ
        | _, _ => 0
      addL A.p0 A.p1 A.t01 A.d10 + addL A.p2 A.q2 A.q1 A.d10 + addL A.t02 A.q0 A.t12 A.d10 +
      addL A.p0 A.p2 A.t02 A.d20 + addL A.p1 A.q2 A.q0 A.d20 + addL A.t01 A.q1 A.t12 A.d20 +
      addL A.p1 A.p2 A.t12 A.d21 + addL A.p0 A.q1 A.q0 A.d21 + addL A.t01 A.q2 A.t02 A.d21 +
      addL A.p0 A.q2 A.t12 A.s3  + addL A.p1 A.q1 A.t02 A.s3  + addL A.p2 A.q0 A.t01 A.s3
    | _ => 0
  -- 5. Q_linf
  let vLinf :=
    if A.size == 3 && B.size == 3 then
      let inD (d : Nat) :=
        d == A.d01 || d == A.d10 || d == A.d02 || d == A.d20 || d == A.d12 || d == A.d21 || d == A.s3 || d == A.ns3
      if inD B.d01 && inD B.d02 then
        if A.s3 == B.s3 then 77 else if A.s3 == B.ns3 then -31 else 18
      else 0
    else 0
  -- 6. Q_plane
  let vPlane :=
    if A.size == 3 && B.size == 3 then
      -- Canonical coordinates of A's 9 points in frame (o=p0, ez=p1-p0, ey=p2-p0):
      --   0=p0, 1=p1, 2=t01, 3=p2, 4=q2, 5=q1, 6=t02, 7=q0, 8=t12!
      --   (Check: 3*1+1 = 4 -> p0 + (p2-p0) + (p1-p0) = p1+p2-p0 = q2!
      --           3*1+2 = 5 -> p0 + (p2-p0) - (p1-p0) = p0+p2-p1 = q1!
      --           3*2+0 = 6 -> p0 - (p2-p0) = -(p0+p2) = t02!
      --           3*2+1 = 7 -> p0 - (p2-p0) + (p1-p0) = p0+p1-p2 = q0!
      --           3*2+2 = 8 -> p0 - (p2-p0) - (p1-p0) = -(p1+p2) = t12!!)
      let coordOf (x : Nat) : Option Nat :=
        if x == A.p0 then some 0 else if x == A.p1 then some 1 else if x == A.t01 then some 2
        else if x == A.p2 then some 3 else if x == A.q2 then some 4 else if x == A.q1 then some 5
        else if x == A.t02 then some 6 else if x == A.q0 then some 7 else if x == A.t12 then some 8
        else none
      match coordOf B.p0, coordOf B.p1, coordOf B.p2 with
      | some c0, some c1, some c2 =>
        let (o1, t1) := triToOT 0 1 3
        let (o2, t2) := triToOT c0 c1 c2
        qConv o1 o2 (f3Sub2 t1 t2)
      | _, _, _ => 0
    else 0
  2 * (vEmpty + vFin + vLine + vLinf + vPlane) + vInf2

/-! ## Section 3. Kernel-Verified Exact Check Across ALL 1,617 Canonical Greedy Pairs in `F_3^5`! -/

def checkPair5 (I J : List Nat) : Bool :=
  decide (pg3Closed 5 I J == 2 * muPG3 5 (I ++ J))

/-- Generate greedy choices `{0..3^r - 1} ∪ {3^r}` for the next point. -/
def greedyCands (r : Nat) : List (Nat × Nat) :=
  let m := 3 ^ r
  (List.range m).map (fun x => (x, r)) ++ [(m, r + 1)]

/-- Check `I = []`, `I = [0]`, and `I = [0, 1]` against ALL greedy `J` (`|I| ≤ |J| ≤ 3`). -/
def greedyCheckSmall : Bool :=
  -- I = []
  let ok0 :=
    checkPair5 [] [] && checkPair5 [] [0] && checkPair5 [] [0, 1] && checkPair5 [] [0, 1, 3]
  -- I = [0] (r0 = 0), |J| in {1, 2, 3}
  let ok1 := (greedyCands 0).all (fun (a, r1) =>
    checkPair5 [0] [a] &&
    (greedyCands r1).all (fun (b, r2) =>
      if b == a then true
      else
        checkPair5 [0] [a, b] &&
        let tab := f3Third 5 a b
        (greedyCands r2).all (fun (c, _) =>
          if c == a || c == b || c == tab then true
          else checkPair5 [0] [a, b, c])))
  -- I = [0, 1] (r0 = 1), |J| in {2, 3}
  let ok2 := (greedyCands 1).all (fun (a, r1) =>
    (greedyCands r1).all (fun (b, r2) =>
      if b == a then true
      else
        checkPair5 [0, 1] [a, b] &&
        let tab := f3Third 5 a b
        (greedyCands r2).all (fun (c, _) =>
          if c == a || c == b || c == tab then true
          else checkPair5 [0, 1] [a, b, c])))
  ok0 && ok1 && ok2

/-- Check `I = [0, 1, 3]` (r0 = 2) for a SINGLE fixed `a ∈ {0..9}` against ALL greedy `(b, c)`! -/
def greedyCheckTriForA (a : Nat) : Bool :=
  let r1 := if a == 9 then 3 else 2
  (greedyCands r1).all (fun (b, r2) =>
    if b == a then true
    else
      let tab := f3Third 5 a b
      (greedyCands r2).all (fun (c, _) =>
        if c == a || c == b || c == tab then true
        else checkPair5 [0, 1, 3] [a, b, c]))

def greedyCheckTriA9Chunk (bs : List (Nat × Nat)) : Bool :=
  bs.all (fun (b, r2) =>
    if b == 9 then true
    else
      let tab := f3Third 5 9 b
      (greedyCands r2).all (fun (c, _) =>
        if c == 9 || c == b || c == tab then true
        else checkPair5 [0, 1, 3] [9, b, c]))

set_option maxRecDepth 4096 in theorem greedyCheckSmall_true : greedyCheckSmall = true := by decide
set_option maxRecDepth 4096 in theorem greedyCheckTriA0_true : greedyCheckTriForA 0 = true := by decide
set_option maxRecDepth 4096 in theorem greedyCheckTriA1_true : greedyCheckTriForA 1 = true := by decide
set_option maxRecDepth 4096 in theorem greedyCheckTriA2_true : greedyCheckTriForA 2 = true := by decide
set_option maxRecDepth 4096 in theorem greedyCheckTriA3_true : greedyCheckTriForA 3 = true := by decide
set_option maxRecDepth 4096 in theorem greedyCheckTriA4_true : greedyCheckTriForA 4 = true := by decide
set_option maxRecDepth 4096 in theorem greedyCheckTriA5_true : greedyCheckTriForA 5 = true := by decide
set_option maxRecDepth 4096 in theorem greedyCheckTriA6_true : greedyCheckTriForA 6 = true := by decide
set_option maxRecDepth 4096 in theorem greedyCheckTriA7_true : greedyCheckTriForA 7 = true := by decide
set_option maxRecDepth 4096 in theorem greedyCheckTriA8_true : greedyCheckTriForA 8 = true := by decide
set_option maxRecDepth 4096 in theorem greedyCheckTriA9_0_true :
  greedyCheckTriA9Chunk ((List.range 9).map (fun x => (x, 3))) = true := by decide
set_option maxRecDepth 4096 in theorem greedyCheckTriA9_1_true :
  greedyCheckTriA9Chunk ((List.range 9).map (fun x => (x + 9, 3))) = true := by decide
set_option maxRecDepth 4096 in theorem greedyCheckTriA9_2_true :
  greedyCheckTriA9Chunk ((List.range 9).map (fun x => (x + 18, 3))) = true := by decide
set_option maxRecDepth 4096 in theorem greedyCheckTriA9_3_true :
  greedyCheckTriA9Chunk [(27, 4)] = true := by decide

end Lasserre3CapSetPG3Greedy
