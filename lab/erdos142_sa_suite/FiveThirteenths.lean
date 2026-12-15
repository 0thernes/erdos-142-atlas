-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Alexander Stephen Donahue | ORCID 0009-0006-8168-9648
-- Independent Researcher, Spokane, Washington
-- Lean 4, core only. This file concerns the finite dual, not the global
-- primal enumeration. The latter is carried out separately in VerifySA3.mjs.
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

namespace SA3Five

/-- Scaled integer coordinates of an affine-invariant profile.
    The second gap of a quadruple stays in the middle under reflection. -/
structure Profile where
  mass : Int
  a : Int
  b : Int
  tri : Nat → Nat → Int
  quad : Nat → Nat → Nat → Int

def put (i : Nat) : List Nat → List Nat
  | [] => [i]
  | j :: js => if i < j then i :: j :: js else if i = j then j :: js else j :: put i js

def support : List Nat → List Nat
  | [] => []
  | i :: rest => put i (support rest)

def ap (i j k : Nat) : Bool := (j-i == k-j)

def moment (w : Profile) (S : List Nat) : Int :=
  match support S with
  | [] => w.mass
  | [_] => w.a
  | [_,_] => w.b
  | [i,j,k] =>
    if ap i j k then 0 else
      let p := j-i
      let q := k-j
      let g := Nat.gcd p q
      w.tri (min p q / g) (max p q / g)
  | [i,j,k,l] =>
    if ap i j k || ap i j l || ap i k l || ap j k l then 0 else
      let p := j-i
      let q := k-j
      let r := l-k
      let g := Nat.gcd (Nat.gcd p q) r
      w.quad (min p r / g) (q / g) (max p r / g)
  | _ => 0

def row (w : Profile) (x d : Nat) (P : List Nat) : List Nat → Int
  | [] => 2 * moment w P - moment w (x :: P) -
      moment w ((x+d) :: P) - moment w ((x+2*d) :: P)
  | j :: js => row w x d P js - row w x d (j :: P) js

/-- Only a necessary part of feasibility is used by the upper certificate. -/
def Rows (N : Nat) (w : Profile) : Prop :=
  ∀ (x d : Nat) (P Q : List Nat), 0 < d → x + 2*d < N →
    P.length + Q.length ≤ 3 → (∀ i ∈ P ++ Q, i < N) → 0 ≤ row w x d P Q

def residual (w : Profile) : Int :=
  4 * (w.tri 1 4 + w.tri 1 9 + w.tri 1 10) + 3 * w.tri 1 5 -
  5 * (w.tri 1 6 + w.tri 2 7 + w.tri 3 4)

def certificate (w : Profile) : Int :=
  13 * row w 2 1 [2] [0,1] +
  2 * row w 6 1 [8] [0,4] +
  4 * row w 9 1 [10] [0,5] +
  1 * row w 0 5 [] [1,7,8] +
  4 * row w 3 3 [0,2,9] [] +
  1 * row w 2 2 [0,6] [5] +
  4 * row w 0 3 [0,1,4] [] +
  4 * row w 2 5 [] [0,3,9] +
  1 * row w 0 5 [1,7,8] []

-- Each of these is a definitional calculation of a lifted row.
theorem expand0 (w : Profile) : row w 2 1 [2] [0,1] =
    (((2 * w.a - w.a - w.b - w.b) - (2 * w.b - w.b - 0 - w.tri 1 2)) - ((2 * w.b - w.b - w.tri 1 2 - 0) - (2 * 0 - 0 - 0 - 0))) := by rfl

theorem expand1 (w : Profile) : row w 6 1 [8] [0,4] =
    (((2 * w.a - w.b - w.b - w.a) - (2 * w.b - 0 - w.tri 1 3 - w.b)) - ((2 * w.b - w.tri 1 3 - w.tri 1 7 - w.b) - (2 * 0 - 0 - 0 - 0))) := by rfl

theorem expand2 (w : Profile) : row w 9 1 [10] [0,5] =
    (((2 * w.a - w.b - w.a - w.b) - (2 * w.b - w.tri 1 4 - w.b - w.tri 1 5)) - ((2 * w.b - w.tri 1 9 - w.b - w.tri 1 10) - (2 * 0 - 0 - 0 - 0))) := by rfl

theorem expand3 (w : Profile) : row w 0 5 [] [1,7,8] =
    ((((2 * w.mass - w.a - w.a - w.a) - (2 * w.a - w.b - w.b - w.b)) - ((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 7 - w.tri 1 2 - w.tri 1 2))) - (((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 7 - w.tri 3 4 - w.tri 2 7)) - ((2 * w.b - w.tri 1 6 - w.tri 1 2 - w.tri 1 2) - (2 * w.tri 1 6 - w.quad 1 6 1 - w.quad 1 2 4 - w.quad 2 1 6)))) := by rfl

theorem expand4 (w : Profile) : row w 3 3 [0,2,9] [] =
    (2 * w.tri 2 7 - w.quad 2 1 6 - w.quad 2 4 3 - w.tri 2 7) := by rfl

theorem expand5 (w : Profile) : row w 2 2 [0,6] [5] =
    ((2 * w.b - w.tri 1 2 - w.tri 1 2 - w.b) - (2 * w.tri 1 5 - w.quad 1 3 2 - 0 - w.tri 1 5)) := by rfl

theorem expand6 (w : Profile) : row w 0 3 [0,1,4] [] =
    (2 * w.tri 1 3 - w.tri 1 3 - w.quad 1 2 1 - w.quad 1 3 2) := by rfl

theorem expand7 (w : Profile) : row w 2 5 [] [0,3,9] =
    ((((2 * w.mass - w.a - w.a - w.a) - (2 * w.a - w.b - w.b - w.b)) - ((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 6 - w.tri 1 2 - w.tri 1 2))) - (((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 2 7 - w.tri 2 7 - w.tri 1 3)) - ((2 * w.b - w.tri 1 2 - w.tri 3 4 - w.tri 1 3) - (2 * w.tri 1 2 - w.quad 2 1 6 - w.quad 2 4 3 - w.quad 1 2 1)))) := by rfl

theorem expand8 (w : Profile) : row w 0 5 [1,7,8] [] =
    (2 * w.tri 1 6 - w.quad 1 6 1 - w.quad 1 2 4 - w.quad 2 1 6) := by rfl

theorem identity (w : Profile) :
    certificate w + 3 * w.quad 1 3 2 =
      10 * w.mass - 26 * w.a + residual w := by
  unfold certificate residual
  rw [expand0, expand1, expand2, expand3, expand4, expand5, expand6, expand7, expand8]
  omega

theorem certificate_nonneg (w : Profile) (N : Nat) (hN : 13 ≤ N) (h : Rows N w) :
    0 ≤ certificate w := by
  have h0 := h 2 1 [2] [0,1] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h1 := h 6 1 [8] [0,4] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h2 := h 9 1 [10] [0,5] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h3 := h 0 5 [] [1,7,8] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h4 := h 3 3 [0,2,9] [] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h5 := h 2 2 [0,6] [5] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h6 := h 0 3 [0,1,4] [] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h7 := h 2 5 [] [0,3,9] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h8 := h 0 5 [1,7,8] [] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  unfold certificate
  exact (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 13) h0)
      (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) h1))
      (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) h2))
      (Int.mul_nonneg (by decide : (0 : Int) ≤ 1) h3))
      (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) h4))
      (Int.mul_nonneg (by decide : (0 : Int) ≤ 1) h5))
      (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) h6))
      (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) h7))
      (Int.mul_nonneg (by decide : (0 : Int) ≤ 1) h8))

theorem obstruction (w : Profile) (N : Nat) (hN : 13 ≤ N) (h : Rows N w) :
    26 * w.a + 3 * w.quad 1 3 2 ≤ 10 * w.mass + residual w := by
  have h₁ := certificate_nonneg w N hN h
  have h₂ := identity w
  omega

theorem upper (w : Profile) (N : Nat) (hN : 13 ≤ N) (h : Rows N w)
    (hq : 0 ≤ w.quad 1 3 2) (hr : residual w ≤ 0) :
    13 * w.a ≤ 5 * w.mass := by
  have h₁ := obstruction w N hN h
  omega

theorem seven_equal (w : Profile) (c : Int)
    (h1 : w.tri 1 4 = c) (h2 : w.tri 1 9 = c) (h3 : w.tri 1 10 = c)
    (h4 : w.tri 1 5 = c) (h5 : w.tri 1 6 = c) (h6 : w.tri 2 7 = c)
    (h7 : w.tri 3 4 = c) : residual w = 0 := by
  unfold residual
  omega

-- Only the entries used by the nine rows. The complete table lives in
-- VerifySA3.mjs. No global feasibility is asserted for this projection.
def projection : Profile where
  mass := 416
  a := 160
  b := 50
  tri i j := match i, j with
    | 1, 2 => 20
    | 1, 3 => 12
    | 1, 7 => 16
    | _, _ => 10
  quad i j k := match i, j, k with
    | 1, 6, 1 => 9
    | 1, 2, 4 => 6
    | 2, 1, 6 => 5
    | 2, 4, 3 => 5
    | 1, 2, 1 => 12
    | _, _, _ => 0

theorem tight :
    row projection 2 1 [2] [0,1] = 0 ∧
    row projection 6 1 [8] [0,4] = 0 ∧
    row projection 9 1 [10] [0,5] = 0 ∧
    row projection 0 5 [] [1,7,8] = 0 ∧
    row projection 3 3 [0,2,9] [] = 0 ∧
    row projection 2 2 [0,6] [5] = 0 ∧
    row projection 0 3 [0,1,4] [] = 0 ∧
    row projection 2 5 [] [0,3,9] = 0 ∧
    row projection 0 5 [1,7,8] [] = 0 ∧
    residual projection = 0 ∧ projection.quad 1 3 2 = 0 ∧
    13 * projection.a = 5 * projection.mass ∧
    53 * projection.mass < 138 * projection.a := by decide

#print axioms identity
#print axioms obstruction
#print axioms upper
#print axioms seven_equal
#print axioms tight
end SA3Five
