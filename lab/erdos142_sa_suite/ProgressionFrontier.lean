-- Standalone file, SA2 algebra, interval SA3 identities and prime dual arithmetic.
-- Arithmetic over scaled integer profiles. The affine-limit argument and
-- the universal arrangement proof are given in the accompanying manuscript.
-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Alexander Stephen Donahue, Independent Researcher, Spokane, Washington
-- ORCID 0009-0006-8168-9648
-- Elimination for the affine projection. All quantities are scaled integers.
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Interval142

def num (k : Int) := (k-1)*(k*k-3*k+3)
def den (k : Int) := k*k*k-3*k*k+5*k-2
def F (k b : Int) := (k-3)*b
def G (k a b : Int) := (2*k-3)*b-(k-2)*a
def H (k m a b : Int) := (k-1)*m-(3*k-2)*a+(3*k-1)*b
def U (k a b : Int) := (k-2)*G k a b-(k-1)*F k b
def L (k m a b : Int) := (k-1)*H k m a b-k*G k a b

theorem eliminate (k m a b : Int) :
    (k*k-3*k+3)*L k m a b - (k*k-k+1)*U k a b =
    (k-1)*(num k*m-den k*a) := by
  unfold U L F G H num den
  grind

/-- A and B are the tail sums of the two parities, after centering.
The last two conditions are the two rectangle inequalities. -/
theorem oddGrids (h u l A B : Int) (hh : 0 < h) (tail : 0 ≤ A+B)
    (grid1 : 3*h*u+A ≤ 2*h*l) (grid2 : 2*(h*u+B) ≤ 2*h*l) :
    4*u ≤ 3*l := by
  apply Int.le_of_mul_le_mul_left _ hh
  have he : h*(4*u) = 4*(h*u) := by grind
  have hf : h*(3*l) = 3*(h*l) := by grind
  have hg : 3*h*u = 3*(h*u) := by grind
  have hi : 2*h*l = 2*(h*l) := by grind
  omega

/-- Two interleaved progressions in the even case. -/
theorem evenGrid (k u l s : Int) (lo : (k-1)*u ≤ s)
    (hi : s ≤ l-u) : k*u ≤ l := by
  rw [Int.sub_mul, Int.one_mul] at lo
  omega

/-- Unnormalized centered projection of the lifted edge constraints.
No integrality of real LP solutions is presumed. Rational data are scaled. -/
def Bound (k u l : Int) : Prop :=
  0 ≤ l ∧ ((k = 3 ∧ 3*u ≤ l) ∨ (k = 5 ∧ 11*u ≤ 3*l) ∨
    (k = 7 ∧ 20*u ≤ 8*l) ∨ (4 ≤ k ∧ k*u ≤ l) ∨ (9 ≤ k ∧ 4*u ≤ 3*l))

theorem strictMargin (k u l : Int) (p : Bound k u l) :
    l ≤ 4*((k*k-3*k+3)*l-(k*k-k+1)*u) := by
  rcases p with ⟨hl, ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨hk,h⟩ | ⟨hk,h⟩⟩
  · omega
  · omega
  · omega
  · have t : 0 ≤ l-2*u := by
      by_cases hu : 0 ≤ u
      · have hx := Int.mul_nonneg (show 0 ≤ k-2 by omega) hu
        rw [Int.sub_mul] at hx
        omega
      · omega
    have q : 0 ≤ k*k-k+1 := by
      have hn := Int.mul_nonneg (show 0 ≤ k by omega) (show 0 ≤ k-1 by omega)
      rw [Int.mul_sub, Int.mul_one] at hn
      omega
    have r : 0 ≤ 2*k*k-10*k+9 := by
      have hn := Int.mul_nonneg (show 0 ≤ k-4 by omega) (show 0 ≤ 2*k-2 by omega)
      have hx : (k-4)*(2*k-2) = 2*k*k-10*k+8 := by grind
      omega
    have hx := Int.mul_nonneg q t
    have hy := Int.mul_nonneg r hl
    have hz : 4*((k*k-3*k+3)*l-(k*k-k+1)*u)-l =
        2*((k*k-k+1)*(l-2*u))+(2*k*k-10*k+9)*l := by grind
    omega
  · have q : 0 ≤ k*k-k+1 := by
      have hn := Int.mul_nonneg (show 0 ≤ k by omega) (show 0 ≤ k-1 by omega)
      rw [Int.mul_sub, Int.mul_one] at hn
      omega
    have r : 0 ≤ k*k-9*k+8 := by
      have hn := Int.mul_nonneg (show 0 ≤ k-9 by omega) (show 0 ≤ k by omega)
      rw [Int.sub_mul] at hn
      omega
    have hx := Int.mul_nonneg q (show 0 ≤ 3*l-4*u by omega)
    have hy := Int.mul_nonneg r hl
    have hz : 4*((k*k-3*k+3)*l-(k*k-k+1)*u)-l =
        (k*k-k+1)*(3*l-4*u)+(k*k-9*k+8)*l := by grind
    omega

theorem projectionUpper (k m a b : Int) (hk : 3 ≤ k) (_hm : 0 < m)
    (p : Bound k (U k a b) (L k m a b)) :
    den k*a ≤ num k*m ∧
    L k m a b ≤ 4*((k-1)*(num k*m-den k*a)) := by
  have H1 := strictMargin _ _ _ p
  rw [eliminate] at H1
  have H2 := p.1
  refine ⟨?_, H1⟩
  apply Int.le_of_mul_le_mul_left _ (show 0 < k-1 by omega)
  rw [Int.mul_sub] at H1
  omega

theorem attained (k : Int) (hk : 3 ≤ k) :
    0 < den k ∧
    U k (num k) ((k-1)*(k-2)*(k-2)) = 0 ∧
    L k (den k) (num k) ((k-1)*(k-2)*(k-2)) = 0 := by
  have hp := Int.mul_nonneg (show 0 ≤ k-1 by omega) (show 0 ≤ k-2 by omega)
  have hq := Int.mul_nonneg hp (show 0 ≤ k-3 by omega)
  have hd : den k = 1+3*(k-1)+3*((k-1)*(k-2))+(k-1)*(k-2)*(k-3) := by
    unfold den
    grind
  refine ⟨by omega, ?_, ?_⟩
  · unfold U F G num
    grind
  · unfold L G H num den
    grind

#print axioms eliminate
#print axioms oddGrids
#print axioms evenGrid
#print axioms projectionUpper
#print axioms attained
end Interval142


-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Alexander Stephen Donahue | ORCID 0009-0006-8168-9648
-- Independent Researcher, Spokane, Washington
-- Lean 4, core only. RatioFrontier.mjs checks the primal enumeration.
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

namespace IntervalFrontier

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

set_option maxHeartbeats 20000000
set_option maxRecDepth 16000

def imbalance (w : Profile) : Int :=
  162 * w.tri 5 7 - 1410 * w.tri 1 8 + 1702 * w.tri 2 9 - 332 * w.quad 7 9 8 + 331 * w.tri 5 6 + 331 * w.tri 3 10 + 1018 * w.tri 2 3 + 1018 * w.tri 3 8 - 332 * w.quad 2 1 14 - 828 * w.tri 2 5 - 332 * w.tri 2 17 - 332 * w.tri 3 16 - 664 * w.tri 1 16 + 332 * w.quad 2 1 16 - 332 * w.tri 4 9 - 332 * w.tri 1 12 + 332 * w.quad 1 8 4 - 166 * w.tri 1 4 - 166 * w.tri 1 11

def specialCert (w : Profile) : Int :=
  162 * row w 2 6 [14] [0,7] +
  746 * row w 6 3 [] [0,3,4] +
  332 * row w 7 1 [0,1,8] [] +
  2456 * row w 3 3 [0,2,9] [] +
  2802 * row w 6 1 [8] [0,4] +
  851 * row w 7 2 [9] [0,18] +
  498 * row w 5 2 [3,9] [0] +
  332 * row w 8 8 [0,7,24] [] +
  331 * row w 10 3 [10] [0,5] +
  11233 * row w 2 1 [2] [0,1] +
  498 * row w 3 3 [0,4,9] [] +
  572 * row w 0 5 [] [1,7,8] +
  248 * row w 0 9 [0,6,8] [] +
  634 * row w 0 3 [0,1,4] [] +
  1958 * row w 2 5 [] [0,3,9] +
  166 * row w 8 3 [0,12,14] [] +
  166 * row w 8 3 [14] [0,7] +
  662 * row w 6 1 [0,2,8] [] +
  240 * row w 0 5 [1,7,8] [] +
  1018 * row w 8 3 [8] [0,4] +
  662 * row w 2 3 [0,6,8] [] +
  634 * row w 4 1 [0,6] [2] +
  1352 * row w 5 1 [6] [0,12] +
  332 * row w 15 1 [0,14,17] [] +
  248 * row w 14 2 [18] [0,9] +
  746 * row w 6 3 [0,8,9] [] +
  166 * row w 3 2 [0,1,7] [] +
  662 * row w 1 4 [] [0,6,8] +
  332 * row w 14 5 [] [0,16,17] +
  332 * row w 3 5 [] [0,1,9] +
  166 * row w 4 7 [] [0,12,14]

theorem specialTerm0 (w : Profile) : row w 2 6 [14] [0,7] =
    (((2 * w.a - w.b - w.b - w.a) - (2 * w.b - w.tri 5 7 - w.tri 1 6 - w.b)) - ((2 * w.b - w.tri 1 6 - w.tri 3 4 - w.b) - (2 * 0 - 0 - 0 - 0))) := by rfl

theorem specialTerm1 (w : Profile) : row w 6 3 [] [0,3,4] =
    ((((2 * w.mass - w.a - w.a - w.a) - (2 * w.a - w.b - w.b - w.b)) - ((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 2 - w.tri 1 5 - w.tri 1 8))) - (((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 2 - w.tri 4 5 - w.tri 1 2)) - ((2 * w.b - 0 - w.tri 1 2 - w.tri 1 3) - (2 * w.tri 1 3 - 0 - w.quad 3 1 5 - w.quad 3 1 8)))) := by rfl

theorem specialTerm2 (w : Profile) : row w 7 1 [0,1,8] [] =
    (2 * w.tri 1 7 - w.quad 1 6 1 - w.tri 1 7 - w.quad 1 7 1) := by rfl

theorem specialTerm3 (w : Profile) : row w 3 3 [0,2,9] [] =
    (2 * w.tri 2 7 - w.quad 2 1 6 - w.quad 2 4 3 - w.tri 2 7) := by rfl

theorem specialTerm4 (w : Profile) : row w 6 1 [8] [0,4] =
    (((2 * w.a - w.b - w.b - w.a) - (2 * w.b - 0 - w.tri 1 3 - w.b)) - ((2 * w.b - w.tri 1 3 - w.tri 1 7 - w.b) - (2 * 0 - 0 - 0 - 0))) := by rfl

theorem specialTerm5 (w : Profile) : row w 7 2 [9] [0,18] =
    (((2 * w.a - w.b - w.a - w.b) - (2 * w.b - w.tri 2 9 - w.b - w.tri 2 7)) - ((2 * w.b - w.tri 2 7 - w.b - w.tri 2 9) - (2 * 0 - 0 - 0 - 0))) := by rfl

theorem specialTerm6 (w : Profile) : row w 5 2 [3,9] [0] =
    ((2 * w.b - w.tri 1 2 - w.tri 1 2 - w.b) - (2 * w.tri 1 2 - w.quad 3 2 4 - w.quad 2 4 3 - w.tri 1 2)) := by rfl

theorem specialTerm7 (w : Profile) : row w 8 8 [0,7,24] [] =
    (2 * w.tri 7 17 - w.quad 7 1 16 - w.quad 7 9 8 - w.tri 7 17) := by rfl

theorem specialTerm8 (w : Profile) : row w 10 3 [10] [0,5] =
    (((2 * w.a - w.a - w.b - w.b) - (2 * w.b - w.b - w.tri 3 5 - w.tri 5 6)) - ((2 * w.b - w.b - w.tri 3 10 - w.tri 3 5) - (2 * 0 - 0 - 0 - 0))) := by rfl

theorem specialTerm9 (w : Profile) : row w 2 1 [2] [0,1] =
    (((2 * w.a - w.a - w.b - w.b) - (2 * w.b - w.b - 0 - w.tri 1 2)) - ((2 * w.b - w.b - w.tri 1 2 - 0) - (2 * 0 - 0 - 0 - 0))) := by rfl

theorem specialTerm10 (w : Profile) : row w 3 3 [0,4,9] [] =
    (2 * w.tri 4 5 - w.quad 3 1 5 - w.quad 3 2 4 - w.tri 4 5) := by rfl

theorem specialTerm11 (w : Profile) : row w 0 5 [] [1,7,8] =
    ((((2 * w.mass - w.a - w.a - w.a) - (2 * w.a - w.b - w.b - w.b)) - ((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 7 - w.tri 1 2 - w.tri 1 2))) - (((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 7 - w.tri 3 4 - w.tri 2 7)) - ((2 * w.b - w.tri 1 6 - w.tri 1 2 - w.tri 1 2) - (2 * w.tri 1 6 - w.quad 1 6 1 - w.quad 1 2 4 - w.quad 2 1 6)))) := by rfl

theorem specialTerm12 (w : Profile) : row w 0 9 [0,6,8] [] =
    (2 * w.tri 1 3 - w.tri 1 3 - w.quad 1 2 6 - w.quad 3 1 5) := by rfl

theorem specialTerm13 (w : Profile) : row w 0 3 [0,1,4] [] =
    (2 * w.tri 1 3 - w.tri 1 3 - w.quad 1 2 1 - w.quad 1 3 2) := by rfl

theorem specialTerm14 (w : Profile) : row w 2 5 [] [0,3,9] =
    ((((2 * w.mass - w.a - w.a - w.a) - (2 * w.a - w.b - w.b - w.b)) - ((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 6 - w.tri 1 2 - w.tri 1 2))) - (((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 2 7 - w.tri 2 7 - w.tri 1 3)) - ((2 * w.b - w.tri 1 2 - w.tri 3 4 - w.tri 1 3) - (2 * w.tri 1 2 - w.quad 2 1 6 - w.quad 2 4 3 - w.quad 1 2 1)))) := by rfl

theorem specialTerm15 (w : Profile) : row w 8 3 [0,12,14] [] =
    (2 * w.tri 1 6 - w.quad 1 2 4 - w.quad 2 1 11 - w.tri 1 6) := by rfl

theorem specialTerm16 (w : Profile) : row w 8 3 [14] [0,7] =
    (((2 * w.a - w.b - w.b - w.a) - (2 * w.b - w.tri 1 6 - w.tri 3 4 - w.b)) - ((2 * w.b - w.tri 3 4 - w.tri 3 11 - w.b) - (2 * 0 - 0 - 0 - 0))) := by rfl

theorem specialTerm17 (w : Profile) : row w 6 1 [0,2,8] [] =
    (2 * w.tri 1 3 - w.quad 1 2 1 - w.quad 1 5 2 - w.tri 1 3) := by rfl

theorem specialTerm18 (w : Profile) : row w 0 5 [1,7,8] [] =
    (2 * w.tri 1 6 - w.quad 1 6 1 - w.quad 1 2 4 - w.quad 2 1 6) := by rfl

theorem specialTerm19 (w : Profile) : row w 8 3 [8] [0,4] =
    (((2 * w.a - w.a - w.b - w.b) - (2 * w.b - w.b - w.tri 3 4 - w.tri 2 3)) - ((2 * w.b - w.b - w.tri 3 8 - w.tri 3 4) - (2 * 0 - 0 - 0 - 0))) := by rfl

theorem specialTerm20 (w : Profile) : row w 2 3 [0,6,8] [] =
    (2 * w.tri 1 3 - w.quad 1 2 1 - w.quad 2 1 5 - w.tri 1 3) := by rfl

theorem specialTerm21 (w : Profile) : row w 4 1 [0,6] [2] =
    ((2 * w.b - w.tri 1 2 - w.tri 1 5 - w.b) - (2 * w.tri 1 2 - 0 - w.quad 1 3 2 - w.tri 1 2)) := by rfl

theorem specialTerm22 (w : Profile) : row w 5 1 [6] [0,12] =
    (((2 * w.a - w.b - w.a - w.b) - (2 * w.b - w.tri 1 6 - w.b - w.tri 1 5)) - ((2 * w.b - w.tri 1 5 - w.b - w.tri 1 6) - (2 * 0 - 0 - 0 - 0))) := by rfl

theorem specialTerm23 (w : Profile) : row w 15 1 [0,14,17] [] =
    (2 * w.tri 3 14 - w.quad 2 1 14 - w.quad 1 2 14 - w.tri 3 14) := by rfl

theorem specialTerm24 (w : Profile) : row w 14 2 [18] [0,9] =
    (((2 * w.a - w.b - w.b - w.a) - (2 * w.b - w.tri 4 5 - w.tri 2 7 - w.b)) - ((2 * w.b - w.tri 2 7 - w.tri 1 8 - w.b) - (2 * 0 - 0 - 0 - 0))) := by rfl

theorem specialTerm25 (w : Profile) : row w 6 3 [0,8,9] [] =
    (2 * w.tri 1 8 - w.quad 1 2 6 - w.tri 1 8 - w.quad 3 1 8) := by rfl

theorem specialTerm26 (w : Profile) : row w 3 2 [0,1,7] [] =
    (2 * w.tri 1 6 - w.quad 1 2 4 - w.quad 1 4 2 - w.tri 1 6) := by rfl

theorem specialTerm27 (w : Profile) : row w 1 4 [] [0,6,8] =
    ((((2 * w.mass - w.a - w.a - w.a) - (2 * w.a - w.b - w.b - w.b)) - ((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 2 5 - w.tri 1 2 - w.tri 1 2))) - (((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 7 - w.tri 3 5 - w.tri 1 8)) - ((2 * w.b - w.tri 1 5 - w.tri 1 5 - w.tri 1 2) - (2 * w.tri 1 3 - w.quad 1 5 2 - w.quad 2 1 5 - w.quad 1 2 6)))) := by rfl

theorem specialTerm28 (w : Profile) : row w 14 5 [] [0,16,17] =
    ((((2 * w.mass - w.a - w.a - w.a) - (2 * w.a - w.b - w.b - w.b)) - ((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 2 - w.tri 1 2 - w.tri 1 7))) - (((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 3 14 - w.tri 2 17 - w.tri 7 17)) - ((2 * w.b - w.tri 1 7 - w.tri 3 16 - w.tri 1 2) - (2 * w.tri 1 16 - w.quad 1 2 14 - w.quad 2 1 16 - w.quad 7 1 16)))) := by rfl

theorem specialTerm29 (w : Profile) : row w 3 5 [] [0,1,9] =
    ((((2 * w.mass - w.a - w.a - w.a) - (2 * w.a - w.b - w.b - w.b)) - ((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 3 - w.tri 1 7 - w.tri 1 2))) - (((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 2 - w.tri 1 8 - w.tri 4 9)) - ((2 * w.b - w.tri 1 2 - w.tri 1 7 - w.tri 1 12) - (2 * w.tri 1 8 - w.quad 1 2 6 - w.quad 1 7 1 - w.quad 1 8 4)))) := by rfl

theorem specialTerm30 (w : Profile) : row w 4 7 [] [0,12,14] =
    ((((2 * w.mass - w.a - w.a - w.a) - (2 * w.a - w.b - w.b - w.b)) - ((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 4 - w.tri 1 2 - w.tri 1 2))) - (((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 2 5 - w.tri 3 11 - w.tri 2 7)) - ((2 * w.b - w.tri 1 2 - w.tri 1 11 - w.tri 1 2) - (2 * w.tri 1 6 - w.quad 1 4 2 - w.quad 2 1 11 - w.quad 2 1 6)))) := by rfl

theorem specialIdentity (w : Profile) :
    specialCert w = 9536 * w.mass - 24749 * w.a + imbalance w := by
  unfold specialCert imbalance
  rw [specialTerm0, specialTerm1, specialTerm2, specialTerm3]
  rw [specialTerm4, specialTerm5, specialTerm6, specialTerm7]
  rw [specialTerm8, specialTerm9, specialTerm10, specialTerm11]
  rw [specialTerm12, specialTerm13, specialTerm14, specialTerm15]
  rw [specialTerm16, specialTerm17, specialTerm18, specialTerm19]
  rw [specialTerm20, specialTerm21, specialTerm22, specialTerm23]
  rw [specialTerm24, specialTerm25, specialTerm26, specialTerm27]
  rw [specialTerm28, specialTerm29, specialTerm30]
  omega

theorem specialNonneg (w : Profile) (N : Nat) (hN : 25 ≤ N) (h : Rows N w) :
    0 ≤ specialCert w := by
  have h0 := h 2 6 [14] [0,7] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h1 := h 6 3 [] [0,3,4] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h2 := h 7 1 [0,1,8] [] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h3 := h 3 3 [0,2,9] [] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h4 := h 6 1 [8] [0,4] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h5 := h 7 2 [9] [0,18] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h6 := h 5 2 [3,9] [0] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h7 := h 8 8 [0,7,24] [] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h8 := h 10 3 [10] [0,5] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h9 := h 2 1 [2] [0,1] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h10 := h 3 3 [0,4,9] [] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h11 := h 0 5 [] [1,7,8] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h12 := h 0 9 [0,6,8] [] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h13 := h 0 3 [0,1,4] [] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h14 := h 2 5 [] [0,3,9] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h15 := h 8 3 [0,12,14] [] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h16 := h 8 3 [14] [0,7] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h17 := h 6 1 [0,2,8] [] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h18 := h 0 5 [1,7,8] [] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h19 := h 8 3 [8] [0,4] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h20 := h 2 3 [0,6,8] [] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h21 := h 4 1 [0,6] [2] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h22 := h 5 1 [6] [0,12] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h23 := h 15 1 [0,14,17] [] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h24 := h 14 2 [18] [0,9] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h25 := h 6 3 [0,8,9] [] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h26 := h 3 2 [0,1,7] [] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h27 := h 1 4 [] [0,6,8] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h28 := h 14 5 [] [0,16,17] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h29 := h 3 5 [] [0,1,9] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h30 := h 4 7 [] [0,12,14] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have s0 := Int.mul_nonneg (by decide : (0 : Int) ≤ 162) h0
  have s1 := Int.add_nonneg s0 (Int.mul_nonneg (by decide : (0 : Int) ≤ 746) h1)
  have s2 := Int.add_nonneg s1 (Int.mul_nonneg (by decide : (0 : Int) ≤ 332) h2)
  have s3 := Int.add_nonneg s2 (Int.mul_nonneg (by decide : (0 : Int) ≤ 2456) h3)
  have s4 := Int.add_nonneg s3 (Int.mul_nonneg (by decide : (0 : Int) ≤ 2802) h4)
  have s5 := Int.add_nonneg s4 (Int.mul_nonneg (by decide : (0 : Int) ≤ 851) h5)
  have s6 := Int.add_nonneg s5 (Int.mul_nonneg (by decide : (0 : Int) ≤ 498) h6)
  have s7 := Int.add_nonneg s6 (Int.mul_nonneg (by decide : (0 : Int) ≤ 332) h7)
  have s8 := Int.add_nonneg s7 (Int.mul_nonneg (by decide : (0 : Int) ≤ 331) h8)
  have s9 := Int.add_nonneg s8 (Int.mul_nonneg (by decide : (0 : Int) ≤ 11233) h9)
  have s10 := Int.add_nonneg s9 (Int.mul_nonneg (by decide : (0 : Int) ≤ 498) h10)
  have s11 := Int.add_nonneg s10 (Int.mul_nonneg (by decide : (0 : Int) ≤ 572) h11)
  have s12 := Int.add_nonneg s11 (Int.mul_nonneg (by decide : (0 : Int) ≤ 248) h12)
  have s13 := Int.add_nonneg s12 (Int.mul_nonneg (by decide : (0 : Int) ≤ 634) h13)
  have s14 := Int.add_nonneg s13 (Int.mul_nonneg (by decide : (0 : Int) ≤ 1958) h14)
  have s15 := Int.add_nonneg s14 (Int.mul_nonneg (by decide : (0 : Int) ≤ 166) h15)
  have s16 := Int.add_nonneg s15 (Int.mul_nonneg (by decide : (0 : Int) ≤ 166) h16)
  have s17 := Int.add_nonneg s16 (Int.mul_nonneg (by decide : (0 : Int) ≤ 662) h17)
  have s18 := Int.add_nonneg s17 (Int.mul_nonneg (by decide : (0 : Int) ≤ 240) h18)
  have s19 := Int.add_nonneg s18 (Int.mul_nonneg (by decide : (0 : Int) ≤ 1018) h19)
  have s20 := Int.add_nonneg s19 (Int.mul_nonneg (by decide : (0 : Int) ≤ 662) h20)
  have s21 := Int.add_nonneg s20 (Int.mul_nonneg (by decide : (0 : Int) ≤ 634) h21)
  have s22 := Int.add_nonneg s21 (Int.mul_nonneg (by decide : (0 : Int) ≤ 1352) h22)
  have s23 := Int.add_nonneg s22 (Int.mul_nonneg (by decide : (0 : Int) ≤ 332) h23)
  have s24 := Int.add_nonneg s23 (Int.mul_nonneg (by decide : (0 : Int) ≤ 248) h24)
  have s25 := Int.add_nonneg s24 (Int.mul_nonneg (by decide : (0 : Int) ≤ 746) h25)
  have s26 := Int.add_nonneg s25 (Int.mul_nonneg (by decide : (0 : Int) ≤ 166) h26)
  have s27 := Int.add_nonneg s26 (Int.mul_nonneg (by decide : (0 : Int) ≤ 662) h27)
  have s28 := Int.add_nonneg s27 (Int.mul_nonneg (by decide : (0 : Int) ≤ 332) h28)
  have s29 := Int.add_nonneg s28 (Int.mul_nonneg (by decide : (0 : Int) ≤ 332) h29)
  have s30 := Int.add_nonneg s29 (Int.mul_nonneg (by decide : (0 : Int) ≤ 166) h30)
  exact s30

theorem specialUpper (w : Profile) (N : Nat) (hN : 25 ≤ N) (h : Rows N w)
    (hz : imbalance w ≤ 0) :
    24749 * w.a ≤ 9536 * w.mass := by
  have hp := specialNonneg w N hN h
  rw [specialIdentity] at hp
  omega

theorem flat (w : Profile) (c q : Int)
    (h0 : w.tri 5 7 = c)
    (h1 : w.tri 1 8 = c)
    (h2 : w.tri 2 9 = c)
    (h3 : w.quad 7 9 8 = q)
    (h4 : w.tri 5 6 = c)
    (h5 : w.tri 3 10 = c)
    (h6 : w.tri 2 3 = c)
    (h7 : w.tri 3 8 = c)
    (h8 : w.quad 2 1 14 = q)
    (h9 : w.tri 2 5 = c)
    (h10 : w.tri 2 17 = c)
    (h11 : w.tri 3 16 = c)
    (h12 : w.tri 1 16 = c)
    (h13 : w.quad 2 1 16 = q)
    (h14 : w.tri 4 9 = c)
    (h15 : w.tri 1 12 = c)
    (h16 : w.quad 1 8 4 = q)
    (h17 : w.tri 1 4 = c)
    (h18 : w.tri 1 11 = c) :
    imbalance w = 0 := by
  unfold imbalance
  omega

def globalCert (w : Profile) : Int :=
  1816 * row w 0 1 [0] [4,8] +
  408 * row w 0 9 [0,6] [2] +
  438 * row w 0 3 [0,1,4] [] +
  9523 * row w 0 1 [2] [3,4] +
  908 * row w 0 3 [3,4,12] [] +
  574 * row w 1 4 [] [0,6,8] +
  108 * row w 0 7 [] [4,6,18] +
  1920 * row w 0 3 [0,2,9] [] +
  179 * row w 2 3 [5] [0,10] +
  658 * row w 0 3 [] [8,9,12] +
  486 * row w 0 5 [] [1,7,8] +
  486 * row w 0 5 [1,7,8] [] +
  341 * row w 5 2 [7] [0,14] +
  280 * row w 0 15 [] [12,14,18] +
  1095 * row w 5 1 [6] [0,12] +
  837 * row w 1 3 [4] [0,8] +
  330 * row w 0 1 [0,6] [4] +
  250 * row w 0 3 [0,4] [12] +
  574 * row w 0 1 [0,6,8] [] +
  574 * row w 0 3 [0,2,8] [] +
  1478 * row w 2 5 [] [0,3,9] +
  250 * row w 0 3 [0,4,9] [] +
  108 * row w 0 11 [] [4,12,16] +
  34 * row w 0 6 [] [3,5,9] +
  658 * row w 0 2 [0] [9,18] +
  108 * row w 0 6 [0] [7,14] +
  408 * row w 0 9 [0,6,8] [] +
  108 * row w 0 3 [0] [7,14] +
  108 * row w 0 5 [0] [8,16] +
  108 * row w 0 10 [] [4,6,9] +
  108 * row w 0 2 [2,5,16] [] +
  54 * row w 0 1 [0] [12,24] +
  108 * row w 0 7 [2,6,7] [] +
  54 * row w 0 15 [] [6,7,9] +
  54 * row w 0 3 [4,6,27] []

theorem globalTerm0 (w : Profile) : row w 0 1 [0] [4,8] =
    (((2 * w.a - w.a - w.b - w.b) - (2 * w.b - w.b - w.tri 1 7 - w.tri 1 3)) - ((2 * w.b - w.b - w.tri 1 3 - 0) - (2 * 0 - 0 - 0 - 0))) := by rfl

theorem globalTerm1 (w : Profile) : row w 0 9 [0,6] [2] =
    ((2 * w.b - w.b - w.tri 1 2 - w.tri 1 2) - (2 * w.tri 1 2 - w.tri 1 2 - w.quad 2 4 3 - w.quad 1 2 6)) := by rfl

theorem globalTerm2 (w : Profile) : row w 0 3 [0,1,4] [] =
    (2 * w.tri 1 3 - w.tri 1 3 - w.quad 1 2 1 - w.quad 1 3 2) := by rfl

theorem globalTerm3 (w : Profile) : row w 0 1 [2] [3,4] =
    (((2 * w.a - w.b - w.b - w.a) - (2 * w.b - 0 - w.tri 1 2 - w.b)) - ((2 * w.b - w.tri 1 2 - 0 - w.b) - (2 * 0 - 0 - 0 - 0))) := by rfl

theorem globalTerm4 (w : Profile) : row w 0 3 [3,4,12] [] =
    (2 * w.tri 1 8 - w.quad 3 1 8 - w.tri 1 8 - w.quad 1 2 6) := by rfl

theorem globalTerm5 (w : Profile) : row w 1 4 [] [0,6,8] =
    ((((2 * w.mass - w.a - w.a - w.a) - (2 * w.a - w.b - w.b - w.b)) - ((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 2 5 - w.tri 1 2 - w.tri 1 2))) - (((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 7 - w.tri 3 5 - w.tri 1 8)) - ((2 * w.b - w.tri 1 5 - w.tri 1 5 - w.tri 1 2) - (2 * w.tri 1 3 - w.quad 1 5 2 - w.quad 2 1 5 - w.quad 1 2 6)))) := by rfl

theorem globalTerm6 (w : Profile) : row w 0 7 [] [4,6,18] =
    ((((2 * w.mass - w.a - w.a - w.a) - (2 * w.a - w.b - w.b - w.b)) - ((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 2 - w.tri 1 11 - w.tri 1 2))) - (((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 2 7 - w.tri 3 11 - w.tri 2 5)) - ((2 * w.b - w.tri 1 2 - w.tri 1 2 - w.tri 1 4) - (2 * w.tri 1 6 - w.quad 2 1 6 - w.quad 2 1 11 - w.quad 1 4 2)))) := by rfl

theorem globalTerm7 (w : Profile) : row w 0 3 [0,2,9] [] =
    (2 * w.tri 2 7 - w.tri 2 7 - w.quad 2 1 6 - w.quad 2 4 3) := by rfl

theorem globalTerm8 (w : Profile) : row w 2 3 [5] [0,10] =
    (((2 * w.a - w.b - w.a - w.b) - (2 * w.b - w.tri 3 5 - w.b - w.tri 2 3)) - ((2 * w.b - w.tri 2 3 - w.b - w.tri 3 5) - (2 * 0 - 0 - 0 - 0))) := by rfl

theorem globalTerm9 (w : Profile) : row w 0 3 [] [8,9,12] =
    ((((2 * w.mass - w.a - w.a - w.a) - (2 * w.a - w.b - w.b - w.b)) - ((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 3 - w.tri 1 2 - 0))) - (((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 2 - w.tri 4 5 - w.tri 1 2)) - ((2 * w.b - w.tri 1 8 - w.tri 1 5 - w.tri 1 2) - (2 * w.tri 1 3 - w.quad 3 1 8 - w.quad 3 1 5 - 0)))) := by rfl

theorem globalTerm10 (w : Profile) : row w 0 5 [] [1,7,8] =
    ((((2 * w.mass - w.a - w.a - w.a) - (2 * w.a - w.b - w.b - w.b)) - ((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 7 - w.tri 1 2 - w.tri 1 2))) - (((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 7 - w.tri 3 4 - w.tri 2 7)) - ((2 * w.b - w.tri 1 6 - w.tri 1 2 - w.tri 1 2) - (2 * w.tri 1 6 - w.quad 1 6 1 - w.quad 1 2 4 - w.quad 2 1 6)))) := by rfl

theorem globalTerm11 (w : Profile) : row w 0 5 [1,7,8] [] =
    (2 * w.tri 1 6 - w.quad 1 6 1 - w.quad 1 2 4 - w.quad 2 1 6) := by rfl

theorem globalTerm12 (w : Profile) : row w 5 2 [7] [0,14] =
    (((2 * w.a - w.b - w.a - w.b) - (2 * w.b - w.tri 2 7 - w.b - w.tri 2 5)) - ((2 * w.b - w.tri 2 5 - w.b - w.tri 2 7) - (2 * 0 - 0 - 0 - 0))) := by rfl

theorem globalTerm13 (w : Profile) : row w 0 15 [] [12,14,18] =
    ((((2 * w.mass - w.a - w.a - w.a) - (2 * w.a - w.b - w.b - w.b)) - ((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 2 7 - w.tri 1 3 - w.tri 1 3))) - (((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 2 - 0 - w.tri 1 2)) - ((2 * w.b - w.tri 1 6 - w.tri 1 2 - w.tri 1 8) - (2 * w.tri 1 2 - w.quad 2 1 6 - 0 - w.quad 1 2 6)))) := by rfl

theorem globalTerm14 (w : Profile) : row w 5 1 [6] [0,12] =
    (((2 * w.a - w.b - w.a - w.b) - (2 * w.b - w.tri 1 6 - w.b - w.tri 1 5)) - ((2 * w.b - w.tri 1 5 - w.b - w.tri 1 6) - (2 * 0 - 0 - 0 - 0))) := by rfl

theorem globalTerm15 (w : Profile) : row w 1 3 [4] [0,8] =
    (((2 * w.a - w.b - w.a - w.b) - (2 * w.b - w.tri 3 4 - w.b - w.tri 1 3)) - ((2 * w.b - w.tri 1 3 - w.b - w.tri 3 4) - (2 * 0 - 0 - 0 - 0))) := by rfl

theorem globalTerm16 (w : Profile) : row w 0 1 [0,6] [4] =
    ((2 * w.b - w.b - w.tri 1 5 - w.tri 1 2) - (2 * w.tri 1 2 - w.tri 1 2 - w.quad 1 3 2 - 0)) := by rfl

theorem globalTerm17 (w : Profile) : row w 0 3 [0,4] [12] =
    ((2 * w.b - w.b - w.tri 1 3 - w.tri 1 2) - (2 * w.tri 1 2 - w.tri 1 2 - w.quad 3 1 8 - 0)) := by rfl

theorem globalTerm18 (w : Profile) : row w 0 1 [0,6,8] [] =
    (2 * w.tri 1 3 - w.tri 1 3 - w.quad 1 5 2 - w.quad 1 2 1) := by rfl

theorem globalTerm19 (w : Profile) : row w 0 3 [0,2,8] [] =
    (2 * w.tri 1 3 - w.tri 1 3 - w.quad 2 1 5 - w.quad 1 2 1) := by rfl

theorem globalTerm20 (w : Profile) : row w 2 5 [] [0,3,9] =
    ((((2 * w.mass - w.a - w.a - w.a) - (2 * w.a - w.b - w.b - w.b)) - ((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 6 - w.tri 1 2 - w.tri 1 2))) - (((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 2 7 - w.tri 2 7 - w.tri 1 3)) - ((2 * w.b - w.tri 1 2 - w.tri 3 4 - w.tri 1 3) - (2 * w.tri 1 2 - w.quad 2 1 6 - w.quad 2 4 3 - w.quad 1 2 1)))) := by rfl

theorem globalTerm21 (w : Profile) : row w 0 3 [0,4,9] [] =
    (2 * w.tri 4 5 - w.tri 4 5 - w.quad 3 1 5 - w.quad 3 2 4) := by rfl

theorem globalTerm22 (w : Profile) : row w 0 11 [] [4,12,16] =
    ((((2 * w.mass - w.a - w.a - w.a) - (2 * w.a - w.b - w.b - w.b)) - ((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 3 - w.tri 1 4 - w.tri 2 3))) - (((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 3 - w.tri 5 7 - w.tri 1 2)) - ((2 * w.b - w.tri 1 2 - w.tri 1 7 - w.tri 4 5) - (2 * w.tri 1 2 - w.quad 1 2 1 - w.quad 4 1 7 - w.quad 3 2 4)))) := by rfl

theorem globalTerm23 (w : Profile) : row w 0 6 [] [3,5,9] =
    ((((2 * w.mass - w.a - w.a - w.a) - (2 * w.a - w.b - w.b - w.b)) - ((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 4 5 - w.tri 1 3 - w.tri 3 4))) - (((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 2 - 0 - w.tri 1 2)) - ((2 * w.b - w.tri 2 3 - w.tri 1 2 - w.tri 2 7) - (2 * w.tri 1 2 - w.quad 3 2 4 - 0 - w.quad 2 4 3)))) := by rfl

theorem globalTerm24 (w : Profile) : row w 0 2 [0] [9,18] =
    (((2 * w.a - w.a - w.b - w.b) - (2 * w.b - w.b - w.tri 1 8 - w.tri 2 7)) - ((2 * w.b - w.b - w.tri 2 7 - w.tri 4 5) - (2 * 0 - 0 - 0 - 0))) := by rfl

theorem globalTerm25 (w : Profile) : row w 0 6 [0] [7,14] =
    (((2 * w.a - w.a - w.b - w.b) - (2 * w.b - w.b - w.tri 3 4 - w.tri 1 6)) - ((2 * w.b - w.b - w.tri 1 6 - w.tri 5 7) - (2 * 0 - 0 - 0 - 0))) := by rfl

theorem globalTerm26 (w : Profile) : row w 0 9 [0,6,8] [] =
    (2 * w.tri 1 3 - w.tri 1 3 - w.quad 1 2 6 - w.quad 3 1 5) := by rfl

theorem globalTerm27 (w : Profile) : row w 0 3 [0] [7,14] =
    (((2 * w.a - w.a - w.b - w.b) - (2 * w.b - w.b - w.tri 3 11 - w.tri 3 4)) - ((2 * w.b - w.b - w.tri 3 4 - w.tri 1 6) - (2 * 0 - 0 - 0 - 0))) := by rfl

theorem globalTerm28 (w : Profile) : row w 0 5 [0] [8,16] =
    (((2 * w.a - w.a - w.b - w.b) - (2 * w.b - w.b - w.tri 5 11 - w.tri 3 5)) - ((2 * w.b - w.b - w.tri 3 5 - w.tri 1 4) - (2 * 0 - 0 - 0 - 0))) := by rfl

theorem globalTerm29 (w : Profile) : row w 0 10 [] [4,6,9] =
    ((((2 * w.mass - w.a - w.a - w.a) - (2 * w.a - w.b - w.b - w.b)) - ((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 2 - w.tri 1 3 - w.tri 3 11))) - (((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 4 5 - w.tri 1 5 - w.tri 5 11)) - ((2 * w.b - w.tri 1 2 - w.tri 1 2 - w.tri 1 7) - (2 * w.tri 2 3 - w.quad 3 2 4 - w.quad 1 3 2 - w.quad 2 3 11)))) := by rfl

theorem globalTerm30 (w : Profile) : row w 0 2 [2,5,16] [] =
    (2 * w.tri 3 11 - w.quad 2 3 11 - w.tri 3 11 - w.quad 2 1 11) := by rfl

theorem globalTerm31 (w : Profile) : row w 0 1 [0] [12,24] =
    (((2 * w.a - w.a - w.b - w.b) - (2 * w.b - w.b - w.tri 1 23 - w.tri 1 11)) - ((2 * w.b - w.b - w.tri 1 11 - w.tri 1 5) - (2 * 0 - 0 - 0 - 0))) := by rfl

theorem globalTerm32 (w : Profile) : row w 0 7 [2,6,7] [] =
    (2 * w.tri 1 4 - w.quad 1 4 2 - w.tri 1 4 - w.quad 4 1 7) := by rfl

theorem globalTerm33 (w : Profile) : row w 0 15 [] [6,7,9] =
    ((((2 * w.mass - w.a - w.a - w.a) - (2 * w.a - w.b - w.b - w.b)) - ((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 2 7 - w.tri 1 3 - w.tri 2 21))) - (((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 2 - w.tri 1 2 - w.tri 1 7)) - ((2 * w.b - w.tri 1 6 - w.tri 1 8 - w.tri 1 23) - (2 * w.tri 1 2 - w.quad 2 1 6 - w.quad 1 2 6 - w.quad 1 2 21)))) := by rfl

theorem globalTerm34 (w : Profile) : row w 0 3 [4,6,27] [] =
    (2 * w.tri 2 21 - w.quad 4 2 21 - w.quad 1 2 21 - w.tri 2 21) := by rfl

theorem globalIdentity (w : Profile) :
    globalCert w = -20165 * w.a + 7776 * w.mass - 54 * w.quad 4 2 21 := by
  unfold globalCert
  rw [globalTerm0, globalTerm1, globalTerm2, globalTerm3]
  rw [globalTerm4, globalTerm5, globalTerm6, globalTerm7]
  rw [globalTerm8, globalTerm9, globalTerm10, globalTerm11]
  rw [globalTerm12, globalTerm13, globalTerm14, globalTerm15]
  rw [globalTerm16, globalTerm17, globalTerm18, globalTerm19]
  rw [globalTerm20, globalTerm21, globalTerm22, globalTerm23]
  rw [globalTerm24, globalTerm25, globalTerm26, globalTerm27]
  rw [globalTerm28, globalTerm29, globalTerm30, globalTerm31]
  rw [globalTerm32, globalTerm33, globalTerm34]
  omega

theorem globalNonneg (w : Profile) (N : Nat) (hN : 31 ≤ N) (h : Rows N w) :
    0 ≤ globalCert w := by
  have h0 := h 0 1 [0] [4,8] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h1 := h 0 9 [0,6] [2] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h2 := h 0 3 [0,1,4] [] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h3 := h 0 1 [2] [3,4] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h4 := h 0 3 [3,4,12] [] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h5 := h 1 4 [] [0,6,8] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h6 := h 0 7 [] [4,6,18] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h7 := h 0 3 [0,2,9] [] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h8 := h 2 3 [5] [0,10] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h9 := h 0 3 [] [8,9,12] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h10 := h 0 5 [] [1,7,8] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h11 := h 0 5 [1,7,8] [] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h12 := h 5 2 [7] [0,14] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h13 := h 0 15 [] [12,14,18] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h14 := h 5 1 [6] [0,12] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h15 := h 1 3 [4] [0,8] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h16 := h 0 1 [0,6] [4] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h17 := h 0 3 [0,4] [12] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h18 := h 0 1 [0,6,8] [] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h19 := h 0 3 [0,2,8] [] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h20 := h 2 5 [] [0,3,9] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h21 := h 0 3 [0,4,9] [] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h22 := h 0 11 [] [4,12,16] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h23 := h 0 6 [] [3,5,9] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h24 := h 0 2 [0] [9,18] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h25 := h 0 6 [0] [7,14] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h26 := h 0 9 [0,6,8] [] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h27 := h 0 3 [0] [7,14] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h28 := h 0 5 [0] [8,16] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h29 := h 0 10 [] [4,6,9] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h30 := h 0 2 [2,5,16] [] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h31 := h 0 1 [0] [12,24] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h32 := h 0 7 [2,6,7] [] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h33 := h 0 15 [] [6,7,9] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h34 := h 0 3 [4,6,27] [] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have s0 := Int.mul_nonneg (by decide : (0 : Int) ≤ 1816) h0
  have s1 := Int.add_nonneg s0 (Int.mul_nonneg (by decide : (0 : Int) ≤ 408) h1)
  have s2 := Int.add_nonneg s1 (Int.mul_nonneg (by decide : (0 : Int) ≤ 438) h2)
  have s3 := Int.add_nonneg s2 (Int.mul_nonneg (by decide : (0 : Int) ≤ 9523) h3)
  have s4 := Int.add_nonneg s3 (Int.mul_nonneg (by decide : (0 : Int) ≤ 908) h4)
  have s5 := Int.add_nonneg s4 (Int.mul_nonneg (by decide : (0 : Int) ≤ 574) h5)
  have s6 := Int.add_nonneg s5 (Int.mul_nonneg (by decide : (0 : Int) ≤ 108) h6)
  have s7 := Int.add_nonneg s6 (Int.mul_nonneg (by decide : (0 : Int) ≤ 1920) h7)
  have s8 := Int.add_nonneg s7 (Int.mul_nonneg (by decide : (0 : Int) ≤ 179) h8)
  have s9 := Int.add_nonneg s8 (Int.mul_nonneg (by decide : (0 : Int) ≤ 658) h9)
  have s10 := Int.add_nonneg s9 (Int.mul_nonneg (by decide : (0 : Int) ≤ 486) h10)
  have s11 := Int.add_nonneg s10 (Int.mul_nonneg (by decide : (0 : Int) ≤ 486) h11)
  have s12 := Int.add_nonneg s11 (Int.mul_nonneg (by decide : (0 : Int) ≤ 341) h12)
  have s13 := Int.add_nonneg s12 (Int.mul_nonneg (by decide : (0 : Int) ≤ 280) h13)
  have s14 := Int.add_nonneg s13 (Int.mul_nonneg (by decide : (0 : Int) ≤ 1095) h14)
  have s15 := Int.add_nonneg s14 (Int.mul_nonneg (by decide : (0 : Int) ≤ 837) h15)
  have s16 := Int.add_nonneg s15 (Int.mul_nonneg (by decide : (0 : Int) ≤ 330) h16)
  have s17 := Int.add_nonneg s16 (Int.mul_nonneg (by decide : (0 : Int) ≤ 250) h17)
  have s18 := Int.add_nonneg s17 (Int.mul_nonneg (by decide : (0 : Int) ≤ 574) h18)
  have s19 := Int.add_nonneg s18 (Int.mul_nonneg (by decide : (0 : Int) ≤ 574) h19)
  have s20 := Int.add_nonneg s19 (Int.mul_nonneg (by decide : (0 : Int) ≤ 1478) h20)
  have s21 := Int.add_nonneg s20 (Int.mul_nonneg (by decide : (0 : Int) ≤ 250) h21)
  have s22 := Int.add_nonneg s21 (Int.mul_nonneg (by decide : (0 : Int) ≤ 108) h22)
  have s23 := Int.add_nonneg s22 (Int.mul_nonneg (by decide : (0 : Int) ≤ 34) h23)
  have s24 := Int.add_nonneg s23 (Int.mul_nonneg (by decide : (0 : Int) ≤ 658) h24)
  have s25 := Int.add_nonneg s24 (Int.mul_nonneg (by decide : (0 : Int) ≤ 108) h25)
  have s26 := Int.add_nonneg s25 (Int.mul_nonneg (by decide : (0 : Int) ≤ 408) h26)
  have s27 := Int.add_nonneg s26 (Int.mul_nonneg (by decide : (0 : Int) ≤ 108) h27)
  have s28 := Int.add_nonneg s27 (Int.mul_nonneg (by decide : (0 : Int) ≤ 108) h28)
  have s29 := Int.add_nonneg s28 (Int.mul_nonneg (by decide : (0 : Int) ≤ 108) h29)
  have s30 := Int.add_nonneg s29 (Int.mul_nonneg (by decide : (0 : Int) ≤ 108) h30)
  have s31 := Int.add_nonneg s30 (Int.mul_nonneg (by decide : (0 : Int) ≤ 54) h31)
  have s32 := Int.add_nonneg s31 (Int.mul_nonneg (by decide : (0 : Int) ≤ 108) h32)
  have s33 := Int.add_nonneg s32 (Int.mul_nonneg (by decide : (0 : Int) ≤ 54) h33)
  have s34 := Int.add_nonneg s33 (Int.mul_nonneg (by decide : (0 : Int) ≤ 54) h34)
  exact s34

theorem globalUpper (w : Profile) (N : Nat) (hN : 31 ≤ N) (h : Rows N w)
    (hn0 : 0 ≤ w.quad 4 2 21) :
    20165 * w.a ≤ 7776 * w.mass := by
  have hp := globalNonneg w N hN h
  rw [globalIdentity] at hp
  omega

theorem window :
    9536 * 2475 > 952 * 24749 ∧
    7776 * 16057 < 6192 * 20165 ∧
    7776 * 24749 = 9536 * 20165 + 154784 ∧
    9536 * 893 = 344 * 24749 + 1992 := by decide

/-- A consequence of the nine-ratio weighted inequality under the
    triple equality. The fourth moments use the same numerator scale. -/
theorem quadSeparation (M a u v : Int)
    (h : 0 ≤ 1032 * M - 2679 * a + 56 * (u - v))
    (gain : 344 * M < 893 * a) : v < u := by
  omega

#print axioms quadSeparation
#print axioms specialIdentity
#print axioms specialUpper
#print axioms flat
#print axioms globalIdentity
#print axioms globalUpper
#print axioms window
end IntervalFrontier

/- Prime cyclic upper bounds. Each hypothesis is a specific expanded linear
   inequality in the orbit coordinates emitted by PrimeCycles73.mjs.
   This is the arithmetic phase. The orbit reduction and lower certificate
   are checked separately in the executable verification scripts. -/
namespace PrimeDual
set_option autoImplicit false
set_option maxHeartbeats 20000000

theorem upper5 (M a b : Int)
    (h0 : 0 ≤ 1 * a - 4 * b)
    (h1 : 0 ≤ 2 * M - 8 * a + 12 * b)
    : 5 * a ≤ 2 * M := by
  have s0 := Int.mul_nonneg (by decide : (0 : Int) ≤ 3) h0
  have s1 := Int.add_nonneg s0 (Int.mul_nonneg (by decide : (0 : Int) ≤ 1) h1)
  have eqn :
    3 * (1 * a - 4 * b) +
    1 * (2 * M - 8 * a + 12 * b) =
      -5 * a + 2 * M := by omega
  rw [eqn] at s1
  omega
#print axioms upper5

theorem upper7 (M a b t3 : Int)
    (h0 : 0 ≤ 1 * b - 2 * t3)
    (h1 : 0 ≤ 2 * M - 9 * a + 15 * b - 4 * t3)
    (h2 : 0 ≤ 2 * a - 7 * b + 2 * t3)
    : 7 * a ≤ 3 * M := by
  have s0 := Int.mul_nonneg (by decide : (0 : Int) ≤ 1) h0
  have s1 := Int.add_nonneg s0 (Int.mul_nonneg (by decide : (0 : Int) ≤ 6) h1)
  have s2 := Int.add_nonneg s1 (Int.mul_nonneg (by decide : (0 : Int) ≤ 13) h2)
  have eqn :
    1 * (1 * b - 2 * t3) +
    6 * (2 * M - 9 * a + 15 * b - 4 * t3) +
    13 * (2 * a - 7 * b + 2 * t3) =
      12 * M - 28 * a := by omega
  rw [eqn] at s2
  omega
#print axioms upper7

theorem upper11 (M a b q37 t3 : Int)
    (h0 : 0 ≤ 1 * t3 - 2 * q37)
    (h1 : 0 ≤ 2 * M - 9 * a + 15 * b - 9 * t3 + 1 * q37)
    (h2 : 0 ≤ 2 * M - 9 * a + 15 * b - 7 * t3)
    (h3 : 0 ≤ 1 * a - 4 * b + 2 * t3)
    : 21 * a ≤ 8 * M := by
  have s0 := Int.mul_nonneg (by decide : (0 : Int) ≤ 2) h0
  have s1 := Int.add_nonneg s0 (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) h1)
  have s2 := Int.add_nonneg s1 (Int.mul_nonneg (by decide : (0 : Int) ≤ 8) h2)
  have s3 := Int.add_nonneg s2 (Int.mul_nonneg (by decide : (0 : Int) ≤ 45) h3)
  have eqn :
    2 * (1 * t3 - 2 * q37) +
    4 * (2 * M - 9 * a + 15 * b - 9 * t3 + 1 * q37) +
    8 * (2 * M - 9 * a + 15 * b - 7 * t3) +
    45 * (1 * a - 4 * b + 2 * t3) =
      24 * M - 63 * a := by omega
  rw [eqn] at s3
  omega
#print axioms upper11

theorem upper13 (M a b q43 q48 q50 t3 t4 : Int)
    (h0 : 0 ≤ 2 * M - 9 * a + 15 * b - 6 * t3 - 3 * t4 + 1 * q43)
    (h1 : 0 ≤ 1 * a - 4 * b + 2 * t3)
    (h2 : 0 ≤ 1 * t4 - 2 * q43)
    (h3 : 0 ≤ 1 * t3 - 1 * q50 - 1 * q48)
    (h4 : 0 ≤ 2 * M - 9 * a + 15 * b - 9 * t3 - 1 * t4 + 1 * q48 + 1 * q50)
    (nnt4 : 0 ≤ t4)
    : 21 * a ≤ 8 * M := by
  have s0 := Int.mul_nonneg (by decide : (0 : Int) ≤ 2) h0
  have s1 := Int.add_nonneg s0 (Int.mul_nonneg (by decide : (0 : Int) ≤ 30) h1)
  have s2 := Int.add_nonneg s1 (Int.mul_nonneg (by decide : (0 : Int) ≤ 1) h2)
  have s3 := Int.add_nonneg s2 (Int.mul_nonneg (by decide : (0 : Int) ≤ 6) h3)
  have s4 := Int.add_nonneg s3 (Int.mul_nonneg (by decide : (0 : Int) ≤ 6) h4)
  have eqn :
    2 * (2 * M - 9 * a + 15 * b - 6 * t3 - 3 * t4 + 1 * q43) +
    30 * (1 * a - 4 * b + 2 * t3) +
    1 * (1 * t4 - 2 * q43) +
    6 * (1 * t3 - 1 * q50 - 1 * q48) +
    6 * (2 * M - 9 * a + 15 * b - 9 * t3 - 1 * t4 + 1 * q48 + 1 * q50) =
      16 * M - 42 * a - 11 * t4 := by omega
  rw [eqn] at s4
  omega
#print axioms upper13

theorem upper17 (M a b q58 q62 q66 q73 t3 t4 : Int)
    (h0 : 0 ≤ 1 * t4 - 1 * q66 - 1 * q73)
    (h1 : 0 ≤ 1 * a - 4 * b + 1 * t3 + 3 * t4 - 1 * q62)
    (h2 : 0 ≤ 1 * a - 4 * b + 2 * t3)
    (h3 : 0 ≤ 2 * M - 9 * a + 15 * b - 4 * t4 - 7 * t3 + 1 * q62 + 1 * q58 + 1 * q66)
    (h4 : 0 ≤ 1 * t3 - 2 * q58)
    (nnq73 : 0 ≤ q73)
    : 21 * a ≤ 8 * M := by
  have s0 := Int.mul_nonneg (by decide : (0 : Int) ≤ 4) h0
  have s1 := Int.add_nonneg s0 (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) h1)
  have s2 := Int.add_nonneg s1 (Int.mul_nonneg (by decide : (0 : Int) ≤ 11) h2)
  have s3 := Int.add_nonneg s2 (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) h3)
  have s4 := Int.add_nonneg s3 (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) h4)
  have eqn :
    4 * (1 * t4 - 1 * q66 - 1 * q73) +
    4 * (1 * a - 4 * b + 1 * t3 + 3 * t4 - 1 * q62) +
    11 * (1 * a - 4 * b + 2 * t3) +
    4 * (2 * M - 9 * a + 15 * b - 4 * t4 - 7 * t3 + 1 * q62 + 1 * q58 + 1 * q66) +
    2 * (1 * t3 - 2 * q58) =
      -4 * q73 - 21 * a + 8 * M := by omega
  rw [eqn] at s4
  omega
#print axioms upper17

theorem upper19 (M a b q61 q64 q65 q69 q71 q81 t3 t4 t8 : Int)
    (h0 : 0 ≤ 1 * a - 4 * b + 2 * t4 + 1 * t8 + 2 * t3 - 1 * q71 - 1 * q65)
    (h1 : 0 ≤ 2 * M - 9 * a + 15 * b - 8 * t3 - 1 * t8 - 2 * t4 + 2 * q64 + 1 * q65)
    (h2 : 0 ≤ 1 * a - 4 * b + 2 * t3)
    (h3 : 0 ≤ 1 * t8 - 1 * q65 - 1 * q69)
    (h4 : 0 ≤ 2 * t4 - 1 * q64 - 1 * q61 - 1 * q81)
    (h5 : 0 ≤ 2 * M - 9 * a + 15 * b - 6 * t3 - 5 * t4 + 2 * q71 + 1 * q61)
    (h6 : 0 ≤ 1 * t4 - 1 * q64 - 1 * q71)
    (nnq71 : 0 ≤ q71)
    (nnq69 : 0 ≤ q69)
    (nnq81 : 0 ≤ q81)
    : 21 * a ≤ 8 * M := by
  have s0 := Int.mul_nonneg (by decide : (0 : Int) ≤ 2) h0
  have s1 := Int.add_nonneg s0 (Int.mul_nonneg (by decide : (0 : Int) ≤ 3) h1)
  have s2 := Int.add_nonneg s1 (Int.mul_nonneg (by decide : (0 : Int) ≤ 13) h2)
  have s3 := Int.add_nonneg s2 (Int.mul_nonneg (by decide : (0 : Int) ≤ 1) h3)
  have s4 := Int.add_nonneg s3 (Int.mul_nonneg (by decide : (0 : Int) ≤ 1) h4)
  have s5 := Int.add_nonneg s4 (Int.mul_nonneg (by decide : (0 : Int) ≤ 1) h5)
  have s6 := Int.add_nonneg s5 (Int.mul_nonneg (by decide : (0 : Int) ≤ 5) h6)
  have eqn :
    2 * (1 * a - 4 * b + 2 * t4 + 1 * t8 + 2 * t3 - 1 * q71 - 1 * q65) +
    3 * (2 * M - 9 * a + 15 * b - 8 * t3 - 1 * t8 - 2 * t4 + 2 * q64 + 1 * q65) +
    13 * (1 * a - 4 * b + 2 * t3) +
    1 * (1 * t8 - 1 * q65 - 1 * q69) +
    1 * (2 * t4 - 1 * q64 - 1 * q61 - 1 * q81) +
    1 * (2 * M - 9 * a + 15 * b - 6 * t3 - 5 * t4 + 2 * q71 + 1 * q61) +
    5 * (1 * t4 - 1 * q64 - 1 * q71) =
      -21 * a - 5 * q71 + 8 * M - 1 * q69 - 1 * q81 := by omega
  rw [eqn] at s6
  omega
#print axioms upper19

theorem upper23 (M a b q76 q77 q79 q84 q88 q90 t3 t4 t5 : Int)
    (h0 : 0 ≤ 1 * a - 4 * b + 3 * t4 + 1 * t3 - 1 * q77)
    (h1 : 0 ≤ 2 * t5 - 1 * q79 - 1 * q76 - 1 * q90)
    (h2 : 0 ≤ 1 * t3 - 2 * q79)
    (h3 : 0 ≤ 2 * t5 - 2 * q88 - 1 * q90)
    (h4 : 0 ≤ 2 * M - 9 * a + 15 * b - 1 * t4 - 5 * t5 - 5 * t3 + 1 * q88 + 2 * q76)
    (h5 : 0 ≤ 1 * a - 4 * b + 2 * t3)
    (h6 : 0 ≤ 2 * M - 9 * a + 15 * b - 6 * t3 - 1 * t4 - 4 * t5 + 1 * q90 + 1 * q79 + 1 * q84)
    (h7 : 0 ≤ 2 * M - 9 * a + 15 * b - 5 * t3 - 4 * t5 - 2 * t4 + 2 * q88 + 1 * q79)
    (h8 : 0 ≤ 1 * a - 4 * b + 3 * t5 + 1 * t4 - 1 * q84)
    (nnq77 : 0 ≤ q77)
    (nnq76 : 0 ≤ q76)
    : 21 * a ≤ 8 * M := by
  have s0 := Int.mul_nonneg (by decide : (0 : Int) ≤ 16) h0
  have s1 := Int.add_nonneg s0 (Int.mul_nonneg (by decide : (0 : Int) ≤ 192) h1)
  have s2 := Int.add_nonneg s1 (Int.mul_nonneg (by decide : (0 : Int) ≤ 14) h2)
  have s3 := Int.add_nonneg s2 (Int.mul_nonneg (by decide : (0 : Int) ≤ 24) h3)
  have s4 := Int.add_nonneg s3 (Int.mul_nonneg (by decide : (0 : Int) ≤ 40) h4)
  have s5 := Int.add_nonneg s4 (Int.mul_nonneg (by decide : (0 : Int) ≤ 743) h5)
  have s6 := Int.add_nonneg s5 (Int.mul_nonneg (by decide : (0 : Int) ≤ 216) h6)
  have s7 := Int.add_nonneg s6 (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) h7)
  have s8 := Int.add_nonneg s7 (Int.mul_nonneg (by decide : (0 : Int) ≤ 216) h8)
  have eqn :
    16 * (1 * a - 4 * b + 3 * t4 + 1 * t3 - 1 * q77) +
    192 * (2 * t5 - 1 * q79 - 1 * q76 - 1 * q90) +
    14 * (1 * t3 - 2 * q79) +
    24 * (2 * t5 - 2 * q88 - 1 * q90) +
    40 * (2 * M - 9 * a + 15 * b - 1 * t4 - 5 * t5 - 5 * t3 + 1 * q88 + 2 * q76) +
    743 * (1 * a - 4 * b + 2 * t3) +
    216 * (2 * M - 9 * a + 15 * b - 6 * t3 - 1 * t4 - 4 * t5 + 1 * q90 + 1 * q79 + 1 * q84) +
    4 * (2 * M - 9 * a + 15 * b - 5 * t3 - 4 * t5 - 2 * t4 + 2 * q88 + 1 * q79) +
    216 * (1 * a - 4 * b + 3 * t5 + 1 * t4 - 1 * q84) =
      -1365 * a - 16 * q77 - 112 * q76 + 520 * M := by omega
  rw [eqn] at s8
  omega
#print axioms upper23

theorem upper29 (M a b q100 q107 q109 q111 q112 q91 q94 q95 q96 q98 q99 t3 t4 t5 t9 : Int)
    (h0 : 0 ≤ 2 * M - 9 * a + 15 * b - 5 * t3 - 2 * t9 - 1 * t4 - 3 * t5 + 1 * q98 + 1 * q94 + 1 * q100)
    (h1 : 0 ≤ 1 * a - 4 * b + 3 * t4)
    (h2 : 0 ≤ 1 * a - 4 * b + 4 * t9)
    (h3 : 0 ≤ 1 * t4 - 1 * q111 - 1 * q91)
    (h4 : 0 ≤ 2 * M - 9 * a + 15 * b - 5 * t3 - 4 * t4 - 2 * t9 + 1 * q99 + 1 * q95 + 1 * q91)
    (h5 : 0 ≤ 1 * t5 - 1 * q100 - 1 * q112)
    (h6 : 0 ≤ 2 * M - 9 * a + 15 * b - 2 * t4 - 3 * t9 - 5 * t3 - 1 * t5 + 1 * q99 + 1 * q112 + 1 * q96)
    (h7 : 0 ≤ 1 * t9 - 1 * q99 - 1 * q100)
    (h8 : 0 ≤ 1 * t9 - 1 * q96 - 1 * q95)
    (h9 : 0 ≤ 1 * t5 - 1 * q109 - 1 * q94)
    (h10 : 0 ≤ 1 * t4 - 1 * q99 - 1 * q107)
    (h11 : 0 ≤ 1 * a - 4 * b + 2 * t5 + 1 * t9 + 1 * t4 - 1 * q98)
    (h12 : 0 ≤ 2 * M - 9 * a + 15 * b - 4 * t3 - 4 * t4 - 1 * t9 - 2 * t5 + 1 * q109 + 1 * q111 + 1 * q107)
    (h13 : 0 ≤ 1 * a - 4 * b + 2 * t3)
    (h14 : 0 ≤ 2 * M - 9 * a + 15 * b - 4 * t3 - 3 * t9 - 4 * t4 + 2 * q96 + 1 * q95)
    (h15 : 0 ≤ 1 * a - 4 * b + 4 * t5)
    : 21 * a ≤ 8 * M := by
  have s0 := Int.mul_nonneg (by decide : (0 : Int) ≤ 4) h0
  have s1 := Int.add_nonneg s0 (Int.mul_nonneg (by decide : (0 : Int) ≤ 12) h1)
  have s2 := Int.add_nonneg s1 (Int.mul_nonneg (by decide : (0 : Int) ≤ 5) h2)
  have s3 := Int.add_nonneg s2 (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) h3)
  have s4 := Int.add_nonneg s3 (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) h4)
  have s5 := Int.add_nonneg s4 (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) h5)
  have s6 := Int.add_nonneg s5 (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) h6)
  have s7 := Int.add_nonneg s6 (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) h7)
  have s8 := Int.add_nonneg s7 (Int.mul_nonneg (by decide : (0 : Int) ≤ 6) h8)
  have s9 := Int.add_nonneg s8 (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) h9)
  have s10 := Int.add_nonneg s9 (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) h10)
  have s11 := Int.add_nonneg s10 (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) h11)
  have s12 := Int.add_nonneg s11 (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) h12)
  have s13 := Int.add_nonneg s12 (Int.mul_nonneg (by decide : (0 : Int) ≤ 37) h13)
  have s14 := Int.add_nonneg s13 (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) h14)
  have s15 := Int.add_nonneg s14 (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) h15)
  have eqn :
    4 * (2 * M - 9 * a + 15 * b - 5 * t3 - 2 * t9 - 1 * t4 - 3 * t5 + 1 * q98 + 1 * q94 + 1 * q100) +
    12 * (1 * a - 4 * b + 3 * t4) +
    5 * (1 * a - 4 * b + 4 * t9) +
    4 * (1 * t4 - 1 * q111 - 1 * q91) +
    4 * (2 * M - 9 * a + 15 * b - 5 * t3 - 4 * t4 - 2 * t9 + 1 * q99 + 1 * q95 + 1 * q91) +
    2 * (1 * t5 - 1 * q100 - 1 * q112) +
    2 * (2 * M - 9 * a + 15 * b - 2 * t4 - 3 * t9 - 5 * t3 - 1 * t5 + 1 * q99 + 1 * q112 + 1 * q96) +
    2 * (1 * t9 - 1 * q99 - 1 * q100) +
    6 * (1 * t9 - 1 * q96 - 1 * q95) +
    4 * (1 * t5 - 1 * q109 - 1 * q94) +
    4 * (1 * t4 - 1 * q99 - 1 * q107) +
    4 * (1 * a - 4 * b + 2 * t5 + 1 * t9 + 1 * t4 - 1 * q98) +
    4 * (2 * M - 9 * a + 15 * b - 4 * t3 - 4 * t4 - 1 * t9 - 2 * t5 + 1 * q109 + 1 * q111 + 1 * q107) +
    37 * (1 * a - 4 * b + 2 * t3) +
    2 * (2 * M - 9 * a + 15 * b - 4 * t3 - 3 * t9 - 4 * t4 + 2 * q96 + 1 * q95) +
    2 * (1 * a - 4 * b + 4 * t5) =
      32 * M - 84 * a := by omega
  rw [eqn] at s15
  omega
#print axioms upper29

theorem upper31 (M a b q100 q101 q102 q103 q105 q111 q112 q113 q117 q119 q97 t12 t3 t4 t5 t6 : Int)
    (h0 : 0 ≤ 1 * t4 - 1 * q97 - 1 * q111)
    (h1 : 0 ≤ 1 * t12 - 1 * q103 - 1 * q105)
    (h2 : 0 ≤ 2 * M - 9 * a + 15 * b - 5 * t3 - 3 * t12 - 3 * t4 + 1 * q97 + 1 * q101 + 1 * q105)
    (h3 : 0 ≤ 1 * t5 - 1 * q113 - 1 * q100)
    (h4 : 0 ≤ 1 * t5 - 1 * q112 - 1 * q117)
    (h5 : 0 ≤ 1 * t5 - 1 * q102 - 1 * q117)
    (h6 : 0 ≤ 2 * M - 9 * a + 15 * b - 5 * t3 - 2 * t4 - 1 * t5 - 1 * t6 - 2 * t12 + 1 * q113 + 1 * q105 + 1 * q119)
    (h7 : 0 ≤ 1 * t12 - 1 * q101 - 1 * q119)
    (h8 : 0 ≤ 2 * M - 9 * a + 15 * b - 5 * t3 - 4 * t4 - 2 * t5 + 1 * q117 + 1 * q97 + 1 * q102)
    (h9 : 0 ≤ 1 * a - 4 * b + 4 * t12)
    (h10 : 0 ≤ 1 * a - 4 * b + 2 * t5 + 2 * t6)
    (h11 : 0 ≤ 1 * a - 4 * b + 3 * t4)
    (h12 : 0 ≤ 2 * M - 9 * a + 15 * b - 4 * t3 - 4 * t4 - 1 * t6 - 2 * t12 + 1 * q105 + 1 * q111 + 1 * q103)
    (h13 : 0 ≤ 2 * M - 9 * a + 15 * b - 1 * t5 - 1 * t12 - 4 * t3 - 5 * t4 + 1 * q117 + 1 * q103 + 1 * q97)
    (h14 : 0 ≤ 2 * M - 9 * a + 15 * b - 5 * t3 - 1 * t12 - 4 * t5 - 1 * t4 + 1 * q102 + 1 * q112 + 1 * q100)
    (h15 : 0 ≤ 1 * a - 4 * b + 2 * t3)
    : 21 * a ≤ 8 * M := by
  have s0 := Int.mul_nonneg (by decide : (0 : Int) ≤ 10) h0
  have s1 := Int.add_nonneg s0 (Int.mul_nonneg (by decide : (0 : Int) ≤ 14) h1)
  have s2 := Int.add_nonneg s1 (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) h2)
  have s3 := Int.add_nonneg s2 (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) h3)
  have s4 := Int.add_nonneg s3 (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) h4)
  have s5 := Int.add_nonneg s4 (Int.mul_nonneg (by decide : (0 : Int) ≤ 6) h5)
  have s6 := Int.add_nonneg s5 (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) h6)
  have s7 := Int.add_nonneg s6 (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) h7)
  have s8 := Int.add_nonneg s7 (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) h8)
  have s9 := Int.add_nonneg s8 (Int.mul_nonneg (by decide : (0 : Int) ≤ 5) h9)
  have s10 := Int.add_nonneg s9 (Int.mul_nonneg (by decide : (0 : Int) ≤ 6) h10)
  have s11 := Int.add_nonneg s10 (Int.mul_nonneg (by decide : (0 : Int) ≤ 26) h11)
  have s12 := Int.add_nonneg s11 (Int.mul_nonneg (by decide : (0 : Int) ≤ 10) h12)
  have s13 := Int.add_nonneg s12 (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) h13)
  have s14 := Int.add_nonneg s13 (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) h14)
  have s15 := Int.add_nonneg s14 (Int.mul_nonneg (by decide : (0 : Int) ≤ 53) h15)
  have eqn :
    10 * (1 * t4 - 1 * q97 - 1 * q111) +
    14 * (1 * t12 - 1 * q103 - 1 * q105) +
    2 * (2 * M - 9 * a + 15 * b - 5 * t3 - 3 * t12 - 3 * t4 + 1 * q97 + 1 * q101 + 1 * q105) +
    2 * (1 * t5 - 1 * q113 - 1 * q100) +
    2 * (1 * t5 - 1 * q112 - 1 * q117) +
    6 * (1 * t5 - 1 * q102 - 1 * q117) +
    2 * (2 * M - 9 * a + 15 * b - 5 * t3 - 2 * t4 - 1 * t5 - 1 * t6 - 2 * t12 + 1 * q113 + 1 * q105 + 1 * q119) +
    2 * (1 * t12 - 1 * q101 - 1 * q119) +
    4 * (2 * M - 9 * a + 15 * b - 5 * t3 - 4 * t4 - 2 * t5 + 1 * q117 + 1 * q97 + 1 * q102) +
    5 * (1 * a - 4 * b + 4 * t12) +
    6 * (1 * a - 4 * b + 2 * t5 + 2 * t6) +
    26 * (1 * a - 4 * b + 3 * t4) +
    10 * (2 * M - 9 * a + 15 * b - 4 * t3 - 4 * t4 - 1 * t6 - 2 * t12 + 1 * q105 + 1 * q111 + 1 * q103) +
    4 * (2 * M - 9 * a + 15 * b - 1 * t5 - 1 * t12 - 4 * t3 - 5 * t4 + 1 * q117 + 1 * q103 + 1 * q97) +
    2 * (2 * M - 9 * a + 15 * b - 5 * t3 - 1 * t12 - 4 * t5 - 1 * t4 + 1 * q102 + 1 * q112 + 1 * q100) +
    53 * (1 * a - 4 * b + 2 * t3) =
      48 * M - 126 * a := by omega
  rw [eqn] at s15
  omega
#print axioms upper31

theorem upper37 (M a b q115 q118 q120 q121 q125 q134 q137 q146 q182 t11 t3 t4 t5 t6 t8 : Int)
    (h0 : 0 ≤ 2 * M - 9 * a + 15 * b - 5 * t3 - 4 * t4 - 2 * t5 + 1 * q115 + 1 * q121 + 1 * q120)
    (h1 : 0 ≤ 2 * M - 9 * a + 15 * b - 6 * t3 - 2 * t6 - 1 * t5 - 2 * t11 + 2 * q118 + 1 * q134)
    (h2 : 0 ≤ 1 * t4 - 1 * q115 - 1 * q182)
    (h3 : 0 ≤ 1 * t5 - 1 * q120 - 1 * q121)
    (h4 : 0 ≤ 2 * M - 9 * a + 15 * b - 6 * t3 - 5 * t8 + 1 * q146 + 2 * q125)
    (h5 : 0 ≤ 2 * t8 - 1 * q146 - 2 * q125)
    (h6 : 0 ≤ 1 * a - 4 * b + 1 * t8 + 2 * t4)
    (h7 : 0 ≤ 1 * a - 4 * b + 2 * t3)
    (h8 : 0 ≤ 1 * a - 4 * b + 2 * t6 + 1 * t4 + 1 * t8 - 1 * q137)
    (h9 : 0 ≤ 1 * a - 4 * b + 3 * t5 + 1 * t8)
    (h10 : 0 ≤ 2 * t11 - 2 * q118 - 1 * q134)
    (nnq182 : 0 ≤ q182)
    (nnq137 : 0 ≤ q137)
    : 21 * a ≤ 8 * M := by
  have s0 := Int.mul_nonneg (by decide : (0 : Int) ≤ 18) h0
  have s1 := Int.add_nonneg s0 (Int.mul_nonneg (by decide : (0 : Int) ≤ 18) h1)
  have s2 := Int.add_nonneg s1 (Int.mul_nonneg (by decide : (0 : Int) ≤ 18) h2)
  have s3 := Int.add_nonneg s2 (Int.mul_nonneg (by decide : (0 : Int) ≤ 18) h3)
  have s4 := Int.add_nonneg s3 (Int.mul_nonneg (by decide : (0 : Int) ≤ 16) h4)
  have s5 := Int.add_nonneg s4 (Int.mul_nonneg (by decide : (0 : Int) ≤ 16) h5)
  have s6 := Int.add_nonneg s5 (Int.mul_nonneg (by decide : (0 : Int) ≤ 18) h6)
  have s7 := Int.add_nonneg s6 (Int.mul_nonneg (by decide : (0 : Int) ≤ 147) h7)
  have s8 := Int.add_nonneg s7 (Int.mul_nonneg (by decide : (0 : Int) ≤ 18) h8)
  have s9 := Int.add_nonneg s8 (Int.mul_nonneg (by decide : (0 : Int) ≤ 12) h9)
  have s10 := Int.add_nonneg s9 (Int.mul_nonneg (by decide : (0 : Int) ≤ 18) h10)
  have eqn :
    18 * (2 * M - 9 * a + 15 * b - 5 * t3 - 4 * t4 - 2 * t5 + 1 * q115 + 1 * q121 + 1 * q120) +
    18 * (2 * M - 9 * a + 15 * b - 6 * t3 - 2 * t6 - 1 * t5 - 2 * t11 + 2 * q118 + 1 * q134) +
    18 * (1 * t4 - 1 * q115 - 1 * q182) +
    18 * (1 * t5 - 1 * q120 - 1 * q121) +
    16 * (2 * M - 9 * a + 15 * b - 6 * t3 - 5 * t8 + 1 * q146 + 2 * q125) +
    16 * (2 * t8 - 1 * q146 - 2 * q125) +
    18 * (1 * a - 4 * b + 1 * t8 + 2 * t4) +
    147 * (1 * a - 4 * b + 2 * t3) +
    18 * (1 * a - 4 * b + 2 * t6 + 1 * t4 + 1 * t8 - 1 * q137) +
    12 * (1 * a - 4 * b + 3 * t5 + 1 * t8) +
    18 * (2 * t11 - 2 * q118 - 1 * q134) =
      104 * M - 273 * a - 18 * q182 - 18 * q137 := by omega
  rw [eqn] at s10
  omega
#print axioms upper37

theorem upper41 (M a b q127 q132 q134 q138 q142 q147 q155 q159 t12 t13 t3 t4 t5 t6 : Int)
    (h0 : 0 ≤ 1 * a - 4 * b + 4 * t5)
    (h1 : 0 ≤ 1 * a - 4 * b + 1 * t6 + 2 * t4)
    (h2 : 0 ≤ 2 * M - 9 * a + 15 * b - 4 * t3 - 4 * t4 - 1 * t6 - 1 * t5 - 1 * t12 + 1 * q127 + 1 * q134 + 1 * q159)
    (h3 : 0 ≤ 1 * t5 - 1 * q132 - 1 * q134)
    (h4 : 0 ≤ 2 * M - 9 * a + 15 * b - 5 * t3 - 2 * t4 - 1 * t6 - 1 * t13 - 2 * t5 + 1 * q142 + 1 * q132 + 1 * q155)
    (h5 : 0 ≤ 1 * t5 - 1 * q155 - 1 * q147)
    (h6 : 0 ≤ 1 * t4 - 1 * q159 - 1 * q127)
    (h7 : 0 ≤ 2 * M - 9 * a + 15 * b - 2 * t6 - 4 * t3 - 2 * t4 - 1 * t12 - 2 * t5 + 1 * q138 + 1 * q132 + 1 * q147)
    (h8 : 0 ≤ 1 * a - 4 * b + 2 * t12 + 2 * t13)
    (h9 : 0 ≤ 1 * a - 4 * b + 2 * t3)
    (h10 : 0 ≤ 1 * t5 - 1 * q138 - 1 * q142)
    (h11 : 0 ≤ 2 * t5 - 1 * q142 - 1 * q132 - 1 * q155)
    : 21 * a ≤ 8 * M := by
  have s0 := Int.mul_nonneg (by decide : (0 : Int) ≤ 1) h0
  have s1 := Int.add_nonneg s0 (Int.mul_nonneg (by decide : (0 : Int) ≤ 14) h1)
  have s2 := Int.add_nonneg s1 (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) h2)
  have s3 := Int.add_nonneg s2 (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) h3)
  have s4 := Int.add_nonneg s3 (Int.mul_nonneg (by decide : (0 : Int) ≤ 6) h4)
  have s5 := Int.add_nonneg s4 (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) h5)
  have s6 := Int.add_nonneg s5 (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) h6)
  have s7 := Int.add_nonneg s6 (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) h7)
  have s8 := Int.add_nonneg s7 (Int.mul_nonneg (by decide : (0 : Int) ≤ 3) h8)
  have s9 := Int.add_nonneg s8 (Int.mul_nonneg (by decide : (0 : Int) ≤ 27) h9)
  have s10 := Int.add_nonneg s9 (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) h10)
  have s11 := Int.add_nonneg s10 (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) h11)
  have eqn :
    1 * (1 * a - 4 * b + 4 * t5) +
    14 * (1 * a - 4 * b + 1 * t6 + 2 * t4) +
    4 * (2 * M - 9 * a + 15 * b - 4 * t3 - 4 * t4 - 1 * t6 - 1 * t5 - 1 * t12 + 1 * q127 + 1 * q134 + 1 * q159) +
    4 * (1 * t5 - 1 * q132 - 1 * q134) +
    6 * (2 * M - 9 * a + 15 * b - 5 * t3 - 2 * t4 - 1 * t6 - 1 * t13 - 2 * t5 + 1 * q142 + 1 * q132 + 1 * q155) +
    2 * (1 * t5 - 1 * q155 - 1 * q147) +
    4 * (1 * t4 - 1 * q159 - 1 * q127) +
    2 * (2 * M - 9 * a + 15 * b - 2 * t6 - 4 * t3 - 2 * t4 - 1 * t12 - 2 * t5 + 1 * q138 + 1 * q132 + 1 * q147) +
    3 * (1 * a - 4 * b + 2 * t12 + 2 * t13) +
    27 * (1 * a - 4 * b + 2 * t3) +
    2 * (1 * t5 - 1 * q138 - 1 * q142) +
    4 * (2 * t5 - 1 * q142 - 1 * q132 - 1 * q155) =
      -63 * a + 24 * M := by omega
  rw [eqn] at s11
  omega
#print axioms upper41

theorem upper43 (M a b q133 q138 q140 q144 q146 q153 q154 q159 q161 q162 q163 q167 t10 t3 t4 t5 t6 t7 t9 : Int)
    (h0 : 0 ≤ 1 * t10 - 1 * q163 - 1 * q159)
    (h1 : 0 ≤ 2 * M - 9 * a + 15 * b - 3 * t5 - 5 * t3 - 1 * t10 - 2 * t7 + 2 * q144 + 1 * q154)
    (h2 : 0 ≤ 1 * a - 4 * b + 1 * t6 + 2 * t4)
    (h3 : 0 ≤ 1 * t9 - 1 * q138 - 1 * q162)
    (h4 : 0 ≤ 1 * a - 4 * b + 2 * t9 + 2 * t10)
    (h5 : 0 ≤ 2 * M - 9 * a + 15 * b - 1 * t9 - 5 * t3 - 3 * t4 - 2 * t5 + 1 * q138 + 1 * q140 + 1 * q133)
    (h6 : 0 ≤ 2 * M - 9 * a + 15 * b - 5 * t3 - 3 * t5 - 1 * t10 - 2 * t7 + 1 * q161 + 2 * q144)
    (h7 : 0 ≤ 1 * b - 1 * t4 - 2 * t3 + 1 * q162)
    (h8 : 0 ≤ 1 * a - 4 * b + 1 * t4 + 2 * t7 + 1 * t10)
    (h9 : 0 ≤ 1 * a - 4 * b + 2 * t3)
    (h10 : 0 ≤ 1 * t4 - 1 * q133 - 1 * q153)
    (h11 : 0 ≤ 2 * M - 9 * a + 15 * b - 1 * t9 - 4 * t3 - 4 * t4 - 1 * t6 - 1 * t10 + 1 * q162 + 1 * q159 + 1 * q133)
    (h12 : 0 ≤ 1 * t7 - 1 * q154 - 1 * q161)
    (h13 : 0 ≤ 2 * M - 9 * a + 15 * b - 4 * t3 - 4 * t4 - 2 * t6 - 1 * t9 + 1 * q133 + 1 * q167 + 1 * q138)
    (h14 : 0 ≤ 1 * t4 - 1 * q167 - 1 * q133)
    (h15 : 0 ≤ 1 * t5 - 2 * q140)
    (h16 : 0 ≤ 2 * M - 9 * a + 15 * b - 4 * t6 - 2 * t4 - 3 * t3 - 1 * t10 - 1 * t9 + 1 * q146 + 1 * q167 + 1 * q163)
    (h17 : 0 ≤ 1 * t9 - 1 * q146 - 1 * q138)
    (h18 : 0 ≤ 2 * M - 9 * a + 15 * b - 4 * t3 - 3 * t9 - 1 * t6 - 3 * t4 + 1 * q138 + 1 * q162 + 1 * q153)
    (h19 : 0 ≤ 1 * t7 - 2 * q144)
    (h20 : 0 ≤ 1 * a - 4 * b + 2 * t9 + 2 * t5)
    : 739 * a ≤ 282 * M := by
  have s0 := Int.mul_nonneg (by decide : (0 : Int) ≤ 238) h0
  have s1 := Int.add_nonneg s0 (Int.mul_nonneg (by decide : (0 : Int) ≤ 60) h1)
  have s2 := Int.add_nonneg s1 (Int.mul_nonneg (by decide : (0 : Int) ≤ 1828) h2)
  have s3 := Int.add_nonneg s2 (Int.mul_nonneg (by decide : (0 : Int) ≤ 717) h3)
  have s4 := Int.add_nonneg s3 (Int.mul_nonneg (by decide : (0 : Int) ≤ 164) h4)
  have s5 := Int.add_nonneg s4 (Int.mul_nonneg (by decide : (0 : Int) ≤ 424) h5)
  have s6 := Int.add_nonneg s5 (Int.mul_nonneg (by decide : (0 : Int) ≤ 60) h6)
  have s7 := Int.add_nonneg s6 (Int.mul_nonneg (by decide : (0 : Int) ≤ 55) h7)
  have s8 := Int.add_nonneg s7 (Int.mul_nonneg (by decide : (0 : Int) ≤ 30) h8)
  have s9 := Int.add_nonneg s8 (Int.mul_nonneg (by decide : (0 : Int) ≤ 3310) h9)
  have s10 := Int.add_nonneg s9 (Int.mul_nonneg (by decide : (0 : Int) ≤ 424) h10)
  have s11 := Int.add_nonneg s10 (Int.mul_nonneg (by decide : (0 : Int) ≤ 238) h11)
  have s12 := Int.add_nonneg s11 (Int.mul_nonneg (by decide : (0 : Int) ≤ 60) h12)
  have s13 := Int.add_nonneg s12 (Int.mul_nonneg (by decide : (0 : Int) ≤ 107) h13)
  have s14 := Int.add_nonneg s13 (Int.mul_nonneg (by decide : (0 : Int) ≤ 345) h14)
  have s15 := Int.add_nonneg s14 (Int.mul_nonneg (by decide : (0 : Int) ≤ 212) h15)
  have s16 := Int.add_nonneg s15 (Int.mul_nonneg (by decide : (0 : Int) ≤ 238) h16)
  have s17 := Int.add_nonneg s16 (Int.mul_nonneg (by decide : (0 : Int) ≤ 238) h17)
  have s18 := Int.add_nonneg s17 (Int.mul_nonneg (by decide : (0 : Int) ≤ 424) h18)
  have s19 := Int.add_nonneg s18 (Int.mul_nonneg (by decide : (0 : Int) ≤ 120) h19)
  have s20 := Int.add_nonneg s19 (Int.mul_nonneg (by decide : (0 : Int) ≤ 498) h20)
  have eqn :
    238 * (1 * t10 - 1 * q163 - 1 * q159) +
    60 * (2 * M - 9 * a + 15 * b - 3 * t5 - 5 * t3 - 1 * t10 - 2 * t7 + 2 * q144 + 1 * q154) +
    1828 * (1 * a - 4 * b + 1 * t6 + 2 * t4) +
    717 * (1 * t9 - 1 * q138 - 1 * q162) +
    164 * (1 * a - 4 * b + 2 * t9 + 2 * t10) +
    424 * (2 * M - 9 * a + 15 * b - 1 * t9 - 5 * t3 - 3 * t4 - 2 * t5 + 1 * q138 + 1 * q140 + 1 * q133) +
    60 * (2 * M - 9 * a + 15 * b - 5 * t3 - 3 * t5 - 1 * t10 - 2 * t7 + 1 * q161 + 2 * q144) +
    55 * (1 * b - 1 * t4 - 2 * t3 + 1 * q162) +
    30 * (1 * a - 4 * b + 1 * t4 + 2 * t7 + 1 * t10) +
    3310 * (1 * a - 4 * b + 2 * t3) +
    424 * (1 * t4 - 1 * q133 - 1 * q153) +
    238 * (2 * M - 9 * a + 15 * b - 1 * t9 - 4 * t3 - 4 * t4 - 1 * t6 - 1 * t10 + 1 * q162 + 1 * q159 + 1 * q133) +
    60 * (1 * t7 - 1 * q154 - 1 * q161) +
    107 * (2 * M - 9 * a + 15 * b - 4 * t3 - 4 * t4 - 2 * t6 - 1 * t9 + 1 * q133 + 1 * q167 + 1 * q138) +
    345 * (1 * t4 - 1 * q167 - 1 * q133) +
    212 * (1 * t5 - 2 * q140) +
    238 * (2 * M - 9 * a + 15 * b - 4 * t6 - 2 * t4 - 3 * t3 - 1 * t10 - 1 * t9 + 1 * q146 + 1 * q167 + 1 * q163) +
    238 * (1 * t9 - 1 * q146 - 1 * q138) +
    424 * (2 * M - 9 * a + 15 * b - 4 * t3 - 3 * t9 - 1 * t6 - 3 * t4 + 1 * q138 + 1 * q162 + 1 * q153) +
    120 * (1 * t7 - 2 * q144) +
    498 * (1 * a - 4 * b + 2 * t9 + 2 * t5) =
      3102 * M - 8129 * a := by omega
  rw [eqn] at s20
  omega
#print axioms upper43

theorem upper47 (M a b q148 q150 q173 q177 t11 t3 t4 t6 t7 : Int)
    (h0 : 0 ≤ 1 * t7 - 1 * q177 - 1 * q148)
    (h1 : 0 ≤ 1 * t7 - 1 * q173 - 1 * q150)
    (h2 : 0 ≤ 2 * M - 9 * a + 15 * b - 3 * t7 - 4 * t4 - 4 * t3 + 2 * q150 + 1 * q177)
    (h3 : 0 ≤ 1 * a - 4 * b + 1 * t6 + 2 * t4)
    (h4 : 0 ≤ 2 * M - 9 * a + 15 * b - 5 * t3 - 3 * t7 - 2 * t6 - 1 * t11 + 1 * q148 + 2 * q173)
    (h5 : 0 ≤ 1 * a - 4 * b + 1 * t11 + 3 * t7)
    (h6 : 0 ≤ 1 * a - 4 * b + 2 * t3)
    : 21 * a ≤ 8 * M := by
  have s0 := Int.mul_nonneg (by decide : (0 : Int) ≤ 2) h0
  have s1 := Int.add_nonneg s0 (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) h1)
  have s2 := Int.add_nonneg s1 (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) h2)
  have s3 := Int.add_nonneg s2 (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) h3)
  have s4 := Int.add_nonneg s3 (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) h4)
  have s5 := Int.add_nonneg s4 (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) h5)
  have s6 := Int.add_nonneg s5 (Int.mul_nonneg (by decide : (0 : Int) ≤ 9) h6)
  have eqn :
    2 * (1 * t7 - 1 * q177 - 1 * q148) +
    4 * (1 * t7 - 1 * q173 - 1 * q150) +
    2 * (2 * M - 9 * a + 15 * b - 3 * t7 - 4 * t4 - 4 * t3 + 2 * q150 + 1 * q177) +
    4 * (1 * a - 4 * b + 1 * t6 + 2 * t4) +
    2 * (2 * M - 9 * a + 15 * b - 5 * t3 - 3 * t7 - 2 * t6 - 1 * t11 + 1 * q148 + 2 * q173) +
    2 * (1 * a - 4 * b + 1 * t11 + 3 * t7) +
    9 * (1 * a - 4 * b + 2 * t3) =
      8 * M - 21 * a := by omega
  rw [eqn] at s6
  omega
#print axioms upper47

theorem upper53 (M a b q166 q168 q173 q175 q178 q179 q182 q184 q195 q198 q199 q201 q208 t11 t12 t3 t4 t5 t6 t7 t8 : Int)
    (h0 : 0 ≤ 2 * M - 9 * a + 15 * b - 4 * t3 - 2 * t6 - 1 * t12 - 3 * t4 - 1 * t8 + 1 * q199 + 1 * q173 + 1 * q168)
    (h1 : 0 ≤ 1 * a - 4 * b + 2 * t3)
    (h2 : 0 ≤ 2 * M - 9 * a + 15 * b - 4 * t3 - 3 * t7 - 1 * t4 - 1 * t8 - 2 * t12 + 1 * q195 + 1 * q175 + 1 * q201)
    (h3 : 0 ≤ 1 * a - 4 * b + 1 * t7 + 2 * t5 + 1 * t11)
    (h4 : 0 ≤ 2 * M - 9 * a + 15 * b - 4 * t4 - 1 * t5 - 2 * t6 - 3 * t3 - 1 * t8 + 2 * q173 + 1 * q198)
    (h5 : 0 ≤ 2 * M - 9 * a + 15 * b - 1 * t7 - 2 * t11 - 4 * t3 - 1 * t6 - 1 * t4 - 2 * t12 + 1 * q195 + 1 * q182 + 1 * q178)
    (h6 : 0 ≤ 1 * t7 - 1 * q201 - 1 * q166)
    (h7 : 0 ≤ 2 * M - 9 * a + 15 * b - 5 * t3 - 2 * t12 - 2 * t8 - 2 * t7 + 1 * q166 + 1 * q179 + 1 * q195)
    (h8 : 0 ≤ 1 * t8 - 1 * q179 - 1 * q198)
    (h9 : 0 ≤ 2 * M - 9 * a + 15 * b - 5 * t3 - 1 * t12 - 2 * t4 - 1 * t7 - 1 * t6 + 1 * q195 + 1 * q168)
    (h10 : 0 ≤ 1 * t12 - 1 * q175 - 1 * q199)
    (h11 : 0 ≤ 1 * t6 - 1 * q168 - 1 * q173)
    (h12 : 0 ≤ 1 * a - 4 * b + 2 * t6 + 2 * t7)
    (h13 : 0 ≤ 2 * M - 9 * a + 15 * b - 5 * t3 - 1 * t8 - 1 * t11 - 1 * t7 - 1 * t5 - 2 * t12 + 1 * q195 + 1 * q208 + 1 * q184)
    (h14 : 0 ≤ 1 * b - 1 * t4 - 2 * t3 + 1 * q173)
    (h15 : 0 ≤ 1 * a - 4 * b + 1 * t8 + 2 * t4)
    (h16 : 0 ≤ 1 * t12 - 1 * q184 - 1 * q182)
    (h17 : 0 ≤ 1 * a - 4 * b + 4 * t12)
    (h18 : 0 ≤ 1 * t12 - 1 * q178 - 1 * q184)
    (h19 : 0 ≤ 1 * t12 - 1 * q179 - 1 * q195)
    (h20 : 0 ≤ 1 * t8 - 1 * q166 - 1 * q208)
    (h21 : 0 ≤ 2 * M - 9 * a + 15 * b - 1 * t4 - 5 * t3 - 2 * t8 - 2 * t12 - 1 * t6 + 1 * q168 + 2 * q179)
    (h22 : 0 ≤ 1 * a - 4 * b + 2 * t7 + 2 * t11)
    : 15059 * a ≤ 5756 * M := by
  have s0 := Int.mul_nonneg (by decide : (0 : Int) ≤ 128) h0
  have s1 := Int.add_nonneg s0 (Int.mul_nonneg (by decide : (0 : Int) ≤ 6631) h1)
  have s2 := Int.add_nonneg s1 (Int.mul_nonneg (by decide : (0 : Int) ≤ 128) h2)
  have s3 := Int.add_nonneg s2 (Int.mul_nonneg (by decide : (0 : Int) ≤ 400) h3)
  have s4 := Int.add_nonneg s3 (Int.mul_nonneg (by decide : (0 : Int) ≤ 584) h4)
  have s5 := Int.add_nonneg s4 (Int.mul_nonneg (by decide : (0 : Int) ≤ 108) h5)
  have s6 := Int.add_nonneg s5 (Int.mul_nonneg (by decide : (0 : Int) ≤ 128) h6)
  have s7 := Int.add_nonneg s6 (Int.mul_nonneg (by decide : (0 : Int) ≤ 344) h7)
  have s8 := Int.add_nonneg s7 (Int.mul_nonneg (by decide : (0 : Int) ≤ 584) h8)
  have s9 := Int.add_nonneg s8 (Int.mul_nonneg (by decide : (0 : Int) ≤ 568) h9)
  have s10 := Int.add_nonneg s9 (Int.mul_nonneg (by decide : (0 : Int) ≤ 128) h10)
  have s11 := Int.add_nonneg s10 (Int.mul_nonneg (by decide : (0 : Int) ≤ 1498) h11)
  have s12 := Int.add_nonneg s11 (Int.mul_nonneg (by decide : (0 : Int) ≤ 702) h12)
  have s13 := Int.add_nonneg s12 (Int.mul_nonneg (by decide : (0 : Int) ≤ 216) h13)
  have s14 := Int.add_nonneg s13 (Int.mul_nonneg (by decide : (0 : Int) ≤ 202) h14)
  have s15 := Int.add_nonneg s14 (Int.mul_nonneg (by decide : (0 : Int) ≤ 2548) h15)
  have s16 := Int.add_nonneg s15 (Int.mul_nonneg (by decide : (0 : Int) ≤ 108) h16)
  have s17 := Int.add_nonneg s16 (Int.mul_nonneg (by decide : (0 : Int) ≤ 546) h17)
  have s18 := Int.add_nonneg s17 (Int.mul_nonneg (by decide : (0 : Int) ≤ 108) h18)
  have s19 := Int.add_nonneg s18 (Int.mul_nonneg (by decide : (0 : Int) ≤ 1364) h19)
  have s20 := Int.add_nonneg s19 (Int.mul_nonneg (by decide : (0 : Int) ≤ 216) h20)
  have s21 := Int.add_nonneg s20 (Int.mul_nonneg (by decide : (0 : Int) ≤ 802) h21)
  have s22 := Int.add_nonneg s21 (Int.mul_nonneg (by decide : (0 : Int) ≤ 16) h22)
  have eqn :
    128 * (2 * M - 9 * a + 15 * b - 4 * t3 - 2 * t6 - 1 * t12 - 3 * t4 - 1 * t8 + 1 * q199 + 1 * q173 + 1 * q168) +
    6631 * (1 * a - 4 * b + 2 * t3) +
    128 * (2 * M - 9 * a + 15 * b - 4 * t3 - 3 * t7 - 1 * t4 - 1 * t8 - 2 * t12 + 1 * q195 + 1 * q175 + 1 * q201) +
    400 * (1 * a - 4 * b + 1 * t7 + 2 * t5 + 1 * t11) +
    584 * (2 * M - 9 * a + 15 * b - 4 * t4 - 1 * t5 - 2 * t6 - 3 * t3 - 1 * t8 + 2 * q173 + 1 * q198) +
    108 * (2 * M - 9 * a + 15 * b - 1 * t7 - 2 * t11 - 4 * t3 - 1 * t6 - 1 * t4 - 2 * t12 + 1 * q195 + 1 * q182 + 1 * q178) +
    128 * (1 * t7 - 1 * q201 - 1 * q166) +
    344 * (2 * M - 9 * a + 15 * b - 5 * t3 - 2 * t12 - 2 * t8 - 2 * t7 + 1 * q166 + 1 * q179 + 1 * q195) +
    584 * (1 * t8 - 1 * q179 - 1 * q198) +
    568 * (2 * M - 9 * a + 15 * b - 5 * t3 - 1 * t12 - 2 * t4 - 1 * t7 - 1 * t6 + 1 * q195 + 1 * q168) +
    128 * (1 * t12 - 1 * q175 - 1 * q199) +
    1498 * (1 * t6 - 1 * q168 - 1 * q173) +
    702 * (1 * a - 4 * b + 2 * t6 + 2 * t7) +
    216 * (2 * M - 9 * a + 15 * b - 5 * t3 - 1 * t8 - 1 * t11 - 1 * t7 - 1 * t5 - 2 * t12 + 1 * q195 + 1 * q208 + 1 * q184) +
    202 * (1 * b - 1 * t4 - 2 * t3 + 1 * q173) +
    2548 * (1 * a - 4 * b + 1 * t8 + 2 * t4) +
    108 * (1 * t12 - 1 * q184 - 1 * q182) +
    546 * (1 * a - 4 * b + 4 * t12) +
    108 * (1 * t12 - 1 * q178 - 1 * q184) +
    1364 * (1 * t12 - 1 * q179 - 1 * q195) +
    216 * (1 * t8 - 1 * q166 - 1 * q208) +
    802 * (2 * M - 9 * a + 15 * b - 1 * t4 - 5 * t3 - 2 * t8 - 2 * t12 - 1 * t6 + 1 * q168 + 2 * q179) +
    16 * (1 * a - 4 * b + 2 * t7 + 2 * t11) =
      5756 * M - 15059 * a := by omega
  rw [eqn] at s22
  omega
#print axioms upper53

theorem upper59 (M a b q181 q186 q192 q194 q195 q199 q205 q209 q217 q219 q222 q231 t19 t25 t3 t4 t5 t6 t7 t8 t9 : Int)
    (h0 : 0 ≤ 1 * t4 - 1 * q231 - 1 * q181)
    (h1 : 0 ≤ 1 * t9 - 1 * q186 - 1 * q222)
    (h2 : 0 ≤ 1 * b - 1 * t4 - 2 * t3 + 1 * q222)
    (h3 : 0 ≤ 1 * t7 - 1 * q205 - 1 * q194)
    (h4 : 0 ≤ 1 * a - 4 * b + 2 * t3)
    (h5 : 0 ≤ 2 * M - 9 * a + 15 * b - 2 * t25 - 2 * t4 - 5 * t3 - 1 * t9 - 1 * t7 + 1 * q217 + 1 * q199 + 1 * q181)
    (h6 : 0 ≤ 1 * a - 4 * b + 1 * t9 + 2 * t7 + 1 * t25)
    (h7 : 0 ≤ 1 * a - 4 * b + 2 * t19 + 2 * t25)
    (h8 : 0 ≤ 2 * M - 9 * a + 15 * b - 4 * t4 - 1 * t5 - 4 * t3 - 1 * t9 - 1 * t7 + 1 * q222 + 1 * q192 + 1 * q181)
    (h9 : 0 ≤ 1 * a - 4 * b + 4 * t25)
    (h10 : 0 ≤ 1 * t9 - 1 * q199 - 1 * q195)
    (h11 : 0 ≤ 1 * a - 4 * b + 1 * t8 + 2 * t4)
    (h12 : 0 ≤ 1 * t25 - 1 * q199 - 1 * q217)
    (h13 : 0 ≤ 2 * M - 9 * a + 15 * b - 5 * t3 - 1 * t7 - 2 * t9 - 2 * t25 - 1 * t19 + 2 * q199 + 1 * q205)
    (h14 : 0 ≤ 1 * t9 - 1 * q186 - 1 * q219)
    (h15 : 0 ≤ 2 * M - 9 * a + 15 * b - 4 * t3 - 1 * t6 - 1 * t9 - 1 * t7 - 2 * t4 - 1 * t25 - 1 * t8 + 1 * q217 + 1 * q231 + 1 * q186)
    (h16 : 0 ≤ 2 * M - 9 * a + 15 * b - 1 * t7 - 1 * t19 - 4 * t3 - 1 * t8 - 1 * t6 - 1 * t9 - 2 * t4 + 1 * q194 + 1 * q209 + 1 * q186)
    (h17 : 0 ≤ 1 * t7 - 1 * q217 - 1 * q192)
    (h18 : 0 ≤ 1 * t4 - 1 * q181 - 1 * q209)
    (h19 : 0 ≤ 1 * a - 4 * b + 2 * t7 + 2 * t5)
    (h20 : 0 ≤ 1 * a - 4 * b + 2 * t9 + 2 * t6)
    (h21 : 0 ≤ 1 * a - 4 * b + 2 * t6 + 2 * t7)
    (h22 : 0 ≤ 2 * M - 9 * a + 15 * b - 1 * t4 - 3 * t3 - 3 * t8 - 2 * t9 - 2 * t6 + 1 * q231 + 1 * q219 + 1 * q195)
    : 261 * a ≤ 100 * M := by
  have s0 := Int.mul_nonneg (by decide : (0 : Int) ≤ 462) h0
  have s1 := Int.add_nonneg s0 (Int.mul_nonneg (by decide : (0 : Int) ≤ 258) h1)
  have s2 := Int.add_nonneg s1 (Int.mul_nonneg (by decide : (0 : Int) ≤ 180) h2)
  have s3 := Int.add_nonneg s2 (Int.mul_nonneg (by decide : (0 : Int) ≤ 192) h3)
  have s4 := Int.add_nonneg s3 (Int.mul_nonneg (by decide : (0 : Int) ≤ 3465) h4)
  have s5 := Int.add_nonneg s4 (Int.mul_nonneg (by decide : (0 : Int) ≤ 576) h5)
  have s6 := Int.add_nonneg s5 (Int.mul_nonneg (by decide : (0 : Int) ≤ 446) h6)
  have s7 := Int.add_nonneg s6 (Int.mul_nonneg (by decide : (0 : Int) ≤ 192) h7)
  have s8 := Int.add_nonneg s7 (Int.mul_nonneg (by decide : (0 : Int) ≤ 78) h8)
  have s9 := Int.add_nonneg s8 (Int.mul_nonneg (by decide : (0 : Int) ≤ 52) h9)
  have s10 := Int.add_nonneg s9 (Int.mul_nonneg (by decide : (0 : Int) ≤ 198) h10)
  have s11 := Int.add_nonneg s10 (Int.mul_nonneg (by decide : (0 : Int) ≤ 1050) h11)
  have s12 := Int.add_nonneg s11 (Int.mul_nonneg (by decide : (0 : Int) ≤ 762) h12)
  have s13 := Int.add_nonneg s12 (Int.mul_nonneg (by decide : (0 : Int) ≤ 192) h13)
  have s14 := Int.add_nonneg s13 (Int.mul_nonneg (by decide : (0 : Int) ≤ 198) h14)
  have s15 := Int.add_nonneg s14 (Int.mul_nonneg (by decide : (0 : Int) ≤ 264) h15)
  have s16 := Int.add_nonneg s15 (Int.mul_nonneg (by decide : (0 : Int) ≤ 192) h16)
  have s17 := Int.add_nonneg s16 (Int.mul_nonneg (by decide : (0 : Int) ≤ 78) h17)
  have s18 := Int.add_nonneg s17 (Int.mul_nonneg (by decide : (0 : Int) ≤ 192) h18)
  have s19 := Int.add_nonneg s18 (Int.mul_nonneg (by decide : (0 : Int) ≤ 39) h19)
  have s20 := Int.add_nonneg s19 (Int.mul_nonneg (by decide : (0 : Int) ≤ 395) h20)
  have s21 := Int.add_nonneg s20 (Int.mul_nonneg (by decide : (0 : Int) ≤ 31) h21)
  have s22 := Int.add_nonneg s21 (Int.mul_nonneg (by decide : (0 : Int) ≤ 198) h22)
  have eqn :
    462 * (1 * t4 - 1 * q231 - 1 * q181) +
    258 * (1 * t9 - 1 * q186 - 1 * q222) +
    180 * (1 * b - 1 * t4 - 2 * t3 + 1 * q222) +
    192 * (1 * t7 - 1 * q205 - 1 * q194) +
    3465 * (1 * a - 4 * b + 2 * t3) +
    576 * (2 * M - 9 * a + 15 * b - 2 * t25 - 2 * t4 - 5 * t3 - 1 * t9 - 1 * t7 + 1 * q217 + 1 * q199 + 1 * q181) +
    446 * (1 * a - 4 * b + 1 * t9 + 2 * t7 + 1 * t25) +
    192 * (1 * a - 4 * b + 2 * t19 + 2 * t25) +
    78 * (2 * M - 9 * a + 15 * b - 4 * t4 - 1 * t5 - 4 * t3 - 1 * t9 - 1 * t7 + 1 * q222 + 1 * q192 + 1 * q181) +
    52 * (1 * a - 4 * b + 4 * t25) +
    198 * (1 * t9 - 1 * q199 - 1 * q195) +
    1050 * (1 * a - 4 * b + 1 * t8 + 2 * t4) +
    762 * (1 * t25 - 1 * q199 - 1 * q217) +
    192 * (2 * M - 9 * a + 15 * b - 5 * t3 - 1 * t7 - 2 * t9 - 2 * t25 - 1 * t19 + 2 * q199 + 1 * q205) +
    198 * (1 * t9 - 1 * q186 - 1 * q219) +
    264 * (2 * M - 9 * a + 15 * b - 4 * t3 - 1 * t6 - 1 * t9 - 1 * t7 - 2 * t4 - 1 * t25 - 1 * t8 + 1 * q217 + 1 * q231 + 1 * q186) +
    192 * (2 * M - 9 * a + 15 * b - 1 * t7 - 1 * t19 - 4 * t3 - 1 * t8 - 1 * t6 - 1 * t9 - 2 * t4 + 1 * q194 + 1 * q209 + 1 * q186) +
    78 * (1 * t7 - 1 * q217 - 1 * q192) +
    192 * (1 * t4 - 1 * q181 - 1 * q209) +
    39 * (1 * a - 4 * b + 2 * t7 + 2 * t5) +
    395 * (1 * a - 4 * b + 2 * t9 + 2 * t6) +
    31 * (1 * a - 4 * b + 2 * t6 + 2 * t7) +
    198 * (2 * M - 9 * a + 15 * b - 1 * t4 - 3 * t3 - 3 * t8 - 2 * t9 - 2 * t6 + 1 * q231 + 1 * q219 + 1 * q195) =
      -7830 * a + 3000 * M := by omega
  rw [eqn] at s22
  omega
#print axioms upper59

theorem upper61 (M a b q187 q190 q192 q195 q199 q200 q204 q205 q207 q218 q231 q235 q239 q278 t14 t17 t22 t3 t4 t6 t7 t8 t9 : Int)
    (h0 : 0 ≤ 1 * a - 4 * b + 1 * t8 + 2 * t4)
    (h1 : 0 ≤ 1 * a - 4 * b + 1 * t17 + 2 * t22 + 1 * t6)
    (h2 : 0 ≤ 2 * M - 9 * a + 15 * b - 4 * t3 - 2 * t9 - 5 * t4 + 1 * q187 + 2 * q199)
    (h3 : 0 ≤ 1 * t9 - 1 * q192 - 1 * q199)
    (h4 : 0 ≤ 2 * M - 9 * a + 15 * b - 5 * t3 - 1 * t6 - 4 * t7 - 1 * t4 + 2 * q204 + 1 * q235)
    (h5 : 0 ≤ 2 * M - 9 * a + 15 * b - 4 * t3 - 1 * t8 - 2 * t14 - 1 * t4 - 2 * t22 - 1 * t6 + 2 * q205 + 1 * q239)
    (h6 : 0 ≤ 2 * M - 9 * a + 15 * b - 2 * t8 - 4 * t3 - 2 * t4 - 1 * t22 - 2 * t14 + 2 * q231 + 1 * q205)
    (h7 : 0 ≤ 1 * a - 4 * b + 2 * t3)
    (h8 : 0 ≤ 1 * a - 4 * b + 1 * t14 + 2 * t7 + 1 * t9)
    (h9 : 0 ≤ 1 * a - 4 * b + 2 * t9 + 2 * t22)
    (h10 : 0 ≤ 1 * t7 - 1 * q204 - 1 * q235)
    (h11 : 0 ≤ 1 * t7 - 1 * q204 - 1 * q218)
    (h12 : 0 ≤ 2 * M - 9 * a + 15 * b - 2 * t6 - 3 * t8 - 3 * t3 - 2 * t4 - 1 * t17 + 1 * q195 + 1 * q200 + 1 * q239)
    (h13 : 0 ≤ 2 * M - 9 * a + 15 * b - 1 * t4 - 5 * t3 - 1 * t17 - 1 * t9 - 1 * t22 - 1 * t7 - 1 * t14 + 1 * q192 + 1 * q205 + 1 * q218)
    (h14 : 0 ≤ 2 * M - 9 * a + 15 * b - 1 * t4 - 4 * t3 - 2 * t17 - 1 * t8 - 2 * t7 - 1 * t6 + 1 * q239 + 1 * q218 + 1 * q190)
    (h15 : 0 ≤ 1 * t14 - 1 * q205 - 1 * q231)
    (h16 : 0 ≤ 2 * M - 9 * a + 15 * b - 3 * t9 - 4 * t3 - 3 * t4 - 1 * t8 + 1 * q199 + 1 * q207 + 1 * q192)
    (h17 : 0 ≤ 1 * t6 - 1 * q195 - 1 * q235)
    (h18 : 0 ≤ 1 * t4 - 1 * q239 - 1 * q187)
    (h19 : 0 ≤ 1 * b - 3 * t3 + 1 * q205 + 1 * q204)
    (h20 : 0 ≤ 2 * M - 9 * a + 15 * b - 2 * t9 - 3 * t3 - 2 * t6 - 2 * t8 - 2 * t4 + 1 * q278 + 1 * q239 + 1 * q192)
    (h21 : 0 ≤ 1 * t9 - 1 * q199 - 1 * q207)
    (h22 : 0 ≤ 1 * t17 - 1 * q190 - 1 * q200)
    (h23 : 0 ≤ 1 * t4 - 1 * q278 - 1 * q187)
    (h24 : 0 ≤ 1 * a - 4 * b + 2 * t17 + 1 * t7 + 1 * t22)
    : 1921 * a ≤ 734 * M := by
  have s0 := Int.mul_nonneg (by decide : (0 : Int) ≤ 677) h0
  have s1 := Int.add_nonneg s0 (Int.mul_nonneg (by decide : (0 : Int) ≤ 212) h1)
  have s2 := Int.add_nonneg s1 (Int.mul_nonneg (by decide : (0 : Int) ≤ 96) h2)
  have s3 := Int.add_nonneg s2 (Int.mul_nonneg (by decide : (0 : Int) ≤ 192) h3)
  have s4 := Int.add_nonneg s3 (Int.mul_nonneg (by decide : (0 : Int) ≤ 116) h4)
  have s5 := Int.add_nonneg s4 (Int.mul_nonneg (by decide : (0 : Int) ≤ 20) h5)
  have s6 := Int.add_nonneg s5 (Int.mul_nonneg (by decide : (0 : Int) ≤ 248) h6)
  have s7 := Int.add_nonneg s6 (Int.mul_nonneg (by decide : (0 : Int) ≤ 1657) h7)
  have s8 := Int.add_nonneg s7 (Int.mul_nonneg (by decide : (0 : Int) ≤ 202) h8)
  have s9 := Int.add_nonneg s8 (Int.mul_nonneg (by decide : (0 : Int) ≤ 10) h9)
  have s10 := Int.add_nonneg s9 (Int.mul_nonneg (by decide : (0 : Int) ≤ 85) h10)
  have s11 := Int.add_nonneg s10 (Int.mul_nonneg (by decide : (0 : Int) ≤ 193) h11)
  have s12 := Int.add_nonneg s11 (Int.mul_nonneg (by decide : (0 : Int) ≤ 31) h12)
  have s13 := Int.add_nonneg s12 (Int.mul_nonneg (by decide : (0 : Int) ≤ 162) h13)
  have s14 := Int.add_nonneg s13 (Int.mul_nonneg (by decide : (0 : Int) ≤ 31) h14)
  have s15 := Int.add_nonneg s14 (Int.mul_nonneg (by decide : (0 : Int) ≤ 496) h15)
  have s16 := Int.add_nonneg s15 (Int.mul_nonneg (by decide : (0 : Int) ≤ 23) h16)
  have s17 := Int.add_nonneg s16 (Int.mul_nonneg (by decide : (0 : Int) ≤ 31) h17)
  have s18 := Int.add_nonneg s17 (Int.mul_nonneg (by decide : (0 : Int) ≤ 89) h18)
  have s19 := Int.add_nonneg s18 (Int.mul_nonneg (by decide : (0 : Int) ≤ 46) h19)
  have s20 := Int.add_nonneg s19 (Int.mul_nonneg (by decide : (0 : Int) ≤ 7) h20)
  have s21 := Int.add_nonneg s20 (Int.mul_nonneg (by decide : (0 : Int) ≤ 23) h21)
  have s22 := Int.add_nonneg s21 (Int.mul_nonneg (by decide : (0 : Int) ≤ 31) h22)
  have s23 := Int.add_nonneg s22 (Int.mul_nonneg (by decide : (0 : Int) ≤ 7) h23)
  have s24 := Int.add_nonneg s23 (Int.mul_nonneg (by decide : (0 : Int) ≤ 6) h24)
  have eqn :
    677 * (1 * a - 4 * b + 1 * t8 + 2 * t4) +
    212 * (1 * a - 4 * b + 1 * t17 + 2 * t22 + 1 * t6) +
    96 * (2 * M - 9 * a + 15 * b - 4 * t3 - 2 * t9 - 5 * t4 + 1 * q187 + 2 * q199) +
    192 * (1 * t9 - 1 * q192 - 1 * q199) +
    116 * (2 * M - 9 * a + 15 * b - 5 * t3 - 1 * t6 - 4 * t7 - 1 * t4 + 2 * q204 + 1 * q235) +
    20 * (2 * M - 9 * a + 15 * b - 4 * t3 - 1 * t8 - 2 * t14 - 1 * t4 - 2 * t22 - 1 * t6 + 2 * q205 + 1 * q239) +
    248 * (2 * M - 9 * a + 15 * b - 2 * t8 - 4 * t3 - 2 * t4 - 1 * t22 - 2 * t14 + 2 * q231 + 1 * q205) +
    1657 * (1 * a - 4 * b + 2 * t3) +
    202 * (1 * a - 4 * b + 1 * t14 + 2 * t7 + 1 * t9) +
    10 * (1 * a - 4 * b + 2 * t9 + 2 * t22) +
    85 * (1 * t7 - 1 * q204 - 1 * q235) +
    193 * (1 * t7 - 1 * q204 - 1 * q218) +
    31 * (2 * M - 9 * a + 15 * b - 2 * t6 - 3 * t8 - 3 * t3 - 2 * t4 - 1 * t17 + 1 * q195 + 1 * q200 + 1 * q239) +
    162 * (2 * M - 9 * a + 15 * b - 1 * t4 - 5 * t3 - 1 * t17 - 1 * t9 - 1 * t22 - 1 * t7 - 1 * t14 + 1 * q192 + 1 * q205 + 1 * q218) +
    31 * (2 * M - 9 * a + 15 * b - 1 * t4 - 4 * t3 - 2 * t17 - 1 * t8 - 2 * t7 - 1 * t6 + 1 * q239 + 1 * q218 + 1 * q190) +
    496 * (1 * t14 - 1 * q205 - 1 * q231) +
    23 * (2 * M - 9 * a + 15 * b - 3 * t9 - 4 * t3 - 3 * t4 - 1 * t8 + 1 * q199 + 1 * q207 + 1 * q192) +
    31 * (1 * t6 - 1 * q195 - 1 * q235) +
    89 * (1 * t4 - 1 * q239 - 1 * q187) +
    46 * (1 * b - 3 * t3 + 1 * q205 + 1 * q204) +
    7 * (2 * M - 9 * a + 15 * b - 2 * t9 - 3 * t3 - 2 * t6 - 2 * t8 - 2 * t4 + 1 * q278 + 1 * q239 + 1 * q192) +
    23 * (1 * t9 - 1 * q199 - 1 * q207) +
    31 * (1 * t17 - 1 * q190 - 1 * q200) +
    7 * (1 * t4 - 1 * q278 - 1 * q187) +
    6 * (1 * a - 4 * b + 2 * t17 + 1 * t7 + 1 * t22) =
      -3842 * a + 1468 * M := by omega
  rw [eqn] at s24
  omega
#print axioms upper61

theorem upper67 (M a b q209 q210 q218 q220 q223 q224 q225 q227 q239 q247 q252 q254 q255 t10 t13 t14 t3 t30 t4 t5 t6 t7 t8 t9 : Int)
    (h0 : 0 ≤ 1 * t8 - 1 * q255 - 1 * q209)
    (h1 : 0 ≤ 2 * M - 9 * a + 15 * b - 3 * t9 - 4 * t3 - 4 * t4 + 1 * q210 + 2 * q252)
    (h2 : 0 ≤ 1 * a - 4 * b + 1 * t8 + 2 * t4)
    (h3 : 0 ≤ 1 * a - 4 * b + 1 * t6 + 2 * t14 + 1 * t7)
    (h4 : 0 ≤ 2 * M - 9 * a + 15 * b - 1 * t8 - 5 * t3 - 1 * t4 - 1 * t30 - 1 * t14 - 1 * t9 - 1 * t7 + 1 * q225 + 1 * q210 + 1 * q224)
    (h5 : 0 ≤ 2 * M - 9 * a + 15 * b - 4 * t3 - 1 * t5 - 1 * t4 - 2 * t8 - 1 * t10 - 2 * t14 + 1 * q225 + 1 * q255 + 1 * q223)
    (h6 : 0 ≤ 2 * M - 9 * a + 15 * b - 5 * t3 - 1 * t4 - 2 * t10 - 2 * t30 - 1 * t9 + 2 * q239 + 1 * q210)
    (h7 : 0 ≤ 2 * M - 9 * a + 15 * b - 3 * t3 - 1 * t14 - 2 * t8 - 1 * t9 - 1 * t10 - 1 * t6 - 2 * t4 + 1 * q220 + 1 * q223 + 1 * q247)
    (h8 : 0 ≤ 1 * a - 4 * b + 2 * t13 + 2 * t30)
    (h9 : 0 ≤ 1 * t14 - 1 * q223 - 1 * q225)
    (h10 : 0 ≤ 1 * t8 - 1 * q227 - 1 * q255)
    (h11 : 0 ≤ 1 * a - 4 * b + 1 * t5 + 2 * t9 + 1 * t30)
    (h12 : 0 ≤ 2 * M - 9 * a + 15 * b - 1 * t30 - 4 * t3 - 1 * t6 - 2 * t8 - 1 * t10 - 1 * t14 - 1 * t4 + 1 * q239 + 1 * q225 + 1 * q218)
    (h13 : 0 ≤ 1 * a - 4 * b + 2 * t3)
    (h14 : 0 ≤ 1 * t4 - 1 * q210 - 1 * q247)
    (h15 : 0 ≤ 1 * a - 4 * b + 2 * t9 + 2 * t10)
    (h16 : 0 ≤ 1 * t9 - 1 * q210 - 1 * q252)
    (h17 : 0 ≤ 1 * b - 1 * t4 - 2 * t3 + 1 * q252)
    (h18 : 0 ≤ 1 * t8 - 1 * q225 - 1 * q220)
    (h19 : 0 ≤ 1 * a - 4 * b + 2 * t10 + 2 * t7)
    (h20 : 0 ≤ 1 * t6 - 1 * q218 - 1 * q254)
    (h21 : 0 ≤ 2 * M - 9 * a + 15 * b - 4 * t3 - 2 * t8 - 1 * t4 - 1 * t6 - 1 * t13 - 2 * t9 + 1 * q210 + 1 * q209 + 1 * q254)
    (h22 : 0 ≤ 2 * M - 9 * a + 15 * b - 2 * t8 - 3 * t4 - 3 * t3 - 1 * t6 - 1 * t9 - 1 * t13 + 1 * q218 + 1 * q252 + 1 * q227)
    (h23 : 0 ≤ 1 * t30 - 1 * q224 - 1 * q239)
    (h24 : 0 ≤ 1 * a - 4 * b + 1 * t14 + 3 * t6)
    (nnq223 : 0 ≤ q223)
    : 33651 * a ≤ 12896 * M := by
  have s0 := Int.mul_nonneg (by decide : (0 : Int) ≤ 532) h0
  have s1 := Int.add_nonneg s0 (Int.mul_nonneg (by decide : (0 : Int) ≤ 1096) h1)
  have s2 := Int.add_nonneg s1 (Int.mul_nonneg (by decide : (0 : Int) ≤ 5622) h2)
  have s3 := Int.add_nonneg s2 (Int.mul_nonneg (by decide : (0 : Int) ≤ 1266) h3)
  have s4 := Int.add_nonneg s3 (Int.mul_nonneg (by decide : (0 : Int) ≤ 1768) h4)
  have s5 := Int.add_nonneg s4 (Int.mul_nonneg (by decide : (0 : Int) ≤ 884) h5)
  have s6 := Int.add_nonneg s5 (Int.mul_nonneg (by decide : (0 : Int) ≤ 794) h6)
  have s7 := Int.add_nonneg s6 (Int.mul_nonneg (by decide : (0 : Int) ≤ 842) h7)
  have s8 := Int.add_nonneg s7 (Int.mul_nonneg (by decide : (0 : Int) ≤ 442) h8)
  have s9 := Int.add_nonneg s8 (Int.mul_nonneg (by decide : (0 : Int) ≤ 1990) h9)
  have s10 := Int.add_nonneg s9 (Int.mul_nonneg (by decide : (0 : Int) ≤ 352) h10)
  have s11 := Int.add_nonneg s10 (Int.mul_nonneg (by decide : (0 : Int) ≤ 884) h11)
  have s12 := Int.add_nonneg s11 (Int.mul_nonneg (by decide : (0 : Int) ≤ 180) h12)
  have s13 := Int.add_nonneg s12 (Int.mul_nonneg (by decide : (0 : Int) ≤ 14384) h13)
  have s14 := Int.add_nonneg s13 (Int.mul_nonneg (by decide : (0 : Int) ≤ 842) h14)
  have s15 := Int.add_nonneg s14 (Int.mul_nonneg (by decide : (0 : Int) ≤ 1496) h15)
  have s16 := Int.add_nonneg s15 (Int.mul_nonneg (by decide : (0 : Int) ≤ 3348) h16)
  have s17 := Int.add_nonneg s16 (Int.mul_nonneg (by decide : (0 : Int) ≤ 804) h17)
  have s18 := Int.add_nonneg s17 (Int.mul_nonneg (by decide : (0 : Int) ≤ 842) h18)
  have s19 := Int.add_nonneg s18 (Int.mul_nonneg (by decide : (0 : Int) ≤ 251) h19)
  have s20 := Int.add_nonneg s19 (Int.mul_nonneg (by decide : (0 : Int) ≤ 532) h20)
  have s21 := Int.add_nonneg s20 (Int.mul_nonneg (by decide : (0 : Int) ≤ 532) h21)
  have s22 := Int.add_nonneg s21 (Int.mul_nonneg (by decide : (0 : Int) ≤ 352) h22)
  have s23 := Int.add_nonneg s22 (Int.mul_nonneg (by decide : (0 : Int) ≤ 1768) h23)
  have s24 := Int.add_nonneg s23 (Int.mul_nonneg (by decide : (0 : Int) ≤ 36) h24)
  have eqn :
    532 * (1 * t8 - 1 * q255 - 1 * q209) +
    1096 * (2 * M - 9 * a + 15 * b - 3 * t9 - 4 * t3 - 4 * t4 + 1 * q210 + 2 * q252) +
    5622 * (1 * a - 4 * b + 1 * t8 + 2 * t4) +
    1266 * (1 * a - 4 * b + 1 * t6 + 2 * t14 + 1 * t7) +
    1768 * (2 * M - 9 * a + 15 * b - 1 * t8 - 5 * t3 - 1 * t4 - 1 * t30 - 1 * t14 - 1 * t9 - 1 * t7 + 1 * q225 + 1 * q210 + 1 * q224) +
    884 * (2 * M - 9 * a + 15 * b - 4 * t3 - 1 * t5 - 1 * t4 - 2 * t8 - 1 * t10 - 2 * t14 + 1 * q225 + 1 * q255 + 1 * q223) +
    794 * (2 * M - 9 * a + 15 * b - 5 * t3 - 1 * t4 - 2 * t10 - 2 * t30 - 1 * t9 + 2 * q239 + 1 * q210) +
    842 * (2 * M - 9 * a + 15 * b - 3 * t3 - 1 * t14 - 2 * t8 - 1 * t9 - 1 * t10 - 1 * t6 - 2 * t4 + 1 * q220 + 1 * q223 + 1 * q247) +
    442 * (1 * a - 4 * b + 2 * t13 + 2 * t30) +
    1990 * (1 * t14 - 1 * q223 - 1 * q225) +
    352 * (1 * t8 - 1 * q227 - 1 * q255) +
    884 * (1 * a - 4 * b + 1 * t5 + 2 * t9 + 1 * t30) +
    180 * (2 * M - 9 * a + 15 * b - 1 * t30 - 4 * t3 - 1 * t6 - 2 * t8 - 1 * t10 - 1 * t14 - 1 * t4 + 1 * q239 + 1 * q225 + 1 * q218) +
    14384 * (1 * a - 4 * b + 2 * t3) +
    842 * (1 * t4 - 1 * q210 - 1 * q247) +
    1496 * (1 * a - 4 * b + 2 * t9 + 2 * t10) +
    3348 * (1 * t9 - 1 * q210 - 1 * q252) +
    804 * (1 * b - 1 * t4 - 2 * t3 + 1 * q252) +
    842 * (1 * t8 - 1 * q225 - 1 * q220) +
    251 * (1 * a - 4 * b + 2 * t10 + 2 * t7) +
    532 * (1 * t6 - 1 * q218 - 1 * q254) +
    532 * (2 * M - 9 * a + 15 * b - 4 * t3 - 2 * t8 - 1 * t4 - 1 * t6 - 1 * t13 - 2 * t9 + 1 * q210 + 1 * q209 + 1 * q254) +
    352 * (2 * M - 9 * a + 15 * b - 2 * t8 - 3 * t4 - 3 * t3 - 1 * t6 - 1 * t9 - 1 * t13 + 1 * q218 + 1 * q252 + 1 * q227) +
    1768 * (1 * t30 - 1 * q224 - 1 * q239) +
    36 * (1 * a - 4 * b + 1 * t14 + 3 * t6) =
      12896 * M - 33651 * a - 264 * q223 := by omega
  rw [eqn] at s24
  omega
#print axioms upper67

theorem upper71 (M a b q222 q229 q238 q239 q247 q260 q261 q263 q267 q577 t16 t17 t22 t23 t3 t4 t6 t7 t8 : Int)
    (h0 : 0 ≤ 1 * a - 4 * b + 2 * t22 + 2 * t23)
    (h1 : 0 ≤ 1 * a - 4 * b + 2 * t16 + 2 * t17)
    (h2 : 0 ≤ 1 * a - 4 * b + 2 * t7 + 2 * t6)
    (h3 : 0 ≤ 1 * a - 4 * b + 2 * t3)
    (h4 : 0 ≤ 1 * t8 - 1 * q222 - 1 * q267)
    (h5 : 0 ≤ 1 * a - 4 * b + 3 * t7 + 1 * t4)
    (h6 : 0 ≤ 2 * M - 9 * a + 15 * b - 3 * t3 - 2 * t8 - 1 * t6 - 3 * t4 - 1 * t16 - 1 * t23 + 1 * q238 + 1 * q260 + 1 * q267)
    (h7 : 0 ≤ 1 * t4 - 1 * q238 - 1 * q222)
    (h8 : 0 ≤ 1 * a - 4 * b + 3 * t16 + 1 * t8)
    (h9 : 0 ≤ 2 * M - 9 * a + 15 * b - 4 * t3 - 1 * t16 - 1 * t8 - 1 * t6 - 3 * t4 + 1 * q267 + 1 * q238)
    (h10 : 0 ≤ 2 * M - 9 * a + 15 * b - 8 * t8 - 1 * t22 - 1 * t6 - 1 * t3 + 2 * q577 + 1 * q263)
    (h11 : 0 ≤ 2 * M - 9 * a + 15 * b - 1 * t8 - 2 * t17 - 4 * t3 - 2 * t4 - 2 * t16 + 1 * q267 + 2 * q239)
    (h12 : 0 ≤ 1 * t16 - 1 * q239 - 1 * q261)
    (h13 : 0 ≤ 1 * t23 - 1 * q260 - 1 * q247)
    (h14 : 0 ≤ 1 * t8 - 1 * q222 - 1 * q263)
    (h15 : 0 ≤ 1 * b - 3 * t3 + 1 * q247 + 1 * q261)
    (h16 : 0 ≤ 2 * M - 9 * a + 15 * b - 2 * t8 - 5 * t3 - 2 * t4 - 1 * t16 - 1 * t7 + 2 * q222 + 1 * q261)
    (h17 : 0 ≤ 2 * M - 9 * a + 15 * b - 5 * t3 - 3 * t23 - 1 * t17 - 2 * t16 + 1 * q247 + 1 * q229 + 1 * q239)
    (h18 : 0 ≤ 1 * t16 - 1 * q247 - 1 * q229)
    (h19 : 0 ≤ 1 * t8 - 2 * q577)
    (h20 : 0 ≤ 1 * a - 4 * b + 1 * t8 + 2 * t4)
    : 18262 * a ≤ 6985 * M := by
  have s0 := Int.mul_nonneg (by decide : (0 : Int) ≤ 201) h0
  have s1 := Int.add_nonneg s0 (Int.mul_nonneg (by decide : (0 : Int) ≤ 7189) h1)
  have s2 := Int.add_nonneg s1 (Int.mul_nonneg (by decide : (0 : Int) ≤ 4331) h2)
  have s3 := Int.add_nonneg s2 (Int.mul_nonneg (by decide : (0 : Int) ≤ 63711) h3)
  have s4 := Int.add_nonneg s3 (Int.mul_nonneg (by decide : (0 : Int) ≤ 15382) h4)
  have s5 := Int.add_nonneg s4 (Int.mul_nonneg (by decide : (0 : Int) ≤ 1120) h5)
  have s6 := Int.add_nonneg s5 (Int.mul_nonneg (by decide : (0 : Int) ≤ 2356) h6)
  have s7 := Int.add_nonneg s6 (Int.mul_nonneg (by decide : (0 : Int) ≤ 8260) h7)
  have s8 := Int.add_nonneg s7 (Int.mul_nonneg (by decide : (0 : Int) ≤ 1968) h8)
  have s9 := Int.add_nonneg s8 (Int.mul_nonneg (by decide : (0 : Int) ≤ 5904) h9)
  have s10 := Int.add_nonneg s9 (Int.mul_nonneg (by decide : (0 : Int) ≤ 402) h10)
  have s11 := Int.add_nonneg s10 (Int.mul_nonneg (by decide : (0 : Int) ≤ 7122) h11)
  have s12 := Int.add_nonneg s11 (Int.mul_nonneg (by decide : (0 : Int) ≤ 14378) h12)
  have s13 := Int.add_nonneg s12 (Int.mul_nonneg (by decide : (0 : Int) ≤ 2356) h13)
  have s14 := Int.add_nonneg s13 (Int.mul_nonneg (by decide : (0 : Int) ≤ 402) h14)
  have s15 := Int.add_nonneg s14 (Int.mul_nonneg (by decide : (0 : Int) ≤ 2356) h15)
  have s16 := Int.add_nonneg s15 (Int.mul_nonneg (by decide : (0 : Int) ≤ 12022) h16)
  have s17 := Int.add_nonneg s16 (Int.mul_nonneg (by decide : (0 : Int) ≤ 134) h17)
  have s18 := Int.add_nonneg s17 (Int.mul_nonneg (by decide : (0 : Int) ≤ 134) h18)
  have s19 := Int.add_nonneg s18 (Int.mul_nonneg (by decide : (0 : Int) ≤ 402) h19)
  have s20 := Int.add_nonneg s19 (Int.mul_nonneg (by decide : (0 : Int) ≤ 26844) h20)
  have eqn :
    201 * (1 * a - 4 * b + 2 * t22 + 2 * t23) +
    7189 * (1 * a - 4 * b + 2 * t16 + 2 * t17) +
    4331 * (1 * a - 4 * b + 2 * t7 + 2 * t6) +
    63711 * (1 * a - 4 * b + 2 * t3) +
    15382 * (1 * t8 - 1 * q222 - 1 * q267) +
    1120 * (1 * a - 4 * b + 3 * t7 + 1 * t4) +
    2356 * (2 * M - 9 * a + 15 * b - 3 * t3 - 2 * t8 - 1 * t6 - 3 * t4 - 1 * t16 - 1 * t23 + 1 * q238 + 1 * q260 + 1 * q267) +
    8260 * (1 * t4 - 1 * q238 - 1 * q222) +
    1968 * (1 * a - 4 * b + 3 * t16 + 1 * t8) +
    5904 * (2 * M - 9 * a + 15 * b - 4 * t3 - 1 * t16 - 1 * t8 - 1 * t6 - 3 * t4 + 1 * q267 + 1 * q238) +
    402 * (2 * M - 9 * a + 15 * b - 8 * t8 - 1 * t22 - 1 * t6 - 1 * t3 + 2 * q577 + 1 * q263) +
    7122 * (2 * M - 9 * a + 15 * b - 1 * t8 - 2 * t17 - 4 * t3 - 2 * t4 - 2 * t16 + 1 * q267 + 2 * q239) +
    14378 * (1 * t16 - 1 * q239 - 1 * q261) +
    2356 * (1 * t23 - 1 * q260 - 1 * q247) +
    402 * (1 * t8 - 1 * q222 - 1 * q263) +
    2356 * (1 * b - 3 * t3 + 1 * q247 + 1 * q261) +
    12022 * (2 * M - 9 * a + 15 * b - 2 * t8 - 5 * t3 - 2 * t4 - 1 * t16 - 1 * t7 + 2 * q222 + 1 * q261) +
    134 * (2 * M - 9 * a + 15 * b - 5 * t3 - 3 * t23 - 1 * t17 - 2 * t16 + 1 * q247 + 1 * q229 + 1 * q239) +
    134 * (1 * t16 - 1 * q247 - 1 * q229) +
    402 * (1 * t8 - 2 * q577) +
    26844 * (1 * a - 4 * b + 1 * t8 + 2 * t4) =
      -146096 * a + 55880 * M := by omega
  rw [eqn] at s20
  omega
#print axioms upper71

theorem upper73 (M a b q223 q228 q229 q231 q238 q244 q246 q258 q260 q269 q271 q277 q285 t11 t14 t15 t16 t17 t3 t4 t5 t6 t7 t8 t9 : Int)
    (h0 : 0 ≤ 2 * M - 9 * a + 15 * b - 4 * t3 - 1 * t17 - 1 * t9 - 1 * t6 - 3 * t4 + 1 * q238 + 1 * q269)
    (h1 : 0 ≤ 2 * M - 9 * a + 15 * b - 5 * t8 - 3 * t3 - 1 * t5 - 1 * t7 - 1 * t17 + 1 * q285 + 1 * q271 + 1 * q229)
    (h2 : 0 ≤ 1 * t9 - 1 * q246 - 1 * q228)
    (h3 : 0 ≤ 1 * a - 4 * b + 3 * t17 + 1 * t9)
    (h4 : 0 ≤ 1 * t17 - 1 * q244 - 1 * q260)
    (h5 : 0 ≤ 1 * a - 4 * b + 1 * t15 + 2 * t6 + 1 * t17)
    (h6 : 0 ≤ 1 * a - 4 * b + 2 * t3)
    (h7 : 0 ≤ 1 * a - 4 * b + 2 * t11 + 2 * t7)
    (h8 : 0 ≤ 1 * a - 4 * b + 1 * t8 + 2 * t4)
    (h9 : 0 ≤ 2 * M - 9 * a + 15 * b - 5 * t3 - 1 * t7 - 2 * t4 - 2 * t17 - 1 * t11 + 1 * q223 + 1 * q260 + 1 * q244)
    (h10 : 0 ≤ 1 * a - 4 * b + 1 * t5 + 2 * t9 + 1 * t17)
    (h11 : 0 ≤ 2 * M - 9 * a + 15 * b - 2 * t4 - 2 * t6 - 3 * t3 - 1 * t16 - 1 * t14 - 2 * t9 + 1 * q238 + 1 * q277 + 1 * q246)
    (h12 : 0 ≤ 1 * t8 - 1 * q229 - 1 * q285)
    (h13 : 0 ≤ 2 * M - 9 * a + 15 * b - 1 * t7 - 4 * t3 - 1 * t9 - 1 * t16 - 1 * t15 - 1 * t6 - 2 * t4 + 1 * q231 + 1 * q258 + 1 * q228)
    (h14 : 0 ≤ 1 * a - 4 * b + 2 * t14 + 2 * t15)
    (h15 : 0 ≤ 1 * b - 1 * t4 - 2 * t3 + 1 * q238)
    (h16 : 0 ≤ 1 * t9 - 1 * q228 - 1 * q238)
    (h17 : 0 ≤ 1 * t4 - 1 * q223 - 1 * q258)
    (h18 : 0 ≤ 1 * a - 4 * b + 2 * t15 + 2 * t5)
    (h19 : 0 ≤ 1 * a - 4 * b + 2 * t6 + 2 * t14)
    (h20 : 0 ≤ 1 * a - 4 * b + 1 * t6 + 1 * t16 + 1 * t4 + 1 * t17 - 1 * q269)
    (h21 : 0 ≤ 1 * a - 4 * b + 2 * t6 + 2 * t7)
    (h22 : 0 ≤ 2 * M - 9 * a + 15 * b - 1 * t4 - 1 * t7 - 1 * t11 - 1 * t9 - 5 * t3 - 2 * t17 + 1 * q228 + 1 * q244 + 1 * q260)
    (h23 : 0 ≤ 1 * t7 - 1 * q271 - 1 * q231)
    (h24 : 0 ≤ 1 * t9 - 1 * q277 - 1 * q228)
    : 2167 * a ≤ 832 * M := by
  have s0 := Int.mul_nonneg (by decide : (0 : Int) ≤ 574) h0
  have s1 := Int.add_nonneg s0 (Int.mul_nonneg (by decide : (0 : Int) ≤ 504) h1)
  have s2 := Int.add_nonneg s1 (Int.mul_nonneg (by decide : (0 : Int) ≤ 70) h2)
  have s3 := Int.add_nonneg s2 (Int.mul_nonneg (by decide : (0 : Int) ≤ 542) h3)
  have s4 := Int.add_nonneg s3 (Int.mul_nonneg (by decide : (0 : Int) ≤ 1260) h4)
  have s5 := Int.add_nonneg s4 (Int.mul_nonneg (by decide : (0 : Int) ≤ 52) h5)
  have s6 := Int.add_nonneg s5 (Int.mul_nonneg (by decide : (0 : Int) ≤ 6643) h6)
  have s7 := Int.add_nonneg s6 (Int.mul_nonneg (by decide : (0 : Int) ≤ 630) h7)
  have s8 := Int.add_nonneg s7 (Int.mul_nonneg (by decide : (0 : Int) ≤ 2016) h8)
  have s9 := Int.add_nonneg s8 (Int.mul_nonneg (by decide : (0 : Int) ≤ 504) h9)
  have s10 := Int.add_nonneg s9 (Int.mul_nonneg (by decide : (0 : Int) ≤ 86) h10)
  have s11 := Int.add_nonneg s10 (Int.mul_nonneg (by decide : (0 : Int) ≤ 70) h11)
  have s12 := Int.add_nonneg s11 (Int.mul_nonneg (by decide : (0 : Int) ≤ 504) h12)
  have s13 := Int.add_nonneg s12 (Int.mul_nonneg (by decide : (0 : Int) ≤ 504) h13)
  have s14 := Int.add_nonneg s13 (Int.mul_nonneg (by decide : (0 : Int) ≤ 17) h14)
  have s15 := Int.add_nonneg s14 (Int.mul_nonneg (by decide : (0 : Int) ≤ 476) h15)
  have s16 := Int.add_nonneg s15 (Int.mul_nonneg (by decide : (0 : Int) ≤ 1120) h16)
  have s17 := Int.add_nonneg s16 (Int.mul_nonneg (by decide : (0 : Int) ≤ 504) h17)
  have s18 := Int.add_nonneg s17 (Int.mul_nonneg (by decide : (0 : Int) ≤ 209) h18)
  have s19 := Int.add_nonneg s18 (Int.mul_nonneg (by decide : (0 : Int) ≤ 18) h19)
  have s20 := Int.add_nonneg s19 (Int.mul_nonneg (by decide : (0 : Int) ≤ 574) h20)
  have s21 := Int.add_nonneg s20 (Int.mul_nonneg (by decide : (0 : Int) ≤ 252) h21)
  have s22 := Int.add_nonneg s21 (Int.mul_nonneg (by decide : (0 : Int) ≤ 756) h22)
  have s23 := Int.add_nonneg s22 (Int.mul_nonneg (by decide : (0 : Int) ≤ 504) h23)
  have s24 := Int.add_nonneg s23 (Int.mul_nonneg (by decide : (0 : Int) ≤ 70) h24)
  have eqn :
    574 * (2 * M - 9 * a + 15 * b - 4 * t3 - 1 * t17 - 1 * t9 - 1 * t6 - 3 * t4 + 1 * q238 + 1 * q269) +
    504 * (2 * M - 9 * a + 15 * b - 5 * t8 - 3 * t3 - 1 * t5 - 1 * t7 - 1 * t17 + 1 * q285 + 1 * q271 + 1 * q229) +
    70 * (1 * t9 - 1 * q246 - 1 * q228) +
    542 * (1 * a - 4 * b + 3 * t17 + 1 * t9) +
    1260 * (1 * t17 - 1 * q244 - 1 * q260) +
    52 * (1 * a - 4 * b + 1 * t15 + 2 * t6 + 1 * t17) +
    6643 * (1 * a - 4 * b + 2 * t3) +
    630 * (1 * a - 4 * b + 2 * t11 + 2 * t7) +
    2016 * (1 * a - 4 * b + 1 * t8 + 2 * t4) +
    504 * (2 * M - 9 * a + 15 * b - 5 * t3 - 1 * t7 - 2 * t4 - 2 * t17 - 1 * t11 + 1 * q223 + 1 * q260 + 1 * q244) +
    86 * (1 * a - 4 * b + 1 * t5 + 2 * t9 + 1 * t17) +
    70 * (2 * M - 9 * a + 15 * b - 2 * t4 - 2 * t6 - 3 * t3 - 1 * t16 - 1 * t14 - 2 * t9 + 1 * q238 + 1 * q277 + 1 * q246) +
    504 * (1 * t8 - 1 * q229 - 1 * q285) +
    504 * (2 * M - 9 * a + 15 * b - 1 * t7 - 4 * t3 - 1 * t9 - 1 * t16 - 1 * t15 - 1 * t6 - 2 * t4 + 1 * q231 + 1 * q258 + 1 * q228) +
    17 * (1 * a - 4 * b + 2 * t14 + 2 * t15) +
    476 * (1 * b - 1 * t4 - 2 * t3 + 1 * q238) +
    1120 * (1 * t9 - 1 * q228 - 1 * q238) +
    504 * (1 * t4 - 1 * q223 - 1 * q258) +
    209 * (1 * a - 4 * b + 2 * t15 + 2 * t5) +
    18 * (1 * a - 4 * b + 2 * t6 + 2 * t14) +
    574 * (1 * a - 4 * b + 1 * t6 + 1 * t16 + 1 * t4 + 1 * t17 - 1 * q269) +
    252 * (1 * a - 4 * b + 2 * t6 + 2 * t7) +
    756 * (2 * M - 9 * a + 15 * b - 1 * t4 - 1 * t7 - 1 * t11 - 1 * t9 - 5 * t3 - 2 * t17 + 1 * q228 + 1 * q244 + 1 * q260) +
    504 * (1 * t7 - 1 * q271 - 1 * q231) +
    70 * (1 * t9 - 1 * q277 - 1 * q228) =
      5824 * M - 15169 * a := by omega
  rw [eqn] at s24
  omega
#print axioms upper73

theorem primeComparison : 8 * 739 < 21 * 282 ∧ 8 * 15059 < 21 * 5756 := by decide
end PrimeDual
