-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Alexander Stephen Donahue, Independent Researcher, Spokane, Washington
-- ORCID 0009-0006-8168-9648
-- Adapted from the team's Workspace proofs SmallOdd.lean and Interval142.lean.
-- Angle 15 adds the finite array sums, transpose, parity and all-k reduction.
-- Scope: projected inequalities for scaled integer data. The correspondence
-- of arrays with progressions and the limiting argument are proved on paper.
-- Small odd progression lengths. The function z is the centered triple
-- moment indexed by smaller consecutive gap / full span in lowest terms.
-- Good is the family of centered inequalities on 0,d,...,(k-1)d for
-- ordered pairs x < y in a window of width 21.
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
namespace SmallOdd

def shape (z : Nat → Nat → Int) (x y t : Nat) : Int :=
  let lo := min x t
  let hi := max y t
  let mid := x+y+t-lo-hi
  let a := min (mid-lo) (hi-mid)
  let b := hi-lo
  let g := Nat.gcd a b
  z (a/g) (b/g)

def rowSum (z : Nat → Nat → Int) (x y d : Nat) : Nat → Int
  | 0 => 0
  | n+1 =>
    let t := n*d
    rowSum z x y d n + (if t=x ∨ t=y then 0 else shape z x y t)

def hit (k d x : Nat) : Bool := decide (x%d=0 ∧ x<k*d)

def Good (k : Nat) (u l : Int) (z : Nat → Nat → Int) : Prop :=
  ∀ d x y : Nat, 0 < d → x < y → y ≤ 21 → (k-1)*d ≤ 21 →
    let s := rowSum z x y d k
    if hit k d x && hit k d y then s ≤ -u
    else if hit k d x || hit k d y then 0 ≤ s
    else s ≤ l

-- Positive multipliers in row order: 2, 1, 3, 1.
theorem grid3 (u l : Int) (z : Nat → Nat → Int) (h : Good 3 u l z) :
    3*u ≤ l := by
  have r_4_6_8 := h 4 6 8 (by decide) (by decide) (by decide) (by decide)
  change 0 ≤ 0 + z 1 4 + z 1 2 + 0 at r_4_6_8
  have r_4_4_6 := h 4 4 6 (by decide) (by decide) (by decide) (by decide)
  change 0 ≤ 0 + z 1 3 + 0 + z 1 2 at r_4_4_6
  have r_5_5_10 := h 5 5 10 (by decide) (by decide) (by decide) (by decide)
  change 0 + z 1 2 + 0 + 0 ≤ -u at r_5_5_10
  have r_5_6_9 := h 5 6 9 (by decide) (by decide) (by decide) (by decide)
  change 0 + z 1 3 + z 1 4 + z 1 4 ≤ l at r_5_6_9
  omega

#print axioms grid3

-- Positive multipliers in row order: 1, 1, 3, 2, 10, 3, 3, 3.
theorem grid5 (u l : Int) (z : Nat → Nat → Int) (h : Good 5 u l z) :
    11*u ≤ 3*l := by
  have r_2_6_10 := h 2 6 10 (by decide) (by decide) (by decide) (by decide)
  change 0 ≤ 0 + z 2 5 + z 1 2 + z 1 3 + 0 + z 1 2 at r_2_6_10
  have r_2_2_8 := h 2 2 8 (by decide) (by decide) (by decide) (by decide)
  change 0 + z 1 4 + 0 + z 1 3 + z 1 3 + 0 ≤ -u at r_2_2_8
  have r_2_5_10 := h 2 5 10 (by decide) (by decide) (by decide) (by decide)
  change 0 + z 1 2 + z 3 8 + z 1 6 + z 1 5 + z 2 5 ≤ l at r_2_5_10
  have r_2_3_6 := h 2 3 6 (by decide) (by decide) (by decide) (by decide)
  change 0 ≤ 0 + z 1 2 + z 1 4 + z 1 3 + 0 + z 2 5 at r_2_3_6
  have r_2_6_8 := h 2 6 8 (by decide) (by decide) (by decide) (by decide)
  change 0 + z 1 4 + z 1 3 + z 1 2 + 0 + 0 ≤ -u at r_2_6_8
  have r_1_0_6 := h 1 0 6 (by decide) (by decide) (by decide) (by decide)
  change 0 ≤ 0 + 0 + z 1 6 + z 1 3 + z 1 2 + z 1 3 at r_1_0_6
  have r_2_2_10 := h 2 2 10 (by decide) (by decide) (by decide) (by decide)
  change 0 ≤ 0 + z 1 5 + 0 + z 1 4 + z 1 2 + z 1 4 at r_2_2_10
  have r_2_5_8 := h 2 5 8 (by decide) (by decide) (by decide) (by decide)
  change 0 ≤ 0 + z 3 8 + z 1 2 + z 1 4 + z 1 3 + 0 at r_2_5_8
  omega

#print axioms grid5

-- Positive multipliers in row order: 15, 1, 3, 6, 2, 3, 3, 3, 3, 2, 2, 3, 4, 1, 3.
theorem grid7 (u l : Int) (z : Nat → Nat → Int) (h : Good 7 u l z) :
    20*u ≤ 8*l := by
  have r_3_15_18 := h 3 15 18 (by decide) (by decide) (by decide) (by decide)
  change 0 + z 1 6 + z 1 5 + z 1 4 + z 1 3 + z 1 2 + 0 + 0 ≤ -u at r_3_15_18
  have r_3_3_21 := h 3 3 21 (by decide) (by decide) (by decide) (by decide)
  change 0 ≤ 0 + z 1 7 + 0 + z 1 6 + z 1 3 + z 1 2 + z 1 3 + z 1 6 at r_3_3_21
  have r_2_8_9 := h 2 8 9 (by decide) (by decide) (by decide) (by decide)
  change 0 ≤ 0 + z 1 9 + z 1 7 + z 1 5 + z 1 3 + 0 + z 1 2 + z 1 4 at r_2_8_9
  have r_2_7_8 := h 2 7 8 (by decide) (by decide) (by decide) (by decide)
  change 0 ≤ 0 + z 1 8 + z 1 6 + z 1 4 + z 1 2 + 0 + z 1 3 + z 1 5 at r_2_7_8
  have r_3_18_21 := h 3 18 21 (by decide) (by decide) (by decide) (by decide)
  change 0 ≤ 0 + z 1 7 + z 1 6 + z 1 5 + z 1 4 + z 1 3 + z 1 2 + 0 at r_3_18_21
  have r_3_9_21 := h 3 9 21 (by decide) (by decide) (by decide) (by decide)
  change 0 ≤ 0 + z 3 7 + z 1 3 + z 1 5 + 0 + z 1 4 + z 1 2 + z 1 4 at r_3_9_21
  have r_1_12_13 := h 1 12 13 (by decide) (by decide) (by decide) (by decide)
  change 0 + z 1 13 + z 1 12 + z 1 11 + z 1 10 + z 1 9 + z 1 8 + z 1 7 ≤ l at r_1_12_13
  have r_2_12_16 := h 2 12 16 (by decide) (by decide) (by decide) (by decide)
  change 0 ≤ 0 + z 1 4 + z 2 7 + z 1 3 + z 2 5 + z 1 2 + z 1 3 + 0 at r_2_12_16
  have r_2_7_14 := h 2 7 14 (by decide) (by decide) (by decide) (by decide)
  change 0 + z 1 2 + z 5 12 + z 3 10 + z 1 8 + z 1 7 + z 3 7 + z 2 7 ≤ l at r_2_7_14
  have r_3_4_18 := h 3 4 18 (by decide) (by decide) (by decide) (by decide)
  change 0 ≤ 0 + z 2 9 + z 1 15 + z 1 7 + z 5 14 + z 3 7 + z 3 14 + 0 at r_3_4_18
  have r_3_7_21 := h 3 7 21 (by decide) (by decide) (by decide) (by decide)
  change 0 + z 1 3 + z 2 9 + z 1 15 + z 1 7 + z 5 14 + z 3 7 + z 3 14 ≤ l at r_3_7_21
  have r_1_2_12 := h 1 2 12 (by decide) (by decide) (by decide) (by decide)
  change 0 ≤ 0 + z 1 6 + z 1 11 + 0 + z 1 10 + z 1 5 + z 3 10 + z 2 5 at r_1_2_12
  have r_3_6_15 := h 3 6 15 (by decide) (by decide) (by decide) (by decide)
  change 0 + z 2 5 + z 1 4 + 0 + z 1 3 + z 1 3 + 0 + z 1 4 ≤ -u at r_3_6_15
  have r_3_3_18 := h 3 3 18 (by decide) (by decide) (by decide) (by decide)
  change 0 + z 1 6 + 0 + z 1 5 + z 2 5 + z 2 5 + z 1 5 + 0 ≤ -u at r_3_3_18
  have r_1_1_13 := h 1 1 13 (by decide) (by decide) (by decide) (by decide)
  change 0 ≤ 0 + z 1 13 + 0 + z 1 12 + z 1 6 + z 1 4 + z 1 3 + z 5 12 at r_1_1_13
  omega

#print axioms grid7

end SmallOdd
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


/-!
Finite array projection. In the intended application all entries are centered
triple moments z, in units of a common denominator. A row total uses its
own order of the entries. Permuting a finite column set leaves that total
unchanged. The geometric correspondence with AP rows is in the paper.
-/

def sigma : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => sigma n f + f n

theorem sigma_add (n : Nat) (f g : Nat → Int) :
    sigma n (fun i => f i + g i) = sigma n f + sigma n g := by
  induction n with
  | zero => simp [sigma]
  | succ n ih => simp only [sigma, ih]; omega

theorem sigma_nonneg (n : Nat) (f : Nat → Int) (hf : ∀ i < n, 0 ≤ f i) :
    0 ≤ sigma n f := by
  induction n with
  | zero => simp [sigma]
  | succ n ih =>
    have h1 := ih (fun i hi => hf i (by omega))
    have h2 := hf n (by omega)
    simp only [sigma]
    omega

theorem sigma_upper (n : Nat) (f : Nat → Int) (l : Int) (hf : ∀ i < n, f i ≤ l) :
    sigma n f ≤ (n : Int)*l := by
  induction n with
  | zero => simp [sigma]
  | succ n ih =>
    have h1 := ih (fun i hi => hf i (by omega))
    have h2 := hf n (by omega)
    simp only [sigma, Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

theorem transpose (n r : Nat) (f : Nat → Nat → Int) :
    sigma n (fun j => sigma r (fun i => f i j)) =
    sigma r (fun i => sigma n (f i)) := by
  induction r with
  | zero =>
    simp only [sigma]
    induction n with
    | zero => rfl
    | succ n ih => simp [sigma, ih]
  | succ r ih =>
    simp only [sigma]
    rw [sigma_add, ih]

/-- Use one disjoint pair of progressions. The k rows correspond to G
and the k−1 columns to H. Every entry occurs with both signs. -/
def Balance (k : Nat) (l : Int) : Prop :=
  ∃ f : Nat → Nat → Int,
    (∀ i < k, 0 ≤ sigma (k-1) (f i)) ∧
    (∀ j < k-1, sigma k (fun i => f i j) ≤ l)

theorem balance_nonneg {k : Nat} {l : Int} (hk : 3 ≤ k) (h : Balance k l) :
    0 ≤ l := by
  rcases h with ⟨f, hg, hh⟩
  have ht := sigma_nonneg k _ hg
  have hu := sigma_upper (k-1) _ l hh
  rw [transpose] at hu
  apply Int.le_of_mul_le_mul_left _ (show 0 < ((k-1 : Nat) : Int) by omega)
  rw [Int.mul_zero]
  omega

/-- For each j in a block of high entries, t is the sum on the shared
part of the two overlapping windows, after excluding the two pins. -/
def High (n : Nat) (u : Int) (x : Nat → Int) : Prop :=
  ∀ j < n, ∃ t : Int, t ≤ -u ∧ 0 ≤ t + x j

theorem high_sum {n : Nat} {u : Int} {x : Nat → Int} (h : High n u x) :
    (n : Int)*u ≤ sigma n x := by
  induction n with
  | zero => simp [sigma]
  | succ n ih =>
    have hs := ih (fun j hj => h j (by omega))
    rcases h n (by omega) with ⟨t, ht, hu⟩
    simp only [sigma, Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

/-- A rectangular array with two distinguished rows and r remaining rows.
The columns are in two blocks of size h. Each column is an H row and
each remaining horizontal row a G row. -/
def Board (h r : Nat) (l : Int) (a b c d : Nat → Int) : Prop :=
  ∃ f g : Nat → Nat → Int,
    (∀ i < r, 0 ≤ sigma h (f i) + sigma h (g i)) ∧
    (∀ j < h, a j + b j + sigma r (fun i => f i j) ≤ l) ∧
    (∀ j < h, c j + d j + sigma r (fun i => g i j) ≤ l)

theorem board_bound {h r : Nat} {l : Int} {a b c d : Nat → Int}
    (p : Board h r l a b c d) :
    sigma h a + sigma h b + sigma h c + sigma h d ≤ 2*(h : Int)*l := by
  rcases p with ⟨f,g,hg,hl,hr⟩
  have hn := sigma_nonneg r _ hg
  have hs := sigma_upper h _ l hl
  have ht := sigma_upper h _ l hr
  rw [sigma_add] at hn
  rw [sigma_add, sigma_add, transpose] at hs ht
  rw [Int.mul_assoc]
  omega

/-- k = 2h+2. The two parity classes contain h and h+1 sites on each
side of the pins, respectively. F controls the even sites, H the odd
sites, and the consecutive G row controls the two tails together. -/
def EvenRows (h : Nat) (u l : Int) : Prop :=
  ∃ e o : Nat → Int, ∃ t w : Int,
    High h u e ∧ High (h+1) u o ∧
    sigma h e + t ≤ -u ∧ sigma (h+1) o + w ≤ l ∧ 0 ≤ t + w

theorem even_bound {h : Nat} {u l : Int} (p : EvenRows h u l) :
    (2*(h : Int)+2)*u ≤ l := by
  rcases p with ⟨e,o,t,w,he,ho,hf,hh,hg⟩
  have hs := high_sum he
  have ht := high_sum ho
  rw [Int.natCast_succ, Int.add_mul, Int.one_mul] at ht
  apply evenGrid _ _ _ (sigma h e + sigma (h+1) o)
  · rw [Int.sub_mul, Int.add_mul, Int.mul_assoc, Int.one_mul]
    omega
  · omega

/-- k = 2h+1. e is the even interior block and x,y are the two
halves of the full interior row in array I. t,w are the odd and even
tails. In array II the reflected special row has its two halves
exchanged. Both column blocks are indexed by increasing absolute gap. -/
def OddRows (h : Nat) (u l : Int) : Prop :=
  ∃ e x y t w : Nat → Int,
    High h u e ∧ High h u x ∧ High h u y ∧ 0 ≤ sigma h t + sigma h w ∧
    Board h (2*h-1) l e x t y ∧ Board h (2*h-1) l e w w e

theorem odd_bound {h : Nat} {u l : Int} (hh : 0 < h) (p : OddRows h u l) :
    4*u ≤ 3*l := by
  rcases p with ⟨e,x,y,t,w,he,hx,hy,hg,h1,h2⟩
  have he' := high_sum he
  have hx' := high_sum hx
  have hy' := high_sum hy
  have h1' := board_bound h1
  have h2' := board_bound h2
  apply oddGrids (h : Int) u l (sigma h t) (sigma h w) (by omega) hg
  · rw [Int.mul_assoc 3]
    omega
  · omega

/-- The three small cases use centered rows indexed by reduced triple
shape. All other cases use the corresponding parity arrays. The size
parameter k is an integer to match the polynomial arithmetic. -/
def Projected (k u l : Int) : Prop :=
  Balance k.toNat l ∧
  (k = 3 ∨ k = 5 ∨ k = 7 →
    ∃ z, SmallOdd.Good k.toNat u l z) ∧
  (∀ h : Nat, k = 2*(h : Int)+2 → EvenRows h u l) ∧
  (∀ h : Nat, k = 2*(h : Int)+1 → 9 ≤ k → OddRows h u l)

theorem reduce {k u l : Int} (hk : 3 ≤ k) (p : Projected k u l) : Bound k u l := by
  rcases p with ⟨bal, small, even, odd⟩
  refine ⟨balance_nonneg (by omega) bal, ?_⟩
  by_cases h3 : k = 3
  · subst k
    obtain ⟨z,hz⟩ := small (by omega)
    exact Or.inl ⟨rfl, SmallOdd.grid3 u l z hz⟩
  by_cases h5 : k = 5
  · subst k
    obtain ⟨z,hz⟩ := small (by omega)
    exact Or.inr (Or.inl ⟨rfl, SmallOdd.grid5 u l z hz⟩)
  by_cases h7 : k = 7
  · subst k
    obtain ⟨z,hz⟩ := small (by omega)
    exact Or.inr (Or.inr (Or.inl ⟨rfl, SmallOdd.grid7 u l z hz⟩))
  right; right; right
  by_cases h2 : k % 2 = 0
  · left
    let h := (k / 2 - 1).toNat
    have he : k = 2*(h : Int)+2 := by unfold h; omega
    refine ⟨by omega, ?_⟩
    have hp := even_bound (even h he)
    rw [he]
    exact hp
  · right
    let h := (k / 2).toNat
    have ho : k = 2*(h : Int)+1 := by unfold h; omega
    exact ⟨by omega, odd_bound (by unfold h; omega) (odd h ho (by omega))⟩

theorem projectedLimit (k m a b : Int) (hk : 3 ≤ k) (hm : 0 < m)
    (h : Projected k (U k a b) (L k m a b)) :
    den k*a ≤ num k*m ∧
    L k m a b ≤ 4*((k-1)*(num k*m-den k*a)) :=
  projectionUpper k m a b hk hm (reduce hk h)

theorem intervalSevenProjection (m a b : Int) (hm : 0 < m)
    (h : Projected 7 (U 7 a b) (L 7 m a b)) : 229*a ≤ 186*m := by
  exact (projectedLimit 7 m a b (by decide) hm h).1

/-- Margin valid for any projected parameters, including perturbed ones. -/
theorem projectedMargin (k u l : Int) (hk : 3 ≤ k) (h : Projected k u l) :
    4*((k*k-3*k+3)*l-(k*k-k+1)*u) ≥ l :=
  strictMargin k u l (reduce hk h)

private theorem sigma_zero (n : Nat) :
    sigma n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sigma, ih]

private theorem row_zero (x y d n : Nat) :
    SmallOdd.rowSum (fun _ _ => 0) x y d n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [SmallOdd.rowSum, SmallOdd.shape, ih]

private theorem high_zero (h : Nat) : High h 0 (fun _ => 0) :=
  fun _ _ => ⟨0, by decide, by simp⟩

private theorem board_zero (h r : Nat) :
    Board h r 0 (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
  refine ⟨fun _ _ => 0, fun _ _ => 0, ?_, ?_, ?_⟩ <;> simp [sigma_zero]

/-- The centered arrays of all zeros attain the projected optimum. -/
theorem projected_zero (k : Int) : Projected k 0 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ _ => 0, ?_, ?_⟩ <;> simp [sigma_zero]
  · intro _
    refine ⟨fun _ _ => 0, ?_⟩
    intro d x y _ _ _ _
    simp [row_zero]
  · intro h _
    refine ⟨fun _ => 0, fun _ => 0, 0, 0, high_zero h, high_zero (h+1), ?_, ?_, ?_⟩ <;>
      simp [sigma_zero]
  · intro h _ _
    refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
      high_zero h, high_zero h, high_zero h, ?_, board_zero _ _, board_zero _ _⟩
    simp [sigma_zero]

/-- Exact optimum of the projected system, expressed without division.
The lower witness has common denominator den k. -/
theorem projectedExact (k : Int) (hk : 3 ≤ k) :
    (0 < den k ∧ ∃ b,
      Projected k (U k (num k) b) (L k (den k) (num k) b)) ∧
    (∀ m a b : Int, 0 < m → Projected k (U k a b) (L k m a b) →
      den k*a ≤ num k*m) := by
  obtain ⟨hd,hu,hl⟩ := attained k hk
  refine ⟨⟨hd, (k-1)*(k-2)*(k-2), ?_⟩, fun m a b hm h =>
    (projectedLimit k m a b hk hm h).1⟩
  rw [hu, hl]
  exact projected_zero k

/-- Conversion from vacancy masses p, q, r to occupied masses a, b, t.
These are inclusion-exclusion identities for one, two and three sites. -/
theorem vacancyCoordinates (k m p q r : Int) :
    let a := m-p
    let b := m-2*p+q
    let t := m-3*p+3*q-r
    U k a b = (k-1)*(m-k*p+(2*k-3)*q)-(k-2)*(k*q-p) ∧
    L k m a b = (k*k-k+1)*q-k*p ∧
    (k-1)*t-G k a b = (k*q-p)-(k-1)*r ∧
    num k*m-den k*a = den k*p-(k*k-k+1)*m := by
  dsimp [U, L, F, G, H, num, den]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

#print axioms projectedMargin
#print axioms projectedExact
#print axioms vacancyCoordinates
#print axioms transpose
#print axioms board_bound
#print axioms even_bound
#print axioms odd_bound
#print axioms projectedLimit
#print axioms intervalSevenProjection
#print axioms attained

end Interval142
