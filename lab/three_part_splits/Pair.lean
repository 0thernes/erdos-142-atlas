import SmallSide

/-!
# A four-fifths bound for the relative loss at any cut

With a short part x and a long part y, put m = floor((x+y)/2),
z = y-m and u = floor((x+y+1-m)/3). The same comparison at two
or three offsets from m makes the intermediate costs cancel.
-/

set_option autoImplicit false
namespace Triple
open Extremal
variable {k : ℕ}

private theorem join_at (hk : 3 ≤ k) {a b n : ℕ} (ba : b ≤ a)
    (h : 2*a+b ≤ n+1) : r k a + r k b ≤ r k n := by
  have := glue_tight hk (n-a-b) a b (by omega) (by omega)
  rwa [show n-a-b+a+b = n by omega] at this

private theorem pieces (k : ℕ) {a b c : ℕ} (h : a ≤ b+c) :
    r k a ≤ r k b + r k c := le_trans (Extremal.mono k _ _ h) (Extremal.sub k b c)

/-- Interpolate one separated pair and a half-length cut. -/
private theorem three_halves (hk : 3 ≤ k) {a n : ℕ} (h : 5*a ≤ 2*n+2) :
    3*r k a ≤ 2*r k n := by
  let b := (a+1)/2
  have hp : r k a + r k b ≤ r k n := join_at hk (by unfold b; omega) (by unfold b; omega)
  have hs : r k a ≤ r k b + r k b := pieces k (by unfold b; omega)
  omega

/-- Interpolate twice. This time the leftover is at least five sevenths
of the target length up to the one-site saving. -/
private theorem eight_fifths (hk : 3 ≤ k) {a n : ℕ} (h : 19*a ≤ 7*n+9) :
    8*r k a ≤ 5*r k n := by
  by_cases he : 3*a ≤ n+1
  · have hp : r k a + r k a ≤ r k n := join_at hk le_rfl (by omega)
    omega
  let b := n+1-2*a
  have hp : r k a + r k b ≤ r k n := join_at hk (by unfold b; omega) (by unfold b; omega)
  have hs : r k a ≤ r k b + r k (a-b) := pieces k (by unfold b; omega)
  have ht : 3*r k (a-b) ≤ 2*r k b := three_halves hk (by unfold b; omega)
  omega

/-- The cost of cutting y at m-t is offset by a gluing in the full interval. -/
private theorem offset (hk : 3 ≤ k) {x y m z u : ℕ}
    (hm : m = (x+y)/2) (hz : z = y-m) (hu : u = (x+y+1-m)/3)
    (hxy : x ≤ y) {t : ℕ} (ht : t ≤ u) :
    r k y + r k (2*t) ≤ r k (x+y) + r k (t+z) := by
  have hp := glue_tight hk (x+y-(m-t)-2*t) (m-t) (2*t) (by omega) (by omega)
  rw [show x+y-(m-t)-2*t+(m-t)+2*t = x+y by omega] at hp
  have hs : r k y ≤ r k (m-t) + r k (t+z) := pieces k (by omega)
  omega

private theorem rounding {u z : ℕ} (h : 11*z ≤ 3*u) :
    19*(((u+z+1)/2+z+1)/2+z) ≤ 14*u+9 := by
  by_cases hz : 8 ≤ z
  · omega
  interval_cases z <;> omega

theorem cut_four_fifths (hk : 3 ≤ k) {x y : ℕ} (hxy : x ≤ y) :
    5 * (r k x + r k y) ≤ 9 * r k (x+y) := by
  let m := (x+y)/2
  let z := y-m
  let u := (x+y+1-m)/3
  have hm : m = (x+y)/2 := rfl
  have hz : z = y-m := rfl
  have hu : u = (x+y+1-m)/3 := rfl
  have hmx : 160 * r k x ≤ 137 * r k (x+y) :=
    le_trans (doubling_mesh hk x)
      (Nat.mul_le_mul_left 137 (Extremal.mono k _ _ (by omega)))
  have hmy := Extremal.mono k y (x+y) (by omega)
  by_cases ze : z = 0
  · have hyx := Extremal.mono k y x (by omega)
    omega
  by_cases small : 2*z ≤ x
  case neg =>
    have hp : r k x + r k x ≤ r k (x+y) := join_at hk le_rfl (by omega)
    omega
  have hg : r k x + r k (2*z) ≤ r k (x+y) := join_at hk small (by omega)
  have four : r k (8*z) ≤ 4*r k (2*z) := by
    have h₁ : r k (4*z) ≤ r k (2*z) + r k (2*z) := pieces k (by omega)
    have h₂ : r k (8*z) ≤ r k (4*z) + r k (4*z) := pieces k (by omega)
    omega
  by_cases short : x ≤ 8*z
  · have := Extremal.mono k _ _ short
    omega
  have z3 : 3*z ≤ u := by omega
  have hy : r k y ≤ r k (2*u) + r k (2*u) := pieces k (by omega)
  have off := @offset k hk x y m z u hm hz hu hxy
  have ou := off (t := u) le_rfl
  by_cases mid : x ≤ 10*z
  · have hs : r k x ≤ r k (8*z) + r k (2*z) := pieces k (by omega)
    have oa := off (t := u-z) (by omega)
    rw [show u-z+z = u by omega] at oa
    have link := Extremal.mono k (u+z) (2*(u-z)) (by omega)
    have hd := doubling_mesh hk u
    omega
  let b := (u+z+1)/2
  let a := (b+z+1)/2
  have hb : b = (u+z+1)/2 := rfl
  have ha : a = (b+z+1)/2 := rfl
  have ob := off (t := b) (by omega)
  have oa := off (t := a) (by omega)
  have link₁ := Extremal.mono k (u+z) (2*b) (by omega)
  have link₂ := Extremal.mono k (b+z) (2*a) (by omega)
  have hsmall : 8*r k (a+z) ≤ 5*r k (2*u) := by
    apply eight_fifths hk
    have h := rounding (u := u) (z := z) (by omega)
    rw [ha, hb]
    omega
  omega

theorem small_side_pair (hk : 3 ≤ k) (j : ℕ) : Energy.L k j ≤ 4/5 := by
  obtain ⟨x,y,lo,_,eq⟩ := Energy.attains k j
  have hn : 0 < (r k (x+y) : ℝ) :=
    Nat.cast_pos.mpr (Extremal.positive hk _ (lt_of_lt_of_le (by positivity) lo))
  have nat : 5 * (r k x + r k y) ≤ 9 * r k (x+y) := by
    rcases le_total x y with h | h
    · exact cut_four_fifths hk h
    · rw [Nat.add_comm x y, Nat.add_comm (r k x)]
      exact cut_four_fifths hk h
  have real : 5 * ((r k x : ℝ) + r k y) ≤ 9 * (r k (x+y) : ℝ) := by
    exact_mod_cast nat
  rw [eq, sub_le_iff_le_add, div_le_iff₀ hn]
  linarith only [real]

#print axioms cut_four_fifths
#print axioms small_side_pair

end Triple
