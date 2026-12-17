import Std

/-! A finite obstruction for two independently timed pure-gap supports.
No assumption of periodicity or common scale is used. -/
set_option autoImplicit false
namespace TwoSchedules

structure Schedule where
  M : Nat → Nat
  G : Nat → Nat
  start : 0 < M 0
  gap : ∀ i, 2 * M i ≤ G i
  span : ∀ i, M (i+1) + M i ≤ 2 * G i
  order : ∀ i, G i ≤ M (i+1)

namespace Schedule
variable (s : Schedule)

def total : Nat → Nat
  | 0 => 0
  | i+1 => total i + (s.M (i+1) - s.G i)

/-- Sum of lengths of the first i blocks intersected with [0,x). -/
def part (x : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => part x i + (min x (s.M (i+1)) - s.G i)

theorem growth (i : Nat) : i + 1 ≤ s.M i := by
  induction i with
  | zero => exact s.start
  | succ i ih =>
    have := s.gap i
    have := s.order i
    omega

theorem later (i : Nat) : s.G i < s.G (i+1) := by
  have := s.gap (i+1)
  have := s.order i
  have := s.growth (i+1)
  omega

theorem half (i : Nat) : 2 * s.total i ≤ s.M i := by
  induction i with
  | zero => simp [total]
  | succ i ih =>
    rw [total]
    have := s.order i
    have := s.span i
    omega

theorem full (i x : Nat) (h : s.M i ≤ x) : s.part x i = s.total i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have := s.order i
    have := s.gap i
    rw [part, total, ih (by omega), Nat.min_eq_right h]

theorem stable (i j x : Nat) (h : i ≤ j) (b : x ≤ s.G i) :
    s.part x j = s.part x i := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    rfl
  | succ j ih =>
    by_cases hj : i ≤ j
    · have m : s.G i ≤ s.G j := by
        clear ih h
        induction j with
        | zero => have : i = 0 := by omega
                  subst i
                  exact Nat.le_refl _
        | succ k hk =>
          have := s.later k
          by_cases e : i ≤ k
          · have := hk e
            omega
          · have : i = k+1 := by omega
            rw [this]
            exact Nat.le_refl _
      rw [part, ih hj]
      omega
    · have : i = j+1 := by omega
      rw [this]

/-- All later blocks start beyond x by the growth lemma. -/
def F (x : Nat) := s.part x x

theorem mono {u v : Nat} (h : u ≤ v) : s.F u ≤ s.F v := by
  have g := s.growth u
  have b := s.gap u
  unfold F
  rw [← s.stable u v u h (by omega)]
  suffices ∀ i, s.part u i ≤ s.part v i from this v
  intro i
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    rw [part, part]
    omega

private theorem locate (x : Nat) (h : s.G 0 ≤ x) :
    ∃ i, i < x ∧ s.G i ≤ x ∧ x ≤ s.G (i+1) := by
  have haux : ∀ k, x ≤ s.G k → ∃ i, i < x ∧ s.G i ≤ x ∧ x ≤ s.G (i+1) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have := s.start
      have := s.gap 0
      have := s.later 0
      exact ⟨0, by omega, h, by omega⟩
    | succ k ih =>
      intro hk
      by_cases hb : x ≤ s.G k
      · exact ih hb
      · have := s.growth k
        have := s.gap k
        exact ⟨k, by omega, by omega, hk⟩
  have := s.growth x
  have := s.gap x
  exact haux x (by omega)

/-- At the start y of the block active at x (or the last finished block)
the fill is at most a quarter. The two prefix lengths sum to at most y. -/
theorem cut (x : Nat) : 2 * s.F x ≤ x ∧
    ∃ y, y ≤ x ∧ 4 * s.F y ≤ y ∧ s.F x + s.F y ≤ y := by
  by_cases h : s.G 0 ≤ x
  · obtain ⟨i, hi, hl, hr⟩ := s.locate x h
    have := s.gap i
    have := s.growth i
    have := s.span i
    have := s.half i
    have fx : s.F x = s.total i + (min x (s.M (i+1)) - s.G i) := by
      unfold F
      rw [s.stable (i+1) x x (by omega) hr, part, s.full i x (by omega)]
    have fy : s.F (s.G i) = s.total i := by
      unfold F
      rw [s.stable i (s.G i) (s.G i) (by omega) (by omega), s.full i _ (by omega)]
    have := s.order i
    exact ⟨by omega, s.G i, hl, by omega, by omega⟩
  · have hx : s.F x = 0 := s.stable 0 x x (by omega) (by omega)
    have hz : s.F 0 = 0 := rfl
    exact ⟨by omega, 0, by omega, by omega, by omega⟩
end Schedule

private theorem impossible (x y z u v w r : Nat)
    (i0 : 52*y < 30*x) (i1 : 13*(x+z) < 30*y) (i2 : 13*(y+u) < 30*z)
    (i3 : 13*(z+v) < 30*u) (i4 : 13*(u+w) < 30*v) (i5 : 13*(v+r) < 30*w)
    (i6 : 13*w < 30*r) : False := by
  omega

/-- A low point occurs in every multiplicative window, including for
two schedules chosen independently and with arbitrary positive seeds. -/
theorem window (a b : Schedule) (n : Nat) (hn : 0 < n) :
    ∃ x, n ≤ x ∧ x ≤ 4374*n ∧ 60*(a.F x + b.F x) ≤ 41*x := by
  apply Classical.byContradiction
  intro bad
  let t := 4374*n
  have high (x : Nat) (l : n ≤ x) (u : x ≤ t) : 41*x < 60*(a.F x + b.F x) := by
    exact Nat.lt_of_not_ge (fun h => bad ⟨x,l,u,h⟩)
  have step (p q : Schedule)
      (h : ∀ x, n ≤ x → x ≤ t → 41*x < 60*(p.F x + q.F x))
      (x : Nat) (l : n ≤ x) (u : x ≤ t) (low : 4*p.F x ≤ x) :
      ∃ y, y ≤ x ∧ x ≤ 3*y ∧ 4*q.F y ≤ y ∧ 13*x < 30*q.F x ∧ q.F x + q.F y ≤ y := by
    obtain ⟨y, hy, hq, hc⟩ := (q.cut x).2
    have := h x l u
    exact ⟨y, hy, by omega, hq, by omega, hc⟩
  have rev (x : Nat) (l : n ≤ x) (u : x ≤ t) : 41*x < 60*(b.F x + a.F x) := by
    rw [Nat.add_comm]
    exact high x l u
  obtain ⟨x, xt, ax, sx⟩ := (a.cut t).2
  have start : 729*n ≤ x := by
    have h := high t (by unfold t; omega) (Nat.le_refl _)
    have h' := (b.cut t).1
    unfold t at *
    omega
  obtain ⟨y, yx, xy, by', hx, cx⟩ := step a b high x (by omega) xt ax
  obtain ⟨z, zy, yz, az, hy, cy⟩ := step b a rev y (by omega) (by omega) by'
  obtain ⟨u, uz, zu, bu, hz, cz⟩ := step a b high z (by omega) (by omega) az
  obtain ⟨v, vu, uv, av, hu, cu⟩ := step b a rev u (by omega) (by omega) bu
  obtain ⟨w, wv, vw, bw, hv, cv⟩ := step a b high v (by omega) (by omega) av
  obtain ⟨r, rw', wr, ar, hw, cw⟩ := step b a rev w (by omega) (by omega) bw
  have hr : 13*r < 30*b.F r := by
    have := high r (by omega) (by omega)
    omega
  have i0 : 52*y < 30*x := by have := a.mono yx; omega
  have i1 : 13*(x+z) < 30*y := by have := b.mono zy; omega
  have i2 : 13*(y+u) < 30*z := by have := a.mono uz; omega
  have i3 : 13*(z+v) < 30*u := by have := b.mono vu; omega
  have i4 : 13*(u+w) < 30*v := by have := a.mono wv; omega
  have i5 : 13*(v+r) < 30*w := by have := b.mono rw'; omega
  have i6 : 13*w < 30*r := by omega
  exact impossible x y z u v w r i0 i1 i2 i3 i4 i5 i6

#print axioms window
end TwoSchedules
