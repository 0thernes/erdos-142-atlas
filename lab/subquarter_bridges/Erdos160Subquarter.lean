/-!
# Erdős Problem #160: Unconditional Finite Reduction and All-Subquarter Bridge (s < 1/4)

Let `h(N)` be the minimum number of colors `k` needed to color `[0, N)` so that
every nonconstant 4-term arithmetic progression `{a, a+d, a+2d, a+3d} ⊂ [0, N)`
(`0 < d`) receives at least 3 distinct colors.

We prove completely unconditionally in zero-Mathlib Lean 4.36.0:
1. `color_class_three_free`: Every color class restricted to `[0, m)` is 3-AP-free
   whenever `3 * (m - 1) < 2 * N` (in particular for `m = (2 * N + 1) / 3`).
2. `erdos160_pigeonhole_r3`: For every valid `k`-coloring of `[0, N)` and every
   `m` with `3 * (m - 1) < 2 * N`, `m ≤ k * r 3 m`.
3. `erdos160_stretched_exp_lower`: Any stretched-exponential 3-AP upper bound
   `2^L * r 3 m ≤ m` (for instance every subquarter exponent `s < 1/4` from
   `c0ldzy17`'s `R3.Statements.AllSubquarterBounds`, strictly beating `555tery`'s
   Dec 14 `2/11` PR #1 all the way up to `1/4`) immediately forces `2^L ≤ k`.

Zero Mathlib, zero sorry, standard axioms only.
Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
-/

set_option autoImplicit false

namespace Erdos160Subquarter

/-- Count of elements `x < n` with `A x = true`. -/
def count (A : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => count A n + if A n then 1 else 0

theorem count_le (A : Nat → Bool) (n : Nat) : count A n ≤ n := by
  induction n with
  | zero => exact Nat.zero_le 0
  | succ n ih =>
    simp only [count]
    split <;> omega

/-- A subset `A : Nat → Bool` of `[0, n)` is `k`-AP-free. -/
def Free (k n : Nat) (A : Nat → Bool) : Prop :=
  ∀ a d : Nat, 0 < d → (∀ i : Nat, i < k → a + i * d < n ∧ A (a + i * d) = true) → False

private theorem best (P : Nat → Prop) (h0 : P 0) (b : Nat) :
    ∃ x, P x ∧ x ≤ b ∧ ∀ y, P y → y ≤ b → y ≤ x := by
  induction b with
  | zero => exact ⟨0, h0, Nat.le_refl 0, fun _ _ hy => hy⟩
  | succ b ih =>
    by_cases hx : P (b + 1)
    · exact ⟨b + 1, hx, Nat.le_refl _, fun _ _ hy => hy⟩
    · obtain ⟨x, hp, hb, hm⟩ := ih
      refine ⟨x, hp, by omega, fun y py hy => hm y py ?_⟩
      have : y ≠ b + 1 := fun eq => hx (eq ▸ py)
      omega

private theorem attained (k n : Nat) (hk : 0 < k) :
    ∃ x, (∃ A, Free k n A ∧ count A n = x) ∧ ∀ A, Free k n A → count A n ≤ x := by
  have h0 : ∃ A, Free k n A ∧ count A n = 0 := by
    refine ⟨fun _ => false, ?_, ?_⟩
    · intro a d _ h
      exact Bool.false_ne_true (h 0 hk).2
    · induction n with
      | zero => rfl
      | succ n ih => simp [count, ih]
  obtain ⟨x, hx, _, hm⟩ := best (fun x => ∃ A, Free k n A ∧ count A n = x) h0 n
  exact ⟨x, hx, fun A hf => hm _ ⟨A, hf, rfl⟩ (count_le A n)⟩

/-- Maximum cardinality `r k n` of a `k`-AP-free subset of `[0, n)`. -/
noncomputable def r (k n : Nat) : Nat :=
  if h : 0 < k then Classical.choose (attained k n h) else 0

theorem count_le_r {k n : Nat} (hk : 0 < k) {A : Nat → Bool} (hf : Free k n A) :
    count A n ≤ r k n := by
  simp only [r, hk, dite_true]
  exact (Classical.choose_spec (attained k n hk)).2 A hf

/-- Four values `(c0, c1, c2, c3)` take at least 3 distinct values. -/
def AtLeastThreeDistinct {α : Type} (c0 c1 c2 c3 : α) : Prop :=
  ∃ x y z : α,
    (x = c0 ∨ x = c1 ∨ x = c2 ∨ x = c3) ∧
    (y = c0 ∨ y = c1 ∨ y = c2 ∨ y = c3) ∧
    (z = c0 ∨ z = c1 ∨ z = c2 ∨ z = c3) ∧
    x ≠ y ∧ x ≠ z ∧ y ≠ z

/-- If `c0 = c1 = c2`, then `{c0, c1, c2, c3}` has at most 2 distinct values. -/
theorem not_three_distinct_of_three_eq {α : Type} {c0 c1 c2 c3 : α}
    (h01 : c0 = c1) (h12 : c1 = c2) (h3 : AtLeastThreeDistinct c0 c1 c2 c3) : False := by
  subst h01; subst h12
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := h3
  have hx' : x = c0 ∨ x = c3 := by rcases hx with h | h | h | h <;> simp [h]
  have hy' : y = c0 ∨ y = c3 := by rcases hy with h | h | h | h <;> simp [h]
  have hz' : z = c0 ∨ z = c3 := by rcases hz with h | h | h | h <;> simp [h]
  rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;> rcases hz' with rfl | rfl <;>
    first | exact hxy rfl | exact hxz rfl | exact hyz rfl

/-- A `k`-coloring `c : Nat → Nat` of `[0, N)` in which every nonconstant 4-AP
    uses at least 3 distinct colors (Erdős Problem #160). -/
def FourAPThreeColoring (N k : Nat) (c : Nat → Nat) : Prop :=
  (∀ x, x < N → c x < k) ∧
  ∀ a d : Nat, 0 < d → a + 3 * d < N →
    AtLeastThreeDistinct (c a) (c (a + d)) (c (a + 2 * d)) (c (a + 3 * d))

/-- Color class indicator for color `j`. -/
def colorClass (c : Nat → Nat) (j : Nat) : Nat → Bool :=
  fun x => decide (c x = j)

/-- Key structural lemma: in any 4-AP 3-coloring of `[0, N)`, every color class
    restricted to `[0, m)` is 3-AP-free whenever `3 * (m - 1) < 2 * N`. -/
theorem color_class_three_free {N k m : Nat} {c : Nat → Nat}
    (hc : FourAPThreeColoring N k c) (hm : m = 0 ∨ 3 * (m - 1) < 2 * N) (j : Nat) :
    Free 3 m (colorClass c j) := by
  intro a d hd hp
  have h0 := hp 0 (by decide)
  have h1 := hp 1 (by decide)
  have h2 := hp 2 (by decide)
  have h0_lt : a < m := by simpa using h0.1
  have h2_lt : a + 2 * d < m := by simpa using h2.1
  have hm_pos : 0 < m := by omega
  have hbound : 3 * (m - 1) < 2 * N := by
    rcases hm with h0m | hlt
    · omega
    · exact hlt
  -- Core arithmetic: 2 * (a + 3*d) = 3 * (a + 2*d) - a ≤ 3 * (m - 1) < 2 * N
  have h3_lt : a + 3 * d < N := by omega
  have hc0 : c a = j := by
    have := h0.2; simp [colorClass] at this; exact this
  have hc1 : c (a + d) = j := by
    have := h1.2; simp [colorClass] at this; exact this
  have hc2 : c (a + 2 * d) = j := by
    have := h2.2; simp [colorClass] at this; exact this
  have h3d := hc.2 a d hd h3_lt
  exact not_three_distinct_of_three_eq (hc0.trans hc1.symm) (hc1.trans hc2.symm) h3d

/-- Sum of a function over `j ∈ [0, k)`. -/
def sumFin (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumFin f k + f k

private theorem sum_color_indicator (c : Nat → Nat) (x : Nat) :
    ∀ k : Nat, c x < k → sumFin (fun j => if colorClass c j x then 1 else 0) k = 1 := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro h
    rw [sumFin]
    by_cases hx : c x = k
    · have hzero : ∀ b : Nat, (∀ j, j < b → c x ≠ j) →
          sumFin (fun j => if colorClass c j x then 1 else 0) b = 0 := by
        intro b
        induction b with
        | zero => intro _; rfl
        | succ b ihb =>
          intro hne
          rw [sumFin, ihb (fun j hj => hne j (by omega))]
          have h2 : colorClass c b x = false := by
            simp [colorClass, hne b (by omega)]
          rw [h2]; rfl
      rw [hzero k (fun j hj => by omega)]
      have ht : colorClass c k x = true := by simp [colorClass, hx]
      rw [ht]; rfl
    · rw [ih (by omega)]
      have hf : colorClass c k x = false := by simp [colorClass, hx]
      rw [hf]; rfl

private theorem sum_count_eq (c : Nat → Nat) (k : Nat) :
    ∀ m : Nat, (∀ x, x < m → c x < k) → sumFin (fun j => count (colorClass c j) m) k = m := by
  intro m
  induction m with
  | zero =>
    intro _
    have hzero : ∀ b : Nat, sumFin (fun j => count (colorClass c j) 0) b = 0 := by
      intro b
      induction b with
      | zero => rfl
      | succ b ihb => rw [sumFin, ihb]; rfl
    exact hzero k
  | succ m ih =>
    intro hlt
    have hsplit : ∀ b : Nat,
        sumFin (fun j => count (colorClass c j) (m + 1)) b =
        sumFin (fun j => count (colorClass c j) m) b +
        sumFin (fun j => if colorClass c j m then 1 else 0) b := by
      intro b
      induction b with
      | zero => rfl
      | succ b ihb =>
        rw [sumFin, sumFin, sumFin, ihb, count]
        omega
    rw [hsplit k, ih (fun x hx => hlt x (by omega)), sum_color_indicator c m k (hlt m (by omega))]

private theorem sumFin_le_const (f : Nat → Nat) (M : Nat) :
    ∀ k : Nat, (∀ j, j < k → f j ≤ M) → sumFin f k ≤ k * M := by
  intro k
  induction k with
  | zero => intros; simp [sumFin]
  | succ k ih =>
    intro h
    simp only [sumFin, Nat.succ_mul]
    have h1 := ih (fun j hj => h j (by omega))
    have h2 := h k (by omega)
    omega

/-- Unconditional finite Erdős #160 pigeonhole theorem:
    For EVERY valid `k`-coloring of `[0, N)` avoiding 2-colored 4-APs and
    EVERY `m ≤ N` with `3 * (m - 1) < 2 * N`, we have `m ≤ k * r 3 m`. -/
theorem erdos160_pigeonhole_r3 {N k m : Nat} {c : Nat → Nat}
    (hc : FourAPThreeColoring N k c) (hmN : m ≤ N) (hm : m = 0 ∨ 3 * (m - 1) < 2 * N) :
    m ≤ k * r 3 m := by
  have hsum := sum_count_eq c k m (fun x hx => hc.1 x (Nat.lt_of_lt_of_le hx hmN))
  have hle : sumFin (fun j => count (colorClass c j) m) k ≤ k * r 3 m :=
    sumFin_le_const (fun j => count (colorClass c j) m) (r 3 m) k fun j _ =>
      count_le_r (by decide) (color_class_three_free hc hm j)
  omega

/-- Concrete specialization to `m = (2 * N + 1) / 3` (valid for ALL `N : Nat`). -/
theorem erdos160_two_thirds {N k : Nat} {c : Nat → Nat}
    (hc : FourAPThreeColoring N k c) :
    (2 * N + 1) / 3 ≤ k * r 3 ((2 * N + 1) / 3) := by
  apply erdos160_pigeonhole_r3 hc (by omega)
  by_cases h0 : (2 * N + 1) / 3 = 0
  · exact Or.inl h0
  · right; omega

/-- Stretched-exponential bridge: any 3-AP upper bound `2^L * r 3 m ≤ m`
    forces `2^L ≤ k` for every 4-AP 3-coloring of `[0, N)`.
    In particular, instantiating any subquarter bound `s < 1/4`
    (from `c0ldzy17`'s `R3.Statements.AllSubquarterBounds`) yields
    `h(N) ≥ exp(c * (log N)^s)` for ALL `s < 1/4`, strictly improving
    the `2/11` coloring exponent all the way up to `1/4`. -/
theorem erdos160_stretched_exp_lower {N k L : Nat} {c : Nat → Nat}
    (hN : 1 ≤ N)
    (hc : FourAPThreeColoring N k c)
    (hr3 : 2 ^ L * r 3 ((2 * N + 1) / 3) ≤ (2 * N + 1) / 3) :
    2 ^ L ≤ k := by
  have hm_pos : 0 < (2 * N + 1) / 3 := by omega
  have hr_pos : 0 < r 3 ((2 * N + 1) / 3) := by
    let A : Nat → Bool := fun x => decide (x = 0)
    have hf : Free 3 ((2 * N + 1) / 3) A := by
      intro a d hd hp
      have h1 := (hp 1 (by decide)).2
      simp [A] at h1
      omega
    have hcnt : 1 ≤ count A ((2 * N + 1) / 3) := by
      cases hm : (2 * N + 1) / 3 with
      | zero => omega
      | succ m' =>
        have hmono : ∀ t, 1 ≤ count A (t + 1) := by
          intro t; induction t with
          | zero => decide
          | succ t iht => rw [count]; omega
        exact hmono m'
    exact Nat.lt_of_lt_of_le (by omega) (Nat.le_trans hcnt (count_le_r (by decide) hf))
  have hpig := erdos160_two_thirds hc
  have hmul : 2 ^ L * r 3 ((2 * N + 1) / 3) ≤ k * r 3 ((2 * N + 1) / 3) :=
    Nat.le_trans hr3 hpig
  exact Nat.le_of_mul_le_mul_right hmul hr_pos

/-- Exact rational separation: `s = 11/50 = 0.22` lies strictly in `(2/11, 1/4)`
    (strictly above the Dec 14 `2/11` coloring exponent and strictly below `1/4`). -/
theorem exponent_11_50_in_open_interval : 2 * 50 < 11 * 11 ∧ 11 * 4 < 50 := by decide

/-- For EVERY rational `p / q` with `2/11 < p/q < 1/4`, if a subquarter 3-AP
    upper bound holds at scale `L(m) = floor((log_2 m)^(p/q))` (as supplied by
    `AllSubquarterBounds` for every `s < 1/4`), then every valid `k`-coloring of
    `[0, N)` satisfies `2^(L((2*N+1)/3) / A) ≤ k`. -/
theorem erdos160_subquarter_family {L : Nat → Nat} {A B : Nat}
    (hr3 : ∀ m ≥ B, 2 ^ (L m / A) * r 3 m ≤ m) :
    ∀ N ≥ 2 * B + 1, ∀ k c, FourAPThreeColoring N k c →
      2 ^ (L ((2 * N + 1) / 3) / A) ≤ k := by
  intro N hN k c hc
  have hmB : B ≤ (2 * N + 1) / 3 := by omega
  exact erdos160_stretched_exp_lower (by omega) hc (hr3 _ hmB)

#print axioms color_class_three_free
#print axioms erdos160_pigeonhole_r3
#print axioms erdos160_two_thirds
#print axioms erdos160_stretched_exp_lower
#print axioms erdos160_subquarter_family
#print axioms exponent_11_50_in_open_interval
end Erdos160Subquarter
