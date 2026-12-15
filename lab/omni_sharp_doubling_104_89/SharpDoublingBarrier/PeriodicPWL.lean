/-!
# Generic Constructive Simplex Engine for Periodic Piecewise-Linear Doubling Barriers

Given a half-period mesh resolution `M > 0` (full period `P = 2 * M`), linear slope `A > 0`,
and periodic knot values `G : Nat → Nat` satisfying `G 0 = 0` and `G P = 0`, we define for
every denominator `d > 0` and every `x : Nat`:
  * `extra d u := (d - r) * G q + r * G (q + 1)`, where `M * u = q * d + r` (`r < d`),
  * `F d x := A * (M * x) + extra d (x % (2 * d))`.

Every global inequality (`mono`, `sub`, `glue`, global linear upper bound, and exact 1D
Stanley product lifts `b * F d x ≤ F d (q * x)`) is proved for **all** `d > 0` and **all**
`x, y : Nat` by exact nonnegative integer simplex decompositions reducing to finite `Bool`
checks verifiable by kernel `decide` (zero `Mathlib`, zero `Classical.choice`, zero `sorry`,
zero `native_decide`).
-/

namespace SharpDoublingBarrier

structure Profile where
  M : Nat
  A : Nat
  G : Nat → Nat
  hM : 0 < M
  hG0 : G 0 = 0
  hGP : G (2 * M) = 0

namespace Profile

/-- Full period `P = 2 * M`. -/
abbrev P (p : Profile) : Nat := 2 * p.M

theorem hP_pos (p : Profile) : 0 < p.P := by
  have := p.hM
  unfold P
  omega

/-- Value of `G` modulo `P = 2 * M`. -/
def Gmod (p : Profile) (i : Nat) : Nat := p.G (i % p.P)

theorem Gmod_eq_G (p : Profile) {i : Nat} (hi : i ≤ p.P) : p.Gmod i = p.G i := by
  unfold Gmod
  by_cases hlt : i < p.P
  · rw [Nat.mod_eq_of_lt hlt]
  · have heq : i = p.P := by omega
    subst heq
    rw [Nat.mod_self, p.hG0, p.hGP]

theorem Gmod_add_P (p : Profile) (i : Nat) : p.Gmod (i + p.P) = p.Gmod i := by
  unfold Gmod
  rw [Nat.add_mod_right]

theorem Gmod_mod (p : Profile) (i : Nat) : p.Gmod (i % p.P) = p.Gmod i := by
  unfold Gmod
  rw [Nat.mod_mod]

/-- Piecewise-linear periodic part evaluated on `u` (intended `u < 2 * d`). -/
def extra (p : Profile) (d u : Nat) : Nat :=
  let q := (p.M * u) / d
  let r := (p.M * u) % d
  (d - r) * p.Gmod q + r * p.Gmod (q + 1)

/-- The global barrier function `F d x = A * M * x + extra d (x % (2*d))`. -/
def F (p : Profile) (d x : Nat) : Nat :=
  p.A * (p.M * x) + p.extra d (x % (2 * d))

theorem extra_zero (p : Profile) (d : Nat) : p.extra d 0 = 0 := by
  unfold extra
  simp only [Nat.mul_zero, Nat.zero_div, Nat.zero_mod, Nat.sub_zero, Nat.zero_mul, Nat.add_zero]
  rw [p.Gmod_eq_G (Nat.zero_le _), p.hG0, Nat.mul_zero]

theorem extra_d (p : Profile) (d : Nat) (hd : 0 < d) : p.extra d d = d * p.G p.M := by
  unfold extra
  dsimp only
  have hdiv : (p.M * d) / d = p.M := Nat.mul_div_cancel p.M hd
  have hmod : (p.M * d) % d = 0 := Nat.mul_mod_left p.M d
  rw [hdiv, hmod, Nat.sub_zero, Nat.zero_mul, Nat.add_zero]
  rw [p.Gmod_eq_G (by unfold P; omega)]

theorem F_zero (p : Profile) (d : Nat) : p.F d 0 = 0 := by
  unfold F
  rw [Nat.zero_mod, p.extra_zero d]
  omega

theorem F_d (p : Profile) (d : Nat) (hd : 0 < d) :
    p.F d d = (p.A * p.M + p.G p.M) * d := by
  unfold F
  rw [Nat.mod_eq_of_lt (by omega : d < 2 * d), p.extra_d d hd]
  rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm d (p.G p.M)]

theorem F_2d (p : Profile) (d : Nat) :
    p.F d (2 * d) = (2 * p.A * p.M) * d := by
  unfold F
  rw [Nat.mod_self, p.extra_zero d, Nat.add_zero]
  have : p.A * (p.M * (2 * d)) = 2 * p.A * p.M * d := by
    rw [Nat.mul_left_comm p.M 2 d, Nat.mul_left_comm p.A 2 (p.M * d)]
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  exact this

/-- Linear representation of `extra d u` at any `u` satisfying `M * u = q * d + r` with `r < d`. -/
theorem extra_eq (p : Profile) {d u q r : Nat} (hr : r < d) (heq : p.M * u = q * d + r) :
    p.extra d u = (d - r) * p.Gmod q + r * p.Gmod (q + 1) := by
  unfold extra
  have hdiv : (p.M * u) / d = q := by
    rw [heq, Nat.add_comm, Nat.mul_comm q d, Nat.add_mul_div_left _ _ (by omega : 0 < d),
        Nat.div_eq_of_lt hr, Nat.zero_add]
  have hmod : (p.M * u) % d = r := by
    rw [heq, Nat.add_comm, Nat.mul_comm q d, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  rw [hdiv, hmod]

/-- Periodicity of `extra` in `u` modulo `2 * d`: `extra d (u + 2 * d) = extra d u`. -/
theorem extra_add_2d (p : Profile) {d u : Nat} (hd : 0 < d) :
    p.extra d (u + 2 * d) = p.extra d u := by
  let q := (p.M * u) / d
  let r := (p.M * u) % d
  have hr : r < d := Nat.mod_lt _ hd
  have hq : p.M * u = q * d + r := by
    have := Nat.div_add_mod (p.M * u) d
    rw [Nat.mul_comm d q] at this
    exact this.symm
  have heq : p.M * (u + 2 * d) = (q + p.P) * d + r := by
    unfold P
    rw [Nat.mul_add, hq, Nat.add_mul]
    have h1 : p.M * (2 * d) = 2 * p.M * d := by
      rw [← Nat.mul_assoc, Nat.mul_comm p.M 2]
    omega
  rw [p.extra_eq hr heq, p.extra_eq hr hq]
  have h1 : p.Gmod (q + p.P) = p.Gmod q := p.Gmod_add_P q
  have h2 : p.Gmod (q + p.P + 1) = p.Gmod (q + 1) := by
    rw [show q + p.P + 1 = (q + 1) + p.P by omega]
    exact p.Gmod_add_P (q + 1)
  rw [h1, h2]

theorem extra_mod_2d (p : Profile) {d : Nat} (hd : 0 < d) (u : Nat) :
    p.extra d (u % (2 * d)) = p.extra d u := by
  have h := Nat.div_add_mod u (2 * d)
  have hiter : ∀ k v, p.extra d (v + k * (2 * d)) = p.extra d v := by
    intro k
    induction k with
    | zero => intro v; simp
    | succ k ih =>
      intro v
      rw [Nat.succ_mul, ← Nat.add_assoc, p.extra_add_2d hd, ih]
  have heq : u = u % (2 * d) + (u / (2 * d)) * (2 * d) := by
    rw [Nat.mul_comm (u / (2 * d)) (2 * d), Nat.add_comm]
    exact h.symm
  have hfin := hiter (u / (2 * d)) (u % (2 * d))
  rw [← heq] at hfin
  exact hfin.symm

theorem F_eq_unmod (p : Profile) {d : Nat} (hd : 0 < d) (x : Nat) :
    p.F d x = p.A * (p.M * x) + p.extra d x := by
  unfold F
  rw [p.extra_mod_2d hd]

/-! ### 1. Monotonicity -/

/-- Step monotonicity on the PWL grid: `Gmod q ≤ A + Gmod (q + 1)` implies
    `A * (q1 * d + r1) + extra(q1, r1) ≤ A * (q2 * d + r2) + extra(q2, r2)` whenever
    `q1 * d + r1 ≤ q2 * d + r2`. -/
theorem mono_aux (p : Profile)
    (hmono : ∀ q, q < p.P → p.Gmod q ≤ p.A + p.Gmod (q + 1))
    {d : Nat} (hd : 0 < d) :
    ∀ n : Nat,
      let q := n / d
      let r := n % d
      let q' := (n + 1) / d
      let r' := (n + 1) % d
      p.A * n + ((d - r) * p.Gmod q + r * p.Gmod (q + 1)) ≤
        p.A * (n + 1) + ((d - r') * p.Gmod q' + r' * p.Gmod (q' + 1)) := by
  intro n
  have hstep : ∀ q, p.Gmod q ≤ p.A + p.Gmod (q + 1) := by
    intro q
    have h1 := hmono (q % p.P) (Nat.mod_lt q p.hP_pos)
    have he1 : p.Gmod (q % p.P) = p.Gmod q := p.Gmod_mod q
    have he2 : p.Gmod (q % p.P + 1) = p.Gmod (q + 1) := by
      unfold Gmod
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [he1, he2] at h1
    exact h1
  let q := n / d
  let r := n % d
  have hr : r < d := Nat.mod_lt n hd
  have hdm : n = q * d + r := by
    have := Nat.div_add_mod n d
    rw [Nat.mul_comm d q] at this
    exact this.symm
  have hs := hstep q
  by_cases hlast : r + 1 < d
  · have hq' : (n + 1) / d = q := by
      have : n + 1 = q * d + (r + 1) := by omega
      rw [this, Nat.add_comm, Nat.mul_comm q d, Nat.add_mul_div_left _ _ hd,
          Nat.div_eq_of_lt hlast, Nat.zero_add]
    have hr' : (n + 1) % d = r + 1 := by
      have : n + 1 = q * d + (r + 1) := by omega
      rw [this, Nat.add_comm, Nat.mul_comm q d, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hlast]
    dsimp only
    rw [hq', hr']
    have hsub : d - r = (d - (r + 1)) + 1 := by omega
    change p.A * n + ((d - r) * p.Gmod q + r * p.Gmod (q + 1)) ≤
      p.A * (n + 1) + ((d - (r + 1)) * p.Gmod q + (r + 1) * p.Gmod (q + 1))
    rw [hsub, Nat.add_mul, Nat.one_mul, Nat.add_mul r 1, Nat.one_mul, Nat.mul_add p.A n 1, Nat.mul_one]
    omega
  · have hr1 : r + 1 = d := by omega
    have hq' : (n + 1) / d = q + 1 := by
      have : n + 1 = (q + 1) * d := by rw [Nat.succ_mul]; omega
      rw [this, Nat.mul_div_cancel _ hd]
    have hr' : (n + 1) % d = 0 := by
      have : n + 1 = (q + 1) * d := by rw [Nat.succ_mul]; omega
      rw [this, Nat.mul_mod_left]
    dsimp only
    rw [hq', hr']
    have hsub : d - r = 1 := by omega
    change p.A * n + ((d - r) * p.Gmod q + r * p.Gmod (q + 1)) ≤
      p.A * (n + 1) + ((d - 0) * p.Gmod (q + 1) + 0 * p.Gmod (q + 1 + 1))
    rw [hsub, Nat.one_mul, Nat.sub_zero, Nat.zero_mul, Nat.add_zero, Nat.mul_add p.A n 1, Nat.mul_one]
    have hd_eq : d * p.Gmod (q + 1) = p.Gmod (q + 1) + r * p.Gmod (q + 1) := by
      rw [show d = 1 + r by omega, Nat.add_mul 1 r, Nat.one_mul]
    rw [hd_eq]
    omega

theorem mono (p : Profile)
    (hmono : ∀ q, q < p.P → p.Gmod q ≤ p.A + p.Gmod (q + 1))
    {d x y : Nat} (hd : 0 < d) (hxy : x ≤ y) :
    p.F d x ≤ p.F d y := by
  rw [p.F_eq_unmod hd, p.F_eq_unmod hd]
  unfold extra
  have hle : p.M * x ≤ p.M * y := Nat.mul_le_mul_left p.M hxy
  have hgen : ∀ a b, a ≤ b →
      p.A * a + ((d - a % d) * p.Gmod (a / d) + a % d * p.Gmod (a / d + 1)) ≤
      p.A * b + ((d - b % d) * p.Gmod (b / d) + b % d * p.Gmod (b / d + 1)) := by
    intro a b hab
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this
      exact Nat.le_refl _
    | succ b ih =>
      by_cases h : a ≤ b
      · exact Nat.le_trans (ih h) (p.mono_aux hmono hd b)
      · have : a = b + 1 := by omega
        subst this
        exact Nat.le_refl _
  exact hgen (p.M * x) (p.M * y) hle

/-! ### 2. Subadditivity -/

theorem sub (p : Profile)
    (hsub : ∀ i j, i < p.P → j < p.P → p.Gmod (i + j) ≤ p.Gmod i + p.Gmod j)
    {d : Nat} (hd : 0 < d) (x y : Nat) :
    p.F d (x + y) ≤ p.F d x + p.F d y := by
  have hsubAll : ∀ i j, p.Gmod (i + j) ≤ p.Gmod i + p.Gmod j := by
    intro i j
    have h := hsub (i % p.P) (j % p.P) (Nat.mod_lt i p.hP_pos) (Nat.mod_lt j p.hP_pos)
    have h1 : p.Gmod (i % p.P) = p.Gmod i := p.Gmod_mod i
    have h2 : p.Gmod (j % p.P) = p.Gmod j := p.Gmod_mod j
    have h3 : p.Gmod (i % p.P + j % p.P) = p.Gmod (i + j) := by
      unfold Gmod
      rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1, h2, h3] at h
    exact h
  rw [p.F_eq_unmod hd, p.F_eq_unmod hd, p.F_eq_unmod hd]
  have hlin : p.A * (p.M * (x + y)) = p.A * (p.M * x) + p.A * (p.M * y) := by
    rw [Nat.mul_add, Nat.mul_add]
  rw [hlin]
  suffices hex : p.extra d (x + y) ≤ p.extra d x + p.extra d y by omega
  let q1 := (p.M * x) / d
  let r1 := (p.M * x) % d
  let q2 := (p.M * y) / d
  let r2 := (p.M * y) % d
  have hr1 : r1 < d := Nat.mod_lt _ hd
  have hr2 : r2 < d := Nat.mod_lt _ hd
  have h1 : p.M * x = q1 * d + r1 := by
    have := Nat.div_add_mod (p.M * x) d; rw [Nat.mul_comm d q1] at this; exact this.symm
  have h2 : p.M * y = q2 * d + r2 := by
    have := Nat.div_add_mod (p.M * y) d; rw [Nat.mul_comm d q2] at this; exact this.symm
  rw [p.extra_eq hr1 h1, p.extra_eq hr2 h2]
  by_cases hsum : r1 + r2 < d
  · have hxy : p.M * (x + y) = (q1 + q2) * d + (r1 + r2) := by
      rw [Nat.mul_add, h1, h2, Nat.add_mul]; omega
    rw [p.extra_eq hsum hxy]
    have v00 := Nat.mul_le_mul_left (d - (r1 + r2)) (hsubAll q1 q2)
    have v10 := Nat.mul_le_mul_left r1 (hsubAll (q1 + 1) q2)
    have v01 := Nat.mul_le_mul_left r2 (hsubAll q1 (q2 + 1))
    rw [show q1 + 1 + q2 = q1 + q2 + 1 by omega] at v10
    rw [show q1 + (q2 + 1) = q1 + q2 + 1 by omega] at v01
    have hcomb := Nat.add_le_add (Nat.add_le_add v00 v10) v01
    have hL : (d - (r1 + r2)) * p.Gmod (q1 + q2) + r1 * p.Gmod (q1 + q2 + 1) +
        r2 * p.Gmod (q1 + q2 + 1) =
        (d - (r1 + r2)) * p.Gmod (q1 + q2) + (r1 + r2) * p.Gmod (q1 + q2 + 1) := by
      rw [Nat.add_assoc, ← Nat.add_mul]
    have hR : (d - (r1 + r2)) * (p.Gmod q1 + p.Gmod q2) +
        r1 * (p.Gmod (q1 + 1) + p.Gmod q2) +
        r2 * (p.Gmod q1 + p.Gmod (q2 + 1)) =
        (d - r1) * p.Gmod q1 + r1 * p.Gmod (q1 + 1) +
        ((d - r2) * p.Gmod q2 + r2 * p.Gmod (q2 + 1)) := by
      simp only [Nat.mul_add]
      have ha : d - (r1 + r2) + r2 = d - r1 := by omega
      have hb : d - (r1 + r2) + r1 = d - r2 := by omega
      have hq1 : (d - (r1 + r2)) * p.Gmod q1 + r2 * p.Gmod q1 = (d - r1) * p.Gmod q1 := by
        rw [← Nat.add_mul, ha]
      have hq2 : (d - (r1 + r2)) * p.Gmod q2 + r1 * p.Gmod q2 = (d - r2) * p.Gmod q2 := by
        rw [← Nat.add_mul, hb]
      omega
    omega
  · let s := r1 + r2 - d
    have hs : s < d := by omega
    have hxy : p.M * (x + y) = (q1 + q2 + 1) * d + s := by
      rw [Nat.mul_add, h1, h2, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
    rw [p.extra_eq hs hxy]
    have v10 := Nat.mul_le_mul_left (d - r2) (hsubAll (q1 + 1) q2)
    have v01 := Nat.mul_le_mul_left (d - r1) (hsubAll q1 (q2 + 1))
    have v11 := Nat.mul_le_mul_left s (hsubAll (q1 + 1) (q2 + 1))
    rw [show q1 + 1 + q2 = q1 + q2 + 1 by omega] at v10
    rw [show q1 + (q2 + 1) = q1 + q2 + 1 by omega] at v01
    rw [show q1 + 1 + (q2 + 1) = q1 + q2 + 1 + 1 by omega] at v11
    have hcomb := Nat.add_le_add (Nat.add_le_add v10 v01) v11
    have hL : (d - r2) * p.Gmod (q1 + q2 + 1) + (d - r1) * p.Gmod (q1 + q2 + 1) +
        s * p.Gmod (q1 + q2 + 1 + 1) =
        (d - s) * p.Gmod (q1 + q2 + 1) + s * p.Gmod (q1 + q2 + 1 + 1) := by
      rw [← Nat.add_mul, show (d - r2) + (d - r1) = d - s by omega]
    have hR : (d - r2) * (p.Gmod (q1 + 1) + p.Gmod q2) +
        (d - r1) * (p.Gmod q1 + p.Gmod (q2 + 1)) +
        s * (p.Gmod (q1 + 1) + p.Gmod (q2 + 1)) =
        (d - r1) * p.Gmod q1 + r1 * p.Gmod (q1 + 1) +
        ((d - r2) * p.Gmod q2 + r2 * p.Gmod (q2 + 1)) := by
      simp only [Nat.mul_add]
      have ha : (d - r2) + s = r1 := by omega
      have hb : (d - r1) + s = r2 := by omega
      have hq1 : (d - r2) * p.Gmod (q1 + 1) + s * p.Gmod (q1 + 1) = r1 * p.Gmod (q1 + 1) := by
        rw [← Nat.add_mul, ha]
      have hq2 : (d - r1) * p.Gmod (q2 + 1) + s * p.Gmod (q2 + 1) = r2 * p.Gmod (q2 + 1) := by
        rw [← Nat.add_mul, hb]
      omega
    omega

/-! ### 3. Gluing Inequality `F d x + F d y ≤ F d (2*x + y)` for `y ≤ x` -/

/-- Exact finite vertex conditions for `glue` on a profile `p`. -/
structure GlueCert (p : Profile) : Prop where
  /-- Case 1a (`q1 > q2`, `s = 0`): integer vertices of `[q1, q1+1] × [q2, q2+1]`. -/
  int_gt : ∀ q1 q2, q2 < q1 → q1 < p.P →
    p.Gmod q1 + p.Gmod q2 ≤ p.A * q1 + p.Gmod (2 * q1 + q2) ∧
    p.Gmod (q1 + 1) + p.Gmod q2 ≤ p.A * (q1 + 1) + p.Gmod (2 * (q1 + 1) + q2) ∧
    p.Gmod q1 + p.Gmod (q2 + 1) ≤ p.A * q1 + p.Gmod (2 * q1 + q2 + 1) ∧
    p.Gmod (q1 + 1) + p.Gmod (q2 + 1) ≤ p.A * (q1 + 1) + p.Gmod (2 * (q1 + 1) + q2 + 1)
  /-- Case 1a (`q1 > q2`, `s = 0`): half-integer vertices `(q1 + 1/2, q2)` and `(q1 + 1/2, q2 + 1)`. -/
  half_gt : ∀ q1 q2, q2 < q1 → q1 < p.P →
    (p.Gmod q1 + p.Gmod (q1 + 1)) + 2 * p.Gmod q2 ≤
      p.A * (2 * q1 + 1) + 2 * p.Gmod (2 * q1 + q2 + 1) ∧
    (p.Gmod q1 + p.Gmod (q1 + 1)) + 2 * p.Gmod (q2 + 1) ≤
      p.A * (2 * q1 + 1) + 2 * p.Gmod (2 * q1 + q2 + 2)
  /-- Case 2 (`q1 ≤ q2`, shift `s = P`): integer vertices of `[q1, q1+1] × [q2, q2+1]`. -/
  int_le : ∀ q1 q2, q1 ≤ q2 → q2 < p.P →
    p.Gmod q1 + p.Gmod q2 ≤ p.A * (p.P + q1) + p.Gmod (2 * q1 + q2) ∧
    p.Gmod (q1 + 1) + p.Gmod q2 ≤ p.A * (p.P + q1 + 1) + p.Gmod (2 * (q1 + 1) + q2) ∧
    p.Gmod q1 + p.Gmod (q2 + 1) ≤ p.A * (p.P + q1) + p.Gmod (2 * q1 + q2 + 1) ∧
    p.Gmod (q1 + 1) + p.Gmod (q2 + 1) ≤ p.A * (p.P + q1 + 1) + p.Gmod (2 * (q1 + 1) + q2 + 1)
  /-- Case 2 (`q1 ≤ q2`, shift `s = P`): half-integer vertices `(q1 + 1/2, q2)` and `(q1 + 1/2, q2 + 1)`. -/
  half_le : ∀ q1 q2, q1 ≤ q2 → q2 < p.P →
    (p.Gmod q1 + p.Gmod (q1 + 1)) + 2 * p.Gmod q2 ≤
      p.A * (2 * (p.P + q1) + 1) + 2 * p.Gmod (2 * q1 + q2 + 1) ∧
    (p.Gmod q1 + p.Gmod (q1 + 1)) + 2 * p.Gmod (q2 + 1) ≤
      p.A * (2 * (p.P + q1) + 1) + 2 * p.Gmod (2 * q1 + q2 + 2)
  /-- Case 1b (`q1 = q2`, lower triangle `r2 ≤ r1`, `s = 0`): all 6 vertices including `(q+1/3, q+1/3)` and `(q+2/3, q+2/3)`. -/
  diag : ∀ q, q < p.P →
    p.Gmod q + p.Gmod q ≤ p.A * q + p.Gmod (3 * q) ∧
    (p.Gmod q + p.Gmod (q + 1)) + 2 * p.Gmod q ≤ p.A * (2 * q + 1) + 2 * p.Gmod (3 * q + 1) ∧
    p.Gmod (q + 1) + p.Gmod q ≤ p.A * (q + 1) + p.Gmod (3 * q + 2) ∧
    p.Gmod (q + 1) + p.Gmod (q + 1) ≤ p.A * (q + 1) + p.Gmod (3 * q + 3) ∧
    2 * (2 * p.Gmod q + p.Gmod (q + 1)) ≤ p.A * (3 * q + 1) + 3 * p.Gmod (3 * q + 1) ∧
    2 * (p.Gmod q + 2 * p.Gmod (q + 1)) ≤ p.A * (3 * q + 2) + 3 * p.Gmod (3 * q + 2)

/-- Bare-`Nat` algebraic simplex engine for any full square `[0, d]²`. -/
private theorem glue_square_alg {A S d r1 r2 g10 g11 g20 g21 f0 f1 f2 f3 : Nat}
    (_hd : 0 < d) (hr1 : r1 < d) (hr2 : r2 < d)
    (v00 : g10 + g20 ≤ A * S + f0)
    (v10 : g11 + g20 ≤ A * (S + 1) + f2)
    (v01 : g10 + g21 ≤ A * S + f1)
    (v11 : g11 + g21 ≤ A * (S + 1) + f3)
    (vh0 : (g10 + g11) + 2 * g20 ≤ A * (2 * S + 1) + 2 * f1)
    (vh1 : (g10 + g11) + 2 * g21 ≤ A * (2 * S + 1) + 2 * f2) :
    ((d - r1) * g10 + r1 * g11) + ((d - r2) * g20 + r2 * g21) ≤
      A * (S * d + r1) +
        if 2 * r1 + r2 < d then (d - (2 * r1 + r2)) * f0 + (2 * r1 + r2) * f1
        else if 2 * r1 + r2 < 2 * d then (d - (2 * r1 + r2 - d)) * f1 + (2 * r1 + r2 - d) * f2
        else (d - (2 * r1 + r2 - 2 * d)) * f2 + (2 * r1 + r2 - 2 * d) * f3 := by
  by_cases h1 : 2 * r1 + r2 < d
  · rw [ite_eq_left h1]
    have w1 := Nat.mul_le_mul_left (d - (2 * r1 + r2)) v00
    have w2 := Nat.mul_le_mul_left r1 vh0
    have w3 := Nat.mul_le_mul_left r2 v01
    have hsum := Nat.add_le_add (Nat.add_le_add w1 w2) w3
    have hL : (d - (2 * r1 + r2)) * (g10 + g20) + r1 * (g10 + g11 + 2 * g20) + r2 * (g10 + g21) =
        ((d - r1) * g10 + r1 * g11) + ((d - r2) * g20 + r2 * g21) := by
      simp only [Nat.mul_add]
      have ha : (d - (2 * r1 + r2)) * g10 + r1 * g10 + r2 * g10 = (d - r1) * g10 := by
        rw [← Nat.add_mul, ← Nat.add_mul, show d - (2 * r1 + r2) + r1 + r2 = d - r1 by omega]
      have hb : (d - (2 * r1 + r2)) * g20 + r1 * (2 * g20) = (d - r2) * g20 := by
        rw [← Nat.mul_assoc r1 2 g20, ← Nat.add_mul, show d - (2 * r1 + r2) + r1 * 2 = d - r2 by omega]
      omega
    have hR : (d - (2 * r1 + r2)) * (A * S + f0) + r1 * (A * (2 * S + 1) + 2 * f1) + r2 * (A * S + f1) =
        A * (S * d + r1) + ((d - (2 * r1 + r2)) * f0 + (2 * r1 + r2) * f1) := by
      simp only [Nat.mul_add]
      have ha : (d - (2 * r1 + r2)) * (A * S) + r1 * (A * (2 * S)) + r1 * (A * 1) + r2 * (A * S) =
          A * (S * d) + A * r1 := by
        have h2s : r1 * (A * (2 * S)) = (2 * r1) * (A * S) := by
          rw [show A * (2 * S) = 2 * (A * S) by rw [Nat.mul_left_comm], ← Nat.mul_assoc, Nat.mul_comm r1 2]
        rw [h2s, Nat.mul_one]
        have htot : (d - (2 * r1 + r2)) * (A * S) + (2 * r1) * (A * S) + r2 * (A * S) = d * (A * S) := by
          rw [← Nat.add_mul, ← Nat.add_mul, show d - (2 * r1 + r2) + 2 * r1 + r2 = d by omega]
        have hda : d * (A * S) = A * (S * d) := by ac_rfl
        have hra : r1 * A = A * r1 := Nat.mul_comm r1 A
        omega
      have hf : r1 * (2 * f1) + r2 * f1 = (2 * r1 + r2) * f1 := by
        rw [← Nat.mul_assoc r1 2 f1, Nat.mul_comm r1 2, ← Nat.add_mul]
      omega
    rw [hL, hR] at hsum
    exact hsum
  · rw [ite_eq_right h1]
    by_cases h2 : 2 * r1 + r2 < 2 * d
    · rw [ite_eq_left h2]
      generalize ht : 2 * r1 + r2 - d = t
      have ht_eq : t + d = 2 * r1 + r2 := by omega
      by_cases hmid : 2 * r1 ≤ d
      · have w1 := Nat.mul_le_mul_left (2 * (d - 2 * r1)) v01
        have w2 := Nat.mul_le_mul_left (d - r2) vh0
        have w3 := Nat.mul_le_mul_left t vh1
        have hsum := Nat.add_le_add (Nat.add_le_add w1 w2) w3
        have hL : 2 * (d - 2 * r1) * (g10 + g21) + (d - r2) * (g10 + g11 + 2 * g20) +
            t * (g10 + g11 + 2 * g21) =
            2 * (((d - r1) * g10 + r1 * g11) + ((d - r2) * g20 + r2 * g21)) := by
          simp only [Nat.mul_add]
          have c10 : 2 * (d - 2 * r1) * g10 + (d - r2) * g10 + t * g10 = 2 * ((d - r1) * g10) := by
            rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.mul_assoc 2 (d - r1) g10]; congr 1; omega
          have c11 : (d - r2) * g11 + t * g11 = 2 * (r1 * g11) := by
            rw [← Nat.add_mul, ← Nat.mul_assoc 2 r1 g11]; congr 1; omega
          have c20 : (d - r2) * (2 * g20) = 2 * ((d - r2) * g20) := by ac_rfl
          have c21 : 2 * (d - 2 * r1) * g21 + t * (2 * g21) = 2 * (r2 * g21) := by
            rw [← Nat.mul_assoc t 2 g21, Nat.mul_comm t 2, ← Nat.add_mul, ← Nat.mul_assoc 2 r2 g21]
            congr 1; omega
          omega
        have hR : 2 * (d - 2 * r1) * (A * S + f1) + (d - r2) * (A * (2 * S + 1) + 2 * f1) +
            t * (A * (2 * S + 1) + 2 * f2) =
            2 * (A * (S * d + r1) + ((d - t) * f1 + t * f2)) := by
          simp only [Nat.mul_add]
          have hA : 2 * (d - 2 * r1) * (A * S) +
              (d - r2) * (A * (2 * S)) + (d - r2) * (A * 1) +
              t * (A * (2 * S)) + t * (A * 1) =
              2 * (A * (S * d)) + 2 * (A * r1) := by
            have e1 : (d - r2) * (A * (2 * S)) = (2 * (d - r2)) * (A * S) := by ac_rfl
            have e2 : t * (A * (2 * S)) = (2 * t) * (A * S) := by ac_rfl
            rw [e1, e2]; simp only [Nat.mul_one]
            have hS : 2 * (d - 2 * r1) * (A * S) + 2 * (d - r2) * (A * S) + 2 * t * (A * S) =
                2 * (A * (S * d)) := by
              rw [← Nat.add_mul, ← Nat.add_mul, show 2 * (d - 2 * r1) + 2 * (d - r2) + 2 * t = 2 * d by omega]
              ac_rfl
            have hr : (d - r2) * A + t * A = 2 * (A * r1) := by
              rw [← Nat.add_mul, show (d - r2) + t = 2 * r1 by omega]; ac_rfl
            omega
          have hf1 : 2 * (d - 2 * r1) * f1 + (d - r2) * (2 * f1) = 2 * ((d - t) * f1) := by
            rw [← Nat.mul_assoc (d - r2) 2 f1, Nat.mul_comm (d - r2) 2, ← Nat.add_mul, ← Nat.mul_assoc 2 (d - t) f1]
            congr 1; omega
          have hf2 : t * (2 * f2) = 2 * (t * f2) := by ac_rfl
          omega
        rw [hL, hR] at hsum
        exact Nat.le_of_mul_le_mul_left hsum (by decide)
      · have w1 := Nat.mul_le_mul_left (d - t) vh0
        have w2 := Nat.mul_le_mul_left (2 * (2 * r1 - d)) v10
        have w3 := Nat.mul_le_mul_left r2 vh1
        have hsum := Nat.add_le_add (Nat.add_le_add w1 w2) w3
        have hL : (d - t) * (g10 + g11 + 2 * g20) + 2 * (2 * r1 - d) * (g11 + g20) +
            r2 * (g10 + g11 + 2 * g21) =
            2 * (((d - r1) * g10 + r1 * g11) + ((d - r2) * g20 + r2 * g21)) := by
          simp only [Nat.mul_add]
          have c10 : (d - t) * g10 + r2 * g10 = 2 * ((d - r1) * g10) := by
            rw [← Nat.add_mul, ← Nat.mul_assoc 2 (d - r1) g10]; congr 1; omega
          have c11 : (d - t) * g11 + 2 * (2 * r1 - d) * g11 + r2 * g11 = 2 * (r1 * g11) := by
            rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.mul_assoc 2 r1 g11]; congr 1; omega
          have c20 : (d - t) * (2 * g20) + 2 * (2 * r1 - d) * g20 = 2 * ((d - r2) * g20) := by
            rw [← Nat.mul_assoc (d - t) 2 g20, Nat.mul_comm (d - t) 2, ← Nat.add_mul, ← Nat.mul_assoc 2 (d - r2) g20]
            congr 1; omega
          have c21 : r2 * (2 * g21) = 2 * (r2 * g21) := by ac_rfl
          omega
        have hR : (d - t) * (A * (2 * S + 1) + 2 * f1) + 2 * (2 * r1 - d) * (A * (S + 1) + f2) +
            r2 * (A * (2 * S + 1) + 2 * f2) =
            2 * (A * (S * d + r1) + ((d - t) * f1 + t * f2)) := by
          simp only [Nat.mul_add]
          have hA : (d - t) * (A * (2 * S)) + (d - t) * (A * 1) +
              2 * (2 * r1 - d) * (A * S) + 2 * (2 * r1 - d) * (A * 1) +
              r2 * (A * (2 * S)) + r2 * (A * 1) =
              2 * (A * (S * d)) + 2 * (A * r1) := by
            have e1 : (d - t) * (A * (2 * S)) = (2 * (d - t)) * (A * S) := by ac_rfl
            have e2 : r2 * (A * (2 * S)) = (2 * r2) * (A * S) := by ac_rfl
            rw [e1, e2]; simp only [Nat.mul_one]
            have hS : 2 * (d - t) * (A * S) + 2 * (2 * r1 - d) * (A * S) + 2 * r2 * (A * S) =
                2 * (A * (S * d)) := by
              rw [← Nat.add_mul, ← Nat.add_mul, show 2 * (d - t) + 2 * (2 * r1 - d) + 2 * r2 = 2 * d by omega]
              ac_rfl
            have hr : (d - t) * A + 2 * (2 * r1 - d) * A + r2 * A = 2 * (A * r1) := by
              rw [← Nat.add_mul, ← Nat.add_mul, show (d - t) + 2 * (2 * r1 - d) + r2 = 2 * r1 by omega]
              ac_rfl
            omega
          have hf1 : (d - t) * (2 * f1) = 2 * ((d - t) * f1) := by ac_rfl
          have hf2 : 2 * (2 * r1 - d) * f2 + r2 * (2 * f2) = 2 * (t * f2) := by
            rw [← Nat.mul_assoc r2 2 f2, Nat.mul_comm r2 2, ← Nat.add_mul, ← Nat.mul_assoc 2 t f2]
            congr 1; omega
          omega
        rw [hL, hR] at hsum
        exact Nat.le_of_mul_le_mul_left hsum (by decide)
    · rw [ite_eq_right h2]
      generalize ht : 2 * r1 + r2 - 2 * d = t
      have ht_eq : t + 2 * d = 2 * r1 + r2 := by omega
      have w1 := Nat.mul_le_mul_left (d - r2) v10
      have w2 := Nat.mul_le_mul_left (d - r1) vh1
      have w3 := Nat.mul_le_mul_left t v11
      have hsum := Nat.add_le_add (Nat.add_le_add w1 w2) w3
      have hL : (d - r2) * (g11 + g20) + (d - r1) * (g10 + g11 + 2 * g21) + t * (g11 + g21) =
          ((d - r1) * g10 + r1 * g11) + ((d - r2) * g20 + r2 * g21) := by
        simp only [Nat.mul_add]
        have c11 : (d - r2) * g11 + (d - r1) * g11 + t * g11 = r1 * g11 := by
          rw [← Nat.add_mul, ← Nat.add_mul, show (d - r2) + (d - r1) + t = r1 by omega]
        have c21 : (d - r1) * (2 * g21) + t * g21 = r2 * g21 := by
          rw [← Nat.mul_assoc (d - r1) 2 g21, ← Nat.add_mul, show (d - r1) * 2 + t = r2 by omega]
        omega
      have hR : (d - r2) * (A * (S + 1) + f2) + (d - r1) * (A * (2 * S + 1) + 2 * f2) +
          t * (A * (S + 1) + f3) =
          A * (S * d + r1) + ((d - t) * f2 + t * f3) := by
        simp only [Nat.mul_add]
        have hA : (d - r2) * (A * S) + (d - r2) * (A * 1) +
            (d - r1) * (A * (2 * S)) + (d - r1) * (A * 1) +
            t * (A * S) + t * (A * 1) =
            A * (S * d) + A * r1 := by
          have e1 : (d - r1) * (A * (2 * S)) = (2 * (d - r1)) * (A * S) := by ac_rfl
          rw [e1]; simp only [Nat.mul_one]
          have hS : (d - r2) * (A * S) + 2 * (d - r1) * (A * S) + t * (A * S) = A * (S * d) := by
            rw [← Nat.add_mul, ← Nat.add_mul, show (d - r2) + 2 * (d - r1) + t = d by omega]; ac_rfl
          have hr : (d - r2) * A + (d - r1) * A + t * A = A * r1 := by
            rw [← Nat.add_mul, ← Nat.add_mul, show (d - r2) + (d - r1) + t = r1 by omega, Nat.mul_comm]
          omega
        have hf2 : (d - r2) * f2 + (d - r1) * (2 * f2) = (d - t) * f2 := by
          rw [← Nat.mul_assoc (d - r1) 2 f2, ← Nat.add_mul, show (d - r2) + (d - r1) * 2 = d - t by omega]
        omega
      rw [hL, hR] at hsum
      exact hsum

private theorem glue_square (p : Profile) {d q1 q2 s r1 r2 : Nat}
    (hd : 0 < d) (hr1 : r1 < d) (hr2 : r2 < d)
    (v00 : p.Gmod q1 + p.Gmod q2 ≤ p.A * (s + q1) + p.Gmod (2 * q1 + q2))
    (v10 : p.Gmod (q1 + 1) + p.Gmod q2 ≤ p.A * (s + q1 + 1) + p.Gmod (2 * (q1 + 1) + q2))
    (v01 : p.Gmod q1 + p.Gmod (q2 + 1) ≤ p.A * (s + q1) + p.Gmod (2 * q1 + q2 + 1))
    (v11 : p.Gmod (q1 + 1) + p.Gmod (q2 + 1) ≤ p.A * (s + q1 + 1) + p.Gmod (2 * (q1 + 1) + q2 + 1))
    (vh0 : (p.Gmod q1 + p.Gmod (q1 + 1)) + 2 * p.Gmod q2 ≤
      p.A * (2 * (s + q1) + 1) + 2 * p.Gmod (2 * q1 + q2 + 1))
    (vh1 : (p.Gmod q1 + p.Gmod (q1 + 1)) + 2 * p.Gmod (q2 + 1) ≤
      p.A * (2 * (s + q1) + 1) + 2 * p.Gmod (2 * q1 + q2 + 2)) :
    let q := 2 * q1 + q2
    let k := (2 * r1 + r2) / d
    let t := (2 * r1 + r2) % d
    ((d - r1) * p.Gmod q1 + r1 * p.Gmod (q1 + 1)) +
    ((d - r2) * p.Gmod q2 + r2 * p.Gmod (q2 + 1)) ≤
      p.A * ((s + q1) * d + r1) + ((d - t) * p.Gmod (q + k) + t * p.Gmod (q + k + 1)) := by
  dsimp only
  rw [show 2 * (q1 + 1) + q2 = 2 * q1 + q2 + 2 by omega] at v10
  rw [show 2 * (q1 + 1) + q2 + 1 = 2 * q1 + q2 + 3 by omega] at v11
  have h := glue_square_alg hd hr1 hr2 v00 v10 v01 v11 vh0 vh1
  by_cases h1 : 2 * r1 + r2 < d
  · rw [ite_eq_left h1] at h
    rw [Nat.div_eq_of_lt h1, Nat.mod_eq_of_lt h1, Nat.add_zero]
    exact h
  · rw [ite_eq_right h1] at h
    by_cases h2 : 2 * r1 + r2 < 2 * d
    · rw [ite_eq_left h2] at h
      have hk : (2 * r1 + r2) / d = 1 := by
        calc (2 * r1 + r2) / d = ((2 * r1 + r2 - d) + d * 1) / d := by congr 1; omega
          _ = (2 * r1 + r2 - d) / d + 1 := Nat.add_mul_div_left _ _ hd
          _ = 1 := by rw [Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have ht : (2 * r1 + r2) % d = 2 * r1 + r2 - d := by
        calc (2 * r1 + r2) % d = ((2 * r1 + r2 - d) + d * 1) % d := by congr 1; omega
          _ = (2 * r1 + r2 - d) % d := Nat.add_mul_mod_self_left _ _ _
          _ = 2 * r1 + r2 - d := Nat.mod_eq_of_lt (by omega)
      rw [hk, ht]
      exact h
    · rw [ite_eq_right h2] at h
      have hk : (2 * r1 + r2) / d = 2 := by
        calc (2 * r1 + r2) / d = ((2 * r1 + r2 - 2 * d) + d * 2) / d := by congr 1; omega
          _ = (2 * r1 + r2 - 2 * d) / d + 2 := Nat.add_mul_div_left _ _ hd
          _ = 2 := by rw [Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have ht : (2 * r1 + r2) % d = 2 * r1 + r2 - 2 * d := by
        calc (2 * r1 + r2) % d = ((2 * r1 + r2 - 2 * d) + d * 2) % d := by congr 1; omega
          _ = (2 * r1 + r2 - 2 * d) % d := Nat.add_mul_mod_self_left _ _ _
          _ = 2 * r1 + r2 - 2 * d := Nat.mod_eq_of_lt (by omega)
      rw [hk, ht]
      exact h

/-- Bare-`Nat` algebraic simplex engine for the diagonal triangle `0 ≤ r2 ≤ r1 < d`. -/
private theorem glue_diag_alg {A q d r1 r2 g0 g1 f0 f1 f2 f3 : Nat}
    (_hd : 0 < d) (hr1 : r1 < d) (hr21 : r2 ≤ r1)
    (v00 : g0 + g0 ≤ A * q + f0)
    (vh0 : (g0 + g1) + 2 * g0 ≤ A * (2 * q + 1) + 2 * f1)
    (v10 : g1 + g0 ≤ A * (q + 1) + f2)
    (v11 : g1 + g1 ≤ A * (q + 1) + f3)
    (vt1 : 2 * (2 * g0 + g1) ≤ A * (3 * q + 1) + 3 * f1)
    (vt2 : 2 * (g0 + 2 * g1) ≤ A * (3 * q + 2) + 3 * f2) :
    ((d - r1) * g0 + r1 * g1) + ((d - r2) * g0 + r2 * g1) ≤
      A * (q * d + r1) +
        if 2 * r1 + r2 < d then (d - (2 * r1 + r2)) * f0 + (2 * r1 + r2) * f1
        else if 2 * r1 + r2 < 2 * d then (d - (2 * r1 + r2 - d)) * f1 + (2 * r1 + r2 - d) * f2
        else (d - (2 * r1 + r2 - 2 * d)) * f2 + (2 * r1 + r2 - 2 * d) * f3 := by
  by_cases h1 : 2 * r1 + r2 < d
  · rw [ite_eq_left h1]
    have w1 := Nat.mul_le_mul_left (d - (2 * r1 + r2)) v00
    have w2 := Nat.mul_le_mul_left (r1 - r2) vh0
    have w3 := Nat.mul_le_mul_left r2 vt1
    have hsum := Nat.add_le_add (Nat.add_le_add w1 w2) w3
    have hL : (d - (2 * r1 + r2)) * (g0 + g0) + (r1 - r2) * (g0 + g1 + 2 * g0) +
        r2 * (2 * (2 * g0 + g1)) =
        ((d - r1) * g0 + r1 * g1) + ((d - r2) * g0 + r2 * g1) := by
      have s1 : g0 + g0 = 2 * g0 := by omega
      have s2 : g0 + g1 + 2 * g0 = 3 * g0 + g1 := by omega
      have s3 : 2 * (2 * g0 + g1) = 4 * g0 + 2 * g1 := by omega
      rw [s1, s2, s3]
      simp only [Nat.mul_add, ← Nat.mul_assoc]
      have c0 : (d - (2 * r1 + r2)) * 2 * g0 + (r1 - r2) * 3 * g0 + r2 * 4 * g0 =
          ((d - r1) + (d - r2)) * g0 := by
        rw [← Nat.add_mul, ← Nat.add_mul]; congr 1; omega
      have c1 : (r1 - r2) * g1 + r2 * 2 * g1 = (r1 + r2) * g1 := by
        rw [← Nat.add_mul]; congr 1; omega
      rw [Nat.add_mul (d - r1) (d - r2) g0] at c0
      rw [Nat.add_mul r1 r2 g1] at c1
      omega
    have hR : (d - (2 * r1 + r2)) * (A * q + f0) + (r1 - r2) * (A * (2 * q + 1) + 2 * f1) +
        r2 * (A * (3 * q + 1) + 3 * f1) =
        A * (q * d + r1) + ((d - (2 * r1 + r2)) * f0 + (2 * r1 + r2) * f1) := by
      simp only [Nat.mul_add]
      have hA : (d - (2 * r1 + r2)) * (A * q) +
          (r1 - r2) * (A * (2 * q)) + (r1 - r2) * (A * 1) +
          r2 * (A * (3 * q)) + r2 * (A * 1) =
          A * (q * d) + A * r1 := by
        have e2 : (r1 - r2) * (A * (2 * q)) = (2 * (r1 - r2)) * (A * q) := by ac_rfl
        have e3 : r2 * (A * (3 * q)) = (3 * r2) * (A * q) := by ac_rfl
        rw [e2, e3]; simp only [Nat.mul_one]
        have hq : (d - (2 * r1 + r2)) * (A * q) + 2 * (r1 - r2) * (A * q) + 3 * r2 * (A * q) =
            A * (q * d) := by
          rw [← Nat.add_mul, ← Nat.add_mul, show d - (2 * r1 + r2) + 2 * (r1 - r2) + 3 * r2 = d by omega]; ac_rfl
        have hr : (r1 - r2) * A + r2 * A = A * r1 := by
          rw [← Nat.add_mul, show (r1 - r2) + r2 = r1 by omega, Nat.mul_comm]
        omega
      have hf1 : (r1 - r2) * (2 * f1) + r2 * (3 * f1) = (2 * r1 + r2) * f1 := by
        rw [← Nat.mul_assoc (r1 - r2) 2 f1, ← Nat.mul_assoc r2 3 f1, ← Nat.add_mul]; congr 1; omega
      omega
    rw [hL, hR] at hsum
    exact hsum
  · rw [ite_eq_right h1]
    by_cases h2 : 2 * r1 + r2 < 2 * d
    · rw [ite_eq_left h2]
      generalize ht : 2 * r1 + r2 - d = t
      have ht_eq : t + d = 2 * r1 + r2 := by omega
      by_cases hmid : 4 * r1 ≤ 2 * d + r2
      · have w1 := Nat.mul_le_mul_left (3 * (r1 - r2)) vh0
        have w2 := Nat.mul_le_mul_left (2 * d + r2 - 4 * r1) vt1
        have w3 := Nat.mul_le_mul_left t vt2
        have hsum := Nat.add_le_add (Nat.add_le_add w1 w2) w3
        have hL : 3 * (r1 - r2) * (g0 + g1 + 2 * g0) +
            (2 * d + r2 - 4 * r1) * (2 * (2 * g0 + g1)) +
            t * (2 * (g0 + 2 * g1)) =
            3 * (((d - r1) * g0 + r1 * g1) + ((d - r2) * g0 + r2 * g1)) := by
          have s1 : g0 + g1 + 2 * g0 = 3 * g0 + g1 := by omega
          have s2 : 2 * (2 * g0 + g1) = 4 * g0 + 2 * g1 := by omega
          have s3 : 2 * (g0 + 2 * g1) = 2 * g0 + 4 * g1 := by omega
          rw [s1, s2, s3]
          simp only [Nat.mul_add, ← Nat.mul_assoc]
          have c0 : 3 * (r1 - r2) * 3 * g0 + (2 * d + r2 - 4 * r1) * 4 * g0 + t * 2 * g0 =
              3 * (d - r1) * g0 + 3 * (d - r2) * g0 := by
            rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]; congr 1; omega
          have c1 : 3 * (r1 - r2) * g1 + (2 * d + r2 - 4 * r1) * 2 * g1 + t * 4 * g1 =
              3 * r1 * g1 + 3 * r2 * g1 := by
            rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]; congr 1; omega
          omega
        have hR : 3 * (r1 - r2) * (A * (2 * q + 1) + 2 * f1) +
            (2 * d + r2 - 4 * r1) * (A * (3 * q + 1) + 3 * f1) +
            t * (A * (3 * q + 2) + 3 * f2) =
            3 * (A * (q * d + r1) + ((d - t) * f1 + t * f2)) := by
          simp only [Nat.mul_add]
          have hA : 3 * (r1 - r2) * (A * (2 * q)) + 3 * (r1 - r2) * (A * 1) +
              (2 * d + r2 - 4 * r1) * (A * (3 * q)) + (2 * d + r2 - 4 * r1) * (A * 1) +
              t * (A * (3 * q)) + t * (A * 2) =
              3 * (A * (q * d)) + 3 * (A * r1) := by
            have e1 : 3 * (r1 - r2) * (A * (2 * q)) = (6 * (r1 - r2)) * (A * q) := by
              rw [show (6 : Nat) = 3 * 2 by decide]; ac_rfl
            have e2 : (2 * d + r2 - 4 * r1) * (A * (3 * q)) = (3 * (2 * d + r2 - 4 * r1)) * (A * q) := by ac_rfl
            have e3 : t * (A * (3 * q)) = (3 * t) * (A * q) := by ac_rfl
            have e4 : t * (A * 2) = (2 * t) * A := by ac_rfl
            rw [e1, e2, e3, e4]; simp only [Nat.mul_one]
            have hq : 6 * (r1 - r2) * (A * q) + 3 * (2 * d + r2 - 4 * r1) * (A * q) + 3 * t * (A * q) =
                3 * (A * (q * d)) := by
              rw [← Nat.add_mul, ← Nat.add_mul,
                  show 6 * (r1 - r2) + 3 * (2 * d + r2 - 4 * r1) + 3 * t = 3 * d by omega]; ac_rfl
            have hr : 3 * (r1 - r2) * A + (2 * d + r2 - 4 * r1) * A + 2 * t * A = 3 * (A * r1) := by
              rw [← Nat.add_mul, ← Nat.add_mul,
                  show 3 * (r1 - r2) + (2 * d + r2 - 4 * r1) + 2 * t = 3 * r1 by omega]; ac_rfl
            omega
          have hf1 : 3 * (r1 - r2) * (2 * f1) + (2 * d + r2 - 4 * r1) * (3 * f1) = 3 * ((d - t) * f1) := by
            rw [← Nat.mul_assoc (3 * (r1 - r2)) 2 f1, ← Nat.mul_assoc (2 * d + r2 - 4 * r1) 3 f1,
                ← Nat.add_mul, ← Nat.mul_assoc 3 (d - t) f1]; congr 1; omega
          have hf2 : t * (3 * f2) = 3 * (t * f2) := by ac_rfl
          omega
        rw [hL, hR] at hsum
        exact Nat.le_of_mul_le_mul_left hsum (by decide)
      · have w1 := Nat.mul_le_mul_left (d - t) vh0
        have w2 := Nat.mul_le_mul_left (4 * r1 - 2 * d - r2) v10
        have w3 := Nat.mul_le_mul_left r2 vt2
        have hsum := Nat.add_le_add (Nat.add_le_add w1 w2) w3
        have hL : (d - t) * (g0 + g1 + 2 * g0) + (4 * r1 - 2 * d - r2) * (g1 + g0) +
            r2 * (2 * (g0 + 2 * g1)) =
            2 * (((d - r1) * g0 + r1 * g1) + ((d - r2) * g0 + r2 * g1)) := by
          have s1 : g0 + g1 + 2 * g0 = 3 * g0 + g1 := by omega
          have s3 : 2 * (g0 + 2 * g1) = 2 * g0 + 4 * g1 := by omega
          rw [s1, s3]
          simp only [Nat.mul_add, ← Nat.mul_assoc]
          have c0 : (d - t) * 3 * g0 + (4 * r1 - 2 * d - r2) * g0 + r2 * 2 * g0 =
              2 * (d - r1) * g0 + 2 * (d - r2) * g0 := by
            rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]; congr 1; omega
          have c1 : (d - t) * g1 + (4 * r1 - 2 * d - r2) * g1 + r2 * 4 * g1 =
              2 * r1 * g1 + 2 * r2 * g1 := by
            rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]; congr 1; omega
          omega
        have hR : (d - t) * (A * (2 * q + 1) + 2 * f1) +
            (4 * r1 - 2 * d - r2) * (A * (q + 1) + f2) +
            r2 * (A * (3 * q + 2) + 3 * f2) =
            2 * (A * (q * d + r1) + ((d - t) * f1 + t * f2)) := by
          simp only [Nat.mul_add]
          have hA : (d - t) * (A * (2 * q)) + (d - t) * (A * 1) +
              (4 * r1 - 2 * d - r2) * (A * q) + (4 * r1 - 2 * d - r2) * (A * 1) +
              r2 * (A * (3 * q)) + r2 * (A * 2) =
              2 * (A * (q * d)) + 2 * (A * r1) := by
            have e1 : (d - t) * (A * (2 * q)) = (2 * (d - t)) * (A * q) := by ac_rfl
            have e3 : r2 * (A * (3 * q)) = (3 * r2) * (A * q) := by ac_rfl
            have e4 : r2 * (A * 2) = (2 * r2) * A := by ac_rfl
            rw [e1, e3, e4]; simp only [Nat.mul_one]
            have hq : 2 * (d - t) * (A * q) + (4 * r1 - 2 * d - r2) * (A * q) + 3 * r2 * (A * q) =
                2 * (A * (q * d)) := by
              rw [← Nat.add_mul, ← Nat.add_mul,
                  show 2 * (d - t) + (4 * r1 - 2 * d - r2) + 3 * r2 = 2 * d by omega]; ac_rfl
            have hr : (d - t) * A + (4 * r1 - 2 * d - r2) * A + 2 * r2 * A = 2 * (A * r1) := by
              rw [← Nat.add_mul, ← Nat.add_mul,
                  show (d - t) + (4 * r1 - 2 * d - r2) + 2 * r2 = 2 * r1 by omega]; ac_rfl
            omega
          have hf1 : (d - t) * (2 * f1) = 2 * ((d - t) * f1) := by ac_rfl
          have hf2 : (4 * r1 - 2 * d - r2) * f2 + r2 * (3 * f2) = 2 * (t * f2) := by
            rw [← Nat.mul_assoc r2 3 f2, ← Nat.add_mul, ← Nat.mul_assoc 2 t f2]; congr 1; omega
          omega
        rw [hL, hR] at hsum
        exact Nat.le_of_mul_le_mul_left hsum (by decide)
    · rw [ite_eq_right h2]
      generalize ht : 2 * r1 + r2 - 2 * d = t
      have ht_eq : t + 2 * d = 2 * r1 + r2 := by omega
      have w1 := Nat.mul_le_mul_left (r1 - r2) v10
      have w2 := Nat.mul_le_mul_left (d - r1) vt2
      have w3 := Nat.mul_le_mul_left t v11
      have hsum := Nat.add_le_add (Nat.add_le_add w1 w2) w3
      have hL : (r1 - r2) * (g1 + g0) + (d - r1) * (2 * (g0 + 2 * g1)) + t * (g1 + g1) =
          ((d - r1) * g0 + r1 * g1) + ((d - r2) * g0 + r2 * g1) := by
        have s2 : 2 * (g0 + 2 * g1) = 2 * g0 + 4 * g1 := by omega
        have s3 : g1 + g1 = 2 * g1 := by omega
        rw [s2, s3]
        simp only [Nat.mul_add, ← Nat.mul_assoc]
        have c0 : (r1 - r2) * g0 + (d - r1) * 2 * g0 = ((d - r1) + (d - r2)) * g0 := by
          rw [← Nat.add_mul]; congr 1; omega
        have c1 : (r1 - r2) * g1 + (d - r1) * 4 * g1 + t * 2 * g1 = (r1 + r2) * g1 := by
          rw [← Nat.add_mul, ← Nat.add_mul]; congr 1; omega
        rw [Nat.add_mul (d - r1) (d - r2) g0] at c0
        rw [Nat.add_mul r1 r2 g1] at c1
        omega
      have hR : (r1 - r2) * (A * (q + 1) + f2) + (d - r1) * (A * (3 * q + 2) + 3 * f2) +
          t * (A * (q + 1) + f3) =
          A * (q * d + r1) + ((d - t) * f2 + t * f3) := by
        simp only [Nat.mul_add]
        have hA : (r1 - r2) * (A * q) + (r1 - r2) * (A * 1) +
            (d - r1) * (A * (3 * q)) + (d - r1) * (A * 2) +
            t * (A * q) + t * (A * 1) =
            A * (q * d) + A * r1 := by
          have e2 : (d - r1) * (A * (3 * q)) = (3 * (d - r1)) * (A * q) := by ac_rfl
          have e3 : (d - r1) * (A * 2) = (2 * (d - r1)) * A := by ac_rfl
          rw [e2, e3]; simp only [Nat.mul_one]
          have hq : (r1 - r2) * (A * q) + 3 * (d - r1) * (A * q) + t * (A * q) = A * (q * d) := by
            rw [← Nat.add_mul, ← Nat.add_mul, show (r1 - r2) + 3 * (d - r1) + t = d by omega]; ac_rfl
          have hr : (r1 - r2) * A + 2 * (d - r1) * A + t * A = A * r1 := by
            rw [← Nat.add_mul, ← Nat.add_mul, show (r1 - r2) + 2 * (d - r1) + t = r1 by omega, Nat.mul_comm]
          omega
        have hf2 : (r1 - r2) * f2 + (d - r1) * (3 * f2) = (d - t) * f2 := by
          rw [← Nat.mul_assoc (d - r1) 3 f2, ← Nat.add_mul]; congr 1; omega
        omega
      rw [hL, hR] at hsum
      exact hsum

private theorem glue_diag (p : Profile) {d q r1 r2 : Nat}
    (hd : 0 < d) (hr1 : r1 < d) (hr21 : r2 ≤ r1)
    (v00 : p.Gmod q + p.Gmod q ≤ p.A * q + p.Gmod (3 * q))
    (vh0 : (p.Gmod q + p.Gmod (q + 1)) + 2 * p.Gmod q ≤ p.A * (2 * q + 1) + 2 * p.Gmod (3 * q + 1))
    (v10 : p.Gmod (q + 1) + p.Gmod q ≤ p.A * (q + 1) + p.Gmod (3 * q + 2))
    (v11 : p.Gmod (q + 1) + p.Gmod (q + 1) ≤ p.A * (q + 1) + p.Gmod (3 * q + 3))
    (vt1 : 2 * (2 * p.Gmod q + p.Gmod (q + 1)) ≤ p.A * (3 * q + 1) + 3 * p.Gmod (3 * q + 1))
    (vt2 : 2 * (p.Gmod q + 2 * p.Gmod (q + 1)) ≤ p.A * (3 * q + 2) + 3 * p.Gmod (3 * q + 2)) :
    let k := (2 * r1 + r2) / d
    let t := (2 * r1 + r2) % d
    ((d - r1) * p.Gmod q + r1 * p.Gmod (q + 1)) +
    ((d - r2) * p.Gmod q + r2 * p.Gmod (q + 1)) ≤
      p.A * (q * d + r1) + ((d - t) * p.Gmod (3 * q + k) + t * p.Gmod (3 * q + k + 1)) := by
  dsimp only
  have h := glue_diag_alg hd hr1 hr21 v00 vh0 v10 v11 vt1 vt2
  by_cases h1 : 2 * r1 + r2 < d
  · rw [ite_eq_left h1] at h
    rw [Nat.div_eq_of_lt h1, Nat.mod_eq_of_lt h1, Nat.add_zero]
    exact h
  · rw [ite_eq_right h1] at h
    by_cases h2 : 2 * r1 + r2 < 2 * d
    · rw [ite_eq_left h2] at h
      have hk : (2 * r1 + r2) / d = 1 := by
        calc (2 * r1 + r2) / d = ((2 * r1 + r2 - d) + d * 1) / d := by congr 1; omega
          _ = (2 * r1 + r2 - d) / d + 1 := Nat.add_mul_div_left _ _ hd
          _ = 1 := by rw [Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have ht : (2 * r1 + r2) % d = 2 * r1 + r2 - d := by
        calc (2 * r1 + r2) % d = ((2 * r1 + r2 - d) + d * 1) % d := by congr 1; omega
          _ = (2 * r1 + r2 - d) % d := Nat.add_mul_mod_self_left _ _ _
          _ = 2 * r1 + r2 - d := Nat.mod_eq_of_lt (by omega)
      rw [hk, ht]
      exact h
    · rw [ite_eq_right h2] at h
      have hk : (2 * r1 + r2) / d = 2 := by
        calc (2 * r1 + r2) / d = ((2 * r1 + r2 - 2 * d) + d * 2) / d := by congr 1; omega
          _ = (2 * r1 + r2 - 2 * d) / d + 2 := Nat.add_mul_div_left _ _ hd
          _ = 2 := by rw [Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have ht : (2 * r1 + r2) % d = 2 * r1 + r2 - 2 * d := by
        calc (2 * r1 + r2) % d = ((2 * r1 + r2 - 2 * d) + d * 2) % d := by congr 1; omega
          _ = (2 * r1 + r2 - 2 * d) % d := Nat.add_mul_mod_self_left _ _ _
          _ = 2 * r1 + r2 - 2 * d := Nat.mod_eq_of_lt (by omega)
      rw [hk, ht]
      exact h

/-- Master Gluing Theorem: for EVERY `d > 0` and EVERY `0 ≤ y ≤ x`, `F d x + F d y ≤ F d (2*x + y)`. -/
theorem glue (p : Profile) (hc : GlueCert p) {d x y : Nat} (hd : 0 < d) (hyx : y ≤ x) :
    p.F d x + p.F d y ≤ p.F d (2 * x + y) := by
  let u := x % (2 * d)
  let v := y % (2 * d)
  have hu : u < 2 * d := Nat.mod_lt x (by omega)
  have hv : v < 2 * d := Nat.mod_lt y (by omega)
  have hxmod : x = (x / (2 * d)) * (2 * d) + u := by
    have := Nat.div_add_mod x (2 * d); rw [Nat.mul_comm (2 * d)] at this; exact this.symm
  have hymod : y = (y / (2 * d)) * (2 * d) + v := by
    have := Nat.div_add_mod y (2 * d); rw [Nat.mul_comm (2 * d)] at this; exact this.symm
  have hF2xy : p.F d (2 * x + y) = p.A * (p.M * (2 * x + y)) + p.extra d (2 * u + v) := by
    unfold F
    have hmod : (2 * x + y) % (2 * d) = (2 * u + v) % (2 * d) := by
      rw [Nat.add_mod (2 * x) y, Nat.mul_mod 2 x, Nat.add_mod (2 * u) v, Nat.mul_mod 2 u,
          Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv]
    rw [hmod, p.extra_mod_2d hd]
  rw [hF2xy]
  unfold F
  change p.A * (p.M * x) + p.extra d u + (p.A * (p.M * y) + p.extra d v) ≤
    p.A * (p.M * (2 * x + y)) + p.extra d (2 * u + v)
  have hlin : p.A * (p.M * (2 * x + y)) = p.A * (p.M * x) + p.A * (p.M * y) + p.A * (p.M * x) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm p.M 2 x, Nat.two_mul (p.M * x), Nat.mul_add]
    omega
  rw [hlin]
  suffices hgoal : p.extra d u + p.extra d v ≤ p.A * (p.M * x) + p.extra d (2 * u + v) by omega
  let q1 := (p.M * u) / d
  let r1 := (p.M * u) % d
  let q2 := (p.M * v) / d
  let r2 := (p.M * v) % d
  have hr1 : r1 < d := Nat.mod_lt _ hd
  have hr2 : r2 < d := Nat.mod_lt _ hd
  have hq1_lt : q1 < p.P := by
    unfold q1 P
    have : p.M * u < (2 * p.M) * d := by
      rw [show (2 * p.M) * d = p.M * (2 * d) by rw [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm 2 d]]
      exact Nat.mul_lt_mul_of_pos_left hu p.hM
    exact (Nat.div_lt_iff_lt_mul hd).mpr this
  have hq2_lt : q2 < p.P := by
    unfold q2 P
    have : p.M * v < (2 * p.M) * d := by
      rw [show (2 * p.M) * d = p.M * (2 * d) by rw [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm 2 d]]
      exact Nat.mul_lt_mul_of_pos_left hv p.hM
    exact (Nat.div_lt_iff_lt_mul hd).mpr this
  have heq1 : p.M * u = q1 * d + r1 := by
    have := Nat.div_add_mod (p.M * u) d; rw [Nat.mul_comm d q1] at this; exact this.symm
  have heq2 : p.M * v = q2 * d + r2 := by
    have := Nat.div_add_mod (p.M * v) d; rw [Nat.mul_comm d q2] at this; exact this.symm
  have heq2uv : p.M * (2 * u + v) = (2 * q1 + q2 + (2 * r1 + r2) / d) * d + (2 * r1 + r2) % d := by
    have hdiv := Nat.div_add_mod (2 * r1 + r2) d
    rw [Nat.mul_comm d ((2 * r1 + r2) / d)] at hdiv
    rw [Nat.mul_add, Nat.mul_left_comm p.M 2 u, heq1, heq2, Nat.add_mul, Nat.add_mul]
    rw [Nat.mul_add 2 (q1 * d) r1, ← Nat.mul_assoc 2 q1 d]
    omega
  rw [p.extra_eq hr1 heq1, p.extra_eq hr2 heq2, p.extra_eq (Nat.mod_lt _ hd) heq2uv]
  by_cases huv : v ≤ u
  · have hMx : q1 * d + r1 ≤ p.M * x := by
      rw [← heq1]
      exact Nat.mul_le_mul_left p.M (by omega : u ≤ x)
    have hAx : p.A * (q1 * d + r1) ≤ p.A * (p.M * x) := Nat.mul_le_mul_left p.A hMx
    by_cases hgt : q2 < q1
    · obtain ⟨v00, v10, v01, v11⟩ := hc.int_gt q1 q2 hgt hq1_lt
      obtain ⟨vh0, vh1⟩ := hc.half_gt q1 q2 hgt hq1_lt
      have hsq := p.glue_square (s := 0) hd hr1 hr2
        (by simpa using v00) (by simpa using v10) (by simpa using v01) (by simpa using v11)
        (by simpa using vh0) (by simpa using vh1)
      simp only [Nat.zero_add] at hsq
      omega
    · have hq2le : q2 ≤ q1 := Nat.div_le_div_right (Nat.mul_le_mul_left p.M huv)
      have hqeq : q2 = q1 := by omega
      have hr21 : r2 ≤ r1 := by
        have hm := Nat.mul_le_mul_left p.M huv
        rw [heq1, heq2, hqeq] at hm
        omega
      obtain ⟨v00, vh0, v10, v11, vt1, vt2⟩ := hc.diag q1 hq1_lt
      have hdg := p.glue_diag hd hr1 hr21 v00 vh0 v10 v11 vt1 vt2
      rw [hqeq, show 2 * q1 + q1 = 3 * q1 by omega]
      omega
  · -- Case `u < v`: since `y ≤ x`, MUST have `x / (2*d) ≥ y / (2*d) + 1 ≥ 1`, so `x ≥ 2*d + u`!
    have hq_le : q1 ≤ q2 := Nat.div_le_div_right (Nat.mul_le_mul_left p.M (by omega : u ≤ v))
    have hx_big : 2 * d + u ≤ x := by
      have hdiv : y / (2 * d) < x / (2 * d) := by
        refine Nat.lt_of_not_le (fun hle => ?_)
        have := Nat.mul_le_mul_right (2 * d) hle
        omega
      have h1 : 1 * (2 * d) ≤ (x / (2 * d)) * (2 * d) :=
        Nat.mul_le_mul_right (2 * d) (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hdiv))
      rw [Nat.one_mul] at h1
      omega
    have hMx : (p.P + q1) * d + r1 ≤ p.M * x := by
      have h2d : p.P * d = p.M * (2 * d) := by
        unfold P
        rw [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm 2 d]
      rw [Nat.add_mul, h2d, Nat.add_assoc, ← heq1, ← Nat.mul_add]
      exact Nat.mul_le_mul_left p.M hx_big
    have hAx : p.A * ((p.P + q1) * d + r1) ≤ p.A * (p.M * x) := Nat.mul_le_mul_left p.A hMx
    obtain ⟨v00, v10, v01, v11⟩ := hc.int_le q1 q2 hq_le hq2_lt
    obtain ⟨vh0, vh1⟩ := hc.half_le q1 q2 hq_le hq2_lt
    have hsq := p.glue_square (s := p.P) hd hr1 hr2 v00 v10 v01 v11 vh0 vh1
    omega

/-! ### 4. Linear Envelope & Universal Ratio Lifts -/

theorem linear_lower (p : Profile) (d x : Nat) : p.A * (p.M * x) ≤ p.F d x := by
  unfold F
  exact Nat.le_add_right _ _

theorem linear_upper (p : Profile) (cn cd : Nat)
    (hcap : ∀ i, i ≤ p.P → cd * p.Gmod i ≤ (cn - cd) * p.A * i)
    (hcd : cd ≤ cn)
    {d : Nat} (hd : 0 < d) (x : Nat) :
    cd * p.F d x ≤ cn * (p.A * (p.M * x)) := by
  let u := x % (2 * d)
  have hu : u < 2 * d := Nat.mod_lt x (by omega)
  have hux : u ≤ x := Nat.mod_le x (2 * d)
  let q := (p.M * u) / d
  let r := (p.M * u) % d
  have hr : r < d := Nat.mod_lt _ hd
  have hq_lt : q < p.P := by
    unfold q P
    have : p.M * u < 2 * p.M * d := by
      rw [show 2 * p.M * d = p.M * (2 * d) by rw [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm 2 d]]
      exact Nat.mul_lt_mul_of_pos_left hu p.hM
    exact (Nat.div_lt_iff_lt_mul hd).mpr this
  have heq : p.M * u = q * d + r := by
    have := Nat.div_add_mod (p.M * u) d; rw [Nat.mul_comm d q] at this; exact this.symm
  have h0 := Nat.mul_le_mul_left (d - r) (hcap q (by omega))
  have h1 := Nat.mul_le_mul_left r (hcap (q + 1) (by omega))
  have hex : cd * p.extra d u ≤ (cn - cd) * (p.A * (p.M * u)) := by
    rw [p.extra_eq hr heq, Nat.mul_add]
    have e0 : cd * ((d - r) * p.Gmod q) = (d - r) * (cd * p.Gmod q) := by rw [Nat.mul_left_comm]
    have e1 : cd * (r * p.Gmod (q + 1)) = r * (cd * p.Gmod (q + 1)) := by rw [Nat.mul_left_comm]
    rw [e0, e1]
    have hsum := Nat.add_le_add h0 h1
    have hR : (d - r) * ((cn - cd) * p.A * q) + r * ((cn - cd) * p.A * (q + 1)) =
        (cn - cd) * (p.A * (q * d + r)) := by
      have t0 : (d - r) * ((cn - cd) * p.A * q) = (cn - cd) * p.A * ((d - r) * q) := by ac_rfl
      have t1 : r * ((cn - cd) * p.A * (q + 1)) = (cn - cd) * p.A * (r * (q + 1)) := by ac_rfl
      rw [t0, t1, ← Nat.mul_add, ← Nat.mul_assoc (cn - cd) p.A (q * d + r)]
      congr 1
      rw [Nat.mul_add r q 1, Nat.mul_one, ← Nat.add_assoc, ← Nat.add_mul,
          show (d - r) + r = d by omega, Nat.mul_comm d q]
    rw [hR, ← heq] at hsum
    exact hsum
  have hux' : (cn - cd) * (p.A * (p.M * u)) ≤ (cn - cd) * (p.A * (p.M * x)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hux))
  unfold F
  change cd * (p.A * (p.M * x) + p.extra d u) ≤ cn * (p.A * (p.M * x))
  rw [Nat.mul_add]
  have hsplit : cn * (p.A * (p.M * x)) = cd * (p.A * (p.M * x)) + (cn - cd) * (p.A * (p.M * x)) := by
    rw [← Nat.add_mul, show cd + (cn - cd) = cn by omega]
  omega

theorem universal_lift (p : Profile) (cn cd : Nat)
    (hcap : ∀ i, i ≤ p.P → cd * p.Gmod i ≤ (cn - cd) * p.A * i)
    (hcd : cd ≤ cn) (hcd_pos : 0 < cd)
    {d q b : Nat} (hd : 0 < d) (hbq : cn * b ≤ cd * q) (x : Nat) :
    b * p.F d x ≤ p.F d (q * x) := by
  apply Nat.le_of_mul_le_mul_left _ hcd_pos
  have h1 := Nat.mul_le_mul_left b (p.linear_upper cn cd hcap hcd hd x)
  rw [Nat.mul_left_comm b cd (p.F d x)] at h1
  have h2 := Nat.mul_le_mul_right (p.A * (p.M * x)) hbq
  have h3 := Nat.mul_le_mul_left cd (p.linear_lower d (q * x))
  have eL : b * (cn * (p.A * (p.M * x))) = cn * b * (p.A * (p.M * x)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm b cn]
  have eR : cd * q * (p.A * (p.M * x)) = cd * (p.A * (p.M * (q * x))) := by
    rw [Nat.mul_assoc cd q, Nat.mul_left_comm q p.A, Nat.mul_left_comm q p.M]
  rw [eL] at h1
  rw [eR] at h2
  exact Nat.le_trans h1 (Nat.le_trans h2 h3)

/-! ### 5. Exact 1D Piecewise-Linear Stanley Lift `b * F d x ≤ F d (q * x)` -/

theorem exact_lift_1d (p : Profile) (b q : Nat) (hbq : b ≤ q) (hq : 0 < q)
    (hvert : ∀ i j, i < p.P → j ≤ q →
      b * ((q - j) * p.Gmod i + j * p.Gmod (i + 1)) ≤
        p.A * (q - b) * (q * i + j) + q * p.Gmod (q * i + j))
    {d : Nat} (hd : 0 < d) (x : Nat) :
    b * p.F d x ≤ p.F d (q * x) := by
  let u := x % (2 * d)
  have hu : u < 2 * d := Nat.mod_lt x (by omega)
  have hux : u ≤ x := Nat.mod_le x (2 * d)
  have hFqx : p.F d (q * x) = p.A * (p.M * (q * x)) + p.extra d (q * u) := by
    unfold F
    have hmod : (q * x) % (2 * d) = (q * u) % (2 * d) := by
      rw [Nat.mul_mod q x, Nat.mul_mod q u, Nat.mod_eq_of_lt hu]
    rw [hmod, p.extra_mod_2d hd]
  rw [hFqx]
  unfold F
  change b * (p.A * (p.M * x) + p.extra d u) ≤ p.A * (p.M * (q * x)) + p.extra d (q * u)
  rw [Nat.mul_add]
  have hlin : p.A * (p.M * (q * x)) = b * (p.A * (p.M * x)) + (q - b) * (p.A * (p.M * x)) := by
    rw [← Nat.add_mul, show b + (q - b) = q by omega, Nat.mul_left_comm q p.A, Nat.mul_left_comm q p.M]
  rw [hlin]
  have hux' : (q - b) * (p.A * (p.M * u)) ≤ (q - b) * (p.A * (p.M * x)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hux))
  suffices hgoal : b * p.extra d u ≤ (q - b) * (p.A * (p.M * u)) + p.extra d (q * u) by omega
  let i := (p.M * u) / d
  let r := (p.M * u) % d
  have hr : r < d := Nat.mod_lt _ hd
  have hi_lt : i < p.P := by
    unfold i P
    have : p.M * u < 2 * p.M * d := by
      rw [show 2 * p.M * d = p.M * (2 * d) by rw [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm 2 d]]
      exact Nat.mul_lt_mul_of_pos_left hu p.hM
    exact (Nat.div_lt_iff_lt_mul hd).mpr this
  have heq : p.M * u = i * d + r := by
    have := Nat.div_add_mod (p.M * u) d; rw [Nat.mul_comm d i] at this; exact this.symm
  let j := (q * r) / d
  let s := (q * r) % d
  have hs : s < d := Nat.mod_lt _ hd
  have hj_lt : j < q := (Nat.div_lt_iff_lt_mul hd).mpr (Nat.mul_lt_mul_of_pos_left hr hq)
  have hqr : q * r = j * d + s := by
    have := Nat.div_add_mod (q * r) d; rw [Nat.mul_comm d j] at this; exact this.symm
  have heq_qu : p.M * (q * u) = (q * i + j) * d + s := by
    rw [Nat.mul_left_comm p.M q u, heq, Nat.mul_add, ← Nat.mul_assoc q i d, hqr, Nat.add_mul]
    omega
  rw [p.extra_eq hr heq, p.extra_eq hs heq_qu, heq]
  -- Multiply by `q` and take convex combination of endpoints `j` (weight `d - s`) and `j + 1` (weight `s`)!
  apply Nat.le_of_mul_le_mul_left _ hq
  have w0 := Nat.mul_le_mul_left (d - s) (hvert i j hi_lt (by omega))
  have w1 := Nat.mul_le_mul_left s (hvert i (j + 1) hi_lt (by omega))
  have hsum := Nat.add_le_add w0 w1
  have hL : (d - s) * (b * ((q - j) * p.Gmod i + j * p.Gmod (i + 1))) +
      s * (b * ((q - (j + 1)) * p.Gmod i + (j + 1) * p.Gmod (i + 1))) =
      q * (b * ((d - r) * p.Gmod i + r * p.Gmod (i + 1))) := by
    have e0 : (d - s) * (b * ((q - j) * p.Gmod i + j * p.Gmod (i + 1))) =
        b * ((d - s) * (q - j) * p.Gmod i + (d - s) * j * p.Gmod (i + 1)) := by
      rw [Nat.mul_left_comm (d - s) b, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
    have e1 : s * (b * ((q - (j + 1)) * p.Gmod i + (j + 1) * p.Gmod (i + 1))) =
        b * (s * (q - (j + 1)) * p.Gmod i + s * (j + 1) * p.Gmod (i + 1)) := by
      rw [Nat.mul_left_comm s b, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
    rw [e0, e1, ← Nat.mul_add b, Nat.mul_left_comm q b]
    congr 1
    rw [Nat.mul_add q ((d - r) * p.Gmod i), ← Nat.mul_assoc q (d - r), ← Nat.mul_assoc q r]
    have c0 : (d - s) * (q - j) * p.Gmod i + s * (q - (j + 1)) * p.Gmod i = q * (d - r) * p.Gmod i := by
      rw [← Nat.add_mul]
      congr 1
      have hqd : q * d = q * (d - r) + q * r := by rw [← Nat.mul_add, show (d - r) + r = d by omega]
      have hdq : (d - s) * (q - j) + (d - s) * j = (d - s) * q := by
        rw [← Nat.mul_add, show (q - j) + j = q by omega]
      have hsq : s * (q - (j + 1)) + s * (j + 1) = s * q := by
        rw [← Nat.mul_add, show (q - (j + 1)) + (j + 1) = q by omega]
      have htot : (d - s) * q + s * q = d * q := by rw [← Nat.add_mul, show (d - s) + s = d by omega]
      have hjs : (d - s) * j + s * (j + 1) = j * d + s := by
        rw [Nat.mul_add s j 1, Nat.mul_one, ← Nat.add_assoc, ← Nat.add_mul,
            show (d - s) + s = d by omega, Nat.mul_comm d j]
      have hdq_comm : d * q = q * d := Nat.mul_comm d q
      omega
    have c1 : (d - s) * j * p.Gmod (i + 1) + s * (j + 1) * p.Gmod (i + 1) = q * r * p.Gmod (i + 1) := by
      rw [← Nat.add_mul]
      congr 1
      rw [Nat.mul_add s j 1, Nat.mul_one, ← Nat.add_assoc, ← Nat.add_mul,
          show (d - s) + s = d by omega, Nat.mul_comm d j, hqr]
    omega
  have hR : (d - s) * (p.A * (q - b) * (q * i + j) + q * p.Gmod (q * i + j)) +
      s * (p.A * (q - b) * (q * i + (j + 1)) + q * p.Gmod (q * i + (j + 1))) =
      q * ((q - b) * (p.A * (i * d + r)) + ((d - s) * p.Gmod (q * i + j) + s * p.Gmod (q * i + j + 1))) := by
    have hA : (d - s) * (p.A * (q - b) * (q * i + j)) + s * (p.A * (q - b) * (q * i + (j + 1))) =
        q * ((q - b) * (p.A * (i * d + r))) := by
      have t0 : (d - s) * (p.A * (q - b) * (q * i + j)) = p.A * (q - b) * ((d - s) * (q * i + j)) := by ac_rfl
      have t1 : s * (p.A * (q - b) * (q * i + (j + 1))) = p.A * (q - b) * (s * (q * i + (j + 1))) := by ac_rfl
      have tR : q * ((q - b) * (p.A * (i * d + r))) = p.A * (q - b) * (q * (i * d + r)) := by ac_rfl
      rw [t0, t1, ← Nat.mul_add, tR]
      congr 1
      have h1 : (d - s) * (q * i + j) + s * (q * i + j + 1) = d * (q * i + j) + s := by
        rw [Nat.mul_add s (q * i + j) 1, Nat.mul_one, ← Nat.add_assoc, ← Nat.add_mul,
            show (d - s) + s = d by omega]
      rw [show q * i + (j + 1) = q * i + j + 1 by omega, h1, Nat.mul_add d (q * i) j,
          Nat.mul_add q (i * d) r, hqr]
      have : d * (q * i) = q * (i * d) := by ac_rfl
      have : d * j = j * d := Nat.mul_comm d j
      omega
    have hG0 : (d - s) * (q * p.Gmod (q * i + j)) = q * ((d - s) * p.Gmod (q * i + j)) := by
      rw [Nat.mul_left_comm]
    have hG1 : s * (q * p.Gmod (q * i + (j + 1))) = q * (s * p.Gmod (q * i + j + 1)) := by
      rw [show q * i + (j + 1) = q * i + j + 1 by omega, Nat.mul_left_comm]
    rw [Nat.mul_add (d - s), Nat.mul_add s, Nat.mul_add q, Nat.mul_add q, hG0, hG1]
    omega
  rw [hL, hR] at hsum
  exact hsum

end Profile

/-! ### Decidable Boolean Checkers for Finite Certificates (Kernel `decide` Only) -/

def allBelow (n : Nat) (f : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => f k && allBelow k f

theorem allBelow_sound {n : Nat} {f : Nat → Bool} (h : allBelow n f = true) :
    ∀ i, i < n → f i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ k ih =>
    simp only [allBelow, Bool.and_eq_true] at h
    intro i hi
    by_cases he : i = k
    · subst he; exact h.1
    · exact ih h.2 i (by omega)

def checkMono (p : Profile) : Bool :=
  allBelow p.P (fun q => decide (p.Gmod q ≤ p.A + p.Gmod (q + 1)))

theorem checkMono_sound (p : Profile) (h : checkMono p = true) :
    ∀ q, q < p.P → p.Gmod q ≤ p.A + p.Gmod (q + 1) := by
  intro q hq
  exact of_decide_eq_true (allBelow_sound h q hq)

def checkSub (p : Profile) : Bool :=
  allBelow p.P (fun i => allBelow p.P (fun j => decide (p.Gmod (i + j) ≤ p.Gmod i + p.Gmod j)))

theorem checkSub_sound (p : Profile) (h : checkSub p = true) :
    ∀ i j, i < p.P → j < p.P → p.Gmod (i + j) ≤ p.Gmod i + p.Gmod j := by
  intro i j hi hj
  exact of_decide_eq_true (allBelow_sound (allBelow_sound h i hi) j hj)

def checkGlue (p : Profile) : Bool :=
  let cIntGt := allBelow p.P (fun q1 => allBelow q1 (fun q2 =>
    decide (p.Gmod q1 + p.Gmod q2 ≤ p.A * q1 + p.Gmod (2 * q1 + q2) ∧
      p.Gmod (q1 + 1) + p.Gmod q2 ≤ p.A * (q1 + 1) + p.Gmod (2 * (q1 + 1) + q2) ∧
      p.Gmod q1 + p.Gmod (q2 + 1) ≤ p.A * q1 + p.Gmod (2 * q1 + q2 + 1) ∧
      p.Gmod (q1 + 1) + p.Gmod (q2 + 1) ≤ p.A * (q1 + 1) + p.Gmod (2 * (q1 + 1) + q2 + 1))))
  let cHalfGt := allBelow p.P (fun q1 => allBelow q1 (fun q2 =>
    decide ((p.Gmod q1 + p.Gmod (q1 + 1)) + 2 * p.Gmod q2 ≤
        p.A * (2 * q1 + 1) + 2 * p.Gmod (2 * q1 + q2 + 1) ∧
      (p.Gmod q1 + p.Gmod (q1 + 1)) + 2 * p.Gmod (q2 + 1) ≤
        p.A * (2 * q1 + 1) + 2 * p.Gmod (2 * q1 + q2 + 2))))
  let cIntLe := allBelow p.P (fun q2 => allBelow (q2 + 1) (fun q1 =>
    decide (p.Gmod q1 + p.Gmod q2 ≤ p.A * (p.P + q1) + p.Gmod (2 * q1 + q2) ∧
      p.Gmod (q1 + 1) + p.Gmod q2 ≤ p.A * (p.P + q1 + 1) + p.Gmod (2 * (q1 + 1) + q2) ∧
      p.Gmod q1 + p.Gmod (q2 + 1) ≤ p.A * (p.P + q1) + p.Gmod (2 * q1 + q2 + 1) ∧
      p.Gmod (q1 + 1) + p.Gmod (q2 + 1) ≤ p.A * (p.P + q1 + 1) + p.Gmod (2 * (q1 + 1) + q2 + 1))))
  let cHalfLe := allBelow p.P (fun q2 => allBelow (q2 + 1) (fun q1 =>
    decide ((p.Gmod q1 + p.Gmod (q1 + 1)) + 2 * p.Gmod q2 ≤
        p.A * (2 * (p.P + q1) + 1) + 2 * p.Gmod (2 * q1 + q2 + 1) ∧
      (p.Gmod q1 + p.Gmod (q1 + 1)) + 2 * p.Gmod (q2 + 1) ≤
        p.A * (2 * (p.P + q1) + 1) + 2 * p.Gmod (2 * q1 + q2 + 2))))
  let cDiag := allBelow p.P (fun q =>
    decide (p.Gmod q + p.Gmod q ≤ p.A * q + p.Gmod (3 * q) ∧
      (p.Gmod q + p.Gmod (q + 1)) + 2 * p.Gmod q ≤ p.A * (2 * q + 1) + 2 * p.Gmod (3 * q + 1) ∧
      p.Gmod (q + 1) + p.Gmod q ≤ p.A * (q + 1) + p.Gmod (3 * q + 2) ∧
      p.Gmod (q + 1) + p.Gmod (q + 1) ≤ p.A * (q + 1) + p.Gmod (3 * q + 3) ∧
      2 * (2 * p.Gmod q + p.Gmod (q + 1)) ≤ p.A * (3 * q + 1) + 3 * p.Gmod (3 * q + 1) ∧
      2 * (p.Gmod q + 2 * p.Gmod (q + 1)) ≤ p.A * (3 * q + 2) + 3 * p.Gmod (3 * q + 2)))
  cIntGt && cHalfGt && cIntLe && cHalfLe && cDiag

theorem checkGlue_sound (p : Profile) (h : checkGlue p = true) : Profile.GlueCert p := by
  unfold checkGlue at h
  simp only [Bool.and_eq_true] at h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro q1 q2 hlt hq1
    exact of_decide_eq_true (allBelow_sound (allBelow_sound h.1.1.1.1 q1 hq1) q2 hlt)
  · intro q1 q2 hlt hq1
    exact of_decide_eq_true (allBelow_sound (allBelow_sound h.1.1.1.2 q1 hq1) q2 hlt)
  · intro q1 q2 hle hq2
    exact of_decide_eq_true (allBelow_sound (allBelow_sound h.1.1.2 q2 hq2) q1 (by omega))
  · intro q1 q2 hle hq2
    exact of_decide_eq_true (allBelow_sound (allBelow_sound h.1.2 q2 hq2) q1 (by omega))
  · intro q hq
    exact of_decide_eq_true (allBelow_sound h.2 q hq)

def checkCap (p : Profile) (cn cd : Nat) : Bool :=
  allBelow (p.P + 1) (fun i => decide (cd * p.Gmod i ≤ (cn - cd) * p.A * i))

theorem checkCap_sound (p : Profile) (cn cd : Nat) (h : checkCap p cn cd = true) :
    ∀ i, i ≤ p.P → cd * p.Gmod i ≤ (cn - cd) * p.A * i := by
  intro i hi
  exact of_decide_eq_true (allBelow_sound h i (by omega))

def checkLift1D (p : Profile) (b q : Nat) : Bool :=
  allBelow p.P (fun i => allBelow (q + 1) (fun j =>
    decide (b * ((q - j) * p.Gmod i + j * p.Gmod (i + 1)) ≤
      p.A * (q - b) * (q * i + j) + q * p.Gmod (q * i + j))))

theorem checkLift1D_sound (p : Profile) (b q : Nat) (h : checkLift1D p b q = true) :
    ∀ i j, i < p.P → j ≤ q →
      b * ((q - j) * p.Gmod i + j * p.Gmod (i + 1)) ≤
        p.A * (q - b) * (q * i + j) + q * p.Gmod (q * i + j) := by
  intro i j hi hj
  exact of_decide_eq_true (allBelow_sound (allBelow_sound h i hi) j (by omega))

end SharpDoublingBarrier
