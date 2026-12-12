/-!
# A finite, one-sided test for dyadic losses

Lean 4.35, core only.  At a starting length n take R i = f (2^i n).
The test is a bound on the upward change of consecutive growth ratios.
No assertion about the unknown local ratios of the extremal function is made.
-/

namespace RampCriterion

/-- Sum of the first h nonnegative integers. -/
def tri : Nat → Nat
  | 0 => 0
  | h+1 => tri h + h

theorem tri_twice (h : Nat) : 2 * tri h = h * (h-1) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [tri, Nat.mul_add, ih, Nat.succ_sub_one, Nat.succ_mul h h]
    cases h with
    | zero => rfl
    | succ j =>
      rw [Nat.succ_sub_one, Nat.mul_succ (j+1) j]
      omega

/-- Testing one side of the discrete log-concavity inequality, with slack p/q. -/
def LocalControl (R : Nat → Nat) (p q h : Nat) : Prop :=
  ∀ i, i+1 < h → q * R i * R (i+2) ≤ p * R (i+1) * R (i+1)

private theorem ratio (R : Nat → Nat) (pos : ∀ i, 0 < R i)
    {p q h : Nat} (control : LocalControl R p q h) (i : Nat) (hi : i < h) :
    R (i+1) * R 0 * q^i ≤ R i * R 1 * p^i := by
  induction i with
  | zero => simp [Nat.mul_comm]
  | succ i ih =>
    have prev := ih (by omega)
    have step := control i hi
    apply Nat.le_of_mul_le_mul_left _ (pos i)
    calc
      _ = (q * R i * R (i+2)) * (R 0 * q^i) := by
        rw [Nat.pow_succ]
        ac_rfl
      _ ≤ (p * R (i+1) * R (i+1)) * (R 0 * q^i) :=
        Nat.mul_le_mul_right _ step
      _ = (p * R (i+1)) * (R (i+1) * R 0 * q^i) := by ac_rfl
      _ ≤ (p * R (i+1)) * (R i * R 1 * p^i) :=
        Nat.mul_le_mul_left _ prev
      _ = _ := by rw [Nat.pow_succ]; ac_rfl

/-- Multiply the h bounds on consecutive ratios. All divisions are cleared. -/
theorem telescope (R : Nat → Nat) (pos : ∀ i, 0 < R i)
    {p q h : Nat} (control : LocalControl R p q h) :
    R h * R 0 ^ h * q ^ tri h ≤ R 0 * R 1 ^ h * p ^ tri h := by
  induction h with
  | zero => simp [tri]
  | succ h ih =>
    have earlier := ih (fun i hi => control i (by omega))
    have last := ratio R pos control h (by omega)
    apply Nat.le_of_mul_le_mul_left _ (pos h)
    calc
      _ = (R (h+1) * R 0 * q^h) * (R h * R 0 ^ h * q ^ tri h) := by
        rw [tri, Nat.pow_add q (tri h) h, Nat.pow_succ]
        ac_rfl
      _ ≤ (R h * R 1 * p^h) * (R 0 * R 1 ^ h * p ^ tri h) :=
        Nat.mul_le_mul last earlier
      _ = _ := by rw [tri, Nat.pow_add p (tri h) h, Nat.pow_succ]; ac_rfl

/-- Given a lower bound A/B on the full growth, the first growth ratio cannot
be smaller than ((A/B) (q/p)^tri(h))^(1/h). The inequality is polynomial. -/
theorem product_bound (R : Nat → Nat) (pos : ∀ i, 0 < R i)
    {p q h A B : Nat} (control : LocalControl R p q h) (growth : A * R 0 ≤ B * R h) :
    A * R 0 ^ h * q ^ tri h ≤ B * R 1 ^ h * p ^ tri h := by
  apply Nat.le_of_mul_le_mul_left _ (pos 0)
  calc
    _ = (A * R 0) * (R 0 ^ h * q ^ tri h) := by ac_rfl
    _ ≤ (B * R h) * (R 0 ^ h * q ^ tri h) := Nat.mul_le_mul_right _ growth
    _ = B * (R h * R 0 ^ h * q ^ tri h) := by ac_rfl
    _ ≤ B * (R 0 * R 1 ^ h * p ^ tri h) := Nat.mul_le_mul_left _ (telescope R pos control)
    _ = _ := by ac_rfl

/-- An additive counterpart for integer units. -/
def blockSum (d : Nat → Nat) : Nat → Nat
  | 0 => 0
  | h+1 => blockSum d h + d h

private theorem first_le (d : Nat → Nat) {e h : Nat}
    (drop : ∀ i, i+1 < h → d i ≤ d (i+1) + e) (i : Nat) (hi : i < h) :
    d 0 ≤ d i + i * e := by
  induction i with
  | zero => simp
  | succ i ih =>
    have prev := ih (by omega)
    have step := drop i hi
    rw [Nat.succ_mul]
    omega

theorem additive_bound (d : Nat → Nat) {e h B : Nat}
    (drop : ∀ i, i+1 < h → d i ≤ d (i+1) + e) (budget : blockSum d h ≤ B) :
    h * d 0 ≤ B + tri h * e := by
  suffices h * d 0 ≤ blockSum d h + tri h * e by omega
  clear budget
  induction h with
  | zero => simp
  | succ h ih =>
    have prev := ih (fun i hi => drop i (by omega))
    have step := first_le d drop h (by omega)
    rw [Nat.succ_mul, blockSum, tri, Nat.add_mul]
    omega

/-- For any strict gap a < b, an arbitrarily small local slack (q+1)/q
survives a fixed finite power k. Only positive integers appear in the test. -/
private theorem slack (k : Nat) (a b : Nat) (gap : a < b) :
    ∃ N : Nat, ∀ q, N ≤ q → a * (q+1)^k < b * q^k := by
  induction k generalizing a b with
  | zero => exact ⟨0, fun q _ => by simpa using gap⟩
  | succ k ih =>
    obtain ⟨N,hN⟩ := ih (2*a) (2*a+1) (by omega)
    refine ⟨N + (2*a+1), ?_⟩
    intro q hq
    have gap' : (2*a+1) * (q+1) ≤ (2*b) * q := by
      calc
        _ = (2*a+1) * q + (2*a+1) := Nat.mul_succ _ _
        _ ≤ (2*a+1) * q + q := Nat.add_le_add_left (by omega) _
        _ = (2*a+1+1) * q := (Nat.succ_mul _ _).symm
        _ ≤ _ := Nat.mul_le_mul_right q (by omega)
    apply Nat.lt_of_mul_lt_mul_left (a := 2)
    calc
      _ = (2*a * (q+1)^k) * (q+1) := by rw [Nat.pow_succ]; ac_rfl
      _ < ((2*a+1) * (q+1)) * q^k := by
        rw [Nat.mul_right_comm (2*a+1)]
        exact Nat.mul_lt_mul_of_pos_right (hN q (by omega)) (by omega)
      _ ≤ (2*b * q) * q^k := Nat.mul_le_mul_right _ gap'
      _ = _ := by rw [Nat.pow_succ]; ac_rfl

/-- Every rational rate a/b below 2 is strictly exceeded on some fixed
dyadic block, uniformly in its starting length, with a rational margin. -/
def UniformBlocks (f : Nat → Nat) : Prop :=
  ∀ a b : Nat, a < 2*b → ∃ h A B : Nat, 0 < h ∧ 0 < B ∧ B * a^h < A * b^h ∧
    ∀ n, 0 < n → A * f n ≤ B * f (2^h * n)

/-- With f(2n) ≤ 2 f(n) and positive values this says f(2n)/f(n) tends to 2. -/
def FullDoubling (f : Nat → Nat) : Prop :=
  ∀ a b : Nat, a < 2*b → ∃ N, ∀ n, N ≤ n → a * f n ≤ b * f (2*n)

/-- The limsup of f(n) f(4n) / f(2n)^2 is at most 1. -/
def OneSided (f : Nat → Nat) : Prop :=
  ∀ p q : Nat, 0 < q → q < p → ∃ N, ∀ n, N ≤ n →
    q * f n * f (4*n) ≤ p * f (2*n) * f (2*n)

private theorem block_control (f : Nat → Nat) {p q N : Nat}
    (event : ∀ n, N ≤ n → q * f n * f (4*n) ≤ p * f (2*n) * f (2*n))
    {n : Nat} (hn : N ≤ n) (h : Nat) :
    LocalControl (fun i => f (2^i * n)) p q h := by
  intro i _
  have large : N ≤ 2^i * n :=
    Nat.le_trans hn (Nat.le_mul_of_pos_left n (Nat.pow_pos (by decide)))
  have one : 2^(i+1) * n = 2 * (2^i * n) := by
    rw [Nat.pow_succ]; ac_rfl
  have two : 2^(i+2) * n = 4 * (2^i * n) := by
    rw [Nat.pow_add 2 i 2, show (2:Nat)^2 = 4 from rfl]; ac_rfl
  simp only [one, two]
  exact event _ large

/-- No sparse doubling losses under uniform block growth and one-sided
asymptotic log-concavity. This direction needs no upper doubling bound. -/
theorem full_of_oneSided (f : Nat → Nat) (positive : ∀ n, 0 < n → 0 < f n)
    (blocks : UniformBlocks f) (localBound : OneSided f) : FullDoubling f := by
  intro a b hab
  obtain ⟨h,A,B,_,_,gap,growth⟩ := blocks a b hab
  obtain ⟨K,hK⟩ := slack (tri h) _ _ gap
  let q := K+1
  have small := hK q (by unfold q; omega)
  obtain ⟨N,hN⟩ := localBound (q+1) q (by unfold q; omega) (by omega)
  refine ⟨N+1, ?_⟩
  intro n hn
  have hn' : 0 < n := by omega
  have pos : ∀ i : Nat, 0 < f (2^i * n) := fun i =>
    positive _ (Nat.mul_pos (Nat.pow_pos (by decide)) hn')
  have control := block_control f hN (n := n) (by omega) h
  have lower : A * f (2^0 * n) ≤ B * f (2^h * n) := by
    simpa using growth n hn'
  have bound := product_bound _ pos control lower
  simp only [Nat.pow_zero, Nat.one_mul, Nat.pow_one] at bound
  apply Nat.le_of_not_lt
  intro bad
  have wrong := Nat.pow_le_pow_left (Nat.le_of_lt bad) h
  rw [Nat.mul_pow, Nat.mul_pow] at wrong
  exact (Nat.not_lt_of_ge (Nat.mul_le_mul_left (b^h) bound)) (by
    calc
      _ = (B * (q+1)^tri h) * (b^h * f (2*n)^h) := by ac_rfl
      _ ≤ (B * (q+1)^tri h) * (a^h * f n^h) := Nat.mul_le_mul_left _ wrong
      _ = (B * a^h * (q+1)^tri h) * f n^h := by ac_rfl
      _ < (A * b^h * q^tri h) * f n^h :=
        Nat.mul_lt_mul_of_pos_right small (Nat.pow_pos (positive n hn'))
      _ = _ := by ac_rfl)

theorem oneSided_of_full (f : Nat → Nat)
    (upper : ∀ n, 0 < n → f (2*n) ≤ 2 * f n)
    (full : FullDoubling f) : OneSided f := by
  intro p q hq hp
  obtain ⟨N,hN⟩ := full (2*q) p (by omega)
  refine ⟨N+1, ?_⟩
  intro n hn
  have step : f (4*n) ≤ 2 * f (2*n) := by
    rw [show 4*n = 2*(2*n) by omega]
    exact upper _ (by omega)
  calc
    _ ≤ q * f n * (2 * f (2*n)) := Nat.mul_le_mul_left _ step
    _ = (2*q * f n) * f (2*n) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (hN n (by omega))

/-- A sharp local condition in the presence of uniform block growth. -/
theorem criterion (f : Nat → Nat) (positive : ∀ n, 0 < n → 0 < f n)
    (upper : ∀ n, 0 < n → f (2*n) ≤ 2 * f n) (blocks : UniformBlocks f) :
    FullDoubling f ↔ OneSided f :=
  ⟨oneSided_of_full f upper, full_of_oneSided f positive blocks⟩

/-- Dyadic values exceed every subcritical exponential, by arbitrarily
large factors. This follows, for instance, from f(2^k) = 2^(k-o(k)). -/
def DyadicGrowth (f : Nat → Nat) : Prop :=
  ∀ a b : Nat, a < 2*b → ∀ D : Nat, ∃ k : Nat, D * a^k < f (2^k) * b^k

/-- Uniform block growth is automatic under a fixed-loss padded product
and a dyadic growth condition involving only powers of two. -/
theorem blocks_of_product (f : Nat → Nat) {C : Nat} (hC : 0 < C)
    (prod : ∀ m n, 0 < m → 0 < n → f m * f n ≤ C * f (2*m*n))
    (growth : DyadicGrowth f) : UniformBlocks f := by
  intro a b hab
  obtain ⟨k, gap⟩ := growth a b hab (C*a)
  refine ⟨k+1, f (2^k), C, by omega, hC, ?_, ?_⟩
  · calc
      _ = C*a * a^k := by rw [Nat.pow_succ]; ac_rfl
      _ < f (2^k) * b^k := gap
      _ ≤ f (2^k) * b^(k+1) := by
        rw [Nat.pow_succ]
        exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right (b^k) (by omega))
  · intro n hn
    rw [Nat.pow_succ, Nat.mul_comm (2^k) 2]
    exact prod _ _ (Nat.pow_pos (by decide)) hn

theorem criterion_of_product (f : Nat → Nat) (positive : ∀ n, 0 < n → 0 < f n)
    (upper : ∀ n, 0 < n → f (2*n) ≤ 2 * f n)
    {C : Nat} (hC : 0 < C)
    (prod : ∀ m n, 0 < m → 0 < n → f m * f n ≤ C * f (2*m*n))
    (growth : DyadicGrowth f) : FullDoubling f ↔ OneSided f :=
  criterion f positive upper (blocks_of_product f hC prod growth)

/-- A lower test for every rational rate below the integer scale m. -/
def FullScaling (f : Nat → Nat) (m : Nat) : Prop :=
  ∀ a b : Nat, a < m*b → ∃ N, ∀ n, N ≤ n → a * f n ≤ b * f (m*n)

def Subadditive (f : Nat → Nat) : Prop :=
  ∀ r s, 0 < r → 0 < s → f (r+s) ≤ f r + f s

/-- Subadditivity supplies the other side of every scaling test. -/
theorem scaling_upper (f : Nat → Nat) (sub : Subadditive f)
    (m n : Nat) (hm : 0 < m) (hn : 0 < n) : f (m*n) ≤ m * f n := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [Nat.succ_mul (m+1) n, Nat.succ_mul (m+1) (f n)]
      exact Nat.le_trans (sub _ n (Nat.mul_pos (by omega) hn) hn)
        (Nat.add_le_add_right (ih (by omega)) _)

/-- A loss at a smaller integer scale survives extension by extra blocks.
Hence the full-growth property passes down from every larger integer. -/
theorem scaling_down (f : Nat → Nat) (sub : Subadditive f)
    {m M : Nat} (hm : 0 < m) (le : m ≤ M)
    (large : FullScaling f M) : FullScaling f m := by
  obtain ⟨j,rfl⟩ := Nat.le.dest le
  clear le
  induction j with
  | zero => exact large
  | succ j ih =>
    apply ih
    intro a b ha
    have enlarged : a + b < (m + (j+1))*b := by
      rw [← Nat.add_assoc, Nat.succ_mul (m+j)]
      omega
    obtain ⟨N,hN⟩ := large (a+b) b enlarged
    refine ⟨N+1, ?_⟩
    intro n hn
    have hn' : 0 < n := by omega
    have cut := sub ((m+j)*n) n (Nat.mul_pos (by omega) hn') hn'
    apply Nat.le_of_add_le_add_right (b := b * f n)
    calc
      _ = (a+b) * f n := (Nat.add_mul _ _ _).symm
      _ ≤ b * f ((m + (j+1))*n) := hN n (by omega)
      _ = b * f ((m+j)*n + n) := by rw [← Nat.add_assoc, Nat.succ_mul (m+j)]
      _ ≤ b * (f ((m+j)*n) + f n) := Nat.mul_le_mul_left _ cut
      _ = _ := Nat.mul_add _ _ _

/-- At the successive scales use (2a+1)/(4b) and 4a/(2a+1).
Their product is a/b, and both lie strictly below the target rates. -/
private theorem double_scale (f : Nat → Nat) (full : FullDoubling f)
    {m : Nat} (hm : 0 < m) (prev : FullScaling f m) : FullScaling f (2*m) := by
  intro a b ha
  rw [Nat.mul_assoc] at ha
  have small : 2*a+1 < m*(4*b) := by
    rw [Nat.mul_left_comm m 4]
    omega
  obtain ⟨N,hN⟩ := prev (2*a+1) (4*b) small
  obtain ⟨K,hK⟩ := full (4*a) (2*a+1) (by omega)
  refine ⟨N+K, ?_⟩
  intro n hn
  have hn' : K ≤ m*n := Nat.le_trans (by omega) (Nat.le_mul_of_pos_left n hm)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*(2*a+1) by omega)
  calc
    _ = (4*a) * ((2*a+1) * f n) := by ac_rfl
    _ ≤ (4*a) * (4*b * f (m*n)) := Nat.mul_le_mul_left _ (hN n (by omega))
    _ = (4*b) * (4*a * f (m*n)) := by ac_rfl
    _ ≤ (4*b) * ((2*a+1) * f (2*(m*n))) := Nat.mul_le_mul_left _ (hK _ hn')
    _ = _ := by rw [Nat.mul_assoc 2 m n]; ac_rfl

/-- Full doubling gives full scaling at every fixed positive integer.
No monotonicity, product axiom, or growth axiom is needed here. -/
theorem scaling_of_doubling (f : Nat → Nat) (sub : Subadditive f)
    (full : FullDoubling f) (m : Nat) (hm : 0 < m) : FullScaling f m := by
  have powers : ∀ k : Nat, FullScaling f (2^k) := by
    intro k
    induction k with
    | zero =>
      intro a b ha
      simp only [Nat.pow_zero, Nat.one_mul] at ha ⊢
      exact ⟨0, fun n _ => Nat.mul_le_mul_right _ (Nat.le_of_lt ha)⟩
    | succ k ih =>
      rw [Nat.pow_succ, Nat.mul_comm (2^k) 2]
      exact double_scale f full (Nat.pow_pos (by decide)) ih
  exact scaling_down f sub hm (Nat.le_of_lt Nat.lt_two_pow_self) (powers m)

/-- Any one fixed integer scale m ≥ 2 detects the same property. -/
theorem scaling_iff (f : Nat → Nat) (sub : Subadditive f)
    (m : Nat) (hm : 2 ≤ m) : FullScaling f m ↔ FullDoubling f :=
  ⟨scaling_down f sub (by decide) hm, fun full =>
    scaling_of_doubling f sub full m (by omega)⟩

theorem scaling_criterion (f : Nat → Nat) (positive : ∀ n, 0 < n → 0 < f n)
    (sub : Subadditive f) (blocks : UniformBlocks f)
    (m : Nat) (hm : 2 ≤ m) : FullScaling f m ↔ OneSided f :=
  (scaling_iff f sub m hm).trans (criterion f positive
    (fun n hn => scaling_upper f sub 2 n (by decide) hn) blocks)

end RampCriterion

#print axioms RampCriterion.tri_twice
#print axioms RampCriterion.telescope
#print axioms RampCriterion.product_bound
#print axioms RampCriterion.additive_bound
#print axioms RampCriterion.criterion
#print axioms RampCriterion.criterion_of_product
#print axioms RampCriterion.scaling_upper
#print axioms RampCriterion.scaling_iff
#print axioms RampCriterion.scaling_criterion
