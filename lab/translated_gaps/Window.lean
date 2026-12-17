import Gap

/-!
Uniform bounds on shortfalls of the adjacent gap over translates of an interval.
The arithmetic and the exact estimate use only Std and Adjacent.buffered.
-/

set_option autoImplicit false
noncomputable section
namespace Adjacent.Window

/-- Sum of the rank changes over h translated intervals of width w. -/
def cost (k x w : Nat) : Nat → Nat
  | 0 => 0
  | h+1 => cost k x w h + (r k (x+w+h) - r k (x+h))

/-- Number of lengths N in [x,x+h) with r_(k+1)(N) ≤ r_k(N) + b. -/
def bad (k b x : Nat) : Nat → Nat
  | 0 => 0
  | h+1 => bad k b x h + if r (k+1) (x+h) ≤ r k (x+h) + b then 1 else 0

theorem telescope (k x w h : Nat) :
    cost k x (w+1) h = cost k x w h + (r k (x+w+h) - r k (x+w)) := by
  induction h with
  | zero => simp [cost]
  | succ h ih =>
    rw [cost, ih, cost.eq_2 k x w h]
    rw [show x+(w+1)+h = x+w+(h+1) by omega]
    have h₁ := mono k (show x+w ≤ x+w+h by omega)
    have h₂ := mono k (show x+w+h ≤ x+w+(h+1) by omega)
    have h₃ := mono k (show x+h ≤ x+w+h by omega)
    omega

theorem bound_cost (k x w h : Nat) :
    cost k x w h ≤ w * r k h := by
  induction w with
  | zero =>
    simp only [Nat.zero_mul]
    induction h with
    | zero => exact Nat.le_refl _
    | succ h ih => simpa [cost] using ih
  | succ w ih =>
    rw [telescope, Nat.succ_mul]
    have := subadd k (x+w) h
    omega

theorem bad_le (k b x h : Nat) : bad k b x h ≤ h := by
  induction h with
  | zero => exact Nat.le_refl _
  | succ h ih => rw [bad]; split <;> omega

theorem bad_split (k b x u v : Nat) :
    bad k b x (u+v) = bad k b x u + bad k b (x+u) v := by
  induction v with
  | zero => simp [bad]
  | succ v ih =>
    rw [← Nat.add_assoc, bad, ih, bad.eq_2 k b (x+u) v]
    simp only [Nat.add_assoc]

theorem bad_shift (k b x w h : Nat) :
    bad k b x h ≤ w + bad k b (x+w) h := by
  have h₁ := bad_split k b x h w
  have h₂ := bad_split k b x w h
  rw [Nat.add_comm h w] at h₁
  have := bad_le k b x w
  omega

/-- Exact estimate away from the first 2m−1 lengths. -/
theorem translated (k b x m h : Nat) (hk : 0 < k) :
    bad k b (x+(2*m-1)) h * (r (k+1) m - b) ≤ (2*m-1) * r k h := by
  apply Nat.le_trans _ (bound_cost k x (2*m-1) h)
  induction h with
  | zero => simp [bad, cost]
  | succ h ih =>
    rw [cost, bad, Nat.add_mul]
    split
    next he =>
      rw [Nat.one_mul]
      have s := buffered k (x+h) m hk
      rw [show x+h+(m-1)+m = x+(2*m-1)+h by omega] at s
      omega
    next => simpa only [Nat.zero_mul, Nat.add_zero] using
      Nat.le_trans ih (Nat.le_add_right _ (r k (x+(2*m-1)+h) - r k (x+h)))

/-- Uniform over *all* translates, including windows starting before the buffer. -/
theorem uniform (k b x m h : Nat) (hk : 0 < k) :
    (bad k b x h - (2*m-1)) * (r (k+1) m - b) ≤ (2*m-1) * r k h := by
  have := bad_shift k b x (2*m-1) h
  exact Nat.le_trans (Nat.mul_le_mul_right _ (show
    bad k b x h - (2*m-1) ≤ bad k b (x+(2*m-1)) h by omega))
    (translated k b x m h hk)

theorem singleton (k : Nat) (hk : 2 ≤ k) : 1 ≤ r k 1 := by
  change [0].length ≤ r k 1
  refine upper _ _ _ ⟨by simp, by simp, ?_⟩
  intro a d hd terms
  have := terms 1 (by omega)
  simp only [List.mem_singleton, Nat.one_mul] at this
  omega

theorem witness (k b : Nat) (hk : 2 ≤ k) : b+1 ≤ r (k+1) (2^b) := by
  induction b with
  | zero => exact singleton (k+1) (by omega)
  | succ b ih =>
    have hp := Nat.two_pow_pos b
    have hs := buffered k 1 (2^b) (by omega)
    rw [Nat.pow_succ]
    rw [show 1+(2^b-1)+2^b = 2^b*2 by omega] at hs
    have := singleton k hk
    omega

theorem fixed_threshold (k b x h : Nat) (hk : 2 ≤ k) :
    bad k b x h ≤ (2*(2^b)-1) * (1 + r k h) := by
  have hw := witness k b hk
  have hu := uniform k b x (2^b) h (by omega)
  have := Nat.mul_le_mul_left (bad k b x h - (2*(2^b)-1))
    (show 1 ≤ r (k+1) (2^b) - b by omega)
  rw [Nat.mul_one] at this
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- Integer form of r_k(h) = o(h). -/
def Sparse (k : Nat) : Prop := ∀ q : Nat, ∃ H, ∀ h ≥ H, q * r k h ≤ h

/-- The quantifier over translates is inside the uniform tail in h. -/
def UniformGap (k : Nat) : Prop :=
  ∀ b q : Nat, ∃ H, ∀ h ≥ H, ∀ x : Nat, q * bad k b x h ≤ h

theorem of_sparse (k : Nat) (hk : 2 ≤ k) (hs : Sparse k) : UniformGap k := by
  intro b q
  let c := q * (2*(2^b)-1)
  obtain ⟨H,hH⟩ := hs (2*c)
  refine ⟨H + 2*c, ?_⟩
  intro h hh x
  have hc := hH h (by omega)
  have lim := Nat.mul_le_mul_left q (fixed_threshold k b x h hk)
  rw [← Nat.mul_assoc, Nat.mul_add, Nat.mul_one] at lim
  change q * bad k b x h ≤ c + c * r k h at lim
  rw [Nat.mul_assoc] at hc
  omega

#print axioms translated
#print axioms uniform
#print axioms fixed_threshold
#print axioms of_sparse

end Adjacent.Window
