import Std

/-!
# Dyadic capacity estimates

A profile bounds admissible populations on consecutive subintervals. The
estimates concern arbitrary finite subadditive monotone profiles. All sums
and ratios are exact. No asymptotic assertion is used as a premise.
-/

namespace Dyadic

structure Profile (r : Nat → Nat) : Prop where
  zero : r 0 = 0
  pos : ∀ n, 0 < n → 0 < r n
  mono : ∀ {m n}, m ≤ n → r m ≤ r n
  sub : ∀ m n, r (m+n) ≤ r m + r n

def d (r : Nat → Nat) (j : Nat) : Rat := (r (2^j) : Rat) / ((2^j : Nat) : Rat)
def theta (r : Nat → Nat) (j : Nat) : Rat := 1 - d r (j+1) / d r j

def u (r : Nat → Nat) : Nat → Rat
  | 0 => 0
  | j+1 => let z := u r j / 2 + 2 * theta r j; if z ≤ 1 then z else 1

def win (f : Nat → Rat) (J : Nat) : Nat → Rat
  | 0 => 0
  | H+1 => win f J H + f (J+H)

def error (r : Nat → Nat) (ℓ h : Nat) (ζ : Rat) : Rat :=
  ζ + 2 * win (theta r) ℓ (h+1) + 2 * u r ℓ

variable {r : Nat → Nat}

theorem d_mul (r : Nat → Nat) (j : Nat) : d r j * ((2^j : Nat) : Rat) = r (2^j) :=
  Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.pow_pos (by decide))))

theorem d_pos (hr : Profile r) (j : Nat) : 0 < d r j := by
  apply Rat.lt_of_mul_lt_mul_right (c:=((2^j : Nat) : Rat)) _ Rat.natCast_nonneg
  rw [Rat.zero_mul, d_mul]
  exact Rat.natCast_pos.mpr (hr.pos _ (Nat.pow_pos (by decide)))

theorem d_step (hr : Profile r) (j : Nat) : d r (j+1) ≤ d r j := by
  apply Rat.le_of_mul_le_mul_right (c:=((2^(j+1) : Nat) : Rat)) _
    (Rat.natCast_pos.mpr (Nat.pow_pos (by decide)))
  have he : (2:Nat)^(j+1) = 2^j + 2^j := by rw [Nat.pow_succ]; omega
  rw [d_mul, he, Rat.natCast_add, Rat.mul_add, d_mul, ← Rat.natCast_add]
  exact Rat.natCast_le_natCast.mpr (hr.sub _ _)

theorem theta_mul (hr : Profile r) (j : Nat) :
    theta r j * d r j = d r j - d r (j+1) := by
  have h := Rat.div_mul_cancel (a := d r (j+1)) (Rat.ne_of_gt (d_pos hr j))
  rw [theta]
  grind

theorem theta_nn (hr : Profile r) (j : Nat) : 0 ≤ theta r j := by
  apply Rat.le_of_mul_le_mul_right _ (d_pos hr j)
  rw [theta_mul hr, Rat.zero_mul]
  have := d_step hr j
  grind

theorem u_bound (hr : Profile r) (j : Nat) : 0 ≤ u r j ∧ u r j ≤ 1 := by
  induction j with
  | zero => rw [u]; grind
  | succ j ih =>
    have ht := theta_nn hr j
    have he : u r j / 2 * 2 = u r j := Rat.div_mul_cancel (by decide)
    rw [u]
    split <;> grind

theorem u_step (r : Nat → Nat) (j : Nat) :
    2*u r (j+1) ≤ u r j + 4 * theta r j := by
  have he : u r j / 2 * 2 = u r j := Rat.div_mul_cancel (by decide)
  rw [u]
  split <;> grind

private theorem cap_step {a b c x y z t : Rat}
    (hc : 0 < c) (hb : b ≤ a)
    (hx : t ≤ b*c) (hy : t ≤ x*a*(c/2) + (a-b)*c)
    (hz : z*a = a-b) (hcap : y = if x/2 + 2*z ≤ 1 then x/2 + 2*z else 1) :
    t ≤ y * (b*c) := by
  have hdiff : 0 ≤ a - b := by grind
  have half : c / 2 * 2 = c := Rat.div_mul_cancel (by decide)
  have he : x / 2 * 2 = x := Rat.div_mul_cancel (by decide)
  split at hcap
  · rename_i hy'
    have p := Rat.mul_le_mul_of_nonneg_right hy' hdiff
    have q := Rat.mul_le_mul_of_nonneg_right p (Rat.le_of_lt hc)
    have w := congrArg (fun s : Rat => s * c) hz
    have s := congrArg (fun s : Rat => s * (x*a)) half
    have v := congrArg (fun s : Rat => s * a * c) he
    rw [hcap]
    grind
  · rw [hcap, Rat.one_mul]
    exact hx

private theorem from_residual (hr : Profile r) (j m : Nat) (hm : 2^j ≤ m)
    (ih : (r (m-2^j) : Rat) ≤ ((m-2^j : Nat) : Rat) * d r j + u r j * r (2^j)) :
    (r m : Rat) ≤ (m : Rat) * d r j + u r j * r (2^j) := by
  have hc : (r m : Rat) ≤ (r (2^j) : Rat) + r (m-2^j) := by
    rw [← Rat.natCast_add, Rat.natCast_le_natCast]
    have hs := hr.sub (2^j) (m-2^j)
    rwa [Nat.add_sub_of_le hm] at hs
  have hcast : (m : Rat) = ((2^j : Nat) : Rat) + ((m-2^j : Nat) : Rat) := by
    rw [← Rat.natCast_add, Nat.add_sub_of_le hm]
  have he := congrArg (fun s => s * d r j) hcast
  have hd := d_mul r j
  grind

private theorem small_block (hr : Profile r) (j m : Nat) (hm : m ≤ 2^j) :
    (r m : Rat) ≤ (m : Rat) * d r j + u r j * r (2^j) := by
  induction j generalizing m with
  | zero =>
    have hp : m = 0 ∨ m = 1 := by simp at hm; omega
    rcases hp with h|h
    · simp [h, hr.zero, u]; grind
    · have hd := d_mul r 0
      simp only [h, Nat.pow_zero] at hd ⊢
      rw [u]
      grind
  | succ j ih =>
    have he : (2:Nat)^(j+1) = 2^j + 2^j := by rw [Nat.pow_succ]; omega
    have hi : (r m : Rat) ≤ (m : Rat) * d r j + u r j * r (2^j) := by
      by_cases ht : m ≤ 2^j
      · exact ih _ ht
      · exact from_residual hr j m (by omega) (ih _ (by omega))
    have h₁ := Rat.natCast_le_natCast.mpr (hr.mono hm)
    have h₂ := Rat.mul_nonneg (Rat.natCast_nonneg (a := m)) (Rat.le_of_lt (d_pos hr (j+1)))
    have h₃ : 0 ≤ d r j - d r (j+1) := by have := d_step hr j; grind
    have h₄ := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hm) h₃
    have h₅ : (((2^(j+1) : Nat) : Rat)) / 2 = ((2^j : Nat) : Rat) := by
      rw [he, Rat.natCast_add]
      have h : (((2^j : Nat) : Rat) + ((2^j : Nat) : Rat)) / 2 * 2 =
          ((2^j : Nat) : Rat) + ((2^j : Nat) : Rat) := Rat.div_mul_cancel (by decide)
      grind
    have h₆ : (r m : Rat) - (m : Rat) * d r (j+1) ≤
        u r (j+1) * (d r (j+1) * ((2^(j+1) : Nat) : Rat)) := by
      apply cap_step (x:=u r j) (z:=theta r j)
        (Rat.natCast_pos.mpr (Nat.pow_pos (by decide))) (d_step hr j)
      · rw [d_mul]
        grind
      · rw [h₅, Rat.mul_assoc, d_mul]
        grind
      · exact theta_mul hr j
      · rw [u]
    rw [d_mul] at h₆
    grind

theorem block (hr : Profile r) (j m : Nat) :
    (r m : Rat) ≤ (m : Rat) * d r j + u r j * r (2^j) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm : m ≤ 2^j
    · exact small_block hr j m hm
    · have hp : 0 < (2:Nat)^j := Nat.pow_pos (by decide)
      exact from_residual hr j m (by omega) (ih _ (by omega))


theorem list_bound (hr : Profile r) (j : Nat) (cells : List Nat) :
    ((cells.map r).sum : Rat) ≤ (cells.sum : Rat) * d r j +
      (cells.length : Rat) * (u r j * r (2^j)) := by
  induction cells with
  | nil => simp <;> grind
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Rat.natCast_add]
    have h := block hr j a
    grind

theorem win_nn {f : Nat → Rat} (hf : ∀ j, 0 ≤ f j) (J H : Nat) :
    0 ≤ win f J H := by
  induction H with
  | zero => rw [win]; exact Rat.le_refl
  | succ h ih =>
    rw [win]
    have := hf (J+h)
    grind

theorem d_drop (hr : Profile r) (ℓ H : Nat) :
    d r (ℓ+H) ≤ d r ℓ ∧ d r ℓ - d r (ℓ+H) ≤ win (theta r) ℓ H * d r ℓ := by
  induction H with
  | zero => rw [Nat.add_zero, win]; grind
  | succ h ih =>
    rw [win, ← Nat.add_assoc]
    have h₁ := d_step hr (ℓ+h)
    have h₂ := Rat.mul_le_mul_of_nonneg_left ih.1 (theta_nn hr (ℓ+h))
    rw [theta_mul hr] at h₂
    grind

private theorem split_upper (hr : Profile r) {ℓ h N X : Nat} {cells : List Nat}
    (hlo : 2^(ℓ+h) ≤ N) (hc : cells.length ≤ 2^h) (hX : X ≤ (cells.map r).sum) :
    (X : Rat) ≤ (cells.sum : Rat) * d r ℓ + u r ℓ * ((N : Rat) * d r ℓ) := by
  have h₁ := list_bound hr ℓ cells
  have h₂ := Rat.natCast_le_natCast.mpr hX
  have hc' : cells.length * 2^ℓ ≤ N := by
    rw [Nat.add_comm, Nat.pow_add] at hlo
    exact Nat.le_trans (Nat.mul_le_mul_right _ hc) hlo
  have h₃ := Rat.natCast_le_natCast.mpr hc'
  rw [Rat.natCast_mul] at h₃
  have h₄ := Rat.mul_le_mul_of_nonneg_right h₃
    (Rat.mul_nonneg (u_bound hr ℓ).1 (Rat.le_of_lt (d_pos hr ℓ)))
  rw [← d_mul r ℓ] at h₁
  grind


private theorem complement (hr : Profile r) {ℓ h N : Nat}
    (hlo : 2^(ℓ+h) ≤ N) (hhi : N ≤ 2^(ℓ+h+1)) :
    (1 - (2 * win (theta r) ℓ (h+1) + u r ℓ)) * ((N : Rat) * d r ℓ) ≤ r N := by
  let T := 2^(ℓ+h+1)
  let C := T - N
  have ht : T = N + C := (Nat.add_sub_of_le hhi).symm
  have ht' : T ≤ N+N := by
    unfold T
    rw [Nat.pow_succ]
    omega
  have hℓ : 2^ℓ ≤ N := Nat.le_trans (Nat.pow_le_pow_right (by decide)
    (Nat.le_add_right ℓ h)) hlo
  have e₁ : (T : Rat) = (N : Rat) + C := by rw [← Rat.natCast_add, ← ht]
  have e₂ : (r T : Rat) ≤ (r N : Rat) + r C := by
    rw [← Rat.natCast_add, Rat.natCast_le_natCast, ht]
    exact hr.sub N C
  have e₃ := block hr ℓ C
  rw [← d_mul r ℓ] at e₃
  have e₄ := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hℓ)
    (Rat.mul_nonneg (u_bound hr ℓ).1 (Rat.le_of_lt (d_pos hr ℓ)))
  have e₅ := Rat.mul_le_mul_of_nonneg_right (d_drop hr ℓ (h+1)).2
    (show 0 ≤ (T : Rat) from Rat.natCast_nonneg)
  have e₈ : d r (ℓ+(h+1)) * (T : Rat) = r T := by rw [← Nat.add_assoc]; exact d_mul _ _
  have e₆ := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr ht')
    (Rat.mul_nonneg (win_nn (theta_nn hr) ℓ (h+1)) (Rat.le_of_lt (d_pos hr ℓ)))
  rw [Rat.natCast_add] at e₆
  have e₇ := congrArg (fun s => s * d r ℓ) e₁
  grind

private theorem transport {m n x p a b z u₀ q : Rat}
    (hn : 0 < n) (hm : 0 < m) (hx : x ≤ m) (hx' : 0 ≤ x)
    (ha : 0 < a) (hb : 0 ≤ b) (hz : 0 ≤ z)
    (hlo : (1-b) * (n*a) ≤ q)
    (hnear : (1-z) * q ≤ m)
    (hup : x ≤ p*a + u₀ * (n*a)) :
    x/m - p/n ≤ b + z + u₀ := by
  have hn' : 0 < n*a := Rat.mul_pos hn ha
  have hh : (1-b-z) * (n*a) ≤ m := by
    by_cases hl : z ≤ 1
    · have hh₁ := Rat.mul_le_mul_of_nonneg_left hlo (show 0 ≤ 1-z by grind)
      have hh₂ := Rat.mul_nonneg (Rat.mul_nonneg hb hz) (Rat.le_of_lt hn')
      grind
    · have hh₁ := Rat.mul_le_mul_of_nonneg_right (show 1-b-z ≤ 0 by grind) (Rat.le_of_lt hn')
      grind
  have he : x / m * m = x := Rat.div_mul_cancel (Rat.ne_of_gt hm)
  have hx₁ : 0 ≤ x/m := by
    apply Rat.le_of_mul_le_mul_right _ hm
    rw [he, Rat.zero_mul]
    exact hx'
  have hx₂ : x/m ≤ 1 := by
    apply Rat.le_of_mul_le_mul_right _ hm
    rw [he, Rat.one_mul]
    exact hx
  have hv := Rat.mul_le_mul_of_nonneg_left hh hx₁
  have hw := Rat.mul_le_mul_of_nonneg_right hx₂
    (Rat.mul_nonneg (show 0 ≤ b+z by grind) (Rat.le_of_lt hn'))
  have hy := congrArg (fun s => s * a) (show p/n * n = p from Rat.div_mul_cancel (Rat.ne_of_gt hn))
  apply Rat.le_of_mul_le_mul_right _ hn'
  grind

/-- Upper discrepancy relative to the mass of a union of at most 2^h cells.
The hypotheses only require a capacity bound for those cells, with X ≤ M. -/
theorem discrepancy (hr : Profile r) {ℓ h N M X : Nat} {cells : List Nat} {ζ : Rat}
    (hlo : 2^(ℓ+h) ≤ N) (hhi : N ≤ 2^(ℓ+h+1))
    (hc : cells.length ≤ 2^h) (hm : 0 < M) (hx : X ≤ M)
    (hX : X ≤ (cells.map r).sum) (hnear : (1-ζ) * (r N : Rat) ≤ M)
    (hz : 0 ≤ ζ) :
    (X:Rat)/M - (cells.sum:Rat)/N ≤ error r ℓ h ζ := by
  have hn : 0 < N := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hlo
  have hw := win_nn (theta_nn hr) ℓ (h+1)
  have hu := (u_bound hr ℓ).1
  have he := transport (Rat.natCast_pos.mpr hn) (Rat.natCast_pos.mpr hm)
    (Rat.natCast_le_natCast.mpr hx) Rat.natCast_nonneg (d_pos hr ℓ)
    (show 0 ≤ 2 * win (theta r) ℓ (h+1) + u r ℓ by grind) hz
    (complement hr hlo hhi) hnear (split_upper hr hlo hc hX)
  unfold error
  grind

theorem win_append (f : Nat → Rat) (J a b : Nat) :
    win f J (a+b) = win f J a + win f (J+a) b := by
  induction b with
  | zero => rw [Nat.add_zero, win, Rat.add_zero]
  | succ b ih =>
    rw [← Nat.add_assoc, win, win, ih, Nat.add_assoc, Rat.add_assoc]

theorem win_mono {f : Nat → Rat} (hf : ∀ j, 0 ≤ f j) (J : Nat) {a b : Nat} (hab : a ≤ b) :
    win f J a ≤ win f J b := by
  have h := win_append f J a (b-a)
  rw [Nat.add_sub_of_le hab] at h
  have h' := win_nn hf (J+a) (b-a)
  grind

theorem win_shift (f : Nat → Rat) (s J H : Nat) :
    win (fun j => f (j+s)) J H = win f (J+s) H := by
  induction H with
  | zero => rfl
  | succ H ih =>
    rw [win, win, ih, show J + H + s = J + s + H by omega]

theorem win_sum (f g : Nat → Rat) (J H : Nat) :
    win (fun j => f j + g j) J H = win f J H + win g J H := by
  induction H with
  | zero => rw [win, win, win, Rat.add_zero]
  | succ H ih =>
    rw [win, win, win, ih]
    grind

theorem sliding {f : Nat → Rat} (hf : ∀ j, 0 ≤ f j) (J H h : Nat) :
    win (fun ℓ => win f ℓ (h+1)) J H ≤ ((h : Rat)+1) * win f J (H+h) := by
  induction h with
  | zero =>
    have he : (fun ℓ => win f ℓ 1) = f := by
      funext ℓ
      simp only [win, Nat.add_zero, Rat.zero_add]
    rw [he, Nat.add_zero]
    grind
  | succ h ih =>
    have he : (fun ℓ => win f ℓ (h+1+1)) =
        (fun ℓ => win f ℓ (h+1) + f (ℓ+(h+1))) := by funext ℓ; rw [win]
    rw [he, win_sum (fun ℓ => win f ℓ (h+1)) (fun ℓ => f (ℓ+(h+1))), win_shift, Rat.natCast_add]
    have h₁ := win_mono hf J (show H+h ≤ H+(h+1) by omega)
    have h₂ := Rat.mul_le_mul_of_nonneg_left h₁
      (show 0 ≤ (h : Rat)+1 by have : 0 ≤ (h : Rat) := Rat.natCast_nonneg; grind)
    have h₃ := win_append f J (h+1) H
    rw [Nat.add_comm (h+1) H] at h₃
    have h₄ := win_nn hf J (h+1)
    grind

theorem u_sum (hr : Profile r) (J H : Nat) :
    win (u r) J H ≤ 2 + 4 * win (theta r) J H := by
  have h : win (u r) J H ≤
      2 * (u r J - u r (J+H)) + 4 * win (theta r) J H := by
    induction H with
    | zero => rw [win, win, Nat.add_zero]; grind
    | succ H ih =>
      rw [win, win, ← Nat.add_assoc]
      have := u_step r (J+H)
      grind
  have h₁ := (u_bound hr J).2
  have h₂ := (u_bound hr (J+H)).1
  grind

/-- Cumulative dyadic discrepancy bound over H consecutive scales. -/
theorem master (hr : Profile r) (J H h : Nat) (ζ : Rat) :
    win (fun ℓ => error r ℓ h ζ) J H ≤
      (H:Rat)*ζ + 4 + (2*(h:Rat)+10)*win (theta r) J (H+h) := by
  have he : win (fun ℓ => error r ℓ h ζ) J H =
      (H:Rat)*ζ + 2*win (fun ℓ => win (theta r) ℓ (h+1)) J H + 2*win (u r) J H := by
    induction H with
    | zero => rw [win, win, win]; grind
    | succ H ih =>
      have he : win (u r) J (H+1) = win (u r) J H + u r (J+H) := rfl
      rw [he, win, win, Rat.natCast_add, ih, error]
      grind
  have h₁ := u_sum hr J H
  have h₂ := win_mono (theta_nn hr) J (Nat.le_add_right H h)
  have h₃ := sliding (theta_nn hr) J H h
  grind

#print axioms discrepancy
#print axioms master

end Dyadic
