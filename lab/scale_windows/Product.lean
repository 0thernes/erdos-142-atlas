import Inverse

/-!
The padded product and the dyadic budget for the actual interval extremum.
The quotient of (d+s) by 2s is the high-digit increment of every
adjacent pair at distance d. No sign case for a low-digit step is needed.
-/

open Finset Scale142.Curvature
namespace PrimeScale
variable {k s t : ℕ}

private theorem unique_digits {a b u v m : ℕ}
    (ha : a < m) (hb : b < m) (eq : a + m*u = b + m*v) :
    a = b ∧ u = v := by
  have sub {x y : ℕ} (le : x < y) : m*x + m ≤ m*y := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left m le
  have h : u = v := by
    rcases lt_trichotomy u v with l | e | r
    · have := sub l
      omega
    · exact e
    · have := sub r
      omega
  subst v
  exact ⟨by omega, rfl⟩

private theorem digit_step {a b u v d : ℕ} (ha : a < s) (hb : b < s)
    (eq : a + 2*s*u + d = b + 2*s*v) :
    v = u + (d+s)/(2*s) := by
  have lim : d+s = (d+s) % (2*s) + 2*s*((d+s)/(2*s)) :=
    (Nat.mod_add_div _ _).symm
  have cmp : (d+s) % (2*s) + 2*s*(u+(d+s)/(2*s)) =
      (b+s-a) + 2*s*v := by
    rw [Nat.mul_add]
    omega
  exact (unique_digits (Nat.mod_lt _ (by omega)) (by omega) cmp).2.symm

theorem padded_product (hk : 2 ≤ k) (hs : 0 < s) :
    rk k s * rk k t ≤ rk k (2*s*t) := by
  obtain ⟨A,hA,freeA,ra⟩ := rk_attained hk s
  obtain ⟨B,hB,freeB,rb⟩ := rk_attained hk t
  let code : ℕ × ℕ → ℕ := fun e => e.1 + 2*s*e.2
  let S := (A ×ˢ B).image code
  have hS : S ⊆ range (2*s*t) := by
    intro x hx
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    have low : a < s := mem_range.mp (hA ha)
    have hi : b < t := mem_range.mp (hB hb)
    have lim := Nat.mul_le_mul_left (2*s) (show b+1 ≤ t from hi)
    rw [Nat.mul_succ] at lim
    change a + 2*s*b ∈ range _
    exact mem_range.mpr (by omega)
  have hc : S.card = A.card * B.card := by
    unfold S
    rw [card_image_of_injOn, card_product]
    rintro ⟨a,b⟩ hx ⟨c,e⟩ hy eq
    have ha : a < s := mem_range.mp (hA (mem_product.mp hx).1)
    have hb : c < s := mem_range.mp (hA (mem_product.mp hy).1)
    have out := unique_digits (show a < 2*s by omega) (show c < 2*s by omega) eq
    exact Prod.ext out.1 out.2
  rw [ra, rb, ← hc]
  apply card_le_rk hS
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨x,d⟩ he
  obtain ⟨hd,all⟩ := (mem_aps_iff hk hS).mp he
  obtain ⟨⟨a,b⟩,hp,hx⟩ := mem_image.mp (all 0 (mem_range.mpr (by omega)))
  change a+2*s*b = x+0*d at hx
  simp only [zero_mul, add_zero] at hx
  subst x
  let D := (d+s)/(2*s)
  have dig (i : ℕ) (hi : i < k) :
      b+i*D ∈ B ∧ ∃ u ∈ A, u + 2*s*(b+i*D) = a+2*s*b+i*d := by
    induction i with
    | zero =>
      obtain ⟨ha,hb⟩ := mem_product.mp hp
      simpa only [zero_mul, add_zero] using
        (show b ∈ B ∧ ∃ u ∈ A, u+2*s*b = a+2*s*b from ⟨hb,a,ha,rfl⟩)
    | succ i ih =>
      obtain ⟨_,u,hu,eu⟩ := ih (by omega)
      obtain ⟨⟨v,w⟩,hv,ev⟩ := mem_image.mp (all (i+1) (mem_range.mpr hi))
      obtain ⟨hv',hw⟩ := mem_product.mp hv
      change v+2*s*w = a+2*s*b+(i+1)*d at ev
      have lt : u < s := mem_range.mp (hA hu)
      have lt' : v < s := mem_range.mp (hA hv')
      have inc : w = b+(i+1)*D := by
        rw [Nat.succ_mul, ← Nat.add_assoc]
        apply digit_step lt lt'
        rw [eu, ev]
        ring
      rw [← inc]
      exact ⟨hw,v,hv',ev⟩
  by_cases hz : D = 0
  · have hit : (a,d) ∈ aps k s A := by
      refine (mem_aps_iff hk hA).mpr ⟨hd,?_⟩
      intro i hi
      obtain ⟨_,u,hu,eq⟩ := dig i (mem_range.mp hi)
      rw [hz, mul_zero, add_zero] at eq
      rwa [show a + i*d = u by omega]
    rw [freeA] at hit
    exact notMem_empty _ hit
  · have hit : (b,D) ∈ aps k t B :=
      (mem_aps_iff hk hB).mpr ⟨Nat.pos_of_ne_zero hz,fun i hi => (dig i (mem_range.mp hi)).1⟩
    rw [freeB] at hit
    exact notMem_empty _ hit

theorem product_window (hk : 2 ≤ k) (j h : ℕ) :
    window (slope k) j (h+1) ≤ Real.log 2 + loss k h := by
  have eq : 2 * (2:ℕ)^j * 2^h = 2^(j+(h+1)) := by
    rw [pow_add, pow_succ]
    ring
  have prod := padded_product (t := 2^h) hk (show (0:ℕ) < 2^j by positivity)
  rw [eq] at prod
  have a : 0 < (rk k (2^j) : ℝ) := by exact_mod_cast rk_pos hk (by positivity)
  have b : 0 < (rk k (2^h) : ℝ) := by exact_mod_cast rk_pos hk (by positivity)
  have prod' : (rk k (2^j) : ℝ) * (rk k (2^h) : ℝ) ≤ (rk k (2^(j+(h+1))) : ℝ) :=
    by exact_mod_cast prod
  have cmp := Real.log_le_log (mul_pos a b) prod'
  rw [Real.log_mul a.ne' b.ne'] at cmp
  rw [telescopes]
  unfold loss
  have le : Real.log ((2^(j+(h+1)) : ℕ) : ℝ) =
      Real.log 2 + Real.log ((2^j : ℕ) : ℝ) + Real.log ((2^h : ℕ) : ℝ) := by
    rw [← eq, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  rw [le]
  linarith

/-- An explicit finite inverse test using only the measured loss at length
2^h in the threshold. The tested comparison blocks have length h+1. -/
theorem product_inverse {n j m q b g : ℕ} {A P : Finset ℕ}
    (hk : 2 ≤ k) (hn : n ≤ 2^(j+m)) (hA : A ⊆ range n)
    (hP : ∀ p ∈ P, Nat.Prime p) (hq : ∀ p ∈ P, p ≤ q) (hp : 0 < P.card)
    (hprod : ∀ Q ⊆ P, Q.card = b+1 → n ≤ (k-1) * ∏ p ∈ Q, p)
    (few : scarce k n (2^j) q b g A P) {ε η : ℝ}
    (rate : (Real.exp ε - 1) * (((2^j : ℕ) : ℝ) * (rk k (2^(j+m)) : ℝ)) ≤ g)
    (h : ℕ)
    (strict : (m:ℝ) * (Real.log 2 + loss k h + (h+1:ℝ)*h*η/2) < (h+1:ℝ)*ε) :
    ∃ u : ℕ, j ≤ u ∧ u+1 < j+m+(h+1) ∧ η < slope k u - slope k (u+1) := by
  have step := finite_inverse (L := Real.log 2 + loss k h) (η := η)
    hk hn hA hP hq hp hprod few rate (h+1) (Nat.succ_pos h)
    (by simpa only [Nat.cast_succ, add_sub_cancel_right] using strict)
  rcases step with ⟨i,_,large⟩ | found
  · exact False.elim ((not_lt_of_ge (product_window hk (j+i) h)) large)
  · exact found

end PrimeScale
#print axioms PrimeScale.padded_product
#print axioms PrimeScale.product_window
#print axioms PrimeScale.product_inverse
