import KFreeUpperBounds
namespace M03.ReverseTransfer
open KFreeUpperBounds

/-- Four successive zero second differences mod 5 force a five-step collision. -/
theorem five_step_collision (a b c d e f : Int)
    (ha : 0 ≤ a) (ha' : a < 5) (hf : 0 ≤ f) (hf' : f < 5)
    (h0 : (c - 2*b + a) % 5 = 0)
    (h1 : (d - 2*c + b) % 5 = 0)
    (h2 : (e - 2*d + c) % 5 = 0)
    (h3 : (f - 2*e + d) % 5 = 0) : a = f := by
  omega

def LinearAt {n : Nat} (f : Nat → Fin n → Int) (i : Nat) : Prop :=
  ∀ j, (f (i+2) j - 2*f (i+1) j + f i j) % 5 = 0

def Good {n : Nat} (f : Nat → Fin n → Int) (i : Nat) : Prop :=
  LinearAt f i ∧ LinearAt f (i+1)

theorem collision {n : Nat} (f : Nat → Fin n → Int) (i : Nat)
    (hr : ∀ x j, 0 ≤ f x j ∧ f x j < 5)
    (h0 : LinearAt f i) (h1 : LinearAt f (i+1))
    (h2 : LinearAt f (i+2)) (h3 : LinearAt f (i+3)) :
    f i = f (i+5) := by
  funext j
  have a := hr i j
  have b := hr (i+5) j
  have h0j := h0 j
  have h1j := h1 j
  have h2j := h2 j
  have h3j := h3 j
  simp only [Nat.add_assoc] at h0j h1j h2j h3j
  exact five_step_collision _ _ _ _ _ _ a.1 a.2 b.1 b.2 h0j h1j h2j h3j

private theorem four_bools (a b c d : Bool)
    (h012 : ¬ (a = true ∧ b = true ∧ c = true))
    (h013 : ¬ (a = true ∧ b = true ∧ d = true))
    (h023 : ¬ (a = true ∧ c = true ∧ d = true))
    (h123 : ¬ (b = true ∧ c = true ∧ d = true)) :
    (((0 + if a then 1 else 0) + if b then 1 else 0) + if c then 1 else 0) +
      (if d then 1 else 0) ≤ 2 := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

theorem consecutive_block_at_most_two {n N : Nat}
    (f : Nat → Fin n → Int) (g : Nat → Bool)
    (hr : ∀ x j, 0 ≤ f x j ∧ f x j < 5)
    (hinj : ∀ x y, x < N → y < N → f x = f y → x = y)
    (hg : ∀ i, g i = true → i+3 < N ∧ Good f i)
    (i : Nat) : countIn 4 (fun t => g (i+t)) ≤ 2 := by
  have h012 : ¬ (g i = true ∧ g (i+1) = true ∧ g (i+2) = true) := by
    rintro ⟨a,b,c⟩
    have h := collision f i hr (hg _ a).2.1 (hg _ b).2.1 (hg _ c).2.1 (hg _ c).2.2
    have hi := hinj i (i+5) (by have := (hg _ c).1; omega) (by have := (hg _ c).1; omega) h
    omega
  have h013 : ¬ (g i = true ∧ g (i+1) = true ∧ g (i+3) = true) := by
    rintro ⟨a,b,c⟩
    have h := collision f i hr (hg _ a).2.1 (hg _ b).2.1 (hg _ b).2.2 (hg _ c).2.1
    have hi := hinj i (i+5) (by have := (hg _ c).1; omega) (by have := (hg _ c).1; omega) h
    omega
  have h023 : ¬ (g i = true ∧ g (i+2) = true ∧ g (i+3) = true) := by
    rintro ⟨a,b,c⟩
    have h := collision f i hr (hg _ a).2.1 (hg _ a).2.2 (hg _ b).2.1 (hg _ c).2.1
    have hi := hinj i (i+5) (by have := (hg _ c).1; omega) (by have := (hg _ c).1; omega) h
    omega
  have h123 : ¬ (g (i+1) = true ∧ g (i+2) = true ∧ g (i+3) = true) := by
    rintro ⟨a,b,c⟩
    have h := collision f (i+1) hr (hg _ a).2.1 (hg _ b).2.1 (hg _ c).2.1 (hg _ c).2.2
    have hi := hinj (i+1) (i+1+5) (by have := (hg _ c).1; omega) (by have := (hg _ c).1; omega) h
    omega
  simp only [countIn, Nat.add_zero]
  exact four_bools _ _ _ _ h012 h013 h023 h123

theorem prefix_count (g : Nat → Bool)
    (h : ∀ i, countIn 4 (fun j => g (i+j)) ≤ 2) :
    ∀ q r, r < 4 → countIn (q*4+r) g ≤ q*2 + min r 2 := by
  intro q
  induction q with
  | zero =>
    intro r hr
    simp only [Nat.zero_mul, Nat.zero_add]
    have hmono : countIn r g ≤ countIn 4 g := by
      have e := countIn_add r (4-r) g
      have he : r+(4-r)=4 := by omega
      rw [he] at e
      omega
    have h4 : countIn 4 g ≤ 2 := by simpa using h 0
    exact Nat.le_min.mpr ⟨countIn_le _ _, by omega⟩
  | succ q ih =>
    intro r hr
    have eq : (q+1)*4+r = (q*4+r)+4 := by omega
    rw [eq, countIn_add]
    have h1 := ih r hr
    have h2 := h (q*4+r)
    omega

/-- Maximum possible count of preserved consecutive integer 4-AP windows. -/
theorem reverse_transfer_bound {n N : Nat}
    (f : Nat → Fin n → Int) (g : Nat → Bool)
    (hr : ∀ x j, 0 ≤ f x j ∧ f x j < 5)
    (hinj : ∀ x y, x < N → y < N → f x = f y → x = y)
    (hg : ∀ i, g i = true → i+3 < N ∧ Good f i) :
    countIn (N-3) g ≤ ((N-3)/4)*2 + min ((N-3)%4) 2 := by
  have h := prefix_count g (consecutive_block_at_most_two f g hr hinj hg)
    ((N-3)/4) ((N-3)%4) (by omega)
  have e : (N-3)/4*4+(N-3)%4=N-3 := by omega
  rwa [e] at h

/-- Walk along successive independent coordinate axes, four unit steps at a time. -/
def axisWalk (n : Nat) (i : Nat) (j : Fin n) : Int :=
  (↑(min 4 (i - 4*j.val)) : Int)

theorem axisWalk_range (n x : Nat) (j : Fin n) :
    0 ≤ axisWalk n x j ∧ axisWalk n x j < 5 := by
  unfold axisWalk
  omega

theorem axisWalk_injective (N : Nat) (x y : Nat)
    (hx : x < N) (hy : y < N) (h : axisWalk N x = axisWalk N y) : x = y := by
  have forward : ∀ a b, a < b → b < N → axisWalk N a ≠ axisWalk N b := by
    intro a b hab hb hh
    let j : Fin N := ⟨a/4, by omega⟩
    have he := congrFun hh j
    simp only [axisWalk, j] at he
    omega
  by_cases hn : x = y
  · exact hn
  · rcases Nat.lt_or_gt_of_ne hn with hlt | hgt
    · exact False.elim (forward x y hlt hy h)
    · exact False.elim (forward y x hgt hx h.symm)

theorem axisWalk_linear (n i : Nat) (hi : i%4 < 3) :
    LinearAt (axisWalk n) i := by
  intro j
  unfold axisWalk
  rcases Nat.lt_trichotomy (i/4) j.val with hlt | heq | hgt
  · have h0 : i - 4*j.val = 0 := by omega
    have h1 : i+1 - 4*j.val = 0 := by omega
    have h2 : i+2 - 4*j.val = 0 := by omega
    simp only [h0,h1,h2]
    decide
  · have h0 : i-4*j.val ≤ 4 := by omega
    have h1 : i+1-4*j.val ≤ 4 := by omega
    have h2 : i+2-4*j.val ≤ 4 := by omega
    rw [Nat.min_eq_right h0, Nat.min_eq_right h1, Nat.min_eq_right h2]
    omega
  · have h0 : 4 ≤ i-4*j.val := by omega
    have h1 : 4 ≤ i+1-4*j.val := by omega
    have h2 : 4 ≤ i+2-4*j.val := by omega
    rw [Nat.min_eq_left h0, Nat.min_eq_left h1, Nat.min_eq_left h2]
    decide

def axisMask (N i : Nat) : Bool := decide (i+3 < N ∧ i%4 < 2)

theorem axisMask_good (N i : Nat) (h : axisMask N i = true) :
    i+3 < N ∧ Good (axisWalk N) i := by
  have h' : i+3 < N ∧ i%4 < 2 := of_decide_eq_true h
  exact ⟨h'.1, axisWalk_linear _ _ (by omega), axisWalk_linear _ _ (by omega)⟩

/-- Exact count of the periodic mask on all valid windows. -/
theorem axisMask_count (N q r : Nat) (hr : r < 4) (hN : q*4+r ≤ N-3) :
    countIn (q*4+r) (axisMask N) = q*2 + min r 2 := by
  induction q with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add] at hN ⊢
    have hr' : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases hr' with rfl | rfl | rfl | rfl
    · rfl
    · have h0 : 0+3 < N := by omega
      simp [countIn, axisMask, h0]
    · have h0 : 0+3 < N := by omega
      have h1 : 1+3 < N := by omega
      simp [countIn, axisMask, h0, h1]
    · have h0 : 0+3 < N := by omega
      have h1 : 1+3 < N := by omega
      simp [countIn, axisMask, h0, h1]
  | succ q ih =>
    have eq : (q+1)*4+r = (q*4+r)+4 := by omega
    rw [eq, countIn_add, ih (by omega)]
    have h0 : q*4+r+0+3 < N := by omega
    have h1 : q*4+r+1+3 < N := by omega
    have h2 : q*4+r+2+3 < N := by omega
    have h3 : q*4+r+3+3 < N := by omega
    have hm0 : (q*4+r+0)%4=r := by omega
    have hm1 : (q*4+r+1)%4=(r+1)%4 := by omega
    have hm2 : (q*4+r+2)%4=(r+2)%4 := by omega
    have hm3 : (q*4+r+3)%4=(r+3)%4 := by omega
    have hr' : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    have h : countIn 4 (fun i => axisMask N (q*4+r+i)) = 2 := by
      simp only [countIn, axisMask, decide_eq_true_eq, h0,h1,h2,h3,true_and,hm0,hm1,hm2,hm3]
      rcases hr' with rfl | rfl | rfl | rfl <;> decide
    omega

theorem axisWalk_attains (N : Nat) :
    (∀ x j, 0 ≤ axisWalk N x j ∧ axisWalk N x j < 5) ∧
    (∀ x y, x < N → y < N → axisWalk N x = axisWalk N y → x = y) ∧
    (∀ i, axisMask N i = true → i+3 < N ∧ Good (axisWalk N) i) ∧
    countIn (N-3) (axisMask N) = ((N-3)/4)*2 + min ((N-3)%4) 2 := by
  refine ⟨axisWalk_range N, axisWalk_injective N, axisMask_good N, ?_⟩
  have h := axisMask_count N ((N-3)/4) ((N-3)%4) (by omega) (by omega)
  have e : (N-3)/4*4+(N-3)%4=N-3 := by omega
  rwa [e] at h

/-- The same sharp obstruction applies on every integer arithmetic-progression chain. -/
theorem stride_transfer_bound {n N r d L : Nat}
    (f : Nat → Fin n → Int) (g : Nat → Bool)
    (hd : 0 < d) (hL : ∀ t, t < L → r+d*t < N)
    (hr : ∀ x j, 0 ≤ f x j ∧ f x j < 5)
    (hinj : ∀ x y, x < N → y < N → f x = f y → x = y)
    (hg : ∀ i, g i = true → i+3 < L ∧ Good (fun t => f (r+d*t)) i) :
    countIn (L-3) g ≤ ((L-3)/4)*2 + min ((L-3)%4) 2 := by
  apply reverse_transfer_bound (fun t => f (r+d*t)) g (fun t j => hr _ j) ?_ hg
  intro x y hx hy he
  have h := hinj _ _ (hL x hx) (hL y hy) he
  have h' : d*x=d*y := by omega
  exact Nat.eq_of_mul_eq_mul_left hd h'

/-- A convenient linear relaxation of the exact finite bound. -/
theorem mask_cap_twice (m : Nat) :
    2 * (m/4*2+min (m%4) 2) ≤ m+2 := by
  have hh : m%4 < 4 := by omega
  omega

def sweepLoss (d q rem : Nat) (g : Nat → Bool) : Nat → Nat
  | 0 => 0
  | r+1 => sweepLoss d q rem g r +
      countOut (q + if r < rem then 1 else 0) (fun t => g (t*d+r))

theorem sweepLoss_join (d q rem : Nat) (g : Nat → Bool) (r : Nat) :
    sweepLoss d q rem g r =
      sumResidueOut d q g r + countOut (min r rem) (fun t => g (q*d+t)) := by
  induction r with
  | zero => simp [sweepLoss, sumResidueOut, countOut]
  | succ r ih =>
    by_cases h : r < rem
    · have ha : min r rem = r := Nat.min_eq_left (by omega)
      have hb : min (r+1) rem = r+1 := Nat.min_eq_left (by omega)
      simp only [sweepLoss, ih, sumResidueOut, h, ite_true, ha,hb,countOut]
      omega
    · have ha : min r rem = rem := Nat.min_eq_right (by omega)
      have hb : min (r+1) rem = rem := Nat.min_eq_right (by omega)
      simp only [sweepLoss, ih, sumResidueOut, h, ite_false, Nat.add_zero, ha,hb]
      omega

theorem sweepLoss_exact (d q rem : Nat) (g : Nat → Bool) (hrem : rem ≤ d) :
    sweepLoss d q rem g d = countOut (q*d+rem) g := by
  rw [sweepLoss_join, sumResidueOut_eq_countOut, Nat.min_eq_right hrem, countOut_add]

def chainPoints (q rem r : Nat) : Nat := q + (if r<rem then 1 else 0)+3

theorem valid_chain (N d q rem r t : Nat)
    (hN : q*d+rem+3*d=N) (hr : r<d) (ht : t<chainPoints q rem r) :
    t*d+r<N := by
  unfold chainPoints at ht
  by_cases h : r<rem
  · simp only [h, ite_true] at ht
    have hle : t ≤ q+3 := by omega
    have hm := Nat.mul_le_mul_right d hle
    rw [Nat.add_mul] at hm
    omega
  · simp only [h, ite_false, Nat.add_zero] at ht
    have hle : t+1 ≤ q+3 := by omega
    have hm := Nat.mul_le_mul_right d hle
    simp only [Nat.add_mul, Nat.one_mul] at hm
    omega

theorem sweep_budget (d q rem : Nat) (g : Nat → Bool)
    (h : ∀ r, r < d →
      q+(if r<rem then 1 else 0) ≤
      2*countOut (q+(if r<rem then 1 else 0)) (fun t => g (t*d+r))+2) :
    ∀ r, r ≤ d → q*r+min r rem ≤ 2*sweepLoss d q rem g r + 2*r := by
  intro r
  induction r with
  | zero => simp [sweepLoss]
  | succ r ih =>
    intro hr
    have h0 := ih (by omega)
    have h1 := h r (by omega)
    by_cases hp : r<rem
    · have ha : min r rem = r := Nat.min_eq_left (by omega)
      have hb : min (r+1) rem = r+1 := Nat.min_eq_left (by omega)
      simp only [ha] at h0
      simp only [hp, ite_true] at h1
      simp only [hb, Nat.mul_succ, sweepLoss, hp, ite_true]
      omega
    · have ha : min r rem = rem := Nat.min_eq_right (by omega)
      have hb : min (r+1) rem = rem := Nat.min_eq_right (by omega)
      simp only [ha] at h0
      simp only [hp, ite_false, Nat.add_zero] at h1
      simp only [hb, Nat.mul_succ, sweepLoss, hp, ite_false, Nat.add_zero]
      omega

/-- Exact lower loss on each residue chain. -/
theorem exact_chain_loss {n N d : Nat}
    (f : Nat → Fin n → Int) (g : Nat → Bool)
    (hd : 0<d) (hN : 3*d ≤ N)
    (hr : ∀ x j, 0 ≤ f x j ∧ f x j < 5)
    (hinj : ∀ x y, x<N → y<N → f x=f y → x=y)
    (hg : ∀ i, g i=true → i+3*d<N ∧
      Good (fun t => f (i+t*d)) 0) :
    ∀ r, r<d → ((N-3*d)/d+(if r<(N-3*d)%d then 1 else 0)) -
      (((N-3*d)/d+(if r<(N-3*d)%d then 1 else 0))/4*2+
         min (((N-3*d)/d+(if r<(N-3*d)%d then 1 else 0))%4) 2) ≤
      countOut ((N-3*d)/d+(if r<(N-3*d)%d then 1 else 0)) (fun t => g (t*d+r)) := by
  let q := (N-3*d)/d
  let rem := (N-3*d)%d
  have hdiv : q*d+rem = N-3*d := by
    have h := Nat.div_add_mod (N-3*d) d
    simpa [q,rem,Nat.mul_comm] using h
  have hre : rem < d := Nat.mod_lt _ hd
  have hsum : q*d+rem+3*d=N := by omega
  intro r hr'
  change (q+(if r<rem then 1 else 0)) - ((q+(if r<rem then 1 else 0))/4*2+min ((q+(if r<rem then 1 else 0))%4) 2) ≤ countOut (q+(if r<rem then 1 else 0)) (fun t => g (t*d+r))
  let L := chainPoints q rem r
  have hb := stride_transfer_bound f (fun t => g (t*d+r)) (r:=r) (L:=L) hd
    (fun t ht => by have := valid_chain N d q rem r t hsum hr' ht; simpa [Nat.add_comm,Nat.mul_comm] using this) hr hinj ?_
  · have e : L-3=q+(if r<rem then 1 else 0) := by simp [L,chainPoints]
    have h2 := countIn_add_countOut (L-3) (fun t => g (t*d+r))
    rw [e] at hb h2
    omega
  · intro i hi
    have hgi := hg _ hi
    have hbound : i+3 < L := by
      by_cases hh : i+3 < L
      · exact hh
      · unfold L chainPoints at hh
        by_cases hs : r < rem
        · simp only [hs,ite_true] at hh
          have hle : q+1 ≤ i := by omega
          have hm := Nat.mul_le_mul_right d hle
          rw [Nat.add_mul,Nat.one_mul] at hm
          have hv := hgi.1
          omega
        · simp only [hs,ite_false,Nat.add_zero] at hh
          have hle : q ≤ i := by omega
          have hm := Nat.mul_le_mul_right d hle
          have hv := hgi.1
          omega
    refine ⟨hbound,?_⟩
    have hrel := hgi.2
    unfold Good LinearAt at hrel ⊢
    simpa [Nat.add_mul,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.mul_comm] using hrel
def windowLoss (m : Nat) : Nat := m-(m/4*2+min (m%4) 2)

def sweepLower (q rem : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => sweepLower q rem r + windowLoss (q+(if r<rem then 1 else 0))

theorem sweepLower_le (d q rem : Nat) (g : Nat → Bool)
    (h : ∀ r, r<d → windowLoss (q+(if r<rem then 1 else 0)) ≤
      countOut (q+(if r<rem then 1 else 0)) (fun t => g (t*d+r))) :
    ∀ r, r≤d → sweepLower q rem r ≤ sweepLoss d q rem g r := by
  intro r
  induction r with
  | zero => simp [sweepLower,sweepLoss]
  | succ r ih =>
    intro hr
    simp only [sweepLower,sweepLoss]
    exact Nat.add_le_add (ih (by omega)) (h r (by omega))

theorem sweepLower_closed (q rem r : Nat) :
    sweepLower q rem r = min r rem * windowLoss (q+1) +
      (r-min r rem)*windowLoss q := by
  induction r with
  | zero => simp [sweepLower]
  | succ r ih =>
    by_cases h : r<rem
    · have ha : min r rem = r := Nat.min_eq_left (by omega)
      have hb : min (r+1) rem = r+1 := Nat.min_eq_left (by omega)
      simp only [sweepLower, ih, h, ite_true, ha,hb,Nat.sub_self,Nat.zero_mul,Nat.add_zero,Nat.succ_mul]
    · have ha : min r rem = rem := Nat.min_eq_right (by omega)
      have hb : min (r+1) rem = rem := Nat.min_eq_right (by omega)
      have hc : r+1-rem=(r-rem)+1 := by omega
      simp only [sweepLower, ih, h, ite_false,Nat.add_zero,ha,hb,hc,Nat.add_mul,Nat.one_mul]
      omega

/-- Stronger exact arithmetic bound, with no rounding or lost tail residue. -/
theorem all_starts_exact_residue_loss {n N d : Nat}
    (f : Nat → Fin n → Int) (g : Nat → Bool)
    (hd : 0<d) (hN : 3*d ≤ N)
    (hr : ∀ x j, 0 ≤ f x j ∧ f x j < 5)
    (hinj : ∀ x y, x<N → y<N → f x=f y → x=y)
    (hg : ∀ i, g i=true → i+3*d<N ∧
      Good (fun t => f (i+t*d)) 0) :
    let q := (N-3*d)/d
    let rem := (N-3*d)%d
    rem*windowLoss (q+1)+(d-rem)*windowLoss q ≤ countOut (N-3*d) g := by
  dsimp only
  let q := (N-3*d)/d
  let rem := (N-3*d)%d
  have hdiv : q*d+rem=N-3*d := by
    have h := Nat.div_add_mod (N-3*d) d
    simpa [q,rem,Nat.mul_comm] using h
  have hrem : rem<d := Nat.mod_lt _ hd
  have h := sweepLower_le d q rem g (exact_chain_loss f g hd hN hr hinj hg) d (by omega)
  rw [sweepLower_closed, Nat.min_eq_right (by omega : rem≤d),
    sweepLoss_exact d q rem g (by omega), hdiv] at h
  exact h

/-- Global fixed-step loss, including the final incomplete residue block. -/
theorem all_starts_loss {n N d : Nat}
    (f : Nat → Fin n → Int) (g : Nat → Bool)
    (hd : 0<d) (hN : 3*d ≤ N)
    (hr : ∀ x j, 0 ≤ f x j ∧ f x j < 5)
    (hinj : ∀ x y, x<N → y<N → f x=f y → x=y)
    (hg : ∀ i, g i=true → i+3*d<N ∧
      Good (fun t => f (i+t*d)) 0) :
    N ≤ 2*countOut (N-3*d) g+5*d := by
  let q := (N-3*d)/d
  let rem := (N-3*d)%d
  have hdiv : q*d+rem = N-3*d := by
    have h := Nat.div_add_mod (N-3*d) d
    simpa [q,rem,Nat.mul_comm] using h
  have hre : rem < d := Nat.mod_lt _ hd
  have hsum : q*d+rem+3*d=N := by omega
  have perChain : ∀ r, r < d →
      q+(if r<rem then 1 else 0) ≤
      2*countOut (q+(if r<rem then 1 else 0)) (fun t => g (t*d+r))+2 := by
    intro r hr'
    let m := q+(if r<rem then 1 else 0)
    have h' := exact_chain_loss f g hd hN hr hinj hg r hr'
    change m-(m/4*2+min (m%4) 2) ≤ countOut m (fun t => g (t*d+r)) at h'
    have hcap := mask_cap_twice m
    change m ≤ 2*countOut m (fun t => g (t*d+r))+2
    omega
  have hs := sweep_budget d q rem g perChain d (by omega)
  rw [Nat.min_eq_right (by omega : rem ≤ d),sweepLoss_exact d q rem g (by omega),hdiv] at hs
  omega

def sumLoss (L : Nat → Nat) : Nat → Nat
  | 0 => 0
  | d+1 => sumLoss L d + L (d+1)

theorem sum_step_loss (N : Nat) (L : Nat → Nat)
    (h : ∀ d, 0<d → 5*d≤N → N ≤ 2*L d+5*d) :
    ∀ D, 5*D≤N → 2*D*N ≤ 4*sumLoss L D + 5*D*(D+1) := by
  intro D
  induction D with
  | zero => simp [sumLoss]
  | succ D ih =>
    intro hD
    have h0 := ih (by omega)
    have h1 := h (D+1) (by omega) hD
    simp only [sumLoss, Nat.add_mul,Nat.mul_add,Nat.mul_one] at h0 h1 ⊢
    omega

/-- Sum over all steps 1..floor(N/5) of the missed progression windows. -/
theorem all_steps_loss {n N : Nat}
    (f : Nat → Fin n → Int) (g : Nat → Nat → Bool)
    (hr : ∀ x j, 0 ≤ f x j ∧ f x j < 5)
    (hinj : ∀ x y, x<N → y<N → f x=f y → x=y)
    (hg : ∀ d i, g d i=true → i+3*d<N ∧
      Good (fun t => f (i+t*d)) 0) :
    2*(N/5)*N ≤
      4*sumLoss (fun d => countOut (N-3*d) (g d)) (N/5) +
      5*(N/5)*(N/5+1) := by
  apply sum_step_loss N _ ?_ (N/5) (by omega)
  intro d hd hdN
  exact all_starts_loss f (g d) hd (by omega) hr hinj (hg d)

theorem sumLoss_mono (L M : Nat → Nat) (D : Nat)
    (h : ∀ d, 0<d → d≤D → L d ≤ M d) : sumLoss L D ≤ sumLoss M D := by
  induction D with
  | zero => simp [sumLoss]
  | succ D ih =>
    simp only [sumLoss]
    exact Nat.add_le_add (ih (fun d hd hle => h d hd (by omega))) (h (D+1) (by omega) (by omega))

/-- Exact residue envelope summed over all nontrivial positive differences. -/
theorem all_steps_exact_residue_loss {n N : Nat}
    (f : Nat → Fin n → Int) (g : Nat → Nat → Bool)
    (hr : ∀ x j, 0 ≤ f x j ∧ f x j < 5)
    (hinj : ∀ x y, x<N → y<N → f x=f y → x=y)
    (hg : ∀ d i, g d i=true → i+3*d<N ∧
      Good (fun t => f (i+t*d)) 0) :
    sumLoss (fun d => let q := (N-3*d)/d; let rem := (N-3*d)%d
                   rem*windowLoss (q+1)+(d-rem)*windowLoss q) ((N-1)/3)
      ≤ sumLoss (fun d => countOut (N-3*d) (g d)) ((N-1)/3) := by
  apply sumLoss_mono
  intro d hd hle
  exact all_starts_exact_residue_loss f (g d) hd (by omega) hr hinj (hg d)

#print axioms sumLoss_mono
#print axioms all_steps_exact_residue_loss
#print axioms exact_chain_loss
#print axioms sweepLower_le
#print axioms sweepLower_closed
#print axioms all_starts_exact_residue_loss
#print axioms sum_step_loss
#print axioms all_steps_loss
#print axioms all_starts_loss
#print axioms sweepLoss_join
#print axioms sweepLoss_exact
#print axioms valid_chain
#print axioms sweep_budget
#print axioms stride_transfer_bound
#print axioms mask_cap_twice
#print axioms axisWalk_range
#print axioms axisWalk_injective
#print axioms axisWalk_linear
#print axioms axisMask_good
#print axioms axisMask_count
#print axioms axisWalk_attains
#print axioms five_step_collision
#print axioms collision
#print axioms consecutive_block_at_most_two
#print axioms prefix_count
#print axioms reverse_transfer_bound
end M03.ReverseTransfer
