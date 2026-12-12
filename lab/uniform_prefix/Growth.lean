/-!
# Uniform growth of progression-free sets in intervals

Characteristic functions are counted on [0,n). Any admissible subset of
[0,n) extends by zero. Only Lean's standard initialization is used.
-/

namespace ScaleGrowth

set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

def Free (k : Nat) (f : Nat → Bool) : Prop :=
  ∀ a d : Nat, 0 < d → (∀ i : Nat, i < k → f (a+i*d) = true) → False

def count (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => count f n + (f n).toNat

theorem count_le (f : Nat → Bool) (n : Nat) : count f n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [count]
    cases f n <;> simp [Bool.toNat] <;> omega

theorem cut (f : Nat → Bool) (m n : Nat) :
    count f (m+n) = count f m + count (fun x => f (m+x)) n := by
  induction n with
  | zero => simp [count]
  | succ n ih => rw [← Nat.add_assoc, count, ih, count.eq_2 (fun x => f (m+x)) n, Nat.add_assoc]

theorem boundedMax (P : Nat → Prop) (z : P 0) (n : Nat) :
    ∃ t, P t ∧ ∀ i, i ≤ n → P i → i ≤ t := by
  induction n with
  | zero => exact ⟨0,z,fun _ h _ => h⟩
  | succ n ih =>
    by_cases h : P (n+1)
    · exact ⟨n+1,h,fun _ b _ => b⟩
    · obtain ⟨t,u,v⟩ := ih
      refine ⟨t,u,fun i b c => v i ?_ c⟩
      have : i ≠ n+1 := fun e => h (e ▸ c)
      omega

theorem existsMax (k n : Nat) (hk : 0 < k) :
    ∃ t, (∃ f, Free k f ∧ count f n = t) ∧ ∀ f, Free k f → count f n ≤ t := by
  let P := fun t => ∃ f, Free k f ∧ count f n = t
  have z : P 0 := by
    refine ⟨fun _ => false, ?_, ?_⟩
    · intro a d _ h
      exact Bool.false_ne_true (h 0 hk)
    · clear P
      induction n with
      | zero => rfl
      | succ n ih => simp [count,ih]
  obtain ⟨t,u,v⟩ := boundedMax P z n
  exact ⟨t,u,fun f h => v _ (count_le f n) ⟨f,h,rfl⟩⟩

noncomputable def r (k n : Nat) : Nat :=
  if h : 0 < k then Classical.choose (existsMax k n h) else 0

theorem achieve {k : Nat} (hk : 0 < k) (n : Nat) :
    ∃ f, Free k f ∧ count f n = r k n := by
  rw [r, dite_eq_left hk]
  exact (Classical.choose_spec (existsMax k n hk)).1

theorem cap {k : Nat} (hk : 0 < k) (n : Nat) {f : Nat → Bool} (h : Free k f) :
    count f n ≤ r k n := by
  rw [r, dite_eq_left hk]
  exact (Classical.choose_spec (existsMax k n hk)).2 f h

theorem subadd {k : Nat} (hk : 0 < k) (a b : Nat) :
    r k (a+b) ≤ r k a + r k b := by
  obtain ⟨f,h,e⟩ := achieve hk (a+b)
  rw [← e, cut]
  refine Nat.add_le_add (cap hk a h) (cap hk b ?_)
  intro x d hd g
  exact h (a+x) d hd (by intro i hi; rw [Nat.add_assoc]; exact g i hi)

theorem mono {k a b : Nat} (hk : 0 < k) (hab : a ≤ b) : r k a ≤ r k b := by
  obtain ⟨f,h,e⟩ := achieve hk a
  have c := cap hk b h
  have s := cut f a (b-a)
  rw [Nat.add_sub_of_le hab] at s
  omega

/-- Cyclic admissibility tests all nonzero steps, including nonunits. -/
def Cyclic (p l : Nat) (s : Nat → Bool) : Prop :=
  ∀ a d : Fin p, d.val ≠ 0 →
    ∃ i : Fin l, s ((a.val+i.val*d.val) % p) = false

def liftSet (p : Nat) (s f : Nat → Bool) (x : Nat) : Bool :=
  s (x%p) && f (x/p)

theorem lift_free {k l p : Nat} {s f : Nat → Bool}
    (hl : l ≤ k) (hp : 0 < p) (cy : Cyclic p l s) (h : Free k f) :
    Free k (liftSet p s f) := by
  intro a d hd allIn
  have both (i : Nat) (hi : i < k) := Bool.and_eq_true_iff.mp (allIn i hi)
  have hzero : d%p = 0 := by
    by_cases hz : d%p = 0
    · exact hz
    obtain ⟨i,hi⟩ := cy ⟨a%p,Nat.mod_lt _ hp⟩ ⟨d%p,Nat.mod_lt _ hp⟩ hz
    have e := (both i.val (Nat.lt_of_lt_of_le i.isLt hl)).1
    have eq : (a+i.val*d)%p = (a%p+i.val*(d%p))%p := by
      rw [Nat.add_mod, Nat.mul_mod i.val d p, Nat.add_mod (a%p) (i.val*(d%p)) p,
          Nat.mod_mod, Nat.mul_mod i.val (d%p) p, Nat.mod_mod]
    rw [eq] at e
    exact False.elim (Bool.false_ne_true (hi.symm.trans e))
  have hd' : d = d/p*p := by
    have t := Nat.mod_add_div d p
    rw [hzero, Nat.zero_add, Nat.mul_comm] at t
    exact t.symm
  have hpos : 0 < d/p := by
    apply Classical.byContradiction
    intro hne
    rw [Nat.eq_zero_of_not_pos hne,Nat.zero_mul] at hd'
    omega
  apply h (a/p) (d/p) hpos
  intro i hi
  have e := (both i hi).2
  have eq : (a+i*d)/p = a/p+i*(d/p) := by
    conv => lhs; rw [hd']
    rw [← Nat.mul_assoc, Nat.add_mul_div_right _ _ hp]
  rw [eq] at e
  exact e

theorem lift_count (p : Nat) (hp : 0 < p) (s f : Nat → Bool) (n : Nat) :
    count (liftSet p s f) (n*p) = count f n * count s p := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have block (j : Nat) (hj : j ≤ p) :
        count (fun x => liftSet p s f (n*p+x)) j = (f n).toNat * count s j := by
      induction j with
      | zero => simp [count]
      | succ j hj' =>
        rw [count, hj' (by omega), count.eq_2 s j, Nat.mul_add]
        have h : j < p := hj
        have a : (n*p+j)%p = j := by
          rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h]
        have b : (n*p+j)/p = n := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt h, Nat.zero_add]
        simp only [liftSet,a,b]
        cases f n <;> cases s j <;> simp [Bool.toNat]
    rw [Nat.succ_mul,cut,ih,block p (Nat.le_refl p),count.eq_2 f n,Nat.add_mul]

theorem product {p k l : Nat} {s : Nat → Bool} (hk : 0 < k)
    (hl : l ≤ k) (hp : 0 < p) (cy : Cyclic p l s) (m : Nat) :
    r k m * count s p ≤ r k (m*p) := by
  obtain ⟨f,h,e⟩ := achieve hk m
  have t := cap hk (m*p) (lift_free hl hp cy h)
  rw [lift_count p hp, e] at t
  exact t

theorem positive {k n : Nat} (hk : 3 ≤ k) (hn : 1 ≤ n) : 1 ≤ r k n := by
  let f := fun x : Nat => x == 0
  have hf : Free k f := by
    intro a d hd allIn
    have b := allIn 1 (by omega)
    simp [f] at b
    omega
  have h : count f 1 ≤ r k 1 := cap (by omega) _ hf
  have b : 1 ≤ r k 1 := h
  exact Nat.le_trans b (mono (by omega) hn)

/-- A finite digit certificate usable for every longer progression. -/
def Digits (l p b : Nat) : Prop :=
  ∃ s : Nat → Bool, Cyclic p l s ∧ count s p = b

theorem piece {p k l b : Nat} (hl : l ≤ k) (hk : 0 < k)
    (hp : 0 < p) (digits : Digits l p b) (m : Nat) :
    r k (m/p) * b ≤ r k m := by
  obtain ⟨s,cy,h⟩ := digits
  rw [← h]
  exact Nat.le_trans (product hk hl hp cy _) (mono hk (Nat.div_mul_le_self m p))

theorem cover {k n a b c : Nat} (hk : 0 < k) (h : n ≤ a+b+c) :
    r k n ≤ r k a + r k b + r k c := by
  have u := mono hk h
  have v := subadd hk (a+b) c
  have w := subadd hk a b
  omega

theorem two3 : Digits 3 3 2 := by
  refine ⟨fun x => x < 2, ?_, rfl⟩
  unfold Cyclic
  decide +kernel

theorem three7 : Digits 3 7 3 := by
  refine ⟨fun x => [0,1,3].contains x, ?_, rfl⟩
  unfold Cyclic
  decide +kernel

theorem seven25 : Digits 3 25 7 := by
  refine ⟨fun x => [0,1,3,4,9,10,12].contains x, ?_, rfl⟩
  unfold Cyclic
  decide +kernel

theorem ten37 : Digits 3 37 10 := by
  refine ⟨fun x => [0,1,3,7,17,24,25,28,29,35].contains x, ?_, rfl⟩
  unfold Cyclic
  decide +kernel

theorem three5 : Digits 4 5 3 := by
  refine ⟨fun x => x < 3, ?_, rfl⟩
  unfold Cyclic
  decide +kernel

theorem four5 : Digits 5 5 4 := by
  refine ⟨fun x => x < 4, ?_, rfl⟩
  unfold Cyclic
  decide +kernel

theorem five9 : Digits 5 9 5 := by
  refine ⟨fun x => [0,1,2,3,5].contains x, ?_, rfl⟩
  unfold Cyclic
  decide +kernel

theorem growth {k n m : Nat} (hk : 3 ≤ k) (h : n ≤ m/3 + m/7 + m/37) :
    15 * r k n ≤ 14 * r k m := by
  have pos : 0 < k := by omega
  have h₁ := piece hk pos (by decide) two3 m
  have h₂ := piece hk pos (by decide) three7 m
  have h₃ := piece hk pos (by decide) ten37 m
  have h₄ := cover pos h
  omega

theorem below_double {k n m : Nat} (hk : 3 ≤ k)
    (h : n ≤ m/3 + m/7 + m/25) : 42 * r k n ≤ 41 * r k m := by
  have pos : 0 < k := by omega
  have h₁ := piece hk pos (by decide) two3 m
  have h₂ := piece hk pos (by decide) three7 m
  have h₃ := piece hk pos (by decide) seven25 m
  have h₄ := cover pos h
  omega

theorem cover_double (n : Nat) (hn : 221 ≤ n) :
    n ≤ 2*n/3 + 2*n/7 + 2*n/37 := by
  by_cases h : n < 240
  · have t : ∀ i : Fin 240, 221 ≤ i.val →
        i.val ≤ 2*i.val/3 + 2*i.val/7 + 2*i.val/37 := by decide +kernel
    exact t ⟨n,h⟩ hn
  · omega

/-- SP-34. The numerical inequality is uniform in k and has a positive denominator. -/
theorem doubling {k n : Nat} (hk : 3 ≤ k) (hn : 221 ≤ n) :
    0 < r k n ∧ 15 * r k n ≤ 14 * r k (2*n) :=
  ⟨positive hk (by omega), growth hk (cover_double n hn)⟩

theorem dilation {k n m : Nat} (hk : 3 ≤ k) (hm : 525*(n+2) ≤ 271*m) :
    42 * r k n ≤ 41 * r k m := by
  apply below_double hk
  omega

theorem doubling_four {k n : Nat} (hk : 4 ≤ k) (hn : 8 ≤ n) :
    6 * r k n ≤ 5 * r k (2*n) := by
  have pos : 0 < k := by omega
  have h₁ := piece (k:=k) (by omega) pos (by decide) two3 (2*n)
  have h₂ := piece hk pos (by decide) three5 (2*n)
  have h₃ := subadd pos (2*n/3) (2*n/5)
  have hn' : n ≤ 2*n/3+2*n/5 := by omega
  have h₄ := mono pos hn'
  omega

theorem doubling_five {k n : Nat} (hk : 5 ≤ k) (hn : 68 ≤ n) :
    10 * r k n ≤ 7 * r k (2*n) := by
  have pos : 0 < k := by omega
  have h₁ := piece hk pos (by decide) four5 (2*n)
  have h₂ := piece hk pos (by decide) five9 (2*n)
  have hn' : n ≤ 2*n/5+2*n/5+2*n/9 := by omega
  have h₃ := cover pos hn'
  omega


/-! Growing progression length. A prime is expressed by its positive divisors. -/

def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ u, u ∣ p → u = 1 ∨ u = p

theorem holes (n : Nat) (f : Nat → Nat)
    (b : ∀ i, i ≤ n → f i < n)
    (inj : ∀ i j, i < j → j ≤ n → f i ≠ f j) : False := by
  induction n generalizing f with
  | zero => exact Nat.not_lt_zero _ (b 0 (by omega))
  | succ n ih =>
    let g := fun i => if f i < f (n+1) then f i else f i - 1
    apply ih g
    · intro i hi
      have u := b i (by omega)
      have z := b (n+1) (by omega)
      have v := inj i (n+1) (by omega) (by omega)
      unfold g
      split <;> omega
    · intro i j hij hj
      have u := inj i j hij (by omega)
      have v := inj i (n+1) (by omega) (by omega)
      have w := inj j (n+1) (by omega) (by omega)
      unfold g
      split <;> split <;> omega

def row (p x : Nat) := decide (x < p-1)

theorem prime_row {p : Nat} (hp : IsPrime p) : Cyclic p p (row p) := by
  have hpos := hp.1
  intro a d hd
  have hd' := d.isLt
  have cop : Nat.Coprime p d.val := by
    rcases hp.2 _ (Nat.gcd_dvd_left p d.val) with h | h
    · exact h
    · have g := Nat.gcd_dvd_right p d.val
      rw [h] at g
      exact False.elim (hd (Nat.eq_zero_of_dvd_of_lt g hd'))
  let f := fun i : Nat => (a.val+i*d.val)%p
  apply Classical.byContradiction
  intro bad
  apply holes (p-1) f
  · intro i hi
    by_cases t : f i < p-1
    · exact t
    apply False.elim
    apply bad
    refine ⟨⟨i,by omega⟩,?_⟩
    exact decide_eq_false t
  · intro i j hij hj eq
    have div : p ∣ (j-i)*d.val := by
      have t := Nat.mod_add_div (a.val+i*d.val) p
      have u := Nat.mod_add_div (a.val+j*d.val) p
      unfold f at eq
      rw [Nat.sub_mul]
      have e : j*d.val-i*d.val =
          p*((a.val+j*d.val)/p) - p*((a.val+i*d.val)/p) := by omega
      rw [e]
      exact Nat.dvd_sub (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (cop.dvd_of_dvd_mul_right div)

theorem initial (n : Nat) (f : Nat → Bool) (h : ∀ i, i < n → f i = true) :
    count f n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count,ih (by intro i hi; exact h i (by omega)),h n (by omega)]
    rfl

theorem full {k n : Nat} (hn : n < k) : r k n = n := by
  let f := fun x => decide (x < n)
  have h : Free k f := by
    intro a d hd u
    have e := of_decide_eq_true (u n hn)
    have t := Nat.mul_le_mul_left n hd
    omega
  have hk : 0 < k := by omega
  have c := cap hk n h
  rw [initial n f (by intro i hi; exact decide_eq_true hi)] at c
  obtain ⟨g,_,e⟩ := achieve hk n
  have t := count_le g n
  omega

theorem row_count {p : Nat} (h : 2 ≤ p) : count (row p) p = p-1 := by
  have b : count (row p) (p-1) = p-1 :=
    initial _ _ (by intro i hi; exact decide_eq_true hi)
  have u := count.eq_2 (row p) (p-1)
  rw [b,show (p-1).succ = p by omega] at u
  simpa [row] using u

theorem blocks {k n q t : Nat} (hk : 0 < k) (h : n ≤ t*q) :
    r k n ≤ t * r k q := by
  apply Nat.le_trans (mono hk h)
  clear h
  induction t with
  | zero => simp [full (n:=0) hk]
  | succ t ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    exact Nat.le_trans (subadd hk _ _) (Nat.add_le_add_right ih _)

theorem short_row {p k m : Nat} (hp : IsPrime p) (hk : p ≤ k)
    (hq : m/p < p-1) : m ≤ r k m + m/p := by
  have pp := hp.1
  have pos : 0 < p := by omega
  let f := fun x => decide (x < p-1)
  have h : Free k f := by
    intro a d hd u
    have e := of_decide_eq_true (u (p-1) (by omega))
    have t := Nat.mul_le_mul_left (p-1) hd
    omega
  have c := cap (by omega) m (lift_free hk pos (prime_row hp) h)
  have z := Nat.mod_lt m pos
  have b : m/p*p + m%p = m := by rw [Nat.mul_comm,Nat.div_add_mod]
  have u := cut (liftSet p (row p) f) (m/p*p) (m%p)
  rw [b,lift_count p pos,row_count pp,initial (m/p) f
      (by intro i hi; exact decide_eq_true (show i < p-1 by omega))] at u
  have tail : ∀ i, i < m%p → liftSet p (row p) f (m/p*p+i) = true := by
    intro i hi
    have hi' : i < p := by omega
    have a : (m/p*p+i)%p = i := by
      rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hi']
    have v : (m/p*p+i)/p = m/p := by
      rw [Nat.add_comm,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt hi',Nat.zero_add]
    simp [liftSet,row,f,a,v,hq,show i < p-1 by omega]
  rw [initial _ _ tail, Nat.mul_sub,Nat.mul_one] at u
  omega

/-- Uniform in n, including intervals shorter than p and the transition at p². -/
theorem prime_double {p k n : Nat} (hp : IsPrime p) (hk : p ≤ k)
    (odd : ∃ t, p+1=2*t) :
    2*((p-1)*r k n) ≤ (p+1)*r k (2*n) := by
  have pp := hp.1
  have pos : 0 < k := by omega
  by_cases hq : 2*n/p < p-1
  · have a := short_row hp hk hq
    have b := Nat.mul_div_le (2*n) p
    have v := Nat.mul_le_mul_left p a
    rw [Nat.mul_add] at v
    obtain ⟨g,_,e⟩ := achieve pos n
    have w := Nat.mul_le_mul_left (p-1) (Nat.le_trans (Nat.le_of_eq e.symm) (count_le g n))
    rw [Nat.sub_mul p 1 n,Nat.one_mul] at w
    rw [Nat.add_mul,Nat.one_mul]
    rw [Nat.mul_left_comm p 2 n] at v
    omega
  · obtain ⟨t,ht⟩ := odd
    have hc : n ≤ t*(2*n/p) := by
      have u := Nat.div_add_mod (2*n) p
      have v := Nat.mod_lt (2*n) (show 0 < p by omega)
      have w := congrArg (fun x => x*(2*n/p)) ht
      change (p+1)*(2*n/p) = 2*t*(2*n/p) at w
      rw [Nat.succ_mul,Nat.mul_assoc] at w
      omega
    have x := blocks pos hc
    have dc : Digits p p (p-1) := ⟨row p,prime_row hp,row_count pp⟩
    have y := piece hk pos (by omega) dc (2*n)
    rw [Nat.mul_comm] at y
    have v := Nat.mul_le_mul_left (p-1) x
    rw [Nat.mul_left_comm] at v
    have w := Nat.mul_le_mul_left t y
    rw [ht,Nat.mul_assoc]
    omega

theorem count_all {n : Nat} {f : Nat → Bool} (h : count f n = n) :
    ∀ i, i < n → f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [count] at h
    have c := count_le f n
    have v : f n = true := by
      cases e : f n with
      | true => rfl
      | false => rw [e] at h; simp [Bool.toNat] at h; omega
    rw [v] at h
    have u : count f n = n := by simpa using h
    intro i hi
    by_cases e : i = n
    · exact e.symm ▸ v
    · exact ih u i (by omega)

/-- At the first forbidden length the loss is exactly one. -/
theorem first_loss {k : Nat} (hk : 2 ≤ k) : r k k = k-1 := by
  have b := mono (k:=k) (by omega) (a:=k-1) (b:=k) (by omega)
  rw [full (by omega)] at b
  obtain ⟨f,h,e⟩ := achieve (k:=k) (by omega) k
  have c := count_le f k
  by_cases u : count f k = k
  · apply False.elim
    apply h 0 1 (by omega)
    intro i hi
    simpa using count_all u i hi
  · omega

theorem even_loss {n : Nat} (hn : 1 ≤ n) :
    r (2*n) n = n ∧ r (2*n) (2*n) = 2*n-1 :=
  ⟨full (by omega),first_loss (by omega)⟩

theorem unavoidable_loss {k : Nat} (hk : 3 ≤ k) :
    ∃ n, 1 ≤ n ∧ 2*n ≤ k+1 ∧ r k n = n ∧ r k (2*n) ≤ 2*n-1 := by
  let n := (k+1)/2
  have h : k ≤ 2*n := by unfold n; omega
  refine ⟨n,by unfold n; omega,by unfold n; omega,full (by unfold n; omega),?_⟩
  have t := subadd (k:=k) (by omega) k (2*n-k)
  rw [Nat.add_sub_of_le h,first_loss (k:=k) (by omega),
      full (k:=k) (n:=2*n-k) (by unfold n; omega)] at t
  omega

#print axioms unavoidable_loss
#print axioms prime_double
#print axioms even_loss
#print axioms doubling
#print axioms dilation
#print axioms doubling_four
#print axioms doubling_five
end ScaleGrowth
