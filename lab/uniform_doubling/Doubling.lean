/-!
Uniform dilation of the maximum size of a progression-free subset of [0,n).
Lean 4 core only. The forbidden length is positive in every application.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace UniformDoubling

def count (A : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => count A n + if A n then 1 else 0

def FreeOn (k n : Nat) (A : Nat → Bool) : Prop :=
  0 < k → ∀ a d : Nat, 0 < d →
    (∀ i < k, a + i*d < n ∧ A (a + i*d) = true) → False

variable {k n x y m b : Nat} {A B : Nat → Bool}

theorem bounds (A : Nat → Bool) {x y : Nat} (h : x ≤ y) :
    count A x ≤ count A y ∧ count A y + x ≤ count A x + y := by
  induction y with
  | zero =>
    have : x = 0 := by omega
    simp [this]
  | succ y ih =>
    by_cases he : x = y+1
    · simp [he]
    have := ih (by omega)
    rw [count.eq_2 A y]
    split <;> omega

private theorem maximum (P : Nat → Prop) (N : Nat)
    (bd : ∀ i, P i → i ≤ N) (z : P 0) : ∃ u, P u ∧ ∀ i, P i → i ≤ u := by
  induction N with
  | zero => exact ⟨0,z,bd⟩
  | succ N ih =>
    by_cases h : P (N+1)
    · exact ⟨N+1,h,bd⟩
    apply ih
    intro i hi
    have he : i ≠ N+1 := fun e => h (e ▸ hi)
    have := bd i hi
    omega

private theorem optimum (k n : Nat) :
    ∃ u, (∃ A, FreeOn k n A ∧ count A n = u) ∧
        ∀ i, (∃ A, FreeOn k n A ∧ count A n = i) → i ≤ u := by
  apply maximum _ n
  · rintro i ⟨A,_,rfl⟩
    have t := (bounds A (Nat.zero_le n)).2
    simpa [count] using t
  · refine ⟨fun _ => false, ?_, ?_⟩
    · intro hk a d _ hall
      have := (hall 0 hk).2
      contradiction
    · induction n with
      | zero => rfl
      | succ n ih => simp [count, ih]

noncomputable def r (k n : Nat) := Classical.choose (optimum k n)

theorem attains (k n : Nat) : ∃ A, FreeOn k n A ∧ count A n = r k n :=
  (Classical.choose_spec (optimum k n)).1

theorem upper (h : FreeOn k n A) : count A n ≤ r k n :=
  (Classical.choose_spec (optimum k n)).2 _ ⟨A,h,rfl⟩

theorem restrict (h : FreeOn k y A) (hxy : x ≤ y) : FreeOn k x A := by
  intro hk a d hd H
  exact h hk a d hd fun i hi => ⟨Nat.lt_of_lt_of_le (H i hi).1 hxy, (H i hi).2⟩

theorem mono (k : Nat) (h : x ≤ y) : r k x ≤ r k y := by
  obtain ⟨A, hf, ha⟩ := attains k x
  let C := fun j => A j && decide (j < x)
  have hc : FreeOn k y C := by
    intro hk a d hd H
    apply hf hk a d hd
    intro i hi
    have p := Bool.and_eq_true_iff.mp (H i hi).2
    exact ⟨of_decide_eq_true p.2,p.1⟩
  have eq (j : Nat) (hj : j ≤ x) : count C j = count A j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hj' : j < x := hj
      simp only [count, ih (by omega), C, hj', decide_true, Bool.and_true]
  have := (bounds C h).1
  rw [← ha, ← eq x (Nat.le_refl x)]
  exact Nat.le_trans this (upper hc)

theorem lip (k : Nat) (h : x ≤ y) : r k y + x ≤ r k x + y := by
  obtain ⟨A, hf, ha⟩ := attains k y
  have := upper (restrict hf h)
  have := (bounds A h).2
  omega

theorem positive (hk : 3 ≤ k) (hn : 0 < n) : 0 < r k n := by
  have h : FreeOn k 1 (fun _ => true) := by
    intro _ a d hd H
    have := (H 1 (by omega)).1
    omega
  exact Nat.le_trans (show 1 ≤ r k 1 from upper h) (mono k hn)

theorem subadd (k x y : Nat) : r k (x+y) ≤ r k x + r k y := by
  obtain ⟨A, hf, ha⟩ := attains k (x+y)
  let C := fun i => A (x+i)
  have hc : FreeOn k y C := by
    intro hk a d hd H
    apply hf hk (x+a) d hd
    intro i hi
    rw [Nat.add_assoc]
    exact ⟨Nat.add_lt_add_left (H i hi).1 _,(H i hi).2⟩
  have e (t : Nat) : count A (x+t) = count A x + count C t := by
    induction t with
    | zero => simp [count]
    | succ t ih => rw [Nat.add_succ, count, ih, count.eq_2 C, Nat.add_assoc]
  rw [← ha, e y]
  exact Nat.add_le_add (upper (restrict hf (by omega))) (upper hc)

def lift (m : Nat) (A B : Nat → Bool) (x : Nat) : Bool :=
  A (x / m) && B (x % m)

def Cyclic (s m : Nat) (B : Nat → Bool) : Prop :=
  ∀ a d : Nat, (∀ i < s, B ((a + i*d) % m) = true) → d % m = 0

theorem lift_free {s : Nat} (hm : 0 < m) (hs : s ≤ k)
    (hA : FreeOn k n A) (hB : Cyclic s m B) : FreeOn k (m*n) (lift m A B) := by
  intro hk a d hd H
  have hz := hB a d fun i hi =>
    (Bool.and_eq_true_iff.mp (H i (Nat.lt_of_lt_of_le hi hs)).2).2
  obtain ⟨q,rfl⟩ := Nat.dvd_of_mod_eq_zero hz
  have hq : 0 < q := by
    by_cases e : q = 0
    · simp [e] at hd
    · omega
  apply hA hk (a/m) q hq
  intro i hi
  have t := H i hi
  have hl : (a+i*(m*q))/m < n := (Nat.div_lt_iff_lt_mul hm).2
    (by rw [Nat.mul_comm n m]; exact t.1)
  have ha : A ((a+i*(m*q))/m) = true := (Bool.and_eq_true_iff.mp t.2).1
  rw [Nat.mul_left_comm i m q, Nat.add_mul_div_left _ _ hm] at hl ha
  exact ⟨hl,ha⟩

private theorem block (hm : 0 < m) (t j : Nat) (hj : j ≤ m) :
    count (lift m A B) (m*t + j) =
      count (lift m A B) (m*t) + (if A t then count B j else 0) := by
  induction j with
  | zero => simp [count]
  | succ j ih =>
    have h : j < m := hj
    have bit : lift m A B (m*t + j) = (A t && B j) := by
      unfold lift
      rw [Nat.mul_add_div hm, Nat.div_eq_of_lt h, Nat.add_zero, Nat.add_comm (m*t),
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
    rw [Nat.add_succ, count, ih (by omega), bit, count.eq_2 B j]
    cases A t <;> simp [Nat.add_assoc]

theorem count_lift (hm : 0 < m) (A B : Nat → Bool) (T : Nat) :
    count (lift m A B) (m*T) = count A T * count B m := by
  induction T with
  | zero => simp [count]
  | succ t ih =>
    rw [Nat.mul_succ, block hm t m (Nat.le_refl m), ih, count.eq_2 A t, Nat.add_mul]
    cases A t <;> simp

/-- A finite test checks only the residue classes of the start and step. -/
def test (s m : Nat) (B : Nat → Bool) : Bool :=
  (List.range m).all fun a => (List.range m).all fun d =>
    (d == 0) || !((List.range s).all fun i => B ((a + i*d) % m))

theorem checked {s : Nat} (hm : 0 < m) (ht : test s m B = true) :
    Cyclic s m B := by
  intro a d H
  have ha := List.all_eq_true.mp ht (a%m) (List.mem_range.mpr (Nat.mod_lt _ hm))
  have hd := List.all_eq_true.mp ha (d%m) (List.mem_range.mpr (Nat.mod_lt _ hm))
  have hit : ((List.range s).all fun i => B ((a%m + i*(d%m)) % m)) = true := by
    apply List.all_eq_true.mpr
    intro i hi
    have hh := H i (List.mem_range.mp hi)
    rw [Nat.add_mod, Nat.mul_mod] at hh
    rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod, Nat.mod_mod]
    exact hh
  rw [hit] at hd
  simpa using hd

def balanced (m b : Nat) (B : Nat → Bool) : Bool :=
  (count B m == b) &&
    (List.range m).all fun j => decide (b*j ≤ m*count B j)

/-- A length l pays for X/m units of length, with the unused cost measured
in units of the 1-Lipschitz bound. All quantities have integral coefficients. -/
def Pays (k X m b : Nat) : Prop :=
  ∃ l, r k l * b ≤ r k X ∧ b*X + m*(r k l*b) ≤ b*(m*l) + m*r k X

theorem pay {s : Nat} (hm : 0 < m) (hs : s ≤ k)
    (ht : test s m B = true) (hb : balanced m b B = true) (X : Nat) :
    Pays k X m b := by
  have cyc := checked hm ht
  obtain ⟨sz,den⟩ := Bool.and_eq_true_iff.mp hb
  have size : count B m = b := eq_of_beq sz
  let q := X/m
  let j := X%m
  have hj : j < m := Nat.mod_lt X hm
  have eq : m*q+j = X := Nat.div_add_mod X m
  have hden : b*j ≤ m*count B j :=
    of_decide_eq_true (List.all_eq_true.mp den j (List.mem_range.mpr hj))
  have cap : r k q*b ≤ r k X := by
    obtain ⟨A,fa,ea⟩ := attains k q
    have bound := upper (lift_free hm hs fa cyc)
    rw [count_lift hm, ea, size] at bound
    exact Nat.le_trans bound (mono k (by omega))
  by_cases same : r k (q+1) = r k q
  · refine ⟨q+1, by rw [same]; exact cap, ?_⟩
    rw [same, Nat.mul_succ m q]
    exact Nat.add_le_add (Nat.mul_le_mul_left b (by omega)) (Nat.mul_le_mul_left m cap)
  obtain ⟨A,fa,ea⟩ := attains k (q+1)
  have prev := upper (restrict fa (x := q) (by omega))
  have growth : r k q ≤ r k (q+1) := mono k (Nat.le_succ q)
  rw [count.eq_2 A q] at ea
  have last : A q = true := by
    cases h : A q
    · rw [h] at ea
      simp at ea
      omega
    · rfl
  rw [last] at ea
  simp only [ite_true] at ea
  have full : count A q = r k q := by omega
  have hx : m*q+j ≤ m*(q+1) := by rw [Nat.mul_succ]; omega
  have gain := upper (restrict (lift_free hm hs fa cyc) hx)
  rw [block hm q j (by omega), count_lift hm, full, size, last, eq] at gain
  simp only [ite_true] at gain
  refine ⟨q,cap,?_⟩
  have h := Nat.mul_le_mul_left m gain
  rw [Nat.mul_add m] at h
  calc
    _ = b*(m*q) + b*j + m*(r k q*b) := by rw [← Nat.mul_add, eq]
    _ ≤ b*(m*q) + m*r k X := by omega

def two (i : Nat) := decide (i < 2)
def three (i : Nat) := decide (i = 0 ∨ i = 1 ∨ i = 3)
def ten (i : Nat) := [0,1,4,6,10,15,17,18,23,25].contains i

theorem pay3 (hk : 3 ≤ k) (X : Nat) : Pays k X 3 2 :=
  pay (B := two) (by decide) hk (by decide) (by decide) X

theorem pay7 (hk : 3 ≤ k) (X : Nat) : Pays k X 7 3 :=
  pay (B := three) (by decide) hk (by decide) (by decide) X

theorem pay37 (hk : 3 ≤ k) (X : Nat) : Pays k X 37 10 :=
  pay (B := ten) (by decide) hk (by decide) (by decide) X

theorem cover3 (k N u v w : Nat) :
    r k N ≤ r k u + r k v + r k w ∨
    r k N + (u+v+w) ≤ r k u + r k v + r k w + N := by
  have := subadd k (u+v) w
  have := subadd k u v
  by_cases h : N ≤ u+v+w
  · have := mono k h
    omega
  · have := lip k (show u+v+w ≤ N by omega)
    omega

/-- The dilation bound is stronger than doubling, without a rounding term. -/
theorem dilation {N X : Nat} (hk : 3 ≤ k) (h : 777*N ≤ 391*X) :
    15*r k N ≤ 14*r k X := by
  obtain ⟨u,hu,eu⟩ := pay3 hk X
  obtain ⟨v,hv,ev⟩ := pay7 hk X
  obtain ⟨w,hw,ew⟩ := pay37 hk X
  have := cover3 k N u v w
  omega

theorem doubling (hk : 3 ≤ k) (N : Nat) : 15*r k N ≤ 14*r k (2*N) :=
  dilation hk (by omega)

#print axioms positive
#print axioms dilation
#print axioms doubling

theorem cover2 (k N u v : Nat) :
    r k N ≤ r k u + r k v ∨ r k N + (u+v) ≤ r k u + r k v + N := by
  have := subadd k u v
  by_cases h : N ≤ u+v
  · have := mono k h
    omega
  · have := lip k (show u+v ≤ N by omega)
    omega

def initial (b i : Nat) := decide (i < b)

theorem dilation4 {N X : Nat} (hk : 4 ≤ k) (h : 15*N ≤ 8*X) :
    6*r k N ≤ 5*r k X := by
  have cap : Pays k X 5 3 :=
    pay (B := initial 3) (by decide) hk (by decide) (by decide) X
  obtain ⟨u,hu,eu⟩ := pay3 (k := k) (by omega) X
  obtain ⟨v,hv,ev⟩ := cap
  have := cover2 k N u v
  omega

theorem pay5 (hk : 5 ≤ k) (X : Nat) : Pays k X 5 4 :=
  pay (B := initial 4) (by decide) hk (by decide) (by decide) X

theorem dilation5 {N X : Nat} (hk : 5 ≤ k) (h : 15*N ≤ 8*X) :
    4*r k N ≤ 3*r k X := by
  obtain ⟨u,hu,eu⟩ := pay3 (k := k) (by omega) X
  obtain ⟨v,hv,ev⟩ := pay5 hk X
  have := cover2 k N u v
  omega

theorem dilation7 {N X : Nat} (hk : 7 ≤ k) (h : 35*N ≤ 19*X) :
    3*r k N ≤ 2*r k X := by
  have cap : Pays k X 7 6 :=
    pay (B := initial 6) (by decide) hk (by decide) (by decide) X
  obtain ⟨u,hu,eu⟩ := pay5 (k := k) (by omega) X
  obtain ⟨v,hv,ev⟩ := cap
  have := cover3 k N u u v
  omega

#print axioms dilation4
#print axioms dilation5
#print axioms dilation7

/-- A smaller dilation suffices for a smaller gain. -/
theorem near {N X : Nat} (hk : 3 ≤ k) (h : 525*N ≤ 271*X) :
    42*r k N ≤ 41*r k X := by
  have cap : Pays k X 25 7 :=
    pay (B := fun i => [0,1,3,4,9,10,12].contains i)
      (by decide) hk (by decide) (by decide) X
  obtain ⟨u,hu,eu⟩ := pay3 hk X
  obtain ⟨v,hv,ev⟩ := pay7 hk X
  obtain ⟨w,hw,ew⟩ := cap
  have := cover3 k N u v w
  omega

theorem growth5 {N X : Nat} (hk : 5 ≤ k) (h : 45*N ≤ 23*X) :
    10*r k N ≤ 7*r k X := by
  have cap : Pays k X 9 5 :=
    pay (B := fun i => [0,1,2,3,5].contains i)
      (by decide) hk (by decide) (by decide) X
  obtain ⟨u,hu,eu⟩ := pay5 hk X
  obtain ⟨v,hv,ev⟩ := cap
  have := cover3 k N u u v
  omega

theorem growth7 {N X : Nat} (hk : 7 ≤ k) (h : 91*N ≤ 46*X) :
    18*r k N ≤ 11*r k X := by
  have cap : Pays k X 7 6 :=
    pay (B := initial 6) (by decide) hk (by decide) (by decide) X
  have cap' : Pays k X 13 9 :=
    pay (B := fun i => [0,1,2,3,4,5,7,9,10].contains i)
      (by decide) hk (by decide) (by decide) X
  obtain ⟨u,hu,eu⟩ := cap
  obtain ⟨v,hv,ev⟩ := cap'
  have := subadd k u u
  have := cover3 k N (u+u) u v
  omega

#print axioms near
#print axioms growth5
#print axioms growth7
end UniformDoubling
