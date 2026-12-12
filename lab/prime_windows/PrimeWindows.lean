-- SPDX-License-Identifier: Apache-2.0
-- Alexander Stephen Donahue, 2026. Lean 4.35.0 core.
/-!
# Sharp discrepancy and second moments for progression-free sets
The Basic section includes the first 166 lines of the Atlas source
lab/uniform_doubling/Doubling.lean at 57cd48908931c790f249cc534efabbd5a69147f1
(Apache-2.0), closing its namespace here. All proofs are checked from source.
Principal statements in the namespace UniformDoubling:
comparison, relative_asymptotic, event_bound, relative_one, sharp_event, pearson.
-/


/-! ## Basic -/
section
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
end UniformDoubling
end


/-! ## Prime -/
section
-- The nonzero residues modulo a prime give a progression-free digit.
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace UniformDoubling

/-- Euclid's divisibility characterization of a prime. -/
def PrimeMod (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ a b : Nat, p ∣ a*b → p ∣ a ∨ p ∣ b

private theorem distinct_map_range {L : List Nat} {f : Nat → Nat}
    (hn : L.Nodup) (hi : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) :
    (L.map f).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := List.nodup_cons.mp hn
    rw [List.map_cons,List.nodup_cons]
    constructor
    · intro he
      obtain ⟨y,hy,h⟩ := List.mem_map.mp he
      have t := hi y (List.mem_cons_of_mem _ hy) x (by simp) h
      exact hx (t ▸ hy)
    · exact ih hxs (fun u hu v hv => hi u (List.mem_cons_of_mem _ hu)
        v (List.mem_cons_of_mem _ hv))

def nonzero_digit (x : Nat) : Bool := decide (0 < x)

/-- A length-p progression avoiding zero modulo p has step zero modulo p. -/
theorem prime_cyclic {p : Nat} (hp : PrimeMod p) :
    Cyclic p p nonzero_digit := by
  intro a d h
  by_cases hz : d % p = 0
  · exact hz
  have hpos := hp.1
  let f := fun i : Nat => (a+i*d)%p
  have unequal : ∀ i j : Nat, i < j → j < p → f i = f j → False := by
    intro i j hij hj he
    unfold f at he
    have di := Nat.div_add_mod (a+i*d) p
    have dj := Nat.div_add_mod (a+j*d) p
    have dv : p ∣ (j-i)*d := by
      refine ⟨(a+j*d)/p - (a+i*d)/p,?_⟩
      rw [Nat.mul_sub,Nat.sub_mul]
      omega
    rcases hp.2 _ _ dv with hsub | hd
    · have := Nat.le_of_dvd (show 0 < j-i by omega) hsub
      omega
    · exact hz (Nat.mod_eq_zero_of_dvd hd)
  have hinj : ((List.range p).map f).Nodup := by
    apply distinct_map_range List.nodup_range
    intro i hi j hj he
    have hi' := List.mem_range.mp hi
    have hj' := List.mem_range.mp hj
    rcases Nat.lt_trichotomy i j with ht | ht | ht
    · exact False.elim (unequal i j ht hj' he)
    · exact ht
    · exact False.elim (unequal j i ht hi' he.symm)
  have small : (List.range p).map f ⊆ List.range' 1 (p-1) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have lo : 0 < f i := of_decide_eq_true (h i (List.mem_range.mp hi))
    have hi' : f i < p := Nat.mod_lt _ (by omega)
    exact List.mem_range'.mpr ⟨f i - 1,by omega,by omega⟩
  have card := hinj.length_le_of_subset small
  rw [List.length_map,List.length_range,List.length_range'] at card
  omega

private theorem count_nonzero (p : Nat) : count nonzero_digit p = p-1 := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [count.eq_2,ih]
    by_cases h : 0 < p
    · simp only [nonzero_digit,h,decide_true,ite_true]; omega
    · have : p = 0 := by omega
      subst p
      decide

/-- Each chosen high digit has precisely p-1 allowed low digits. -/
theorem prime_lift {p k : Nat} (hp : PrimeMod p) (hk : p ≤ k) (n : Nat) :
    (p-1)*r k n ≤ r k (p*n) := by
  obtain ⟨A,hA,ha⟩ := attains k n
  have hpos : 0 < p := Nat.lt_of_lt_of_le (by decide : 0 < 2) hp.1
  have hu := upper (lift_free hpos hk hA (prime_cyclic hp))
  rw [count_lift hpos,ha,count_nonzero,Nat.mul_comm] at hu
  exact hu

private theorem count_every (n : Nat) : count (fun _ => true) n = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [count,ih]

theorem before_length {p : Nat} (hp : 2 ≤ p) : r p (p-1) = p-1 := by
  have all : FreeOn p (p-1) (fun _ => true) := by
    intro _ a d hd h
    have := (h (p-1) (by omega)).1
    have := Nat.le_mul_of_pos_right (p-1) hd
    omega
  have lo := upper all
  rw [count_every] at lo
  obtain ⟨A,_,he⟩ := attains p (p-1)
  have hi := (bounds A (Nat.zero_le (p-1))).2
  rw [count.eq_1] at hi
  omega

theorem at_length {p : Nat} (hp : 2 ≤ p) : r p p = p-1 := by
  have lo := mono p (show p-1 ≤ p by omega)
  rw [before_length hp] at lo
  obtain ⟨A,hf,ha⟩ := attains p p
  by_cases hi : r p p < p
  · omega
  apply False.elim
  apply hf (by omega) 0 1 (by decide)
  intro i h
  simp only [Nat.mul_one,Nat.zero_add]
  refine ⟨h,?_⟩
  have h1 := (bounds A (Nat.zero_le i)).2
  rw [count.eq_1] at h1
  have h2 := (bounds A (show i+1 ≤ p by omega)).2
  rw [count.eq_2 A i] at h2
  split at h2
  · assumption
  · omega

#print axioms prime_lift
#print axioms before_length
#print axioms at_length
end UniformDoubling
end


/-! ## Defect -/
section
-- The maximal excess of an interval over the proportional share.
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace UniformDoubling
noncomputable def defect (k n x : Nat) : Int :=
  (n:Int)*(r k x:Int) - (x:Int)*(r k n:Int)

private theorem finite_max (g : Nat → Int) (m : Nat) :
    ∃ i, i ≤ m ∧ ∀ j, j ≤ m → g j ≤ g i := by
  induction m with
  | zero => exact ⟨0, Nat.le_refl _, by intro j h; rw [show j=0 by omega]; omega⟩
  | succ m ih =>
    obtain ⟨i,hi,h⟩ := ih
    by_cases cmp : g (m+1) ≤ g i
    · refine ⟨i,by omega,?_⟩
      intro j hj
      by_cases e : j=m+1
      · rwa [e]
      · exact h _ (by omega)
    · refine ⟨m+1,Nat.le_refl _,?_⟩
      intro j hj
      by_cases e : j=m+1
      · rw [e]; omega
      · have := h j (by omega); omega

theorem defect_period (k n x : Nat) : defect k n (x+n) ≤ defect k n x := by
  have bound := Int.mul_le_mul_of_nonneg_left
    (show (r k (x+n):Int) ≤ (r k x:Int)+(r k n:Int) by have := subadd k x n; omega)
    (show 0 ≤ (n:Int) by omega)
  rw [Int.mul_add] at bound
  unfold defect
  rw [Int.natCast_add, Int.add_mul]
  omega

theorem defect_max (k n : Nat) (hn : 0 < n) :
    ∃ x, x ≤ n ∧ ∀ y, defect k n y ≤ defect k n x := by
  obtain ⟨x,hx,ok⟩ := finite_max (defect k n) n
  refine ⟨x,hx,?_⟩
  intro y
  induction y using Nat.strongRecOn with
  | ind y ih =>
    by_cases hl : y ≤ n
    · exact ok _ hl
    · have h := defect_period k n (y-n)
      rw [Nat.sub_add_cancel (by omega)] at h
      exact Int.le_trans h (ih (y-n) (by omega))

def Expands (k p : Nat) : Prop := ∀ x, (p-1)*r k x ≤ r k (p*x)

theorem discrepancy {p k : Nat} (hp : 2 ≤ p) (lifted : Expands k p)
    (n : Nat) (hn : 0 < n) (t : Nat) :
    (p-1)*n*r k t ≤ ((p-1)*t+n)*r k n := by
  obtain ⟨x,hx,hm⟩ := defect_max k n hn
  have hl := lifted x
  have h1 := Int.mul_le_mul_of_nonneg_left (show ((p:Int)-1)*(r k x:Int) ≤ (r k (p*x):Int)
    by rw [← show ((p-1:Nat):Int) = (p:Int)-1 by omega, ← Int.natCast_mul]; omega)
    (show 0 ≤ (n:Int) by omega)
  have h2 := Int.mul_le_mul_of_nonneg_left (show (r k x:Int) ≤ (r k n:Int) by
    have := mono k hx; omega) (show 0 ≤ (n:Int) by omega)
  have h3 := hm (p*x)
  have h4 := Int.mul_le_mul_of_nonneg_left (hm t) (show 0 ≤ (p:Int)-1 by omega)
  have eq : ((p:Int)-1)*defect k n x =
      defect k n (p*x) - defect k n x + (n:Int)*(r k x:Int) +
      ((n:Int)*(((p:Int)-1)*(r k x:Int)) - (n:Int)*(r k (p*x):Int)) := by
    unfold defect; rw [Int.natCast_mul]; grind
  have h5 : ((p:Int)-1)*defect k n t ≤ (n:Int)*(r k n:Int) := by omega
  have finish : ((p:Int)-1)*(n:Int)*(r k t:Int) ≤
      (((p:Int)-1)*(t:Int)+n)*(r k n:Int) := by
    unfold defect at h5
    rw [Int.mul_sub,← Int.mul_assoc,← Int.mul_assoc] at h5
    rw [Int.add_mul]; omega
  rw [← show ((p-1:Nat):Int) = (p:Int)-1 by omega] at finish
  simp only [← Int.natCast_mul, ← Int.natCast_add] at finish
  omega

theorem lift_pow {k p : Nat} (h : Expands k p) (q x : Nat) :
    (p-1)^q * r k x ≤ r k (p^q*x) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_comm ((p-1)^q), Nat.mul_comm (p^q),
      Nat.mul_assoc, Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ ih) (h _)

/-- All lengths, including remainders much shorter than n. -/
theorem comparison {p k : Nat} (hp : 2 ≤ p) (h : Expands k p) (n : Nat) (hn : 0 < n)
    (q x : Nat) :
    (p-1)^(q+1)*n*r k x ≤ (p^q*(p-1)*r k n)*x+n*r k n := by
  have lo := Nat.mul_le_mul_left ((p-1)*n) (lift_pow h q x)
  have hi := discrepancy hp h n hn (p^q*x)
  rw [show (p-1)^(q+1)*n*r k x = (p-1)*n*((p-1)^q*r k x) by
    rw [Nat.pow_succ]; grind]
  apply Nat.le_trans lo
  rw [show p^q*(p-1)*r k n*x+n*r k n = ((p-1)*(p^q*x)+n)*r k n by grind]
  exact hi

theorem relative {p k : Nat} (hp : 2 ≤ p) (h : Expands k p)
    {n m q : Nat} (hm : 0 < m) (hs : m ≤ p^q*n) :
    (p-1)^(q+1)*m*r k n ≤ p^(q+1)*n*r k m := by
  have h1 := comparison hp h m hm q n
  have h2 := Nat.mul_le_mul_right (r k m) hs
  have he : p^(q+1)*n*r k m = p^q*(p-1)*r k m*n+p^q*n*r k m := by
    rw [Nat.pow_succ]
    have e : p=(p-1)+1 := by omega
    calc
      _ = p^q*((p-1)+1)*n*r k m := by rw [← e]
      _ = _ := by grind
  omega

#print axioms discrepancy
#print axioms comparison
#print axioms relative
end UniformDoubling
end


/-! ## Parts -/
section
-- Restriction to finite arithmetic progressions and summation with multiplicity.
set_option autoImplicit false
namespace UniformDoubling

structure APBlock where
  start : Nat
  step : Nat
  len : Nat
  valid : 0 < step

def APBlock.hits (A : Nat → Bool) (B : APBlock) : Nat :=
  count (fun i => A (B.start + i*B.step)) B.len

def APBlock.fits (n : Nat) (B : APBlock) : Prop :=
  ∀ i < B.len, B.start + i*B.step < n

/-- The image of a progression of indices has positive step. -/
theorem block_free {k n : Nat} {A : Nat → Bool} (ha : FreeOn k n A)
    (B : APBlock) (hb : APBlock.fits n B) : APBlock.hits A B ≤ r k B.len := by
  unfold APBlock.hits
  apply upper
  intro hk a d hd H
  apply ha hk (B.start+a*B.step) (d*B.step) (Nat.mul_pos hd B.valid)
  intro i hi
  rw [Nat.add_assoc, ← Nat.mul_assoc, ← Nat.add_mul]
  exact ⟨hb _ (H i hi).1, (H i hi).2⟩

/-- The sum counts overlaps with multiplicity. A list may contain repeated blocks. -/
theorem blocks_bound {k n C P Q : Nat} {A : Nat → Bool} (ha : FreeOn k n A)
    (bs : List APBlock) (hb : ∀ B ∈ bs, APBlock.fits n B)
    (h : ∀ x, C * r k x ≤ P * x + Q) :
    C * (bs.map (APBlock.hits A)).sum ≤ P * (bs.map APBlock.len).sum + Q * bs.length := by
  induction bs with
  | nil => simp
  | cons B bs ih =>
    have hh := Nat.le_trans (Nat.mul_le_mul_left C (block_free ha B (hb B (by simp)))) (h B.len)
    have ht := ih (fun b hm => hb b (List.mem_cons_of_mem _ hm))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

def APBlock.interval (start len : Nat) : APBlock := ⟨start,1,len,by decide⟩

theorem adjacent (A : Nat → Bool) (x y : Nat) :
    count A (x+y) = count A x + APBlock.hits A (APBlock.interval x y) := by
  simp only [APBlock.hits, APBlock.interval, Nat.mul_one]
  induction y with
  | zero => simp [count]
  | succ y ih =>
    rw [Nat.add_succ, count, ih, count.eq_2 (fun i => A (x+i)), Nat.add_assoc]

theorem interval_fits {x y n : Nat} (h : x+y ≤ n) :
    APBlock.fits n (APBlock.interval x y) := by
  simp only [APBlock.fits, APBlock.interval, Nat.mul_one]
  omega

def APBlock.sites (B : APBlock) : List Nat :=
  (List.range B.len).map fun i => B.start + i*B.step

/-- Every site in [0,n) occurs with multiplicity exactly one. -/
def Partition (n : Nat) (bs : List APBlock) : Prop :=
  (bs.flatMap APBlock.sites).Perm (List.range n)

theorem Partition.fits {n : Nat} {bs : List APBlock} (hp : Partition n bs) :
    ∀ B ∈ bs, APBlock.fits n B := by
  intro B hb i hi
  unfold Partition at hp
  apply List.mem_range.mp
  apply hp.mem_iff.mp
  exact List.mem_flatMap.mpr ⟨B,hb,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩⟩

private theorem perm_sum_nat {as bs : List Nat} (h : as.Perm bs) : as.sum = bs.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap _ _ _ => simp only [List.sum_cons]; omega
  | trans _ _ l r => exact l.trans r

private theorem sum_indicator (A : Nat → Bool) (n : Nat) :
    ((List.range n).map fun i => if A i then 1 else 0).sum = count A n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, count]; simp

theorem partition_totals {n : Nat} {bs : List APBlock} (hp : Partition n bs)
    (A : Nat → Bool) :
    (bs.map APBlock.len).sum = n ∧ (bs.map (APBlock.hits A)).sum = count A n := by
  unfold Partition at hp
  let w := fun i => if A i then 1 else 0
  have aux (xs : List APBlock) :
      (xs.map APBlock.len).sum = (xs.flatMap APBlock.sites).length ∧
      (xs.map (APBlock.hits A)).sum = ((xs.flatMap APBlock.sites).map w).sum := by
    induction xs with
    | nil => exact ⟨rfl,rfl⟩
    | cons B xs ih =>
      simp only [List.flatMap_cons, List.map_cons, List.sum_cons, List.length_append,
        List.map_append, List.sum_append, ih.1, ih.2]
      constructor
      · simp [APBlock.sites]
      · have he : (B.sites.map w).sum = APBlock.hits A B := by
          unfold APBlock.sites APBlock.hits
          rw [List.map_map]
          exact sum_indicator (fun i => A (B.start + i*B.step)) B.len
        rw [he]
  rw [(aux bs).1, (aux bs).2, hp.length_eq, List.length_range, perm_sum_nat (hp.map w)]
  exact ⟨rfl,sum_indicator A n⟩

/-- Bounds for a chosen subfamily and its complementary subfamily. -/
theorem partition_sides {k n C P Q : Nat} {A : Nat → Bool}
    (ha : FreeOn k n A) (bs cs : List APBlock) (hp : Partition n (bs ++ cs))
    (h : ∀ x, C * r k x ≤ P * x + Q) :
    C * (bs.map (APBlock.hits A)).sum ≤ P * (bs.map APBlock.len).sum + Q * bs.length ∧
    C * count A n + P * (bs.map APBlock.len).sum ≤
      C * (bs.map (APBlock.hits A)).sum + P * n + Q * cs.length := by
  have hl := blocks_bound ha bs (fun B hb => hp.fits B (List.mem_append_left _ hb)) h
  have hr := blocks_bound ha cs (fun B hb => hp.fits B (List.mem_append_right _ hb)) h
  have he := partition_totals hp A
  simp only [List.map_append, List.sum_append] at he
  refine ⟨hl,?_⟩
  have el := congrArg (fun t => P*t) he.1
  have er := congrArg (fun t => C*t) he.2
  simp only [Nat.mul_add] at el er
  omega

#print axioms block_free
#print axioms blocks_bound
#print axioms adjacent
#print axioms partition_totals
#print axioms partition_sides
end UniformDoubling
end


/-! ## Ratios -/
section
-- Relative asymptotics, uniformly in the starting length.
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace UniformDoubling

theorem bernoulli (p j : Nat) (hp : 1 ≤ p) :
    p^j * p ≤ (p-1)^j * p + j * p^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := Nat.mul_le_mul_right (p-1) ih
    rw [Nat.pow_succ,Nat.pow_succ]
    have eq : p^j*p*p = p^j*p*(p-1)+p^j*p := by
      rw [← Nat.mul_succ, show (p-1).succ=p by omega]
    rw [Nat.add_mul] at h
    rw [eq]
    have he : (p-1)^j*p*(p-1) = (p-1)^j*(p-1)*p := by grind
    have he' : (j+1)*(p^j*p) = j*p^j*p+p^j*p := by grind
    have hle := Nat.mul_le_mul_left (j*p^j) (show p-1 ≤ p by omega)
    omega

theorem accuracy_power (p L j : Nat) (hp : 1 ≤ p) (h : L*j ≤ p) :
    (L-1)*p^j ≤ L*(p-1)^j := by
  by_cases hl : L = 0
  · simp [hl]
  have b := Nat.mul_le_mul_left L (bernoulli p j hp)
  rw [Nat.mul_add,← Nat.mul_assoc L j,Nat.mul_comm (L*j) (p^j)] at b
  have h2 := Nat.mul_le_mul_left (p^j) h
  have eq : L*(p^j*p) = (L-1)*(p^j*p)+p^j*p := by
    rw [← Nat.succ_mul,show (L-1).succ=L by omega]
  rw [eq] at b
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [Nat.mul_assoc,Nat.mul_assoc L]
  omega

theorem density_window {k p m n q L : Nat} (hp : PrimeMod p) (hk : p ≤ k)
    (hm : 0 < m) (hsize : m ≤ p^q*n) (hacc : L*(q+1) ≤ p) :
    (L-1)*m*r k n ≤ L*n*r k m := by
  have h0 := hp.1
  have a := accuracy_power p L (q+1) (by omega) hacc
  have b := relative hp.1 (k:=k) (prime_lift hp hk) hm hsize
  have c := Nat.mul_le_mul_right (m*r k n) a
  have d := Nat.mul_le_mul_left L b
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (show 0 < p by omega) (n:=q+1))
  calc
    _ = (L-1)*p^(q+1)*(m*r k n) := by grind
    _ ≤ L*(p-1)^(q+1)*(m*r k n) := c
    _ = L*((p-1)^(q+1)*m*r k n) := by grind
    _ ≤ L*(p^(q+1)*n*r k m) := d
    _ = _ := by grind

/-- Mutual relative error in the cross-products, with tolerance 1/L.
For positive a,b this is equivalent to a/b tending to one. -/
def EquivalentCounts (a b : Nat → Nat) : Prop :=
  (∀ i, 0 < a i ∧ 0 < b i) ∧
  ∀ L : Nat, 2 ≤ L → ∃ I, ∀ i, I ≤ i →
    (L-1)*a i ≤ L*b i ∧ (L-1)*b i ≤ L*a i

theorem relative_asymptotic (k p m n q : Nat → Nat)
    (h : ∀ i, 3 ≤ k i ∧ PrimeMod (p i) ∧ p i ≤ k i ∧
      0 < n i ∧ n i ≤ m i ∧ m i ≤ p i ^ q i * n i)
    (growth : ∀ L : Nat, 2 ≤ L → ∃ I, ∀ i, I ≤ i → L*(q i+1) ≤ p i) :
    EquivalentCounts (fun i => m i*r (k i) (n i)) (fun i => n i*r (k i) (m i)) := by
  constructor
  · intro i
    obtain ⟨hk,_,_,hn,hlt,_⟩ := h i
    have hm := Nat.lt_of_lt_of_le hn hlt
    exact ⟨Nat.mul_pos hm (positive hk hn),Nat.mul_pos hn (positive hk hm)⟩
  intro L hL
  obtain ⟨I,hI⟩ := growth L hL
  refine ⟨I,?_⟩
  intro i hi
  obtain ⟨_,hp,hk,hn,hlt,hs⟩ := h i
  have hm := Nat.lt_of_lt_of_le hn hlt
  have hpos := hp.1
  have lo := density_window hp hk hm hs (hI i hi)
  have hi' := density_window hp hk hn (Nat.le_trans hlt
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (show 0 < p i by omega)))) (hI i hi)
  simp only [Nat.mul_assoc] at lo hi'
  exact ⟨lo,hi'⟩

/-- No uniformly smaller first-order coefficient is possible. -/
theorem sharp_pair {p : Nat} (hp : 2 ≤ p) :
    p * r p (p-1) = (p-1)*r p p + r p p := by
  rw [before_length hp,at_length hp,← Nat.succ_mul,show (p-1).succ=p by omega]

#print axioms density_window
#print axioms relative_asymptotic
#print axioms sharp_pair
end UniformDoubling
end


/-! ## TV -/
section
-- Two-sided event bounds on an arbitrary partition into progressions.
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace UniformDoubling

def eventScale (p q : Nat) : Nat := (p-1)^(q+1)
def eventError (p q m : Nat) : Nat := p^q*(p-1) - eventScale p q + m

theorem eventScale_le (p q : Nat) : eventScale p q ≤ p^q*(p-1) := by
  unfold eventScale
  rw [Nat.pow_succ]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le _ _) _)

private theorem event_arithmetic {D B n H x y l c : Nat}
    (hd : D ≤ B) (hy : y ≤ n)
    (upperHits : D*n*x ≤ B*H*y + n*H*l)
    (upperRest : D*n*H + B*H*y ≤ D*n*x + B*H*n + n*H*c) :
    D*n*x ≤ D*H*y + (B-D+(l+c))*n*H ∧
    D*H*y ≤ D*n*x + (B-D+(l+c))*n*H := by
  have hs : B*H*y = D*H*y + (B-D)*H*y := by
    rw [← Nat.add_mul, ← Nat.add_mul, Nat.add_sub_of_le hd]
  have ht : B*H*n = D*n*H + (B-D)*n*H := by
    rw [← Nat.add_mul, ← Nat.add_mul, Nat.add_sub_of_le hd]
    grind
  have hsmall : (B-D)*H*y ≤ (B-D)*n*H := by
    rw [show (B-D)*n*H = (B-D)*H*n by grind]
    exact Nat.mul_le_mul_left _ hy
  have ee : (B-D+(l+c))*n*H = (B-D)*n*H + n*H*l + n*H*c := by grind
  omega

/-- An event is any subfamily of cells, enumerated first. The complementary
cells follow in the same partition. This covers both empty events as well. -/
theorem event_bound {p k n : Nat} {A : Nat → Bool}
    (hp : PrimeMod p) (hk : p ≤ k) (hn : 0 < n)
    (ha : FreeOn k n A) (he : count A n = r k n)
    (q : Nat) (bs cs : List APBlock) (hpart : Partition n (bs ++ cs)) :
    eventScale p q * n * (bs.map (APBlock.hits A)).sum ≤
      eventScale p q * r k n * (bs.map APBlock.len).sum +
      eventError p q (bs.length + cs.length) * n * r k n ∧
    eventScale p q * r k n * (bs.map APBlock.len).sum ≤
      eventScale p q * n * (bs.map (APBlock.hits A)).sum +
      eventError p q (bs.length + cs.length) * n * r k n := by
  have sizes := (partition_totals hpart A).1
  rw [List.map_append, List.sum_append] at sizes
  have h := partition_sides ha bs cs hpart (comparison hp.1 (prime_lift hp hk) n hn q)
  rw [he] at h
  exact event_arithmetic (eventScale_le p q) (by omega) h.1 h.2

#print axioms eventScale_le
#print axioms event_bound
end UniformDoubling
end


/-! ## Sharp -/
section
-- First-order upper bound and a two-cell event attaining the asymptotic constant.
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace UniformDoubling

/-- The one-step comparison keeps the scale error linear in the dilation T. -/
theorem relative_one {p k n m T : Nat} (hp : PrimeMod p) (hk : p ≤ k)
    (hn : 0 < n) (hs : n ≤ T*m) :
    (p-1)^2*n*r k m ≤ (p*(p-1)+T)*m*r k n := by
  have h := comparison hp.1 (prime_lift hp hk) n hn 1 m
  rw [Nat.pow_one] at h
  refine Nat.le_trans h ?_
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_right_comm (p*(p-1)) m]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right (r k n) hs) _

def firstSites (t i : Nat) : Bool := decide (i < t)

private theorem count_firstSites (t x : Nat) (h : x ≤ t) :
    count (firstSites t) x = x := by
  induction x with
  | zero => rfl
  | succ x ih =>
    have hx : x < t := h
    rw [count.eq_2, ih (by omega)]
    simp [firstSites, hx]

/-- The prefix of length k-1 is an extremizer in the interval of length k. -/
theorem firstSites_extremal {k : Nat} (hk : 2 ≤ k) :
    FreeOn k k (firstSites (k-1)) ∧ count (firstSites (k-1)) k = r k k := by
  constructor
  · intro _ a d hd H
    have hit : a + (k-1)*d < k-1 := of_decide_eq_true (H (k-1) (by omega)).2
    have := Nat.le_mul_of_pos_right (k-1) hd
    omega
  · have e : count (firstSites (k-1)) (k-1+1) = k-1 := by
      rw [count.eq_2, count_firstSites _ _ (Nat.le_refl _)]
      simp [firstSites]
    rw [show k-1+1=k by omega] at e
    exact e.trans (at_length hk).symm

/-- Taking the first cell as the event, its mass exceeds its length share
by exactly 1/k. The displayed equality clears the denominator k * r k k. -/
theorem sharp_event {k : Nat} (hk : 2 ≤ k) :
    let A := firstSites (k-1)
    let B := APBlock.interval 0 (k-1)
    let C := APBlock.interval (k-1) 1
    FreeOn k k A ∧ count A k = r k k ∧ Partition k [B,C] ∧
    k * APBlock.hits A B = r k k * B.len + r k k := by
  dsimp only
  obtain ⟨hf, he⟩ := firstSites_extremal hk
  refine ⟨hf, he, ?_, ?_⟩
  · have full : List.range k = List.range (k-1) ++ [k-1] := by
      rw [← List.range_succ, show (k-1).succ=k by omega]
    simp [Partition, APBlock.sites, APBlock.interval, full, show List.range 1 = [0] from rfl]
  · simp only [APBlock.hits, APBlock.interval, Nat.zero_add, Nat.mul_one]
    rw [count_firstSites _ _ (Nat.le_refl _), at_length hk, ← Nat.mul_succ,
      show (k-1).succ=k by omega, Nat.mul_comm]

#print axioms relative_one
#print axioms firstSites_extremal
#print axioms sharp_event
end UniformDoubling
end


/-! ## Energy -/
section
-- A uniform second moment estimate, including cells of arbitrarily small mass.
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace UniformDoubling

private theorem energy_small {b p x n y R : Nat} (hb : 2 ≤ b) (ep : p = b+1)
    (lo : b^2*y ≤ 2*R)
    (ih : b^2*n*(b*y)^2 ≤ p*b*(p*x)*R*(b*y)+6*(p*x)*R^2) :
    b^2*n*y^2 ≤ p*b*x*R*y+6*x*R^2 := by
  have bound : 8*p ≤ 6*b^2 := by
    have e := Nat.mul_le_mul_left b hb
    rw [Nat.pow_two]
    omega
  have l := Nat.mul_le_mul_left (p*x*R) lo
  have t := Nat.mul_le_mul_right (x*R^2) bound
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (show 0 < b by omega) (n:=2))
  calc
    _ = b^2*n*(b*y)^2 := by grind
    _ ≤ p*b*(p*x)*R*(b*y)+6*(p*x)*R^2 := ih
    _ = b^2*(p*b*x*R*y)+p*x*R*(b^2*y)+6*(p*x)*R^2 := by grind
    _ ≤ b^2*(p*b*x*R*y)+p*x*R*(2*R)+6*(p*x)*R^2 := by omega
    _ = b^2*(p*b*x*R*y)+8*p*(x*R^2) := by grind
    _ ≤ b^2*(p*b*x*R*y)+6*b^2*(x*R^2) := by omega
    _ = _ := by grind

theorem cell_energy {p k n : Nat} (hp : PrimeMod p) (hk : p ≤ k) (hp3 : 3 ≤ p)
    (hn : 0 < n) (x y : Nat) (hx : 0 < x) (hy : y ≤ r k x) :
    (p-1)^2*n*y^2 ≤ p*(p-1)*x*r k n*y + 6*x*(r k n)^2 := by
  let b := p-1
  have hb : 2 ≤ b := by unfold b; omega
  have ep : p = b+1 := by unfold b; omega
  have h1 := comparison hp.1 (prime_lift hp hk) n hn 1 x
  rw [Nat.pow_one] at h1
  have h : b^2*n*y ≤ p*b*x*r k n+n*r k n := by
    rw [Nat.mul_right_comm (p*b) x]
    exact Nat.le_trans (Nat.mul_le_mul_left _ hy) h1
  have bp : b ≤ p := by omega
  by_cases hs : p^2*x < n
  · have lo : b^2*y ≤ 2*r k n := by
      have g : p*b*x ≤ n := Nat.le_trans (Nat.mul_le_mul_right x
        (show p*b ≤ p^2 by rw [Nat.pow_two]; exact Nat.mul_le_mul_left p bp)) (Nat.le_of_lt hs)
      have gg := Nat.mul_le_mul_right (r k n) g
      apply Nat.le_of_mul_le_mul_left _ hn
      rw [show n*(b^2*y) = b^2*n*y by grind,show n*(2*r k n)=n*r k n+n*r k n by grind]
      omega
    apply energy_small hb ep lo
    have exp := prime_lift hp hk x
    exact cell_energy hp hk hp3 hn (p*x) (b*y) (Nat.mul_pos (by omega) hx)
      (Nat.le_trans (Nat.mul_le_mul_left _ hy) exp)
  · have g : n*y ≤ 6*x*r k n := by
      have bd : p*b+p^2 ≤ 6*b^2 := by
        rw [ep,show (b+1)*b+(b+1)^2=2*(b*b)+3*b+1 by grind,Nat.pow_two]
        have := Nat.mul_le_mul_left b hb
        omega
      have u := Nat.mul_le_mul_right (r k n) (show n ≤ p^2*x by omega)
      apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (show 0 < b by omega) (n:=2))
      calc
        _ = b^2*n*y := by grind
        _ ≤ p*b*x*r k n+p^2*x*r k n := by omega
        _ = (p*b+p^2)*(x*r k n) := by grind
        _ ≤ 6*b^2*(x*r k n) := Nat.mul_le_mul_right _ bd
        _ = _ := by grind
    calc
      _ = (b^2*n*y)*y := by change b^2*n*y^2 = _; grind
      _ ≤ (p*b*x*r k n+n*r k n)*y := Nat.mul_le_mul_right _ h
      _ = p*b*x*r k n*y+n*y*r k n := by grind
      _ ≤ p*b*x*r k n*y+6*x*r k n*r k n := Nat.add_le_add_left (Nat.mul_le_mul_right _ g) _
      _ = _ := by rw [Nat.pow_two (r k n),← Nat.mul_assoc (6*x)]
termination_by n-x
decreasing_by
  have t := Nat.mul_lt_mul_of_pos_right (show 1 < p by omega) hx
  have u : p*x ≤ p^2*x := Nat.mul_le_mul_right x (by
    rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right p (by omega))
  omega

#print axioms cell_energy
end UniformDoubling
end


/-! ## Pearson -/
section
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace UniformDoubling

/-- Cleared numerator of a cell's contribution to 1 + Pearson divergence.
Choose d divisible by each positive cell length to get equality before rounding. -/
def APBlock.mass2 (A : Nat → Bool) (n d : Nat) (B : APBlock) : Nat :=
  d*n*(B.hits A)^2 / B.len

theorem mass2_exact (A : Nat → Bool) (n d : Nat) (B : APBlock)
    (_hl : 0 < B.len) (hd : B.len ∣ d) :
    B.len * APBlock.mass2 A n d B = d*n*(B.hits A)^2 := by
  exact Nat.mul_div_cancel' (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd hd _) _)

private theorem sum_score {n d C P Q : Nat} {A : Nat → Bool}
    (bs : List APBlock) (hgood : ∀ B ∈ bs, 0 < B.len ∧
      C*n*(B.hits A)^2 ≤ P*B.len*(B.hits A)+Q*B.len) :
    C*(bs.map (APBlock.mass2 A n d)).sum ≤
      d*P*(bs.map (APBlock.hits A)).sum + d*Q*bs.length := by
  induction bs with
  | nil => simp
  | cons B bs ih =>
    obtain ⟨hl,hb⟩ := hgood B (by simp)
    have ht := ih (fun b hm => hgood b (List.mem_cons_of_mem _ hm))
    have hh : C*APBlock.mass2 A n d B ≤ d*P*(B.hits A)+d*Q := by
      apply Nat.le_of_mul_le_mul_right _ hl
      calc
        _ = C*(APBlock.mass2 A n d B*B.len) := by grind
        _ ≤ C*(d*n*(B.hits A)^2) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
        _ = d*(C*n*(B.hits A)^2) := by grind
        _ ≤ d*(P*B.len*(B.hits A)+Q*B.len) := Nat.mul_le_mul_left d hb
        _ = _ := by grind
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

/-- Scale every cell by the same power before applying the energy estimate. -/
theorem pearson {p k n : Nat} {A : Nat → Bool}
    (hp : PrimeMod p) (hk : p ≤ k) (hp3 : 3 ≤ p)
    (hn : 0 < n) (ha : FreeOn k n A) (he : count A n = r k n)
    (bs : List APBlock) (hpart : Partition n bs) (hl : ∀ B ∈ bs, 0 < B.len)
    (q d : Nat) :
    ((p-1)^(q+1))^2 * (bs.map (APBlock.mass2 A n d)).sum ≤
      (p^(q+1)*(p-1)^(q+1) + 6*p^q*bs.length)*d*(r k n)^2 := by
  let b := p-1
  let P := p^(q+1)*b^(q+1)*r k n
  let Q := 6*p^q*(r k n)^2
  have good : ∀ B ∈ bs, 0 < B.len ∧
      (b^(q+1))^2*n*(B.hits A)^2 ≤ P*B.len*(B.hits A)+Q*B.len := by
    intro B hm
    have h := Nat.le_trans (Nat.mul_le_mul_left (b^q) (block_free ha B (hpart.fits B hm)))
      (lift_pow (prime_lift hp hk) q B.len)
    have e := cell_energy hp hk hp3 hn (p^q*B.len) (b^q*B.hits A)
      (Nat.mul_pos (Nat.pow_pos (by omega)) (hl B hm)) h
    refine ⟨hl B hm,?_⟩
    unfold P Q
    rw [Nat.pow_succ b q,Nat.pow_succ p q]
    change b^2*n*(b^q*B.hits A)^2 ≤ p*b*(p^q*B.len)*r k n*(b^q*B.hits A)+6*(p^q*B.len)*(r k n)^2 at e
    rw [show (b^q*b)^2*n*(B.hits A)^2 = b^2*n*(b^q*B.hits A)^2 by grind]
    exact Nat.le_trans e (Nat.le_of_eq (by grind))
  have s := sum_score (d:=d) bs good
  rw [(partition_totals hpart A).2,he] at s
  refine Nat.le_trans s ?_
  unfold P Q b
  exact Nat.le_of_eq (by grind)

#print axioms mass2_exact
#print axioms pearson
end UniformDoubling
end
