import Std

/-!
# Extremal sizes of progression-free subsets of natural intervals

The interval of length n is [0,n). For k ≥ 2 a nonconstant progression
can be oriented in increasing order, so the step d is positive. There
are no nonconstant progressions of length zero or one. All counts below
are taken on actual predicates on Nat with a finite support bound.
-/

namespace IntervalGrowth

open Classical

def Free (k : Nat) (S : Nat → Prop) : Prop :=
  2 ≤ k → ∀ x d : Nat, 0 < d → (∀ i : Nat, i < k → S (x + i*d)) → False

def Inside (n : Nat) (S : Nat → Prop) : Prop :=
  ∀ x : Nat, S x → x < n

noncomputable def count (S : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n + 1 => count S n + if S n then 1 else 0

theorem count_le (S : Nat → Prop) (n : Nat) : count S n ≤ n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [count]
    split <;> omega

theorem count_mono {S T : Nat → Prop} {n : Nat}
    (h : ∀ x, x < n → S x → T x) : count S n ≤ count T n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have h' := ih (fun x hx => h x (by omega))
    have hn := h n (by omega)
    rw [count, count]
    by_cases hs : S n
    · rw [ite_eq_left hs, ite_eq_left (hn hs)]
      omega
    · rw [ite_eq_right hs]
      split <;> omega

theorem count_add (S : Nat → Prop) (a b : Nat) :
    count S (a+b) = count S a + count (fun x => S (a+x)) b := by
  induction b with
  | zero => simp [count]
  | succ b ih =>
    rw [Nat.add_succ, count, ih, count, Nat.add_assoc]

theorem count_interval {S : Nat → Prop} {m n : Nat} (h : m ≤ n) :
    count S m ≤ count S n := by
  have e := count_add S m (n-m)
  rw [Nat.add_sub_of_le h] at e
  omega

def Attained (k n v : Nat) : Prop :=
  ∃ S : Nat → Prop, Inside n S ∧ Free k S ∧ count S n = v

theorem zero_attained (k n : Nat) : Attained k n 0 := by
  refine ⟨fun _ => False, ?_, ?_, ?_⟩
  · intro x hx
    exact False.elim hx
  · intro hk x d hd ht
    exact ht 0 (by omega)
  · induction n with
    | zero => rfl
    | succ n ih => simp [count, ih]

/-- Search the finite interval of possible sizes downward. -/
noncomputable def best (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n + 1 => if P (n+1) then n+1 else best P n

theorem best_attained {P : Nat → Prop} (hp : P 0) (n : Nat) : P (best P n) := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    rw [best]
    split
    · assumption
    · exact ih

theorem best_ge {P : Nat → Prop} {v n : Nat} (hv : P v) (hn : v ≤ n) :
    v ≤ best P n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [best]
    split
    · omega
    · rename_i hf
      have hne : v ≠ n+1 := fun he => hf (he ▸ hv)
      exact ih (by omega)

/-- Maximum cardinality of a k-AP-free subset of [0,n). -/
noncomputable def r (k n : Nat) : Nat := best (Attained k n) n

theorem maximizer (k n : Nat) : Attained k n (r k n) :=
  best_attained (zero_attained k n) n

theorem upper {k n : Nat} {S : Nat → Prop} (hf : Free k S) : count S n ≤ r k n := by
  let T := fun x => x < n ∧ S x
  have hi : Inside n T := fun _ h => h.1
  have ft : Free k T := fun hk x d hd h => hf hk x d hd (fun i e => (h i e).2)
  have h : Attained k n (count T n) := ⟨T, hi, ft, rfl⟩
  exact Nat.le_trans (count_mono (fun x hx hs => And.intro hx hs : ∀ x, x < n → S x → T x))
    (best_ge h (count_le T n))

theorem mono {k m n : Nat} (h : m ≤ n) : r k m ≤ r k n := by
  obtain ⟨S, _, hf, hv⟩ := maximizer k m
  rw [← hv]
  exact Nat.le_trans (count_interval h) (upper hf)

theorem sub (k a b : Nat) : r k (a+b) ≤ r k a + r k b := by
  obtain ⟨S, _, hf, hv⟩ := maximizer k (a+b)
  have ht : Free k (fun y => S (a+y)) := by
    intro hk x d hd h
    apply hf hk (a+x) d hd
    intro i hi
    rw [Nat.add_assoc]
    exact h i hi
  rw [← hv, count_add]
  exact Nat.add_le_add (upper hf) (upper ht)

/-- A two-block union with the second block starting at 2a−1. -/
theorem separate {k a b : Nat} {S T : Nat → Prop} (hk : 3 ≤ k)
    (hba : b ≤ a) (si : Inside a S) (ti : Inside b T) (sf : Free k S) (tf : Free k T) :
    Free k (fun y => S y ∨ (2*a-1 ≤ y ∧ T (y-(2*a-1)))) := by
  intro h2 x d hd h
  by_cases hx : 2*a-1 ≤ x
  · apply tf h2 (x-(2*a-1)) d hd
    intro i hi
    rcases h i hi with left | right
    · have := si _ left
      omega
    · have e : x-(2*a-1) + i*d = x+i*d-(2*a-1) := by omega
      rw [e]
      exact right.2
  · by_cases hs : d < a
    · apply sf h2 x d hd
      intro i hi
      induction i with
      | zero =>
        have h0 := h 0 (by omega)
        simp only [Nat.zero_mul, Nat.add_zero] at h0 ⊢
        exact h0.resolve_right (fun e => hx e.1)
      | succ i ih =>
        have ht := si _ (ih (by omega))
        rcases h (i+1) hi with left | right
        · exact left
        · have hh := right.1
          rw [Nat.succ_mul i d] at hh
          omega
    · have h1 := h 1 (by omega)
      have h2' := h 2 (by omega)
      simp only [Nat.one_mul, Nat.two_mul] at h1 h2'
      rcases h1 with left | right
      · have := si _ left
        omega
      · rcases h2' with left | last
        · have := si _ left
          omega
        · have := ti _ last.2
          omega

theorem glue {k a b n : Nat} (hk : 3 ≤ k) (hba : b ≤ a) (h : 2*a + b ≤ n+1) :
    r k a + r k b ≤ r k n := by
  obtain ⟨S, si, sf, hs⟩ := maximizer k a
  obtain ⟨T, ti, tf, ht⟩ := maximizer k b
  let z := 2*a-1
  let U := fun y => S y ∨ (z ≤ y ∧ T (y-z))
  have uf : Free k U := separate hk hba si ti sf tf
  have ha : count S a ≤ count U z := by
    have hu : count S a ≤ count U a := count_mono (fun _ _ hy => Or.inl hy)
    exact Nat.le_trans hu (count_interval (by unfold z; omega))
  have hb : count T b ≤ count (fun y => U (z+y)) b := by
    apply count_mono
    intro y _ hy
    exact Or.inr ⟨by omega, by simpa using hy⟩
  have hzn : z + b ≤ n := by unfold z; omega
  rw [← hs, ← ht]
  have hab := Nat.add_le_add ha hb
  rw [← count_add] at hab
  exact Nat.le_trans hab (Nat.le_trans (count_interval hzn) (upper uf))

#print axioms mono
#print axioms sub
#print axioms glue

end IntervalGrowth

namespace IntervalGrowth

def FullCycle (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ x d : Nat, d%p ≠ 0 → ∃ i, i < p ∧ (x+i*d)%p = p-1

/-- Primality expressed by the prime divisor property. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ a b : Nat, p ∣ a*b → p ∣ a ∨ p ∣ b

/-- Delete the last input and interchange the final value with its image. -/
private theorem onto_interval (n : Nat) (f : Nat → Nat)
    (hb : ∀ i, i < n → f i < n)
    (hi : ∀ i j, i < n → j < n → f i = f j → i = j)
    (y : Nat) (hy : y < n) : ∃ i, i < n ∧ f i = y := by
  induction n generalizing f y with
  | zero => omega
  | succ n ih =>
    by_cases hit : f n = y
    · exact ⟨n, by omega, hit⟩
    let g := fun i => if f i = n then f n else f i
    have hn := hb n (by omega)
    have hne : ∀ i, i < n → f i ≠ f n := by
      intro i h e
      have := hi i n (by omega) (by omega) e
      omega
    have gb : ∀ i, i < n → g i < n := by
      intro i h
      have := hb i (by omega)
      have := hne i h
      unfold g
      split <;> omega
    have gi : ∀ i j, i < n → j < n → g i = g j → i = j := by
      intro i j h k e
      have eni := hne i h
      have enj := hne j k
      apply hi i j (by omega) (by omega)
      unfold g at e
      split at e <;> split at e <;> omega
    by_cases last : y = n
    · obtain ⟨i, h, e⟩ := ih g gb gi (f n) (by omega)
      have := hne i h
      refine ⟨i, by omega, ?_⟩
      unfold g at e
      split at e <;> omega
    · obtain ⟨i, h, e⟩ := ih g gb gi y (by omega)
      refine ⟨i, by omega, ?_⟩
      unfold g at e
      split at e <;> omega

private theorem no_repeat {p : Nat} (hp : IsPrime p) (x d : Nat) (hd : d%p ≠ 0)
    {i j : Nat} (hij : i ≤ j) (hj : j < p)
    (e : (x+i*d)%p = (x+j*d)%p) : i = j := by
  have pos : 0 < p := by omega
  have he : x+j*d = x+i*d+(j-i)*d := by
    rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le hij]
  rw [he, Nat.add_mod (x+i*d)] at e
  have hb := Nat.mod_lt (x+i*d) pos
  have hc := Nat.mod_lt ((j-i)*d) pos
  have hz : ((j-i)*d)%p = 0 := by
    by_cases h : (x+i*d)%p + ((j-i)*d)%p < p
    · rw [Nat.mod_eq_of_lt h] at e
      omega
    · have hge : p ≤ (x+i*d)%p + ((j-i)*d)%p := by omega
      have hlt : (x+i*d)%p + ((j-i)*d)%p - p < p := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt] at e
      omega
  rcases hp.2 (j-i) d (Nat.dvd_of_mod_eq_zero hz) with l | r
  · have hm := Nat.mod_eq_zero_of_dvd l
    rw [Nat.mod_eq_of_lt (show j-i < p by omega)] at hm
    omega
  · exact False.elim (hd (Nat.mod_eq_zero_of_dvd r))

theorem fullCycle {p : Nat} (hp : IsPrime p) : FullCycle p := by
  refine ⟨hp.1, ?_⟩
  intro x d hd
  have pos : 0 < p := Nat.lt_of_lt_of_le (by decide : 0 < 2) hp.1
  apply onto_interval p (fun i => (x+i*d)%p) (fun _ _ => Nat.mod_lt _ pos) _ _ (by omega)
  intro i j hi hj e
  rcases Nat.le_total i j with h | h
  · exact no_repeat hp x d hd h hj e
  · exact (no_repeat hp x d hd h hi e.symm).symm

#print axioms fullCycle

end IntervalGrowth

namespace IntervalGrowth

private def primeBlocks (A : Nat → Prop) (p x : Nat) : Prop :=
  A (x/p) ∧ x%p < p-1

private theorem filled {A : Nat → Prop} {t : Nat}
    (h : ∀ i, i < t → A i) : count A t = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [count, ih (fun i hi => h i (by omega)), ite_eq_left (h t (by omega))]

private theorem primeBlocks_count (A : Nat → Prop) {p : Nat} (hp : 2 ≤ p) (n : Nat) :
    (p-1)*count A n ≤ count (primeBlocks A p) (p*n) := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [Nat.mul_succ p n, count_add (primeBlocks A p), count, Nat.mul_add]
    apply Nat.add_le_add ih
    by_cases ha : A n
    · rw [ite_eq_left ha, Nat.mul_one]
      apply Nat.le_trans _ (count_interval (show p-1 ≤ p by omega))
      apply Nat.le_of_eq
      symm
      apply filled
      intro i hi
      have hit : i < p := by omega
      change primeBlocks A p (p*n + i)
      unfold primeBlocks
      rw [Nat.add_comm (p*n), Nat.add_mul_div_left _ _ (by omega : 0 < p),
          Nat.div_eq_of_lt hit, Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hit]
      exact ⟨ha, hi⟩
    · simp [ha]

private theorem primeBlocks_free {p k : Nat} {A : Nat → Prop}
    (hp : FullCycle p) (hk : p ≤ k) (ha : Free k A) : Free k (primeBlocks A p) := by
  intro hk2 x d hd h
  have hpos : 0 < p := Nat.lt_of_lt_of_le (by decide : 0 < 2) hp.1
  by_cases e : d%p = 0
  · obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero e
    have hu' : 0 < u := by
      apply Classical.byContradiction
      intro hnon
      rw [show u = 0 by omega, Nat.mul_zero] at hu
      omega
    apply ha hk2 (x/p) u hu'
    intro i hi
    have ht := (h i hi).1
    rw [hu, Nat.mul_left_comm i p, Nat.add_mul_div_left _ _ hpos] at ht
    exact ht
  · obtain ⟨i, hi, he⟩ := hp.2 x d e
    have hlt := (h i (Nat.lt_of_lt_of_le hi hk)).2
    omega

/-- Lift an extremizer to all residues except the last in each selected block.
    Steps divisible by the modulus project to forbidden progressions in A. -/
theorem primeLift {p k : Nat} (hp : FullCycle p) (hk : p ≤ k) (n : Nat) :
    (p-1)*r k n ≤ r k (p*n) := by
  obtain ⟨A, _, ha, he⟩ := maximizer k n
  rw [← he]
  exact Nat.le_trans (primeBlocks_count A hp.1 n) (upper (primeBlocks_free hp hk ha))

#print axioms primeLift

end IntervalGrowth

namespace IntervalGrowth

/-- The loss in replacing every factor p by p−1 is at most one
    full face per factor. -/
theorem bernoulli {p : Nat} (hp : 1 ≤ p) (s : Nat) :
    p^(s+1) ≤ (p-1)^(s+1) + (s+1)*p^s := by
  induction s with
  | zero => simp; omega
  | succ s ih =>
    calc
      p^(s+1+1) = p^(s+1)*(p-1) + p^(s+1) := by
        rw [← Nat.mul_succ, show (p-1).succ = p by omega, Nat.pow_succ p (s+1)]
      _ ≤ ((p-1)^(s+1) + (s+1)*p^s)*(p-1) + p^(s+1) :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ ih) _
      _ = (p-1)^(s+1+1) + (s+1)*p^s*(p-1) + p^(s+1) := by
        rw [Nat.add_mul, Nat.pow_succ (p-1) (s+1)]
      _ ≤ (p-1)^(s+1+1) + (s+1)*p^s*p + p^(s+1) :=
        Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _) _
      _ = (p-1)^(s+1+1) + (s+1+1)*p^(s+1) := by
        rw [Nat.mul_assoc (s+1), ← Nat.pow_succ p s, Nat.add_assoc, Nat.succ_mul (s+1)]

/-- Clear the power in a comparison of two interval masses.
    Monotonicity absorbs the error from Bernoulli's inequality. -/
theorem simplifyMass {p s n a m r : Nat} (hp : 2 ≤ p) (ha : a ≤ r)
    (hb : (p-1)^(s+1)*(n*a) ≤ (p^(s+1)*m + p^s*n)*r) :
    p*(n*a) ≤ p*(m*r)+(s+2)*(n*r) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (show 0 < p by omega) (n := s))
  calc
    p^s * (p*(n*a)) = p^(s+1)*(n*a) := by rw [Nat.pow_succ, Nat.mul_assoc]
    _ ≤ ((p-1)^(s+1) + (s+1)*p^s)*(n*a) :=
      Nat.mul_le_mul_right _ (bernoulli (by omega) s)
    _ = (p-1)^(s+1)*(n*a) + (s+1)*p^s*(n*a) := Nat.add_mul _ _ _
    _ ≤ (p^(s+1)*m + p^s*n)*r + (s+1)*p^s*(n*r) :=
      Nat.add_le_add hb (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ha))
    _ = p^s * (p*(m*r)+(s+2)*(n*r)) := by
      rw [Nat.add_mul, Nat.pow_succ p s, Nat.succ_mul (s+1), Nat.mul_add, Nat.mul_add]
      ac_rfl

#print axioms bernoulli
#print axioms simplifyMass

end IntervalGrowth

namespace IntervalGrowth

/-- The positive excesses add up to the discrepancy of a single sublist.
    Normalizing by n*r gives total variation when both totals are positive. -/
theorem totalVariation {α : Type} (len mass : α → Nat) (cells : List α)
    (p s n r : Nat) (_hn : (cells.map len).sum = n) (_hr : (cells.map mass).sum = r)
    (h : ∀ sub : List α, sub.Sublist cells →
      p*(n*(sub.map mass).sum) ≤ p*((sub.map len).sum*r) + (s+2)*(n*r)) :
    p*(cells.map (fun x => (n * mass x - len x * r))).sum ≤ (s+2)*(n*r) := by
  -- The selection works for arbitrary reference totals.
  let excess := fun x => n * mass x - len x * r
  have select : ∀ xs : List α, ∃ ys : List α, ys.Sublist xs ∧
      (xs.map excess).sum + (ys.map len).sum*r = n*(ys.map mass).sum := by
    intro xs
    induction xs with
    | nil => exact ⟨[], List.Sublist.slnil, by simp⟩
    | cons x xs ih =>
      obtain ⟨ys, hsub, he⟩ := ih
      by_cases pos : len x * r < n * mass x
      · refine ⟨x :: ys, List.Sublist.cons_cons x hsub, ?_⟩
        simp only [List.map_cons, List.sum_cons, Nat.add_mul, Nat.mul_add]
        change (n * mass x - len x * r + (xs.map excess).sum) + _ = _
        omega
      · refine ⟨ys, List.Sublist.cons x hsub, ?_⟩
        have hz : excess x = 0 := Nat.sub_eq_zero_of_le (by omega)
        simpa only [List.map_cons, List.sum_cons, hz, Nat.zero_add] using he
  obtain ⟨ys, hsub, he⟩ := select cells
  have hb := h ys hsub
  rw [← he, Nat.mul_add] at hb
  exact Nat.le_of_add_le_add_right (by rwa [Nat.add_comm ((s+2)*(n*r))])

#print axioms totalVariation

end IntervalGrowth

namespace IntervalGrowth

theorem amplification {p k : Nat} (hp : IsPrime p) (hk : p ≤ k) (s n : Nat) :
    (p-1)^s * r k n ≤ r k (p^s*n) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_comm ((p-1)^s),
        Nat.mul_comm (p^s), Nat.mul_assoc, Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ ih) (primeLift (fullCycle hp) hk _)

private theorem cuts (k n j : Nat) : r k (j*n) ≤ j*r k n := by
  induction j with
  | zero => simp [show r k 0 = 0 by rfl]
  | succ j ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact Nat.le_trans (sub k (j*n) n) (Nat.add_le_add_right ih _)

/-- Density comparison at any two scales with an explicit roundoff term. -/
theorem densityControl {p k n : Nat} (hp : IsPrime p) (hk : p ≤ k) (hn : 0 < n)
    (s m : Nat) :
    (p-1)^s * (n*r k m) ≤ (p^s*m + (n-1))*r k n := by
  let j := (p^s*m+n-1)/n
  have h := Nat.mod_add_div (p^s*m+n-1) n
  have hm := Nat.mod_lt (p^s*m+n-1) hn
  have hj : p^s*m ≤ j*n := by rw [Nat.mul_comm j]; unfold j; omega
  have hr : n*j ≤ p^s*m+(n-1) := by unfold j; omega
  calc
    _ = n*((p-1)^s*r k m) := by ac_rfl
    _ ≤ n*r k (p^s*m) := Nat.mul_le_mul_left _ (amplification hp hk s m)
    _ ≤ n*r k (j*n) := Nat.mul_le_mul_left _ (mono hj)
    _ ≤ n*(j*r k n) := Nat.mul_le_mul_left _ (cuts k n j)
    _ ≤ _ := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hr

/-- A progression of arbitrary length, with step strictly positive. -/
structure APCell where
  start : Nat
  step : Nat
  len : Nat
  pos : 0 < step

noncomputable def APCell.mass (A : Nat → Prop) (c : APCell) : Nat :=
  count (fun i => A (c.start + i*c.step)) c.len

theorem massCap {k : Nat} {A : Nat → Prop} (ha : Free k A) (c : APCell) :
    APCell.mass A c ≤ r k c.len := by
  apply upper
  intro h x d hd hmem
  apply ha h (c.start+x*c.step) (d*c.step) (Nat.mul_pos hd c.pos)
  intro i hi
  have h' := hmem i hi
  change A (c.start + (x+i*d)*c.step) at h'
  rw [Nat.add_mul, Nat.mul_assoc i, ← Nat.add_assoc] at h'
  exact h'

theorem cellsCap {p k n : Nat} {A : Nat → Prop} (hp : IsPrime p) (hk : p ≤ k)
    (hn : 0 < n) (ha : Free k A) (s : Nat) (cs : List APCell) :
    (p-1)^s*(n*(cs.map (APCell.mass A)).sum) ≤
      (p^s*(cs.map APCell.len).sum + cs.length*(n-1))*r k n := by
  induction cs with
  | nil => simp
  | cons x xs ih =>
    have hm := Nat.mul_le_mul_left ((p-1)^s) (Nat.mul_le_mul_left n (massCap ha x))
    have hc := Nat.le_trans hm (densityControl hp hk hn s x.len)
    have hsum := Nat.add_le_add hc ih
    rw [← Nat.add_mul] at hsum
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.succ_mul]
    rw [show p^s*x.len + p^s*(xs.map APCell.len).sum + (xs.length*(n-1)+(n-1)) =
        p^s*x.len + (n-1) + (p^s*(xs.map APCell.len).sum + xs.length*(n-1)) by ac_rfl]
    exact hsum

private theorem sublistMass {l l' : List Nat} (h : l.Sublist l') : l.sum ≤ l'.sum := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a h ih => rw [List.sum_cons]; omega
  | cons_cons a h ih => rw [List.sum_cons, List.sum_cons]; omega

/-- Any list with the correct totals suffices. A partition of the interval
    into progressions supplies both totals for every extremal set. -/
theorem variation {p k n : Nat} {A : Nat → Prop} (hp : IsPrime p) (hk : p ≤ k)
    (hn : 0 < n) (ha : Free k A) (s : Nat) (cs : List APCell)
    (hs : cs.length ≤ p^s) (hl : (cs.map APCell.len).sum = n)
    (hm : (cs.map (APCell.mass A)).sum = r k n) :
    p * (cs.map (fun c => n * APCell.mass A c - c.len * r k n)).sum ≤
      (s+2) * (n * r k n) := by
  apply totalVariation APCell.len (APCell.mass A) cs p s n (r k n) hl hm
  intro subcs hsub
  have hmass : (subcs.map (APCell.mass A)).sum ≤ r k n := by
    rw [← hm]
    exact sublistMass (hsub.map _)
  apply simplifyMass hp.1 hmass
  have hz := cellsCap hp hk hn ha (s+1) subcs
  have hlen := Nat.le_trans hsub.length_le hs
  exact Nat.le_trans hz (Nat.mul_le_mul_right _
    (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul hlen (Nat.sub_le n 1))))

/-- Density at m cannot be arbitrarily small relative to the density at n
    within a multiplicative window of size p^s. -/
theorem window {p k m n s : Nat} (hp : IsPrime p) (hk : p ≤ k)
    (hm : 0 < m) (hr : m ≤ p^s*n) :
    (p-1)^(s+1) * (m*r k n) ≤ (p^s*(p+1)) * (n*r k m) := by
  have h := densityControl hp hk hm (s+1) n
  calc
    _ ≤ (p^(s+1)*n + (m-1))*r k m := h
    _ ≤ (p^(s+1)*n + p^s*n)*r k m := by
      exact Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.le_trans (Nat.sub_le _ _) hr) _)
    _ = _ := by rw [Nat.pow_succ, Nat.mul_succ, ← Nat.add_mul, Nat.mul_assoc]

/-- If the two densities are separated by factors a and b, and the
    comparison constant is strict, the endpoints must be far apart. -/
theorem separatedScales {p k m n s a b : Nat} (hp : IsPrime p) (hk : p ≤ k)
    (hm : 0 < m) (hr : 0 < r k n)
    (hloss : a*(n*r k m) ≤ b*(m*r k n))
    (hgap : b*(p^s*(p+1)) < a*(p-1)^(s+1)) : p^s*n < m := by
  apply Classical.byContradiction
  intro h
  have hw := window hp hk hm (Nat.le_of_not_gt h)
  have contra : a*(p-1)^(s+1)*(m*r k n) ≤ b*(p^s*(p+1))*(m*r k n) := by
    calc
      _ = a*((p-1)^(s+1)*(m*r k n)) := by ac_rfl
      _ ≤ a*((p^s*(p+1))*(n*r k m)) := Nat.mul_le_mul_left _ hw
      _ = (p^s*(p+1))*(a*(n*r k m)) := by ac_rfl
      _ ≤ (p^s*(p+1))*(b*(m*r k n)) := Nat.mul_le_mul_left _ hloss
      _ = _ := by ac_rfl
  exact Nat.not_lt_of_ge contra (Nat.mul_lt_mul_of_pos_right hgap (Nat.mul_pos hm hr))

#print axioms densityControl
#print axioms window
#print axioms separatedScales
#print axioms variation

end IntervalGrowth

namespace IntervalGrowth

private theorem fullCountIff (A : Nat → Prop) (n : Nat) :
    count A n = n ↔ ∀ i, i < n → A i := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [count]
    constructor
    · intro he i hi
      have h := count_le A n
      split at he
      · rename_i hend
        by_cases e : i = n
        · exact e.symm ▸ hend
        · exact ih.mp (by omega) i (by omega)
      · omega
    · intro h
      rw [ite_eq_left (h n (by omega)), ih.mpr (fun i hi => h i (by omega))]

def prefixSet (k x : Nat) : Prop := x < k-1

theorem prefixFree {k : Nat} (hk : 3 ≤ k) : Free k (prefixSet k) := by
  intro _ x d hd hall
  have h := hall (k-1) (by omega)
  unfold prefixSet at h
  have hl := Nat.mul_le_mul_left (k-1) (show 1 ≤ d from hd)
  omega

private theorem prefixCount (k : Nat) : count (prefixSet k) (k-1) = k-1 :=
  (fullCountIff _ _).mpr (fun _ h => h)

/-- The first interval supporting a forbidden progression. -/
theorem diagonalSize {k : Nat} (hk : 3 ≤ k) : r k k = k-1 := by
  have hl := Nat.le_trans (count_interval (S := prefixSet k) (Nat.sub_le k 1))
    (upper (prefixFree hk))
  rw [prefixCount] at hl
  obtain ⟨A, _, hf, he⟩ := maximizer k k
  have hu := count_le A k
  have hn : count A k ≠ k := by
    intro eq
    apply hf (by omega) 0 1 (by decide)
    intro i hi
    simpa using (fullCountIff A k).mp eq i hi
  omega

def prefixCells (k : Nat) : List APCell :=
  [⟨0, 1, k-1, by decide⟩, ⟨k-1, 1, 1, by decide⟩]

/-- With cells [0,k-1) and {k-1}, the normalized positive excess is
    (k-1)/(k*(k-1)) = 1/k. The two cells already witness this order. -/
theorem variationWitness {k : Nat} (hk : 3 ≤ k) :
    Inside k (prefixSet k) ∧ Free k (prefixSet k) ∧
    count (prefixSet k) k = r k k ∧
    (prefixCells k).length = 2 ∧
    ((prefixCells k).map APCell.len).sum = k ∧
    ((prefixCells k).map (APCell.mass (prefixSet k))).sum = r k k ∧
    ((prefixCells k).map (fun c => k * APCell.mass (prefixSet k) c -
      c.len * r k k)).sum = k-1 := by
  have hf := prefixFree hk
  have hsize := diagonalSize hk
  have hcount := count_interval (S := prefixSet k) (Nat.sub_le k 1)
  rw [prefixCount] at hcount
  have hu := upper (n := k) hf
  refine ⟨?_, hf, by omega, rfl, ?_, ?_, ?_⟩
  · intro x h
    unfold prefixSet at h
    omega
  · simp [prefixCells]
    omega
  · simp [prefixCells, APCell.mass, hsize, count, prefixSet]
    exact (fullCountIff _ _).mpr (fun _ h => h)
  · have hfirst : count (fun x => x < k-1) (k-1) = k-1 := prefixCount k
    have heq : k*(k-1) = (k-1)*(k-1) + (k-1) := by
      rw [← Nat.succ_mul, show (k-1).succ = k by omega]
    simp [prefixCells, APCell.mass, hfirst, heq, hsize, count, prefixSet]

#print axioms diagonalSize
#print axioms variationWitness

end IntervalGrowth

/-!
The next two sections reproduce the necessary parts of Growth.lean and
Mesh.lean from the parallel ScaleGrowth study by Alexander Stephen Donahue.
Source: 0thernes/erdos-142-atlas, 559bcc42355159553513ba6ca8ac08e59f19b948,
lab/scale_growth. The sketches and auxiliary bounds after the needed
declarations have been omitted. Original repository license Apache-2.0.
-/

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

end ScaleGrowth

/-!
# Two close primes give a sharp density comparison
The finite proof for arbitrary lengths, including partial blocks.
See Growth.tex for the prime distribution input to the asymptotic consequence.
-/
namespace ScaleGrowth
set_option maxHeartbeats 3000000

theorem truncated {p k X : Nat} (hp : IsPrime p) (hk : p ≤ k)
    (gain : r k (X/p+1) ≠ r k (X/p)) :
    r k (X/p) * (p-1) + X%p ≤ r k X := by
  have pp := hp.1
  have pos : 0 < p := by omega
  have pk : 0 < k := by omega
  obtain ⟨f,h,e⟩ := achieve pk (X/p+1)
  have a := cap pk (X/p) h
  have m := mono pk (Nat.le_succ (X/p))
  change r k (X/p) ≤ r k (X/p+1) at m
  rw [count] at e
  have last : f (X/p) = true := by
    cases z : f (X/p) with
    | true => rfl
    | false => rw [z] at e; simp [Bool.toNat] at e; omega
  rw [last] at e
  have eq : count f (X/p) = r k (X/p) := by
    simp [Bool.toNat] at e
    omega
  have c := cap pk X (lift_free hk pos (prime_row hp) h)
  have z := Nat.mod_lt X pos
  have b : X/p*p + X%p = X := by rw [Nat.mul_comm,Nat.div_add_mod]
  have u := cut (liftSet p (row p) f) (X/p*p) (X%p)
  rw [b,lift_count p pos,row_count pp,eq] at u
  have tail : ∀ i, i < X%p → liftSet p (row p) f (X/p*p+i) = true := by
    intro i hi
    have hi' : i < p := by omega
    have a : (X/p*p+i)%p = i := by
      rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hi']
    have v : (X/p*p+i)/p = X/p := by
      rw [Nat.add_comm,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt hi',Nat.zero_add]
    simp [liftSet,row,a,v,last,show i < p-1 by omega]
  rw [initial _ _ tail] at u
  exact Nat.le_trans (Nat.le_of_eq u.symm) c

/-- A modulus p can be charged at the common rate q/(q-1) if q ≤ p. -/
def Paid (k X p q a : Nat) : Prop :=
  (q-1)*p*r k a ≤ q*r k X ∧
  (q-1)*(p*r k a + X) ≤ q*r k X + (q-1)*p*a

theorem exchange (a b p q L R : Nat) (ha : a+1=p) (hb : b+1=q) (h : q ≤ p)
    (bound : L*a ≤ R) : b*p*L ≤ q*R := by
  have t : b*p ≤ q*a := by
    rw [←ha,←hb,Nat.mul_succ,Nat.succ_mul]
    omega
  have v := Nat.mul_le_mul_right L t
  have w := Nat.mul_le_mul_left q bound
  grind only

theorem budget {p q k : Nat} (hp : IsPrime p) (hq : 2 ≤ q)
    (h : q ≤ p) (hk : p ≤ k) (X : Nat) : ∃ a, Paid k X p q a := by
  have t := Nat.div_add_mod X p
  have b := Nat.mod_lt X (show 0 < p by omega)
  have dc : Digits p p (p-1) := ⟨row p,prime_row hp,row_count hp.1⟩
  have c := piece hk (by omega) (by omega) dc X
  have u := exchange (p-1) (q-1) p q _ _ (by omega) (by omega) h c
  by_cases same : r k (X/p+1) = r k (X/p)
  · refine ⟨X/p+1,?_,?_⟩
    · rw [same]; exact u
    · rw [same]
      have e : X ≤ p*(X/p+1) := by rw [Nat.mul_succ]; omega
      have v := Nat.mul_le_mul_left (q-1) e
      grind only
  · refine ⟨X/p,u,?_⟩
    have gain := truncated hp hk same
    have v := Nat.mul_le_mul_left q gain
    have w := exchange (p-1) (q-1) p q (r k (X/p)) _ (by omega)
      (by omega) h (Nat.le_refl _)
    have z := Nat.mul_le_mul_right (X%p) (Nat.sub_le q 1)
    have y := congrArg (fun n => (q-1)*n) t
    grind only

theorem spare {k N T : Nat} (hk : 0 < k) (h : T ≤ N) :
    r k N + T ≤ r k T + N := by
  have v := subadd hk T (N-T)
  rw [Nat.add_sub_of_le h] at v
  obtain ⟨f,_,e⟩ := achieve hk (N-T)
  have c := count_le f (N-T)
  omega

theorem two_costs {k X N p q i j a b : Nat}
    (hk : 0 < k) (hq : 0 < q) (A : Paid k X p q a) (B : Paid k X q q b)
    (cover : p*q*N ≤ (i*q+j*p)*X) :
    (q-1)*p*r k N ≤ (i*q+j*p)*r k X := by
  have ca := blocks (q:=a) hk (Nat.le_refl (i*a))
  have cb := blocks (q:=b) hk (Nat.le_refl (j*b))
  have cs := subadd hk (i*a) (j*b)
  apply Nat.le_of_mul_le_mul_left _ hq
  by_cases h : N ≤ i*a+j*b
  · have rle : r k N ≤ i*r k a+j*r k b := by
      have m := mono hk h
      omega
    have u := Nat.mul_le_mul_left (q*(q-1)*p) rle
    have v := Nat.mul_le_mul_left (i*q) A.1
    have w := Nat.mul_le_mul_left (j*p) B.1
    grind only
  · have rle : r k N + (i*a+j*b) ≤ i*r k a+j*r k b + N := by
      have m := spare hk (N:=N) (T:=i*a+j*b) (by omega)
      omega
    have u := Nat.mul_le_mul_left (q*(q-1)*p) rle
    have v := Nat.mul_le_mul_left (i*q) A.2
    have w := Nat.mul_le_mul_left (j*p) B.2
    have z := Nat.mul_le_mul_left (q-1) cover
    grind only

theorem grid (u s d X T : Nat) (lo : s*X ≤ T) (hi : T ≤ (s+u*d)*X) :
    ∃ j, j ≤ u ∧ T ≤ (s+j*d)*X ∧ (s+j*d)*X ≤ T+d*X := by
  induction u with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero] at hi
    exact ⟨0,Nat.le_refl _,by simpa using hi,by simp; omega⟩
  | succ u ih =>
    by_cases h : T ≤ (s+u*d)*X
    · obtain ⟨j,b,a,c⟩ := ih h
      exact ⟨j,by omega,a,c⟩
    · refine ⟨u+1,Nat.le_refl _,hi,?_⟩
      rw [Nat.succ_mul,←Nat.add_assoc,Nat.add_mul (s+u*d)]
      omega

theorem mesh {p q N X : Nat} (hx : 0 < X) (hp : q ≤ p) (span : X ≤ (p-q)*N) :
    ∃ i j, p*q*N ≤ (i*q+j*p)*X ∧ (i*q+j*p)*X ≤ p*q*N + (p-q)*X := by
  let u := p*N/X
  let d := p-q
  have hd : d+q=p := Nat.sub_add_cancel hp
  have r0 : u*X ≤ p*N := Nat.div_mul_le_self _ _
  have r1 : q*N ≤ u*X := by
    have t : d*N + q*N = p*N := by rw [←Nat.add_mul,hd]
    have m : u*X + (p*N)%X = p*N := by unfold u; rw [Nat.mul_comm,Nat.div_add_mod]
    have w := Nat.mod_lt (p*N) hx
    change X ≤ d*N at span
    omega
  have lo : (u*q)*X ≤ p*q*N := by
    have h := Nat.mul_le_mul_left q r0
    grind only
  have hi : p*q*N ≤ (u*q+u*d)*X := by
    have h := Nat.mul_le_mul_left p r1
    rw [←Nat.mul_add,Nat.add_comm q d,hd]
    grind only
  obtain ⟨j,hj,c,e⟩ := grid _ _ _ _ _ lo hi
  have eq : (u-j)*q+j*p = u*q+j*d := by
    have t := congrArg (fun n => n*q) (Nat.sub_add_cancel hj)
    have v := congrArg (fun n => j*n) hd
    grind only
  exact ⟨u-j,j,eq.symm ▸ c,by rw [eq]; exact e⟩

/-- Uniform two-prime comparison. All interval lengths are integral. -/
theorem compare {k p q N X : Nat} (hp : IsPrime p) (hq : IsPrime q)
    (le : q ≤ p) (hk : p ≤ k) (hx : 0 < X) (span : X ≤ (p-q)*N) :
    (q-1)*p*X*r k N ≤ (p*q*N+(p-q)*X)*r k X := by
  obtain ⟨i,j,c,e⟩ := mesh hx le span
  obtain ⟨a,ha⟩ := budget hp hq.1 le hk X
  obtain ⟨b,hb⟩ := budget hq hq.1 (Nat.le_refl _) (Nat.le_trans le hk) X
  have pq := hq.1
  have z := two_costs (N:=N) (i:=i) (j:=j) (by omega) (by omega) ha hb c
  have v := Nat.mul_le_mul_left X z
  have t := Nat.mul_le_mul_right (r k X) e
  grind only

end ScaleGrowth

namespace IntervalGrowth

private theorem countBridge (A : Nat → Prop) (f : Nat → Bool)
    (h : ∀ x, A x ↔ f x = true) (n : Nat) :
    count A n = ScaleGrowth.count f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count, ScaleGrowth.count, ih]
    by_cases ha : A n
    · rw [ite_eq_left ha, (h n).mp ha]
      rfl
    · have hn : f n = false := by
        cases he : f n with
        | false => rfl
        | true => exact False.elim (ha ((h n).mpr he))
      rw [ite_eq_right ha, hn]
      rfl

/-- The predicate and Boolean definitions have the same extremal value. -/
theorem capBridge {k : Nat} (hk : 3 ≤ k) (n : Nat) : r k n = ScaleGrowth.r k n := by
  classical
  have pos : 0 < k := by omega
  apply Nat.le_antisymm
  · obtain ⟨A, _, ha, he⟩ := maximizer k n
    let f : Nat → Bool := fun x => decide (A x)
    have same : ∀ x, A x ↔ f x = true := by intro x; simp [f]
    have hf : ScaleGrowth.Free k f := by
      intro a d hd h
      exact ha (by omega) a d hd (fun i hi => (same _).mpr (h i hi))
    rw [← he, countBridge A f same]
    exact ScaleGrowth.cap pos n hf
  · obtain ⟨f, hf, he⟩ := ScaleGrowth.achieve pos n
    let A : Nat → Prop := fun x => f x = true
    have ha : Free k A := fun _ => hf
    rw [← he, ← countBridge A f (fun _ => Iff.rfl)]
    exact upper ha

/-- The prime divisor property implies that the only divisors are 1 and p. -/
theorem primeBridge {p : Nat} (hp : IsPrime p) : ScaleGrowth.IsPrime p := by
  refine ⟨hp.1, ?_⟩
  intro u hu
  have pos : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  obtain ⟨v, he⟩ := hu
  rcases hp.2 u v (by rw [← he]; exact Nat.dvd_refl p) with h | h
  · exact Or.inr (Nat.dvd_antisymm ⟨v, he⟩ h)
  · have hv : v = p := Nat.dvd_antisymm ⟨u, by rw [Nat.mul_comm]; exact he⟩ h
    rw [hv] at he
    apply Or.inl
    apply Nat.eq_of_mul_eq_mul_right pos
    rw [Nat.one_mul]
    exact he.symm

#print axioms capBridge
#print axioms primeBridge

end IntervalGrowth

namespace IntervalGrowth

private theorem squareSlack {p q : Nat} (hq : 2 ≤ q) (hl : q+2 ≤ p) :
    (q-1)*p ≤ (p-1)^2 ∧ (q-1)*p*p^2 ≤ (p-1)^2*(p*q+p) := by
  have fact : (p-1)^2 + 2*p = p*p+1 := by
    have h : ((p-1)+1)*((p-1)+1) = p*p := by rw [Nat.sub_add_cancel (by omega)]
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] at h
    rw [Nat.pow_two]
    omega
  have h1 := Nat.mul_le_mul_right p (show (q-1)+2 ≤ p by omega)
  rw [Nat.add_mul] at h1
  refine ⟨by omega, ?_⟩
  have h2 : (q-1)*(p*p) ≤ (q+1)*(p-1)^2 := by
    have h3 := Nat.mul_le_mul_right (2*p) (show q+1 ≤ p by omega)
    have h4 := congrArg (fun z => (q+1)*z) fact
    have h5 : ((q-1)+2)*(p*p) = (q+1)*(p*p) := by rw [show q-1+2 = q+1 by omega]
    rw [Nat.add_mul] at h5
    rw [Nat.mul_left_comm p 2] at h3
    simp only [Nat.mul_add, Nat.mul_one] at h4
    omega
  calc
    _ = ((q-1)*(p*p))*p := by rw [Nat.pow_two]; ac_rfl
    _ ≤ ((q+1)*(p-1)^2)*p := Nat.mul_le_mul_right _ h2
    _ = _ := by rw [← Nat.mul_succ]; ac_rfl

/-- Two-prime comparison for arbitrary relative interval lengths.
    The square lift covers the short cells outside the mesh range. -/
theorem pairControl {p q k m n : Nat} (hp : IsPrime p) (hq : IsPrime q)
    (hl : q+2 ≤ p) (hk : p ≤ k) (hg : p ≤ (p-q)*(p-q)) (hn : 0 < n) :
    (q-1)*p*(n*r k m) ≤ (p*q*m+(p-q+1)*n)*r k n := by
  have hq2 := hq.1
  by_cases span : n ≤ (p-q)*m
  · have hc := ScaleGrowth.compare (primeBridge hp) (primeBridge hq) (by omega) hk hn span
    rw [capBridge (by omega) m, capBridge (by omega) n, ← Nat.mul_assoc]
    exact Nat.le_trans hc (Nat.mul_le_mul_right _
      (Nat.add_le_add_left (Nat.mul_le_mul_right n (by omega)) _))
  obtain ⟨ha,hb⟩ := squareSlack hq2 hl
  have hm : p*m ≤ (p-q)*n := by
    calc
      _ ≤ (p-q)*(p-q)*m := Nat.mul_le_mul_right m hg
      _ = (p-q)*((p-q)*m) := by rw [Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have bound : (q-1)*p*(p^2*m+(n-1)) ≤ (p-1)^2*(p*q*m+(p-q+1)*n) := by
    calc
      _ = (q-1)*p*p^2*m + (q-1)*p*(n-1) := by
        rw [Nat.mul_add, Nat.mul_assoc ((q-1)*p) (p^2)]
      _ ≤ (p-1)^2*(p*q+p)*m + (p-1)^2*n :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hb) (Nat.mul_le_mul ha (Nat.sub_le _ _))
      _ = (p-1)^2*(p*q*m + (p*m+n)) := by
        rw [Nat.mul_assoc ((p-1)^2), Nat.add_mul, ← Nat.mul_add, Nat.add_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_left (by rw [Nat.succ_mul]; omega) _)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (show 0 < p-1 by omega) (n := 2))
  calc
    _ = (q-1)*p*((p-1)^2*(n*r k m)) := by ac_rfl
    _ ≤ (q-1)*p*((p^2*m + (n-1))*r k n) :=
      Nat.mul_le_mul_left _ (densityControl hp hk hn 2 m)
    _ = (q-1)*p*(p^2*m+(n-1))*r k n := by ac_rfl
    _ ≤ (p-1)^2*(p*q*m+(p-q+1)*n)*r k n := Nat.mul_le_mul_right _ bound
    _ = _ := by ac_rfl



end IntervalGrowth

namespace IntervalGrowth

/-- Sum the two-prime bound cell by cell. The mass total is not needed for
    the positive excess inequality itself. -/
theorem sharpVariation {p q k n : Nat} {A : Nat → Prop}
    (hp : IsPrime p) (hq : IsPrime q) (hl : q+2 ≤ p) (hk : p ≤ k)
    (hg : p ≤ (p-q)*(p-q)) (hn : 0 < n) (ha : Free k A)
    (cs : List APCell) (ht : (cs.map APCell.len).sum = n) :
    (q-1)*p * (cs.map (fun c => n*APCell.mass A c - c.len*r k n)).sum ≤
      (p + cs.length*(p-q+1))*(n*r k n) := by
  let excess := fun c : APCell => n*APCell.mass A c - c.len*r k n
  have step : ∀ c, (q-1)*p*excess c ≤ (p*c.len + (p-q+1)*n)*r k n := by
    intro c
    have he := Nat.le_trans
      (Nat.mul_le_mul_left ((q-1)*p) (Nat.mul_le_mul_left n (massCap ha c)))
      (pairControl hp hq hl hk hg hn)
    unfold excess
    rw [Nat.mul_sub]
    apply Nat.sub_le_of_le_add
    have hpos := hq.1
    calc
      _ ≤ (p*q*c.len + (p-q+1)*n)*r k n := he
      _ = _ := by
        rw [Nat.mul_comm p q,
          show q*p = p+(q-1)*p by
            rw [Nat.add_comm, ← Nat.succ_mul, show (q-1).succ = q by omega]]
        simp only [Nat.add_mul]
        ac_rfl
  have acc : ∀ xs : List APCell, (q-1)*p*(xs.map excess).sum ≤
      (p*(xs.map APCell.len).sum + xs.length*((p-q+1)*n))*r k n := by
    intro xs
    induction xs with
    | nil => simp
    | cons c xs ih =>
      have ht' := Nat.add_le_add (step c) ih
      rw [← Nat.add_mul, ← Nat.mul_add] at ht'
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [Nat.succ_mul xs.length]
      rw [Nat.mul_add p c.len]
      exact Nat.le_trans ht' (Nat.le_of_eq (by ac_rfl))
  have final := acc cs
  rw [ht, ← Nat.mul_assoc cs.length, ← Nat.add_mul, Nat.mul_assoc (p + cs.length*(p-q+1))] at final
  exact final


#print axioms sharpVariation

end IntervalGrowth

#print axioms IntervalGrowth.pairControl

namespace IntervalGrowth

/-- Additive combinations of reciprocal primes, in units of 1/P. -/
inductive Coin (k q P : Nat) : Nat → Prop where
  | zero : Coin k q P 0
  | unit {p a : Nat} : IsPrime p → q ≤ p → p ≤ k → p*a = P → Coin k q P a
  | add {a b : Nat} : Coin k q P a → Coin k q P b → Coin k q P (a+b)

/-- At and above the reserve A, approximate any target from below with error B. -/
def Grid (k q P A B : Nat) : Prop :=
  ∀ n T : Nat, 0 < n → A*n ≤ T → ∃ L, Coin k q P L ∧ L*n ≤ T ∧ T ≤ L*n + B*n

theorem Coin.copies {k q P a : Nat} (ha : Coin k q P a) (j : Nat) : Coin k q P (j*a) := by
  induction j with
  | zero => rw [Nat.zero_mul]; exact Coin.zero
  | succ j ih => rw [Nat.succ_mul]; exact Coin.add ih ha

theorem gridStart {k q P a : Nat} (ha : Coin k q P a) (hpos : 0 < a) :
    Grid k q P 0 a := by
  intro n T hn _
  have h := Nat.div_add_mod T (a*n)
  have hm := Nat.mod_lt T (Nat.mul_pos hpos hn)
  refine ⟨T/(a*n)*a, ha.copies _, ?_, ?_⟩
  · rw [Nat.mul_assoc]
    exact Nat.div_mul_le_self _ _
  · rw [Nat.mul_assoc, Nat.mul_comm (T/(a*n))]
    omega

theorem gridStep {k q P A B a E J : Nat} (grid : Grid k q P A B)
    (ha : Coin k q P a) (hb : Coin k q P (a+E)) (he : 0 < E) (budget : B ≤ J*E) :
    Grid k q P (A+J*a) E := by
  intro n T hn ht
  rw [Nat.add_mul] at ht
  obtain ⟨L, hL, lo, hi⟩ := grid n (T-J*a*n) hn (by omega)
  let r := T-J*a*n-L*n
  let j := r/(E*n)
  have hstep := Nat.mul_pos he hn
  have hbudget := Nat.mul_le_mul_right n budget
  rw [Nat.mul_assoc J E n] at hbudget
  have hleft : j*(E*n) ≤ r := Nat.div_mul_le_self _ _
  have hj : j ≤ J := by
    apply Nat.le_of_mul_le_mul_right _ hstep
    unfold r at *
    omega
  have hright : r ≤ j*(E*n) + E*n := by
    have hrem := Nat.mod_lt r hstep
    have h := Nat.div_add_mod r (E*n)
    rw [Nat.mul_comm (E*n)] at h
    unfold j
    omega
  have hc := Coin.add (Coin.add hL (ha.copies (J-j))) (hb.copies j)
  have eq : (L+(J-j)*a+j*(a+E))*n = L*n + J*a*n + j*(E*n) := by
    rw [Nat.mul_add j a E, ← Nat.add_assoc, Nat.add_assoc L, ← Nat.add_mul (J-j) j,
      Nat.sub_add_cancel hj, Nat.add_mul, Nat.add_mul, Nat.mul_assoc j]
  refine ⟨_, hc, ?_, ?_⟩ <;> rw [eq] <;> unfold r at hleft hright <;> omega

#print axioms gridStart
#print axioms gridStep

end IntervalGrowth

namespace IntervalGrowth

/-- A list of prime reciprocals pays for some integer interval. Both estimates
    are needed because the lifted blocks can end inside a partial block. -/
private theorem coinBudget {k q P L : Nat} (hk : 3 ≤ k) (hq : 2 ≤ q)
    (coin : Coin k q P L) (n : Nat) :
    ∃ a, (q-1)*P*r k a ≤ q*L*r k n ∧
      (q-1)*(P*r k a + L*n) ≤ q*L*r k n + (q-1)*P*a := by
  induction coin with
  | zero =>
    refine ⟨0, ?_⟩
    simp [show r k 0 = 0 by rfl]
  | @unit p u hp hqp hpk he =>
    obtain ⟨a,h₁,h₂⟩ := ScaleGrowth.budget (primeBridge hp) hq hqp hpk n
    rw [← capBridge hk a, ← capBridge hk n] at h₁ h₂
    have c₁ := Nat.mul_le_mul_left u h₁
    have c₂ := Nat.mul_le_mul_left u h₂
    subst P
    refine ⟨a, ?_, ?_⟩
    · grind only
    · grind only
  | @add x y _ _ hx hy =>
    obtain ⟨a,ha₁,ha₂⟩ := hx
    obtain ⟨b,hb₁,hb₂⟩ := hy
    have hc := Nat.mul_le_mul_left ((q-1)*P) (sub k a b)
    refine ⟨a+b, ?_, ?_⟩
    · grind only
    · grind only

/-- Any sum L/P of allowed reciprocal primes covering m/n yields this
    comparison, irrespective of the number of summands. -/
theorem coinCost {k q P n L m : Nat} (hk : 3 ≤ k) (hq : 2 ≤ q) (_hn : 0 < n)
    (coin : Coin k q P L) (hcover : P*m ≤ L*n) :
    (q-1)*P*(n*r k m) ≤ q*(L*n)*r k n := by
  obtain ⟨a,ha,hb⟩ := coinBudget hk hq coin n
  suffices h : (q-1)*P*r k m ≤ q*L*r k n by
    have mul := Nat.mul_le_mul_left n h
    exact (by simpa only [Nat.mul_left_comm n ((q-1)*P),
      ← Nat.mul_assoc n (q*L), Nat.mul_comm n (q*L), Nat.mul_assoc q L n] using mul)
  by_cases h : m ≤ a
  · exact Nat.le_trans (Nat.mul_le_mul_left _ (mono h)) ha
  · have hsp := ScaleGrowth.spare (k := k) (by omega) (show a ≤ m by omega)
    rw [← capBridge hk m, ← capBridge hk a] at hsp
    have hc := Nat.mul_le_mul_left ((q-1)*P) hsp
    have hd := Nat.mul_le_mul_left (q-1) hcover
    grind only

#print axioms coinCost

end IntervalGrowth

namespace IntervalGrowth

/-- All cell lengths, with reserve and mesh errors separated. -/
theorem meshControl {k q P A E F n : Nat}
    (hk : 3 ≤ k) (hq : IsPrime q) (hle : q ≤ k)
    (grid : Grid k q P A E) (wide : q*E ≤ F) (short : q*A+P ≤ (q-1)*F)
    (hn : 0 < n) (m : Nat) :
    (q-1)*P*(n*r k m) ≤ (q*P*m + F*n)*r k n := by
  have hq2 := hq.1
  by_cases span : A*n ≤ P*m
  · obtain ⟨L,hL,h1,h2⟩ := grid n (P*m+E*n) hn (by omega)
    have hc := coinCost hk hq2 hn hL (show P*m ≤ L*n by omega)
    apply Nat.le_trans hc
    apply Nat.mul_le_mul_right
    calc
      _ ≤ q*(P*m+E*n) := Nat.mul_le_mul_left _ h1
      _ = q*P*m+q*E*n := by rw [Nat.mul_add, Nat.mul_assoc q P, Nat.mul_assoc q E]
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ wide) _
  have hdelta : P*(q^2*m+(n-1)) ≤ (q-1)*(q*P*m + F*n) := by
    have hu := Nat.mul_le_mul_right n short
    have hv := Nat.mul_le_mul_left q (show P*m ≤ A*n by omega)
    have hi : q*(P*m)+P*(n-1) ≤ (q-1)*F*n := by
      rw [Nat.add_mul, Nat.mul_assoc q A] at hu
      exact Nat.le_trans (Nat.add_le_add hv (Nat.mul_le_mul_left P (Nat.sub_le n 1))) hu
    calc
      _ = (q-1)*(q*P*m) + (q*(P*m)+P*(n-1)) := by
        rw [Nat.mul_add, ← Nat.add_assoc, show q*(P*m) = q*P*m by ac_rfl,
          ← Nat.succ_mul (q-1), show (q-1).succ = q by omega, Nat.pow_two]
        ac_rfl
      _ ≤ (q-1)*(q*P*m) + (q-1)*F*n := Nat.add_le_add_left hi _
      _ = _ := by rw [Nat.mul_assoc (q-1) F, ← Nat.mul_add]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < q-1 by omega)
  calc
    _ = P*((q-1)^2*(n*r k m)) := by rw [Nat.pow_two]; ac_rfl
    _ ≤ P*((q^2*m+(n-1))*r k n) := Nat.mul_le_mul_left _ (densityControl hq hle hn 2 m)
    _ = P*(q^2*m+(n-1))*r k n := by ac_rfl
    _ ≤ (q-1)*(q*P*m + F*n)*r k n := Nat.mul_le_mul_right _ hdelta
    _ = _ := by ac_rfl

theorem meshVariation {k q P A E F n : Nat} {S : Nat → Prop}
    (hk : 3 ≤ k) (hq : IsPrime q) (hle : q ≤ k)
    (grid : Grid k q P A E) (wide : q*E ≤ F) (short : q*A+P ≤ (q-1)*F)
    (hn : 0 < n) (ha : Free k S) (cs : List APCell)
    (ht : (cs.map APCell.len).sum = n) :
    (q-1)*P * (cs.map (fun c => n*APCell.mass S c - c.len*r k n)).sum ≤
      (P + cs.length*F)*(n*r k n) := by
  let excess := fun c : APCell => n*APCell.mass S c - c.len*r k n
  have step : ∀ c, (q-1)*P*excess c ≤ (P*c.len + F*n)*r k n := by
    intro c
    have he := Nat.le_trans
      (Nat.mul_le_mul_left ((q-1)*P) (Nat.mul_le_mul_left n (massCap ha c)))
      (meshControl hk hq hle grid wide short hn c.len)
    unfold excess
    rw [Nat.mul_sub]
    apply Nat.sub_le_of_le_add
    have hpos := hq.1
    calc
      _ ≤ (q*P*c.len + F*n)*r k n := he
      _ = _ := by
        rw [show q*P = P+(q-1)*P by
          rw [Nat.add_comm, ← Nat.succ_mul, show (q-1).succ = q by omega]]
        simp only [Nat.add_mul]
        ac_rfl
  have acc : ∀ xs : List APCell, (q-1)*P*(xs.map excess).sum ≤
      (P*(xs.map APCell.len).sum + xs.length*(F*n))*r k n := by
    intro xs
    induction xs with
    | nil => simp
    | cons c xs ih =>
      have ht' := Nat.add_le_add (step c) ih
      rw [← Nat.add_mul, ← Nat.mul_add] at ht'
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [Nat.succ_mul xs.length, Nat.mul_add P c.len]
      exact Nat.le_trans ht' (Nat.le_of_eq (by ac_rfl))
  have final := acc cs
  rw [ht, ← Nat.mul_assoc cs.length, ← Nat.add_mul, Nat.mul_assoc (P+cs.length*F)] at final
  exact final

#print axioms meshControl
#print axioms meshVariation

end IntervalGrowth
