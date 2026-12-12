import Std

-- Interval primitives adapted from 0thernes/erdos-142-atlas at 1e074cc,
-- lab/interval_growth/IntervalGrowth.lean (Apache-2.0).

/-!
# Extremal sizes of progression-free subsets of natural intervals

The interval of length n is [0,n). For k ≥ 2 a nonconstant progression
can be oriented in increasing order, so the step d is positive. There
are no nonconstant progressions of length zero or one. All counts below
are taken on actual predicates on Nat with a finite support bound.
-/

namespace RationalGrowth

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


/-! Rational interpolation preserves both interval inequalities. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Classical

variable {k D p q : Nat}

theorem lipschitz (k : Nat) {a b : Nat} (h : a ≤ b) :
    r k b + a ≤ r k a + b := by
  have h₁ := sub k a (b-a)
  rw [Nat.add_sub_of_le h] at h₁
  obtain ⟨S, _, _, he⟩ := maximizer k (b-a)
  have := count_le S (b-a)
  omega

/-- D times the interpolated value at p/D. -/
noncomputable def grid (k D p : Nat) : Nat :=
  D * r k (p/D) + if r k (p/D+1) = r k (p/D) then 0 else p%D

theorem exact_grid (k n : Nat) (hd : 0 < D) :
    grid k D (D*n) = D*r k n := by
  simp [grid, Nat.mul_div_cancel_left _ hd]

/-- Two integer choices certify the value from opposite directions. -/
theorem endpoints (k p : Nat) (hd : 0 < D) :
    (∃ a, D*r k a ≤ grid k D p ∧ D*r k a+p ≤ grid k D p+D*a) ∧
    (∃ a, grid k D p ≤ D*r k a ∧ grid k D p+D*a ≤ D*r k a+p ∧ D*a ≤ p+D) := by
  let t := p/D
  have rem : D*t+p%D = p := Nat.div_add_mod p D
  have lt := Nat.mod_lt p hd
  have su : D*(t+1) = D*t+D := Nat.mul_succ D t
  have step : r k t ≤ r k (t+1) := mono (by omega)
  have ls : r k (t+1) + t ≤ r k t + (t+1) := lipschitz k (by omega)
  by_cases h : r k (t+1) = r k t
  · have h₁ : grid k D p = D*r k t := by simp [grid, t] at h ⊢; simp [h]
    refine ⟨⟨t+1, ?_⟩,⟨t, ?_⟩⟩ <;> rw [h₁] <;> try rw [h]
    all_goals omega
  · have hj : r k (t+1) = r k t+1 := by omega
    have hj' : D*r k (t+1) = D*r k t+D := by rw [hj, Nat.mul_succ]
    have h₁ : grid k D p = D*r k t+p%D := by
      unfold grid
      rw [ite_eq_right h]
    exact ⟨⟨t, by omega⟩,⟨t+1, by omega⟩⟩

theorem rise (k : Nat) (hd : 0 < D) (hp : p ≤ q) :
    grid k D p ≤ grid k D q ∧ grid k D q + p ≤ grid k D p + q := by
  obtain ⟨a,ha,ea⟩ := (endpoints k p hd).1
  obtain ⟨b,hb,eb,_⟩ := (endpoints k q hd).2
  obtain ⟨u,hu,eu,_⟩ := (endpoints k p hd).2
  obtain ⟨v,hv,ev⟩ := (endpoints k q hd).1
  have linear {i j : Nat} (h : i ≤ j) :
      D*r k j + D*i ≤ D*r k i + D*j := by
    have e := Nat.mul_le_mul_left D (lipschitz k h)
    simpa only [Nat.mul_add] using e
  constructor
  · by_cases e : u ≤ v
    · have := Nat.mul_le_mul_left D (mono (k:=k) e)
      omega
    · have := linear (show v ≤ u by omega)
      omega
  · by_cases e : b ≤ a
    · have := Nat.mul_le_mul_left D (mono (k:=k) e)
      omega
    · have := linear (show a ≤ b by omega)
      omega

theorem grid_sub (k p q : Nat) (hd : 0 < D) :
    grid k D (p+q) ≤ grid k D p + grid k D q := by
  obtain ⟨a,ha,ea⟩ := (endpoints k p hd).1
  obtain ⟨b,hb,eb⟩ := (endpoints k q hd).1
  have h := Nat.mul_le_mul_left D (sub k a b)
  rw [Nat.mul_add] at h
  by_cases e : p+q ≤ D*(a+b)
  · have := (rise k hd e).1
    rw [exact_grid _ _ hd] at this
    omega
  · have := (rise k hd (show D*(a+b) ≤ p+q by omega)).2
    rw [exact_grid _ _ hd, Nat.mul_add] at this
    omega

theorem grid_glue (hk : 3 ≤ k) (hd : 0 < D) (he : q ≤ p) :
    grid k D p + grid k D q ≤ grid k D (2*p+q) := by
  obtain ⟨a,ha,ea,ua⟩ := (endpoints k p hd).2
  obtain ⟨b,hb,eb,ub⟩ := (endpoints k q hd).2
  let t := (2*max a b + min a b)-1
  have ht : r k a + r k b ≤ r k t := by
    by_cases h : b ≤ a
    · apply glue hk h
      unfold t
      omega
    · rw [Nat.add_comm]
      apply glue hk (by omega)
      unfold t
      omega
  have hc : D*t ≤ D*a+D*b+p := by
    by_cases zero : t = 0
    · simp [zero]
    have e : t+1 = a+b+max a b := by unfold t at *; omega
    have hh := congrArg (D * ·) e
    simp only [Nat.mul_add, Nat.mul_one] at hh
    rcases Nat.le_total a b with hl|hl
    · rw [Nat.max_eq_right hl] at hh
      omega
    · rw [Nat.max_eq_left hl] at hh
      omega
  have h := Nat.mul_le_mul_left D ht
  rw [Nat.mul_add] at h
  by_cases e : D*t ≤ 2*p+q
  · have := (rise k hd e).1
    rw [exact_grid _ _ hd] at this
    omega
  · have := (rise k hd (show 2*p+q ≤ D*t by omega)).2
    rw [exact_grid _ _ hd] at this
    omega

#print axioms grid_sub
#print axioms grid_glue


/-- Exact integer certificate on any system having the three stated properties. -/
theorem certificate (f : Nat → Nat)
    (pack : ∀ a b c : Nat, b ≤ a → 2*a+b = c → f a + f b ≤ f c)
    (cut : ∀ a b c : Nat, a+b = c → f c ≤ f a + f b)
    (inc : ∀ a b : Nat, a ≤ b → f a ≤ f b) :
    133 * f 180 ≤ 132 * f 300 := by
  have total :=
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 (pack 14 14 42 (by decide) (by decide)))
      (Nat.add_le_add (Nat.mul_le_mul_left 4 (pack 38 38 114 (by decide) (by decide)))
      (Nat.mul_le_mul_left 4 (pack 42 32 116 (by decide) (by decide)))))
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 (pack 47 24 118 (by decide) (by decide)))
      (Nat.mul_le_mul_left 2 (pack 102 96 300 (by decide) (by decide))))
      (Nat.add_le_add (Nat.mul_le_mul_left 30 (pack 105 90 300 (by decide) (by decide)))
      (Nat.mul_le_mul_left 2 (pack 108 84 300 (by decide) (by decide))))))
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 (pack 111 78 300 (by decide) (by decide)))
      (Nat.add_le_add (Nat.mul_le_mul_left 30 (pack 112 76 300 (by decide) (by decide)))
      (Nat.mul_le_mul_left 2 (pack 114 72 300 (by decide) (by decide)))))
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 (pack 115 70 300 (by decide) (by decide)))
      (Nat.mul_le_mul_left 30 (pack 116 68 300 (by decide) (by decide))))
      (Nat.add_le_add (Nat.mul_le_mul_left 24 (pack 118 64 300 (by decide) (by decide)))
      (Nat.mul_le_mul_left 8 (pack 119 62 300 (by decide) (by decide)))))))
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 (cut 24 38 62 (by decide)))
      (Nat.add_le_add (Nat.mul_le_mul_left 2 (cut 32 32 64 (by decide)))
      (Nat.mul_le_mul_left 8 (cut 47 119 166 (by decide)))))
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 (cut 14 166 180 (by decide)))
      (Nat.mul_le_mul_left 16 (cut 62 118 180 (by decide))))
      (Nat.add_le_add (Nat.mul_le_mul_left 26 (cut 64 116 180 (by decide)))
      (Nat.mul_le_mul_left 30 (cut 68 112 180 (by decide))))))
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 (cut 72 108 180 (by decide)))
      (Nat.mul_le_mul_left 2 (cut 78 102 180 (by decide))))
      (Nat.add_le_add (Nat.mul_le_mul_left 2 (cut 84 96 180 (by decide)))
      (Nat.mul_le_mul_left 15 (cut 90 90 180 (by decide)))))
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 (cut 70 111 181 (by decide)))
      (Nat.mul_le_mul_left 30 (cut 76 105 181 (by decide))))
      (Nat.add_le_add (Nat.mul_le_mul_left 2 (inc 114 115 (by decide)))
      (Nat.mul_le_mul_left 32 (inc 180 181 (by decide))))))))
  clear pack cut inc
  omega

/-- A strictly positive relative gain at dilation five thirds, at all scales. -/
theorem five_thirds {N X : Nat} (hk : 3 ≤ k) (hx : 5*N ≤ 3*X) :
    133*r k N ≤ 132*r k X := by
  let f := fun i => grid k 300 (i*X)
  have hd : 0 < 300 := by decide
  have pack (a b c : Nat) (h : b ≤ a) (e : 2*a+b = c) : f a + f b ≤ f c := by
    unfold f
    rw [← e, Nat.add_mul, Nat.mul_assoc]
    exact grid_glue hk hd (Nat.mul_le_mul_right X h)
  have cut (a b c : Nat) (e : a+b = c) : f c ≤ f a + f b := by
    unfold f
    rw [← e, Nat.add_mul]
    exact grid_sub k _ _ hd
  have inc (a b : Nat) (h : a ≤ b) : f a ≤ f b :=
    (rise k hd (Nat.mul_le_mul_right X h)).1
  have res := certificate f pack cut inc
  have hn := (rise k hd (show 300*N ≤ 180*X by omega)).1
  rw [exact_grid k N hd] at hn
  unfold f at res
  rw [exact_grid k X hd] at res
  omega

#print axioms certificate
#print axioms five_thirds
end RationalGrowth
