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

/-!
# A uniform growth estimate for interval maxima

A fixed nonnegative integer combination of subadditivity and separated
two-block inequalities. The half-up mesh pays for the one-place saving
in the placement of the second block, including ties at half integers.
-/

namespace IntervalGrowth

set_option maxHeartbeats 800000 in
theorem doubling {k : Nat} (hk : 3 ≤ k) (N : Nat) :
    160 * r k N ≤ 137 * r k (2*N) := by
  let m := fun i : Nat => (i*N + 27) / 54
  let f := fun i : Nat => r k (m i)
  have cut (a b : Nat) (e : a + b = 54) : f 54 ≤ f a + f b := by
    have he : a*N + b*N = 54*N := by rw [← Nat.add_mul, e]
    have hm : m 54 ≤ m a + m b := by unfold m; omega
    exact Nat.le_trans (mono hm) (sub k (m a) (m b))
  have pack (a b c : Nat) (hle : b ≤ a) (e : 2*a + b = c) :
      f a + f b ≤ f c := by
    have hmul := Nat.mul_le_mul_right N hle
    have he : 2*(a*N) + b*N = c*N := by
      rw [← Nat.mul_assoc, ← Nat.add_mul, e]
    have hab : m b ≤ m a := by unfold m; omega
    have hlen : 2 * m a + m b ≤ m c + 1 := by unfold m; omega
    exact glue hk hab hlen
  have twice : 4 * f 12 ≤ f 108 := by
    have h₁ := pack 12 12 36 (by decide) (by decide)
    have h₂ := pack 36 36 108 (by decide) (by decide)
    omega
  -- Sum the inequalities before canceling to avoid any solver search for weights.
  have total :=
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 (cut 32 22 (by decide)))
      (Nat.add_le_add (Nat.mul_le_mul_left 8 (cut 36 18 (by decide)))
      (Nat.mul_le_mul_left 8 (cut 45 9 (by decide)))))
      (Nat.add_le_add (Nat.mul_le_mul_left 8 (cut 44 10 (by decide)))
      (Nat.add_le_add (Nat.mul_le_mul_left 8 (cut 43 11 (by decide)))
      (Nat.mul_le_mul_left 8 (cut 34 20 (by decide))))))
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 (cut 42 12 (by decide)))
      (Nat.add_le_add (Nat.mul_le_mul_left 20 (cut 30 24 (by decide)))
      (Nat.mul_le_mul_left 24 (cut 41 13 (by decide)))))
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 (cut 28 26 (by decide)))
      (Nat.mul_le_mul_left 24 (cut 40 14 (by decide))))
      (Nat.add_le_add (Nat.mul_le_mul_left 8 (pack 14 11 39 (by decide) (by decide)))
      (Nat.mul_le_mul_left 8 (pack 14 9 37 (by decide) (by decide)))))))
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 (pack 14 10 38 (by decide) (by decide)))
      (Nat.add_le_add (Nat.mul_le_mul_left 8 (pack 37 34 108 (by decide) (by decide)))
      (Nat.mul_le_mul_left 8 (pack 43 22 108 (by decide) (by decide)))))
      (Nat.add_le_add (Nat.mul_le_mul_left 8 (pack 45 18 108 (by decide) (by decide)))
      (Nat.add_le_add (Nat.mul_le_mul_left 8 (pack 44 20 108 (by decide) (by decide)))
      (Nat.mul_le_mul_left 8 (pack 38 32 108 (by decide) (by decide))))))
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 (pack 42 24 108 (by decide) (by decide)))
      (Nat.add_le_add (Nat.mul_le_mul_left 20 (pack 39 30 108 (by decide) (by decide)))
      (Nat.mul_le_mul_left 24 (pack 40 28 108 (by decide) (by decide)))))
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 (pack 41 26 108 (by decide) (by decide)))
      (Nat.mul_le_mul_left 4 (pack 36 36 108 (by decide) (by decide))))
      (Nat.add_le_add (Nat.mul_le_mul_left 12 (pack 13 13 39 (by decide) (by decide)))
      (Nat.mul_le_mul_left 5 twice))))))
  have result : 160 * f 54 ≤ 137 * f 108 := by
    clear cut pack twice
    omega
  have h₁ : m 54 = N := by unfold m; omega
  have h₂ : m 108 = 2*N := by unfold m; omega
  unfold f at result
  rwa [h₁, h₂] at result

#print axioms doubling

end IntervalGrowth

namespace IntervalGrowth

private def blocks (A B : Nat → Prop) (b x : Nat) : Prop :=
  ∃ i y, A i ∧ B y ∧ x = i*(2*b) + y

private theorem block_count (A B : Nat → Prop) (a b : Nat) :
    count A a * count B b ≤ count (blocks A B b) (a*(2*b)) := by
  induction a with
  | zero => simp [count]
  | succ a ih =>
    rw [Nat.succ_mul a, count_add (blocks A B b), count, Nat.add_mul]
    apply Nat.add_le_add ih
    by_cases h : A a
    · simp only [ite_eq_left h, Nat.one_mul]
      apply Nat.le_trans _ (count_interval (show b ≤ 2*b by omega))
      apply count_mono
      intro y _ hy
      exact ⟨a, y, h, hy, rfl⟩
    · simp [h]

private theorem block_free {k b : Nat} {A B : Nat → Prop}
    (hk : 3 ≤ k) (ha : Free 3 A) (hb : Free k B) (hi : Inside b B) :
    Free k (blocks A B b) := by
  intro hk2 x d hd h
  obtain ⟨i, u, ai, bu, eu⟩ := h 0 (by omega)
  obtain ⟨j, v, aj, bv, ev⟩ := h 1 (by omega)
  obtain ⟨l, w, al, bw, ew⟩ := h 2 (by omega)
  simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at eu ev
  have hu := hi _ bu
  have hv := hi _ bv
  have hw := hi _ bw
  have stretch : ∀ {p q : Nat}, p < q → p*(2*b)+2*b ≤ q*(2*b) := by
    intro p q hp
    rw [← Nat.succ_mul p]
    exact Nat.mul_le_mul_right _ hp
  have hij : i ≤ j := by
    apply Classical.byContradiction
    intro hn
    have := stretch (show j < i by omega)
    omega
  have eq : i+l = j+j := by
    rcases Nat.lt_trichotomy (i+l) (j+j) with e | e | e
    · have he := stretch e
      rw [Nat.add_mul i l, Nat.add_mul j j] at he
      omega
    · exact e
    · have he := stretch e
      rw [Nat.add_mul i l, Nat.add_mul j j] at he
      omega
  have eij : i = j := by
    apply Classical.byContradiction
    intro hn
    apply ha (by decide) i (j-i) (by omega)
    intro t ht
    have ht' : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases ht' with rfl | rfl | rfl
    · simpa using ai
    · rw [show i + 1*(j-i) = j by omega]
      exact aj
    · rw [show i + 2*(j-i) = l by omega]
      exact al
  subst j
  have hs : d < b := by omega
  apply hb hk2 u d hd
  intro t ht
  induction t with
  | zero => simpa using bu
  | succ t ih =>
    have prev := hi _ (ih (by omega))
    obtain ⟨q, y, _, by', ey⟩ := h (t+1) ht
    rw [Nat.succ_mul t d] at ey ⊢
    have hy := hi _ by'
    have eq' : i = q := by
      rcases Nat.lt_trichotomy i q with e | e | e
      · have := stretch e
        omega
      · exact e
      · have := stretch e
        omega
    subst q
    rw [show u+(t*d+d) = y by omega]
    exact by'

theorem product {k : Nat} (hk : 3 ≤ k) (a b : Nat) :
    r 3 a * r k b ≤ r k (2 * a * b) := by
  obtain ⟨A, _, ha, ea⟩ := maximizer 3 a
  obtain ⟨B, hi, hb, eb⟩ := maximizer k b
  rw [← ea, ← eb, show 2*a*b = a*(2*b) by ac_rfl]
  exact Nat.le_trans (block_count A B a b) (upper (block_free hk ha hb hi))

#print axioms product

end IntervalGrowth

namespace IntervalGrowth
namespace Digits

def Box : Nat → Nat → Prop
  | 0, _ => True
  | n+1, x => x%128 < 64 ∧ Box n (x/128)

def E : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => x%128 * (x%128) + E n (x/128)

theorem energy {n x : Nat} (h : Box n x) : E n x ≤ n*3969 := by
  induction n generalizing x with
  | zero => simp [E]
  | succ n ih =>
    rw [Box] at h
    have h1 := ih h.2
    have h2 := Nat.mul_le_mul (show x%128 ≤ 63 by omega) (show x%128 ≤ 63 by omega)
    rw [E, Nat.succ_mul]
    omega

theorem sq {a b c : Nat} (h : a+c = 2*b) :
    2*(b*b) ≤ a*a+c*c ∧ (a*a+c*c = 2*(b*b) → a = c) := by
  have hs : ∀ x y : Nat, x ≤ y → 2*(x*y) ≤ x*x+y*y ∧
      (x*x+y*y = 2*(x*y) → x = y) := by
    intro x y hxy
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hxy
    have he : x*x+(x+d)*(x+d) = 2*(x*(x+d)) + d*d := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.two_mul, Nat.mul_comm d x]
      omega
    constructor
    · omega
    · intro ht
      have hd : d*d = 0 := by omega
      have : d = 0 := by
        by_cases ht : d = 0
        · exact ht
        · have hp := Nat.mul_pos (show 0 < d by omega) (show 0 < d by omega)
          omega
      omega
  have h1 : 2*(a*c) ≤ a*a+c*c ∧ (a*a+c*c = 2*(a*c) → a = c) := by
    by_cases ht : a ≤ c
    · exact hs a c ht
    · have hh := hs c a (by omega)
      rw [Nat.mul_comm c a, Nat.add_comm (c*c)] at hh
      exact ⟨hh.1, fun h' => (hh.2 h').symm⟩
  have hh := congrArg (fun x => x*x) h
  simp only [Nat.mul_add, Nat.add_mul, Nat.two_mul, Nat.mul_comm c a] at hh
  omega

theorem convex {n x y z : Nat} (hx : Box n x) (hy : Box n y) (hz : Box n z)
    (bx : x < 128^n) (bz : z < 128^n) (h : x+z = 2*y) :
    2*E n y ≤ E n x + E n z ∧ (E n x + E n z = 2*E n y → x = z) := by
  induction n generalizing x y z with
  | zero => simp only [Nat.pow_zero, E] at *; omega
  | succ n ih =>
    rw [Box] at hx hy hz
    rw [Nat.pow_succ] at bx bz
    have h1 := sq (a := x%128) (b := y%128) (c := z%128) (by omega)
    have h2 := ih hx.2 hy.2 hz.2 (by omega) (by omega) (by omega)
    simp only [E]
    omega

def Shell (n t x : Nat) := x < 128^n ∧ Box n x ∧ E n x = t

theorem free (n t : Nat) : Free 3 (Shell n t) := by
  intro _ x d hd h
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  simp only [Shell, Nat.zero_mul, Nat.add_zero, Nat.one_mul] at h0 h1 h2
  have hc := convex h0.2.1 h1.2.1 h2.2.1 h0.1 h2.1 (by omega)
  omega

theorem full {S : Nat → Prop} (m : Nat) (h : ∀ i, i < m → S i) : count S m = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [count, ih (fun i hi => h i (by omega)), ite_eq_left (h m (by omega))]

theorem blocks (n m : Nat) : 64 * count (Box n) m ≤ count (Box (n+1)) (128*m) := by
  induction m with
  | zero => simp [count]
  | succ m ih =>
    rw [Nat.mul_succ, count_add (Box (n+1)) (128*m) 128, count]
    by_cases h : Box n m
    · have ht : count (fun i => Box (n+1) (128*m+i)) 64 = 64 := by
        apply full
        intro i hi
        rw [Box, show (128*m+i)/128 = m by omega]
        exact ⟨by omega,h⟩
      have hh := count_interval (S := fun i => Box (n+1) (128*m+i))
        (show 64 ≤ 128 by decide)
      rw [ite_eq_left h]
      omega
    · rw [ite_eq_right h]
      omega

theorem many (n : Nat) : 64^n ≤ count (Box n) (128^n) := by
  induction n with
  | zero =>
    have h := full (S := Box 0) 1 (fun _ _ => by simp [Box])
    simpa only [Nat.pow_zero, h] using (Nat.le_refl 1)
  | succ n ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_comm _ 64, Nat.mul_comm _ 128]
    exact Nat.le_trans (Nat.mul_le_mul_left _ ih) (blocks n _)

theorem splitCount (S T U : Nat → Prop) (m : Nat) (h : ∀ i, i < m → S i → T i ∨ U i) :
    count S m ≤ count T m + count U m := by
  induction m with
  | zero => simp [count]
  | succ m ih =>
    have hh := ih (fun i hi => h i (by omega))
    have ht := h m (by omega)
    rw [count, count, count]
    split <;> split <;> split <;> first | omega | grind

def Below (n t x : Nat) := Box n x ∧ E n x < t

theorem cover (n t : Nat) :
    count (Below n t) (128^n) ≤ t * r 3 (128^n) := by
  induction t with
  | zero =>
    have hh := count_mono (S := Below n 0) (T := fun _ => False) (n := 128^n)
      (fun _ _ h => Nat.not_lt_zero _ h.2)
    have he : ∀ m, count (fun _ => False) m = 0 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => simp [count, ih]
    rw [he] at hh
    omega
  | succ t ih =>
    rw [Nat.succ_mul]
    apply Nat.le_trans _ (Nat.add_le_add ih (upper (n := 128^n) (free n t)))
    apply splitCount
    intro i hi h
    by_cases hs : E n i < t
    · exact Or.inl ⟨h.1, hs⟩
    · exact Or.inr ⟨hi, h.1, Nat.le_antisymm (Nat.le_of_lt_succ h.2) (Nat.le_of_not_lt hs)⟩

theorem estimate (n : Nat) : 64^n ≤ (n*3969+1) * r 3 (128^n) := by
  apply Nat.le_trans (many n)
  apply Nat.le_trans _ (cover n _)
  exact count_mono fun _ _ h => ⟨h, Nat.lt_succ_of_le (energy h)⟩

end Digits

theorem sphere : 2 ^ 159 ≤ r 3 (2 ^ 210) := by
  have h := Digits.estimate 30
  rw [show (128:Nat)^30 = 2^210 by decide] at h
  omega

#print axioms sphere

end IntervalGrowth

/-! Integer descent through a sequence of shorter intervals. -/
namespace IntervalGrowth

theorem emptySize (k : Nat) : r k 0 = 0 := rfl

private theorem twoBlocks {k m x z : Nat} (hk : 3 ≤ k)
    (h : 2*x+z ≤ m+1) (h' : x+2*z ≤ m+1) : r k x + r k z ≤ r k m := by
  by_cases e : z ≤ x
  · exact glue hk e h
  · rw [Nat.add_comm]
    exact glue hk (by omega) (by omega)

/-- A small increment from n to m forces a small increment on a shorter interval. -/
private theorem descend {k m n s : Nat} (hk : 3 ≤ k) (hn : n ≤ m)
    (hlo : m ≤ 2*n+1) (hs : n+s ≤ m) (j x : Nat)
    (hx : x ≤ m-n-s) (hj : x ≤ n-(m-n-s) + j*((s+2)/2)) :
    r k x ≤ r k (n-(m-n-s)) + j*(r k m-r k n) := by
  induction j generalizing x with
  | zero =>
    simp only [Nat.zero_mul, Nat.add_zero] at hj ⊢
    exact mono hj
  | succ j ih =>
    rw [Nat.succ_mul j] at hj ⊢
    by_cases h : x ≤ n-(m-n-s)
    · have := mono (k := k) h
      omega
    let y := max (n-(m-n-s)) (x-(s+2)/2)
    have hxy : y ≤ x := by unfold y; omega
    have hy := ih y (by omega) (by unfold y; omega)
    have h1 : 2*x + (n-y) ≤ m+1 := by unfold y; omega
    have h2 : x + 2*(n-y) ≤ m+1 := by unfold y; omega
    have hg := twoBlocks hk h1 h2
    have hspl := sub k y (n-y)
    have hu := mono (k := k) (show n ≤ y+(n-y) by omega)
    omega

def Q : Nat := 10^200

def cut : Nat → Nat
  | 0 => 5*Q/8
  | i+1 => (Q-1)*(Q+cut i)/(2*Q+cut i)

private theorem largeQ : 100 ≤ Q := by decide

private theorem cut_range (i : Nat) : 61*Q ≤ 100*cut i ∧ 100*cut i ≤ 63*Q := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [cut]
    have hq := largeQ
    have hd : 0 < 2*Q + cut i := by omega
    have hu := Nat.div_mul_le_self ((Q-1)*(Q+cut i)) (2*Q+cut i)
    have hl := Nat.mod_lt ((Q-1)*(Q+cut i)) hd
    have he := Nat.mod_add_div ((Q-1)*(Q+cut i)) (2*Q+cut i)
    rw [Nat.mul_comm (2*Q+cut i)] at he
    have hq' := Nat.mul_le_mul_left Q ih.1
    have hq'' := Nat.mul_le_mul_left Q ih.2
    have hs : (Q-1)*(Q+cut i) + (Q+cut i) = Q*(Q+cut i) := by
      rw [← Nat.succ_mul, show (Q-1).succ = Q by omega]
    have hbig := Nat.mul_le_mul_left Q (show 1000 ≤ Q by decide)
    rw [Nat.mul_add Q] at hs
    rw [Nat.mul_left_comm Q 61, Nat.mul_left_comm Q 100] at hq'
    rw [Nat.mul_left_comm Q 100, Nat.mul_left_comm Q 63] at hq''
    rw [Nat.mul_comm Q 1000] at hbig
    constructor
    · apply Nat.le_of_mul_le_mul_right _ hd
      rw [Nat.mul_assoc 100, Nat.mul_assoc 61, Nat.mul_add Q, Nat.mul_left_comm Q 2]
      omega
    · apply Nat.le_of_mul_le_mul_right _ hd
      rw [Nat.mul_assoc 100, Nat.mul_assoc 63, Nat.mul_add Q, Nat.mul_left_comm Q 2]
      omega

private theorem pass_cut {i m n s : Nat} (hn : Q*n ≤ cut (i+1)*m)
    (hs : Q*s ≤ m) (hu : n+s ≤ m) :
    Q*(n-(m-n-s)) ≤ cut i*(m-n-s) := by
  have hb : cut (i+1)*(2*Q+cut i) ≤ (Q-1)*(Q+cut i) := by
    rw [cut]
    exact Nat.div_mul_le_self _ _
  have ha := Nat.mul_le_mul_right m hb
  have hc := Nat.mul_le_mul_left (2*Q+cut i) hn
  have hd := Nat.mul_le_mul_left (Q+cut i) hs
  have hq := largeQ
  have he : (Q-1)*(Q+cut i) + (Q+cut i) = Q*(Q+cut i) := by
    rw [← Nat.succ_mul, show (Q-1).succ = Q by omega]

  have hg : Q*n + (Q+cut i)*(n+s) ≤ (Q+cut i)*m := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < Q by omega)
    calc
      _ = (2*Q+cut i)*(Q*n) + (Q+cut i)*(Q*s) := by
        rw [Nat.mul_add (Q+cut i), ← Nat.add_assoc, Nat.mul_add Q,
            ← Nat.add_mul Q (Q+cut i), ← Nat.add_assoc, ← Nat.two_mul,
            Nat.mul_left_comm Q (2*Q+cut i), Nat.mul_left_comm Q (Q+cut i)]
      _ ≤ (2*Q+cut i)*(cut (i+1)*m) + (Q+cut i)*m := Nat.add_le_add hc hd
      _ = cut (i+1)*(2*Q+cut i)*m + (Q+cut i)*m := by ac_rfl
      _ ≤ (Q-1)*(Q+cut i)*m + (Q+cut i)*m := Nat.add_le_add_right ha _
      _ = _ := by rw [← Nat.add_mul, he, Nat.mul_assoc]
  by_cases h : n ≤ m-n-s
  · rw [Nat.sub_eq_zero_of_le h, Nat.mul_zero]
    exact Nat.zero_le _
  have eq1 : m-n-s+(n+s) = m := by omega
  have eq2 : n-(m-n-s)+(m-n-s) = n := by omega
  have e1 := congrArg (fun z => (Q+cut i)*z) eq1
  have e2 := congrArg (fun z => Q*z) eq2
  simp only [Nat.add_mul, Nat.mul_add] at hg e1 e2
  omega

def cost : Nat → Nat
  | 0 => 2
  | i+1 => 1 + 4*Q*cost i

private theorem cost_ge (i : Nat) : 2 ≤ cost i := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [cost]
    have h := Nat.mul_le_mul (show 1 ≤ 4*Q by decide) ih
    omega

private theorem shrink {i m z x : Nat}
    (ha : 100^i * (z-2) ≤ 39^i * (x-2))
    (hb : 100*(x-2) ≤ 39*(m-2)) :
    100^(i+1) * (z-2) ≤ 39^(i+1) * (m-2) := by
  rw [Nat.pow_succ, Nat.pow_succ]
  calc
    _ = 100 * (100^i * (z-2)) := by ac_rfl
    _ ≤ 100 * (39^i * (x-2)) := Nat.mul_le_mul_left _ ha
    _ = 39^i * (100 * (x-2)) := by ac_rfl
    _ ≤ 39^i * (39 * (m-2)) := Nat.mul_le_mul_left _ hb
    _ = _ := by ac_rfl

private theorem prices {i d e a b c : Nat}
    (ha : a ≤ 2*b+d) (hb : b ≤ 2^i*c + cost i*e) (he : e ≤ 2*Q*d) :
    a ≤ 2^(i+1)*c + cost (i+1)*d := by
  have h := Nat.mul_le_mul_left (cost i) he
  have eq : (4*Q*cost i)*d = 2*(cost i*(2*Q*d)) := by
    rw [show (4:Nat) = 2*2 by decide]
    ac_rfl
  rw [cost, Nat.pow_succ, Nat.add_mul, Nat.one_mul, eq,
      show 2^i*2*c = 2*(2^i*c) by ac_rfl]
  omega

private theorem ratio63 {i m n : Nat} (h : Q*n ≤ cut i*m) : 100*n ≤ 63*m := by
  have hq := largeQ
  have ht := Nat.mul_le_mul_right m (cut_range i).2
  apply Nat.le_of_mul_le_mul_left _ (show 0 < Q by omega)
  calc
    _ = 100*(Q*n) := by ac_rfl
    _ ≤ 100*(cut i*m) := Nat.mul_le_mul_left _ h
    _ = 100*cut i*m := by ac_rfl
    _ ≤ 63*Q*m := ht
    _ = _ := by ac_rfl

private theorem iterate {k : Nat} (hk : 3 ≤ k) (i m n : Nat)
    (h : Q*n ≤ cut i*m) :
    ∃ z, (z = 0 ∨ 3 ≤ z) ∧ 100^i*(z-2) ≤ 39^i*(m-2) ∧
      r k m ≤ 2^i*r k z + cost i*(r k m-r k n) := by
  have hq := largeQ
  have hn := ratio63 h
  induction i generalizing m n
  all_goals
    by_cases hm : m ≤ 2
    · refine ⟨0, Or.inl rfl, by simp, ?_⟩
      have ht : 2*r k n ≤ r k m := by
        rw [Nat.two_mul]
        exact glue hk (Nat.le_refl _) (by omega)
      suffices hh : r k m ≤ 2*(r k m-r k n) from Nat.le_trans hh (Nat.le_trans (Nat.mul_le_mul_right _ (cost_ge _)) (Nat.le_add_left _ _))
      omega
  · exact ⟨m, Or.inr (by omega), by simp, by simp⟩
  rename_i i ih
  let p := max n (61*m/100)
  let s := m / Q
  let x := m-p-s
  have hp : 100*p ≤ 63*m := by unfold p; omega
  have hpl : 61*m < 100*p+100 := by unfold p; omega
  have hs : Q*s ≤ m := Nat.mul_div_le m Q
  have hsu : 100*s ≤ m := Nat.le_trans (Nat.mul_le_mul_right _ hq) hs
  have hs' := Nat.mod_lt m (show 0 < Q by omega)
  have hd := Nat.mod_add_div m Q
  have hh : p+s ≤ m := by omega
  have hratio : Q*p ≤ cut (i+1)*m := by
    by_cases hnp : p = n
    · rwa [hnp]
    have hpm : 100*p ≤ 61*m := by unfold p at *; omega
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 100 by decide)
    calc
      _ = Q*(100*p) := by ac_rfl
      _ ≤ Q*(61*m) := Nat.mul_le_mul_left _ hpm
      _ = 61*Q*m := by ac_rfl
      _ ≤ 100*cut (i+1)*m := Nat.mul_le_mul_right m (cut_range (i+1)).1
      _ = _ := by ac_rfl
  have hnext : Q*(p-x) ≤ cut i*x := pass_cut hratio hs hh
  obtain ⟨z, hz, hl, hb⟩ := ih x (p-x) hnext (ratio63 hnext)
  refine ⟨z, hz, shrink hl (by unfold x; omega), ?_⟩
  have ha := mono (k := k) (show n ≤ x+x by unfold x p at *; omega)
  have hu := sub k x x
  apply prices (by omega) hb
  have hbudget : m ≤ 2*Q*((s+2)/2) := by
    have hx := Nat.mul_le_mul_left Q (show s+1 ≤ 2*((s+2)/2) by omega)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm Q 2] at hx
    change m % Q + Q*s = m at hd
    omega
  have hf : r k x ≤ r k (p-x) + 2*Q*(r k m-r k p) :=
    descend hk (by omega) (by omega) hh (2*Q) x (Nat.le_refl _) (by unfold x; omega)
  have hn' := mono (k := k) (show n ≤ p by unfold p; omega)
  have hg := Nat.mul_le_mul_left (2*Q)
    (show r k m-r k p ≤ r k m-r k n by omega)
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem belowGolden : Q*Q < cut 158*cut 158 + Q*cut 158 := by decide +kernel

theorem proportional_of_amplification {k : Nat} (hk : 3 ≤ k)
    (amp : ∀ z, 2^159 * r k z ≤ r k (2^211*z))
    {m n : Nat} (h : Q*n ≤ cut 158*m) :
    r k m ≤ 2*cost 158*(r k m-r k n) := by
  obtain ⟨z, hz, hs, hr⟩ := iterate hk 158 m n h
  have hm : 2^211*z ≤ m := by
    rcases hz with hz | hz
    · simp [hz]
    have ht := Nat.mul_le_mul_left (39^158 * 2^211)
      (show z ≤ 3*(z-2) by omega)
    have hu := Nat.mul_le_mul_right (z-2)
      (show 39^158*2^211*3 ≤ 100^158 by decide)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 39^158 by decide)
    rw [← Nat.mul_assoc (39^158*2^211)] at ht
    rw [← Nat.mul_assoc]
    exact Nat.le_trans ht (Nat.le_trans hu
      (Nat.le_trans hs (Nat.mul_le_mul_left _ (Nat.sub_le _ _))))
  have ht := Nat.le_trans (amp z) (mono hm)
  rw [Nat.mul_assoc]
  rw [show (2:Nat)^159 = 2*2^158 by decide, Nat.mul_assoc] at ht
  omega

end IntervalGrowth

namespace IntervalGrowth

/-- A rational dilation strictly below the golden ratio enforces positive
    proportional growth, uniformly over all k ≥ 3 and interval lengths. -/
theorem proportional {k m n : Nat} (hk : 3 ≤ k) (h : Q*n ≤ cut 158*m) :
    r k m ≤ 2*cost 158*(r k m-r k n) := by
  apply proportional_of_amplification hk _ h
  intro z
  have hp := product hk (2^210) z
  rw [show 2 * (2:Nat)^210 = 2^211 by decide] at hp
  exact Nat.le_trans (Nat.mul_le_mul_right _ sphere) hp

#print axioms belowGolden
#print axioms proportional

end IntervalGrowth
