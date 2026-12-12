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


/-!
A five-block construction. The outer blocks have length a, the
central block has length s+1. Every progression that crosses a gap
has step greater than both diameters, and no mixed triple exists.
-/
private def inBand (z a x : Nat) : Prop := z ≤ x ∧ x < z+a

private def bands (a s x : Nat) : Prop :=
  inBand 0 a x ∨ inBand (3*a+2*s) a x ∨ inBand (5*a+3*s) (s+1) x ∨
  inBand (8*a+6*s+1) a x ∨ inBand (10*a+8*s+1) a x

set_option maxHeartbeats 3000000 in
private theorem smallStep {a s x d : Nat} (ha : 0 < a)
    (h₀ : bands a s x) (h₁ : bands a s (x+d)) (h₂ : bands a s (x+2*d)) :
    d < a ∨ d ≤ s := by
  unfold bands inBand at *
  omega

private def tile (A : Nat → Prop) (z x : Nat) := z ≤ x ∧ A (x-z)

private def five (A B : Nat → Prop) (a s x : Nat) :=
  tile A 0 x ∨ tile A (3*a+2*s) x ∨ tile B (5*a+3*s) x ∨
  tile A (8*a+6*s+1) x ∨ tile A (10*a+8*s+1) x

private theorem rangeTile {A : Nat → Prop} {a z x : Nat}
    (ha : Inside a A) (ht : tile A z x) : inBand z a x := by
  have := ha _ ht.2
  exact ⟨ht.1, by omega⟩

private theorem rangeFive {A B : Nat → Prop} {a s x : Nat}
    (ha : Inside a A) (hb : Inside (s+1) B) (ht : five A B a s x) :
    bands a s x := by
  rcases ht with h|h|h|h|h
  · exact .inl (rangeTile ha h)
  · exact .inr (.inl (rangeTile ha h))
  · exact .inr (.inr (.inl (rangeTile hb h)))
  · exact .inr (.inr (.inr (.inl (rangeTile ha h))))
  · exact .inr (.inr (.inr (.inr (rangeTile ha h))))

private theorem trapped {k x d a z : Nat} {A : Nat → Prop} (hk : 2 ≤ k)
    (hd : 0 < d) (ha : Inside a A) (hf : Free k A) (h₀ : tile A z x)
    (stay : ∀ i, i < k → inBand z a (x+i*d) → i+1 < k → tile A z (x+(i+1)*d)) :
    False := by
  have all : ∀ i, i < k → tile A z (x+i*d) := by
    intro i hi
    induction i with
    | zero => simpa using h₀
    | succ i ih =>
      exact stay i (by omega) (rangeTile ha (ih (by omega))) hi
  apply hf hk (x-z) d hd
  intro i hi
  have hx := h₀.1
  rw [show x-z+i*d = x+i*d-z by omega]
  exact (all i hi).2

set_option maxHeartbeats 1400000 in
private theorem fiveFree {A B : Nat → Prop} {k a s : Nat}
    (hk : 3 ≤ k) (ha : 0 < a)
    (ai : Inside a A) (bi : Inside (s+1) B) (af : Free k A) (bf : Free k B) :
    Free k (five A B a s) := by
  intro hk2 x d hd h
  have h₀ := h 0 (by omega)
  have h₁ := h 1 (by omega)
  simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at h₀ h₁
  have hs := smallStep ha (rangeFive ai bi h₀) (rangeFive ai bi h₁)
    (rangeFive ai bi (h 2 (by omega)))
  clear h₁
  rcases h₀ with h₀|h₀|h₀|h₀|h₀
  all_goals
    first
    | apply trapped hk2 hd ai af h₀
    | apply trapped hk2 hd bi bf h₀
    intro i hi hh hi'
    have h' := h (i+1) hi'
    rw [Nat.succ_mul i] at h' ⊢
    unfold inBand at hh
    rcases h' with g | g | g | g | g
    all_goals
      first
      | exact g
      | have gg := rangeTile ai g; unfold inBand at gg; omega
      | have gg := rangeTile bi g; unfold inBand at gg; omega

private theorem appendTile {A U : Nat → Prop} {a z n : Nat}
    (hz : z+a ≤ n) (hh : ∀ x, tile A z x → U x) :
    count U z + count A a ≤ count U n := by
  apply Nat.le_trans _ (count_interval hz)
  rw [count_add]
  apply Nat.add_le_add_left
  apply count_mono
  intro y _ hy
  exact hh _ ⟨by omega, by simpa using hy⟩

/-- Four copies of one optimizer and a fifth optimizer in the middle. -/
theorem fivePack {k a s m : Nat} (hk : 3 ≤ k) (ha : 0 < a)
    (hlen : 11*a+8*s+1 ≤ m) :
    4*r k a + r k (s+1) ≤ r k m := by
  obtain ⟨A, ai, af, hv⟩ := maximizer k a
  obtain ⟨B, bi, bf, hw⟩ := maximizer k (s+1)
  let U := five A B a s
  have h0 := appendTile (A:=A) (U:=U) (show 0+a ≤ 3*a+2*s by omega)
    (fun _ g => .inl g)
  have h1 := appendTile (A:=A) (U:=U) (show 3*a+2*s+a ≤ 5*a+3*s by omega)
    (fun _ g => .inr (.inl g))
  have h2 := appendTile (A:=B) (U:=U) (show 5*a+3*s+(s+1) ≤ 8*a+6*s+1 by omega)
    (fun _ g => .inr (.inr (.inl g)))
  have h3 := appendTile (A:=A) (U:=U) (show 8*a+6*s+1+a ≤ 10*a+8*s+1 by omega)
    (fun _ g => .inr (.inr (.inr (.inl g))))
  have h4 := appendTile (A:=A) (U:=U) (show 10*a+8*s+1+a ≤ m by omega)
    (fun _ g => .inr (.inr (.inr (.inr g))))
  have hf : count U m ≤ r k m := upper (fiveFree hk ha ai bi af bf)
  omega

#print axioms fivePack

/-! The distance covered doubles on each side of the midpoint. -/
private theorem stepBound {k m n x y : Nat} (hk : 3 ≤ k)
    (hxn : x ≤ m) (h1 : 2*x+n ≤ m+1+y) (h2 : x+2*n ≤ m+1+2*y) :
    r k x ≤ r k y + (r k m-r k n) := by
  by_cases h : y ≤ n
  · have a := twoBlocks (m:=m) (x:=x) (z:=n-y) hk (by omega) (by omega)
    have b := sub k y (n-y)
    rw [Nat.add_sub_of_le h] at b
    omega
  · have a := mono (k:=k) hxn
    have b := mono (k:=k) (show n ≤ y by omega)
    omega

private theorem climb {k m n s v : Nat} (hk : 3 ≤ k) (hn : n+s ≤ m)
    (hv : 2*n+s ≤ m+v) (i x : Nat) (hx : 2*x ≤ n+1)
    (hc : x+(s+1) ≤ v+2^i*(s+1)) :
    r k x ≤ r k v + i*(r k m-r k n) := by
  induction i generalizing x with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul, Nat.zero_mul, Nat.add_zero] at hc ⊢
    exact mono (by omega)
  | succ i ih =>
    rw [Nat.pow_succ, Nat.mul_right_comm, Nat.mul_two] at hc
    rw [Nat.succ_mul, ← Nat.add_assoc]
    have pos : 1 ≤ 2^i := Nat.one_le_pow i 2 (by decide)
    have hB := Nat.mul_le_mul_right (s+1) pos
    rw [Nat.one_mul] at hB
    let y := min x (v+2^i*(s+1)-(s+1))
    have a := ih y (by unfold y; omega) (by unfold y; omega)
    by_cases h : y=x
    · rw [h] at a
      omega
    · have b := stepBound (n:=n) (m:=m) (x:=x) (y:=y) hk (by omega)
        (by unfold y at *; omega) (by unfold y at *; omega)
      omega

private theorem midway {k m n s v j : Nat} (hk : 3 ≤ k) (hn : n+s ≤ m)
    (hv : 2*n+s ≤ m+v) (hj : m < 2^j*(s+1)) :
    r k ((n+1)/2) ≤ r k v + j*(r k m-r k n) := by
  apply climb hk hn hv j _ (by omega)
  omega

private theorem reach {k m n s v j : Nat} (hk : 3 ≤ k) (hn : n+s ≤ m)
    (hv : 2*n+s ≤ m+v) (hj : m < 2^j*(s+1)) (i x : Nat)
    (hx : x ≤ m-n-s) (hc : m < 2^i*(m+1-n-x)) :
    r k x ≤ r k v + (j+i)*(r k m-r k n) := by
  have mid := midway hk hn hv hj
  induction i generalizing x with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul] at hc
    have a := mono (k:=k) (show x ≤ (n+1)/2 by omega)
    simpa using Nat.le_trans a mid
  | succ i ih =>
    rw [← Nat.add_assoc, Nat.succ_mul, ← Nat.add_assoc]
    have hj' := Nat.mul_le_mul_right (r k m-r k n) (Nat.le_add_right j i)
    by_cases h : x ≤ (n+1)/2
    · have a := mono (k:=k) h
      omega
    let y := max ((n+1)/2) (2*x+n-(m+1))
    have hxy : y ≤ x := by unfold y; omega
    have b := stepBound (n:=n) (m:=m) (x:=x) (y:=y) hk (by omega)
        (by unfold y; omega) (by unfold y; omega)
    by_cases e : y=(n+1)/2
    · rw [e] at b
      omega
    have fac : 2*(m+1-n-x) ≤ m+1-n-y := by unfold y at *; omega
    have c := Nat.mul_le_mul_left (2^i) fac
    rw [Nat.pow_succ, Nat.mul_assoc] at hc
    have a := ih y (by omega) (Nat.lt_of_lt_of_le hc c)
    omega

private theorem many (k a Q : Nat) : r k (Q*a) ≤ Q*r k a := by
  induction Q with
  | zero => simp [emptySize]
  | succ i ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    have c := sub k (i*a) a
    omega

/-- The five-block bound with an integer slack variable, for arbitrary lengths. -/
theorem fiveBound {k m n s j : Nat} (hk : 3 ≤ k)
    (hj : m < 2^j*(s+1)) (hlen : 55*n+52*s+1 ≤ 34*m) :
    r k m ≤ 2^j*(1+2*j+8*j^2)*(r k m-r k n) := by
  let u := m-n-s
  let v := n-u
  let a := v-(u-v-s)
  let D := r k m-r k n
  have hns : n+s ≤ m := by omega
  have hv : 2*n+s ≤ m+v := by unfold v u; omega
  have c1 : r k u ≤ r k v + (j+j)*D := by
    apply reach hk hns hv hj j u (Nat.le_refl _)
    rw [show m+1-n-u=s+1 by unfold u; omega]
    exact hj
  have c2 : r k ((v+1)/2) ≤ r k a + j*(r k u-r k v) := by
    by_cases h : v=0
    · rw [h]
      exact Nat.le_trans (mono (by omega)) (Nat.le_add_right _ _)
    · have hs : v+s ≤ u := by unfold v u at *; omega
      have ha : 2*v+s ≤ u+a := by unfold a; omega
      exact midway hk hs ha (Nat.lt_of_le_of_lt (show u ≤ m by unfold u; omega) hj)
  have c3 := Nat.le_trans (mono (k:=k) (show v ≤ (v+1)/2+(v+1)/2 by omega))
    (sub k ((v+1)/2) ((v+1)/2))
  have c4 := Nat.le_trans (mono (k:=k) (show n ≤ u+v by unfold v; omega)) (sub k u v)
  have c5 : r k m ≤ 4*r k a+(1+2*j+8*j^2)*D := by
    have b := Nat.mul_le_mul_left j (show r k u-r k v ≤ (j+j)*D by omega)
    have t : r k m ≤ r k n+D := by unfold D; omega
    grind only
  have pack : 4*r k a+r k (s+1) ≤ r k m := by
    by_cases h : a=0
    · rw [h,emptySize,Nat.mul_zero,Nat.zero_add]
      exact mono (by omega)
    · apply fivePack hk (by omega)
      unfold a v u
      omega
  have t := Nat.le_trans (mono (k:=k) (Nat.le_of_lt hj)) (many k (s+1) (2^j))
  rw [Nat.mul_assoc]
  have key : r k (s+1) ≤ (1+2*j+8*j^2)*D := by omega
  exact Nat.le_trans t (Nat.mul_le_mul_left _ key)

/-- Every positive rational gap above 55/34 gives an explicit gain. -/
theorem fiveGrowth {k m n j : Nat} (hk : 3 ≤ k)
    (h : 55*2^j*n + 52*m + 1 ≤ 34*2^j*m) :
    r k m ≤ 2^j*(1+2*j+8*j^2)*(r k m-r k n) := by
  let s := m/2^j
  have p : 0 < 2^j := Nat.two_pow_pos _
  have h1 : 2^j*s ≤ m := Nat.mul_div_le _ _
  have h2 : m < 2^j*(s+1) := by
    have b := Nat.div_add_mod m (2^j)
    have t := Nat.mod_lt m p
    unfold s
    rw [Nat.mul_succ]
    omega
  apply fiveBound hk h2
  have c : 2^j*(55*n+52*s) < 2^j*(34*m) := by grind only
  exact Nat.lt_of_mul_lt_mul_left c

#print axioms fiveBound
#print axioms fiveGrowth

/-- A concrete dilation strictly below the golden ratio. -/
theorem at809 {k m n : Nat} (hk : 3 ≤ k) (hlen : 809*n ≤ 500*m) :
    r k m ≤ 11296768*(r k m-r k n) := by
  by_cases hm : m=0
  · rw [hm,emptySize]
    omega
  apply fiveGrowth (j:=13) hk
  change 450560*n + 52*m + 1 ≤ 278528*m
  omega

#print axioms at809

/-! A sharp uniform bound for every progression length at least four.
For a step of at least ceil(n/2), terms three and four would both
have to lie in the short block. Smaller steps cannot cross the gap. -/
private theorem fourFree {k n b z : Nat} {S T : Nat → Prop} (hk : 4 ≤ k)
    (hn : n ≤ 2*b) (hz : n+b ≤ z+1) (hzn : n ≤ z)
    (si : Inside n S) (ti : Inside b T) (sf : Free k S) (tf : Free k T) :
    Free k (fun y => S y ∨ tile T z y) := by
  intro h2 x d hd h
  by_cases e : z ≤ x
  · apply tf h2 (x-z) d hd
    intro i hi
    have hy := h i hi
    rcases hy with a|a
    · have := si _ a
      omega
    · rw [show x-z+i*d=x+i*d-z by omega]
      exact a.2
  by_cases small : d < b
  · apply sf h2 x d hd
    intro i hi
    induction i with
    | zero =>
      have a := h 0 hi
      simp only [Nat.zero_mul, Nat.add_zero] at a ⊢
      exact a.resolve_right (fun c => e c.1)
    | succ i ih =>
      have hi' := si _ (ih (by omega))
      rcases h (i+1) hi with a|a
      · exact a
      · have a' := a.1
        rw [Nat.succ_mul] at a'
        omega
  · rcases h 2 (by omega) with a|a
    · have := si _ a
      omega
    · have h₀ := a.1
      rcases h 3 (by omega) with c|c
      · have := si _ c
        omega
      · have := ti _ c.2
        omega

theorem halfBlock {k : Nat} (hk : 4 ≤ k) (n : Nat) :
    r k n + r k ((n+1)/2) ≤ r k (2*n) := by
  let b := (n+1)/2
  let z := 2*n-b
  have zb : z+b=2*n := by unfold z b; omega
  obtain ⟨S, si, sf, hS⟩ := maximizer k n
  obtain ⟨T, ti, tf, hT⟩ := maximizer k b
  let U := fun y => S y ∨ tile T z y
  have hf : Free k U := fourFree hk (by unfold b; omega) (by unfold z b; omega)
    (by unfold z b; omega) si ti sf tf
  have h₁ : count S n ≤ count U z :=
    Nat.le_trans (count_mono (fun _ _ h => Or.inl h : ∀ x, x < n → S x → U x))
      (count_interval (by unfold z b; omega))
  have h₂ := appendTile (A:=T) (U:=U) (Nat.le_of_eq zb) (fun _ h => .inr h)
  change r k n+r k b ≤ _
  rw [← hS, ← hT]
  exact Nat.le_trans (Nat.add_le_add_right h₁ _) (Nat.le_trans h₂ (upper hf))

/-- The factor 3/2 holds at every length, including odd intervals. -/
theorem doubleFour {k : Nat} (hk : 4 ≤ k) (n : Nat) :
    3*r k n ≤ 2*r k (2*n) := by
  have h := halfBlock hk n
  have t := Nat.le_trans (mono (k:=k) (show n ≤ (n+1)/2+(n+1)/2 by omega))
    (sub k ((n+1)/2) ((n+1)/2))
  omega

/-- The pair (k,n) = (4,2) attains the factor 3/2. -/
theorem sharpFour : r 4 2 = 2 ∧ r 4 4 = 3 := by
  have full : Free 4 (fun x => x < 2) := by
    intro _ x d hd h
    have := h 3 (by decide)
    omega
  have lo := upper (n:=2) full
  simp [count] at lo
  obtain ⟨S, _, hf, he⟩ := maximizer 4 4
  have no : ¬ (S 0 ∧ S 1 ∧ S 2 ∧ S 3) := by
    rintro ⟨a,b,c,d⟩
    apply hf (by decide) 0 1 (by decide)
    intro i hi
    have cases4 : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases cases4 with rfl|rfl|rfl|rfl
    · exact a
    · exact b
    · exact c
    · exact d
  have hi : count S 4 ≤ 3 := by
    by_cases a : S 0 <;> by_cases b : S 1 <;> by_cases c : S 2 <;> by_cases d : S 3 <;>
      simp [count,a,b,c,d] at no ⊢
  have t := doubleFour (k:=4) (by decide) 2
  change 3*r 4 2 ≤ 2*r 4 4 at t
  omega

#print axioms halfBlock
#print axioms doubleFour
#print axioms sharpFour
end IntervalGrowth
