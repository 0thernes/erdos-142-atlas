import Std

/-!
  A single triangular optimization test for vanishing doubling loss.
  All positions are zero-based. All limits use integer reciprocal tolerances.
  Lean 4.35.0, no Mathlib. See the companion paper for real-variable notation.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Triangle

abbrev Seq := Nat → Bool

def Good (k : Nat) (A : Seq) : Prop :=
  ∀ x d : Nat, 0 < d → ¬ ∀ j : Nat, j < k → A (x + j*d) = true

def bit (b : Bool) : Nat := if b then 1 else 0

def count (A : Seq) : Nat → Nat
  | 0 => 0
  | n+1 => count A n + bit (A n)

/-- The sum over occupied positions x < n of 2*(n−x)−1.
    Extending the interval increases every existing weight by two. -/
def wt (A : Seq) : Nat → Nat
  | 0 => 0
  | n+1 => wt A n + 2 * count A n + bit (A n)

def rev (A : Seq) (n x : Nat) : Bool := if x<n then A (n-1-x) else false

def shift (A : Seq) (t x : Nat) : Bool := A (t+x)

theorem goodShift {k : Nat} {A : Seq} (h : Good k A) (t : Nat) : Good k (shift A t) := by
  intro x d hd hall
  apply h (t+x) d hd
  intro j hj
  simpa [shift,Nat.add_assoc] using hall j hj

theorem goodRev {k : Nat} {A : Seq} (h : Good k A) (n : Nat) : Good k (rev A n) := by
  intro x d hd hall
  by_cases hk : k = 0
  · exact h 0 d hd (fun j hj => by omega)
  have hlast := hall (k-1) (by omega)
  have bound : x+(k-1)*d<n := by
    by_cases hn : x+(k-1)*d<n
    · exact hn
    · simp [rev,hn] at hlast
  apply h (n-1-(x+(k-1)*d)) d hd
  intro j hj
  have mul := Nat.mul_le_mul_right d (show j ≤ k-1 by omega)
  have ha := hall (k-1-j) (by omega)
  rw [Nat.sub_mul] at ha
  have hn : x+((k-1)*d-j*d)<n := by omega
  rw [rev, ite_eq_left hn] at ha
  rwa [show n-1-(x+(k-1)*d)+j*d=n-1-(x+((k-1)*d-j*d)) by omega]

def cons (b : Bool) (A : Seq) : Seq
  | 0 => b
  | j+1 => A j

theorem revStep (A : Seq) (n : Nat) :
    rev A (n+1) = cons (A n) (rev A n) := by
  funext x
  cases x with
  | zero => simp [rev,cons]
  | succ j =>
    change rev A (n+1) (j+1) = rev A n j
    simp only [rev, Nat.succ_lt_succ_iff]
    rw [show n+1-1-(j+1)=n-1-j by omega]

theorem countCons (b : Bool) (A : Seq) (n : Nat) :
    count (cons b A) (n+1) = bit b + count A n := by
  induction n with
  | zero => simp [count,cons]
  | succ n ih => rw [count,ih,count.eq_2 A n,cons]; omega

theorem wtCons (b : Bool) (A : Seq) (n : Nat) :
    wt (cons b A) (n+1) = (2*n+1)*bit b + wt A n := by
  induction n with
  | zero => simp [wt,count,cons]
  | succ n ih =>
    rw [wt, ih, countCons, cons, wt.eq_2 A n]
    grind

theorem reflection (A : Seq) (n : Nat) :
    count (rev A n) n = count A n ∧
    wt (rev A n) n + wt A n = 2*n*count A n := by
  induction n with
  | zero => simp [count,wt]
  | succ n ih =>
    have step : rev A (n+1) = cons (A n) (rev A n) := revStep A n
    rw [step, countCons, wtCons, ih.1, wt.eq_2 A n, count.eq_2 A n]
    constructor
    · omega
    · grind

theorem countMono (A : Seq) {a b : Nat} (h : a ≤ b) : count A a ≤ count A b := by
  induction b with
  | zero => have : a=0 := by omega
            rw [this]; exact Nat.le_refl _
  | succ b ih =>
    by_cases he : a=b+1
    · rw [he]; exact Nat.le_refl _
    · rw [count.eq_2 A b]; exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

theorem countBound (A : Seq) (n : Nat) : count A n ≤ n := by
  induction n with
  | zero => simp [count]
  | succ n ih => rw [count]; unfold bit; split <;> omega

theorem wtTail (A : Seq) (a t : Nat) :
    wt A (a+t) ≤ wt A a + 2*t*count A (a+t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hm := Nat.mul_le_mul_left (2*t) (countMono A (show a+t ≤ a+t+1 by omega))
    rw [Nat.add_succ,wt.eq_2 A (a+t)]
    rw [show 2*(t+1) = 2*t+2 by omega, Nat.add_mul]
    rw [count.eq_2 A (a+t)] at hm ⊢
    omega

theorem wtBound (A : Seq) (n : Nat) : wt A n ≤ 2*n*n := by
  have hi := wtTail A 0 n
  simp [wt] at hi
  exact Nat.le_trans hi (Nat.mul_le_mul_left _ (countBound A n))

/-- Bounded optimization over a hereditary family. -/
noncomputable def high (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n+1 => @ite Nat (P (n+1)) (Classical.propDecidable _) (n+1) (high P n)

theorem highSpec (P : Nat → Prop) (h : P 0) (n : Nat) :
    P (high P n) ∧ (∀ m ≤ n, P m → m ≤ high P n) := by
  induction n with
  | zero =>
    rw [high]
    exact ⟨h,fun m hm _ => hm⟩
  | succ n ih =>
    by_cases hp : P (n+1)
    · rw [high,ite_eq_left hp]
      exact ⟨hp,fun m hm _ => hm⟩
    · rw [high,ite_eq_right hp]
      refine ⟨ih.1,?_⟩
      intro m hm hpm
      have ne : m ≠ n+1 := by intro he; subst m; exact hp hpm
      exact ih.2 m (by omega) hpm

def realizes (k : Nat) (score : Seq → Nat) (m : Nat) : Prop :=
  ∃ A, Good k A ∧ score A = m

noncomputable def rank (k n : Nat) :=
  high (realizes k (fun A => count A n)) n

noncomputable def peak (k n : Nat) :=
  high (realizes k (fun A => wt A n)) (2*n*n)

theorem nullGood {k : Nat} (hk : 3 ≤ k) : Good k (fun _ => false) := by
  intro i d _ h
  exact Bool.false_ne_true (h 0 (by omega))

theorem nullWeights (n : Nat) :
    count (fun _ => false) n = 0 ∧ wt (fun _ => false) n = 0 := by
  induction n with
  | zero => simp [count,wt]
  | succ n ih => simp [count,wt,ih.1,ih.2,bit]

variable {k : Nat}

theorem rankSpec (hk : 3 ≤ k) (n : Nat) :
    realizes k (fun A => count A n) (rank k n) ∧
    (∀ A, Good k A → count A n ≤ rank k n) := by
  have z : realizes k (fun A => count A n) 0 := ⟨_,nullGood hk,(nullWeights n).1⟩
  have h := highSpec _ z n
  exact ⟨h.1,fun A ha => h.2 _ (countBound A n) ⟨A,ha,rfl⟩⟩

theorem peakSpec (hk : 3 ≤ k) (n : Nat) :
    realizes k (fun A => wt A n) (peak k n) ∧
    (∀ A, Good k A → wt A n ≤ peak k n) := by
  have z : realizes k (fun A => wt A n) 0 := ⟨_,nullGood hk,(nullWeights n).2⟩
  have h := highSpec _ z (2*n*n)
  exact ⟨h.1,fun A ha => h.2 _ (wtBound A n) ⟨A,ha,rfl⟩⟩

theorem rankMono (hk : 3 ≤ k) {a b : Nat} (h : a ≤ b) : rank k a ≤ rank k b := by
  obtain ⟨A,ha,he⟩ := (rankSpec hk a).1
  change count A a = rank k a at he
  rw [← he]
  exact Nat.le_trans (countMono A h) ((rankSpec hk b).2 A ha)

theorem countSplit (A : Seq) (a t : Nat) :
    count A (a+t) = count A a + count (shift A a) t := by
  induction t with
  | zero => simp [count]
  | succ t ih => rw [Nat.add_succ,count,ih,count.eq_2 (shift A a) t,shift]; omega

theorem countTiles (hk : 3 ≤ k) {A : Seq} (ha : Good k A) (m q : Nat) :
    count A (m*q) ≤ m*rank k q := by
  induction m with
  | zero => simp [count]
  | succ m ih =>
    have hi := (rankSpec hk q).2 _ (goodShift ha (m*q))
    rw [Nat.succ_mul,countSplit,Nat.succ_mul]
    omega

theorem wtTiles (hk : 3 ≤ k) {A : Seq} (ha : Good k A) (m q : Nat) :
    wt A (m*q) ≤ m*(m+1)*q*rank k q := by
  induction m with
  | zero => simp [wt]
  | succ m ih =>
    have ht := wtTail A (m*q) q
    rw [← Nat.succ_mul] at ht
    have hm := Nat.mul_le_mul_left (2*q) (countTiles hk ha (m+1) q)
    have e : (m+1)*(m+1+1)*q*rank k q =
        m*(m+1)*q*rank k q + 2*q*((m+1)*rank k q) := by grind
    rw [e]
    exact Nat.le_trans ht (Nat.add_le_add ih hm)

theorem wtLower (A : Seq) (a q : Nat) :
    wt A a + 2*q*count A a ≤ wt A (a+q) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hm := countMono A (Nat.le_add_right a q)
    rw [Nat.add_succ a q,wt.eq_2 A (a+q)]
    rw [show 2*(q+1) = 2*q+2 by omega, Nat.add_mul]
    omega

theorem reflectLower (hk : 3 ≤ k) (a q : Nat) :
    (a+2*q)*rank k a ≤ peak k (a+q) := by
  obtain ⟨A,ha,he⟩ := (rankSpec hk a).1
  have h1 := Nat.le_trans (wtLower A a q) ((peakSpec hk (a+q)).2 A ha)
  have h2 := Nat.le_trans (wtLower (rev A a) a q) ((peakSpec hk (a+q)).2 _ (goodRev ha a))
  have hr := reflection A a
  rw [hr.1] at h2
  change count A a = rank k a at he
  rw [← he,Nat.add_mul]
  have hh := hr.2
  rw [Nat.mul_assoc] at hh
  omega

/-- Vanishing relative doubling loss. -/
def Double (k : Nat) : Prop :=
  ∀ p : Nat, ∃ B : Nat, ∀ n : Nat, B ≤ n →
    p*(2*rank k n) ≤ (p+1)*rank k (2*n)

/-- Vanishing relative triangular premium. -/
def Test (k : Nat) : Prop :=
  ∀ p : Nat, ∃ B : Nat, ∀ n : Nat, B ≤ n →
    p*peak k n ≤ (p+1)*(n*rank k n)

private theorem compose {x y z p : Nat}
    (h1 : (3*p+1)*x ≤ (3*p+2)*y)
    (h2 : (3*p+1)*y ≤ (3*p+2)*z) : p*x ≤ (p+1)*z := by
  let u := 3*p+1
  have hu : 0 < u := by unfold u; omega
  have e : p*((u+1)*(u+1))+(3*p*p+3*p+1)=(p+1)*(u*u) := by
    unfold u
    grind
  have h : p*((u+1)*(u+1)) ≤ (p+1)*(u*u) := by omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hu hu)
  calc
    _ = p*u*(u*x) := by ac_rfl
    _ ≤ p*u*((u+1)*y) := Nat.mul_le_mul_left _ h1
    _ = p*(u+1)*(u*y) := by ac_rfl
    _ ≤ p*(u+1)*((u+1)*z) := Nat.mul_le_mul_left _ h2
    _ = p*((u+1)*(u+1))*z := by ac_rfl
    _ ≤ (p+1)*(u*u)*z := Nat.mul_le_mul_right _ h
    _ = _ := by ac_rfl

theorem blocks (h : Double k) (t : Nat) :
    ∃ m : Nat, t < m ∧ ∀ p : Nat, ∃ B : Nat, ∀ q : Nat, B ≤ q →
      p*(m*rank k q) ≤ (p+1)*rank k (m*q) := by
  induction t with
  | zero =>
    refine ⟨1,by decide,?_⟩
    intro p
    refine ⟨0,fun q _ => ?_⟩
    rw [Nat.one_mul, Nat.one_mul, Nat.succ_mul]
    omega
  | succ t ih =>
    obtain ⟨m,hm,prev⟩ := ih
    refine ⟨2*m,by omega,?_⟩
    intro p
    obtain ⟨B,hB⟩ := prev (3*p+1)
    obtain ⟨C,hC⟩ := h (3*p+1)
    refine ⟨B+C,?_⟩
    intro q hq
    have hmul : q ≤ m*q := by
      simpa using Nat.mul_le_mul_right q (show 1 ≤ m by omega)
    apply compose (y:=2*rank k (m*q))
    · calc
        _ = 2*((3*p+1)*(m*rank k q)) := by ac_rfl
        _ ≤ 2*((3*p+2)*rank k (m*q)) := Nat.mul_le_mul_left _ (hB q (by omega))
        _ = _ := by ac_rfl
    · rw [Nat.mul_assoc 2 m q]
      exact hC (m*q) (by omega)

theorem forwardCore (hk : 3 ≤ k) (h : Double k) (f : Nat → Nat)
    (tiles : ∀ m q, f (m*q) ≤ m*(m+1)*q*rank k q)
    (tailBound : ∀ a d, f (a+d) ≤ f a + 2*d*rank k (a+d)) :
    ∀ p : Nat, ∃ B : Nat, ∀ n : Nat, B ≤ n → p*f n ≤ (p+1)*(n*rank k n) := by
  intro p
  obtain ⟨m,hm,hblocks⟩ := blocks h (4*p)
  obtain ⟨B,hB⟩ := hblocks (4*p)
  refine ⟨m*(B+4*p+1),?_⟩
  intro n hn
  let q := n / m
  let d := n % m
  have hd : d < m := Nat.mod_lt _ (by omega)
  have eq : m*q+d = n := Nat.div_add_mod _ _
  have hq : B ≤ q := by
    by_cases hb : B ≤ q
    · exact hb
    have e : m*(q+1) ≤ m*(B+4*p+1) := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_succ] at e
    omega
  have err : 4*p*d ≤ n := by
    calc
      _ ≤ 4*p*m := Nat.mul_le_mul_left _ (by omega)
      _ = m*(4*p) := Nat.mul_comm _ _
      _ ≤ m*(B+4*p+1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ n := hn
  have fac : (4*p+1)*(m+1) ≤ (4*p+2)*m := by
    rw [Nat.mul_succ,show 4*p+2=4*p+1+1 by omega,Nat.succ_mul (4*p+1) m]
    omega
  have first : 2*(2*p*f (m*q)) ≤ 2*((2*p+1)*(n*rank k n)) := by
    calc
      _ ≤ 2*(2*p*(m*(m+1)*q*rank k q)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (tiles m q))
      _ = (m+1)*q*(4*p*(m*rank k q)) := by grind
      _ ≤ (m+1)*q*((4*p+1)*rank k (m*q)) := Nat.mul_le_mul_left _ (hB q hq)
      _ = (4*p+1)*(m+1)*(q*rank k (m*q)) := by ac_rfl
      _ ≤ (4*p+2)*m*(q*rank k (m*q)) := Nat.mul_le_mul_right _ fac
      _ = (4*p+2)*((m*q)*rank k (m*q)) := by ac_rfl
      _ ≤ (4*p+2)*(n*rank k n) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul (by omega) (rankMono hk (by omega)))
      _ = _ := by grind
  have last : 2*p*(2*d*rank k n) ≤ n*rank k n := by
    rw [show 2*p*(2*d*rank k n) = 4*p*d*rank k n by grind]
    exact Nat.mul_le_mul err (Nat.le_refl _)
  have tail := tailBound (m*q) d
  rw [eq] at tail
  have t := Nat.mul_le_mul_left (2*p) tail
  rw [Nat.mul_add] at t
  simp only [Nat.mul_assoc, Nat.add_mul, Nat.one_mul] at t first last ⊢
  omega


theorem forward (hk : 3 ≤ k) (h : Double k) : Test k := by
  apply forwardCore hk h
  · intro m q
    obtain ⟨A,ha,he⟩ := (peakSpec hk (m*q)).1
    change wt A (m*q) = peak k (m*q) at he
    rw [← he]
    exact wtTiles hk ha m q
  · intro a d
    obtain ⟨A,ha,he⟩ := (peakSpec hk (a+d)).1
    change wt A (a+d) = peak k (a+d) at he
    rw [← he]
    exact Nat.le_trans (wtTail A a d) (Nat.add_le_add ((peakSpec hk a).2 A ha)
      (Nat.mul_le_mul_left _ ((rankSpec hk (a+d)).2 A ha)))

/-- A loss of order 1/m² in the weighted test forces the same order
    of relative density loss on an increment of size at most a/m. -/
theorem step {a q m c : Nat} (hp : 0 < a)
    (hc : m*m = c+1) (hd : m*q ≤ a)
    (ht : (m*m)*((a+2*q)*rank k a) ≤ (m*m+1)*((a+q)*rank k (a+q))) :
    c*(a+q)*rank k a ≤ (c+2)*a*rank k (a+q) := by
  have h := ht
  rw [hc] at h
  have err : (c+1)*q*q ≤ (a+q)*(a+q) := by
    rw [← hc,show m*m*q*q=(m*q)*(m*q) by ac_rfl]
    exact Nat.mul_self_le_mul_self (by omega)
  have iden : c*(a+q)*(a+q)+(a+q)*(a+q) =
      (c+1)*a*(a+2*q)+(c+1)*q*q := by grind
  have aux : c*(a+q)*(a+q) ≤ (c+1)*a*(a+2*q) := by omega
  apply Nat.le_of_mul_le_mul_left _ (show 0<a+q by omega)
  calc
    _ = c*(a+q)*(a+q)*rank k a := by ac_rfl
    _ ≤ (c+1)*a*(a+2*q)*rank k a := Nat.mul_le_mul_right _ aux
    _ = a*((c+1)*((a+2*q)*rank k a)) := by ac_rfl
    _ ≤ a*((c+2)*((a+q)*rank k (a+q))) := Nat.mul_le_mul_left _ h
    _ = _ := by ac_rfl

private theorem chain {n q c : Nat} (hn : 0 < n)
    (i : Nat) (hs : ∀ j, j < i → let a := n+j*q; c*(a+q)*rank k a ≤ (c+2)*a*rank k (a+q)) :
    c*(n+i*q)*rank k n ≤ c*n*rank k (n+i*q) + 2*i*(n+i*q)*rank k n := by
  induction i with
  | zero => simp
  | succ i ih =>
    let a := n+i*q
    let b := a+q
    rw [Nat.succ_mul i q,← Nat.add_assoc n (i*q) q]
    change c*b*rank k n ≤ c*n*rank k b + 2*(i+1)*b*rank k n
    by_cases hh : b*rank k n ≤ n*rank k b
    · have hi := Nat.mul_le_mul_left c hh
      simp only [Nat.mul_assoc] at hi ⊢
      exact Nat.le_trans hi (Nat.le_add_right _ _)
    have hrev : n*rank k b ≤ b*rank k n := by omega
    have he := hs i (by omega)
    have ih := ih (fun j hj => hs j (by omega))
    have ha : 0 < a := by unfold a; omega
    apply Nat.le_of_mul_le_mul_left _ ha
    calc
      _ = b*(c*a*rank k n) := by ac_rfl
      _ ≤ b*(c*n*rank k a + 2*i*a*rank k n) := Nat.mul_le_mul_left b ih
      _ = n*(c*b*rank k a)+b*(2*i*a*rank k n) := by grind
      _ ≤ n*((c+2)*a*rank k b)+b*(2*i*a*rank k n) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left n he) _
      _ = a*(c*n*rank k b + 2*i*b*rank k n)+2*a*(n*rank k b) := by grind
      _ ≤ a*(c*n*rank k b + 2*i*b*rank k n)+2*a*(b*rank k n) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ hrev) _
      _ = _ := by grind

def Grid (k n m : Nat) : Prop :=
  ∀ i, i < m → let q := n/m; let a := n+i*q;
    (m*m)*((a+2*q)*rank k a) ≤ (m*m+1)*((a+q)*rank k (a+q))

theorem finiteRectConverse (hk : 3 ≤ k) {n m c : Nat}
    (hm : 0 < m) (hc : m*m = c+1) (hsize : m*m ≤ n)
    (ht : Grid k n m) :
    c*(2*rank k n) ≤ c*rank k (2*n)+5*m*rank k n := by
  let q := n/m
  let d := n%m
  have hmQ : m*q ≤ n := Nat.mul_div_le n m
  have hd : d < m := Nat.mod_lt _ hm
  have he : m*q+d = n := Nat.div_add_mod n m
  have hn : 0 < n := by omega
  have run := chain (q:=q) (c:=c) (k:=k) hn m (by
    intro i hi
    have ha : n ≤ n+i*q := Nat.le_add_right _ _
    exact step (a:=n+i*q) (q:=q) (by omega) hc (Nat.le_trans hmQ ha) (ht i hi))
  have err := Nat.mul_le_mul (show c ≤ n by omega) (show d ≤ m by omega)
  have hmono := rankMono hk (show n+m*q ≤ 2*n by omega)
  apply Nat.le_of_mul_le_mul_left _ hn
  calc
    _ = c*((n+m*q)+d)*rank k n := by
      rw [show n+m*q+d=2*n by omega]; ac_rfl
    _ = c*(n+m*q)*rank k n + c*d*rank k n := by grind
    _ ≤ c*n*rank k (n+m*q) + 2*m*(n+m*q)*rank k n + n*m*rank k n :=
      Nat.add_le_add run (Nat.mul_le_mul_right _ err)
    _ ≤ c*n*rank k (2*n) + 2*m*(2*n)*rank k n + n*m*rank k n :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hmono)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))) (Nat.le_refl _)
    _ = _ := by grind

theorem doubleFromGrid (hk : 3 ≤ k)
    (h : ∀ m : Nat, 0 < m → ∃ B : Nat, ∀ n, B ≤ n → Grid k n m) : Double k := by
  intro p
  let m := 4*p+4
  let c := m*m-1
  have hm : 0 < m := by unfold m; omega
  have hc : m*m=c+1 := by
    have hmp := Nat.mul_pos hm hm
    unfold c
    omega
  have hcp : 0 < c := by
    have hm4 := Nat.mul_self_le_mul_self (show 4 ≤ m by unfold m; omega)
    omega
  have hfac : (p+1)*(5*m) ≤ 2*c := by
    have e : (p+1)*(5*m)+(12*p*p+24*p+12) = 2*(m*m) := by unfold m; grind
    omega
  obtain ⟨B,hB⟩ := h m hm
  refine ⟨B+m*m,?_⟩
  intro n hn
  have hfin := finiteRectConverse (n:=n) hk hm hc (by omega) (hB n (by omega))
  apply Nat.le_of_mul_le_mul_left _ hcp
  apply Nat.le_of_add_le_add_right (b:=2*c*rank k n)
  calc
    _ = (p+1)*(c*(2*rank k n)) := by grind
    _ ≤ (p+1)*(c*rank k (2*n)+5*m*rank k n) := Nat.mul_le_mul_left _ hfin
    _ = c*((p+1)*rank k (2*n)) + (p+1)*(5*m)*rank k n := by grind
    _ ≤ _ := Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right _ hfac)

theorem finiteConverse (hk : 3 ≤ k) {n m c : Nat}
    (hm : 0 < m) (hc : m*m = c+1) (hsize : m*m ≤ n)
    (ht : ∀ b, n ≤ b → (m*m)*peak k b ≤ (m*m+1)*(b*rank k b)) :
    c*(2*rank k n) ≤ c*rank k (2*n)+5*m*rank k n := by
  apply finiteRectConverse hk hm hc hsize
  intro i _
  exact Nat.le_trans (Nat.mul_le_mul_left _ (reflectLower hk _ _))
    (ht _ (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))

theorem backward (hk : 3 ≤ k) (h : Test k) : Double k := by
  apply doubleFromGrid hk
  intro m _
  obtain ⟨B,hB⟩ := h (m*m)
  refine ⟨B,?_⟩
  intro n hn i _
  exact Nat.le_trans (Nat.mul_le_mul_left _ (reflectLower hk _ _))
    (hB _ (Nat.le_trans hn (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))

#print axioms finiteRectConverse
theorem criterion (hk : 3 ≤ k) : Double k ↔ Test k :=
  ⟨forward hk,backward hk⟩

#print axioms criterion
#print axioms reflectLower
#print axioms finiteConverse
end Triangle
