import Triangle

/-! A telescoping budget for the triangular excess. All denominators are
    cleared. Index t corresponds to the interval of size t+1. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Triangle
variable {k : Nat}

noncomputable def mass (k : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => mass k n + rank k (n+1)

noncomputable def envelope (k : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => envelope k n + rank k n + rank k (n+1)

theorem rankZero (hk : 3 ≤ k) : rank k 0 = 0 := by
  obtain ⟨A,_,h⟩ := (rankSpec hk 0).1
  exact h.symm

theorem envelopeMass (hk : 3 ≤ k) (n : Nat) :
    envelope k n + rank k n = 2 * mass k n := by
  induction n with
  | zero => simp [envelope,mass,rankZero hk]
  | succ n ih => rw [envelope,mass]; omega

theorem weightEnvelope (hk : 3 ≤ k) {A : Seq} (ha : Good k A) (n : Nat) :
    wt A n ≤ envelope k n := by
  induction n with
  | zero => simp [wt,envelope]
  | succ n ih =>
    have l := (rankSpec hk n).2 A ha
    have r := (rankSpec hk (n+1)).2 A ha
    rw [count] at r
    rw [wt,envelope]
    omega

theorem sandwich (hk : 3 ≤ k) (n : Nat) :
    n*rank k n ≤ peak k n ∧ peak k n ≤ envelope k n := by
  obtain ⟨A,ha,he⟩ := (peakSpec hk n).1
  change wt A n = peak k n at he
  refine ⟨by simpa using reflectLower hk n 0,?_⟩
  rw [← he]
  exact weightEnvelope hk ha n

noncomputable def excess (k n : Nat) := peak k n - n*rank k n
noncomputable def slack (k n : Nat) := envelope k n - n*rank k n

theorem slackStep (hk : 3 ≤ k) (n : Nat) :
    slack k (n+1) + n*mass k (n+1) = (n+2)*mass k n := by
  have hs := sandwich hk (n+1)
  have he := envelopeMass hk (n+1)
  unfold slack
  rw [mass] at he ⊢
  rw [Nat.mul_add, Nat.add_mul n 2, Nat.succ_mul]
  rw [Nat.succ_mul] at hs
  omega

def factor : Nat → Nat
  | 0 => 1
  | t+1 => factor t * (t+1)

def scale : Nat → Nat
  | 0 => 1
  | t+1 => scale t * (t+3)

theorem denominator (t : Nat) :
    2*scale t = factor t*(t+1)*(t+2) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [scale,factor,← Nat.mul_assoc,ih]

def bill (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t+1 => (t+3)*bill f t + factor t*f (t+2)

theorem exactBudget (hk : 3 ≤ k) (t : Nat) :
    bill (slack k) t + factor t*mass k (t+1) = scale t*rank k 1 := by
  induction t with
  | zero => simp [bill, factor, mass, scale]
  | succ t ih =>
    rw [bill, factor, scale]
    calc
      _ = (t+3)*bill (slack k) t +
          factor t*(slack k (t+2)+(t+1)*mass k (t+2)) := by grind
      _ = (t+3)*(bill (slack k) t + factor t*mass k (t+1)) := by
          rw [slackStep hk (t+1)]
          grind
      _ = _ := by rw [ih]; ac_rfl

theorem budget (hk : 3 ≤ k) (t : Nat) :
    bill (excess k) t + factor t*mass k (t+1) ≤ scale t*rank k 1 := by
  rw [← exactBudget hk t]
  apply Nat.add_le_add_right
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    rw [bill,bill]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ih)
      (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (sandwich hk _).2 _))

theorem envelopeTail (hk : 3 ≤ k) (a d : Nat) :
    envelope k (a+d) ≤ envelope k a + 2*d*rank k (a+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have mono : rank k (a+d) ≤ rank k (a+d+1) := rankMono hk (Nat.le_succ (a+d))
    have hm := Nat.mul_le_mul_left (2*d) mono
    rw [Nat.add_succ,envelope,show 2*(d+1)=2*d+2 by omega,Nat.add_mul]
    change envelope k (a+d) + rank k (a+d) + rank k (a+d+1) ≤
      envelope k a + (2*d*rank k (a+d+1) + 2*rank k (a+d+1))
    omega

theorem envelopeTiles (hk : 3 ≤ k) (m q : Nat) :
    envelope k (m*q) ≤ m*(m+1)*q*rank k q := by
  induction m with
  | zero => simp [envelope]
  | succ m ih =>
    obtain ⟨A,ha,he⟩ := (rankSpec hk ((m+1)*q)).1
    change count A ((m+1)*q) = rank k ((m+1)*q) at he
    have hc := countTiles hk ha (m+1) q
    rw [he] at hc
    have ht := envelopeTail hk (m*q) q
    rw [← Nat.succ_mul] at ht
    have e : (m+1)*(m+1+1)*q*rank k q =
        m*(m+1)*q*rank k q + 2*q*((m+1)*rank k q) := by grind
    rw [e]
    exact Nat.le_trans ht (Nat.add_le_add ih (Nat.mul_le_mul_left _ hc))

def Mean (k : Nat) : Prop :=
  ∀ p : Nat, ∃ B : Nat, ∀ n : Nat, B ≤ n → p*slack k n ≤ n*rank k n

theorem meanCriterion (hk : 3 ≤ k) : Double k ↔ Mean k := by
  constructor
  · intro hd p
    obtain ⟨B,hB⟩ := forwardCore hk hd (envelope k) (envelopeTiles hk) (envelopeTail hk) p
    refine ⟨B,?_⟩
    intro n hn
    have h := hB n hn
    have hs := sandwich hk n
    unfold slack
    rw [Nat.mul_sub]
    rw [Nat.succ_mul] at h
    omega
  · intro hm
    apply backward hk
    intro p
    obtain ⟨B,hB⟩ := hm p
    refine ⟨B,?_⟩
    intro n hn
    have h := hB n hn
    have hs := Nat.mul_le_mul_left p (sandwich hk n).2
    unfold slack at h
    rw [Nat.mul_sub] at h
    rw [Nat.succ_mul]
    omega

#print axioms meanCriterion
#print axioms denominator
#print axioms exactBudget
#print axioms budget
end Triangle
