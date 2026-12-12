import Five

/-!
# Exclusion in a labelled two-layer family

The polynomial identities and the inner digit peeling are adapted from
P11's Energy.lean and Transfer.lean in lab/p11_staircase/lean. The outer
map now uses the digits of twice the original integer. The same weight
is required at every point in the progression.
-/
namespace Five

def energy : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => energy n f + f n * f n

def Quad (a b c d e : Int) : Prop :=
  a - 3*b + 3*c - d = 0 ∧ b - 3*c + 3*d - e = 0

theorem lineEnergy {n : Nat} {a b c d e : Nat → Int}
    (h : ∀ i, i < n → Line (a i) (b i) (c i) (d i) (e i)) :
    Quad (energy n a) (energy n b) (energy n c) (energy n d) (energy n e) := by
  induction n with
  | zero => simp [Quad, energy]
  | succ n ih =>
    obtain ⟨u,v⟩ := ih fun i hi => h i (by omega)
    obtain ⟨l,m,r⟩ := h n (by omega)
    have hc : c n = 2*b n - a n := by omega
    have hd : d n = 3*b n - 2*a n := by omega
    have he : e n = 4*b n - 3*a n := by omega
    simp only [Quad, energy, hc, hd, he]
    constructor <;> grind

theorem fourthEnergy {n : Nat} {a b c d e : Nat → Int}
    (h : ∀ i, i < n → Quad (a i) (b i) (c i) (d i) (e i)) :
    energy n a - 4*energy n b + 6*energy n c - 4*energy n d + energy n e =
    6 * energy n (fun i => a i - 2*b i + c i) := by
  induction n with
  | zero => simp [energy]
  | succ n ih =>
    have prev := ih fun i hi => h i (by omega)
    obtain ⟨l,r⟩ := h n (by omega)
    have hd : d n = a n - 3*b n + 3*c n := by omega
    have he : e n = 3*a n - 8*b n + 6*c n := by omega
    simp only [energy, hd, he]
    grind

theorem energyNonneg (n : Nat) (f : Nat → Int) : 0 ≤ energy n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [energy]
    have hs : 0 ≤ f n * f n := by
      rcases Int.le_total (f n) 0 with hf | hf
      · exact Int.mul_nonneg_of_nonpos_of_nonpos hf hf
      · exact Int.mul_nonneg hf hf
    omega

theorem energyZero {n : Nat} {f : Nat → Int} (h : energy n f = 0) :
    ∀ i, i < n → f i = 0 := by
  induction n with
  | zero => intros; omega
  | succ n ih =>
    simp only [energy] at h
    have hp := energyNonneg n f
    have hs : 0 ≤ f n * f n := by
      rcases Int.le_total (f n) 0 with hf | hf
      · exact Int.mul_nonneg_of_nonpos_of_nonpos hf hf
      · exact Int.mul_nonneg hf hf
    intro i hi
    by_cases hni : i = n
    · subst i
      have hz : f n * f n = 0 := by omega
      exact (Int.mul_eq_zero.mp hz).elim id id
    · exact ih (by omega) i (by omega)

theorem lineConstant {n : Nat} {a b c d e : Nat → Int}
    (h : ∀ i, i < n → Line (a i) (b i) (c i) (d i) (e i))
    (hab : energy n a = energy n b) (hbc : energy n b = energy n c) :
    ∀ i, i < n → a i = b i := by
  have formula : energy n a - 2*energy n b + energy n c =
      2*energy n (fun i => a i - b i) := by
    clear hab hbc
    induction n with
    | zero => simp [energy]
    | succ n ih =>
      have prev := ih fun i hi => h i (by omega)
      obtain ⟨l,_,_⟩ := h n (by omega)
      have hc : c n = 2*b n - a n := by omega
      simp only [energy, hc]
      grind
  have hz : energy n (fun i => a i - b i) = 0 := by omega
  intro i hi
  have := energyZero hz i hi
  omega

theorem quadConstant {n : Nat} {a b c d e : Nat → Int}
    (h : ∀ i, i < n → Quad (a i) (b i) (c i) (d i) (e i))
    (hab : energy n a = energy n b) (hbc : energy n b = energy n c)
    (hcd : energy n c = energy n d) (hde : energy n d = energy n e) :
    ∀ i, i < n → a i = b i := by
  have formula := fourthEnergy h
  have hz : energy n (fun i => a i - 2*b i + c i) = 0 := by omega
  apply lineConstant (a:=a) (b:=b) (c:=c) (d:=d) (e:=e) _ hab hbc
  intro i hi
  obtain ⟨l,r⟩ := h i hi
  have := energyZero hz i hi
  unfold Line
  omega

def digitSum (Q : Int) : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => f 0 + Q * digitSum Q n (fun i => f (i+1))

def Small (m : Int) (n : Nat) (a : Nat → Int) : Prop :=
  ∀ i, i < n → 0 ≤ a i ∧ 4 * a i < m

private theorem innerPeel {m a b c d A B C D : Int} (hm : 1 < m)
    (ha : 0 ≤ a ∧ 4*a < m) (hb : 0 ≤ b ∧ 4*b < m)
    (hc : 0 ≤ c ∧ 4*c < m) (hd : 0 ≤ d ∧ 4*d < m)
    (h : a + m*A - 3*(b + m*B) + 3*(c + m*C) - (d + m*D) = 0) :
    a - 3*b + 3*c - d = 0 ∧ A - 3*B + 3*C - D = 0 := by
  have hz : m*(A - 3*B + 3*C - D) = -(a - 3*b + 3*c - d) := by grind
  rcases Int.lt_trichotomy (A - 3*B + 3*C - D) 0 with h' | h' | h'
  · have := Int.mul_le_mul_of_nonneg_left (show A-3*B+3*C-D ≤ -1 by omega)
        (show 0 ≤ m by omega)
    rw [Int.mul_neg, Int.mul_one] at this
    omega
  · rw [h', Int.mul_zero] at hz
    omega
  · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ A-3*B+3*C-D by omega)
        (show 0 ≤ m by omega)
    rw [Int.mul_one] at this
    omega

private theorem smallTail {m : Int} {n : Nat} {a : Nat → Int}
    (h : Small m (n+1) a) : Small m n (fun i => a (i+1)) :=
  fun i hi => h (i+1) (by omega)

theorem innerLift {m : Int} (hm : 1 < m) {n : Nat} {a b c d e : Nat → Int}
    (ha : Small m n a) (hb : Small m n b) (hc : Small m n c)
    (hd : Small m n d) (he : Small m n e)
    (h : Quad (digitSum m n a) (digitSum m n b) (digitSum m n c)
        (digitSum m n d) (digitSum m n e)) :
    ∀ i, i < n → Quad (a i) (b i) (c i) (d i) (e i) := by
  induction n generalizing a b c d e with
  | zero => intro i hi; omega
  | succ n ih =>
    simp only [Quad, digitSum] at h
    obtain ⟨u,U⟩ := innerPeel hm (ha 0 (by omega)) (hb 0 (by omega))
      (hc 0 (by omega)) (hd 0 (by omega)) h.1
    obtain ⟨v,V⟩ := innerPeel hm (hb 0 (by omega)) (hc 0 (by omega))
      (hd 0 (by omega)) (he 0 (by omega)) h.2
    intro i hi
    cases i with
    | zero => exact ⟨u,v⟩
    | succ i =>
      exact ih (smallTail ha) (smallTail hb) (smallTail hc) (smallTail hd)
        (smallTail he) ⟨U,V⟩ i (by omega)

theorem sameValue {n : Nat} {a b : Nat → Int} (m : Int)
    (h : ∀ i, i < n → a i = b i) : digitSum m n a = digitSum m n b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    have hh := ih (a:=fun i => a (i+1)) (b:=fun i => b (i+1))
      fun i hi => h (i+1) (by omega)
    simp only [digitSum, hh, h 0 (by omega)]

def Family (q m : Int) (n t : Nat) (weight radius shift x : Int) : Prop :=
  Good q n weight x ∧ ∃ g : Nat → Int, Small m t g ∧
    energy t g = radius ∧ energy n (digits q x) = digitSum m t g + shift

/-- Every translate, weight and inner sphere gives an AP-free family.
The sizes of the best choices are treated separately. -/
theorem noFive {q m : Int} (hq : 1 < q) (ho : q % 2 = 1) (hm : 1 < m)
    {n t : Nat} {w r z a b c d e : Int}
    (h₀ : Family q m n t w r z a) (h₁ : Family q m n t w r z b)
    (h₂ : Family q m n t w r z c) (h₃ : Family q m n t w r z d)
    (h₄ : Family q m n t w r z e) (ap : Line a b c d e) :
    a = b ∧ b = c ∧ c = d ∧ d = e := by
  obtain ⟨ga,A,sa,ra,ea⟩ := h₀
  obtain ⟨gb,B,sb,rb,eb⟩ := h₁
  obtain ⟨gc,C,sc,rc,ec⟩ := h₂
  obtain ⟨gd,D,sd,rd,ed⟩ := h₃
  obtain ⟨ge,E,se,re,ee⟩ := h₄
  have line := digitAP hq ga gb gc gd ge ap
  have qu := lineEnergy line
  rw [ea,eb,ec,ed,ee] at qu
  have inner := innerLift hm sa sb sc sd se (by unfold Quad at *; omega)
  have eqAB := sameValue m (a:=A) (b:=B) (n:=t)
    (quadConstant inner (ra.trans rb.symm) (rb.trans rc.symm)
      (rc.trans rd.symm) (rd.trans re.symm))
  have eqBC : digitSum m t B = digitSum m t C := by
    have eqAC : ∀ i, i < t → A i = B i :=
      quadConstant inner (ra.trans rb.symm) (rb.trans rc.symm)
        (rc.trans rd.symm) (rd.trans re.symm)
    have form := fourthEnergy inner
    have hz : energy t (fun i => A i - 2*B i + C i) = 0 := by omega
    apply sameValue
    intro i hi
    have := energyZero hz i hi
    have := eqAC i hi
    omega
  have eq := injective hq ho ga gb
    (lineConstant line
      (ea.trans ((congrArg (· + z) eqAB).trans eb.symm))
      (eb.trans ((congrArg (· + z) eqBC).trans ec.symm)))
  unfold Line at ap
  omega

#print axioms lineEnergy
#print axioms quadConstant
#print axioms innerLift
#print axioms noFive
end Five
