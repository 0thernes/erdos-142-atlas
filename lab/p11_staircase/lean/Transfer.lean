import Digits
import Energy

/-! An explicit two-layer family. The inner words share an energy
and the outer energy is the translated inner numeral. -/
namespace P11

def Small (m : Int) (n : Nat) (a : Nat → Int) : Prop :=
  ∀ i, i < n → 0 ≤ a i ∧ 4 * a i < m

private theorem peel {m a b c d A B C D : Int} (hm : 1 < m)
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
    obtain ⟨u,U⟩ := peel hm (ha 0 (by omega)) (hb 0 (by omega))
      (hc 0 (by omega)) (hd 0 (by omega)) h.1
    obtain ⟨v,V⟩ := peel hm (hb 0 (by omega)) (hc 0 (by omega))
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

def Family (q m : Int) (n t : Nat) (radius shift x : Int) : Prop :=
  ∃ f g : Nat → Int, GoodDigits q n f ∧ Small m t g ∧
    energy t g = radius ∧ energy n f = digitSum m t g + shift ∧ x = digitSum q n f

/-- For every choice of the translate and the sphere, no nonconstant five-term
integer AP survives. Counting the best choices is a separate paper argument. -/
theorem noFive {q m : Int} (hq : 1 < q) (ho : q % 2 = 1) (hm : 1 < m)
    {n t : Nat} {r z x₀ x₁ x₂ x₃ x₄ : Int}
    (h₀ : Family q m n t r z x₀) (h₁ : Family q m n t r z x₁)
    (h₂ : Family q m n t r z x₂) (h₃ : Family q m n t r z x₃)
    (h₄ : Family q m n t r z x₄) (ap : Line x₀ x₁ x₂ x₃ x₄) :
    x₀ = x₁ ∧ x₁ = x₂ ∧ x₂ = x₃ ∧ x₃ = x₄ := by
  obtain ⟨a,A,ga,sa,ra,ea,rfl⟩ := h₀
  obtain ⟨b,B,gb,sb,rb,eb,rfl⟩ := h₁
  obtain ⟨c,C,gc,sc,rc,ec,rfl⟩ := h₂
  obtain ⟨d,D,gd,sd,rd,ed,rfl⟩ := h₃
  obtain ⟨e,E,ge,se,re,ee,rfl⟩ := h₄
  obtain ⟨u,v,w⟩ := ap
  have line := digitAP hq ho ga gb gc gd ge u v w
  have qu := lineEnergy (a:=a) (b:=b) (c:=c) (d:=d) (e:=e) (n:=n) line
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
  have eq := sameValue q (a:=a) (b:=b) (n:=n)
    (lineConstant (a:=a) (b:=b) (c:=c) (d:=d) (e:=e) line
      (ea.trans ((congrArg (· + z) eqAB).trans eb.symm))
      (eb.trans ((congrArg (· + z) eqBC).trans ec.symm)))
  omega

#print axioms innerLift
#print axioms noFive
end P11
