import Mathlib

/-! Quadratic midpoint law on an adaptive subset of the standard T₃.
P is the product threshold. The finite linear terms use thresholds P,2P,...,2^n P.
All coordinates are representatives in [0,1). -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Adaptive
noncomputable section
variable {s t u x y z P : ℝ}

def hinge (c s x : ℝ) := max 0 (s-c*(1-x))

def fan : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, p, a, b => a + hinge p a b
  | n+1, p, a, b => hinge p a b + fan n (2*p) a b

lemma hinge_convex (c : ℝ) (hc : 0 ≤ c) (e : s+u=2*t) (v : 2*y ≤ x+z) :
    2*hinge c t y ≤ hinge c s x + hinge c u z := by
  have h := mul_le_mul_of_nonneg_left v hc
  unfold hinge
  rcases le_total (t-c*(1-y)) 0 with l|l
  · rw [max_eq_left l]
    linarith [le_max_left (0:ℝ) (s-c*(1-x)), le_max_left (0:ℝ) (u-c*(1-z))]
  · rw [max_eq_right l]
    linarith [le_max_right (0:ℝ) (s-c*(1-x)), le_max_right (0:ℝ) (u-c*(1-z))]

lemma convex (n : ℕ) (hp : 0 < P) (e : s+u=2*t) (v : 2*y ≤ x+z) :
    2*fan n P t y ≤ fan n P s x + fan n P u z := by
  induction n generalizing P with
  | zero =>
    simp only [fan]
    linarith only [e,hinge_convex P hp.le e v]
  | succ n ih =>
    simp only [fan]
    linarith only [ih (P:=2*P) (by positivity),hinge_convex P hp.le e v]

lemma hinge_mono (hp : 0 < P) (hx : 0 ≤ x) : hinge P s 0 ≤ hinge P s x := by
  unfold hinge
  exact max_le_max le_rfl (by nlinarith)

lemma mono (n : ℕ) (hp : 0 < P) (hx : 0 ≤ x) : fan n P s 0 ≤ fan n P s x := by
  induction n generalizing P with
  | zero => exact add_le_add le_rfl (hinge_mono hp hx)
  | succ n ih => exact add_le_add (hinge_mono hp hx) (ih (by positivity))

lemma gain_one (_hp : 0 < P) (hx : 0 ≤ x) (a : P ≤ s) (c : s ≤ 2*P) :
    s*x ≤ 2*(hinge P s x - hinge P s 0) := by
  unfold hinge
  rw [max_eq_right (show 0 ≤ s-P*(1-0) by linarith)]
  nlinarith [le_max_right (0:ℝ) (s-P*(1-x))]

lemma gain (n : ℕ) (hp : 0 < P) (hx : 0 ≤ x) (a : P ≤ s)
    (b : s ≤ 2^(n+1)*P) :
    s*x ≤ 2*(fan n P s x - fan n P s 0) := by
  induction n generalizing P with
  | zero =>
    simp only [fan]
    linarith only [gain_one hp hx a (by simpa using b)]
  | succ n ih =>
    simp only [fan]
    rcases le_total s (2*P) with c|c
    · linarith only [gain_one hp hx a c,mono (s:=s) n (show 0 < 2*P by positivity) hx]
    · have d : s ≤ 2^(n+1)*(2*P) := by rw [pow_succ (2:ℝ) (n+1),mul_assoc] at b; exact b
      linarith only [ih (P:=2*P) (by positivity) c d,hinge_mono (s:=s) hp hx]

lemma bounds (n : ℕ) (hp : 0 < P) (a : 0 ≤ s) (b : s ≤ 1/2) (c : x ≤ 1/4) :
    0 ≤ fan n P s x ∧ fan n P s x ≤ ((n:ℝ)+2)/2 := by
  have one (p : ℝ) (q : 0 < p) : 0 ≤ hinge p s x ∧ hinge p s x ≤ 1/2 :=
    ⟨le_max_left _ _, max_le (by norm_num) (by nlinarith)⟩
  induction n generalizing P with
  | zero =>
    simp only [fan, Nat.cast_zero]
    constructor <;> linarith [(one P hp).1,(one P hp).2]
  | succ n ih =>
    obtain ⟨l,h⟩ := ih (P:=2*P) (by positivity)
    simp only [fan,Nat.cast_succ]
    constructor <;> linarith [(one P hp).1,(one P hp).2]

lemma mixed (n : ℕ) (hp : 0 < P) (hx : 0 ≤ x) (hy : y ≤ 1/4)
    (e : 2*t + u ≤ s) (hu : 0 ≤ u) :
    2*fan n P t y + u ≤ fan n P s x := by
  have one (p : ℝ) (q : 0 < p) : 2*hinge p t y ≤ hinge p s x := by
    unfold hinge
    rcases le_total (t-p*(1-y)) 0 with l|l
    · rw [max_eq_left l]
      linarith [le_max_left (0:ℝ) (s-p*(1-x))]
    · rw [max_eq_right l]
      nlinarith [le_max_right (0:ℝ) (s-p*(1-x))]
  induction n generalizing P with
  | zero => simp only [fan]; linarith only [one P hp,e]
  | succ n ih =>
    simp only [fan]
    linarith only [one P hp,ih (P:=2*P) (by positivity)]

def fold (s : ℝ) := if s < 1/2 then s else s-1/2
lemma small (x y : ℝ) (a : 0 ≤ x) (b : x < 1) (c : 0 ≤ y) (d : y < 1) :
    (x-y)^2 ≤ 1 := by nlinarith [mul_nonneg (show 0 ≤ 1-(x-y) by linarith) (show 0 ≤ 1+(x-y) by linarith)]

lemma quad (e : s+u=2*t) : 2*(2*t^2)+(s-u)^2 = 2*s^2+2*u^2 := by
  rw [show t=(s+u)/2 by linarith]; ring

lemma chart (i : ℤ) (e : s+u=2*t+i)
    (lo : -1/2 < fold s + fold u - 2*fold t)
    (hi : fold s + fold u - 2*fold t < 1/2) :
    fold s + fold u = 2*fold t ∧ (s-u)^2 = (fold s-fold u)^2 := by
  unfold fold at *
  split_ifs at * <;>
    (have L : (-2:ℤ) < i := by exact_mod_cast (show (-2:ℝ) < i by linarith)
     have U : i < (2:ℤ) := by exact_mod_cast (show (i:ℝ) < 2 by linarith)
     interval_cases i <;> norm_num at e <;> constructor <;> linarith)

lemma fr (l : 0 ≤ t) (r : t < 1) : 0 ≤ fold t ∧ fold t < 1/2 := by
  unfold fold
  split <;> constructor <;> linarith


structure Pt where
  u : ℝ
  t : ℝ
  w : ℝ

variable {a b c : Pt}
def v (a : Pt) := if a.w < 1/4 then fold a.t else a.t
def gap (a : Pt) := |a.w-1/4|
def depth (a : Pt) := max 0 (1/4-v a)
def penalty (a : Pt) : ℝ := if v a < 1/4 then 10 else 0
def q (a : Pt) := 2*a.w^2 + 2*(v a)^2 + 2*(fold a.u)^2
def cost (a c : Pt) := (a.u-c.u)^2+(a.t-c.t)^2+(a.w-c.w)^2
def F (n : ℕ) (P : ℝ) (a : Pt) := fan n P (gap a) (depth a)
def energy (n : ℕ) (P : ℝ) (a : Pt) :=
  q a - penalty a + (64/P)*(F n P a - 2*((n:ℝ)+2)*a.w)

structure InSet (P : ℝ) (a : Pt) : Prop where
  u0 : 0 ≤ a.u
  u1 : a.u < 1
  t0 : 0 ≤ a.t
  t1 : a.t < 1
  w0 : 0 ≤ a.w
  w1 : a.w < 3/4
  low : a.w < 1/4 → a.w-1/8 ≤ v a ∧ v a < a.w+1/8 ∧ fold a.u < 1/4
  high : 1/4 ≤ a.w → a.w-3/8 ≤ a.t ∧ a.t < 3/4
  inherited : v a < 1/4 → fold a.u < 1/4 ∧ fold a.u < v a + 1/10
  single : 1/4 ≤ a.w → 1/4 ≤ v a → v a-2/5 ≤ a.u ∧ a.u < 1/2
  cut : P ≤ gap a
  prod : v a < 1/4 → P ≤ gap a * depth a

structure Triple (a b c : Pt) : Prop where
  horiz : ∃ i : ℤ, a.u+c.u = 2*b.u+i
  row : ∃ i : ℤ, a.t+c.t = 2*b.t+i
  level : ∃ i : ℤ, a.w+c.w = 2*b.w+i

lemma Triple.symm (T : Triple a b c) : Triple c b a := by
  obtain ⟨⟨i,I⟩,⟨j,J⟩,⟨k,K⟩⟩ := T
  exact ⟨⟨i, by linarith⟩,⟨j, by linarith⟩,⟨k, by linarith⟩⟩

lemma vLow (h : a.w < 1/4) : v a = fold a.t := ite_eq_left h
lemma vHigh (h : 1/4 ≤ a.w) : v a = a.t := ite_eq_right (not_lt.mpr h)
lemma gapLow (h : a.w < 1/4) : gap a = 1/4-a.w := by
  unfold gap
  rw [abs_of_neg (by linarith)]
  ring
lemma gapHigh (h : 1/4 ≤ a.w) : gap a = a.w-1/4 := abs_of_nonneg (by linarith)
lemma depthHigh (h : 1/4 ≤ v a) : depth a = 0 := max_eq_left (by linarith)

lemma vr (A : InSet P a) : 0 ≤ v a ∧ v a < 3/4 := by
  rcases lt_or_ge a.w (1/4) with l|h
  · rw [vLow l]
    obtain ⟨u,w⟩ := fr A.t0 A.t1
    exact ⟨u,by linarith⟩
  · rw [vHigh h]
    exact ⟨A.t0,(A.high h).2⟩

lemma dr (A : InSet P a) : 0 ≤ depth a ∧ depth a ≤ 1/4 :=
  ⟨le_max_left _ _, max_le (by norm_num) (by linarith [(vr A).1])⟩

lemma gr (A : InSet P a) : 0 ≤ gap a ∧ gap a ≤ 1/2 := by
  exact ⟨abs_nonneg _,abs_le.mpr ⟨by linarith [A.w0],by linarith [A.w1]⟩⟩

lemma qr (A : InSet P a) : 0 ≤ q a ∧ q a ≤ 3 := by
  obtain ⟨l,h⟩ := vr A
  obtain ⟨u,w⟩ := fr A.u0 A.u1
  unfold q
  exact ⟨by positivity,by nlinarith [A.w0,A.w1]⟩

lemma cr (A : InSet P a) (C : InSet P c) : cost a c ≤ 3 := by
  unfold cost
  linarith [small _ _ A.u0 A.u1 C.u0 C.u1,small _ _ A.t0 A.t1 C.t0 C.t1,
    small a.w c.w A.w0 (by linarith [A.w1]) C.w0 (by linarith [C.w1])]

lemma pr (a : Pt) : 0 ≤ penalty a ∧ penalty a ≤ 10 := by
  unfold penalty
  split <;> norm_num

lemma exclude (A : InSet P a) (B : InSet P b) (C : InSet P c) (T : Triple a b c)
    (ha : 1/4 ≤ a.w) (hc : 1/4 ≤ c.w) : v a + v c ≠ 2*v b+1 := by
  intro e
  obtain ⟨i,I⟩ := T.horiz
  have h := (vr A).2
  have k := (vr C).2
  have l := (vr B).1
  obtain ⟨u,o⟩ := A.single ha (by linarith)
  obtain ⟨w,q⟩ := C.single hc (by linarith)
  have y := (B.inherited (by linarith)).2
  have f := (fr B.u0 B.u1).1
  obtain ⟨j,J⟩ : ∃ j : ℤ, a.u+c.u = 2*fold b.u+j := by
    unfold fold
    split
    · exact ⟨i,I⟩
    · exact ⟨i+1,by push_cast;linarith⟩
  have n : (0:ℤ) < j := by exact_mod_cast (show (0:ℝ) < j by linarith)
  have m : j < (1:ℤ) := by exact_mod_cast (show (j:ℝ) < 1 by linarith)
  omega

lemma outer (A : InSet P a) (B : InSet P b) (C : InSet P c) (T : Triple a b c) :
    a.w+c.w=2*b.w ∨ a.w+c.w=2*b.w-1 := by
  obtain ⟨i,I⟩ := T.level
  have l : (-2:ℤ) < i := by exact_mod_cast (show (-2:ℝ) < i by linarith [A.w0,B.w1,C.w0])
  have h : i < (2:ℤ) := by exact_mod_cast (show (i:ℝ) < 2 by linarith [A.w1,B.w0,C.w1])
  have ban : i ≠ 1 := by
    intro d
    subst i
    push_cast at I
    have ha : 1/4 ≤ a.w := by linarith [B.w0,C.w1]
    have hc : 1/4 ≤ c.w := by linarith [B.w0,A.w1]
    have hb : b.w < 1/4 := by linarith [A.w1,C.w1]
    have R := (B.low hb).2.1
    obtain ⟨j,J⟩ := T.row
    obtain ⟨k,K⟩ : ∃ k : ℤ, a.t+c.t = 2*v b+k := by
      rw [vLow hb]
      unfold fold
      split
      · exact ⟨j,J⟩
      · exact ⟨j+1,by push_cast;linarith⟩
    have p : (0:ℤ) < k := by
      exact_mod_cast (show (0:ℝ) < k by linarith [(A.high ha).1,(C.high hc).1])
    have q : k < (2:ℤ) := by
      exact_mod_cast (show (k:ℝ) < 2 by linarith [(vr B).1,A.t1,C.t1])
    apply exclude A B C T ha hc
    rw [vHigh ha,vHigh hc]
    rw [show k=1 by omega] at K
    push_cast at K
    exact K
  rcases (show i = 0 ∨ i = -1 by omega) with e|e <;> subst i <;> norm_num at I
  · exact Or.inl I
  · exact Or.inr (by linarith)

lemma highRow (A : InSet P a) (B : InSet P b) (C : InSet P c) (T : Triple a b c)
    (ha : 1/4 ≤ a.w) (hb : 1/4 ≤ b.w) (hc : 1/4 ≤ c.w) :
    v a + v c = 2*v b ∨ (1/4 ≤ v b ∧ (v a < 1/4 ∨ v c < 1/4)) := by
  obtain ⟨i,I⟩ := T.row
  rw [← vHigh ha,← vHigh hb,← vHigh hc] at I
  have l : (-2:ℤ) < i := by
    exact_mod_cast (show (-2:ℝ) < i by linarith [(vr A).1,(vr C).1,(vr B).2])
  have h : i < (2:ℤ) := by
    exact_mod_cast (show (i:ℝ) < 2 by linarith [(vr A).2,(vr C).2,(vr B).1])
  have d : i ≠ 1 := by
    intro e
    subst i
    apply exclude A B C T ha hc
    simpa using I
  rcases (show i = 0 ∨ i = -1 by omega) with e|e <;> subst i <;> norm_num at I
  · exact Or.inl I
  · right
    constructor
    · linarith [(vr A).1,(vr C).1]
    · by_contra! h'
      linarith [(vr B).2]

lemma lowRow (A : InSet P a) (B : InSet P b) (C : InSet P c) (T : Triple a b c)
    (ha : a.w < 1/4) (hb : b.w < 1/4) (hc : c.w < 1/4) (w : a.w+c.w=2*b.w) :
    v a+v c=2*v b ∧ (a.t-c.t)^2=(v a-v c)^2 := by
  obtain ⟨i,I⟩ := T.row
  obtain ⟨p,q,_⟩ := A.low ha
  obtain ⟨l,r,_⟩ := B.low hb
  obtain ⟨m,n,_⟩ := C.low hc
  rw [vLow ha] at p q ⊢
  rw [vLow hb] at l r ⊢
  rw [vLow hc] at m n ⊢
  exact chart i I (by linarith) (by linarith)

def Law (n : ℕ) (P : ℝ) (a b c : Pt) :=
  2*energy n P b + cost a c ≤ energy n P a + energy n P c

lemma Law.symm {n : ℕ} (h : Law n P c b a) : Law n P a b c := by
  unfold Law cost at *
  rw [show (a.u-c.u)^2=(c.u-a.u)^2 by ring,
    show (a.t-c.t)^2=(c.t-a.t)^2 by ring,show (a.w-c.w)^2=(c.w-a.w)^2 by ring]
  linarith

variable {n : ℕ}
lemma enough (hp : 0 < P) (A : InSet P a) (B : InSet P b) (C : InSet P c)
    (D : P/2 ≤ F n P a + F n P c - 2*F n P b -
        2*((n:ℝ)+2)*(a.w+c.w-2*b.w)) : Law n P a b c := by
  have h := mul_le_mul_of_nonneg_left D (show 0 ≤ 64/P by positivity)
  rw [show 64/P*(P/2)=32 by field_simp; ring] at h
  unfold Law energy
  linarith only [h,(qr A).1,(qr B).2,(qr C).1,(pr a).2,(pr c).2,(pr b).1,cr A C]

lemma frange (n : ℕ) (hp : 0 < P) (A : InSet P a) :
    0 ≤ F n P a ∧ F n P a ≤ ((n:ℝ)+2)/2 :=
  bounds n hp (gr A).1 (gr A).2 (dr A).2

lemma opposite (n : ℕ) (hp : 0 < P) (A : InSet P a) (B : InSet P b) (C : InSet P c)
    (w : a.w+c.w=2*b.w) (d : 2*gap b+gap c ≤ gap a) : Law n P a b c := by
  have h := mixed n hp (dr A).1 (dr B).2 d (gr C).1
  change 2*F n P b + gap c ≤ F n P a at h
  apply enough hp A B C
  rw [show a.w+c.w-2*b.w=0 by linarith,mul_zero]
  linarith [(frange n hp C).1,C.cut]

lemma cross (hp : 0 < P) (cover : 1/2 ≤ 2^(n+1)*P)
    (A : InSet P a) (B : InSet P b) (C : InSet P c)
    (w : a.w+c.w=2*b.w) (d : gap a+gap c=2*gap b)
    (x : v a < 1/4) (y : 1/4 ≤ v b) : Law n P a b c := by
  have h := gain n hp (dr A).1 A.cut ((gr A).2.trans cover)
  have f := convex n hp d (show 2*(0:ℝ) ≤ 0+0 by norm_num)
  have k := mono (s:=gap c) n hp (dr C).1
  apply enough hp A B C
  unfold F
  rw [depthHigh y,show a.w+c.w-2*b.w=0 by linarith,mul_zero]
  linarith only [h,f,k,A.prod x]

lemma crosses (hp : 0 < P) (cover : 1/2 ≤ 2^(n+1)*P)
    (A : InSet P a) (B : InSet P b) (C : InSet P c)
    (w : a.w+c.w=2*b.w) (d : gap a+gap c=2*gap b)
    (y : 1/4 ≤ v b) (m : v a < 1/4 ∨ v c < 1/4) : Law n P a b c := by
  rcases m with l|r
  · exact cross hp cover A B C w d l y
  · exact (cross hp cover C B A (by linarith) (by linarith) r y).symm

lemma inRow (hp : 0 < P) (w : a.w+c.w=2*b.w)
    (d : gap a+gap c=2*gap b) (r : v a+v c=2*v b)
    (qpay : 2*(q b - penalty b)+cost a c ≤ q a - penalty a + (q c - penalty c)) :
    Law n P a b c := by
  have h : 2*depth b ≤ depth a+depth c := by
    unfold depth
    rcases le_total (1/4-v b) 0 with l|l
    · rw [max_eq_left l]
      linarith [le_max_left (0:ℝ) (1/4-v a), le_max_left (0:ℝ) (1/4-v c)]
    · rw [max_eq_right l]
      linarith [le_max_right (0:ℝ) (1/4-v a), le_max_right (0:ℝ) (1/4-v c)]
  have p : 2*F n P b ≤ F n P a + F n P c := convex n hp d h
  have H : 2*(F n P b - 2*((n:ℝ)+2)*b.w) ≤
       F n P a - 2*((n:ℝ)+2)*a.w + (F n P c - 2*((n:ℝ)+2)*c.w) := by
    rw [show b.w=(a.w+c.w)/2 by linarith]
    linarith only [p]
  unfold Law energy
  linarith only [qpay,mul_le_mul_of_nonneg_left H (show 0 ≤ 64/P by positivity)]

lemma qexact (A : InSet P a) (B : InSet P b) (C : InSet P c) (T : Triple a b c)
    (w : a.w+c.w=2*b.w) (r : v a + v c = 2*v b)
    (t : (a.t-c.t)^2=(v a-v c)^2)
    (h : (fold a.u<1/4 ∧ fold b.u<1/4 ∧ fold c.u<1/4) ∨
      (a.u<1/2 ∧ b.u<1/2 ∧ c.u<1/2)) :
    2*q b+cost a c = q a+q c := by
  obtain ⟨i,I⟩ := T.horiz
  unfold q cost
  rcases h with ⟨l,m,k⟩ | ⟨l,m,k⟩
  · obtain ⟨f,g⟩ := chart i I (by linarith [(fr A.u0 A.u1).1,(fr C.u0 C.u1).1])
      (by linarith [(fr B.u0 B.u1).1])
    linarith only [quad f,quad w,quad r,t,g]
  · have p : (-1:ℤ) < i := by
      exact_mod_cast (show (-1:ℝ) < i by linarith [A.u0,C.u0])
    have o : i < (1:ℤ) := by
      exact_mod_cast (show (i:ℝ) < 1 by linarith [B.u0])
    rw [show i=0 by omega] at I
    norm_num at I
    simp only [fold,ite_eq_left l,ite_eq_left m,ite_eq_left k]
    linarith only [quad I,quad w,quad r,t]

lemma ordinary (hp : 0 < P) (cover : 1/2 ≤ 2^(n+1)*P)
    (A : InSet P a) (B : InSet P b) (C : InSet P c) (T : Triple a b c)
    (w : a.w+c.w=2*b.w) (d : gap a+gap c=2*gap b)
    (r : v a + v c = 2*v b) (t : (a.t-c.t)^2=(v a-v c)^2)
    (zones : (a.w<1/4 ∧ b.w<1/4 ∧ c.w<1/4) ∨
      (1/4≤a.w ∧ 1/4≤b.w ∧ 1/4≤c.w)) : Law n P a b c := by
  rcases lt_or_ge (v b) (1/4) with y|y
  · apply inRow hp w d r
    by_cases both : v a < 1/4 ∧ v c < 1/4
    · obtain ⟨x,z⟩ := both
      have h := qexact A B C T w r t (Or.inl
        ⟨(A.inherited x).1,(B.inherited y).1,(C.inherited z).1⟩)
      simp only [penalty,ite_eq_left x,ite_eq_left y,ite_eq_left z]
      linarith only [h]
    · have h : penalty a + penalty c ≤ 10 := by
        unfold penalty
        split_ifs <;> norm_num
        tauto
      rw [show penalty b = 10 from ite_eq_left y]
      linarith only [h,(qr A).1,(qr B).2,(qr C).1,cr A C]
  · by_cases m : v a < 1/4 ∨ v c < 1/4
    · exact crosses hp cover A B C w d y m
    push Not at m
    obtain ⟨x,z⟩ := m
    apply inRow hp w d r
    have h : 2*q b+cost a c=q a+q c := by
      apply qexact A B C T w r t
      rcases zones with ⟨l,p,j⟩ | ⟨l,p,j⟩
      · exact Or.inl ⟨(A.low l).2.2,(B.low p).2.2,(C.low j).2.2⟩
      · exact Or.inr ⟨(A.single l x).2,(B.single p y).2,(C.single j z).2⟩
    simp only [penalty,ite_eq_right (not_lt.mpr x),ite_eq_right (not_lt.mpr y),
      ite_eq_right (not_lt.mpr z)]
    linarith only [h]

theorem midpoint (hp : 0 < P) (cover : 1/2 ≤ 2^(n+1)*P)
    (A : InSet P a) (B : InSet P b) (C : InSet P c) (T : Triple a b c) :
    Law n P a b c := by
  rcases outer A B C T with w|w
  · rcases lt_or_ge a.w (1/4) with x|x <;> rcases lt_or_ge c.w (1/4) with z|z
    · have y : b.w < 1/4 := by linarith
      obtain ⟨r,t⟩ := lowRow A B C T x y z w
      exact ordinary hp cover A B C T w (by rw [gapLow x,gapLow y,gapLow z]; linarith)
        r t (Or.inl ⟨x,y,z⟩)
    · rcases lt_or_ge b.w (1/4) with y|y
      · exact opposite n hp A B C w (by rw [gapLow x,gapHigh z,gapLow y];linarith)
      · exact (opposite n hp C B A (by linarith)
          (by rw [gapLow x,gapHigh z,gapHigh y];linarith)).symm
    · rcases lt_or_ge b.w (1/4) with y|y
      · exact (opposite n hp C B A (by linarith)
          (by rw [gapHigh x,gapLow z,gapLow y];linarith)).symm
      · exact opposite n hp A B C w (by rw [gapHigh x,gapLow z,gapHigh y];linarith)
    · have y : 1/4 ≤ b.w := by linarith
      have d : gap a+gap c=2*gap b := by rw [gapHigh x,gapHigh y,gapHigh z];linarith
      rcases highRow A B C T x y z with r|⟨l,m⟩
      · exact ordinary hp cover A B C T w d r (by rw [vHigh x,vHigh z]) (Or.inr ⟨x,y,z⟩)
      · exact crosses hp cover A B C w d l m
  · apply enough hp A B C
    rw [show a.w+c.w-2*b.w = -1 by linarith]
    linarith only [(frange n hp A).1,(frange n hp C).1,(frange n hp B).2,
      A.cut,(gr A).2,Nat.cast_nonneg (α:=ℝ) n]

def value (n : ℕ) (P : ℝ) (a : Pt) :=
  energy n P a + 10 + 2*((n:ℝ)+2)*(64/P)

theorem height (n : ℕ) (hp : 0 < P) (A : InSet P a) :
    0 ≤ value n P a ∧ value n P a ≤ 13 + 3*((n:ℝ)+2)*(64/P) := by
  have h : 0 ≤ (n:ℝ)+2 := by positivity
  have lower : 0 ≤ F n P a - 2*((n:ℝ)+2)*a.w + 2*((n:ℝ)+2) := by
    nlinarith [(frange n hp A).1,mul_nonneg h (show 0 ≤ 1-a.w by linarith [A.w1])]
  have upper : F n P a - 2*((n:ℝ)+2)*a.w ≤ (n:ℝ)+2 := by
    nlinarith [(frange n hp A).2,mul_nonneg h A.w0]
  have q0 := (qr A).1
  have q1 := (qr A).2
  have l := (pr a).1
  have r := (pr a).2
  have c : 0 ≤ 64/P := by positivity
  unfold value energy
  constructor
  · linarith only [q0,r,mul_nonneg c lower]
  · linarith only [q1,l,mul_le_mul_of_nonneg_left upper c]

theorem adaptive (hp : 0 < P) (cover : 1/2 ≤ 2^(n+1)*P)
    (A : InSet P a) (B : InSet P b) (C : InSet P c) (T : Triple a b c) :
    2*value n P b + cost a c ≤ value n P a + value n P c := by
  have h := midpoint hp cover A B C T
  unfold Law at h
  unfold value
  linarith only [h]

theorem inhabited (P : ℝ) (h : P ≤ 1/8) :
    InSet P ⟨1/4,1/4,3/8⟩ := by
  constructor <;> norm_num [v, fold, gap, abs_of_pos]
  linarith

#print axioms adaptive
#print axioms height
#print axioms inhabited
#print axioms gain
#print axioms mixed
end
end Adaptive
