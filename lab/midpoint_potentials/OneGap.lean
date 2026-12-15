import Mathlib

/-! One-sided thinning for a recursive midpoint potential.
The old ramp controls the inherited/free transition in the next lift.
The prefix geometry is abstract. Extension adds the actual real square. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Ramp
noncomputable section

structure Geo (α : Type) where
  ok : α → Prop
  ap : α → α → α → Prop
  sq : α → α → ℝ

variable {α : Type}
def Geo.up (G : Geo α) : Geo (α × ℝ) where
  ok p := G.ok p.1 ∧ 0 ≤ p.2 ∧ p.2 < 1
  ap p q r := G.ap p.1 q.1 r.1 ∧ ∃ i : ℤ, p.2+r.2=2*q.2+i
  sq p r := G.sq p.1 r.1 + (p.2-r.2)^2

def Law (G : Geo α) (B : α → Prop) (f : α → ℝ) : Prop :=
  ∀ x y z, B x → B y → B z → G.ap x y z → 2*f y + G.sq x z ≤ f x + f z

def fold (s : ℝ) := if s < 1/2 then s else s-1/2
def P (g R s : ℝ) := (8*R/g)*(1/4-s) - 4*R
def cap (g R : ℝ) := 2*R/g
def stepR (g R : ℝ) := cap g R + 2

structure Band (g R s a : ℝ) : Prop where
  pos : 0 ≤ s
  top : s < 3/4
  low : s < 1/4 → s ≤ 1/4-g ∧ P g R s ≤ a ∧ a ≤ P g R s + R
  high : 1/4 ≤ s → 0 ≤ a ∧ a ≤ R

variable {g R s t u a b c D : ℝ}

lemma pay (hg : 0 < g) (hr : 2 ≤ R) (h : s ≤ 1/4-g) : 4*R ≤ P g R s := by
  have h1 : 0 ≤ 8*R/g := by positivity
  have h2 := mul_le_mul_of_nonneg_left (show g ≤ 1/4-s by linarith) h1
  rw [div_mul_cancel₀ _ hg.ne'] at h2
  unfold P
  linarith

lemma bounds (hg : 0 < g) (gu : g ≤ 1/8) (hr : 2 ≤ R) (X : Band g R s a) :
    0 ≤ a ∧ a ≤ cap g R := by
  have h1 : 0 ≤ 8*R/g := by positivity
  rcases lt_or_ge s (1/4) with l|h
  · obtain ⟨d,v,w⟩ := X.low l
    have Z := pay hg hr d
    have T := mul_nonneg h1 X.pos
    unfold P at *
    unfold cap
    rw [show 2*R/g = (8*R/g)/4 by ring]
    constructor <;> linarith
  · refine ⟨(X.high h).1, (X.high h).2.trans ?_⟩
    unfold cap
    apply (le_div_iff₀ hg).mpr
    nlinarith

lemma merge (hg : 0 < g) (gu : g ≤ 1/8) (hr : 2 ≤ R)
    (X : Band g R s a) (Y : Band g R t b) (Z : Band g R u c)
    (d : D ≤ 2*R) (i : ℤ) (e : s+u = 2*t+i) (ban : s+u ≠ 2*t+1)
    (lo : s < 1/4 → t < 1/4 → u < 1/4 → s+u = 2*t → 2*b+D ≤ a+c)
    (hi : 1/4 ≤ s → 1/4 ≤ t → 1/4 ≤ u → s+u = 2*t → 2*b+D ≤ a+c) :
    2*b+D ≤ a+c := by
  have pa := (bounds hg gu hr X).1
  have pc := (bounds hg gu hr Z).1
  have T : 0 ≤ 8*R/g := by positivity
  have mid (m : -1 < s+u-2*t) (n : s+u-2*t < 1) : s+u=2*t := by
    have l : (-1:ℤ) < i := by exact_mod_cast (show (-1:ℝ) < i by linarith)
    have r : i < (1:ℤ) := by exact_mod_cast (show (i:ℝ) < 1 by linarith)
    rw [show i=0 by omega] at e
    push_cast at e
    linarith
  rcases lt_or_ge t (1/4) with y|y
  · have m : -1 < s+u-2*t := by linarith [X.pos,Z.pos]
    have l : s+u-2*t < 1 := by
      by_contra! w
      have j : (1:ℤ) ≤ i := by exact_mod_cast (show (1:ℝ) ≤ i by linarith)
      have k : i < (2:ℤ) := by
        exact_mod_cast (show (i:ℝ) < 2 by linarith [X.top,Z.top,Y.pos])
      rw [show i=1 by omega] at e
      exact ban (by simpa using e)
    have h := mid m l
    have B := (Y.low y).2.2
    have cross (p q v : ℝ) (eq : p+q=2*t) (hq : 1/4 ≤ q)
        (hv : P g R p ≤ v) : 2*b+D ≤ v := by
      have W := mul_nonneg T (sub_nonneg.mpr hq)
      have Q := congrArg (fun r : ℝ => (8*R/g)*r) eq
      unfold P at hv B
      linarith only [W,Q,hv,B,d]
    rcases lt_or_ge s (1/4) with x|x <;> rcases lt_or_ge u (1/4) with z|z
    · exact lo x y z h
    · linarith only [cross s u a h z (X.low x).2.1,pc]
    · linarith only [cross u s c (by linarith) x (Z.low z).2.1,pa]
    · linarith
  · have B := (Y.high y).2
    rcases lt_or_ge s (1/4) with x|x
    · linarith [(pay hg hr (X.low x).1).trans (X.low x).2.1]
    rcases lt_or_ge u (1/4) with z|z
    · linarith [(pay hg hr (Z.low z).1).trans (Z.low z).2.1]
    exact hi x y z (mid (by linarith [Y.top]) (by linarith [X.top,Z.top]))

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

structure Ready (G : Geo α) (B : α × ℝ → Prop) (f : α × ℝ → ℝ) (g R : ℝ) : Prop where
  big : 2 ≤ R
  cost : ∀ x z, G.ok x → G.ok z → G.sq x z ≤ R
  valid : ∀ p, B p → G.ok p.1
  band : ∀ p, B p → Band g R p.2 (f p)
  ban : ∀ x y z, B x → B y → B z → G.ap x.1 y.1 z.1 → x.2+z.2 ≠ 2*y.2+1
  law : Law G.up B f

structure Free (G : Geo α) (F : α → Prop) (h : α → ℝ) (R : ℝ) : Prop where
  range : ∀ x, F x → G.ok x ∧ 0 ≤ h x ∧ h x ≤ R
  law : Law G F h

variable {G : Geo α} {B : α × ℝ → Prop} {f : α × ℝ → ℝ}
    {F : α → Prop} {h : α → ℝ} {β : ℝ}

def Row (B : α × ℝ → Prop) (F : α → Prop) (x : α) (t : ℝ) :=
  if t < 1/4 then B (x,t) else F x
def val (f : α × ℝ → ℝ) (h : α → ℝ) (x : α) (t : ℝ) :=
  if t < 1/4 then f (x,t) else h x

lemma rowBand (A : Ready G B f g R) (U : Free G F h R) (x : α) (p : Row B F x t)
    (l : 0 ≤ t) (r : t < 1/2) : G.ok x ∧ Band g R t (val f h x t) := by
  unfold Row at p
  unfold val
  split_ifs at * with ht
  · exact ⟨A.valid _ p,A.band _ p⟩
  · exact ⟨(U.range x p).1,l,by linarith,fun w => (ht w).elim,fun _ => (U.range x p).2⟩

lemma rowLaw (hg : 0 < g) (gu : g ≤ 1/8) (A : Ready G B f g R) (U : Free G F h R)
    (x y z : α) (X : Row B F x s) (Y : Row B F y t) (Z : Row B F z u)
    (xs : 0 ≤ s) (xs' : s < 1/2) (yt : 0 ≤ t) (yt' : t < 1/2)
    (zu : 0 ≤ u) (zu' : u < 1/2) (ap : G.ap x y z) (e : s+u=2*t) :
    2*val f h y t + G.sq x z ≤ val f h x s + val f h z u := by
  obtain ⟨ox,ax⟩ := rowBand A U x X xs xs'
  obtain ⟨_,ay⟩ := rowBand A U y Y yt yt'
  obtain ⟨oz,az⟩ := rowBand A U z Z zu zu'
  apply merge hg gu A.big ax ay az (by linarith [A.cost _ _ ox oz,A.big]) 0
    (by simpa using e) (by linarith)
  · intro l m n _
    simp only [Row,val,ite_eq_left l,ite_eq_left m,ite_eq_left n] at X Y Z ⊢
    have T := A.law (x,s) (y,t) (z,u) X Y Z ⟨ap,0,by simpa using e⟩
    change 2*f (y,t) + (G.sq x z + (s-u)^2) ≤ f (x,s)+f (z,u) at T
    linarith [sq_nonneg (s-u)]
  · intro l m n _
    simp only [Row,val,ite_eq_right (not_lt.mpr l),ite_eq_right (not_lt.mpr m),
      ite_eq_right (not_lt.mpr n)] at X Y Z ⊢
    exact U.law x y z X Y Z ap

def Lift (B : α × ℝ → Prop) (F : α → Prop) (β g : ℝ) (p : (α × ℝ) × ℝ) : Prop :=
  0 ≤ p.2 ∧ p.2 < 3/4 ∧ 0 ≤ p.1.2 ∧ p.1.2 < 1 ∧
  (p.2 < 1/4 → p.2 ≤ 1/4-g ∧ p.2-1/4+β ≤ fold p.1.2 ∧
    fold p.1.2 < p.2+β ∧ Row B F p.1.1 (fold p.1.2)) ∧
  (1/4 ≤ p.2 → B p.1 ∧ p.2-1/2+β ≤ p.1.2)

def height (f : α × ℝ → ℝ) (h : α → ℝ) (g R : ℝ) (p : (α × ℝ) × ℝ) :=
  if p.2 < 1/4 then
    P g (stepR g R) p.2 + 2*p.2^2 + 2*(fold p.1.2)^2 + val f h p.1.1 (fold p.1.2)
  else f p.1 + 2*p.2^2

lemma fr (l : 0 ≤ t) (r : t < 1) : 0 ≤ fold t ∧ fold t < 1/2 := by
  unfold fold
  split <;> constructor <;> linarith

lemma grow (hg : 0 < g) (gu : g ≤ 1/8) (hr : 2 ≤ R) : R+1 ≤ stepR g R := by
  unfold stepR cap
  have e : R ≤ 2*R/g := (le_div_iff₀ hg).mpr (by nlinarith)
  linarith

lemma spec (hg : 0 < g) (gu : g ≤ 1/8) (A : Ready G B f g R) (U : Free G F h R)
    (p : (α × ℝ) × ℝ) (X : Lift B F β g p) :
    G.up.ok p.1 ∧ Band g (stepR g R) p.2 (height f h g R p) := by
  obtain ⟨w,v,l,r,L,H⟩ := X
  obtain ⟨l',r'⟩ := fr l r
  rcases lt_or_ge p.2 (1/4) with q|q
  · obtain ⟨gap,_,_,row⟩ := L q
    obtain ⟨ok,Y⟩ := rowBand A U _ row l' r'
    obtain ⟨a,b⟩ := bounds hg gu A.big Y
    rw [height,ite_eq_left q]
    refine ⟨⟨ok,l,r⟩,w,v,fun _ => ⟨gap,?_,?_⟩,fun k => (not_lt.mpr k q).elim⟩
    · nlinarith [sq_nonneg p.2,sq_nonneg (fold p.1.2)]
    · unfold stepR
      nlinarith
  · obtain ⟨ok,_⟩ := H q
    obtain ⟨a,b⟩ := bounds hg gu A.big (A.band _ ok)
    rw [height,ite_eq_right (not_lt.mpr q)]
    refine ⟨⟨A.valid _ ok,l,r⟩,w,v,fun k => (not_lt.mpr q k).elim,fun _ => ⟨?_,?_⟩⟩
    · positivity
    · unfold stepR
      nlinarith

lemma noWrap (A : Ready G B f g R)
    (x y z : (α × ℝ) × ℝ) (X : Lift B F β g x) (Y : Lift B F β g y)
    (Z : Lift B F β g z) (ap : G.up.ap x.1 y.1 z.1) : x.2+z.2 ≠ 2*y.2+1 := by
  intro eq
  obtain ⟨ox,tx,_,_,_,hx⟩ := X
  obtain ⟨oy,ty,l,r,ly,_⟩ := Y
  obtain ⟨oz,tz,_,_,_,hz⟩ := Z
  obtain ⟨bx,cx⟩ := hx (by linarith)
  obtain ⟨bz,cz⟩ := hz (by linarith)
  obtain ⟨_,_,cy,row⟩ := ly (by linarith)
  obtain ⟨ap',i,e⟩ := ap
  obtain ⟨j,E⟩ : ∃ j : ℤ, x.1.2+z.1.2=2*fold y.1.2+j := by
    unfold fold
    split
    · exact ⟨i,e⟩
    · exact ⟨i+1,by push_cast; linarith⟩
  have a := (A.band _ bx).top
  have b := (A.band _ bz).top
  have hn : (0:ℤ) < j := by exact_mod_cast (show (0:ℝ) < j by linarith)
  have hr : j < (2:ℤ) := by
    exact_mod_cast (show (j:ℝ) < 2 by linarith [(fr l r).1])
  rw [show j=1 by omega] at E
  push_cast at E
  rw [Row,ite_eq_left (show fold y.1.2 < 1/4 by linarith)] at row
  exact A.ban x.1 (y.1.1,fold y.1.2) z.1 bx row bz ap' E

theorem lift (hg : 0 < g) (gu : g ≤ 1/8) (A : Ready G B f g R) (U : Free G F h R)
    (β : ℝ) : Ready G.up (Lift B F β g) (height f h g R) g (stepR g R) := by
  have T := grow hg gu A.big
  have S : 2 ≤ stepR g R := by linarith [A.big]
  have cost : ∀ x z, G.up.ok x → G.up.ok z → G.up.sq x z ≤ stepR g R := by
    intro x z X Z
    exact (add_le_add (A.cost _ _ X.1 Z.1)
      (small _ _ X.2.1 X.2.2 Z.2.1 Z.2.2)).trans T
  refine ⟨S,cost,fun p X => (spec hg gu A U p X).1,fun p X => (spec hg gu A U p X).2,
    noWrap A,?_⟩
  intro x y z X Y Z ap
  obtain ⟨ox,bx⟩ := spec hg gu A U x X
  obtain ⟨_,by'⟩ := spec hg gu A U y Y
  obtain ⟨oz,bz⟩ := spec hg gu A U z Z
  obtain ⟨C,i,e⟩ := ap
  have bd : G.up.up.sq x z ≤ 2*stepR g R := by
    change G.up.sq x.1 z.1 + (x.2-z.2)^2 ≤ _
    linarith [cost _ _ ox oz,small x.2 z.2 X.1 (by linarith [X.2.1]) Z.1 (by linarith [Z.2.1])]
  have ban := noWrap A x y z X Y Z C
  apply merge hg gu S bx by' bz bd i e ban
  · intro sx sy sz w
    obtain ⟨_,_,lx,rx,Lx,_⟩ := X
    obtain ⟨_,_,ly,ry,Ly,_⟩ := Y
    obtain ⟨_,_,lz,rz,Lz,_⟩ := Z
    obtain ⟨_,a,b,px⟩ := Lx sx
    obtain ⟨_,c,d,py⟩ := Ly sy
    obtain ⟨_,k,l,pz⟩ := Lz sz
    obtain ⟨ap',j,eq⟩ := C
    obtain ⟨m,q⟩ := chart j eq (by linarith) (by linarith)
    have J := rowLaw hg gu A U _ _ _ px py pz (fr lx rx).1 (fr lx rx).2
      (fr ly ry).1 (fr ly ry).2 (fr lz rz).1 (fr lz rz).2 ap' m
    have W : P g (stepR g R) x.2 + P g (stepR g R) z.2 =
        2*P g (stepR g R) y.2 := by
      unfold P
      rw [show y.2=(x.2+z.2)/2 by linarith]
      ring
    simp only [height,ite_eq_left sx,ite_eq_left sy,ite_eq_left sz,Geo.up]
    linarith only [J,W,q,quad w,quad m]
  · intro sx sy sz w
    have J := A.law _ _ _ (X.2.2.2.2.2 sx).1 (Y.2.2.2.2.2 sy).1 (Z.2.2.2.2.2 sz).1 C
    simp only [height,ite_eq_right (not_lt.mpr sx),ite_eq_right (not_lt.mpr sy),
      ite_eq_right (not_lt.mpr sz)]
    change 2*(f y.1 + 2*y.2^2) + (G.up.sq x.1 z.1 + (x.2-z.2)^2) ≤ _
    linarith only [J,quad w]

theorem reuse (hg : 0 < g) (gu : g ≤ 1/8) (A : Ready G B f g R) :
    Free G.up B f (stepR g R) := by
  refine ⟨?_,A.law⟩
  intro x X
  have T := A.band x X
  have b := bounds hg gu A.big T
  exact ⟨⟨A.valid x X,T.pos,by linarith [T.top]⟩,b.1,b.2.trans (by unfold stepR; linarith)⟩


/- The two starting sets and the scalar budget. -/
def line : Geo ℝ where
  ok x := 0 ≤ x ∧ x < 1
  ap x y z := ∃ i : ℤ, x + z = 2*y + i
  sq x z := (x-z)^2

def F1 (x : ℝ) := 0 ≤ x ∧ x < 1 ∧ fold x < 1/4
def base (x : ℝ) := 2*(fold x)^2

theorem first : Free line F1 base 2 := by
  constructor
  · intro x X
    obtain ⟨a,b,c⟩ := X
    have d := (fr a b).1
    unfold base
    exact ⟨⟨a,b⟩,by positivity,by nlinarith⟩
  · intro x y z X Y Z ap
    obtain ⟨i,e⟩ := ap
    obtain ⟨l,p,a⟩ := X
    obtain ⟨m,q,b⟩ := Y
    obtain ⟨n,r,c⟩ := Z
    obtain ⟨h,k⟩ := chart i e (by linarith [(fr l p).1,(fr n r).1]) (by linarith [(fr m q).1])
    change 2*base y+(x-z)^2 ≤ base x+base z
    unfold base
    rw [k,quad h]

def seed (γ g : ℝ) (p : ℝ × ℝ) : Prop :=
  0 ≤ p.2 ∧ p.2 < 3/4 ∧ 0 ≤ p.1 ∧ p.1 < 1 ∧
  (p.2 < 1/4 → p.2 ≤ 1/4-g ∧ fold p.1 < 1/4 ∧ fold p.1 < p.2+1/2-γ) ∧
  (1/4 ≤ p.2 → p.2-γ ≤ p.1 ∧ p.1 < 1/2)

def initial (g : ℝ) (p : ℝ × ℝ) :=
  if p.2 < 1/4 then P g 2 p.2 + base p.1 + 2*p.2^2
  else 2*p.1^2 + 2*p.2^2

variable {γ : ℝ}
lemma seedBand (x : ℝ × ℝ) (X : seed γ g x) : Band g 2 x.2 (initial g x) := by
  obtain ⟨a,b,l,r,L,H⟩ := X
  rcases lt_or_ge x.2 (1/4) with w|w
  · have B := (first.range x.1 ⟨l,r,(L w).2.1⟩).2.1
    have d := (fr l r).1
    rw [initial,ite_eq_left w]
    refine ⟨a,b,fun _ => ⟨(L w).1,?_,?_⟩,fun k => (not_lt.mpr k w).elim⟩
    · nlinarith [sq_nonneg x.2]
    · unfold base
      nlinarith [(L w).2.1]
  · rw [initial,ite_eq_right (not_lt.mpr w)]
    exact ⟨a,b,fun k => (not_lt.mpr w k).elim,fun _ =>
      ⟨by positivity,by nlinarith [(H w).2]⟩⟩

lemma seedBan (x y z : ℝ × ℝ) (X : seed γ g x) (Y : seed γ g y) (Z : seed γ g z)
    (ap : line.ap x.1 y.1 z.1) : x.2+z.2 ≠ 2*y.2+1 := by
  intro w
  obtain ⟨i,e⟩ := ap
  obtain ⟨_,b,_,_,_,H⟩ := X
  obtain ⟨k,_,l,r,L,_⟩ := Y
  obtain ⟨_,c,_,_,_,J⟩ := Z
  obtain ⟨h,p⟩ := H (by linarith)
  obtain ⟨j,q⟩ := J (by linarith)
  have m := (L (by linarith)).2.2
  have d := (fr l r).1
  obtain ⟨n,N⟩ : ∃ n : ℤ, x.1+z.1=2*fold y.1+n := by
    unfold fold
    split
    · exact ⟨i,e⟩
    · exact ⟨i+1,by push_cast; linarith⟩
  have A : (0:ℤ) < n := by exact_mod_cast (show (0:ℝ) < n by linarith)
  have B : n < (1:ℤ) := by exact_mod_cast (show (n:ℝ) < 1 by linarith)
  omega

theorem start (hg : 0 < g) (gu : g ≤ 1/8) (γ : ℝ) :
    Ready line (seed γ g) (initial g) g 2 := by
  refine ⟨le_rfl,fun x z X Z => (small x z X.1 X.2 Z.1 Z.2).trans (by norm_num),
    fun x X => ⟨X.2.2.1,X.2.2.2.1⟩,seedBand,seedBan,?_⟩
  intro x y z X Y Z ap
  obtain ⟨C,i,e⟩ := ap
  have ban := seedBan x y z X Y Z C
  have D : line.up.sq x z ≤ 2*2 := by
    change (x.1-z.1)^2+(x.2-z.2)^2 ≤ _
    linarith [small _ _ X.2.2.1 X.2.2.2.1 Z.2.2.1 Z.2.2.2.1,
      small x.2 z.2 X.1 (by linarith [X.2.1]) Z.1 (by linarith [Z.2.1])]
  apply merge hg gu le_rfl (seedBand _ X) (seedBand _ Y) (seedBand _ Z) D i e ban
  · intro a b c w
    have T := first.law x.1 y.1 z.1 ⟨X.2.2.1,X.2.2.2.1,(X.2.2.2.2.1 a).2.1⟩
      ⟨Y.2.2.1,Y.2.2.2.1,(Y.2.2.2.2.1 b).2.1⟩
      ⟨Z.2.2.1,Z.2.2.2.1,(Z.2.2.2.2.1 c).2.1⟩ C
    have Q : P g 2 x.2 + P g 2 z.2 = 2*P g 2 y.2 := by
      unfold P
      rw [show y.2=(x.2+z.2)/2 by linarith]
      ring
    simp only [initial,ite_eq_left a,ite_eq_left b,ite_eq_left c,Geo.up]
    linarith only [T,Q,quad w]
  · intro a b c w
    obtain ⟨j,q⟩ := C
    have n : (-1:ℤ) < j := by
      exact_mod_cast (show (-1:ℝ) < j by linarith [X.2.2.1,Z.2.2.1,(Y.2.2.2.2.2 b).2])
    have m : j < (1:ℤ) := by
      exact_mod_cast (show (j:ℝ) < 1 by linarith [Y.2.2.1,(X.2.2.2.2.2 a).2,(Z.2.2.2.2.2 c).2])
    rw [show j=0 by omega] at q
    push_cast at q
    simp only [initial,ite_eq_right (not_lt.mpr a),ite_eq_right (not_lt.mpr b),
      ite_eq_right (not_lt.mpr c),Geo.up,line]
    linarith only [quad w,quad (show x.1+z.1=2*y.1 by linarith)]

def budget (g : ℝ) : ℕ → ℝ
  | 0 => 2
  | n+1 => stepR g (budget g n)

theorem rate (hg : 0 < g) (gu : g ≤ 1/8) (n : ℕ) :
    2 ≤ budget g n ∧ budget g n ≤ 2*(3/g)^n := by
  induction n with
  | zero => simp [budget]
  | succ n ih =>
    rw [budget,pow_succ,← mul_assoc]
    refine ⟨by linarith [grow hg gu ih.1,ih.1],?_⟩
    apply le_trans _ (mul_le_mul_of_nonneg_right ih.2 (show 0 ≤ 3/g by positivity))
    unfold stepR cap
    field_simp
    linarith [ih.1]

theorem uniform (hg : 0 < g) (gu : g ≤ 1/8) (n : ℕ)
    (A : Ready G B f g (budget g n)) (x : α × ℝ) (X : B x) :
    0 ≤ f x ∧ f x ≤ (4/g)*(3/g)^n := by
  obtain ⟨a,b⟩ := bounds hg gu A.big (A.band x X)
  refine ⟨a,b.trans ?_⟩
  unfold cap
  rw [show 4/g*(3/g)^n = 2*(2*(3/g)^n)/g by ring]
  exact div_le_div_of_nonneg_right (by linarith [(rate hg gu n).2]) hg.le

/- A floor consists of its actual prefix type, the lifted block, and the
free rows to be used by the next step. Index n denotes dimension n+2. -/
structure Floor where
  prefixType : Type
  geo : Geo prefixType
  domain : prefixType × ℝ → Prop
  potential : prefixType × ℝ → ℝ
  rows : prefixType → Prop
  rowPotential : prefixType → ℝ

def Floor.Valid (s : Floor) (g R : ℝ) : Prop :=
  Ready s.geo s.domain s.potential g R ∧ Free s.geo s.rows s.rowPotential R

def seedFloor (g γ : ℝ) : Floor :=
  ⟨ℝ,line,seed γ g,initial g,F1,base⟩

def nextFloor (s : Floor) (g R β : ℝ) : Floor :=
  ⟨s.prefixType × ℝ, s.geo.up, Lift s.domain s.rows β g,
    height s.potential s.rowPotential g R, s.domain, s.potential⟩

/-- The free rows used to form T₄ are E(5/12), independent of γ. -/
def thirdFloor (g γ β : ℝ) : Floor :=
  ⟨ℝ × ℝ, line.up, Lift (seed γ g) F1 β g,
    height (initial g) base g 2, seed (5/12) g, initial g⟩

def floors (g γ : ℝ) (β : ℕ → ℝ) : ℕ → Floor
  | 0 => seedFloor g γ
  | 1 => thirdFloor g γ (β 3)
  | n+2 => nextFloor (floors g γ β (n+1)) g (budget g (n+1)) (β (n+4))

theorem next_valid (hg : 0 < g) (gu : g ≤ 1/8) (s : Floor)
    (hs : s.Valid g R) (β : ℝ) :
    (nextFloor s g R β).Valid g (stepR g R) :=
  ⟨lift hg gu hs.1 hs.2 β, reuse hg gu hs.1⟩

theorem all_valid (hg : 0 < g) (gu : g ≤ 1/8)
    (γ : ℝ) (β : ℕ → ℝ) (n : ℕ) :
    (floors g γ β n).Valid g (budget g n) := by
  induction n with
  | zero => exact ⟨start hg gu γ, first⟩
  | succ n ih =>
    cases n with
    | zero =>
      exact ⟨lift hg gu (start hg gu γ) first (β 3), reuse hg gu (start hg gu (5/12))⟩
    | succ n =>
      rw [floors, budget]
      exact next_valid hg gu _ ih _

def standardBeta (j : ℕ) : ℝ :=
  if j = 3 then 1/8 else if j = 4 then 3/20 else 1/6

def standard (g : ℝ) (n : ℕ) := floors g (2/5) standardBeta n

/-- The law and the height bound hold simultaneously in every dimension n+2. -/
theorem standard_bound (hg : 0 < g) (gu : g ≤ 1/8) (n : ℕ) :
    Law (standard g n).geo.up (standard g n).domain (standard g n).potential ∧
    ∀ x, (standard g n).domain x →
      0 ≤ (standard g n).potential x ∧
      (standard g n).potential x ≤ (4/g)*(3/g)^n := by
  have h : (standard g n).Valid g (budget g n) := all_valid hg gu _ _ _
  exact ⟨h.1.law, uniform hg gu n h.1⟩

/-- Every level of a fixed high interval survives, uniformly in dimension and g. -/
def HasLevels (s : Floor) : Prop :=
  ∀ w : ℝ, 1/4 ≤ w → w ≤ 3/8 → ∃ x, s.domain (x,w)

lemma more_levels (s : Floor) (g R β : ℝ) (h : HasLevels s) (hb : β ≤ 1/4) :
    HasLevels (nextFloor s g R β) := by
  intro w a b
  obtain ⟨x,hx⟩ := h (1/4) le_rfl (by norm_num)
  change ∃ p, Lift s.domain s.rows β g (p,w)
  refine ⟨(x,1/4),?_,?_,?_,?_,?_,?_⟩
  · change 0 ≤ w
    linarith
  · change w < 3/4
    linarith
  · norm_num
  · norm_num
  · intro hlt
    exact (not_lt.mpr a hlt).elim
  · intro _
    exact ⟨hx,show (1:ℝ)/4 ≥ w-1/2+β by linarith⟩

theorem standard_levels (g : ℝ) (n : ℕ) : HasLevels (standard g n) := by
  unfold standard
  induction n with
  | zero =>
    intro w a b
    change ∃ x, seed (2/5) g (x,w)
    refine ⟨1/4,?_,?_,?_,?_,?_,?_⟩
    · change 0 ≤ w
      linarith
    · change w < 3/4
      linarith
    · norm_num
    · norm_num
    · intro hlt
      exact (not_lt.mpr a hlt).elim
    · intro _
      change w-2/5 ≤ 1/4 ∧ (1:ℝ)/4 < 1/2
      constructor <;> linarith
  | succ n ih =>
    cases n with
    | zero =>
      apply more_levels (seedFloor g (2/5)) g 2 (standardBeta 3) ih
      norm_num [standardBeta]
    | succ n =>
      rw [floors]
      apply more_levels _ _ _ _ ih
      unfold standardBeta
      split_ifs <;> norm_num

#print axioms first
#print axioms start
#print axioms lift
#print axioms reuse
#print axioms rate
#print axioms uniform
#print axioms all_valid
#print axioms standard_bound
#print axioms standard_levels
end
end Ramp
