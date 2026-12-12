import Mathlib

/-! An explicit potential with linear inverse-gap cost on the first floor. -/
open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Hinge
abbrev Plane := ℝ × ℝ
abbrev Region := ℝ → ℝ → Prop
abbrev Height := ℝ → ℝ → ℝ
noncomputable section

def cost (w : ℝ) := min (w^2) (min ((w-1)^2) ((w+1)^2))

def Law (V : Region) (f : Height) : Prop :=
  ∀ x s y t z v : ℝ, V x s → V y t → V z v → (x ≠ z ∨ s ≠ v) →
    ∀ i : ℤ, x + z = 2*y + (i : ℝ) → s + v = 2*t →
    2*f y t + cost (x-z) ≤ f x s + f z v

def BoundedOn (V : Region) (f : Height) (M : ℝ) : Prop :=
  ∀ x s y t : ℝ, V x s → V y t → f x s - f y t ≤ M

def E (g : ℝ) : Region := fun u s =>
  (0 ≤ s ∧ s < 1/4 ∧ ∃ v : ℝ, (u = v ∨ u = v+1/2) ∧
    0 ≤ v ∧ v < 1/4 ∧ v < s+1/2-g) ∨
  (1/4 ≤ s ∧ s < 3/4 ∧ 0 ≤ u ∧ s-g ≤ u ∧ u < 1/2)

def fold (x : ℝ) := if x < 1/2 then x else x-1/2
def thin (g e : ℝ) : Region := fun x s =>
  E g x s ∧ (s < 1/4-e ∨ 1/4 ≤ s)

def ramp (K s : ℝ) := max 0 (K*(1/4-s))
def phi (K : ℝ) : Height := fun x s =>
  2*(3/4-s)^2 + 2*(fold x)^2 + ramp K s

def Strong (V : Region) (f : Height) : Prop :=
  ∀ x s y t z v : ℝ, V x s → V y t → V z v → ∀ i j : ℤ,
    x+z = 2*y+i → s+v = 2*t+j →
    2*f y t + (x-z)^2 + (s-v)^2 ≤ f x s + f z v

structure Data (g e x s p : ℝ) : Prop where
  s0 : 0 ≤ s
  s1 : s < 3/4
  p0 : 0 ≤ p
  p1 : p < 1/2
  side : x = p ∨ (x = p+1/2 ∧ p < 1/4 ∧ s < 1/4-e)
  bottom : s < 1/4 → p < 1/4 ∧ p < s+1/2-g
  top : 1/4 ≤ s → x = p ∧ s-g ≤ x

variable {g e K x s p y t r z v q : ℝ}

theorem dataOf (X : thin g e x s) : Data g e x s (fold x) := by
  rcases X with ⟨⟨a,b,u,(rfl | rfl),c,d,w⟩ | ⟨a,b,c,d,w⟩, cut⟩
  · rw [fold, ite_eq_left (by linarith)]
    exact ⟨a,by linarith,c,by linarith,Or.inl rfl,fun _ => ⟨d,w⟩,by intro; exfalso; linarith⟩
  · rw [fold, ite_eq_right (by linarith), add_sub_cancel_right]
    exact ⟨a,by linarith,c,by linarith,Or.inr ⟨rfl,d,cut.resolve_right (by linarith)⟩,
      fun _ => ⟨d,w⟩,by intro; exfalso; linarith⟩
  · rw [fold, ite_eq_left w]
    exact ⟨by linarith,b,c,w,Or.inl rfl,by intro; exfalso; linarith,fun _ => ⟨rfl,d⟩⟩

theorem mixed (a : 0 ≤ p) (b : p < 1/4) (c : 0 ≤ q) (d : q < 1/2)
    (f : 0 ≤ r) (h : r < 1/2) (n : ℤ) (eq : p+1/2+q = 2*r+n) :
    4*r^2 + (p+1/2-q)^2 ≤ 2*p^2+2*q^2 ∨
    (1/4 ≤ r ∧ 4*r^2 + (p+1/2-q)^2 ≤ 2*p^2+2*q^2+1) := by
  have k : (-1:ℤ) < n := by exact_mod_cast (show (-1:ℝ) < n by linarith)
  have l : n < 2 := by exact_mod_cast (show (n:ℝ) < 2 by linarith)
  interval_cases n
  · norm_num at eq
    right
    constructor
    · linarith
    rw [show r=(p+1/2+q)/2 by linarith]
    nlinarith
  · norm_num at eq
    left
    rw [show r=(p+1/2+q-1)/2 by linarith]
    nlinarith

theorem horizontal (X : Data g e x s p) (Y : Data g e y t r) (Z : Data g e z v q)
    (n : ℤ) (eq : x+z = 2*r+n) :
    4*r^2 + (x-z)^2 ≤ 2*p^2+2*q^2 ∨
    (1/4 ≤ t ∧ (s < 1/4-e ∨ v < 1/4-e) ∧
      4*r^2 + (x-z)^2 ≤ 2*p^2+2*q^2+1) := by
  have top : 1/4 ≤ r → 1/4 ≤ t := fun a =>
    le_of_not_gt fun b => (not_lt_of_ge a) (Y.bottom b).1
  have bounds := And.intro (And.intro X.p0 X.p1) (And.intro (And.intro Z.p0 Z.p1) (And.intro Y.p0 Y.p1))
  rcases X.side with x0 | ⟨x0,x1,x2⟩ <;> rcases Z.side with z0 | ⟨z0,z1,z2⟩
  · have h : (-1:ℤ) < n := by exact_mod_cast (show (-1:ℝ) < n by linarith)
    have j : n < 1 := by exact_mod_cast (show (n:ℝ) < 1 by linarith)
    rw [show n = 0 by omega] at eq
    norm_num at eq
    left
    rw [x0,z0,show r=(p+q)/2 by linarith]
    exact le_of_eq (by ring)
  · have H := mixed Z.p0 z1 X.p0 X.p1 Y.p0 Y.p1 n (by linarith)
    rw [x0,z0]
    rcases H with H | ⟨a,H⟩
    · left; nlinarith
    · exact Or.inr ⟨top a,Or.inr z2,by nlinarith⟩
  · have H := mixed X.p0 x1 Z.p0 Z.p1 Y.p0 Y.p1 n (by linarith)
    rw [x0,z0]
    rcases H with H | ⟨a,H⟩
    · exact Or.inl H
    · exact Or.inr ⟨top a,Or.inl x2,H⟩
  · have h : (0:ℤ) < n := by exact_mod_cast (show (0:ℝ) < n by linarith)
    have j : n < 2 := by exact_mod_cast (show (n:ℝ) < 2 by linarith)
    rw [show n = 1 by omega] at eq
    norm_num at eq
    left
    rw [x0,z0,show r=(p+q)/2 by linarith]
    exact le_of_eq (by ring)

theorem ramp0 (k : 0 < K) (a : 1/4 ≤ s) : ramp K s = 0 :=
  max_eq_left (mul_nonpos_of_nonneg_of_nonpos k.le (by linarith))

theorem full (k : 0 < K) (ke : K*e = 1) (_u : g ≤ 1/2) : Strong (thin g e) (phi K) := by
  intro x s y t z v X Y Z i j eq veq
  have A := dataOf X
  have B := dataOf Y
  have C := dataOf Z
  obtain ⟨n,hn⟩ : ∃ n : ℤ, x+z=2*fold y+n := by
    rcases B.side with h | ⟨h,_,_⟩
    · exact ⟨i,by linarith⟩
    · exact ⟨i+1,by push_cast; linarith⟩
  have hs := horizontal A B C n hn
  have a := A.s0
  have b := A.s1
  have c := B.s0
  have d := B.s1
  have f := C.s0
  have h := C.s1
  have js : (-2:ℤ) < j := by exact_mod_cast (show (-2:ℝ) < j by linarith)
  have jt : j < 2 := by exact_mod_cast (show (j:ℝ) < 2 by linarith)
  have P : 0 ≤ ramp K s := le_max_left _ _
  have Q : 0 ≤ ramp K v := le_max_left _ _
  have S : K*(1/4-s) ≤ ramp K s := le_max_right _ _
  have V : K*(1/4-v) ≤ ramp K v := le_max_right _ _
  unfold phi
  interval_cases j
  · norm_num at veq
    rw [ramp0 k (show 1/4 ≤ t by linarith)]
    have w : 4*(3/4-t)^2 + (s-v)^2 + 1 ≤ 2*(3/4-s)^2 + 2*(3/4-v)^2 := by
      rw [show t=(s+v+1)/2 by linarith]
      nlinarith
    rcases hs with H|⟨_,_,H⟩ <;> linarith
  · norm_num at veq
    have w : 4*(3/4-t)^2 + (s-v)^2 = 2*(3/4-s)^2 + 2*(3/4-v)^2 := by
      rw [show t=(s+v)/2 by linarith]
      ring
    rcases hs with H|⟨top,low,H⟩
    · have R : 2*ramp K t ≤ ramp K s + ramp K v := by
        unfold ramp at *
        rcases max_choice 0 (K*(1/4-t)) with r|r <;> rw [r] <;>
          nlinarith [congrArg (fun u => K*u) veq]
      linarith
    rw [ramp0 k top]
    rcases low with h1|h1
    · nlinarith [mul_lt_mul_of_pos_left h1 k]
    · nlinarith [mul_lt_mul_of_pos_left h1 k]
  · norm_num at veq
    have A' := A.top (by linarith)
    have C' := C.top (by linarith)
    have B' := B.bottom (by linarith)
    have pos : (0:ℤ) < n := by exact_mod_cast (show (0:ℝ) < n by linarith)
    have neg : n < 1 := by exact_mod_cast (show (n:ℝ) < 1 by linarith [A.p1,C.p1,B.p0])
    omega

theorem range_bound (k : 0 < K) (X : thin g e x s) :
    0 ≤ phi K x s ∧ phi K x s ≤ 5/4+K/4 := by
  have A := dataOf X
  have l := A.s0
  have r := A.s1
  have p0 := A.p0
  have p1 := A.p1
  have h : 0 ≤ ramp K s := le_max_left _ _
  unfold phi
  refine ⟨by positivity, ?_⟩
  rcases lt_or_ge s (1/4) with q | q
  · have v := (A.bottom q).1
    have z : ramp K s ≤ K/4 := max_le (by positivity) (by nlinarith)
    nlinarith [mul_nonneg l (show 0 ≤ 3/2-s by linarith),
      mul_nonneg (show 0 ≤ 1/4-fold x by linarith) (show 0 ≤ 1/4+fold x by linarith)]
  · rw [ramp0 k q]
    nlinarith [mul_nonneg (show 0 ≤ s-1/4 by linarith) (show 0 ≤ 5/4-s by linarith),
      mul_nonneg (show 0 ≤ 1/2-fold x by linarith) (show 0 ≤ 1/2+fold x by linarith)]

def loss (U V : Region) := {p : Plane | U p.1 p.2 ∧ ¬ V p.1 p.2}

theorem area (g : ℝ) (he : 0 < e) :
    volume (loss (E g) (thin g e)) ≤ ENNReal.ofReal (e/2) := by
  let rect (a : ℝ) : Set Plane := Ico a (a+1/4) ×ˢ Ico (1/4-e) (1/4)
  have m (a : ℝ) : volume (rect a) = ENNReal.ofReal (e/4) := by
    unfold rect
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico,
      ← ENNReal.ofReal_mul (by linarith : 0 ≤ a+1/4-a)]
    congr 1
    ring
  have sub : loss (E g) (thin g e) ⊆ rect 0 ∪ rect (1/2) := by
    rintro ⟨x,s⟩ ⟨X,F⟩
    change E g x s at X
    change ¬thin g e x s at F
    have u : s < 1/4 := lt_of_not_ge (fun z => F ⟨X,Or.inr z⟩)
    have v : 1/4-e ≤ s := le_of_not_gt (fun z => F ⟨X,Or.inl z⟩)
    rcases X with ⟨_,_,p,(rfl|rfl),l,h,_⟩ | ⟨h,_⟩
    · exact Or.inl ⟨⟨l,by simpa using h⟩,⟨v,u⟩⟩
    · exact Or.inr ⟨⟨by dsimp; linarith,by dsimp; linarith⟩,⟨v,u⟩⟩
    · linarith
  apply le_trans (measure_mono sub)
  apply le_trans (measure_union_le _ _)
  rw [m,m,← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

theorem achieves {M : ℝ} (hm : 9/4 ≤ M) (g : ℝ) (u : g ≤ 1/2) :
    ∃ V : Region, ∃ f : Height, (∀ x s, V x s → E g x s) ∧ Strong V f ∧
      Law V f ∧ BoundedOn V f M ∧
      Measurable (fun p : Plane => f p.1 p.2) ∧ MeasurableSet {p : Plane | V p.1 p.2} ∧
      volume (loss (E g) V) ≤ ENNReal.ofReal (1/(8*(M-5/4))) := by
  let K := 4*(M-5/4)
  have k : 0 < K := by unfold K; linarith
  have F := full k (show K*(1/K) = 1 by field_simp) u
  refine ⟨thin g (1/K),phi K,fun _ _ X => X.1,F,?_,?_,?_,?_,?_⟩
  · intro x s y t z v X Y Z _ i hx ht
    have H := F x s y t z v X Y Z i 0 hx (by push_cast; linarith)
    linarith [sq_nonneg (s-v),show cost (x-z) ≤ (x-z)^2 from min_le_left _ _]
  · intro x s y t X Y
    have H := (range_bound k X).2
    have eq : M = 5/4+K/4 := by unfold K; ring
    linarith only [eq, H, (range_bound k Y).1]
  · have mf : Measurable (fun p : Plane => fold p.1) := by
      unfold fold
      exact Measurable.ite (measurableSet_lt measurable_fst measurable_const) measurable_fst
        (measurable_fst.sub measurable_const)
    have mr : Measurable (fun p : Plane => ramp K p.2) := by
      exact measurable_const.max (measurable_const.mul (measurable_const.sub measurable_snd))
    exact ((measurable_const.mul ((measurable_const.sub measurable_snd).pow_const 2)).add
      (measurable_const.mul (mf.pow_const 2))).add mr
  · have eq : {p : Plane | thin g (1/K) p.1 p.2} =
        {p : Plane | ((0 ≤ p.2 ∧ p.2 < 1/4 ∧
          ((0 ≤ p.1 ∧ p.1 < 1/4 ∧ p.1 < p.2+1/2-g) ∨
           (0 ≤ p.1-1/2 ∧ p.1-1/2 < 1/4 ∧ p.1-1/2 < p.2+1/2-g))) ∨
          (1/4 ≤ p.2 ∧ p.2 < 3/4 ∧ 0 ≤ p.1 ∧ p.2-g ≤ p.1 ∧ p.1 < 1/2)) ∧
          (p.2 < 1/4-1/K ∨ 1/4 ≤ p.2)} := by
      ext ⟨x,s⟩
      simp only [mem_ofPred_eq,thin,E]
      constructor
      · rintro ⟨⟨a,b,v,(rfl|rfl),c,d,h⟩ | high,cut⟩
        · exact ⟨Or.inl ⟨a,b,Or.inl ⟨c,d,h⟩⟩,cut⟩
        · exact ⟨Or.inl ⟨a,b,Or.inr ⟨by linarith,by linarith,by linarith⟩⟩,cut⟩
        · exact ⟨Or.inr high,cut⟩
      · rintro ⟨⟨a,b,h | h⟩ | high,cut⟩
        · exact ⟨Or.inl ⟨a,b,x,Or.inl rfl,h⟩,cut⟩
        · exact ⟨Or.inl ⟨a,b,x-1/2,Or.inr (by ring),h⟩,cut⟩
        · exact ⟨Or.inr high,cut⟩
    rw [eq]
    simp only [ofPred_and,ofPred_or]
    repeat' first | apply MeasurableSet.inter | apply MeasurableSet.union
    all_goals first | exact measurableSet_le (by fun_prop) (by fun_prop) | exact measurableSet_lt (by fun_prop) (by fun_prop)
  · apply le_trans (area g (by positivity : 0 < 1/K))
    have h : 0 < M-5/4 := by linarith
    exact le_of_eq (congrArg ENNReal.ofReal (by unfold K; field_simp; ring))

#print axioms full
#print axioms range_bound
#print axioms area
#print axioms achieves
end
end Hinge
