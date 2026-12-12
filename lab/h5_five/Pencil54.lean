import Std

/-!
# A flag-counting certificate for a hypothetical blocker of size 54

This file proves a theorem about integer incidence data. It does not formalize
the realization of that data by affine space. For each plane we count t_i
lines with i points of the blocker, and write s for its size. An even line
is one counted by t₂ or t₄. Its incidence degree at a point of the plane
is the number of even lines through that point.

For s even, points of B have odd degree and other points have even degree.
The variables a,b,c count degrees 1,3,5 on B, and d,e,f count degrees 2,4,6
off B. Two distinct even lines meet in at most one point. For s odd, the
points outside B have odd degree. Every parallel class contains a line
whose occupancy has the parity of s.

The theorem assumes the plane moments, the degree data, the planar lower
bound 9, the singleton-pencil restriction, five planes per parallel class,
and vanishing total weight. The last restriction follows by summing over
line pencils, each of which has six planes with sizes adding to 54 + 5i.
-/

namespace Pencil54

def weight (s t₁ t₂ t₃ t₄ t₅ : Int) : Int :=
  (6*s - 59)*6*t₁ + (6*s - 64)*9*t₂ + (6*s - 69)*7*t₃
    + (6*s - 74)*0*t₄ - (6*s - 79)*7*t₅

def EvenData (s t₂ t₄ : Int) : Prop :=
  6 ≤ t₂ + t₄ ∧
  ∃ a b c d e f : Int, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e ∧ 0 ≤ f ∧
    a+b+c = s ∧ a+3*b+5*c = 2*t₂+4*t₄ ∧ 2*d+4*e+6*f = 3*t₂+t₄ ∧
    6*b+20*c+2*d+12*e+30*f ≤ (t₂+t₄)*(t₂+t₄-1)

def OddData (s t₂ t₄ : Int) : Prop :=
  6 ≤ 30-t₂-t₄ ∧ 25-s ≤ 3*t₂+t₄

theorem evenPairs {s t₂ t₄ : Int} (h : EvenData s t₂ t₄) :
    6 ≤ t₂+t₄ ∧ 9*t₂+13*t₄-3*s ≤ (t₂+t₄)*(t₂+t₄-1) := by
  obtain ⟨hp,a,b,c,d,e,f,ha,hb,hc,hd,he,hf,hs,hon,hoff,hpairs⟩ := h
  refine ⟨hp, ?_⟩
  omega

/-- A blocker of size at most eight could be extended to size eight.
There would be no full line (its four parallels also need points).
Three distinct 4-lines would already cover at least 12-3 = 9 points. -/
theorem excludeEight (u v w x : Int) (h4 : x ≤ 2)
    (lines : u+v+w+x = 30) (incidence : u+2*v+3*w+4*x = 48)
    (pairs : 2*v+6*w+12*x = 56) (degrees : EvenData 8 v x) : False := by
  obtain ⟨hl,hp⟩ := evenPairs degrees
  have h6 : v+x = 6 := by omega
  rw [h6] at hp
  omega

structure Plane where
  s : Int
  t₁ : Int
  t₂ : Int
  t₃ : Int
  t₄ : Int
  t₅ : Int
  lower : 9 ≤ s
  counts : 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ 0 ≤ t₃ ∧ 0 ≤ t₄ ∧ 0 ≤ t₅
  lines : t₁+t₂+t₃+t₄+t₅ = 30
  incidence : t₁+2*t₂+3*t₃+4*t₄+5*t₅ = 6*s
  pairs : 2*t₂+6*t₃+12*t₄+20*t₅ = s*(s-1)
  even : s%2 = 0 → EvenData s t₂ t₄
  odd : s%2 = 1 → OddData s t₂ t₄
  singleton : 0 < t₁ → s+5*9 ≤ 54+5

def Plane.W (p : Plane) : Int := weight p.s p.t₁ p.t₂ p.t₃ p.t₄ p.t₅

/-- Linear lower envelope with three exceptions near the top. -/
def envelope (s w : Int) : Prop :=
  9 ≤ s ∧ s ≤ 15 ∧
  (s ≤ 12 → 945*(s-9) - 1650 ≤ w) ∧
  (s = 13 → 2121 ≤ w) ∧ (s = 14 → 2835 ≤ w) ∧ (s = 15 → 3770 ≤ w)

set_option maxHeartbeats 2000000 in
theorem localBound (p : Plane) (hu : p.s ≤ 15) : envelope p.s p.W := by
  rcases p with ⟨s,u,v,w,x,y,hl,hn,ht,hf,hp,he,ho,h1⟩
  change s ≤ 15 at hu
  change envelope s (weight s u v w x y)
  have hE : s%2=0 → 6 ≤ v+x ∧ (v+x = 8 → 9*v+13*x-3*s ≤ 56) := by
    intro h
    obtain ⟨hl',hp'⟩ := evenPairs (he h)
    refine ⟨hl', ?_⟩
    intro h8
    rw [h8] at hp'
    omega
  clear he
  unfold OddData at ho
  have hs : s=9 ∨ s=10 ∨ s=11 ∨ s=12 ∨ s=13 ∨ s=14 ∨ s=15 := by omega
  rcases hs with h|h|h|h|h|h|h
  all_goals
    subst s
    simp [envelope, weight] at *
    first
    | omega
    | have casesY : y = 0 ∨ y = 1 ∨ 2 ≤ y := by omega
      rcases casesY with hy|hy|hy <;> omega

structure Parallel where
  a : Plane
  b : Plane
  c : Plane
  d : Plane
  e : Plane
  total : a.s+b.s+c.s+d.s+e.s = 54

def Parallel.W (p : Parallel) : Int := p.a.W+p.b.W+p.c.W+p.d.W+p.e.W

def Parallel.large (p : Parallel) : Prop :=
  16 ≤ p.a.s ∨ 16 ≤ p.b.s ∨ 16 ≤ p.c.s ∨ 16 ≤ p.d.s ∨ 16 ≤ p.e.s

/-- The first four lower bounds lie on a common affine minorant.
At excesses 4, 5, 6 it incurs losses of at most 9, 240, 250. -/
def allowance (x d : Int) : Prop :=
  0 ≤ x ∧ d ≤ 250 ∧ (x ≤ 5 → d ≤ 240) ∧ (x ≤ 4 → d ≤ 9) ∧ (x ≤ 3 → d ≤ 0)

theorem loss (p : Plane) (h : p.s ≤ 15) :
    allowance (p.s-9) (945*(p.s-9)-1650-p.W) := by
  have hb := localBound p h
  unfold envelope at hb
  unfold allowance
  omega

theorem combine {x y u v : Int} (a : allowance x u) (b : allowance y v)
    (h : x+y ≤ 9) : allowance (x+y) (u+v) := by
  unfold allowance at *
  omega

theorem classBound (p : Parallel) (h : ¬p.large) : 5 ≤ p.W := by
  unfold Parallel.large at h
  have hs := p.total
  have la := p.a.lower
  have lb := p.b.lower
  have lc := p.c.lower
  have ld := p.d.lower
  have le := p.e.lower
  have ab := combine (loss p.a (by omega)) (loss p.b (by omega)) (by omega)
  have abc := combine ab (loss p.c (by omega)) (by omega)
  have abcd := combine abc (loss p.d (by omega)) (by omega)
  have allLoss := (combine abcd (loss p.e (by omega)) (by omega)).2.1
  unfold Parallel.W
  omega

theorem largePlane (classes : List Parallel) (hne : classes ≠ [])
    (balance : (classes.map Parallel.W).sum = 0) :
    ∃ p ∈ classes, p.large := by
  apply Classical.byContradiction
  intro h
  have pos : ∀ L : List Parallel, (∀ p ∈ L, ¬p.large) →
      5 * (L.length : Int) ≤ (L.map Parallel.W).sum := by
    intro L
    induction L with
    | nil => simp
    | cons a tail ih =>
      intro hn
      have ha := classBound a (hn a (by simp))
      have ht := ih (fun p hp => hn p (List.mem_cons_of_mem _ hp))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add,
        Int.natCast_one]
      omega
  have hh := pos classes (fun p hp hl => h ⟨p,hp,hl⟩)
  have hlen : 0 < classes.length := by
    cases classes with
    | nil => contradiction
    | cons => simp
  omega

/-- Integer flag contributions for one line of occupancy i.
The coefficient k is allowed to be arbitrary for this cancellation. -/
structure Pencil where
  i : Int
  k : Int
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  f : Int
  total : a+b+c+d+e+f = 54+5*i

def Pencil.W (p : Pencil) : Int :=
  (6*p.a-54-5*p.i)*p.k + (6*p.b-54-5*p.i)*p.k +
  (6*p.c-54-5*p.i)*p.k + (6*p.d-54-5*p.i)*p.k +
  (6*p.e-54-5*p.i)*p.k + (6*p.f-54-5*p.i)*p.k

theorem cancel (p : Pencil) : p.W = 0 := by
  have h := p.total
  unfold Pencil.W
  simp only [← Int.add_mul]
  apply Int.mul_eq_zero.mpr
  left
  omega

theorem cancelAll (ps : List Pencil) : (ps.map Pencil.W).sum = 0 := by
  induction ps with
  | nil => rfl
  | cons p rest ih => simp [cancel, ih]

/-- The flag double count is supplied as an equality of its two
enumerations, one by parallel classes and one by line pencils. -/
theorem fromFlags (classes : List Parallel) (hne : classes ≠ [])
    (pencils : List Pencil)
    (flags : (classes.map Parallel.W).sum = (pencils.map Pencil.W).sum) :
    ∃ p ∈ classes, p.large :=
  largePlane classes hne (flags.trans (cancelAll pencils))

/-- The only possible size profiles after sorting the large class. -/
theorem fourCases (a b c d e : Int)
    (lo : 9 ≤ a) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) (de : d ≤ e)
    (hi : 16 ≤ e) (tot : a+b+c+d+e = 54) :
    a = 9 ∧ b = 9 ∧ ((c = 9 ∧ d = 9 ∧ e = 18) ∨
      (c = 9 ∧ d = 10 ∧ e = 17) ∨ (c = 9 ∧ d = 11 ∧ e = 16) ∨
      (c = 10 ∧ d = 10 ∧ e = 16)) := by
  omega

#print axioms excludeEight
#print axioms largePlane
#print axioms fromFlags
#print axioms fourCases

end Pencil54
