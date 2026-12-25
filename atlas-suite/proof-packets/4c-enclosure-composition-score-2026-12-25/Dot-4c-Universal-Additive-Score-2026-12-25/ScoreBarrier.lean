import Lean

structure Step (α : Type) where
  x : α
  y : α
  z : α

def symX {α : Type} : List (Step α) → List α
  | [] => []
  | t::ts => t.x :: t.z :: symX ts

def symY {α : Type} : List (Step α) → List α
  | [] => []
  | t::ts => t.y :: t.y :: symY ts

def symZ {α : Type} : List (Step α) → List α
  | [] => []
  | t::ts => t.z :: t.x :: symZ ts

def score {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | x::xs => f x + score f xs

def delta {α : Type} (f : α → Int) : List (Step α) → Int
  | [] => 0
  | t::ts => f t.x + f t.z - 2*f t.y + delta f ts

theorem reversal_endpoint_scores {α : Type} (f : α → Int) (ts : List (Step α)) :
    score f (symX ts) = score f (symZ ts) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [symX, symZ, score]; omega

theorem reversal_delta_scores {α : Type} (f : α → Int) (ts : List (Step α)) :
    score f (symX ts) - score f (symY ts) = delta f ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [symX, symY, score, delta]; omega

theorem zero_delta_equal_scores {α : Type} (f : α → Int) (ts : List (Step α))
    (h : delta f ts=0) :
    score f (symX ts)=score f (symY ts) ∧ score f (symY ts)=score f (symZ ts) := by
  have h1 := reversal_endpoint_scores f ts
  have h2 := reversal_delta_scores f ts
  omega

def countScore {α : Type} [BEq α] (a : α) (x : α) : Int :=
  if x == a then 1 else 0

theorem count_score_eq {α : Type} [BEq α] (a : α) (xs : List α) :
    score (countScore a) xs = (xs.count a : Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [score, List.count_cons, countScore, Int.natCast_add]
    split <;> simp_all <;> omega

theorem balanced_histograms {α : Type} [BEq α] [LawfulBEq α]
    (ts : List (Step α)) (h : ∀ a, delta (countScore a) ts=0) :
    (symX ts).Perm (symY ts) ∧ (symY ts).Perm (symZ ts) := by
  constructor
  · apply List.perm_iff_count.mpr
    intro a
    have hh := (zero_delta_equal_scores (countScore a) ts (h a)).1
    rw [count_score_eq, count_score_eq] at hh
    omega
  · apply List.perm_iff_count.mpr
    intro a
    have hh := (zero_delta_equal_scores (countScore a) ts (h a)).2
    rw [count_score_eq, count_score_eq] at hh
    omega

def foldScore {α β : Type} (add : β → β → β) (zero : β)
    (f : α → β) : List α → β
  | [] => zero
  | x::xs => add (f x) (foldScore add zero f xs)

theorem permutation_preserves_any_commutative_score {α β : Type}
    (add : β → β → β) (zero : β) (f : α → β)
    (assoc : ∀ x y z, add (add x y) z = add x (add y z))
    (comm : ∀ x y, add x y = add y x)
    {xs ys : List α} (h : xs.Perm ys) :
    foldScore add zero f xs = foldScore add zero f ys := by
  induction h with
  | nil => rfl
  | cons x h ih => simp [foldScore, ih]
  | swap x y l =>
    simp only [foldScore]
    rw [← assoc, comm (f y) (f x), assoc]
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

theorem universal_histogram_score {α β : Type}
    [BEq α] [LawfulBEq α] (ts : List (Step α))
    (h : ∀ a, delta (countScore a) ts=0)
    (add : β → β → β) (zero : β) (f : α → β)
    (assoc : ∀ x y z, add (add x y) z = add x (add y z))
    (comm : ∀ x y, add x y = add y x) :
    foldScore add zero f (symX ts)=foldScore add zero f (symY ts) ∧
    foldScore add zero f (symY ts)=foldScore add zero f (symZ ts) := by
  have hh := balanced_histograms ts h
  exact ⟨permutation_preserves_any_commutative_score add zero f assoc comm hh.1,
    permutation_preserves_any_commutative_score add zero f assoc comm hh.2⟩

def Pointwise {α : Type} (P : α → α → α → Prop) :
    List α → List α → List α → Prop
  | [],[],[] => True
  | x::xs,y::ys,z::zs => P x y z ∧ Pointwise P xs ys zs
  | _,_,_ => False

theorem reversal_preserves_AP {α : Type}
    (P : α → α → α → Prop)
    (comm : ∀ x y z, P x y z → P z y x)
    (ts : List (Step α)) (h : ∀ t ∈ ts, P t.x t.y t.z) :
    Pointwise P (symX ts) (symY ts) (symZ ts) := by
  induction ts with
  | nil => trivial
  | cons t ts ih =>
    have ht := h t (by simp)
    exact ⟨ht, comm t.x t.y t.z ht, ih (fun u hu => h u (List.mem_cons_of_mem t hu))⟩

theorem reversal_preserves_distinct {α : Type}
    (ts : List (Step α)) (h : ∃ t ∈ ts, t.x ≠ t.z) :
    symX ts ≠ symZ ts := by
  induction ts with
  | nil => simp at h
  | cons t ts ih =>
    intro he
    simp only [symX, symZ, List.cons.injEq] at he
    obtain ⟨u, hu, hne⟩ := h
    simp only [List.mem_cons] at hu
    rcases hu with heq|hm
    · subst u
      exact hne he.1
    · exact ih ⟨u,hm,hne⟩ he.2.2

theorem highest_endpoint_positive (x y z : Int)
    (hx : 0≤x) (hz : 0≤z) (h : 2*y<x ∨ 2*y<z) :
    0 < x+z-2*y := by omega

#print axioms reversal_endpoint_scores
#print axioms reversal_delta_scores
#print axioms zero_delta_equal_scores
#print axioms balanced_histograms
#print axioms permutation_preserves_any_commutative_score
#print axioms universal_histogram_score
#print axioms reversal_preserves_AP
#print axioms reversal_preserves_distinct
#print axioms highest_endpoint_positive

theorem delta_append {α : Type} (f : α → Int) (xs ys : List (Step α)) :
    delta f (xs++ys) = delta f xs + delta f ys := by
  induction xs with
  | nil => simp [delta]
  | cons t ts ih => simp only [List.cons_append, delta, ih]; omega

theorem delta_replicate {α : Type} (f : α → Int) (t : Step α) (n : Nat) :
    delta f (List.replicate n t) = (n:Int)*(f t.x+f t.z-2*f t.y) := by
  induction n with
  | zero => simp [delta]
  | succ n ih =>
    simp only [List.replicate_succ, delta, ih]
    simp only [Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

theorem common_padding_preserves_score {α : Type} (f : α → Int) (xs ys pad : List α)
    (h : score f xs=score f ys) : score f (xs++pad)=score f (ys++pad) := by
  have app : ∀ a : List α, score f (a++pad)=score f a+score f pad := by
    intro a
    induction a with
    | nil => simp [score]
    | cons t ts ih => simp only [List.cons_append, score, ih]; omega
  rw [app, app, h]

theorem superincreasing_step (x : Int) (h : 0<x) : 2*x<3*x := by omega

#print axioms delta_append
#print axioms delta_replicate
#print axioms common_padding_preserves_score
#print axioms superincreasing_step
