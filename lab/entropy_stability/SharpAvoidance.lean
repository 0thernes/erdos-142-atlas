/- SPDX-License-Identifier: Apache-2.0 -/
import Std

/-!
# Sharp avoidance bounds and the distance to maximum degree one

Alexander Stephen Donahue, Erdős 142 Atlas. AI-assisted formalization.
Lean 4.35.0. Main statements are Rigidity.classification, Rigidity.fair,
Stability.optimal_AP, HostPair.induced_edges and Rigidity.triples_test.
-/

/-! ## 1. Association -/
/-!
# Positive association and edge avoidance on the Boolean cube

All counts use a uniform n-dimensional bit cube. Coordinates start at zero.
The two-event inequality is the finite fair-bit case of Harris's inequality.
The proof uses induction on the first bit and exact natural arithmetic.
-/

namespace Association

abbrev Word := List Bool
abbrev Event := Word → Bool

def bit (w : Word) (i : Nat) : Bool := w[i]?.getD false

def Below (x y : Word) : Prop :=
  x.length = y.length ∧ ∀ i : Nat, bit x i = true → bit y i = true

def Decreasing (f : Event) : Prop :=
  ∀ x y, Below x y → f y = true → f x = true

def meet (f g : Event) (w : Word) := f w && g w
def allEvents (es : List Event) (w : Word) := es.all (fun f => f w)
def sectionAt (b : Bool) (f : Event) (w : Word) := f (b :: w)

def count : Nat → Event → Nat
  | 0, f => if f [] then 1 else 0
  | n+1, f => count n (sectionAt false f) + count n (sectionAt true f)

def product (n : Nat) (es : List Event) := (es.map (count n)).prod

def containsEdge (e : List Nat) (w : Word) := e.all (bit w)
def avoids (e : List Nat) (w : Word) := !(containsEdge e w)

theorem bit_zero (b : Bool) (w : Word) : bit (b :: w) 0 = b := rfl

theorem bit_succ (b : Bool) (w : Word) (i : Nat) :
    bit (b :: w) (i+1) = bit w i := by simp [bit]

theorem below_cons {x y : Word} {a b : Bool} (h : Below x y)
    (hab : a = true → b = true) : Below (a :: x) (b :: y) := by
  refine ⟨by simp [h.1], ?_⟩
  intro i
  cases i with
  | zero => exact hab
  | succ i => simpa only [bit_succ] using h.2 i

theorem section_decreasing {f : Event} (h : Decreasing f) (b : Bool) :
    Decreasing (sectionAt b f) :=
  fun _ _ hb => h _ _ (below_cons hb (fun he => he))

theorem all_decreasing (es : List Event) (h : ∀ f ∈ es, Decreasing f) :
    Decreasing (allEvents es) := by
  intro x y hb hy
  unfold allEvents at *
  exact List.all_eq_true.mpr fun f hf =>
    h f hf x y hb (List.all_eq_true.mp hy f hf)

theorem avoids_decreasing (e : List Nat) : Decreasing (avoids e) := by
  intro x y hb hy
  by_cases h : containsEdge e x = true
  · have ht : containsEdge e y = true :=
      List.all_eq_true.mpr fun i hi => hb.2 i (List.all_eq_true.mp h i hi)
    simp [avoids, ht] at hy
  · simp [avoids, h]

theorem count_mono (n : Nat) (f g : Event) (h : ∀ w, f w = true → g w = true) :
    count n f ≤ count n g := by
  induction n generalizing f g with
  | zero =>
    have := h []
    simp only [count]
    split <;> split <;> grind
  | succ n ih =>
    rw [count, count]
    exact Nat.add_le_add
      (ih _ _ (fun w => h (false :: w))) (ih _ _ (fun w => h (true :: w)))

theorem ordered_sections (n : Nat) (f : Event) (h : Decreasing f) :
    count n (sectionAt true f) ≤ count n (sectionAt false f) := by
  apply count_mono
  intro w
  exact h (false :: w) (true :: w)
    (below_cons ⟨rfl, fun _ hi => hi⟩ (fun _ => rfl))

theorem count_true (n : Nat) : count n (fun _ => true) = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change count n (fun _ => true) + count n (fun _ => true) = 2^(n+1)
    rw [ih, Nat.pow_succ, Nat.mul_two]

theorem count_false (n : Nat) : count n (fun _ => false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change count n (fun _ => false) + count n (fun _ => false) = 0
    rw [ih]

theorem count_complement (n : Nat) (f : Event) :
    count n f + count n (fun w => !(f w)) = 2^n := by
  induction n generalizing f with
  | zero => cases h : f [] <;> simp [count, h]
  | succ n ih =>
    have lo := ih (sectionAt false f)
    have hi := ih (sectionAt true f)
    rw [count, count, Nat.pow_succ]
    change count n (sectionAt false f) + count n (sectionAt true f) +
      (count n (fun w => !(sectionAt false f w)) + count n (fun w => !(sectionAt true f w))) = 2^n * 2
    omega

private theorem rearrange {a b c d : Nat} (h : b ≤ a) (g : d ≤ c) :
    (a+b)*(c+d) ≤ 2*(a*c+b*d) := by
  obtain ⟨x, ex⟩ := Nat.le.dest h
  obtain ⟨y, ey⟩ := Nat.le.dest g
  have eq : 2*(a*c+b*d) = (a+b)*(c+d) + x*y := by
    rw [← ex, ← ey]
    grind
  rw [eq]
  exact Nat.le_add_right _ _

/-- Harris's inequality for two decreasing events, with denominators cleared. -/
theorem harris (n : Nat) (f g : Event) (hf : Decreasing f) (hg : Decreasing g) :
    count n f * count n g ≤ 2^n * count n (meet f g) := by
  induction n generalizing f g with
  | zero => cases h : f [] <;> cases k : g [] <;> simp [count, meet, h, k]
  | succ n ih =>
    have lo := ih _ _ (section_decreasing hf false) (section_decreasing hg false)
    have hi := ih _ _ (section_decreasing hf true) (section_decreasing hg true)
    have add := Nat.add_le_add lo hi
    rw [← Nat.mul_add] at add
    have pair := rearrange (ordered_sections n f hf) (ordered_sections n g hg)
    rw [count, count, count, Nat.pow_succ, Nat.mul_comm (2^n) 2, Nat.mul_assoc]
    exact Nat.le_trans pair (Nat.mul_le_mul_left 2 add)

/-- Positive association for any finite family, including the empty family. -/
theorem product_bound (n : Nat) (es : List Event) (h : ∀ f ∈ es, Decreasing f) :
    2^n * product n es ≤ (2^n)^es.length * count n (allEvents es) := by
  induction es with
  | nil =>
    change 2^n * 1 ≤ (2^n)^0 * count n (fun _ => true)
    simp [count_true]
  | cons f es ih =>
    have tail : ∀ g ∈ es, Decreasing g := fun g hg => h g (by simp [hg])
    have ha := harris n f (allEvents es) (h f (by simp)) (all_decreasing es tail)
    change 2^n * (count n f * product n es) ≤
      (2^n)^(es.length+1) * count n (meet f (allEvents es))
    calc
      _ = count n f * (2^n * product n es) := by ac_rfl
      _ ≤ count n f * ((2^n)^es.length * count n (allEvents es)) :=
        Nat.mul_le_mul_left _ (ih tail)
      _ = (2^n)^es.length * (count n f * count n (allEvents es)) := by ac_rfl
      _ ≤ (2^n)^es.length * (2^n * count n (meet f (allEvents es))) :=
        Nat.mul_le_mul_left _ ha
      _ = _ := by rw [Nat.pow_succ, Nat.mul_assoc]

/-- Remove coordinate zero from a constraint and re-index the tail. -/
def shift (e : List Nat) := (e.erase 0).map Nat.pred

private theorem pred_nodup {e : List Nat} (nd : e.Nodup) (nz : 0 ∉ e) :
    (e.map Nat.pred).Nodup := by
  induction e with
  | nil => simp
  | cons i is ih =>
    obtain ⟨ni, tail⟩ := List.nodup_cons.mp nd
    have hi : 0 ≠ i := fun eq => nz (by simp [eq])
    have hz : 0 ∉ is := fun h => nz (by simp [h])
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih tail hz⟩
    intro h
    obtain ⟨j, hj, eq⟩ := List.mem_map.mp h
    have hj0 : 0 ≠ j := fun he => hz (he ▸ hj)
    simp only [Nat.pred_eq_sub_one] at eq
    have same : j = i := by omega
    exact ni (same ▸ hj)

theorem shift_nodup {e : List Nat} (nd : e.Nodup) : (shift e).Nodup :=
  pred_nodup (nd.erase 0) nd.not_mem_erase

theorem shift_mem {i : Nat} {e : List Nat} (nd : e.Nodup) :
    i ∈ shift e ↔ i+1 ∈ e := by
  unfold shift
  rw [List.mem_map]
  constructor
  · rintro ⟨j, hj, eq⟩
    obtain ⟨nz, mem⟩ := nd.mem_erase_iff.mp hj
    simp only [Nat.pred_eq_sub_one] at eq
    have h : j = i+1 := by omega
    exact h ▸ mem
  · intro h
    exact ⟨i+1, nd.mem_erase_iff.mpr ⟨by omega, h⟩, rfl⟩

theorem shift_limit {n : Nat} {e : List Nat} (nd : e.Nodup) (lim : ∀ i ∈ e, i < n+1) :
    ∀ i ∈ shift e, i < n := fun i hi => Nat.lt_of_succ_lt_succ (lim (i+1) ((shift_mem nd).mp hi))

theorem contains_tail (e : List Nat) (nd : e.Nodup) (b : Bool)
    (ok : 0 ∈ e → b = true) :
    sectionAt b (containsEdge e) = containsEdge (shift e) := by
  funext w
  apply Bool.eq_iff_iff.mpr
  change e.all (bit (b :: w)) = true ↔ (shift e).all (bit w) = true
  rw [List.all_eq_true, List.all_eq_true]
  constructor
  · intro h i hi
    simpa only [bit_succ] using h (i+1) ((shift_mem nd).mp hi)
  · intro h i hi
    cases i with
    | zero => exact ok hi
    | succ i => rw [bit_succ]; exact h i ((shift_mem nd).mpr hi)

theorem contains_zero_false (e : List Nat) (hz : 0 ∈ e) :
    sectionAt false (containsEdge e) = fun _ => false := by
  funext w
  apply Bool.eq_false_iff.mpr
  intro h
  have ht : bit (false :: w) 0 = true := List.all_eq_true.mp h 0 hz
  contradiction

/-- A conjunction of r distinct coordinates has probability exactly 2^(-r). -/
theorem count_contains (n : Nat) (e : List Nat) (nd : e.Nodup)
    (lim : ∀ i ∈ e, i < n) :
    count n (containsEdge e) * 2^e.length = 2^n := by
  induction n generalizing e with
  | zero =>
    cases e with
    | nil => rfl
    | cons i is => have := lim i (by simp); omega
  | succ n ih =>
    have tail := ih (shift e) (shift_nodup nd) (shift_limit nd lim)
    rw [count, contains_tail e nd true (fun _ => rfl)]
    by_cases hz : 0 ∈ e
    · have len : e.length = (shift e).length + 1 := by
        have pos := List.length_pos_of_mem hz
        simp only [shift, List.length_map, List.length_erase_of_mem hz]
        omega
      rw [contains_zero_false e hz, count_false, Nat.zero_add, len,
          Nat.pow_succ, ← Nat.mul_assoc, tail, Nat.pow_succ]
    · have len : e.length = (shift e).length := by simp [shift, List.erase_of_not_mem hz]
      rw [contains_tail e nd false (fun h => (hz h).elim), len, Nat.add_mul, tail,
        Nat.pow_succ, Nat.mul_two]

theorem count_avoids (n : Nat) (e : List Nat) (nd : e.Nodup)
    (lim : ∀ i ∈ e, i < n) :
    count n (avoids e) * 2^e.length = 2^n * (2^e.length - 1) := by
  have eq : count n (containsEdge e) + count n (avoids e) = 2^n :=
    count_complement n (containsEdge e)
  have prod := congrArg (fun x => x * 2^e.length) eq
  change (count n (containsEdge e) + count n (avoids e)) * 2^e.length = 2^n * 2^e.length at prod
  rw [Nat.add_mul, count_contains n e nd lim] at prod
  rw [Nat.mul_sub, Nat.mul_one]
  omega

/-- Explicit finite cube, listed exactly once per word. -/
def cube : Nat → List Word
  | 0 => [[]]
  | n+1 => (cube n).map (List.cons false) ++ (cube n).map (List.cons true)

theorem mem_cube (n : Nat) (w : Word) : w ∈ cube n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [cube]
  | succ n ih =>
    cases w with
    | nil => simp [cube]
    | cons b w => cases b <;> simp [cube, ih]

theorem cube_nodup (n : Nat) : (cube n).Nodup := by
  induction n with
  | zero => simp [cube]
  | succ n ih =>
    have h (b : Bool) : ((cube n).map (List.cons b)).Nodup := by
      apply List.Pairwise.map (List.cons b) _ ih
      intro x y ne eq
      exact ne (List.cons.inj eq).2
    rw [cube, List.nodup_append]
    refine ⟨h false, h true, ?_⟩
    intro x hx y hy
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
    simp

theorem cube_length (n : Nat) : (cube n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cube, ih, Nat.pow_succ, Nat.mul_two]

theorem count_eq_filter (n : Nat) (f : Event) :
    count n f = ((cube n).filter f).length := by
  induction n generalizing f with
  | zero => cases h : f [] <;> simp [count, cube, h]
  | succ n ih =>
    rw [count, ih, ih, cube, List.filter_append, List.filter_map,
      List.filter_map, List.length_append, List.length_map, List.length_map]
    rfl

/-- Simultaneous avoidance, for arbitrary edge families including duplicates. -/
theorem avoidance_product (n : Nat) (edges : List (List Nat)) :
    2^n * product n (edges.map avoids) ≤
    (2^n)^edges.length * count n (allEvents (edges.map avoids)) := by
  rw [← List.length_map (f := avoids) (as := edges)]
  apply product_bound
  intro f hf
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hf
  exact avoids_decreasing e


/-- The opposite monotonicity convention, by reversing every bit. -/
def Increasing (f : Event) : Prop :=
  ∀ x y, Below x y → f x = true → f y = true

def flipBits (w : Word) : Word := w.map Bool.not
def dual (f : Event) (w : Word) := f (flipBits w)

theorem below_flip {x y : Word} (h : Below x y) : Below (flipBits y) (flipBits x) := by
  induction x generalizing y with
  | nil =>
    have he : y = [] := by simpa using h.1.symm
    subst y
    exact ⟨rfl, fun _ e => e⟩
  | cons a x ih =>
    cases y with
    | nil => have := h.1; simp at this
    | cons b y =>
      have ht : Below x y := by
        refine ⟨by simpa using h.1, ?_⟩
        intro i
        simpa only [bit_succ] using h.2 (i+1)
      change Below ((!b) :: flipBits y) ((!a) :: flipBits x)
      apply below_cons (ih ht)
      have hab : a = true → b = true := h.2 0
      cases a <;> cases b <;> simp_all

theorem dual_decreasing {f : Event} (hf : Increasing f) : Decreasing (dual f) :=
  fun _ _ h => hf _ _ (below_flip h)

theorem count_dual (n : Nat) (f : Event) : count n (dual f) = count n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    change count n (dual (sectionAt true f)) + count n (dual (sectionAt false f)) =
      count n (sectionAt false f) + count n (sectionAt true f)
    rw [ih, ih, Nat.add_comm]

theorem harris_increasing (n : Nat) (f g : Event) (hf : Increasing f) (hg : Increasing g) :
    count n f * count n g ≤ 2^n * count n (meet f g) := by
  have h := harris n _ _ (dual_decreasing hf) (dual_decreasing hg)
  change count n (dual f) * count n (dual g) ≤ 2^n * count n (dual (meet f g)) at h
  simpa only [count_dual] using h

theorem product_bound_increasing (n : Nat) (es : List Event) (h : ∀ f ∈ es, Increasing f) :
    2^n * product n es ≤ (2^n)^es.length * count n (allEvents es) := by
  have hd : ∀ f ∈ es.map dual, Decreasing f := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    exact dual_decreasing (h g hg)
  have eq : allEvents (es.map dual) = dual (allEvents es) := by
    funext w
    simp [allEvents, List.all_map, Function.comp_def, dual]
  have he : product n (es.map dual) = product n es := by
    simp [product, List.map_map, Function.comp_def, count_dual]
  simpa only [eq, he, List.length_map, count_dual] using product_bound n (es.map dual) hd

#print axioms harris_increasing
#print axioms product_bound_increasing
#print axioms harris
#print axioms product_bound
#print axioms count_contains
#print axioms count_avoids
#print axioms cube_nodup
#print axioms count_eq_filter
#print axioms avoidance_product
end Association

/-! ## 2. Bias -/
/-!
# Positive association for rational Bernoulli weights

A true bit contributes weight a and a false bit contributes b. All results
below use integer weights. For a+b positive the normalizer is (a+b)^n and
each true bit has probability a/(a+b). No division is used in the proofs.
-/

namespace Bias
open Association

def count (a b : Nat) : Nat → Event → Nat
  | 0, f => if f [] then 1 else 0
  | n+1, f => b * count a b n (sectionAt false f) + a * count a b n (sectionAt true f)

def product (a b n : Nat) (es : List Event) := (es.map (count a b n)).prod

theorem count_mono (a b n : Nat) (f g : Event) (h : ∀ w, f w = true → g w = true) :
    count a b n f ≤ count a b n g := by
  induction n generalizing f g with
  | zero =>
    have := h []
    simp only [count]
    split <;> split <;> grind
  | succ n ih =>
    rw [count, count]
    exact Nat.add_le_add
      (Nat.mul_le_mul_left b (ih _ _ (fun w => h (false :: w))))
      (Nat.mul_le_mul_left a (ih _ _ (fun w => h (true :: w))))

theorem ordered_sections (a b n : Nat) (f : Event) (h : Decreasing f) :
    count a b n (sectionAt true f) ≤ count a b n (sectionAt false f) := by
  apply count_mono
  intro w
  exact h (false :: w) (true :: w)
    (below_cons ⟨rfl, fun _ hi => hi⟩ (fun _ => rfl))

theorem count_true (a b n : Nat) : count a b n (fun _ => true) = (a+b)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change b * count a b n (fun _ => true) + a * count a b n (fun _ => true) = (a+b)^(n+1)
    rw [ih, Nat.pow_succ, ← Nat.add_mul, Nat.add_comm b a, Nat.mul_comm]

theorem count_false (a b n : Nat) : count a b n (fun _ => false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change b * count a b n (fun _ => false) + a * count a b n (fun _ => false) = 0
    simp [ih]

theorem count_complement (a b n : Nat) (f : Event) :
    count a b n f + count a b n (fun w => !(f w)) = (a+b)^n := by
  induction n generalizing f with
  | zero => cases h : f [] <;> simp [count, h]
  | succ n ih =>
    have lo := congrArg (fun z => b*z) (ih (sectionAt false f))
    have hi := congrArg (fun z => a*z) (ih (sectionAt true f))
    rw [count, count, Nat.pow_succ]
    change b * count a b n (sectionAt false f) + a * count a b n (sectionAt true f) +
      (b * count a b n (fun w => !(sectionAt false f w)) +
       a * count a b n (fun w => !(sectionAt true f w))) = (a+b)^n * (a+b)
    simp only [Nat.mul_add] at lo hi
    rw [Nat.mul_comm ((a+b)^n), Nat.add_mul]
    omega

private theorem rearrange (a b : Nat) {u v x y : Nat} (h : v ≤ u) (g : y ≤ x) :
    (b*u+a*v)*(b*x+a*y) ≤ (a+b)*(b*(u*x)+a*(v*y)) := by
  obtain ⟨r, er⟩ := Nat.le.dest h
  obtain ⟨s, es⟩ := Nat.le.dest g
  have eq : (a+b)*(b*(u*x)+a*(v*y)) =
      (b*u+a*v)*(b*x+a*y) + a*b*r*s := by
    rw [← er, ← es]
    grind
  rw [eq]
  exact Nat.le_add_right _ _

/-- Weighted Harris inequality for two decreasing events. -/
theorem harris (a b n : Nat) (f g : Event) (hf : Decreasing f) (hg : Decreasing g) :
    count a b n f * count a b n g ≤ (a+b)^n * count a b n (meet f g) := by
  induction n generalizing f g with
  | zero => cases h : f [] <;> cases k : g [] <;> simp [count, meet, h, k]
  | succ n ih =>
    have lo := ih _ _ (section_decreasing hf false) (section_decreasing hg false)
    have hi := ih _ _ (section_decreasing hf true) (section_decreasing hg true)
    have add := Nat.add_le_add (Nat.mul_le_mul_left b lo) (Nat.mul_le_mul_left a hi)
    rw [Nat.mul_left_comm b ((a+b)^n), Nat.mul_left_comm a ((a+b)^n), ← Nat.mul_add] at add
    have pair := rearrange a b (ordered_sections a b n f hf) (ordered_sections a b n g hg)
    rw [count, count, count, Nat.pow_succ, Nat.mul_comm ((a+b)^n) (a+b), Nat.mul_assoc]
    exact Nat.le_trans pair (Nat.mul_le_mul_left (a+b) add)

/-- Simultaneous positive association, with no positivity assumptions. -/
theorem product_bound (a b n : Nat) (es : List Event) (h : ∀ f ∈ es, Decreasing f) :
    (a+b)^n * product a b n es ≤ ((a+b)^n)^es.length * count a b n (allEvents es) := by
  induction es with
  | nil =>
    change (a+b)^n * 1 ≤ ((a+b)^n)^0 * count a b n (fun _ => true)
    simp [count_true]
  | cons f es ih =>
    have tail : ∀ g ∈ es, Decreasing g := fun g hg => h g (by simp [hg])
    have ha := harris a b n f (allEvents es) (h f (by simp)) (all_decreasing es tail)
    change (a+b)^n * (count a b n f * product a b n es) ≤
      ((a+b)^n)^(es.length+1) * count a b n (meet f (allEvents es))
    calc
      _ = count a b n f * ((a+b)^n * product a b n es) := by ac_rfl
      _ ≤ count a b n f * (((a+b)^n)^es.length * count a b n (allEvents es)) :=
        Nat.mul_le_mul_left _ (ih tail)
      _ = ((a+b)^n)^es.length * (count a b n f * count a b n (allEvents es)) := by ac_rfl
      _ ≤ ((a+b)^n)^es.length * ((a+b)^n * count a b n (meet f (allEvents es))) :=
        Nat.mul_le_mul_left _ ha
      _ = _ := by rw [Nat.pow_succ, Nat.mul_assoc]

theorem inclusion_exclusion (a b n : Nat) (f g : Event) :
    count a b n (meet (fun w => !(f w)) (fun w => !(g w))) +
      count a b n f + count a b n g = (a+b)^n + count a b n (meet f g) := by
  induction n generalizing f g with
  | zero => cases hf : f [] <;> cases hg : g [] <;> simp [count, meet, hf, hg]
  | succ n ih =>
    have step (u : Bool) :
        count a b n (sectionAt u (meet (fun w => !(f w)) (fun w => !(g w)))) +
        count a b n (sectionAt u f) + count a b n (sectionAt u g) =
        (a+b)^n + count a b n (sectionAt u (meet f g)) := ih (sectionAt u f) (sectionAt u g)
    have lo := congrArg (fun z => b*z) (step false)
    have hi := congrArg (fun z => a*z) (step true)
    simp only [Nat.mul_add] at lo hi
    simp only [count, Nat.pow_succ]
    rw [Nat.mul_comm ((a+b)^n), Nat.add_mul]
    omega

theorem count_contains (a b n : Nat) (e : List Nat) (nd : e.Nodup)
    (lim : ∀ i ∈ e, i < n) :
    (a+b)^e.length * count a b n (containsEdge e) = (a+b)^n * a^e.length := by
  induction n generalizing e with
  | zero =>
    cases e with
    | nil => rfl
    | cons i is => have := lim i (by simp); omega
  | succ n ih =>
    have tail := ih (shift e) (shift_nodup nd) (shift_limit nd lim)
    rw [count, contains_tail e nd true (fun _ => rfl)]
    by_cases hz : 0 ∈ e
    · have len : e.length = (shift e).length + 1 := by
        have pos := List.length_pos_of_mem hz
        simp only [shift, List.length_map, List.length_erase_of_mem hz]
        omega
      rw [contains_zero_false e hz, count_false, Nat.mul_zero, Nat.zero_add, len]
      simp only [Nat.pow_succ]
      calc
        _ = ((a+b)^(shift e).length * count a b n (containsEdge (shift e))) *
          ((a+b)*a) := by ac_rfl
        _ = _ := by rw [tail]; ac_rfl
    · have len : e.length = (shift e).length := by simp [shift, List.erase_of_not_mem hz]
      rw [contains_tail e nd false (fun h => (hz h).elim), len, ← Nat.add_mul,
        Nat.add_comm b a, Nat.pow_succ]
      calc
        _ = ((a+b)^(shift e).length * count a b n (containsEdge (shift e))) *
          (a+b) := by ac_rfl
        _ = _ := by rw [tail]; ac_rfl

theorem count_avoids (a b n : Nat) (e : List Nat) (nd : e.Nodup)
    (lim : ∀ i ∈ e, i < n) :
    (a+b)^e.length * count a b n (avoids e) = (a+b)^n * ((a+b)^e.length - a^e.length) := by
  have eq : count a b n (containsEdge e) + count a b n (avoids e) = (a+b)^n :=
    count_complement a b n (containsEdge e)
  have prod := congrArg (fun x => (a+b)^e.length * x) eq
  change (a+b)^e.length * (count a b n (containsEdge e) + count a b n (avoids e)) =
    (a+b)^e.length * (a+b)^n at prod
  rw [Nat.mul_add, count_contains a b n e nd lim, Nat.mul_comm ((a+b)^e.length) ((a+b)^n)] at prod
  rw [Nat.mul_sub]
  omega


/-- Point mass before normalization, with one factor per bit. -/
def weight (a b : Nat) : Word → Nat
  | [] => 1
  | u :: w => (if u then a else b) * weight a b w

private theorem prepend_sum (a b : Nat) (u : Bool) (ws : List Word) :
    ((ws.map (List.cons u)).map (weight a b)).sum =
      (if u then a else b) * (ws.map (weight a b)).sum := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons, List.sum_cons, weight, ih, Nat.mul_add]

/-- The recursion is exactly the sum over distinct satisfying cube points. -/
theorem count_eq_weight_sum (a b n : Nat) (f : Event) :
    count a b n f = (((cube n).filter f).map (weight a b)).sum := by
  induction n generalizing f with
  | zero => cases h : f [] <;> simp [count, cube, h, weight]
  | succ n ih =>
    rw [count, ih, ih, cube, List.filter_append, List.filter_map,
      List.filter_map, List.map_append, List.sum_append, prepend_sum, prepend_sum]
    rfl

theorem fair_count (n : Nat) (f : Event) :
    count 1 1 n f = Association.count n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [count, Association.count, ih, Nat.one_mul]

#print axioms count_eq_weight_sum
#print axioms fair_count
#print axioms harris
#print axioms product_bound
#print axioms count_contains
#print axioms count_avoids
#print axioms inclusion_exclusion
end Bias

/-! ## 3. PairBound -/
/-!
# Harris with intersecting edge pairs

Edges use zero-based, distinct vertex indices. Edge occurrences may be
repeated. No independence is assumed between the blocks in the partition.
The exact two-edge factor records the cardinality of the intersection.
-/

set_option autoImplicit false
namespace PairBound
open Association

abbrev Edge := List Nat

def Good (n k : Nat) (e : Edge) : Prop :=
  e.Nodup ∧ (∀ i ∈ e, i < n) ∧ e.length = k

def overlap (a b : Edge) : Nat :=
  (b.filter (fun i => decide (i ∈ a))).length

def independent (es : List Edge) : Event := allEvents (es.map avoids)

def joined (ps : List (Edge × Edge)) (es : List Edge) : List Edge :=
  ps.flatMap (fun p => [p.1, p.2]) ++ es

theorem joined_length (ps : List (Edge × Edge)) (es : List Edge) :
    (joined ps es).length = es.length + 2 * ps.length := by
  induction ps with
  | nil => simp [joined]
  | cons p ps ih =>
    rw [show joined (p :: ps) es = p.1 :: p.2 :: joined ps es by simp [joined]]
    simp only [List.length_cons, ih]
    omega

private def merged (a b : Edge) : Edge :=
  a ++ b.filter (fun i => decide (i ∉ a))

private theorem merged_length (a b : Edge) :
    (merged a b).length + overlap a b = a.length + b.length := by
  unfold merged overlap
  rw [List.length_append]
  induction b with
  | nil => simp
  | cons i b ih =>
    by_cases hi : i ∈ a
    · simp [hi] at ih ⊢ <;> omega
    · simp [hi] at ih ⊢ <;> omega

private theorem merged_nodup (a b : Edge) (ha : a.Nodup) (hb : b.Nodup) :
    (merged a b).Nodup := by
  refine List.nodup_append.mpr ⟨ha, ?_, ?_⟩
  · exact hb.sublist List.filter_sublist
  · intro i hi j hj hij
    have hnot := of_decide_eq_true (List.mem_filter.mp hj).2
    exact hnot (hij ▸ hi)

private theorem merged_limit (n : Nat) (a b : Edge)
    (ha : ∀ i ∈ a, i < n) (hb : ∀ i ∈ b, i < n) :
    ∀ i ∈ merged a b, i < n := by
  intro i hi
  rcases List.mem_append.mp hi with h | h
  · exact ha _ h
  · exact hb _ (List.mem_filter.mp h).1

private theorem merged_event (a b : Edge) :
    containsEdge (merged a b) = meet (containsEdge a) (containsEdge b) := by
  funext w
  apply Bool.eq_iff_iff.mpr
  simp only [containsEdge, merged, meet, List.all_append, Bool.and_eq_true,
    List.all_eq_true, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨ha, hb⟩
    refine ⟨ha, ?_⟩
    intro i hi
    by_cases h : i ∈ a
    · exact ha i h
    · exact hb i ⟨hi, h⟩
  · rintro ⟨ha, hb⟩
    exact ⟨ha, fun i hi => hb i hi.1⟩

private theorem inclusion_exclusion (n : Nat) (f g : Event) :
    count n (meet (fun w => !(f w)) (fun w => !(g w))) +
      count n f + count n g = 2^n + count n (meet f g) := by
  induction n generalizing f g with
  | zero => cases hf : f [] <;> cases hg : g [] <;> simp [count, meet, hf, hg]
  | succ n ih =>
    have step (b : Bool) :
        count n (sectionAt b (meet (fun w => !(f w)) (fun w => !(g w)))) +
        count n (sectionAt b f) + count n (sectionAt b g) =
        2^n + count n (sectionAt b (meet f g)) := ih (sectionAt b f) (sectionAt b g)
    have lo := step false
    have hi := step true
    simp only [count, Nat.pow_succ]
    omega

private theorem pair_algebra (P N Q O : Nat) (hq : Q > 0) (ho : O > 0)
    (h : P*Q^2 + N*Q + N*Q = N*Q^2 + N*O) :
    P * Q^2 = N*((Q-1)^2 + (O-1)) := by
  cases Q <;> cases O <;> simp_all <;> grind

theorem pair_exact (n k : Nat) (a b : Edge) (ha : Good n k a) (hb : Good n k b) :
    count n (independent [a,b]) * (2^k)^2 =
      2^n * ((2^k - 1)^2 + (2^(overlap a b) - 1)) := by
  have hma := count_contains n a ha.1 ha.2.1
  have hmb := count_contains n b hb.1 hb.2.1
  rw [ha.2.2] at hma
  rw [hb.2.2] at hmb
  have hmc := count_contains n (merged a b) (merged_nodup a b ha.1 hb.1)
    (merged_limit n a b ha.2.1 hb.2.1)
  have hl := merged_length a b
  rw [ha.2.2, hb.2.2] at hl
  have he : (2^k)^2 = 2^(merged a b).length * 2^(overlap a b) := by
    rw [← Nat.pow_add, hl, Nat.pow_add, Nat.pow_two]
  have hpair : independent [a,b] = meet (avoids a) (avoids b) := by
    funext w
    simp [independent, allEvents, meet]
  rw [hpair]
  apply pair_algebra _ _ _ _ (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hi : count n (meet (avoids a) (avoids b)) +
      count n (containsEdge a) + count n (containsEdge b) =
      2^n + count n (containsEdge (merged a b)) := by
    rw [merged_event]
    exact inclusion_exclusion n (containsEdge a) (containsEdge b)
  have hs := congrArg (fun x => x * (2^k)^2) hi
  have hax : count n (containsEdge a) * (2^k)^2 = 2^n * 2^k := by
    rw [Nat.pow_two, ← Nat.mul_assoc, hma]
  have hbx : count n (containsEdge b) * (2^k)^2 = 2^n * 2^k := by
    rw [Nat.pow_two, ← Nat.mul_assoc, hmb]
  have hcx : count n (containsEdge (merged a b)) * (2^k)^2 =
      2^n * 2^(overlap a b) := by
    rw [he, ← Nat.mul_assoc, hmc]
  simpa only [Nat.add_mul, hax, hbx, hcx] using hs

theorem independent_decreasing (es : List Edge) : Decreasing (independent es) := by
  apply all_decreasing
  intro f hf
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hf
  exact avoids_decreasing e

theorem independent_append (a b : List Edge) :
    independent (a ++ b) = meet (independent a) (independent b) := by
  funext w
  simp [independent, allEvents, List.all_append, meet]

private theorem combine (n k : Nat) (a b : List Edge) (x y : Nat)
    (ha : 2^n * x ≤ count n (independent a) * (2^k)^a.length)
    (hb : 2^n * y ≤ count n (independent b) * (2^k)^b.length) :
    2^n * (x * y) ≤ count n (independent (a ++ b)) * (2^k)^(a ++ b).length := by
  have h := harris n (independent a) (independent b)
    (independent_decreasing a) (independent_decreasing b)
  rw [independent_append, List.length_append, Nat.pow_add]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 2) : 0 < 2^n)
  calc
    _ = (2^n * x) * (2^n * y) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul ha hb
    _ = (count n (independent a) * count n (independent b)) *
        ((2^k)^a.length * (2^k)^b.length) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ h
    _ = _ := by ac_rfl

theorem singles (n k : Nat) (es : List Edge) (he : ∀ e ∈ es, Good n k e) :
    2^n * (2^k - 1)^es.length ≤ count n (independent es) * (2^k)^es.length := by
  induction es with
  | nil =>
    have h : independent [] = fun _ => true := rfl
    simp [h, count_true]
  | cons e es ih =>
    have he' := he e (by simp)
    have hc := count_avoids n e he'.1 he'.2.1
    rw [he'.2.2] at hc
    have hs : 2^n * (2^k - 1) ≤ count n (independent [e]) * (2^k)^[e].length := by
      have h1 : independent [e] = avoids e := by
        funext w
        simp [independent, allEvents]
      simpa [h1] using Nat.le_of_eq hc.symm
    rw [List.length_cons, Nat.pow_succ (2^k - 1), Nat.mul_comm _ (2^k - 1)]
    exact combine n k [e] es _ _ hs (ih (fun a ha => he a (by simp [ha])))

def factor (k : Nat) (p : Edge × Edge) : Nat :=
  (2^k - 1)^2 + (2^(overlap p.1 p.2) - 1)

theorem paired_weighted (n k : Nat) (ps : List (Edge × Edge)) (es : List Edge)
    (hp : ∀ p ∈ ps, Good n k p.1 ∧ Good n k p.2)
    (he : ∀ e ∈ es, Good n k e) :
    2^n * ((ps.map (factor k)).prod * (2^k - 1)^es.length) ≤
      count n (independent (joined ps es)) * (2^k)^(joined ps es).length := by
  induction ps with
  | nil =>
    simpa [joined] using singles n k es he
  | cons p ps ih =>
    have h := hp p (by simp)
    have h1 : 2^n * factor k p ≤
        count n (independent [p.1,p.2]) * (2^k)^[p.1,p.2].length :=
      Nat.le_of_eq (pair_exact n k p.1 p.2 h.1 h.2).symm
    have h2 := ih (fun a ha => hp a (by simp [ha]))
    rw [List.map_cons, List.prod_cons, Nat.mul_assoc (factor k p)]
    rw [show joined (p :: ps) es = [p.1,p.2] ++ joined ps es by simp [joined]]
    exact combine n k [p.1,p.2] _ _ _ h1 h2

theorem paired (n k : Nat) (ps : List (Edge × Edge)) (es : List Edge)
    (hp : ∀ p ∈ ps, Good n k p.1 ∧ Good n k p.2 ∧ 1 ≤ overlap p.1 p.2)
    (he : ∀ e ∈ es, Good n k e) :
    2^n * (2^k - 1)^es.length * ((2^k - 1)^2 + 1)^ps.length ≤
      count n (independent (joined ps es)) * (2^k)^(joined ps es).length := by
  have low : ((2^k - 1)^2 + 1)^ps.length ≤ (ps.map (factor k)).prod := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      have hi := (hp p (by simp)).2.2
      have hx : 2^1 ≤ 2^(overlap p.1 p.2) := Nat.pow_le_pow_right (by decide) hi
      have h : (2^k - 1)^2 + 1 ≤ factor k p := by
        unfold factor
        omega
      rw [List.length_cons, Nat.pow_succ, Nat.mul_comm, List.map_cons, List.prod_cons]
      exact Nat.mul_le_mul h (ih (fun a ha => hp a (by simp [ha])))
  rw [Nat.mul_assoc, Nat.mul_comm ((2^k - 1)^es.length)]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ low))
    (paired_weighted n k ps es (fun p h => ⟨(hp p h).1, (hp p h).2.1⟩) he)

/-- An arbitrary ordering of the same edge occurrences has the same bound.
The subtraction is exact, since the pairs consume two occurrences each. -/
theorem paired_flattened (n k : Nat) (ps : List (Edge × Edge)) (es xs : List Edge)
    (hp : ∀ p ∈ ps, Good n k p.1 ∧ Good n k p.2 ∧ 1 ≤ overlap p.1 p.2)
    (he : ∀ e ∈ es, Good n k e)
    (hperm : xs.Perm (joined ps es)) :
    2^n * (2^k - 1)^(xs.length - 2 * ps.length) * ((2^k - 1)^2 + 1)^ps.length ≤
      count n (independent xs) * (2^k)^xs.length := by
  have hx : independent xs = independent (joined ps es) := by
    funext w
    apply Bool.eq_iff_iff.mpr
    unfold independent allEvents
    rw [List.all_eq_true, List.all_eq_true]
    exact ⟨fun h f hf => h f ((hperm.map avoids).mem_iff.mpr hf),
           fun h f hf => h f ((hperm.map avoids).mem_iff.mp hf)⟩
  have hlen : xs.length - 2 * ps.length = es.length := by
    rw [hperm.length_eq, joined_length]; omega
  rw [hlen, hx, hperm.length_eq]
  exact paired n k ps es hp he

#print axioms paired_flattened
#print axioms pair_exact
#print axioms paired_weighted
#print axioms paired
end PairBound

/-! ## 4. BiasPair -/
/-!
# Exact two-edge and paired bounds for rational product measures

The bit weights are u for true and v for false. A word of length n has
normalizing denominator (u+v)^n. Overlap in a pair is measured by the
number of common coordinates. The exact and uniform bonuses coincide
when that number is one.
-/

set_option autoImplicit false
namespace BiasPair
open Association PairBound

private theorem union_witness (n k : Nat) (a b : Edge) (ha : Good n k a)
    (hb : Good n k b) :
    ∃ c : Edge, c.Nodup ∧ (∀ i ∈ c, i < n) ∧ c.length + overlap a b = 2*k ∧
      containsEdge c = meet (containsEdge a) (containsEdge b) := by
  refine ⟨a ++ b.filter (fun i => decide (i ∉ a)), ?_, ?_, ?_, ?_⟩
  · refine List.nodup_append.mpr ⟨ha.1, hb.1.sublist List.filter_sublist, ?_⟩
    intro i hi j hj hij
    exact (of_decide_eq_true (List.mem_filter.mp hj).2) (hij ▸ hi)
  · intro i hi
    rcases List.mem_append.mp hi with h | h
    · exact ha.2.1 _ h
    · exact hb.2.1 _ (List.mem_filter.mp h).1
  · have part (ys : Edge) :
        (ys.filter (fun i => decide (i ∉ a))).length + overlap a ys = ys.length := by
      unfold overlap
      induction ys with
      | nil => simp
      | cons i ys ih =>
        by_cases hi : i ∈ a
        · simp [hi] at ih ⊢ <;> omega
        · simp [hi] at ih ⊢ <;> omega
    rw [List.length_append, Nat.add_assoc, part, ha.2.2, hb.2.2, Nat.two_mul]
  · funext w
    apply Bool.eq_iff_iff.mpr
    simp only [containsEdge, meet, List.all_append, Bool.and_eq_true,
      List.all_eq_true, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨hs, ht⟩
      refine ⟨hs, ?_⟩
      intro i hi
      by_cases h : i ∈ a
      · exact hs i h
      · exact ht i ⟨hi, h⟩
    · rintro ⟨hs, ht⟩
      exact ⟨hs, fun i hi => ht i hi.1⟩

private theorem pair_algebra (P N Q A B C E : Nat) (hq : A ≤ Q) (hb : C ≤ B)
    (hce : E * C = A^2)
    (h : P*Q^2 + N*A*Q + N*A*Q = N*Q^2 + N*E*B) :
    P * Q^2 = N*((Q-A)^2 + E*(B-C)) := by
  have h1 : Q = (Q-A) + A := by omega
  have h2 : B = (B-C) + C := by omega
  grind

def factor (u v k : Nat) (p : Edge × Edge) : Nat :=
  ((u+v)^k - u^k)^2 +
  u^(2*k - overlap p.1 p.2) * ((u+v)^(overlap p.1 p.2) - u^(overlap p.1 p.2))

theorem pair_exact (u v n k : Nat) (a b : Edge) (ha : Good n k a) (hb : Good n k b) :
    Bias.count u v n (independent [a,b]) * ((u+v)^k)^2 =
    (u+v)^n * (((u+v)^k - u^k)^2 +
      u^(2*k - overlap a b) * ((u+v)^(overlap a b) - u^(overlap a b))) := by
  obtain ⟨c, hnd, hlim, hl, hc⟩ := union_witness n k a b ha hb
  have hma := Bias.count_contains u v n a ha.1 ha.2.1
  have hmb := Bias.count_contains u v n b hb.1 hb.2.1
  have hmc := Bias.count_contains u v n c hnd hlim
  rw [ha.2.2, Nat.mul_comm ((u+v)^k)] at hma
  rw [hb.2.2, Nat.mul_comm ((u+v)^k)] at hmb
  rw [Nat.mul_comm ((u+v)^c.length)] at hmc
  have he : ((u+v)^k)^2 = (u+v)^c.length * (u+v)^(overlap a b) := by
    rw [← Nat.pow_add, hl, Nat.mul_comm 2 k, Nat.pow_mul]
  have hpair : independent [a,b] = meet (avoids a) (avoids b) := by
    funext w
    simp [independent, allEvents, meet]
  rw [hpair, show 2*k - overlap a b = c.length by omega]
  apply pair_algebra _ _ _ _ _ _ _
    (Nat.pow_le_pow_left (Nat.le_add_right u v) k)
    (Nat.pow_le_pow_left (Nat.le_add_right u v) (overlap a b))
  · rw [← Nat.pow_add, hl, Nat.mul_comm 2 k, Nat.pow_mul]
  · have hi : Bias.count u v n (meet (avoids a) (avoids b)) +
        Bias.count u v n (containsEdge a) + Bias.count u v n (containsEdge b) =
        (u+v)^n + Bias.count u v n (containsEdge c) := by
      rw [hc]
      exact Bias.inclusion_exclusion u v n (containsEdge a) (containsEdge b)
    have hs := congrArg (fun x => x * ((u+v)^k)^2) hi
    have hax : Bias.count u v n (containsEdge a) * ((u+v)^k)^2 =
        (u+v)^n * u^k * (u+v)^k := by
      rw [Nat.pow_two, ← Nat.mul_assoc, hma]
    have hbx : Bias.count u v n (containsEdge b) * ((u+v)^k)^2 =
        (u+v)^n * u^k * (u+v)^k := by
      rw [Nat.pow_two, ← Nat.mul_assoc, hmb]
    have hcx : Bias.count u v n (containsEdge c) * ((u+v)^k)^2 =
        (u+v)^n * u^c.length * (u+v)^(overlap a b) := by
      rw [he, ← Nat.mul_assoc, hmc]
    simpa only [Nat.add_mul, hax, hbx, hcx] using hs

theorem pair_one (u v n k : Nat) (a b : Edge) (ha : Good n k a) (hb : Good n k b)
    (hs : overlap a b = 1) :
    Bias.count u v n (independent [a,b]) * ((u+v)^k)^2 =
      (u+v)^n * (((u+v)^k - u^k)^2 + u^(2*k - 1)*v) := by
  rw [pair_exact u v n k a b ha hb, hs, Nat.pow_one, Nat.pow_one,
    Nat.add_sub_cancel_left]

private theorem bonus (u v k s : Nat) (hs : 1 ≤ s) (hle : s ≤ 2*k) :
    u^(2*k - 1) * v ≤ u^(2*k - s) * ((u+v)^s - u^s) := by
  have h := Nat.mul_le_mul_right (u+v) (Nat.pow_le_pow_left (Nat.le_add_right u v) (s-1))
  have eq : (s-1).succ = s := by omega
  rw [← Nat.pow_succ, eq, Nat.mul_add, ← Nat.pow_succ, eq] at h
  have h' : u^(s-1)*v ≤ (u+v)^s-u^s := by omega
  have he : u^(2*k-1)*v = u^(2*k-s)*(u^(s-1)*v) := by
    rw [← Nat.mul_assoc, ← Nat.pow_add, show 2*k-s+(s-1)=2*k-1 by omega]
  rw [he]
  exact Nat.mul_le_mul_left _ h'

private theorem combine (u v : Nat) (hw : 0 < u+v) (n k : Nat)
    (a b : List Edge) (x y : Nat)
    (ha : (u+v)^n * x ≤ Bias.count u v n (independent a) * ((u+v)^k)^a.length)
    (hb : (u+v)^n * y ≤ Bias.count u v n (independent b) * ((u+v)^k)^b.length) :
    (u+v)^n * (x * y) ≤
      Bias.count u v n (independent (a ++ b)) * ((u+v)^k)^(a ++ b).length := by
  have h := Bias.harris u v n (independent a) (independent b)
    (independent_decreasing a) (independent_decreasing b)
  rw [independent_append, List.length_append, Nat.pow_add]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hw : 0 < (u+v)^n)
  calc
    _ = ((u+v)^n * x) * ((u+v)^n * y) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul ha hb
    _ = (Bias.count u v n (independent a) * Bias.count u v n (independent b)) *
        (((u+v)^k)^a.length * ((u+v)^k)^b.length) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ h
    _ = _ := by ac_rfl

theorem singles (u v : Nat) (hw : 0 < u+v) (n k : Nat) (es : List Edge)
    (he : ∀ e ∈ es, Good n k e) :
    (u+v)^n * ((u+v)^k - u^k)^es.length ≤
      Bias.count u v n (independent es) * ((u+v)^k)^es.length := by
  induction es with
  | nil =>
    have h : independent [] = fun _ => true := rfl
    simp [h, Bias.count_true]
  | cons e es ih =>
    have he' := he e (by simp)
    have hc := Bias.count_avoids u v n e he'.1 he'.2.1
    rw [he'.2.2, Nat.mul_comm ((u+v)^k)] at hc
    have hs : (u+v)^n * ((u+v)^k - u^k) ≤
        Bias.count u v n (independent [e]) * ((u+v)^k)^[e].length := by
      have h1 : independent [e] = avoids e := by
        funext w
        simp [independent, allEvents]
      simpa [h1] using Nat.le_of_eq hc.symm
    rw [List.length_cons, Nat.pow_succ ((u+v)^k - u^k), Nat.mul_comm _ ((u+v)^k - u^k)]
    exact combine u v hw n k [e] es _ _ hs (ih (fun a ha => he a (by simp [ha])))

theorem paired_weighted (u v : Nat) (hw : 0 < u+v) (n k : Nat)
    (ps : List (Edge × Edge)) (es : List Edge)
    (hp : ∀ p ∈ ps, Good n k p.1 ∧ Good n k p.2)
    (he : ∀ e ∈ es, Good n k e) :
    (u+v)^n * ((ps.map (factor u v k)).prod * ((u+v)^k - u^k)^es.length) ≤
      Bias.count u v n (independent (joined ps es)) * ((u+v)^k)^(joined ps es).length := by
  induction ps with
  | nil =>
    simpa [joined] using singles u v hw n k es he
  | cons p ps ih =>
    have h := hp p (by simp)
    have h1 : (u+v)^n * factor u v k p ≤
        Bias.count u v n (independent [p.1,p.2]) * ((u+v)^k)^[p.1,p.2].length :=
      Nat.le_of_eq (pair_exact u v n k p.1 p.2 h.1 h.2).symm
    have h2 := ih (fun a ha => hp a (by simp [ha]))
    rw [List.map_cons, List.prod_cons, Nat.mul_assoc (factor u v k p)]
    rw [show joined (p :: ps) es = [p.1,p.2] ++ joined ps es by simp [joined]]
    exact combine u v hw n k [p.1,p.2] _ _ _ h1 h2

theorem paired (u v : Nat) (hu : 0 < u) (hv : 0 < v) (n k : Nat) (hk : 1 ≤ k)
    (ps : List (Edge × Edge)) (es : List Edge)
    (hp : ∀ p ∈ ps, Good n k p.1 ∧ Good n k p.2 ∧ 1 ≤ overlap p.1 p.2)
    (he : ∀ e ∈ es, Good n k e) :
    (u+v)^n * ((u+v)^k - u^k)^es.length *
      (((u+v)^k - u^k)^2 + u^(2*k - 1)*v)^ps.length ≤
      Bias.count u v n (independent (joined ps es)) * ((u+v)^k)^(joined ps es).length := by
  have hw : 0 < u+v := by omega
  have hk' : k < 2*k := by omega
  have low : (((u+v)^k - u^k)^2 + u^(2*k - 1)*v)^ps.length ≤
      (ps.map (factor u v k)).prod := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      have hi := (hp p (by simp)).2.2
      have hle : overlap p.1 p.2 ≤ k := by
        have hb := (hp p (by simp)).2.1.2.2
        unfold overlap
        exact Nat.le_trans (List.filter_sublist.length_le) (Nat.le_of_eq hb)
      have h : ((u+v)^k - u^k)^2 + u^(2*k - 1)*v ≤ factor u v k p :=
        Nat.add_le_add_left (bonus u v k _ hi (Nat.le_trans hle (Nat.le_of_lt hk'))) _
      rw [List.length_cons, Nat.pow_succ, Nat.mul_comm, List.map_cons, List.prod_cons]
      exact Nat.mul_le_mul h (ih (fun a ha => hp a (by simp [ha])))
  rw [Nat.mul_assoc, Nat.mul_comm (((u+v)^k - u^k)^es.length)]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ low))
    (paired_weighted u v hw n k ps es (fun p h => ⟨(hp p h).1, (hp p h).2.1⟩) he)

#print axioms pair_exact
#print axioms pair_one
#print axioms paired_weighted
#print axioms paired
end BiasPair

/-! ## 5. Strict -/
/-!
# When decreasing events attain equality in Harris's inequality

A bit is essential if changing only this bit changes the event on some
word of the specified length. Essentiality for the two events can be
witnessed at entirely different words.
-/

namespace Strict
open Association

def Essential (n : Nat) (f : Event) (i : Nat) : Prop :=
  ∃ p q : Word, p.length = i ∧ p.length + 1 + q.length = n ∧
    f (p ++ false :: q) ≠ f (p ++ true :: q)

def DisjointSupport (n : Nat) (f g : Event) : Prop :=
  ∀ i, i < n → ¬ (Essential n f i ∧ Essential n g i)

def Agree (n : Nat) (f g : Event) : Prop :=
  ∀ w : Word, w.length = n → f w = g w

theorem agree_sections (n : Nat) (f g : Event) :
    Agree (n+1) f g ↔
      Agree n (sectionAt false f) (sectionAt false g) ∧
      Agree n (sectionAt true f) (sectionAt true g) := by
  constructor
  · intro h
    exact ⟨fun w hw => h (false :: w) (by simp [hw]),
      fun w hw => h (true :: w) (by simp [hw])⟩
  · rintro ⟨lo, hi⟩ w hw
    cases w with
    | nil => simp at hw
    | cons b w =>
      have hl : w.length = n := by simpa using hw
      cases b
      · exact lo w hl
      · exact hi w hl

theorem essential_head (n : Nat) (f : Event) :
    ¬ Essential (n+1) f 0 ↔ Agree n (sectionAt false f) (sectionAt true f) := by
  constructor
  · intro h w hw
    by_cases q : f (false :: w) = f (true :: w)
    · exact q
    · exact (h ⟨[], w, rfl, by simp [hw, Nat.add_comm], q⟩).elim
  · rintro h ⟨p,q,hp,len,ne⟩
    have eq : p = [] := by simpa using hp
    subst p
    simp only [List.length_nil] at len
    exact ne (h q (by omega))

theorem essential_tail (n i : Nat) (f : Event) :
    Essential (n+1) f (i+1) ↔
      Essential n (sectionAt false f) i ∨ Essential n (sectionAt true f) i := by
  constructor
  · rintro ⟨p,q,hp,len,ne⟩
    cases p with
    | nil => simp at hp
    | cons b p =>
      simp only [List.length_cons] at hp len
      cases b
      · exact .inl ⟨p, q, by omega, by omega, ne⟩
      · exact .inr ⟨p, q, by omega, by omega, ne⟩
  · rintro (⟨p,q,hp,len,ne⟩ | ⟨p,q,hp,len,ne⟩)
    · exact ⟨false :: p, q, by simp [hp], by simp only [List.length_cons]; omega, ne⟩
    · exact ⟨true :: p, q, by simp [hp], by simp only [List.length_cons]; omega, ne⟩

theorem agree_support {n : Nat} {f g : Event} (h : Agree n f g) (i : Nat) :
    Essential n f i ↔ Essential n g i := by
  have transport (p q : Word) (len : p.length + 1 + q.length = n) (b : Bool) :
      f (p ++ b :: q) = g (p ++ b :: q) :=
    h _ (by simp only [List.length_append, List.length_cons]; omega)
  constructor
  · rintro ⟨p,q,hp,len,ne⟩
    rw [transport p q len false, transport p q len true] at ne
    exact ⟨p,q,hp,len,ne⟩
  · rintro ⟨p,q,hp,len,ne⟩
    rw [← transport p q len false, ← transport p q len true] at ne
    exact ⟨p,q,hp,len,ne⟩

/-- If one event ignores the head, every shared tail coordinate is
visible in a matched pair of sections, even for distinct witnesses. -/
theorem disjoint_sections (n : Nat) (f g : Event) :
    DisjointSupport (n+1) f g ↔
      (Agree n (sectionAt false f) (sectionAt true f) ∨
       Agree n (sectionAt false g) (sectionAt true g)) ∧
      DisjointSupport n (sectionAt false f) (sectionAt false g) ∧
      DisjointSupport n (sectionAt true f) (sectionAt true g) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · by_cases e : Essential (n+1) f 0
      · exact .inr ((essential_head n g).mp (fun eg => h 0 (by omega) ⟨e, eg⟩))
      · exact .inl ((essential_head n f).mp e)
    · rintro i hi ⟨u,v⟩
      exact h (i+1) (by omega) ⟨(essential_tail n i f).mpr (.inl u),
        (essential_tail n i g).mpr (.inl v)⟩
    · rintro i hi ⟨u,v⟩
      exact h (i+1) (by omega) ⟨(essential_tail n i f).mpr (.inr u),
        (essential_tail n i g).mpr (.inr v)⟩
  · rintro ⟨head,lo,hi⟩ i lim ⟨u,v⟩
    cases i with
    | zero =>
      rcases head with hf | hg
      · exact (essential_head n f).mpr hf u
      · exact (essential_head n g).mpr hg v
    | succ i =>
      have ilt : i < n := by omega
      have low := lo i ilt
      have high := hi i ilt
      rw [essential_tail] at u v
      rcases head with hf | hg
      · have same := agree_support hf i
        rcases v with gv | gv
        · exact low ⟨u.elim id same.mpr, gv⟩
        · exact high ⟨u.elim same.mp id, gv⟩
      · have same := agree_support hg i
        rcases u with fu | fu
        · exact low ⟨fu, v.elim id same.mpr⟩
        · exact high ⟨fu, v.elim same.mp id⟩

private theorem weighted_eq {a b u v x y : Nat} (ha : 0 < a) (hb : 0 < b)
    (hu : u ≤ x) (hv : v ≤ y) :
    b*u + a*v = b*x + a*y ↔ u = x ∧ v = y := by
  constructor
  · intro h
    have h1 := Nat.mul_le_mul_left b hu
    have h2 := Nat.mul_le_mul_left a hv
    have hu' : x ≤ u := Nat.le_of_mul_le_mul_left (by omega : b*x ≤ b*u) hb
    have hv' : y ≤ v := Nat.le_of_mul_le_mul_left (by omega : a*y ≤ a*v) ha
    exact ⟨by omega, by omega⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Strict positivity of each word mass turns containment plus equal
measure into equality at every point of the specified cube. -/
theorem count_eq_iff (a b n : Nat) (f g : Event) (ha : 0 < a) (hb : 0 < b)
    (h : ∀ w, f w = true → g w = true) :
    Bias.count a b n f = Bias.count a b n g ↔ Agree n f g := by
  induction n generalizing f g with
  | zero =>
    have empty : Agree 0 f g ↔ f [] = g [] := by
      constructor
      · intro he
        exact he [] rfl
      · intro he w hw
        have hw' : w = [] := by simpa using hw
        exact hw' ▸ he
    rw [empty]
    cases hf : f [] <;> cases hg : g [] <;> simp [Bias.count, hf, hg]
  | succ n ih =>
    have below (c : Bool) : ∀ w, sectionAt c f w = true → sectionAt c g w = true :=
      fun w => h (c :: w)
    have le (c : Bool) := Bias.count_mono a b n _ _ (below c)
    rw [Bias.count, Bias.count, weighted_eq ha hb (le false) (le true),
      ih _ _ (below false), ih _ _ (below true), agree_sections]

/-- The only other source of slack after conditioning is the product
of the two head differences, multiplied by a*b. -/
private theorem split_eq {a b u v x y r s N : Nat}
    (ha : 0 < a) (hb : 0 < b) (hu : v ≤ u) (hx : y ≤ x)
    (hl : u*x ≤ N*r) (hh : v*y ≤ N*s) :
    (b*u + a*v) * (b*x + a*y) = (N*(a+b)) * (b*r + a*s) ↔
      (v = u ∨ y = x) ∧ u*x = N*r ∧ v*y = N*s := by
  obtain ⟨p, ep⟩ := Nat.le.dest hu
  obtain ⟨q, eq⟩ := Nat.le.dest hx
  have id : (a+b)*(b*(u*x)+a*(v*y)) =
      (b*u + a*v) * (b*x + a*y) + a*b*p*q := by
    rw [← ep, ← eq]
    grind
  have endId : (N*(a+b)) * (b*r + a*s) =
      (a+b)*(b*(N*r)+a*(N*s)) := by grind
  have pos : 0 < a+b := by omega
  have hlh := Nat.add_le_add (Nat.mul_le_mul_left b hl) (Nat.mul_le_mul_left a hh)
  have step := Nat.mul_le_mul_left (a+b) hlh
  rw [endId]
  constructor
  · intro h
    have rev : b*(N*r)+a*(N*s) ≤ b*(u*x)+a*(v*y) :=
      Nat.le_of_mul_le_mul_left (by omega : (a+b)*(b*(N*r)+a*(N*s)) ≤
        (a+b)*(b*(u*x)+a*(v*y))) pos
    refine ⟨?_, (weighted_eq ha hb hl hh).mp (Nat.le_antisymm hlh rev)⟩
    by_cases hp : p = 0
    · exact .inl (by omega)
    by_cases hq : q = 0
    · exact .inr (by omega)
    have gap : 0 < a*b*p*q :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha hb) (by omega)) (by omega)
    omega
  · rintro ⟨flat, h0, h1⟩
    rw [← h0, ← h1, id]
    rcases flat with e | e
    · have hz : p = 0 := by omega
      simp [hz]
    · have hz : q = 0 := by omega
      simp [hz]

private theorem agree_symm (n : Nat) (f g : Event) : Agree n f g ↔ Agree n g f :=
  ⟨fun h w hw => (h w hw).symm, fun h w hw => (h w hw).symm⟩

private theorem first_bit (f : Event) (hf : Decreasing f) :
    ∀ w, sectionAt true f w = true → sectionAt false f w = true :=
  fun w => hf (false :: w) (true :: w)
    (below_cons ⟨rfl, fun _ hi => hi⟩ (fun _ => rfl))

/-- For strictly positive Bernoulli weights, two decreasing events are
independent exactly when they have disjoint essential coordinates. -/
theorem equality_iff (a b n : Nat) (f g : Event)
    (ha : 0 < a) (hb : 0 < b) (hf : Decreasing f) (hg : Decreasing g) :
    Bias.count a b n f * Bias.count a b n g = (a+b)^n * Bias.count a b n (meet f g) ↔
      DisjointSupport n f g := by
  induction n generalizing f g with
  | zero =>
    have empty : DisjointSupport 0 f g := fun i hi => (Nat.not_lt_zero i hi).elim
    cases u : f [] <;> cases v : g [] <;> simp [Bias.count, meet, u, v, empty]
  | succ n ih =>
    have fd := Bias.ordered_sections a b n f hf
    have gd := Bias.ordered_sections a b n g hg
    have lo := Bias.harris a b n _ _ (section_decreasing hf false) (section_decreasing hg false)
    have hi := Bias.harris a b n _ _ (section_decreasing hf true) (section_decreasing hg true)
    have fe := count_eq_iff a b n _ _ ha hb (first_bit f hf)
    have ge := count_eq_iff a b n _ _ ha hb (first_bit g hg)
    have step := split_eq ha hb fd gd lo hi
    rw [fe, ge, agree_symm n (sectionAt true f) (sectionAt false f),
      agree_symm n (sectionAt true g) (sectionAt false g), ih _ _ (section_decreasing hf false) (section_decreasing hg false),
      ih _ _ (section_decreasing hf true) (section_decreasing hg true)] at step
    rw [disjoint_sections, Bias.count, Bias.count, Bias.count, Nat.pow_succ]
    exact step

theorem strict_iff (a b n : Nat) (f g : Event)
    (ha : 0 < a) (hb : 0 < b) (hf : Decreasing f) (hg : Decreasing g) :
    Bias.count a b n f * Bias.count a b n g < (a+b)^n * Bias.count a b n (meet f g) ↔
      ∃ i, i < n ∧ Essential n f i ∧ Essential n g i := by
  have eq := equality_iff a b n f g ha hb hf hg
  have weak := Bias.harris a b n f g hf hg
  constructor
  · intro lt
    by_cases h : ∃ i, i < n ∧ Essential n f i ∧ Essential n g i
    · exact h
    · have dis : DisjointSupport n f g := fun i hi both => h ⟨i, hi, both⟩
      have := eq.mpr dis
      omega
  · rintro ⟨i,hi,both⟩
    exact Nat.lt_of_le_of_ne weak (fun h => eq.mp h i hi both)

#print axioms equality_iff
#print axioms strict_iff
end Strict

/-! ## 6. Support -/
/-!
# Essential coordinates of uniform hypergraph avoidance

For a coordinate belonging to an edge, the characteristic word of that
edge witnesses dependence. Removing the coordinate leaves fewer than k
selected sites. Conversely a coordinate occurring nowhere cannot affect
the truth of any edge test.
-/

set_option autoImplicit false
namespace Support
open Association PairBound Strict

private theorem at_pivot (p q : Word) (b : Bool) :
    bit (p ++ b :: q) p.length = b := by
  induction p with
  | nil => rfl
  | cons a p ih => simpa only [List.cons_append, List.length_cons, bit_succ] using ih

private theorem away (p q : Word) (j : Nat) (hj : j ≠ p.length) :
    bit (p ++ false :: q) j = bit (p ++ true :: q) j := by
  induction p generalizing j with
  | nil =>
    cases j with
    | zero => exact False.elim (hj rfl)
    | succ j => rfl
  | cons a p ih =>
    cases j with
    | zero => rfl
    | succ j =>
      simp only [List.cons_append, bit_succ]
      exact ih j (fun h => hj (congrArg Nat.succ h))

private theorem split_true (w : Word) (i : Nat) (hi : bit w i = true) :
    ∃ p q : Word, p.length = i ∧ w = p ++ true :: q := by
  induction w generalizing i with
  | nil => simp [bit] at hi
  | cons b w ih =>
    cases i with
    | zero =>
      rw [bit_zero] at hi
      subst b
      exact ⟨[], w, rfl, rfl⟩
    | succ i =>
      rw [bit_succ] at hi
      obtain ⟨p, q, hp, he⟩ := ih _ hi
      exact ⟨b :: p, q, congrArg Nat.succ hp, congrArg (List.cons b) he⟩

private def characteristic (n : Nat) (e : Edge) : Word :=
  List.ofFn (fun j : Fin n => decide (j.val ∈ e))

private theorem read_characteristic (n : Nat) (e : Edge) (j : Nat) (hj : j < n) :
    bit (characteristic n e) j = true ↔ j ∈ e := by
  have h : j < (characteristic n e).length := by simpa [characteristic] using hj
  unfold bit
  rw [List.getElem?_eq_getElem h]
  simp [characteristic]

private theorem free_iff (es : List Edge) (w : Word) :
    independent es w = true ↔ ∀ e ∈ es, ¬ (∀ j ∈ e, bit w j = true) := by
  unfold independent allEvents
  rw [List.all_map, List.all_eq_true]
  constructor
  · intro h e he hf
    have hm : avoids e w = true := h e he
    have ht : containsEdge e w = true := List.all_eq_true.mpr hf
    simp [avoids, ht] at hm
  · intro h e he
    have ht : ¬ containsEdge e w = true := fun hx => h e he (List.all_eq_true.mp hx)
    change avoids e w = true
    simp [avoids, ht]

theorem essential_iff (n k : Nat) (es : List Edge) (he : ∀ e ∈ es, Good n k e)
    (i : Nat) (hi : i < n) :
    Essential n (independent es) i ↔ ∃ e ∈ es, i ∈ e := by
  constructor
  · rintro ⟨p, q, hp, _, hchange⟩
    apply Classical.byContradiction
    intro h
    have hoff (e : Edge) (hef : e ∈ es) (j : Nat) (hj : j ∈ e) :
        bit (p ++ false :: q) j = bit (p ++ true :: q) j := by
      apply away
      intro hjp
      exact h ⟨e, hef, (hjp.trans hp) ▸ hj⟩
    apply hchange
    apply Bool.eq_iff_iff.mpr
    rw [free_iff, free_iff]
    constructor
    · intro hf e hef hall
      exact hf e hef (fun j hj => (hoff e hef j hj).trans (hall j hj))
    · intro ht e hef hall
      exact ht e hef (fun j hj => (hoff e hef j hj).symm.trans (hall j hj))
  · rintro ⟨e, hef, hie⟩
    have he' := he e hef
    obtain ⟨p, q, hp, hw⟩ := split_true (characteristic n e) i
      ((read_characteristic n e i hi).mpr hie)
    have hlen := congrArg List.length hw
    simp only [characteristic, List.length_ofFn, List.length_append, List.length_cons] at hlen
    refine ⟨p, q, hp, by omega, ?_⟩
    have hfree : independent es (p ++ false :: q) = true := by
      rw [free_iff]
      intro f hfe hall
      have hf := he f hfe
      have hout : p.length ∉ f := by
        intro h
        have hx := hall p.length h
        rw [at_pivot] at hx
        contradiction
      have hsub : f ⊆ e := by
        intro j hj
        apply (read_characteristic n e j (hf.2.1 j hj)).mp
        rw [hw, ← away p q j (fun hjp => hout (hjp ▸ hj))]
        exact hall j hj
      have hnd : (p.length :: f).Nodup := List.nodup_cons.mpr ⟨hout, hf.1⟩
      have hsub' : (p.length :: f) ⊆ e := List.cons_subset.mpr ⟨hp.symm ▸ hie, hsub⟩
      have hlt := hnd.length_le_of_subset hsub'
      rw [List.length_cons, hf.2.2, he'.2.2] at hlt
      omega
    intro heq
    have hfail := (free_iff es (p ++ true :: q)).mp (heq.symm.trans hfree)
    apply hfail e hef
    intro j hj
    rw [← hw]
    exact (read_characteristic n e j (he'.2.1 j hj)).mpr hj

theorem disjoint_iff (n k : Nat) (es fs : List Edge)
    (he : ∀ e ∈ es, Good n k e) (hf : ∀ f ∈ fs, Good n k f) :
    DisjointSupport n (independent es) (independent fs) ↔
      ∀ e ∈ es, ∀ f ∈ fs, ∀ i ∈ e, i ∉ f := by
  constructor
  · intro hd e he' f hf' i hi hif
    have hin := (he e he').2.1 i hi
    exact hd i hin ⟨(essential_iff n k es he i hin).mpr ⟨e, he', hi⟩,
      (essential_iff n k fs hf i hin).mpr ⟨f, hf', hif⟩⟩
  · rintro hd i hi ⟨h1, h2⟩
    obtain ⟨e, he', hie⟩ := (essential_iff n k es he i hi).mp h1
    obtain ⟨f, hf', hif⟩ := (essential_iff n k fs hf i hi).mp h2
    exact hd e he' f hf' i hie hif

#print axioms essential_iff
#print axioms disjoint_iff
end Support

/-! ## 7. Packing -/
/-!
The deletion parameter concerns vertices. Matched pairs use distinct edge
occurrences. Vertices may appear in more than one pair.
-/
set_option autoImplicit false
namespace Distance

abbrev Block := List Nat
abbrev Family := List Block

def Hit (d : List Nat) (a : Block) : Prop := ∃ x ∈ a, x ∈ d

/-- If both edges survive vertex deletion they must be disjoint. -/
def Separated (d : List Nat) (a b : Block) : Prop :=
  ∀ x ∈ a, x ∈ b → Hit d a ∨ Hit d b

def Clean (d : List Nat) (es : Family) : Prop := es.Pairwise (Separated d)

/-- Lower bound on the least number of vertex deletions needed for a matching.
Allowing repetitions in d cannot decrease this minimum. -/
def Needs (es : Family) (t : Nat) : Prop :=
  ∀ d : List Nat, Clean d es → t ≤ d.length

theorem separated_symm {d : List Nat} {a b : Block} (h : Separated d a b) :
    Separated d b a := fun x xb xa => (h x xa xb).symm

theorem clean_cons {d : List Nat} {x : Nat} {es : Family} (h : Clean d es) :
    Clean (x :: d) es := by
  apply List.Pairwise.imp _ h
  intro a b hab y ya yb
  rcases hab y ya yb with ⟨z, za, zd⟩ | ⟨z, zb, zd⟩
  · exact Or.inl ⟨z, za, List.mem_cons_of_mem x zd⟩
  · exact Or.inr ⟨z, zb, List.mem_cons_of_mem x zd⟩

/-- Any two intersecting edges can be paid for with one vertex deletion. -/
theorem pay {d : List Nat} {x : Nat} {es : Family} {a b : Block}
    (ha : x ∈ a) (hb : x ∈ b) (h : Clean d es) :
    Clean (x :: d) (a :: b :: es) := by
  have add : ∀ (e : Block) (l : Family), x ∈ e → Clean (x :: d) l →
      Clean (x :: d) (e :: l) := by
    intro e l xe hl
    exact List.pairwise_cons.mpr ⟨fun _ _ _ _ _ => Or.inl ⟨x, xe, by simp⟩, hl⟩
  exact add a _ ha (add b _ hb (clean_cons h))

theorem split {es : Family} (bad : ¬ Clean [] es) :
    ∃ (a b : Block) (x : Nat) (rest : Family),
      x ∈ a ∧ x ∈ b ∧ es.Perm (a :: b :: rest) := by
  induction es with
  | nil => exact False.elim (bad List.Pairwise.nil)
  | cons a es ih =>
    by_cases tail : Clean [] es
    · by_cases meet : ∃ b ∈ es, ∃ x ∈ a, x ∈ b
      · obtain ⟨b, be, x, xa, xb⟩ := meet
        obtain ⟨u,v,eq⟩ := List.append_of_mem be
        subst es
        exact ⟨a,b,x,u ++ v,xa,xb,List.Perm.cons a List.perm_middle⟩
      · apply False.elim
        apply bad
        exact List.pairwise_cons.mpr ⟨fun b be x xa xb =>
          False.elim (meet ⟨b,be,x,xa,xb⟩), tail⟩
    · obtain ⟨b,c,x,l,xb,xc,hp⟩ := ih tail
      exact ⟨b,c,x,a :: l,xb,xc, (hp.cons a).trans
        ((List.Perm.swap b a (c :: l)).trans ((List.Perm.swap c a l).cons b))⟩

def pack (ps : List (Block × Block)) (es : Family) : Family :=
  ps.flatMap (fun p => [p.1,p.2]) ++ es

theorem pack_length (ps : List (Block × Block)) (es : Family) :
    (pack ps es).length = 2 * ps.length + es.length := by
  induction ps with
  | nil => simp [pack]
  | cons p ps ih =>
    change (p.1 :: p.2 :: pack ps es).length = _
    simp only [List.length_cons]
    omega

/-- A deletion lower bound forces at least that many pairs, with no edge reused. -/
theorem extract {es : Family} {t : Nat} (h : Needs es t) :
    ∃ (ps : List (Block × Block)) (r : Family), ps.length = t ∧
      es.Perm (pack ps r) ∧ (∀ p ∈ ps, ∃ x ∈ p.1, x ∈ p.2) := by
  induction t generalizing es with
  | zero => exact ⟨[], es, rfl, List.Perm.refl _, by simp⟩
  | succ t ih =>
    obtain ⟨a,b,x,r,xa,xb,perm⟩ := split (es := es) (by
      intro clean
      have := h [] clean
      simp at this)
    have rem : Needs r t := by
      intro d hd
      have h' := h (x :: d) ((pay xa xb hd).perm perm.symm separated_symm)
      exact Nat.le_of_succ_le_succ h'
    obtain ⟨ps,u,size,pr,meet⟩ := ih rem
    refine ⟨(a,b) :: ps,u,by simp [size],perm.trans ((pr.cons b).cons a),?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with eq | mem
    · subst p
      exact ⟨x,xa,xb⟩
    · exact meet p mem

theorem twice_le {es : Family} {t : Nat} (h : Needs es t) :
    2 * t ≤ es.length := by
  obtain ⟨ps,r,size,perm,_⟩ := extract h
  rw [perm.length_eq, pack_length, size]
  omega


def survives (d : List Nat) (a : Block) : Bool :=
  !(a.any (fun x => decide (x ∈ d)))

theorem survives_iff (d : List Nat) (a : Block) :
    survives d a = true ↔ ¬ Hit d a := by
  simp [survives, Hit]

/-- The actual residual edge list is a matching, with no edge shrinking. -/
theorem clean_iff (d : List Nat) (es : Family) :
    Clean d es ↔ (es.filter (survives d)).Pairwise (fun a b => ∀ x ∈ a, x ∉ b) := by
  rw [List.pairwise_filter]
  constructor
  · intro h
    refine List.Pairwise.imp ?_ h
    intro a b hab sa sb x xa xb
    exact (hab x xa xb).elim ((survives_iff d a).mp sa) ((survives_iff d b).mp sb)
  · intro h
    refine List.Pairwise.imp ?_ h
    intro a b hab x xa xb
    by_cases ha : Hit d a
    · exact Or.inl ha
    by_cases hb : Hit d b
    · exact Or.inr hb
    exact False.elim (hab ((survives_iff d a).mpr ha) ((survives_iff d b).mpr hb) x xa xb)

private theorem clean_all (d : List Nat) (es : Family) (h : ∀ e ∈ es, ∀ x ∈ e, x ∈ d) :
    Clean d es := by
  induction es with
  | nil => exact List.Pairwise.nil
  | cons a es ih =>
    refine List.pairwise_cons.mpr ⟨?_,ih (fun e he => h e (by simp [he]))⟩
    intro b _ x xa _
    exact Or.inl ⟨x,xa,h a (by simp) x xa⟩

theorem minimum_exists (es : Family) : ∃ t, Needs es t ∧ ∃ d, Clean d es ∧ d.length = t := by
  suffices aux : ∀ m, (∃ d, Clean d es ∧ d.length = m) →
      ∃ t, Needs es t ∧ ∃ d, Clean d es ∧ d.length = t by
    exact aux es.flatten.length ⟨es.flatten, clean_all _ _ (fun e he x hx =>
      List.mem_flatten.mpr ⟨e,he,hx⟩), rfl⟩
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro cert
    by_cases less : ∃ d, Clean d es ∧ d.length < m
    · obtain ⟨d,hd,lt⟩ := less
      exact ih d.length lt ⟨d,hd,rfl⟩
    · exact ⟨m,fun d hd => Nat.le_of_not_lt (fun lt => less ⟨d,hd,lt⟩),cert⟩

noncomputable def distance (es : Family) : Nat := Classical.choose (minimum_exists es)

theorem distance_spec (es : Family) :
    Needs es (distance es) ∧ ∃ d, Clean d es ∧ d.length = distance es :=
  Classical.choose_spec (minimum_exists es)

theorem distance_eq {es : Family} {t : Nat} (lower : Needs es t)
    (upper : ∃ d, Clean d es ∧ d.length = t) : distance es = t := by
  obtain ⟨h, d, hd, eq⟩ := distance_spec es
  obtain ⟨u,hu,eu⟩ := upper
  exact Nat.le_antisymm (eu ▸ h u hu) (eq ▸ lower d hd)

/-- Two intersecting edges have distance one. -/
theorem two_edges {a b : Block} {x : Nat} (ha : x ∈ a) (hb : x ∈ b) :
    Needs [a,b] 1 ∧ Clean [x] [a,b] := by
  constructor
  · intro d hd
    cases d with
    | nil =>
      have dis := (List.pairwise_cons.mp hd).1 b (by simp) x ha hb
      simp [Hit] at dis
    | cons y ys => simp
  · exact pay ha hb (d := []) (es := []) List.Pairwise.nil

end Distance

/-! ## 8. HostPair -/
/-!
# An induced pair of progressions with one common vertex

The host consists of the first k nonnegative integers and their dilates
by 2k. Every increasing progression of length k in this host stays on one
of those two lists. The ambient interval uses zero-based indices.
-/

set_option autoImplicit false
namespace HostPair

def first (k : Nat) : List Nat := List.range k

def second (k : Nat) : List Nat :=
  (List.range k).map (fun i => i * (2*k))

def InHost (k x : Nat) : Prop := x < k ∨ ∃ i < k, i * (2*k) = x

theorem mem_first (k x : Nat) : x ∈ first k ↔ x < k := List.mem_range

theorem mem_second (k x : Nat) :
    x ∈ second k ↔ ∃ i < k, i * (2*k) = x := by
  simp only [second, List.mem_map, List.mem_range]

theorem mem_host (k x : Nat) :
    (x ∈ first k ∨ x ∈ second k) ↔ InHost k x := by
  rw [mem_first, mem_second]
  rfl

theorem first_good (k : Nat) (hk : 3 ≤ k) :
    (first k).Nodup ∧ (∀ i ∈ first k, i < k * (2*k)) ∧ (first k).length = k := by
  refine ⟨List.nodup_range, ?_, by simp [first]⟩
  intro i hi
  have h := (mem_first k i).mp hi
  have hmul := Nat.mul_le_mul_right (2*k) (show 1 ≤ k by omega)
  omega

theorem second_good (k : Nat) (hk : 3 ≤ k) :
    (second k).Nodup ∧ (∀ i ∈ second k, i < k * (2*k)) ∧ (second k).length = k := by
  refine ⟨?_, ?_, by simp [second]⟩
  · unfold second List.Nodup
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun {_ _} h he => h (Nat.mul_right_cancel (by omega) he))
      (List.nodup_range (n := k))
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := (mem_second k i).mp hi
    exact Nat.mul_lt_mul_of_pos_right hj (by omega)

theorem common_iff (k x : Nat) (hk : 3 ≤ k) :
    x ∈ first k ∧ x ∈ second k ↔ x = 0 := by
  rw [mem_first, mem_second]
  constructor
  · rintro ⟨hx, i, _, rfl⟩
    by_cases hi : i = 0
    · simp [hi]
    have h := Nat.mul_le_mul_right (2*k) (show 1 ≤ i by omega)
    omega
  · rintro rfl
    exact ⟨by omega, 0, by omega, Nat.zero_mul _⟩

private theorem unique_zero (l : List Nat) (hn : l.Nodup)
    (h : ∀ i, i ∈ l ↔ i = 0) : l = [0] := by
  cases l with
  | nil => have := (h 0).mpr rfl; contradiction
  | cons x xs =>
    have hx := (h x).mp (by simp)
    subst x
    cases xs with
    | nil => rfl
    | cons y ys =>
      have hy := (h y).mp (by simp)
      exact False.elim ((List.nodup_cons.mp hn).1 (by simp [hy]))

theorem common_vertices (k : Nat) (hk : 3 ≤ k) :
    (second k).filter (fun i => decide (i ∈ first k)) = [0] := by
  apply unique_zero
  · exact (second_good k hk).1.sublist List.filter_sublist
  · intro i
    simp only [List.mem_filter, decide_eq_true_eq]
    rw [And.comm, common_iff k i hk]

theorem overlap_one (k : Nat) (hk : 3 ≤ k) :
    ((second k).filter (fun i => decide (i ∈ first k))).length = 1 := by
  rw [common_vertices k hk]
  rfl

/-- No host vertex can occupy the gap from k to 2k - 1. -/
private theorem below (k x : Nat) (hk : 3 ≤ k) (h : InHost k x)
    (hx : x < 2*k) : x < k := by
  rcases h with h | ⟨i, _, rfl⟩
  · exact h
  by_cases hi : i = 0
  · simp [hi]; omega
  have hmul := Nat.mul_le_mul_right (2*k) (show 1 ≤ i by omega)
  omega

private theorem upper (k x : Nat) (hk : 3 ≤ k) (h : InHost k x) :
    x ≤ (k-1) * (2*k) := by
  rcases h with h | ⟨i, hi, rfl⟩
  · have hmul := Nat.mul_le_mul_right (2*k) (show 1 ≤ k-1 by omega)
    omega
  exact Nat.mul_le_mul_right _ (by omega)

/-- Both possible steps are realized and the host admits no other starts or steps. -/
theorem arithmetic_iff (k a d : Nat) (hk : 3 ≤ k) :
    (0 < d ∧ ∀ i < k, InHost k (a + i*d)) ↔
    (a = 0 ∧ d = 1) ∨ (a = 0 ∧ d = 2*k) := by
  constructor
  · rintro ⟨hd, h⟩
    by_cases hs : a < k ∧ d < k
    · left
      have low : ∀ i < k, a + i*d < k := by
        intro i
        induction i with
        | zero => intro _; simpa using hs.1
        | succ i ih =>
          intro hi
          have hp := ih (by omega)
          apply below k _ hk (h _ hi)
          rw [Nat.succ_mul]
          omega
      have hl := low (k-1) (by omega)
      have hmul := Nat.mul_le_mul_left (k-1) (show 1 ≤ d by omega)
      have heq : d = 1 := by
        by_cases he : d = 1
        · exact he
        have := Nat.mul_lt_mul_of_pos_left (show 1 < d by omega)
          (show 0 < k-1 by omega)
        omega
      omega
    · right
      have h1 := h 1 (by omega)
      have h2 := h 2 (by omega)
      rw [Nat.one_mul] at h1
      rw [Nat.two_mul] at h2
      obtain ⟨i, _, hi⟩ := h1.resolve_left (by omega)
      obtain ⟨j, _, hj⟩ := h2.resolve_left (by omega)
      have hij : i+1 ≤ j := by
        by_cases hi' : i+1 ≤ j
        · exact hi'
        have := Nat.mul_le_mul_right (2*k) (show j ≤ i by omega)
        omega
      have hg := Nat.mul_le_mul_right (2*k) hij
      rw [Nat.succ_mul] at hg
      have hbig : 2*k ≤ d := by omega
      have hl := upper k _ hk (h (k-1) (by omega))
      have hmul := Nat.mul_le_mul_left (k-1) hbig
      have heq : d = 2*k := by
        by_cases he : d = 2*k
        · exact he
        have := Nat.mul_lt_mul_of_pos_left (show 2*k < d by omega)
          (show 0 < k-1 by omega)
        omega
      omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨by omega, fun i hi => Or.inl (by simpa using hi)⟩
    · exact ⟨by omega, fun i hi => Or.inr ⟨i, hi, (Nat.zero_add _).symm⟩⟩

theorem classification (k a d : Nat) (hk : 3 ≤ k) :
    (0 < d ∧ ∀ i < k, a + i*d ∈ first k ∨ a + i*d ∈ second k) ↔
    (a = 0 ∧ d = 1) ∨ (a = 0 ∧ d = 2*k) := by
  simp only [mem_host]
  exact arithmetic_iff k a d hk

/-- The two explicit lists are exactly the induced increasing k-APs. -/
theorem induced_edges (k : Nat) (e : List Nat) (hk : 3 ≤ k) :
    (∃ a d : Nat, 0 < d ∧ (∀ i < k, a + i*d ∈ first k ∨ a + i*d ∈ second k) ∧
        e = (List.range k).map (fun i => a + i*d)) ↔
      e ∈ [first k, second k] := by
  constructor
  · rintro ⟨a,d,hd,h,rfl⟩
    rcases (classification k a d hk).mp ⟨hd,h⟩ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simp [first]
    · simp [second]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl)
    · have h := (classification k 0 1 hk).mpr (Or.inl ⟨rfl,rfl⟩)
      exact ⟨0,1,h.1,h.2,by simp [first]⟩
    · have h := (classification k 0 (2*k) hk).mpr (Or.inr ⟨rfl,rfl⟩)
      exact ⟨0,2*k,h.1,h.2,by simp [second]⟩

#print axioms classification
#print axioms induced_edges
#print axioms first_good
#print axioms second_good
#print axioms overlap_one
end HostPair

/-! ## 9. Deletion -/
/-!
A lower bound parameterized by vertex deletion distance to maximum degree one.
No matching or decomposition certificate is required from the caller.
-/
set_option autoImplicit false
namespace Stability
open Association PairBound Distance

def Uniform (n k : Nat) (es : Family) : Prop := ∀ e ∈ es, Good n k e

/-- Turn the geometric deletion condition into concrete valid paired edges. -/
theorem groups {n k t : Nat} {es : Family} (h : Uniform n k es) (cost : Needs es t) :
    ∃ (ps : List (Edge × Edge)) (r : Family), ps.length = t ∧
      es.Perm (joined ps r) ∧
      (∀ p ∈ ps, Good n k p.1 ∧ Good n k p.2 ∧ 1 ≤ overlap p.1 p.2) ∧
      Uniform n k r := by
  obtain ⟨ps,r,size,perm,meet⟩ := extract cost
  have hg : ∀ e ∈ pack ps r, Good n k e :=
    fun e he => h e (perm.mem_iff.mpr he)
  refine ⟨ps,r,size,perm,?_,?_⟩
  · intro p hp
    have left : p.1 ∈ pack ps r := List.mem_append_left r
      (List.mem_flatMap.mpr ⟨p,hp,by simp⟩)
    have right : p.2 ∈ pack ps r := List.mem_append_left r
      (List.mem_flatMap.mpr ⟨p,hp,by simp⟩)
    obtain ⟨x,xa,xb⟩ := meet p hp
    refine ⟨hg _ left,hg _ right,?_⟩
    exact List.length_pos_of_mem (a := x) (List.mem_filter.mpr ⟨xb,by simpa using xa⟩)
  · intro a ha
    exact hg a (List.mem_append_right _ ha)

theorem independent_perm {es fs : Family} (h : es.Perm fs) :
    independent es = independent fs := by
  funext w
  exact (h.map avoids).all_eq

/-- Main counting inequality, including the nontruncation guard. -/
theorem lower {n k t : Nat} {es : Family} (h : Uniform n k es) (cost : Needs es t) :
    2*t ≤ es.length ∧
    2^n * (2^k - 1)^(es.length - 2*t) * ((2^k - 1)^2 + 1)^t ≤
      count n (independent es) * (2^k)^es.length := by
  obtain ⟨ps,r,size,perm,good,tail⟩ := groups h cost
  refine ⟨twice_le cost,?_⟩
  rw [independent_perm perm,perm.length_eq,← size]
  have len : (joined ps r).length - 2 * ps.length = r.length := by
    rw [joined_length]
    omega
  rw [len]
  exact paired n k ps r good tail

/-- A failed lower threshold gives an actual short deletion list. -/
theorem inverse {n k t : Nat} {es : Family} (h : Uniform n k es)
    (small : count n (independent es) * (2^k)^es.length <
      2^n * (2^k - 1)^(es.length - 2*t) * ((2^k - 1)^2 + 1)^t) :
    ∃ d : List Nat, d.length < t ∧ Clean d es := by
  apply Classical.byContradiction
  intro no
  have cost : Needs es t := by
    intro d hd
    exact Nat.le_of_not_lt (fun lt => no ⟨d,lt,hd⟩)
  exact Nat.not_lt_of_ge (lower h cost).2 small

/-- A one-intersection pair attains the lower bound at distance exactly one. -/
theorem sharpPair {n k : Nat} {a b : Edge} (ha : Good n k a) (hb : Good n k b)
    (one : overlap a b = 1) :
    Needs [a,b] 1 ∧ (∃ x, Clean [x] [a,b]) ∧
      count n (independent [a,b]) * (2^k)^2 = 2^n * ((2^k-1)^2 + 1) := by
  have pos : 0 < overlap a b := by omega
  obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp pos
  obtain ⟨xb,xa⟩ := List.mem_filter.mp hx
  obtain ⟨lo,hi⟩ := two_edges (a := a) (b := b) (x := x) (by simpa using xa) xb
  refine ⟨lo,⟨x,hi⟩,?_⟩
  rw [pair_exact n k a b ha hb,one]

/-- For every k at least three the coefficient is attained on the
progressions induced by an explicit set inside an interval. The count
here includes arbitrary bits outside the host on both sides. -/
theorem sharpAP (k : Nat) (hk : 3 ≤ k) :
    let es := [HostPair.first k, HostPair.second k]
    Needs es 1 ∧ (∃ x, Clean [x] es) ∧
    count (k*(2*k)) (independent es) * (2^k)^2 =
      2^(k*(2*k)) * ((2^k-1)^2 + 1) :=
  sharpPair (HostPair.first_good k hk) (HostPair.second_good k hk)
    (HostPair.overlap_one k hk)

#print axioms sharpAP
#print axioms lower
#print axioms inverse
#print axioms sharpPair
end Stability

/-! ## 10. Weighted -/
/-! Quantitative stability for all positive integer bit weights. -/
set_option autoImplicit false
namespace Stability
open PairBound Distance

def single (u v k : Nat) : Nat := (u+v)^k - u^k
def double (u v k : Nat) : Nat := (single u v k)^2 + u^(2*k-1)*v
def scale (u v n k : Nat) (es : Family) : Nat :=
  Bias.count u v n (independent es) * ((u+v)^k)^es.length

/-- This statement needs no certificate of which edges to pair. -/
theorem weighted {n k t : Nat} {es : Family} (u v : Nat) (hu : 0 < u) (hv : 0 < v)
    (hk : 1 ≤ k) (h : Uniform n k es) (cost : Needs es t) :
    2*t ≤ es.length ∧
    (u+v)^n * (single u v k)^(es.length - 2*t) * (double u v k)^t ≤ scale u v n k es := by
  obtain ⟨ps,r,size,perm,good,tail⟩ := groups h cost
  refine ⟨twice_le cost,?_⟩
  unfold scale
  rw [independent_perm perm,perm.length_eq,← size]
  have len : (joined ps r).length - 2 * ps.length = r.length := by
    rw [joined_length]
    omega
  rw [len]
  exact BiasPair.paired u v hu hv n k hk ps r good tail

theorem at_distance {n k : Nat} {es : Family} (u v : Nat) (hu : 0 < u) (hv : 0 < v)
    (hk : 1 ≤ k) (h : Uniform n k es) :
    2 * distance es ≤ es.length ∧
    (u+v)^n * (single u v k)^(es.length - 2 * distance es) *
      (double u v k)^(distance es) ≤ scale u v n k es :=
  weighted u v hu hv hk h (distance_spec es).1

theorem weighted_inverse {n k t : Nat} {es : Family} (u v : Nat) (hu : 0 < u) (hv : 0 < v)
    (hk : 1 ≤ k) (h : Uniform n k es)
    (small : scale u v n k es <
      (u+v)^n * (single u v k)^(es.length - 2*t) * (double u v k)^t) :
    ∃ d : List Nat, d.length < t ∧
      (es.filter (survives d)).Pairwise (fun a b => ∀ x ∈ a, x ∉ b) := by
  apply Classical.byContradiction
  intro no
  have cost : Needs es t := by
    intro d hd
    exact Nat.le_of_not_lt (fun lt => no ⟨d,lt,(clean_iff d es).mp hd⟩)
  exact Nat.not_lt_of_ge (weighted u v hu hv hk h cost).2 small

def exampleEdges (k : Nat) := [HostPair.first k, HostPair.second k]

theorem exact_AP (u v k : Nat) (hk : 3 ≤ k) :
    distance (exampleEdges k) = 1 ∧
    scale u v (k*(2*k)) k (exampleEdges k) = (u+v)^(k*(2*k)) * double u v k := by
  obtain ⟨lo,⟨x,hi⟩,_⟩ := sharpAP k hk
  exact ⟨distance_eq lo ⟨[x],hi,rfl⟩,
    BiasPair.pair_one u v _ k _ _ (HostPair.first_good k hk)
      (HostPair.second_good k hk) (HostPair.overlap_one k hk)⟩

/-- Even a proposed rational replacement num/den for the integer double
factor cannot be larger if it holds on the specified progression example. -/
theorem optimal_AP {u v k num den : Nat} (hk : 3 ≤ k) (hw : 0 < u+v)
    (claim : (u+v)^(k*(2*k)) * num ≤ scale u v (k*(2*k)) k (exampleEdges k) * den) :
    num ≤ double u v k * den := by
  rw [(exact_AP u v k hk).2, Nat.mul_assoc] at claim
  exact Nat.le_of_mul_le_mul_left claim (Nat.pow_pos hw)

#print axioms at_distance
#print axioms weighted_inverse
#print axioms exact_AP
#print axioms optimal_AP
end Stability

/-! ## 11. Penalty -/
/-!
The smallest bonus from two intersecting uniform edges occurs exactly
when their intersection has size one. The bit weights are both positive.
-/

set_option autoImplicit false
namespace Penalty

theorem sharp (u v k s : Nat) (hu : 0 < u) (hv : 0 < v) (hs : 1 ≤ s) (sk : s ≤ k) :
    u^(2*k-1)*v ≤ u^(2*k-s)*((u+v)^s-u^s) ∧
    (u^(2*k-1)*v = u^(2*k-s)*((u+v)^s-u^s) ↔ s = 1) := by
  by_cases one : s = 1
  · subst s
    simp
  obtain ⟨r, rfl⟩ : ∃ r : Nat, s = r + 1 := ⟨s - 1, by omega⟩
  have larger : u^r < (u+v)^r :=
    Nat.pow_lt_pow_left (by omega) (by omega)
  have diff : u^r*v < (u+v)^(r+1) - u^(r+1) := by
    have step := Nat.mul_lt_mul_of_pos_right larger (show 0 < u+v by omega)
    rw [Nat.pow_succ, Nat.pow_succ]
    rw [Nat.mul_add (u^r)] at step
    omega
  have h : u^(2*k-1)*v < u^(2*k-(r+1))*((u+v)^(r+1)-u^(r+1)) := by
    rw [show 2*k-1 = (2*k-(r+1)) + r by omega, Nat.pow_add, Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left diff (Nat.pow_pos hu)
  exact ⟨Nat.le_of_lt h, iff_of_false (Nat.ne_of_lt h) one⟩

end Penalty

/-! ## 12. Shapes -/
/-!
# Deletion distance of a disjoint family of single edges and intersecting pairs

A pair with a common site costs one deletion. Disjointness of its support
from all later edges prevents the same payment from helping the tail.
The argument works for arbitrary edge occurrences, without uniformity
or a restriction on ambient size.
-/

set_option autoImplicit false
namespace Rigidity
open Association PairBound Distance Stability

def Apart (es fs : Family) : Prop :=
  ∀ e ∈ es, ∀ f ∈ fs, ∀ i ∈ e, i ∉ f

def Singles : Family → Prop
  | [] => True
  | e :: es => Apart [e] es ∧ Singles es

def Shape : List (Edge × Edge) → Family → Prop
  | [], es => Singles es
  | p :: ps, es =>
    overlap p.1 p.2 = 1 ∧ Apart [p.1,p.2] (joined ps es) ∧ Shape ps es

def Decomposition (es : Family) (t : Nat) : Prop :=
  ∃ (ps : List (Edge × Edge)) (r : Family),
    ps.length = t ∧ es.Perm (joined ps r) ∧ Shape ps r

private theorem singles_clean {es : Family} (h : Singles es) : Clean [] es := by
  induction es with
  | nil => exact List.Pairwise.nil
  | cons e es ih =>
    obtain ⟨apart, rest⟩ := h
    refine List.pairwise_cons.mpr ⟨?_, ih rest⟩
    intro f hf i hi hif
    exact False.elim (apart e (by simp) f hf i hi hif)

private theorem erase_outside {d : List Nat} {es : Family} {x : Nat}
    (outside : ∀ e ∈ es, x ∉ e) (h : Clean d es) : Clean (d.erase x) es := by
  have keep (e : Edge) (he : e ∈ es) (hit : Hit d e) : Hit (d.erase x) e := by
    obtain ⟨y, hy, hyd⟩ := hit
    have ne : y ≠ x := fun hxy => outside e he (hxy ▸ hy)
    exact ⟨y, hy, (List.mem_erase_of_ne ne).mpr hyd⟩
  refine List.Pairwise.imp_of_mem ?_ h
  intro a b ha hb sep i hi hib
  exact (sep i hi hib).imp (keep a ha) (keep b hb)

private theorem pair_cost {a b : Edge} {es : Family} {t : Nat}
    (shared : overlap a b = 1) (apart : Apart [a,b] es) (lo : Needs es t)
    (up : ∃ d, Clean d es ∧ d.length = t) :
    Needs (a :: b :: es) (t+1) ∧ ∃ d, Clean d (a :: b :: es) ∧ d.length = t+1 := by
  have pos : 0 < overlap a b := by omega
  obtain ⟨i, hi⟩ := List.length_pos_iff_exists_mem.mp pos
  obtain ⟨hib, hia⟩ := List.mem_filter.mp hi
  have ia : i ∈ a := of_decide_eq_true hia
  constructor
  · intro d hd
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp hd
    have clean : Clean d es := (List.pairwise_cons.mp tail).2
    have payment : ∃ x ∈ d, ∀ e ∈ es, x ∉ e := by
      rcases first b (by simp) i ia hib with ⟨x, hxa, hxd⟩ | ⟨x, hxb, hxd⟩
      · exact ⟨x, hxd, fun e he => apart a (by simp) e he x hxa⟩
      · exact ⟨x, hxd, fun e he => apart b (by simp) e he x hxb⟩
    obtain ⟨x, hxd, outside⟩ := payment
    have bound := lo (d.erase x) (erase_outside outside clean)
    rw [List.length_erase_of_mem hxd] at bound
    have hpos := List.length_pos_of_mem hxd
    omega
  · obtain ⟨d, hd, hl⟩ := up
    exact ⟨i :: d, pay ia hib hd, by simp [hl]⟩

private theorem shape_bounds {ps : List (Edge × Edge)} {es : Family} (h : Shape ps es) :
    Needs (joined ps es) ps.length ∧
      ∃ d, Clean d (joined ps es) ∧ d.length = ps.length := by
  induction ps with
  | nil => exact ⟨fun _ _ => Nat.zero_le _, [], singles_clean h, rfl⟩
  | cons p ps ih =>
    obtain ⟨shared, apart, rest⟩ := h
    obtain ⟨lo, up⟩ := ih rest
    exact pair_cost shared apart lo up

theorem shape_distance {es : Family} {t : Nat} (h : Decomposition es t) :
    distance es = t := by
  obtain ⟨ps, r, size, perm, shape⟩ := h
  obtain ⟨lo, d, hd, hl⟩ := shape_bounds shape
  rw [← size]
  exact distance_eq (fun u hu => lo u (hu.perm perm separated_symm))
    ⟨d, hd.perm perm.symm separated_symm, hl⟩

#print axioms shape_distance
end Rigidity

/-! ## 13. Rigidity -/
/-!
Equality classification. A part is either one edge or two edges intersecting
in exactly one vertex. Different parts must have disjoint vertex supports.
-/
set_option autoImplicit false
namespace Rigidity
open Association PairBound Distance Stability

private theorem sandwich {A B C D T : Nat} (ha : 0 < A) (hb : 0 < B)
    (ac : A ≤ C) (bd : B ≤ D) (ct : C * D ≤ T) :
    A * B = T ↔ A = C ∧ B = D ∧ C * D = T := by
  constructor
  · intro h
    have ea : A = C := by
      apply Classical.byContradiction
      intro ne
      have lt := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_le_of_ne ac ne) hb
      have le := Nat.le_trans (Nat.mul_le_mul_left C bd) ct
      exact Nat.ne_of_lt (Nat.lt_of_lt_of_le lt le) h
    have eb : B = D := by
      apply Classical.byContradiction
      intro ne
      have lt := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_le_of_ne bd ne) ha
      rw [ea] at lt h
      exact Nat.ne_of_lt (Nat.lt_of_lt_of_le lt ct) h
    exact ⟨ea,eb,by rw [← ea,← eb,h]⟩
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

def Tight (u v n k : Nat) (es : Family) (x : Nat) (P : Prop) : Prop :=
  0 < x ∧ (u+v)^n * x ≤ scale u v n k es ∧
    ((u+v)^n * x = scale u v n k es ↔ P)

variable {u v n k : Nat} {es fs : Family} {x y : Nat} {P Q : Prop}

private theorem join (hu : 0 < u) (hv : 0 < v)
    (he : Uniform n k es) (hf : Uniform n k fs)
    (a : Tight u v n k es x P) (b : Tight u v n k fs y Q) :
    Tight u v n k (es ++ fs) (x*y) (P ∧ Apart es fs ∧ Q) := by
  have hw : 0 < u+v := by omega
  have hwN : 0 < (u+v)^n := Nat.pow_pos hw
  have hwK : 0 < (u+v)^k := Nat.pow_pos hw
  let X := Bias.count u v n (independent es)
  let Y := Bias.count u v n (independent fs)
  let Z := Bias.count u v n (meet (independent es) (independent fs))
  let D := ((u+v)^k)^es.length * ((u+v)^k)^fs.length
  have hd : 0 < D := Nat.mul_pos (Nat.pow_pos hwK) (Nat.pow_pos hwK)
  have aa : scale u v n k es * scale u v n k fs = (X*Y)*D := by
    unfold scale X Y D
    ac_rfl
  have bb : (u+v)^n * scale u v n k (es ++ fs) = ((u+v)^n * Z)*D := by
    unfold scale Z D
    rw [independent_append,List.length_append,Nat.pow_add]
    ac_rfl
  have cross : scale u v n k es * scale u v n k fs ≤
      (u+v)^n * scale u v n k (es ++ fs) := by
    rw [aa,bb]
    exact Nat.mul_le_mul_right D (Bias.harris u v n _ _
      (independent_decreasing es) (independent_decreasing fs))
  have ce : scale u v n k es * scale u v n k fs =
      (u+v)^n * scale u v n k (es ++ fs) ↔ Apart es fs := by
    rw [aa,bb]
    have iff := (Strict.equality_iff u v n _ _ hu hv
      (independent_decreasing es) (independent_decreasing fs)).trans
      (Support.disjoint_iff n k es fs he hf)
    exact ⟨fun h => iff.mp (Nat.mul_right_cancel hd h),
      fun h => congrArg (fun z => z * D) (iff.mpr h)⟩
  have rearr : (u+v)^n * ((u+v)^n * (x*y)) =
      ((u+v)^n*x) * ((u+v)^n*y) := by ac_rfl
  refine ⟨Nat.mul_pos a.1 b.1,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ hwN
    rw [rearr]
    exact Nat.le_trans (Nat.mul_le_mul a.2.1 b.2.1) cross
  · have iff := sandwich (Nat.mul_pos hwN a.1) (Nat.mul_pos hwN b.1) a.2.1 b.2.1 cross
    rw [a.2.2,b.2.2,ce,← rearr] at iff
    constructor
    · intro h
      obtain ⟨p,q,d⟩ := iff.mp (congrArg (fun z => (u+v)^n*z) h)
      exact ⟨p,d,q⟩
    · rintro ⟨p,d,q⟩
      exact Nat.mul_left_cancel hwN (iff.mpr ⟨p,q,d⟩)

private theorem one (u v : Nat) (hv : 0 < v) (hk : 1 ≤ k) {a : Edge} (h : Good n k a) :
    Tight u v n k [a] (single u v k) True := by
  have eq : (u+v)^n * single u v k = scale u v n k [a] := by
    have hc := Bias.count_avoids u v n a h.1 h.2.1
    rw [h.2.2, Nat.mul_comm ((u+v)^k)] at hc
    have eq : independent [a] = avoids a := by
      funext w
      simp [independent, allEvents]
    simpa [scale,single,eq] using hc.symm
  have pos : 0 < single u v k :=
    Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (by omega) (by omega))
  exact ⟨pos, Nat.le_of_eq eq, iff_true_intro eq⟩

private theorem two (hu : 0 < u) (hv : 0 < v) {a b : Edge}
    (ha : Good n k a) (hb : Good n k b) (hs : 1 ≤ overlap a b) :
    Tight u v n k [a,b] (double u v k) (overlap a b = 1) := by
  have sk : overlap a b ≤ k :=
    Nat.le_trans (List.length_filter_le _ b) (Nat.le_of_eq hb.2.2)
  obtain ⟨le,iff⟩ := Penalty.sharp u v k (overlap a b) hu hv hs sk
  have eq : scale u v n k [a,b] =
      (u+v)^n * ((single u v k)^2 +
        u^(2*k - overlap a b) * ((u+v)^(overlap a b) - u^(overlap a b))) :=
    BiasPair.pair_exact u v n k a b ha hb
  have hw : 0 < (u+v)^n := Nat.pow_pos (by omega)
  unfold Tight double
  rw [eq]
  refine ⟨Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos hu) hv) (Nat.le_add_left _ _),
    Nat.mul_le_mul_left _ (Nat.add_le_add_left le _),?_⟩
  exact ⟨fun h => iff.mp (Nat.add_left_cancel (Nat.mul_left_cancel hw h)),
    fun h => by rw [iff.mpr h]⟩


private theorem singles (hu : 0 < u) (hv : 0 < v) (hk : 1 ≤ k)
    (he : Uniform n k es) :
    Tight u v n k es ((single u v k)^es.length) (Singles es) := by
  induction es with
  | nil =>
    have hi : independent [] = fun _ => true := rfl
    simp [Tight,scale,hi,Bias.count_true,Singles]
  | cons e es ih =>
    have h : Good n k e := he e (by simp)
    have first : Uniform n k [e] := by simpa [Uniform] using h
    have rest : Uniform n k es := fun f hf => he f (by simp [hf])
    have eq := join hu hv first rest (one u v hv hk h) (ih rest)
    rw [List.length_cons,Nat.pow_succ,Nat.mul_comm]
    simpa [Singles] using eq

private theorem uniform_split {p : Edge × Edge} {ps : List (Edge × Edge)}
    (h : Uniform n k (joined (p :: ps) es)) :
    Uniform n k [p.1,p.2] ∧ Uniform n k (joined ps es) := by
  change Uniform n k ([p.1,p.2] ++ joined ps es) at h
  exact ⟨fun a ha => h a (List.mem_append_left _ ha),
         fun b hb => h b (List.mem_append_right _ hb)⟩

theorem parts (hu : 0 < u) (hv : 0 < v) (hk : 1 ≤ k)
    (ps : List (Edge × Edge)) (he : Uniform n k (joined ps es))
    (meets : ∀ p ∈ ps, 1 ≤ overlap p.1 p.2) :
    Tight u v n k (joined ps es)
      ((single u v k)^es.length * (double u v k)^ps.length) (Shape ps es) := by
  induction ps with
  | nil => simpa [joined,Shape] using singles hu hv hk (es := es) he
  | cons p ps ih =>
    obtain ⟨first,rest⟩ := uniform_split he
    have a := two hu hv (first p.1 (by simp)) (first p.2 (by simp)) (meets p (by simp))
    have b := ih rest (fun q hq => meets q (by simp [hq]))
    have eq := join hu hv first rest a b
    rw [List.length_cons,Nat.pow_succ,← Nat.mul_assoc,Nat.mul_comm _ (double u v k)]
    exact eq

private theorem at_parts {t : Nat} {ps : List (Edge × Edge)} {r : Family}
    (hu : 0 < u) (hv : 0 < v) (hk : 1 ≤ k) (he : Uniform n k es)
    (size : ps.length = t) (p : es.Perm (joined ps r))
    (meets : ∀ q ∈ ps, 1 ≤ overlap q.1 q.2) :
    (u+v)^n * (single u v k)^(es.length-2*t) * (double u v k)^t =
      scale u v n k es ↔ Shape ps r := by
  have hg : Uniform n k (joined ps r) := fun a ha => he a (p.mem_iff.mpr ha)
  have len : es.length-2*t = r.length := by
    rw [p.length_eq,joined_length,size]
    omega
  have same : scale u v n k es = scale u v n k (joined ps r) := by
    unfold scale
    rw [independent_perm p,p.length_eq]
  rw [same,len,← size,Nat.mul_assoc]
  exact (parts hu hv hk ps hg meets).2.2

/-- Equality at a certified lower bound t on deletion distance. -/
theorem equality {t : Nat} (hu : 0 < u) (hv : 0 < v) (hk : 1 ≤ k)
    (he : Uniform n k es) (cost : Needs es t) :
    (u+v)^n * (single u v k)^(es.length-2*t) * (double u v k)^t =
      scale u v n k es ↔ Decomposition es t := by
  constructor
  · intro eq
    obtain ⟨ps,r,size,p,good,_⟩ := groups he cost
    exact ⟨ps,r,size,p,(at_parts hu hv hk he size p
      (fun q hq => (good q hq).2.2)).mp eq⟩
  · rintro ⟨ps,r,size,p,shape⟩
    apply (at_parts hu hv hk he size p ?_).mpr shape
    suffices aux : ∀ (qs : List (Edge × Edge)), Shape qs r →
        ∀ q ∈ qs, 1 ≤ overlap q.1 q.2 from aux ps shape
    intro qs
    induction qs with
    | nil => simp
    | cons a qs ih =>
      intro sh q hq
      rcases List.mem_cons.mp hq with eq | mem
      · subst q
        exact Nat.le_of_eq sh.1.symm
      · exact ih sh.2.2 q mem

/-- The sharp product, with no certificate hypotheses, and all equality cases. -/
theorem classification (hu : 0 < u) (hv : 0 < v) (hk : 1 ≤ k)
    (he : Uniform n k es) :
    let t := distance es
    let rhs := (u+v)^n * (single u v k)^(es.length-2*t) * (double u v k)^t
    2*t ≤ es.length ∧ rhs ≤ scale u v n k es ∧
       (rhs = scale u v n k es ↔ ∃ j, Decomposition es j) := by
  obtain ⟨len,le⟩ := at_distance u v hu hv hk he
  refine ⟨len,le,(equality hu hv hk he (distance_spec es).1).trans ?_⟩
  constructor
  · exact fun h => ⟨_,h⟩
  · rintro ⟨j,h⟩
    exact (shape_distance h).symm ▸ h

#print axioms parts
#print axioms equality
#print axioms classification
end Rigidity

namespace Rigidity
open Association PairBound Distance Stability

/-- Unweighted independent sets, evaluated with exact integer counts. -/
theorem fair {n k : Nat} {es : Family} (hk : 1 ≤ k) (he : Uniform n k es) :
    let t := distance es
    let rhs := 2^n * (2^k-1)^(es.length-2*t) * ((2^k-1)^2+1)^t
    2*t ≤ es.length ∧ rhs ≤ count n (independent es) * (2^k)^es.length ∧
       (rhs = count n (independent es) * (2^k)^es.length ↔ ∃ j, Decomposition es j) := by
  simpa only [single, double, scale, Bias.fair_count, Nat.one_pow, Nat.mul_one,
    show (1:Nat)+1=2 from rfl] using
    (classification (u := 1) (v := 1) (by decide) (by decide) hk he)

/-- A threshold test for triples. Any integer t certified as a lower bound
on the deletion distance is sufficient. -/
theorem triples_test {n t R : Nat} {es : Family} (he : Uniform n 3 es)
    (cost : Needs es t) (win : 2^R * 8^es.length <
      2^n * 7^(es.length-2*t) * 50^t) :
    2^R < count n (independent es) := by
  have lb : 2^n * 7^(es.length-2*t) * 50^t ≤ count n (independent es) * 8^es.length :=
    (lower he cost).2
  have := Nat.lt_of_lt_of_le win lb
  exact Nat.lt_of_not_le (fun h => Nat.not_lt_of_ge (Nat.mul_le_mul_right _ h) this)

/-- The two triples on the five sites 0,1,2,6,12 in increasing site order. -/
theorem five_sites :
    count 5 (independent [[0,1,2],[0,3,4]]) = 25 ∧
    distance [[0,1,2],[0,3,4]] = 1 := by
  refine ⟨by decide, ?_⟩
  obtain ⟨lo,hi⟩ := two_edges (a := [0,1,2]) (b := [0,3,4]) (x := 0)
    (by decide) (by decide)
  exact distance_eq lo ⟨[0],hi,rfl⟩

#print axioms fair
#print axioms triples_test
#print axioms five_sites
end Rigidity

#print axioms Distance.clean_iff
#print axioms Distance.distance_spec
#print axioms Distance.extract
#print axioms Penalty.sharp
