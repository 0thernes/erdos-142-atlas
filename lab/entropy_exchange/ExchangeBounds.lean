/- SPDX-License-Identifier: Apache-2.0 -/
import Std

/-!
# Exchange bounds for progression-free counts

Sections through Rigidity reproduce the earlier sharp avoidance library.
The new development starts at PeelCap. The final namespace is Amplify.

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


/-!
# Exact one-vertex optimization at the degree-five threshold

Hosts are duplicate-free lists understood up to membership. All scores
are compared as positive fractions by exact cross multiplication.
-/

namespace PeelCap
open Distance

def induced (E : Family) (V : List Nat) : Family :=
  E.filter (fun e => decide (e ⊆ V))

def degree (E : Family) (V : List Nat) (x : Nat) : Nat :=
  ((induced E V).filter (fun e => decide (x ∈ e))).length

def Capped (E : Family) (V : List Nat) : Prop :=
  ∀ x ∈ V, degree E V x ≤ 5

def num (v m t : Nat) := 2^v * 7^m * 50^t
def den (m t : Nat) := 8^m * 49^t

theorem den_pos (m t : Nat) : 0 < den m t :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))

def ScoreLE (v m t w p u : Nat) : Prop :=
  num v m t * den p u ≤ num w p u * den m t

def scoreLE (E : Family) (U V : List Nat) : Prop :=
  ScoreLE U.length (induced E U).length (distance (induced E U))
    V.length (induced E V).length (distance (induced E V))

def scoreLT (E : Family) (U V : List Nat) : Prop := ¬scoreLE E V U

def Maximizes (E : Family) (A V : List Nat) : Prop :=
  V.Nodup ∧ V ⊆ A ∧ ∀ U : List Nat, U.Nodup → U ⊆ A → scoreLE E U V

theorem mem_induced {E : Family} {V : List Nat} {e : Block} :
    e ∈ induced E V ↔ e ∈ E ∧ e ⊆ V := by
  simp only [induced, List.mem_filter, decide_eq_true_eq]

theorem induced_cons (e : Block) (E : Family) (V : List Nat) :
    induced (e :: E) V = if e ⊆ V then e :: induced E V else induced E V := by
  simp [induced, List.filter_cons]

theorem induced_mono (E : Family) {U V : List Nat} (sub : U ⊆ V) :
    (induced E U).Sublist (induced E V) := by
  induction E with
  | nil => exact .slnil
  | cons e E ih =>
    rw [induced_cons, induced_cons]
    by_cases hu : e ⊆ U
    · simp only [hu, List.Subset.trans hu sub, ↓reduceIte]
      exact ih.cons_cons _
    · simp only [hu, ↓reduceIte]
      split
      · exact ih.cons _
      · exact ih

theorem distance_mono (E : Family) {U V : List Nat} (sub : U ⊆ V) :
    distance (induced E U) ≤ distance (induced E V) := by
  obtain ⟨d, hd, len⟩ := (distance_spec (induced E V)).2
  rw [← len]
  exact (distance_spec _).1 d (List.Pairwise.sublist (induced_mono E sub) hd)

private theorem lift_clean (E : Family) {U V d : List Nat} {x : Nat}
    (extend : ∀ i ∈ V, i ≠ x → i ∈ U) (h : Clean d (induced E U)) :
    Clean (x :: d) (induced E V) := by
  have ready : ∀ e : Block, e ⊆ V → x ∉ e → e ⊆ U := by
    intro e sub nx i hi
    exact extend i (sub hi) (fun eq => nx (eq ▸ hi))
  have h' := clean_cons (x := x) h
  unfold Clean induced at h' ⊢
  rw [List.pairwise_filter] at h' ⊢
  apply List.Pairwise.imp _ h'
  intro e f hold me mf y ye yf
  by_cases xe : x ∈ e
  · exact .inl ⟨x, xe, by simp⟩
  by_cases xf : x ∈ f
  · exact .inr ⟨x, xf, by simp⟩
  exact hold (decide_eq_true (ready e (of_decide_eq_true me) xe))
    (decide_eq_true (ready f (of_decide_eq_true mf) xf)) y ye yf

theorem distance_extend (E : Family) {U V : List Nat} {x : Nat}
    (extend : ∀ i ∈ V, i ≠ x → i ∈ U) :
    distance (induced E V) ≤ distance (induced E U) + 1 := by
  obtain ⟨d, hd, len⟩ := (distance_spec (induced E U)).2
  rw [← len]
  exact (distance_spec _).1 (x :: d) (lift_clean E extend hd)

theorem distance_cons (E : Family) (x : Nat) (V : List Nat) :
    distance (induced E (x :: V)) ≤ distance (induced E V) + 1 := by
  apply distance_extend (x := x)
  intro i hi ne
  exact (List.mem_cons.mp hi).resolve_left ne

theorem distance_erase (E : Family) (V : List Nat) (x : Nat) :
    distance (induced E V) ≤ distance (induced E (V.erase x)) + 1 := by
  apply distance_extend (x := x)
  intro i hi ne
  exact (List.mem_erase_of_ne ne).mpr hi

end PeelCap


/-!
# The exact one-site threshold

The correction varies by a factor of at most 50/49 after a single edit.
The integer inequalities below already decide the direction at degrees five and six.
-/
set_option autoImplicit false
namespace PeelCap
open Distance

private theorem ratio_low {d r : Nat} (h : d ≤ 5) (hr : r ≤ 1) :
    8^d * 49^r < 2 * 7^d * 50^r := by
  have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  have hq : r = 0 ∨ r = 1 := by omega
  rcases hd with h | h | h | h | h | h <;> subst d <;>
    rcases hq with h | h <;> subst r <;> decide

private theorem ratio_high {d r : Nat} (h : 6 ≤ d) (hr : r ≤ 1) :
    2 * 7^d * 50^r < 8^d * 49^r := by
  have s : 2 * 7^6 * 50^r < 8^6 * 49^r := by
    have hq : r = 0 ∨ r = 1 := by omega
    rcases hq with hq | hq <;> subst r <;> decide
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.pow_add, Nat.pow_add]
  calc
    _ = 2 * 7^6 * 50^r * 7^n := by ac_rfl
    _ < 8^6 * 49^r * 7^n := Nat.mul_lt_mul_of_pos_right s (Nat.pow_pos (by decide))
    _ ≤ 8^6 * 49^r * 8^n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by ac_rfl

private theorem step {v m t d r : Nat} (hr : r ≤ 1) :
    (d ≤ 5 → ¬ScoreLE (v+1) (m+d) (t+r) v m t) ∧
    (6 ≤ d → ¬ScoreLE v m t (v+1) (m+d) (t+r)) := by
  let c := num v m t * den m t
  have pc : 0 < c := Nat.mul_pos
    (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
      (Nat.pow_pos (by decide))) (den_pos m t)
  have a : num (v+1) (m+d) (t+r) * den m t = c * (2 * 7^d * 50^r) := by
    unfold c num
    rw [Nat.pow_succ, Nat.pow_add, Nat.pow_add]
    ac_rfl
  have b : num v m t * den (m+d) (t+r) = c * (8^d * 49^r) := by
    unfold c den
    rw [Nat.pow_add, Nat.pow_add]
    ac_rfl
  unfold ScoreLE
  rw [a, b]
  exact ⟨fun h => Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left (ratio_low h hr) pc),
    fun h => Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left (ratio_high h hr) pc)⟩

theorem edges_erase (E : Family) {V : List Nat} (hv : V.Nodup) (x : Nat) :
    (induced E V).length = (induced E (V.erase x)).length + degree E V x := by
  unfold degree
  induction E with
  | nil => rfl
  | cons e E ih =>
    rw [induced_cons, induced_cons]
    by_cases h : e ⊆ V
    · by_cases hx : x ∈ e
      · have miss : ¬e ⊆ V.erase x := fun he => hv.not_mem_erase (he hx)
        simp only [h, miss, ↓reduceIte, List.filter_cons, decide_eq_true hx,
          List.length_cons]
        omega
      · have keep : e ⊆ V.erase x := by
          intro i hi
          exact (List.mem_erase_of_ne (show i ≠ x from fun eq => hx (eq ▸ hi))).mpr (h hi)
        simp only [h, keep, ↓reduceIte, List.filter_cons, decide_eq_true_eq, hx,
          List.length_cons]
        omega
    · have miss : ¬e ⊆ V.erase x := fun he => h (List.Subset.trans he List.erase_subset)
      simp only [h, miss, ↓reduceIte]
      exact ih

theorem erase_threshold (E : Family) {V : List Nat} {x : Nat}
    (hv : V.Nodup) (hx : x ∈ V) :
    (degree E V x ≤ 5 → scoreLT E (V.erase x) V) ∧
    (6 ≤ degree E V x → scoreLT E V (V.erase x)) := by
  obtain ⟨r, eq⟩ := Nat.exists_eq_add_of_le
    (distance_mono E (List.erase_subset (a := x) (l := V)))
  have hr : r ≤ 1 := by
    have := distance_erase E V x
    omega
  have len : V.length = (V.erase x).length + 1 := (List.perm_cons_erase hx).length_eq
  unfold scoreLT scoreLE
  rw [len, edges_erase E hv x, eq]
  exact step hr

theorem optimal_cap {E : Family} {A V : List Nat} (best : Maximizes E A V) :
    Capped E V := by
  intro x hx
  apply Nat.le_of_not_gt
  intro h
  exact (erase_threshold E best.1 hx).2 h
    (best.2.2 _ (best.1.erase x) (List.Subset.trans List.erase_subset best.2.1))

theorem outside {E : Family} {A V : List Nat} {x : Nat}
    (best : Maximizes E A V) (xa : x ∈ A) (xv : x ∉ V) :
    6 ≤ degree E (x :: V) x := by
  have nd := List.nodup_cons.mpr ⟨xv, best.1⟩
  apply Nat.le_of_not_gt
  intro h
  have lt := (erase_threshold E nd (List.mem_cons_self (a := x) (l := V))).1
    (show degree E (x :: V) x ≤ 5 by omega)
  rw [List.erase_cons_head] at lt
  exact lt (best.2.2 _ nd (List.cons_subset.mpr ⟨xa, best.2.1⟩))

private theorem transitive {a b c d e f : Nat} (pos : 0 < d)
    (u : a * d ≤ c * b) (v : c * f ≤ e * d) : a * f ≤ e * b := by
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ = a * d * f := by ac_rfl
    _ ≤ c * b * f := Nat.mul_le_mul_right _ u
    _ = c * f * b := by ac_rfl
    _ ≤ e * d * b := Nat.mul_le_mul_right _ v
    _ = _ := by ac_rfl

theorem score_trans {E : Family} {U V W : List Nat}
    (uv : scoreLE E U V) (vw : scoreLE E V W) : scoreLE E U W :=
  transitive (den_pos _ _) uv vw

theorem cap_mono {E : Family} {U V : List Nat} (sub : U ⊆ V) (cap : Capped E V) :
    Capped E U := by
  intro x hx
  exact Nat.le_trans ((induced_mono E sub).filter (fun e => decide (x ∈ e))).length_le
    (cap x (sub hx))

private theorem missed {U V : List Nat} (sub : U ⊆ V) (bad : ¬V ⊆ U) :
    ∃ x ∈ V, U ⊆ V.erase x := by
  have h : ¬∀ x ∈ V, x ∈ U := fun ok => bad (fun {i} hi => ok i hi)
  obtain ⟨x, hx⟩ := Classical.not_forall.mp h
  obtain ⟨inV, out⟩ := Classical.not_imp.mp hx
  refine ⟨x, inV, ?_⟩
  intro i hi
  exact (List.mem_erase_of_ne (show i ≠ x from fun eq => out (eq ▸ hi))).mpr (sub hi)

theorem capped_le {E : Family} {U V : List Nat} (cap : Capped E V)
    (nd : V.Nodup) (nu : U.Nodup) (sub : U ⊆ V) : scoreLE E U V := by
  by_cases h : V ⊆ U
  · have len := Nat.le_antisymm (nu.length_le_of_subset sub) (nd.length_le_of_subset h)
    have l := induced_mono E sub
    have eq := l.eq_of_length (Nat.le_antisymm l.length_le (induced_mono E h).length_le)
    unfold scoreLE ScoreLE
    rw [len, eq]
    exact Nat.le_refl _
  · obtain ⟨x, hx, keep⟩ := missed sub h
    have le := capped_le (cap_mono List.erase_subset cap) (nd.erase x) nu keep
    have lt := (erase_threshold E nd hx).1 (cap x hx)
    exact score_trans le (Nat.le_of_lt (Nat.lt_of_not_le lt))
termination_by V.length
decreasing_by
  have eq : V.length = (V.erase x).length + 1 := (List.perm_cons_erase hx).length_eq
  omega

theorem capped_strict {E : Family} {U V : List Nat} (cap : Capped E V)
    (nd : V.Nodup) (nu : U.Nodup) (sub : U ⊆ V) (proper : ¬V ⊆ U) :
    scoreLT E U V := by
  obtain ⟨x, hx, keep⟩ := missed sub proper
  have le := capped_le (cap_mono List.erase_subset cap) (nd.erase x) nu keep
  intro rev
  exact (erase_threshold E nd hx).1 (cap x hx) (score_trans rev le)

theorem capped_iff {E : Family} {V : List Nat} (nd : V.Nodup) :
    Capped E V ↔ Maximizes E V V :=
  ⟨fun h => ⟨nd, List.Subset.refl _, fun _ nu sub => capped_le h nd nu sub⟩,
    optimal_cap⟩

theorem capped_unique {E : Family} {U V : List Nat} (nd : V.Nodup)
    (cap : Capped E V) (best : Maximizes E V U) : U.Perm V := by
  have back : V ⊆ U := Classical.byContradiction fun bad =>
    capped_strict cap nd best.1 best.2.1 bad (best.2.2 _ nd (List.Subset.refl _))
  exact (List.perm_ext_iff_of_nodup best.1 nd).mpr (fun _ => ⟨fun hi => best.2.1 hi, fun hi => back hi⟩)

#print axioms edges_erase
#print axioms erase_threshold
#print axioms optimal_cap
#print axioms outside
#print axioms capped_strict
#print axioms capped_iff
#print axioms capped_unique
end PeelCap


/-!
# Equal-size exchanges in the corrected triple objective

The inequalities are products of naturals with positive denominators.
An edge saving of h defeats the loss of at most d distance units whenever
7^h * 50^d < 8^h * 49^d. In particular h = 1 works through d = 6.
Only vertices removed from the old host enter this sufficient condition.
-/
set_option autoImplicit false
namespace SixExchange
open Distance PeelCap

def scoreLT (E : Family) (B C : List Nat) : Prop :=
  num B.length (induced E B).length (distance (induced E B)) *
    den (induced E C).length (distance (induced E C)) <
  num C.length (induced E C).length (distance (induced E C)) *
    den (induced E B).length (distance (induced E B))

/-- Bounding the loss of distance needs only the removed coordinates. -/
theorem distance_drop (E : Family) (B C : List Nat) :
    distance (induced E B) ≤ distance (induced E C) +
      (B.filter (fun i => decide (i ∉ C))).length := by
  have add (xs : List Nat) :
      distance (induced E (xs ++ C)) ≤ distance (induced E C) + xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simpa only [List.cons_append, List.length_cons, ← Nat.add_assoc] using
        Nat.le_trans (distance_cons E x (xs ++ C)) (Nat.add_le_add_right ih 1)
  apply Nat.le_trans _ (add _)
  apply distance_mono
  intro i hi
  by_cases h : i ∈ C
  · exact List.mem_append_right _ h
  · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hi, by simpa using h⟩)

private theorem ratio_mono {x y a b : Nat} (xy : y ≤ x) (ab : a ≤ b) :
    x^a * y^b ≤ x^b * y^a := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le ab
  rw [Nat.pow_add, Nat.pow_add]
  calc
    _ = x^a * y^a * y^i := by ac_rfl
    _ ≤ x^a * y^a * x^i := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left xy i)
    _ = _ := by ac_rfl

private theorem ratios {m t p u h d : Nat} (saved : p + h ≤ m) (loss : t ≤ u + d)
    (win : 7^h * 50^d < 8^h * 49^d) :
    (7^m * 8^p) * (50^t * 49^u) < (7^p * 8^m) * (50^u * 49^t) := by
  have e := ratio_mono (x := 8) (y := 7) (by decide) saved
  have f := ratio_mono (x := 50) (y := 49) (by decide) loss
  rw [Nat.pow_add, Nat.pow_add] at e f
  have hpos : 0 < (7^p * 8^m) * (50^u * 49^t) :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
      (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
  apply Nat.lt_of_mul_lt_mul_left (a := 8^h * 49^d)
  calc
    _ = (8^p * 8^h * 7^m) * (50^t * (49^u * 49^d)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul e f
    _ = (7^h * 50^d) * ((7^p * 8^m) * (50^u * 49^t)) := by ac_rfl
    _ < _ := Nat.mul_lt_mul_of_pos_right win hpos

theorem exchange_ratio (E : Family) (B C : List Nat) (h d : Nat)
    (size : B.length = C.length)
    (drop : (B.filter (fun i => decide (i ∉ C))).length ≤ d)
    (saved : (induced E C).length + h ≤ (induced E B).length)
    (win : 7^h * 50^d < 8^h * 49^d) : scoreLT E B C := by
  have loss := Nat.le_trans (distance_drop E B C) (Nat.add_le_add_left drop _)
  have better := Nat.mul_lt_mul_of_pos_left (ratios saved loss win)
    (Nat.pow_pos (by decide : 0 < 2) : 0 < 2^C.length)
  unfold scoreLT num den
  rw [size]
  calc
    _ = _ := by ac_rfl
    _ < _ := better
    _ = _ := by ac_rfl

theorem exchange (E : Family) (B C : List Nat) (size : B.length = C.length)
    (drop : (B.filter (fun i => decide (i ∉ C))).length ≤ 6)
    (less : (induced E C).length < (induced E B).length) : scoreLT E B C :=
  exchange_ratio E B C 1 6 size drop less (by decide)

private theorem same_edges {v m t u : Nat} :
    num v m t * den m u < num v m u * den m t ↔ t < u := by
  have pos : 0 < 2^v * 7^m * 8^m :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
      (Nat.pow_pos (by decide))
  have eq (a b : Nat) :
      num v m a * den m b = (2^v * 7^m * 8^m) * (50^a * 49^b) := by
    unfold num den
    ac_rfl
  rw [eq, eq]
  constructor
  · intro h
    exact Nat.lt_of_not_le (fun h' => Nat.not_lt_of_ge
      (Nat.mul_le_mul_left _ (ratio_mono (by decide : 49 ≤ 50) h')) h)
  · intro h
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt h)
    have ne : i ≠ 0 := by omega
    subst u
    apply Nat.mul_lt_mul_of_pos_left _ pos
    rw [Nat.pow_add, Nat.pow_add]
    calc
      _ = 50^t * 49^t * 49^i := by ac_rfl
      _ < 50^t * 49^t * 50^i := Nat.mul_lt_mul_of_pos_left
        (Nat.pow_lt_pow_left (by decide) ne)
        (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
      _ = _ := by ac_rfl

theorem tie (E : Family) (B C : List Nat) (size : B.length = C.length)
    (same : (induced E B).length = (induced E C).length) :
    scoreLT E B C ↔ distance (induced E B) < distance (induced E C) := by
  unfold scoreLT
  rw [size, same]
  exact same_edges

/-- This compares the multipliers. Realization on a host is separate. -/
theorem cutoff : 7 * 50^6 < 8 * 49^6 ∧ 8 * 49^7 < 7 * 50^7 := by decide

#print axioms distance_drop
#print axioms exchange_ratio
#print axioms exchange
#print axioms tie
#print axioms cutoff
end SixExchange


/-!
# Sharpness on genuine positive integer progressions
All finite list identities below use the kernel reduction of closed terms.
-/
set_option autoImplicit false
namespace SevenAP
open Distance PairBound Rigidity PeelCap

/-- Enumerate increasing progressions by first and middle point. -/
def aps (xs : List Nat) : Family :=
  xs.flatMap fun a => xs.filterMap fun b =>
    if a < b ∧ 2*b-a ∈ xs then some [a,b,2*b-a] else none

theorem mem_aps {xs : List Nat} {e : Block} :
    e ∈ aps xs ↔ ∃ a ∈ xs, ∃ b ∈ xs, a < b ∧ 2*b-a ∈ xs ∧ e = [a,b,2*b-a] := by
  simp [aps, List.mem_flatMap, List.mem_filterMap, and_assoc, eq_comm]

def sites : List Nat := [1,2,3,7,13,14,15,30,31,32,36,42,43,44,88,89,90,94,100,101,102,117,118,119,123,129,130,131,262,263,264,268,274,275,276,291,292,293,297,303,304,305,349,350,351,354,355,361,362]
def dense : List Nat := [1,2,3,7,13,14,30,31,32,36,42,43,88,89,90,94,100,101,117,118,119,123,129,130,262,263,264,268,274,275,291,292,293,297,303,304,349,350,351,355,361,362]
def sparse : List Nat := [1,2,3,13,14,15,30,31,32,42,43,44,88,89,90,100,101,102,117,118,119,129,130,131,262,263,264,274,275,276,291,292,293,303,304,305,349,350,351,354,361,362]
def edges : Family := [[1,2,3],[1,7,13],[13,14,15],[30,31,32],[30,36,42],[42,43,44],[88,89,90],[88,94,100],[100,101,102],[117,118,119],[117,123,129],[129,130,131],[262,263,264],[262,268,274],[274,275,276],[291,292,293],[291,297,303],[303,304,305],[349,350,351],[349,355,361]]
def pairs : List (Edge × Edge) :=
  [([1,2,3],[1,7,13]),
   ([30,31,32],[30,36,42]),
   ([88,89,90],[88,94,100]),
   ([117,118,119],[117,123,129]),
   ([262,263,264],[262,268,274]),
   ([291,292,293],[291,297,303]),
   ([349,350,351],[349,355,361])]
def single : Family := [[1,2,3],[13,14,15],[30,31,32],[42,43,44],[88,89,90],[100,101,102],[117,118,119],[129,130,131],[262,263,264],[274,275,276],[291,292,293],[303,304,305],[349,350,351]]

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

theorem enumerated : aps sites = edges := by decide +kernel

theorem coordinates :
    sites.Nodup ∧ dense.Nodup ∧ sparse.Nodup ∧
    (∀ i ∈ sites, 1 ≤ i ∧ i ≤ 362) ∧ dense ⊆ sites ∧ sparse ⊆ sites ∧
    dense.length = 42 ∧ sparse.length = 42 ∧
    (dense.filter (fun i => decide (i ∉ sparse))).length = 7 ∧
    (sparse.filter (fun i => decide (i ∉ dense))).length = 7 := by decide +kernel

theorem dense_shape : Shape pairs [] := by
  simp only [pairs, Shape, Singles]
  repeat' first | constructor | (unfold Apart; decide +kernel) | decide +kernel

theorem sparse_shape : Shape [] single := by
  simp only [single, Shape, Singles]
  repeat' first | constructor | (unfold Apart; decide +kernel) | decide +kernel

theorem dense_distance : distance (joined pairs []) = 7 :=
  shape_distance ⟨pairs, [], rfl, List.Perm.refl _, dense_shape⟩

theorem sparse_distance : distance single = 0 :=
  shape_distance ⟨[], single, rfl, List.Perm.refl _, sparse_shape⟩

theorem reversal :
    (induced (aps sites) dense).length = 14 ∧
    (induced (aps sites) sparse).length = 13 ∧
    distance (induced (aps sites) dense) = 7 ∧
    distance (induced (aps sites) sparse) = 0 ∧
    SixExchange.scoreLT (aps sites) sparse dense := by
  have d : induced edges dense = joined pairs [] := by decide +kernel
  have s : induced edges sparse = single := by decide +kernel
  unfold SixExchange.scoreLT
  rw [enumerated, d, s, dense_distance, sparse_distance]
  decide +kernel

#print axioms mem_aps
#print axioms enumerated
#print axioms coordinates
#print axioms reversal
end SevenAP


namespace SevenAP
open Distance PeelCap

/-- The two branches omit and retain the head, respectively. -/
def selections : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => let s := selections xs; s ++ s.map (x :: ·)

def freeSubsets (xs : List Nat) : List (List Nat) :=
  let es := aps xs
  (selections xs).filter fun ys => !(es.any fun e => e.all fun i => ys.contains i)

def leftHost := [1,2,3,4,6,7,8,10]
def rightHost := [1,2,3,4,6,7,8,9]
def ambient := [1,2,3,4,6,7,8,9,10]

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

theorem one_cap :
    (∀ i ∈ leftHost, degree (aps ambient) leftHost i ≤ 5) ∧
    (∀ i ∈ rightHost, degree (aps ambient) rightHost i ≤ 5) := by decide +kernel

theorem one_counts :
    leftHost.Nodup ∧ rightHost.Nodup ∧
    leftHost.length = rightHost.length ∧
    (leftHost.filter (fun i => decide (i ∉ rightHost))).length = 1 ∧
    induced (aps ambient) leftHost = aps leftHost ∧
    induced (aps ambient) rightHost = aps rightHost ∧
    (aps leftHost).length = 9 ∧ (aps rightHost).length = 8 ∧
    (freeSubsets leftHost).length = 125 ∧
    (freeSubsets rightHost).length = 124 := by decide +kernel

theorem one_reversal :
    SixExchange.scoreLT (aps ambient) leftHost rightHost ∧
    (freeSubsets rightHost).length < (freeSubsets leftHost).length := by
  obtain ⟨_, _, sz, one, lhs, rhs, nine, eight, l, r⟩ := one_counts
  constructor
  · apply SixExchange.exchange _ _ _ sz
    · rw [one]; decide
    · rw [lhs, rhs, nine, eight]; decide
  · rw [l, r]; decide

#print axioms one_cap
#print axioms one_counts
#print axioms one_reversal
end SevenAP


namespace Pattern
open SevenAP
set_option autoImplicit false

theorem selected_iff (xs ys : List Nat) :
    ys ∈ selections xs ↔ ys.Sublist xs := by
  induction xs generalizing ys with
  | nil => simp [selections]
  | cons x xs ih =>
    simp only [selections, List.mem_append, List.mem_map, ih]
    constructor
    · rintro (h | ⟨zs,h,rfl⟩)
      · exact h.cons _
      · exact h.cons_cons _
    · intro h
      cases h with
      | cons _ h => exact Or.inl h
      | cons_cons _ h => exact Or.inr ⟨_, h, rfl⟩

theorem free_iff (xs ys : List Nat) :
    ys ∈ freeSubsets xs ↔ ys.Sublist xs ∧ ∀ e ∈ aps xs, ¬ e ⊆ ys := by
  simp [freeSubsets, selected_iff]
  intro _
  constructor
  · intro h e he sub
    obtain ⟨i, hi, absent⟩ := h e he
    exact absent (sub hi)
  · intro h e he
    apply Classical.byContradiction
    intro missing
    apply h e he
    intro i hi
    exact Classical.byContradiction fun notin => missing ⟨i, hi, notin⟩

theorem unique_selections {xs : List Nat} (nd : xs.Nodup) : (selections xs).Nodup := by
  induction xs with
  | nil => simp [selections]
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    have noDup := ih tail
    rw [selections]
    apply List.pairwise_append.mpr
    refine ⟨noDup, List.pairwise_map.mpr ?_, ?_⟩
    · exact List.Pairwise.imp (fun h eq => h (List.cons.inj eq).2) noDup
    · intro ys hy zs hz eq
      obtain ⟨ws, _, rfl⟩ := List.mem_map.mp hz
      subst ys
      exact fresh (((selected_iff _ _).mp hy).subset (by simp))

#print axioms selected_iff
#print axioms free_iff
#print axioms unique_selections
end Pattern


namespace SevenAP
open Association PairBound Stability Rigidity Distance PeelCap
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

theorem eval_shape {n t c : Nat} {es : Family}
    (u : Uniform n 3 es) (p : Decomposition es t)
    (calcEq : 2^n * 7^(es.length-2*t) * 50^t = c * 8^es.length) :
    count n (independent es) = c := by
  have h : 2^n * 7^(es.length-2*distance es) * 50^distance es =
      count n (independent es) * 8^es.length := (fair (by decide) u).2.2.mpr ⟨_, p⟩
  rw [shape_distance p] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 8)) (h.symm.trans calcEq)

theorem exact_counts :
    count 363 (independent (joined pairs [])) = 2^321 * 781250000000 ∧
    count 363 (independent single) = 2^321 * 775112083256 := by
  have ud : Uniform 363 3 (joined pairs []) := by unfold Uniform Good; decide +kernel
  have us : Uniform 363 3 single := by unfold Uniform Good; decide +kernel
  exact ⟨eval_shape (t := 7) ud ⟨pairs, [], rfl, List.Perm.refl _, dense_shape⟩ (by decide +kernel),
         eval_shape (t := 0) us ⟨[], single, rfl, List.Perm.refl _, sparse_shape⟩ (by decide +kernel)⟩

theorem exact_hosts :
    induced (aps sites) dense = joined pairs [] ∧
    induced (aps sites) sparse = single := by
  rw [enumerated]
  decide +kernel

#print axioms exact_counts
#print axioms exact_hosts
end SevenAP


namespace APBlocks
set_option autoImplicit false

def Free (S : List Nat) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i + k = 2*j → i = j ∧ j = k

theorem separate {S : List Nat} (hf : Free S) {i j k a b c : Nat}
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
    (ha : 1 ≤ a ∧ a ≤ 10) (hb : 1 ≤ b ∧ b ≤ 10) (hc : 1 ≤ c ∧ c ≤ 10)
    (eq : (19*i+a) + (19*k+c) = 2*(19*j+b)) :
    i = j ∧ j = k ∧ a+c = 2*b := by
  have idx : i+k = 2*j := by omega
  obtain ⟨h, g⟩ := hf i hi j hj k hk idx
  exact ⟨h, g, by omega⟩

private theorem shift {T : List Nat} {n : Nat} (nd : T.Nodup)
    (lo : ∀ x ∈ T, n ≤ x) : (T.map (fun x => x-n)).Nodup := by
  induction T with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    simp only [List.forall_mem_cons] at lo
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih tail lo.2⟩
    intro hx
    obtain ⟨y, hy, e⟩ := List.mem_map.mp hx
    have := lo.2 y hy
    have same : y = x := by omega
    exact fresh (same ▸ hy)

private theorem pieces (T : List Nat) (n : Nat) :
    (T.filter (fun x => x < n)).length + (T.filter (fun x => n ≤ x)).length =
      T.length := by
  induction T with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x < n
    · simp [h, Nat.not_le.mpr h]
      omega
    · simp [h, Nat.le_of_not_gt h]
      omega

theorem slices {n R : Nat}
    (bound : ∀ S : List Nat, S.Nodup → Free S → (∀ x ∈ S, x < n) → S.length ≤ R)
    (m : Nat) (T : List Nat) (nd : T.Nodup) (hf : Free T)
    (lt : ∀ x ∈ T, x < m*n) : T.length ≤ m*R := by
  induction m generalizing T with
  | zero =>
    cases T with
    | nil => simp
    | cons x xs => have := lt x (by simp); simp at this
  | succ m ih =>
    let A := T.filter (fun x => x < n)
    let B := T.filter (fun x => n ≤ x)
    have sa : A ⊆ T := fun _ h => (List.mem_filter.mp h).1
    have sb : B ⊆ T := fun _ h => (List.mem_filter.mp h).1
    have lo : ∀ x ∈ B, n ≤ x :=
      fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
    have hA : A.length ≤ R := bound A (nd.filter _)
      (fun i hi j hj k hk => hf i (sa hi) j (sa hj) k (sa hk))
      (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
    have hB : (B.map (fun x => x-n)).length ≤ m*R := by
      apply ih _ (shift (nd.filter _) lo)
      · intro i hi j hj k hk eq
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hi
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hj
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hk
        have lu := lo u hu
        have lv := lo v hv
        have lw := lo w hw
        obtain ⟨rfl, rfl⟩ := hf u (sb hu) v (sb hv) w (sb hw) (by omega)
        exact ⟨rfl, rfl⟩
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        have top := lt y (sb hy)
        have bottom := lo y hy
        rw [Nat.succ_mul] at top
        omega
    rw [List.length_map] at hB
    have total : A.length + B.length = T.length := pieces T n
    rw [Nat.succ_mul]
    omega

theorem nineteen {n R : Nat}
    (bound : ∀ S : List Nat, S.Nodup → Free S → (∀ x ∈ S, x < n) → S.length ≤ R)
    (T : List Nat) (nd : T.Nodup) (hf : Free T)
    (lt : ∀ x ∈ T, x < 19*n) : T.length ≤ 19*R :=
  slices bound 19 T nd hf lt

#print axioms separate
#print axioms nineteen
end APBlocks


namespace Amplify
open SevenAP Pattern
set_option autoImplicit false

/-- Each row records the offsets retained at one block label. -/
def words (A : List (List Nat)) : Nat → List (List (List Nat))
  | 0 => [[]]
  | d+1 => A.flatMap fun x => (words A d).map (x :: ·)

theorem length_words (A : List (List Nat)) (d : Nat) :
    (words A d).length = A.length ^ d := by
  have sizes (B : List (List Nat)) (r : List (List (List Nat))) :
      (B.flatMap fun x => r.map (x :: ·)).length = r.length * B.length := by
    induction B with
    | nil => simp
    | cons x xs ih => simp only [List.flatMap_cons, List.length_append, List.length_map,
        ih, List.length_cons, Nat.mul_succ, Nat.add_comm]
  induction d with
  | zero => simp [words]
  | succ n ih => rw [words, sizes, ih, Nat.pow_succ]

theorem word_iff {A : List (List Nat)} {d : Nat} {w : List (List Nat)} :
    w ∈ words A d ↔ w.length = d ∧ ∀ x ∈ w, x ∈ A := by
  induction d generalizing w with
  | zero => cases w <;> simp [words]
  | succ d ih =>
    cases w with
    | nil => simp [words]
    | cons x xs =>
      simp [words, List.mem_flatMap, ih]
      grind

theorem nodup_words {A : List (List Nat)} (nd : A.Nodup) (d : Nat) :
    (words A d).Nodup := by
  induction d with
  | zero => simp [words]
  | succ d ih =>
    rw [words]
    generalize hs : words A d = s at ih ⊢
    clear hs
    induction A with
    | nil => simp
    | cons x xs h =>
      obtain ⟨hx,ht⟩ := List.nodup_cons.mp nd
      rw [List.flatMap_cons]
      apply List.pairwise_append.mpr
      refine ⟨List.pairwise_map.mpr ?_, h ht, ?_⟩
      · exact List.Pairwise.imp (fun ne eq => ne (List.cons.inj eq).2) ih
      · intro u hu v hv eq
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hu
        obtain ⟨b, hb, hv⟩ := List.mem_flatMap.mp hv
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hv
        exact hx ((List.cons.inj eq).1.symm ▸ hb)

theorem word_counts (d : Nat) :
    (words (freeSubsets leftHost) d).length = 125 ^ d ∧
    (words (freeSubsets rightHost) d).length = 124 ^ d ∧
    (words (freeSubsets leftHost) d).Nodup ∧ (words (freeSubsets rightHost) d).Nodup := by
  obtain ⟨l, r, _, _, _, _, _, _, cl, cr⟩ := one_counts
  rw [length_words, length_words, cl, cr]
  unfold freeSubsets
  exact ⟨rfl, rfl, nodup_words ((unique_selections l).filter _) d,
    nodup_words ((unique_selections r).filter _) _⟩

theorem scaled (d R : Nat) (bound : R ≤ 19*d) :
    125^R * (words (freeSubsets rightHost) d).length^19 ≤
      124^R * (words (freeSubsets leftHost) d).length^19 := by
  obtain ⟨l, r, _⟩ := word_counts d
  rw [l, r, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm d]
  obtain ⟨k,h⟩ := Nat.exists_eq_add_of_le bound
  rw [h, Nat.pow_add, Nat.pow_add]
  calc
    _ = (125^R * 124^R) * 124^k := by ac_rfl
    _ ≤ (125^R * 124^R) * 125^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by ac_rfl

#print axioms word_counts
#print axioms scaled
#print axioms word_iff
end Amplify


namespace Amplify
open SevenAP Pattern APBlocks
set_option autoImplicit false

theorem free_local {X Y : List Nat} (sub : Y.Sublist X) :
    Y ∈ freeSubsets X ↔ Free Y := by
  rw [free_iff, and_iff_right sub]
  constructor
  · intro avoid
    have no (a b c : Nat) (ha : a ∈ Y) (hb : b ∈ Y) (hc : c ∈ Y)
        (lt : a < b) (eq : a+c = 2*b) : False := by
      have h : 2*b-a = c := by omega
      apply avoid [a,b,c]
      · exact mem_aps.mpr ⟨a,sub.subset ha,b,sub.subset hb,lt,h.symm ▸ sub.subset hc,by rw [h]⟩
      · intro i hi
        simp at hi
        rcases hi with rfl | rfl | rfl <;> assumption
    intro a ha b hb c hc eq
    by_cases l : a < b
    · exact False.elim (no a b c ha hb hc l eq)
    by_cases r : c < b
    · exact False.elim (no c b a hc hb ha r (by omega))
    omega
  · intro h e he sube
    obtain ⟨a,_,b,_,lt,_,rfl⟩ := mem_aps.mp he
    have := h a (sube (by simp)) b (sube (by simp)) (2*b-a) (sube (by simp)) (by omega)
    omega

/-- A tuple of local subsets indexed by the distinct block labels. -/
def packed (S : List Nat) (f : Nat → List Nat) :=
  S.flatMap fun i => (f i).map fun a => 19*i+a

theorem packed_iff {S X : List Nat} {f : Nat → List Nat}
    (labels : Free S) (width : ∀ a ∈ X, 1 ≤ a ∧ a ≤ 10)
    (sub : ∀ i ∈ S, (f i).Sublist X) :
    Free (packed S f) ↔ ∀ i ∈ S, f i ∈ freeSubsets X := by
  constructor
  · intro ok i hi
    apply (free_local (sub i hi)).mpr
    have get (a : Nat) (ha : a ∈ f i) : 19*i+a ∈ packed S f :=
      List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨a,ha,rfl⟩⟩
    intro a ha b hb c hc eq
    have := ok _ (get _ ha) _ (get _ hb) _ (get _ hc) (by omega)
    omega
  · intro h x hx y hy z hz eq
    obtain ⟨i,hi,mapa⟩ := List.mem_flatMap.mp hx
    obtain ⟨j,hj,mapb⟩ := List.mem_flatMap.mp hy
    obtain ⟨k,hk,mapc⟩ := List.mem_flatMap.mp hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mapa
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mapb
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp mapc
    obtain ⟨rfl,rfl,e⟩ := separate labels hi hj hk (width _ ((sub i hi).subset ha))
      (width _ ((sub j hj).subset hb)) (width _ ((sub k hk).subset hc)) eq
    have := (free_local (sub _ hi)).mp (h _ hi) a ha b hb c hc e
    omega

theorem interval_gap {n : Nat} {S T : List Nat}
    (maximal : ∀ U : List Nat, U.Nodup → Free U → (∀ x ∈ U, x < n) → U.length ≤ S.length)
    (nd : T.Nodup) (hf : Free T) (lt : ∀ x ∈ T, x < 19*n) :
    125^T.length * (words (freeSubsets rightHost) S.length).length^19 ≤
    124^T.length * (words (freeSubsets leftHost) S.length).length^19 :=
  scaled _ _ (nineteen maximal T nd hf lt)

#print axioms free_local
#print axioms packed_iff
#print axioms interval_gap
end Amplify


namespace Amplify
open SevenAP
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def top (xs : List Nat) := (freeSubsets xs).filter (fun y => y.length == 5)
def coefficients (xs : List Nat) : List Nat :=
  (List.range 9).map fun j => ((freeSubsets xs).filter (fun y => y.length == j)).length

theorem small_polynomials :
    coefficients leftHost = [1,8,28,47,34,7,0,0,0] ∧
    coefficients rightHost = [1,8,28,48,35,4,0,0,0] ∧
    (∀ y ∈ freeSubsets leftHost, y.length ≤ 5) ∧
    (∀ y ∈ freeSubsets rightHost, y.length ≤ 5) ∧
    (top leftHost).length = 7 ∧ (top rightHost).length = 4 := by decide +kernel

def weight (w : List (List Nat)) := (w.map List.length).sum

theorem maximal_rows {X : List Nat} (bound : ∀ y ∈ freeSubsets X, y.length ≤ 5)
    {d : Nat} {w : List (List Nat)} (member : w ∈ words (freeSubsets X) d) :
    weight w ≤ 5*d ∧ (weight w = 5*d ↔ w ∈ words (top X) d) := by
  obtain ⟨rfl,h⟩ := word_iff.mp member
  rw [word_iff, and_iff_right rfl]
  clear member
  induction w with
  | nil => simp [weight]
  | cons x xs ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨le, eq⟩ := ih h.2
    have lim := bound _ h.1
    have head : x ∈ top X ↔ x.length = 5 := by simp [top, h.1]
    have step : weight (x :: xs) = x.length + weight xs := rfl
    rw [step, List.length_cons, List.forall_mem_cons, head, ← eq]
    omega

theorem maximal_counts (d : Nat) :
    (words (top leftHost) d).length = 7^d ∧
    (words (top rightHost) d).length = 4^d := by
  obtain ⟨_,_,_,_,l,r⟩ := small_polynomials
  rw [length_words, length_words, l, r]
  exact ⟨rfl,rfl⟩

#print axioms small_polynomials
#print axioms maximal_rows
#print axioms maximal_counts
end Amplify
