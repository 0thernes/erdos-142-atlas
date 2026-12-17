import Std

/-!
The midpoint obstruction for the Szekeres seed at arbitrary depth.
All coordinates start at zero. The tally visits the words of length n with
digits 0 and 1 in base three. An outsider may also occur as an endpoint of a
progression. The sharpness statement below concerns its role as midpoint.
-/
namespace TernaryObstruction

def seed : Nat → Nat → Bool
  | 0, a => a == 0
  | n+1, a => decide (a % 3 ≤ 1) && seed n (a / 3)

def ones : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, s => ones n (s / 3) + if s % 3 = 1 then 1 else 0

/-- Sum a weight over seed points, partitioned by the last base-three digit. -/
def tally : Nat → (Nat → Nat) → Nat
  | 0, f => f 0
  | n+1, f => tally n (fun a => f (3*a)) + tally n (fun a => f (3*a+1))

theorem tally_one (n : Nat) : tally n (fun _ => 1) = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [tally, ih, Nat.pow_succ]; omega

theorem tally_add (n : Nat) (f g : Nat → Nat) :
    tally n (fun a => f a + g a) = tally n f + tally n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [tally]
    rw [ih (fun a => f (3*a)) (fun a => g (3*a)),
        ih (fun a => f (3*a+1)) (fun a => g (3*a+1))]
    omega

theorem seed_digit (n a i : Nat) (hi : i ≤ 1) :
    seed (n+1) (3*a+i) = seed n a := by
  simp [seed, show i%3 ≤ 1 by omega, show (3*a+i)/3 = a by omega]

theorem tally_mono (n : Nat) (f g : Nat → Nat)
    (h : ∀ a, seed n a = true → f a ≤ g a) : tally n f ≤ tally n g := by
  induction n generalizing f g with
  | zero => exact h 0 rfl
  | succ n ih =>
    apply Nat.add_le_add
    · apply ih
      intro a ha
      exact h _ (by simpa using (seed_digit n a 0 (by decide)).trans ha)
    · apply ih
      intro a ha
      exact h _ ((seed_digit n a 1 (by decide)).trans ha)

/-- Reflection in s/2 stays within the seed. The bound prevents truncated subtraction. -/
def hit (n s a : Nat) : Bool := decide (a ≤ s) && seed n (s-a)

/-- Weighted ordered seed pairs with sum s. Each first coordinate has at most one partner. -/
def pairs (n s : Nat) (f : Nat → Nat → Nat) :=
  tally n (fun a => if hit n s a then f a (s-a) else 0)

theorem hit_digit (n s a i j : Nat) (hj : j ≤ 1) :
    hit (n+1) (3*s+(i+j)) (3*a+i) = hit n s a := by
  by_cases h : a ≤ s
  · have he : 3*s+(i+j)-(3*a+i) = 3*(s-a)+j := by omega
    simp [hit, h, he, seed_digit n (s-a) j hj, show 3*a+i ≤ 3*s+(i+j) by omega]
  · simp [hit, h, show ¬ 3*a+i ≤ 3*s+(i+j) by omega]

theorem miss_digit (n s a r i : Nat)
    (h : (r = 0 ∧ i = 1) ∨ (r = 2 ∧ i = 0)) :
    hit (n+1) (3*s+r) (3*a+i) = false := by
  by_cases hle : 3*a+i ≤ 3*s+r
  · have hn : ¬ ((3*s+r-(3*a+i))%3 ≤ 1) := by omega
    simp [hit, seed, hn]
  · simp [hit, hle]

theorem pair_digit (n s i j : Nat) (hj : j ≤ 1) (f : Nat → Nat → Nat) :
    tally n (fun a => if hit (n+1) (3*s+(i+j)) (3*a+i) then
      f (3*a+i) (3*s+(i+j)-(3*a+i)) else 0) =
    pairs n s (fun a b => f (3*a+i) (3*b+j)) := by
  unfold pairs
  congr 1
  funext a
  rw [hit_digit n s a i j hj]
  split
  · next h =>
      have ha := (Bool.and_eq_true_iff.mp h).1
      have : a ≤ s := of_decide_eq_true ha
      rw [show 3*s+(i+j)-(3*a+i) = 3*(s-a)+j by omega]
  · rfl

theorem tally_zero (n : Nat) : tally n (fun _ => 0) = 0 := by
  induction n <;> simp_all [tally]

theorem pairs_zero (n s : Nat) (f : Nat → Nat → Nat) :
    pairs (n+1) (3*s) f = pairs n s (fun a b => f (3*a) (3*b)) := by
  unfold pairs
  rw [tally]
  have h (a : Nat) : hit (n+1) (3*s) (3*a+1) = false :=
    miss_digit n s a 0 1 (by decide)
  simp only [h, Bool.false_eq_true, ite_false, tally_zero, Nat.add_zero]
  exact pair_digit n s 0 0 (by decide) f

theorem pairs_one (n s : Nat) (f : Nat → Nat → Nat) :
    pairs (n+1) (3*s+1) f = pairs n s (fun a b => f (3*a) (3*b+1)) +
      pairs n s (fun a b => f (3*a+1) (3*b)) := by
  unfold pairs
  rw [tally]
  exact congr (congrArg Nat.add (pair_digit n s 0 1 (by decide) f))
    (pair_digit n s 1 0 (by decide) f)

theorem pairs_two (n s : Nat) (f : Nat → Nat → Nat) :
    pairs (n+1) (3*s+2) f = pairs n s (fun a b => f (3*a+1) (3*b+1)) := by
  unfold pairs
  rw [tally]
  have h (a : Nat) : hit (n+1) (3*s+2) (3*a) = false :=
    miss_digit n s a 2 0 (by decide)
  simp only [h, Bool.false_eq_true, ite_false, tally_zero, Nat.zero_add]
  exact pair_digit n s 1 1 (by decide) f

private theorem split_three (s : Nat) :
    s = 3*(s/3) ∨ s = 3*(s/3)+1 ∨ s = 3*(s/3)+2 := by omega

theorem pair_count (n s : Nat) (hs : s < 3^n) :
    pairs n s (fun _ _ => 1) = 2 ^ ones n s := by
  induction n generalizing s with
  | zero =>
    have : s = 0 := by simpa using hs
    subst s
    rfl
  | succ n ih =>
    rw [Nat.pow_succ] at hs
    have hi := ih (s/3) (by omega)
    generalize hq : s/3 = q at hi
    rcases split_three s with h|h|h <;> rw [hq] at h <;> rw [h]
    · rw [pairs_zero, hi]
      simp [ones]
    · rw [pairs_one, hi]
      have he : ones (n+1) (3*q+1) = ones n q + 1 := by
        simp [ones, show (3*q+1)/3 = q by omega]
      rw [he, Nat.pow_succ]
      omega
    · rw [pairs_two, hi]
      simp [ones, show (3*q+2)/3 = q by omega]

theorem pair_swap (n s : Nat) (hs : s < 3^n) (f : Nat → Nat → Nat) :
    pairs n s (fun a b => f b a) = pairs n s f := by
  induction n generalizing s f with
  | zero =>
    have : s = 0 := by simpa using hs
    subst s
    rfl
  | succ n ih =>
    rw [Nat.pow_succ] at hs
    have hi := ih (s/3) (by omega)
    generalize hq : s/3 = q at hi
    rcases split_three s with h|h|h <;> rw [hq] at h <;> rw [h]
    · rw [pairs_zero, pairs_zero]
      exact hi (fun a b => f (3*a) (3*b))
    · rw [pairs_one, pairs_one, Nat.add_comm]
      rw [hi (fun a b => f (3*a) (3*b+1)), hi (fun a b => f (3*a+1) (3*b))]
    · rw [pairs_two, pairs_two]
      exact hi (fun a b => f (3*a+1) (3*b+1))

theorem pair_add (n s : Nat) (f g : Nat → Nat → Nat) :
    pairs n s (fun a b => f a b + g a b) = pairs n s f + pairs n s g := by
  unfold pairs
  rw [← tally_add]
  congr 1
  funext a
  split <;> simp

theorem pair_mono (n s : Nat) (f g : Nat → Nat → Nat)
    (h : ∀ a b, seed n a = true → seed n b = true → a+b=s → f a b ≤ g a b) :
    pairs n s f ≤ pairs n s g := by
  apply tally_mono
  intro a ha
  by_cases e : hit n s a = true
  · obtain ⟨hl, hb⟩ := Bool.and_eq_true_iff.mp e
    have : a ≤ s := of_decide_eq_true hl
    simp only [e, ↓reduceIte]
    exact h a (s-a) ha hb (by omega)
  · simp [e]

/-- Any mask deleting a member from each midpoint pair obeys this lower bound. -/
def Covers (n x : Nat) (D : Nat → Bool) : Prop :=
  ∀ a b, seed n a = true → seed n b = true → a+b=2*x → D a = true ∨ D b = true

theorem cover_cost (n x : Nat) (hx : 2*x < 3^n) (D : Nat → Bool)
    (h : Covers n x D) :
    2 ^ ones n (2*x) ≤ 2 * pairs n (2*x) (fun a _ => (D a).toNat) := by
  let f := fun (a _ : Nat) => (D a).toNat
  have step := pair_mono n (2*x) (fun _ _ => 1) (fun a b => f a b + f b a)
    (by
      intro a b ha hb he
      rcases h a b ha hb he with e|e <;> simp [f, e])
  rw [pair_count n (2*x) hx, pair_add n (2*x) f (fun a b => f b a),
    pair_swap n (2*x) hx f] at step
  change _ ≤ 2 * pairs n (2*x) f
  omega

theorem pair_subtotal (n s : Nat) (f : Nat → Nat) :
    pairs n s (fun a _ => f a) ≤ tally n f := by
  apply tally_mono
  intro a _
  split <;> simp

theorem lower_bound (n x : Nat) (hx : 2*x < 3^n) (D : Nat → Bool) (h : Covers n x D) :
    2 ^ ones n (2*x) ≤ 2 * tally n (fun a => (D a).toNat) := by
  have hh := cover_cost n x hx D h
  have hv := pair_subtotal n (2*x) (fun a => (D a).toNat)
  omega

/-- Select precisely the smaller endpoint of every reflected pair. -/
def cut (n x a : Nat) := hit n (2*x) a && decide (a < x)

theorem cut_hits (n x : Nat) (ho : seed n x = false) : Covers n x (cut n x) := by
  intro a b ha hb he
  have hm : a ≠ x := by intro e; rw [e, ho] at ha; contradiction
  by_cases h : a < x
  · left
    simp [cut, hit, h, show a ≤ 2*x by omega, show 2*x-a = b by omega, hb]
  · right
    simp [cut, hit, show b < x by omega, show b ≤ 2*x by omega, show 2*x-b = a by omega, ha]

theorem cut_cost (n x : Nat) (hx : 2*x < 3^n) (ho : seed n x = false) :
    2 * tally n (fun a => (cut n x a).toNat) = 2 ^ ones n (2*x) := by
  let f := fun (a _ : Nat) => (decide (a < x)).toNat
  have ht : tally n (fun a => (cut n x a).toNat) = pairs n (2*x) f := by
    unfold pairs
    congr 1
    funext a
    unfold cut
    cases hit n (2*x) a <;> simp [f]
  have h := pair_mono n (2*x) (fun a b => f a b + f b a) (fun _ _ => 1) (by
    intro a b _ _ he
    by_cases h : a < x
    · simp [f, h, show ¬ b < x by omega]
    · simp [f, h]; cases decide (b < x) <;> decide)
  rw [pair_add n (2*x) f (fun a b => f b a), pair_swap n (2*x) hx f,
    pair_count n (2*x) hx] at h
  have hl := lower_bound n x hx (cut n x) (cut_hits n x ho)
  omega

/-- The exact deletion threshold for the midpoint constraints alone. -/
theorem sharp_threshold (n x d : Nat) (hx : 2*x < 3^n) (ho : seed n x = false) :
    (∃ D : Nat → Bool, Covers n x D ∧ tally n (fun a => (D a).toNat) ≤ d) ↔
      2 ^ ones n (2*x) ≤ 2*d := by
  constructor
  · rintro ⟨D, h, hd⟩
    have := lower_bound n x hx D h
    omega
  · intro h
    exact ⟨cut n x, cut_hits n x ho, by have := cut_cost n x hx ho; omega⟩

/-- A set represented by its Boolean occupancy function. -/
def Free (A : Nat → Bool) : Prop :=
  ∀ a x b, a < x → x < b → a+b = 2*x → A a = true → A x = true → A b = true → False

def overlap (n : Nat) (A : Nat → Bool) := tally n (fun a => (A a).toNat)

theorem lost_and_kept (n : Nat) (A : Nat → Bool) :
    tally n (fun a => (!A a).toNat) + overlap n A = 2^n := by
  unfold overlap
  rw [← tally_add, ← tally_one]
  congr 1
  funext a
  cases A a <;> rfl

theorem outsider_covers (n x : Nat) (ho : seed n x = false)
    (A : Nat → Bool) (hf : Free A) (ha : A x = true) : Covers n x (fun a => !A a) := by
  intro a b hs _ he
  by_cases ea : A a = true
  · by_cases eb : A b = true
    · have : a ≠ x := by intro e; rw [e, ho] at hs; contradiction
      by_cases h : a < x
      · exact (hf a x b h (by omega) he ea ha eb).elim
      · exact (hf b x a (by omega) (by omega) (by omega) eb ha ea).elim
    · right; simp [eb]
  · left; simp [ea]

theorem overlap_bound (n x : Nat) (hx : 2*x < 3^n) (ho : seed n x = false)
    (A : Nat → Bool) (hf : Free A) (ha : A x = true) :
    2 * overlap n A + 2 ^ ones n (2*x) ≤ 2 * 2^n := by
  have := lower_bound n x hx _ (outsider_covers n x ho A hf ha)
  have := lost_and_kept n A
  omega

/-- Two incompatible endpoint sets charge disjoint portions of the deletion budget. -/
theorem disjoint_charge (n x y : Nat) (hx : 2*x < 3^n) (hy : 2*y < 3^n)
    (D : Nat → Bool) (cx : Covers n x D) (cy : Covers n y D)
    (sep : ∀ a, seed n a = true → hit n (2*x) a = true → hit n (2*y) a = false) :
    2 ^ ones n (2*x) + 2 ^ ones n (2*y) ≤ 2 * tally n (fun a => (D a).toNat) := by
  let f := fun (a _ : Nat) => (D a).toNat
  have hc : pairs n (2*x) f + pairs n (2*y) f ≤ tally n (fun a => (D a).toNat) := by
    unfold pairs
    rw [← tally_add]
    apply tally_mono
    intro a ha
    by_cases h : hit n (2*x) a = true
    · simp [h, sep a ha h, f]
    · simp [h, f]; split <;> omega
  have h₁ := cover_cost n x hx D cx
  have h₂ := cover_cost n y hy D cy
  unfold f at hc
  omega

theorem common_endpoint (n x y : Nat) (hx : 2*x < 3^n) (hy : 2*y < 3^n)
    (D : Nat → Bool) (cx : Covers n x D) (cy : Covers n y D)
    (deficit : 2 * tally n (fun a => (D a).toNat) < 2 ^ ones n (2*x) + 2 ^ ones n (2*y)) :
    ∃ a, seed n a = true ∧ hit n (2*x) a = true ∧ hit n (2*y) a = true := by
  let test := fun a => seed n a && hit n (2*x) a && hit n (2*y) a
  by_cases he : (List.range (2*x+1)).any test = true
  · obtain ⟨a,_,ha⟩ := List.any_eq_true.mp he
    exact ⟨a,by simpa [test,and_assoc] using ha⟩
  exfalso
  apply (Nat.not_le_of_lt deficit) (disjoint_charge n x y hx hy D cx cy ?_)
  intro a h hx'
  cases e : hit n (2*y) a with
  | false => rfl
  | true =>
    have ha : a ≤ 2*x := of_decide_eq_true (Bool.and_eq_true_iff.mp hx').1
    exact (he (List.any_eq_true.mpr ⟨a,List.mem_range.mpr (by omega),by simp [test,h,hx',e]⟩)).elim

theorem project_hit (n s a : Nat) (ha : seed (n+1) a = true)
    (hs : hit (n+1) s a = true) :
    seed n (a/3) = true ∧ hit n (s/3) (a/3) = true ∧
    a%3 ≤ s%3 ∧ s%3 ≤ a%3 + 1 := by
  simp only [seed, hit, Bool.and_eq_true, decide_eq_true_eq] at ha hs
  show seed n (a/3) = true ∧ _ ∧ _
  have he : s/3-a/3 = (s-a)/3 := by omega
  exact ⟨ha.2,by simp [hit, he, hs.2.2, show a/3 ≤ s/3 by omega],by omega,by omega⟩

/-- The reflected endpoint sets are coordinate subcubes. Their pairwise intersection
condition is sufficient for a simultaneous choice, including for the empty list. -/
theorem common_seed (n : Nat) (sums : List Nat)
    (h : ∀ s ∈ sums, ∀ t ∈ sums, ∃ a,
      seed n a = true ∧ hit n s a = true ∧ hit n t a = true) :
    ∃ a, seed n a = true ∧ ∀ s ∈ sums, hit n s a = true := by
  induction n generalizing sums with
  | zero =>
    refine ⟨0,rfl,?_⟩
    intro s hs
    obtain ⟨a,ha,he,_⟩ := h s hs s hs
    simp [seed] at ha
    exact ha ▸ he
  | succ n ih =>
    have hp : ∀ s ∈ sums.map (fun s => s/3), ∀ t ∈ sums.map (fun t => t/3),
        ∃ a, seed n a = true ∧ hit n s a = true ∧ hit n t a = true := by
      intro s hs t ht
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hs
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
      obtain ⟨a,ha,h₁,h₂⟩ := h u hu v hv
      have e := project_hit n u a ha h₁
      exact ⟨a/3,e.1,e.2.1,(project_hit n v a ha h₂).2.1⟩
    obtain ⟨a,ha,he⟩ := ih _ hp
    have digit : ∃ i : Nat, i ≤ 1 ∧ ∀ s ∈ sums, i ≤ s%3 ∧ s%3 ≤ i+1 := by
      by_cases h₂ : sums.any (fun s => s%3 == 2) = true
      · obtain ⟨t,ht,et⟩ := List.any_eq_true.mp h₂
        have ht₂ : t%3 = 2 := by simpa using et
        refine ⟨1,by decide,?_⟩
        intro s hs
        obtain ⟨z,hz,h₁,h₂'⟩ := h s hs t ht
        have es := project_hit n s z hz h₁
        have et' := project_hit n t z hz h₂'
        omega
      · refine ⟨0,by decide,?_⟩
        intro s hs
        have : s%3 ≠ 2 := fun e =>
          h₂ (List.any_eq_true.mpr ⟨s, hs, by simp [e]⟩)
        omega
    obtain ⟨i,hi,hf⟩ := digit
    refine ⟨3*a+i,(seed_digit n a i hi).trans ha,?_⟩
    intro s hs
    have hd := hf s hs
    have hq := he (s/3) (List.mem_map.mpr ⟨s,hs,rfl⟩)
    exact (show 3*(s/3)+(i+(s%3-i)) = s by omega) ▸
      (hit_digit n (s/3) a i (s%3-i) (by omega)).trans hq

/-- Every finite list of sufficiently expensive outsiders selected together must
have one common seed endpoint for their reflected pairs. The endpoint need not
itself be selected. -/
theorem common_obstruction (n k : Nat) (xs : List Nat) (A : Nat → Bool)
    (hf : Free A) (budget : 2^n < overlap n A + 2^k)
    (valid : ∀ x ∈ xs, 2*x < 3^n ∧ seed n x = false ∧ A x = true ∧ k ≤ ones n (2*x)) :
    ∃ a, seed n a = true ∧ ∀ x ∈ xs, hit n (2*x) a = true := by
  have hp : ∀ s ∈ xs.map (fun x => 2*x), ∀ t ∈ xs.map (fun x => 2*x),
      ∃ a, seed n a = true ∧ hit n s a = true ∧ hit n t a = true := by
    intro s hs t ht
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hs
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ht
    obtain ⟨bx,ox,ax,kx⟩ := valid x hx
    obtain ⟨by',oy,ay,ky⟩ := valid y hy
    apply common_endpoint n x y bx by' _ (outsider_covers n x ox A hf ax)
      (outsider_covers n y oy A hf ay)
    have := lost_and_kept n A
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) kx
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) ky
    omega
  obtain ⟨a,ha,he⟩ := common_seed n _ hp
  exact ⟨a,ha, fun x hx => he (2*x) (List.mem_map.mpr ⟨x,hx,rfl⟩)⟩

theorem four_digit_obstruction (xs : List Nat) (A : Nat → Bool)
    (hf : Free A) (near : 49 ≤ overlap 6 A)
    (valid : ∀ x ∈ xs, x < 365 ∧ seed 6 x = false ∧ A x = true ∧ ones 6 (2*x) = 4) :
    ∃ a, seed 6 a = true ∧ ∀ x ∈ xs, hit 6 (2*x) a = true := by
  apply common_obstruction 6 4 xs A hf (by omega)
  intro x hx
  obtain ⟨h₁,h₂,h₃,h₄⟩ := valid x hx
  exact ⟨by omega,h₂,h₃,by omega⟩

/-- Count actual outsiders in the zero-based six-digit interval by the number
of free coordinates. The arithmetic is reduced inside the kernel. -/
def countCenters (h : Nat) : Nat :=
  ((List.range 365).filter fun x => !seed 6 x && ones 6 (2*x) == h).length

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem six_digit_census :
    countCenters 2 = 240 ∧ countCenters 4 = 60 ∧ countCenters 6 = 1 ∧
    ((List.range 365).filter fun x => !seed 6 x).length = 301 := by
  decide +kernel

#print axioms six_digit_census

#print axioms pair_count
#print axioms sharp_threshold
#print axioms overlap_bound
#print axioms disjoint_charge
#print axioms common_seed
#print axioms common_obstruction
#print axioms four_digit_obstruction

/-- Testing only a < x suffices. The third member must be 2*x-a. -/
def clean (S : List Nat) : Bool :=
  S.all fun a => S.all fun x => decide (x ≤ a) || !(S.contains (2*x-a))

theorem clean_free (S : List Nat) (ok : clean S = true) : Free S.contains := by
  intro a x b ha hx he aa ax ab
  have ma : a ∈ S := List.contains_iff_mem.mp aa
  have mx : x ∈ S := List.contains_iff_mem.mp ax
  have row := List.all_eq_true.mp ok a ma
  have cell := List.all_eq_true.mp row x mx
  have idb : 2*x-a = b := by omega
  simp [Nat.not_le.mpr ha, idb] at cell
  exact cell (List.contains_iff_mem.mp ab)

/-- Check actual retained seed points and additions, with zero-based coordinates. -/
def realizes (S : List Nat) (d q : Nat) : Prop :=
  Free S.contains ∧ S.all (fun x => decide (x < 365)) = true ∧
  S.Nodup ∧ overlap 6 S.contains + d = 64 ∧
  (S.filter fun x => !seed 6 x && ones 6 (2*x) == 4).length = q

def sample (gone extras : List Nat) : List Nat :=
  ((List.range 365).filter fun x => seed 6 x && !gone.contains x) ++ extras

def ex8 := sample [0,1,3,4,9,13,28,30] [20]
def ex10 := sample [0,1,3,4,27,28,30,31,82,84] [20,56]
def ex12 := sample [0,1,3,4,9,13,27,28,30,31,82,84] [20,47,56]
def ex14 := sample [0,1,3,4,27,28,30,31,81,82,84,85,244,246] [20,47,56,137,164]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem lower_witnesses :
    realizes ex8 8 1 ∧ realizes ex10 10 2 ∧ realizes ex12 12 3 ∧ realizes ex14 14 5 := by
  refine ⟨⟨clean_free _ ?_, ?_⟩, ⟨clean_free _ ?_, ?_⟩, ⟨clean_free _ ?_, ?_⟩,
    ⟨clean_free _ ?_, ?_⟩⟩
  all_goals decide +kernel

#print axioms lower_witnesses

end TernaryObstruction
