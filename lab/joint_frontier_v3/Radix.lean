module
public import Std
@[expose] public section

/- SPDX-License-Identifier: MIT OR Apache-2.0
   Alexander Stephen Donahue, December 2026.
   Generalization of the signed product in the earlier saturation module.
   The signed step is y-x, encoded without truncated subtraction. -/

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

namespace Radix

def Free (k : Nat) (A : List Nat) : Prop :=
  ∀ a d : Nat, 0 < d → (∀ i : Nat, i < k → a + i*d ∈ A) → False

def Maximal (k n : Nat) (A : List Nat) : Prop :=
  A.Nodup ∧ (∀ x ∈ A, x < n) ∧ Free k A ∧
    ∀ x < n, x ∉ A → ∃ a d : Nat, 0 < d ∧ ∀ i : Nat, i < k → a + i*d ∈ x :: A

def Covered (k : Nat) (A : List Nat) (x : Nat) : Prop :=
  ∃ y ∈ A, ∀ i : Nat, 0 < i → i < k → ∃ z ∈ A, z + i*x = x + i*y

structure Good (k l h : Nat) (A : List Nat) : Prop where
  nodup : A.Nodup
  fits : ∀ x ∈ A, x < l
  free : Free k A
  covers : ∀ x < h, Covered k A x

variable {k : Nat}

theorem Good.maximal {l h n : Nat} {A : List Nat} (g : Good k l h A)
    (hk : 2 ≤ k) (lo : l ≤ n) (hi : n ≤ h) : Maximal k n A := by
  refine ⟨g.nodup, fun x hx => Nat.lt_of_lt_of_le (g.fits x hx) lo, g.free, ?_⟩
  intro x hx hn
  obtain ⟨y,hy,hc⟩ := g.covers x (by omega)
  have hne : x ≠ y := by intro he; exact hn (he ▸ hy)
  have points (i : Nat) (hi : i < k) : ∃ z ∈ x :: A, z + i*x = x + i*y := by
    by_cases h : i = 0
    · exact ⟨x, by simp, by simp [h]⟩
    obtain ⟨z,hz,he⟩ := hc i (by omega) hi
    exact ⟨z,List.mem_cons.mpr (.inr hz),he⟩
  by_cases lt : x < y
  · refine ⟨x,y-x,by omega,?_⟩
    intro i hi
    obtain ⟨z,hz,he⟩ := points i hi
    have eq := congrArg (fun t => i*t) (show y-x+x = y by omega)
    simp only [Nat.mul_add] at eq
    rw [show x+i*(y-x) = z by omega]
    exact hz
  · obtain ⟨a,_,ha⟩ := points (k-1) (by omega)
    refine ⟨a,x-y,by omega,?_⟩
    intro i hi
    obtain ⟨z,hz,he⟩ := points (k-1-i) (by omega)
    have eq := congrArg (fun t => i*t) (show x-y+y = x by omega)
    have eqx := congrArg (fun t => t*x) (show k-1-i+i = k-1 by omega)
    have eqy := congrArg (fun t => t*y) (show k-1-i+i = k-1 by omega)
    simp only [Nat.mul_add, Nat.add_mul] at eq eqx eqy
    rw [show a+i*(x-y) = z by omega]
    exact hz

def Cyclic (k b : Nat) (G : List Nat) : Prop :=
  ∀ x ∈ G, ∀ d : Nat, 0 < d → d < b →
    (∀ i : Nat, i < k → (x + i*d) % b ∈ G) → False

structure Base (k b : Nat) (G : List Nat) : Prop where
  pos : 0 < b
  arity : 2 ≤ k
  nodup : G.Nodup
  fits : ∀ x ∈ G, x < b
  cyc : Cyclic k b G
  covers : ∀ x < b, Covered k G x

def prod (b : Nat) (A G : List Nat) : List Nat :=
  A.flatMap fun q => G.map fun r => b*q+r

theorem size (b : Nat) (A G : List Nat) :
    (prod b A G).length = A.length * G.length := by
  induction A with
  | nil => simp [prod]
  | cons x xs ih =>
    unfold prod at *
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih,
      Nat.succ_mul]
    omega

theorem mem {b : Nat} {A G : List Nat} {x : Nat} (g : Base k b G) :
    x ∈ prod b A G ↔ x/b ∈ A ∧ x%b ∈ G := by
  simp only [prod, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨q,hq,r,hr,rfl⟩
    rw [Nat.mul_add_div g.pos, Nat.div_eq_of_lt (g.fits r hr), Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt (g.fits r hr)]
    exact ⟨hq,hr⟩
  · rintro ⟨hq,hr⟩
    exact ⟨_, hq, _, hr, Nat.div_add_mod x b⟩

theorem join {b q r : Nat} {A G : List Nat} (hq : q ∈ A) (hr : r ∈ G) :
    b*q+r ∈ prod b A G :=
  List.mem_flatMap.mpr ⟨q, hq, List.mem_map.mpr ⟨r,hr,rfl⟩⟩

private theorem row (c : Nat) (G : List Nat) (hg : G.Nodup) :
    (G.map (fun r => c+r)).Nodup := by
  induction G with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨hn,hs⟩ := List.nodup_cons.mp hg
    refine List.nodup_cons.mpr ⟨?_, ih hs⟩
    intro h
    obtain ⟨r,hr,he⟩ := List.mem_map.mp h
    exact hn ((Nat.add_left_cancel he) ▸ hr)

theorem distinct {b : Nat} {A G : List Nat} (g : Base k b G) (h : A.Nodup) :
    (prod b A G).Nodup := by
  induction A with
  | nil => exact List.nodup_nil
  | cons q qs ih =>
    obtain ⟨hn,hs⟩ := List.nodup_cons.mp h
    change ((G.map (fun r => b*q+r)) ++ prod b qs G).Nodup
    refine List.nodup_append.mpr ⟨row _ _ g.nodup, ih hs, ?_⟩
    rintro x hx y hy rfl
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    have hd := ((mem g).mp hy).1
    rw [Nat.mul_add_div g.pos, Nat.div_eq_of_lt (g.fits r hr), Nat.add_zero] at hd
    exact hn hd

theorem freeProd {b : Nat} {A G : List Nat} (g : Base k b G) (f : Free k A) :
    Free k (prod b A G) := by
  intro a d hd hall
  have hm (i : Nat) (hi : i < k) := (mem g).mp (hall i hi)
  by_cases h : d % b = 0
  · have he : b * (d/b) = d := by simpa [h] using Nat.div_add_mod d b
    have hp : 0 < d/b := by
      apply Nat.pos_of_ne_zero
      intro hz
      rw [show d/b = 0 by omega, Nat.mul_zero] at he
      omega
    apply f (a/b) (d/b) hp
    intro i hi
    have ht := (hm i hi).1
    have eq : a + i*d = b*(i*(d/b)) + a := by
      rw [Nat.mul_left_comm b i, he, Nat.add_comm]
    rw [eq, Nat.mul_add_div g.pos, Nat.add_comm] at ht
    exact ht
  · have ha : a%b ∈ G := by simpa using (hm 0 (Nat.lt_of_lt_of_le (by decide) g.arity)).2
    apply g.cyc (a%b) ha (d%b) (by omega) (Nat.mod_lt _ g.pos)
    intro i hi
    have eq : (a%b+i*(d%b))%b = (a+i*d)%b := by
      rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    rw [eq]
    exact (hm i hi).2

theorem extend {l h b : Nat} {A G : List Nat} (a : Good k l h A) (g : Base k b G) :
    Good k (l*b) (h*b) (prod b A G) := by
  refine ⟨distinct g a.nodup, ?_, freeProd g a.free, ?_⟩
  · intro x hx
    exact (Nat.div_lt_iff_lt_mul g.pos).mp (a.fits _ ((mem g).mp hx).1)
  · intro x hx
    obtain ⟨y,hy,hq⟩ := a.covers (x/b) ((Nat.div_lt_iff_lt_mul g.pos).mpr hx)
    obtain ⟨r,hr,hrc⟩ := g.covers (x%b) (Nat.mod_lt _ g.pos)
    refine ⟨_,join (b := b) hy hr,?_⟩
    intro i hi hk
    obtain ⟨z,hz,he⟩ := hq i hi hk
    obtain ⟨s,hs,hf⟩ := hrc i hi hk
    refine ⟨_,join (b := b) hz hs,?_⟩
    have eq := congrArg (fun t => b*t) he
    simp only [Nat.mul_add, Nat.mul_left_comm b i] at eq
    have de := Nat.div_add_mod x b
    have dm := congrArg (fun t => i*t) de
    simp only [Nat.mul_add] at dm ⊢
    omega

def hit (k : Nat) (A : List Nat) (x y : Nat) : Bool :=
  (List.range k).all fun i =>
    if i = 0 then true else
    let z := x + i*y - i*x
    decide (z + i*x = x + i*y) && A.elem z

def checkCover (k : Nat) (A : List Nat) (h : Nat) : Bool :=
  (List.range h).all fun x => A.elem x || A.any (hit k A x)

theorem coverSound {A : List Nat} {h : Nat} (c : checkCover k A h = true) :
    ∀ x < h, Covered k A x := by
  intro x hx
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp c x (List.mem_range.mpr hx)) with yes|no
  · have hh := List.mem_of_elem_eq_true yes
    exact ⟨x,hh,fun _ _ _ => ⟨x,hh,rfl⟩⟩
  obtain ⟨y,hy,he⟩ := List.any_eq_true.mp no
  refine ⟨y,hy,?_⟩
  intro i hi hik
  have hh := List.all_eq_true.mp he i (List.mem_range.mpr hik)
  simp only [Nat.ne_of_gt hi, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hh
  exact ⟨_,List.mem_of_elem_eq_true hh.2,hh.1⟩

def excludes (k : Nat) (A : List Nat) (p : Nat → Nat) : Bool :=
  !((List.range k).all fun i => A.elem (p i))

theorem excludesSound {A : List Nat} {p : Nat → Nat} (e : excludes k A p = true)
    (h : ∀ i : Nat, i < k → p i ∈ A) : False := by
  have ha : ((List.range k).all fun i => A.elem (p i)) = true := by
    apply List.all_eq_true.mpr
    intro i hi
    simp [h i (List.mem_range.mp hi)]
  unfold excludes at e
  rw [ha] at e
  contradiction

def baseTest (k b : Nat) (A : List Nat) : Bool :=
  (decide (0 < b) && decide A.Nodup && A.all (fun x => decide (x < b)) && checkCover k A b) &&
  A.all fun x => (List.range b).all fun d =>
    if d = 0 then true else excludes k A (fun i => (x+i*d)%b)

theorem baseSound (hk : 2 ≤ k) {b : Nat} {A : List Nat} (t : baseTest k b A = true) : Base k b A := by
  simp only [baseTest, Bool.and_eq_true, decide_eq_true_eq] at t
  obtain ⟨⟨⟨⟨bp,nd⟩,fit⟩,cov⟩,cyc⟩ := t
  refine ⟨bp, hk, nd, fun x hx => of_decide_eq_true (List.all_eq_true.mp fit x hx), ?_,
    coverSound cov⟩
  intro x hx d hd hb h
  have e := List.all_eq_true.mp (List.all_eq_true.mp cyc x hx) d (List.mem_range.mpr hb)
  simp only [Nat.ne_of_gt hd, ↓reduceIte] at e
  exact excludesSound e h

def topTest (k l h : Nat) (A : List Nat) : Bool :=
  (decide A.Nodup && A.all (fun x => decide (x < l)) && checkCover k A h) &&
  A.all fun x => (List.range l).all fun d =>
    if d = 0 ∨ l ≤ x+(k-1)*d then true else excludes k A (fun i => x+i*d)

theorem topSound (hk : 2 ≤ k) {l h : Nat} {A : List Nat} (t : topTest k l h A = true) : Good k l h A := by
  simp only [topTest, Bool.and_eq_true, decide_eq_true_eq] at t
  obtain ⟨⟨⟨nd,fit⟩,cov⟩,fr⟩ := t
  have fits : ∀ x ∈ A, x < l := fun x hx => of_decide_eq_true (List.all_eq_true.mp fit x hx)
  refine ⟨nd, fits, ?_, coverSound cov⟩
  intro x d hd h
  have hx : x ∈ A := by simpa using h 0 (by omega)
  have h1 := fits _ (h 1 (by omega))
  have e := List.all_eq_true.mp (List.all_eq_true.mp fr x hx) d (List.mem_range.mpr (by omega))
  have last := fits _ (h (k-1) (by omega))
  rw [ite_eq_right (by omega)] at e
  exact excludesSound e h


theorem Good.restrict {l h n u : Nat} {A : List Nat} (ha : Good k l h A)
    (low : l ≤ n) (high : u ≤ h) : Good k n u A :=
  ⟨ha.nodup, fun x hx => Nat.lt_of_lt_of_le (ha.fits x hx) low, ha.free,
    fun x hx => ha.covers x (Nat.lt_of_lt_of_le hx high)⟩

/-- A row of the finite certificate. The exponents bracket log_b g. -/
def Small (k p q r s n u : Nat) : Prop :=
  ∃ A : List Nat, Good k n u A ∧ A.length^p ≤ (k-1)^(p-q)*n^q ∧
    A.length^r ≤ (k-1)^(r-s)*n^s

theorem block {p q r s l h n u : Nat} {A : List Nat} (hk : 2 ≤ k)
    (ht : topTest k l h A = true)
    (lowCap : A.length^p ≤ (k-1)^(p-q)*l^q)
    (highCap : A.length^r ≤ (k-1)^(r-s)*l^s)
    (low : l ≤ n) (high : u ≤ h) : Small k p q r s n u :=
  ⟨A,(topSound hk ht).restrict low high,
    Nat.le_trans lowCap (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low _)),
    Nat.le_trans highCap (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low _))⟩

def Factored (k b g p q r s n u : Nat) : Prop :=
  ∃ (A : List Nat) (l m t : Nat), Good k n u A ∧ k-1 ≤ l ∧ l*b^t ≤ n ∧
    A.length = m*g^t ∧ m^p ≤ (k-1)^(p-q)*l^q ∧ A.length^r ≤ (k-1)^(r-s)*n^s

theorem Small.pack {b g p q r s n u : Nat} (h : Small k p q r s n u)
    (lo : k-1 ≤ n) : Factored k b g p q r s n u := by
  obtain ⟨A,ha,h1,h2⟩ := h
  exact ⟨A,n,A.length,0,ha,lo,by simp,by simp,h1,h2⟩

theorem lift {b g p q r s a : Nat} {D : List Nat}
    (hb : 1 < b) (hd : Base k b D) (hg : D.length = g)
    (exp : g^r ≤ b^s) (ha : k-1 ≤ a)
    (heads : ∀ n, a ≤ n → n < a*b → Small k p q r s n (n+1)) :
    ∀ n, a ≤ n → Factored k b g p q r s n (n+1) := by
  intro n lo
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases sml : n < a*b
    · exact (heads n lo sml).pack (by omega)
    have hq : a ≤ n/b := (Nat.le_div_iff_mul_le hd.pos).mpr (by omega)
    have hn : 0 < n := by have := hd.arity; omega
    obtain ⟨A,l,m,t,hh,hl,hln,hlen,hm,hr⟩ := ih (n/b) (Nat.div_lt_self hn hb) hq
    have low : n/b*b ≤ n := by rw [Nat.mul_comm]; exact Nat.mul_div_le n b
    have high : n+1 ≤ (n/b+1)*b :=
      (Nat.div_lt_iff_lt_mul hd.pos).mp (Nat.lt_succ_self (n/b))
    refine ⟨prod b A D,l,m,t+1,(extend hh hd).restrict low high,hl,?_,?_,hm,?_⟩
    · rw [Nat.pow_succ, ← Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_right b hln) low
    · rw [size,hg,hlen,Nat.pow_succ,Nat.mul_assoc]
    · rw [size,hg,Nat.mul_pow]
      calc
        _ ≤ ((k-1)^(r-s)*(n/b)^s)*b^s := Nat.mul_le_mul hr exp
        _ = (k-1)^(r-s)*(n/b*b)^s := by rw [Nat.mul_pow (n/b), Nat.mul_assoc]
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low _)

theorem lower_endpoint {A : List Nat} (hk : 2 ≤ k) (h : Maximal k (k-1) A) :
    A.length = k-1 := by
  have bound (x : Nat) (hx : x ∈ A) : x < k-1 := h.2.1 _ hx
  have hin : A ⊆ List.range (k-1) := fun x hx => List.mem_range.mpr (bound _ hx)
  have hout : List.range (k-1) ⊆ A := by
    intro x hx
    have lt := List.mem_range.mp hx
    by_cases hnx : x ∈ A
    · exact hnx
    obtain ⟨a,d,hd,hl⟩ := h.2.2.2 x lt hnx
    have hv := Nat.le_mul_of_pos_right (k-1) hd
    rcases List.mem_cons.mp (hl (k-1) (by omega)) with he|he
    · omega
    · have := bound _ he
      omega
  have h1 := h.1.length_le_of_subset hin
  have h2 := (List.nodup_range (n := k-1)).length_le_of_subset hout
  rw [List.length_range] at h1 h2
  omega

theorem short (k n : Nat) (hn : n < k) : Maximal k n (List.range n) := by
  refine ⟨List.nodup_range, fun _ h => List.mem_range.mp h, ?_, ?_⟩
  · intro a d hd hl
    have hv := Nat.le_mul_of_pos_right n hd
    have ht := List.mem_range.mp (hl n hn)
    omega
  · intro x hx he
    exact (he (List.mem_range.mpr hx)).elim

theorem all_lengths {b g p q r s n : Nat} (hk : 2 ≤ k) (h : s ≤ r)
    (hf : k-1 ≤ n → Factored k b g p q r s n n) :
    ∃ A : List Nat, Maximal k n A ∧ A.length^r ≤ (k-1)^(r-s)*n^s := by
  by_cases hn : k-1 ≤ n
  · obtain ⟨A,_,_,_,ha,_,_,_,_,he⟩ := hf hn
    exact ⟨A,ha.maximal hk (Nat.le_refl _) (Nat.le_refl _),he⟩
  refine ⟨List.range n,short k n (by omega),?_⟩
  rw [List.length_range]
  calc
    n^r = n^(r-s)*n^s := by rw [← Nat.pow_add,Nat.sub_add_cancel h]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)

#print axioms extend
#print axioms lift
#print axioms lower_endpoint
def G4 : List Nat := [1,2,3]
theorem alphabet4 : Base 4 5 G4 := baseSound (by decide) (by decide +kernel)
theorem exponents4 : 5^15 < 3^22 ∧ 3^41 < 5^28 := by decide +kernel

private theorem row4_3 (n u : Nat) (lo : 3 ≤ n) (hi : u ≤ 4) :
    Small 4 22 15 41 28 n u :=
  block (l := 3) (h := 4) (A := [0,1,2])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row4_5 (n u : Nat) (lo : 5 ≤ n) (hi : u ≤ 7) :
    Small 4 22 15 41 28 n u :=
  block (l := 5) (h := 7) (A := [0,2,3,4])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row4_8 (n u : Nat) (lo : 8 ≤ n) (hi : u ≤ 9) :
    Small 4 22 15 41 28 n u :=
  block (l := 8) (h := 9) (A := [1,2,4,5,6])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row4_10 (n u : Nat) (lo : 10 ≤ n) (hi : u ≤ 10) :
    Small 4 22 15 41 28 n u :=
  block (l := 10) (h := 10) (A := [0,2,3,5,6,7])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row4_11 (n u : Nat) (lo : 11 ≤ n) (hi : u ≤ 13) :
    Small 4 22 15 41 28 n u :=
  block (l := 11) (h := 13) (A := [0,2,3,4,8,9,10])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row4_13 (n u : Nat) (lo : 13 ≤ n) (hi : u ≤ 18) :
    Small 4 22 15 41 28 n u :=
  block (l := 13) (h := 18) (A := [2,3,4,7,8,10,11,12])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row4_18 (n u : Nat) (lo : 18 ≤ n) (hi : u ≤ 24) :
    Small 4 22 15 41 28 n u :=
  block (l := 18) (h := 24) (A := [5,6,7,10,11,12,15,16,17])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row4_24 (n u : Nat) (lo : 24 ≤ n) (hi : u ≤ 35) :
    Small 4 22 15 41 28 n u :=
  block (l := 24) (h := 35) (A := [1,2,3,11,12,13,16,17,18,21,22,23])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row4_35 (n u : Nat) (lo : 35 ≤ n) (hi : u ≤ 49) :
    Small 4 22 15 41 28 n u :=
  block (l := 35) (h := 49) (A := [0,2,3,4,14,16,17,18,21,23,24,25,28,30,31,32])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row4_49 (n u : Nat) (lo : 49 ≤ n) (hi : u ≤ 58) :
    Small 4 22 15 41 28 n u :=
  block (l := 49) (h := 58) (A := [1,2,3,5,6,8,10,18,19,21,22,23,29,30,31,34,35,37,38,39])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem tiny4 (n : Nat) (lo : 3 ≤ n) (hi : n < 11) :
    Small 4 22 15 41 28 n n := by
  by_cases h3 : n < 5
  · exact row4_3 n _ (by omega) (by omega)
  by_cases h5 : n < 8
  · exact row4_5 n _ (by omega) (by omega)
  by_cases h8 : n < 10
  · exact row4_8 n _ (by omega) (by omega)
  exact row4_10 n _ (by omega) (by omega)
private theorem heads4 (n : Nat) (lo : 11 ≤ n) (hi : n < 55) :
    Small 4 22 15 41 28 n (n+1) := by
  by_cases h11 : n < 13
  · exact row4_11 n _ (by omega) (by omega)
  by_cases h13 : n < 18
  · exact row4_13 n _ (by omega) (by omega)
  by_cases h18 : n < 24
  · exact row4_18 n _ (by omega) (by omega)
  by_cases h24 : n < 35
  · exact row4_24 n _ (by omega) (by omega)
  by_cases h35 : n < 49
  · exact row4_35 n _ (by omega) (by omega)
  exact row4_49 n _ (by omega) (by omega)

theorem factor4 (n : Nat) (lo : 3 ≤ n) :
    Factored 4 5 3 22 15 41 28 n n := by
  by_cases small : n < 11
  · exact (tiny4 n lo small).pack lo
  obtain ⟨A,l,m,t,ha,h4,hl,hlen,hm,hr⟩ :=
    lift (g := 3) (by decide) alphabet4 rfl
      (Nat.le_of_lt exponents4.2) (by decide) heads4 n (by omega)
  exact ⟨A,l,m,t,ha.restrict (Nat.le_refl _) (by omega),h4,hl,hlen,hm,hr⟩

theorem uniform4 (n : Nat) :
    ∃ A : List Nat, Maximal 4 n A ∧ A.length^41 ≤ 3^13*n^28 :=
  all_lengths (k := 4) (r := 41) (s := 28) (by decide) (by decide) (factor4 n)

#print axioms exponents4
#print axioms factor4
#print axioms uniform4

def G6 : List Nat := [1,2,3,4,5]
theorem alphabet6 : Base 6 7 G6 := baseSound (by decide) (by decide +kernel)
theorem exponents6 : 7^43 < 5^52 ∧ 5^81 < 7^67 := by decide +kernel

private theorem row6_5 (n u : Nat) (lo : 5 ≤ n) (hi : u ≤ 6) :
    Small 6 52 43 81 67 n u :=
  block (l := 5) (h := 6) (A := [0,1,2,3,4])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row6_6 (n u : Nat) (lo : 6 ≤ n) (hi : u ≤ 7) :
    Small 6 52 43 81 67 n u :=
  block (l := 6) (h := 7) (A := [1,2,3,4,5])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row6_7 (n u : Nat) (lo : 7 ≤ n) (hi : u ≤ 8) :
    Small 6 52 43 81 67 n u :=
  block (l := 7) (h := 8) (A := [0,2,3,4,5,6])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row6_8 (n u : Nat) (lo : 8 ≤ n) (hi : u ≤ 9) :
    Small 6 52 43 81 67 n u :=
  block (l := 8) (h := 9) (A := [0,1,3,4,5,6,7])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row6_9 (n u : Nat) (lo : 9 ≤ n) (hi : u ≤ 11) :
    Small 6 52 43 81 67 n u :=
  block (l := 9) (h := 11) (A := [0,1,2,4,5,6,7,8])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row6_11 (n u : Nat) (lo : 11 ≤ n) (hi : u ≤ 13) :
    Small 6 52 43 81 67 n u :=
  block (l := 11) (h := 13) (A := [1,2,3,4,6,7,8,9,10])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row6_13 (n u : Nat) (lo : 13 ≤ n) (hi : u ≤ 16) :
    Small 6 52 43 81 67 n u :=
  block (l := 13) (h := 16) (A := [0,1,3,4,5,6,8,9,10,11,12])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row6_16 (n u : Nat) (lo : 16 ≤ n) (hi : u ≤ 19) :
    Small 6 52 43 81 67 n u :=
  block (l := 16) (h := 19) (A := [1,2,3,4,6,7,8,9,11,12,13,14,15])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row6_19 (n u : Nat) (lo : 19 ≤ n) (hi : u ≤ 23) :
    Small 6 52 43 81 67 n u :=
  block (l := 19) (h := 23) (A := [0,2,4,5,6,7,9,10,12,13,14,15,16,18])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row6_23 (n u : Nat) (lo : 23 ≤ n) (hi : u ≤ 27) :
    Small 6 52 43 81 67 n u :=
  block (l := 23) (h := 27) (A := [0,1,3,4,6,8,9,10,11,13,14,16,17,18,19,20,22])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row6_27 (n u : Nat) (lo : 27 ≤ n) (hi : u ≤ 33) :
    Small 6 52 43 81 67 n u :=
  block (l := 27) (h := 33) (A := [0,1,2,4,5,7,8,9,10,11,13,14,18,19,20,22,23,24,25,26])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row6_33 (n u : Nat) (lo : 33 ≤ n) (hi : u ≤ 40) :
    Small 6 52 43 81 67 n u :=
  block (l := 33) (h := 40) (A := [4,5,6,7,8,11,12,13,14,15,18,19,20,21,23,24,25,26,28,29,30,31,32])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem heads6 (n : Nat) (lo : 5 ≤ n) (hi : n < 35) :
    Small 6 52 43 81 67 n (n+1) := by
  by_cases h5 : n < 6
  · exact row6_5 n _ (by omega) (by omega)
  by_cases h6 : n < 7
  · exact row6_6 n _ (by omega) (by omega)
  by_cases h7 : n < 8
  · exact row6_7 n _ (by omega) (by omega)
  by_cases h8 : n < 9
  · exact row6_8 n _ (by omega) (by omega)
  by_cases h9 : n < 11
  · exact row6_9 n _ (by omega) (by omega)
  by_cases h11 : n < 13
  · exact row6_11 n _ (by omega) (by omega)
  by_cases h13 : n < 16
  · exact row6_13 n _ (by omega) (by omega)
  by_cases h16 : n < 19
  · exact row6_16 n _ (by omega) (by omega)
  by_cases h19 : n < 23
  · exact row6_19 n _ (by omega) (by omega)
  by_cases h23 : n < 27
  · exact row6_23 n _ (by omega) (by omega)
  by_cases h27 : n < 33
  · exact row6_27 n _ (by omega) (by omega)
  exact row6_33 n _ (by omega) (by omega)

theorem factor6 (n : Nat) (lo : 5 ≤ n) :
    Factored 6 7 5 52 43 81 67 n n := by
  obtain ⟨A,l,m,t,ha,h4,hl,hlen,hm,hr⟩ :=
    lift (g := 5) (by decide) alphabet6 rfl
      (Nat.le_of_lt exponents6.2) (by decide) heads6 n (by omega)
  exact ⟨A,l,m,t,ha.restrict (Nat.le_refl _) (by omega),h4,hl,hlen,hm,hr⟩

theorem uniform6 (n : Nat) :
    ∃ A : List Nat, Maximal 6 n A ∧ A.length^81 ≤ 5^14*n^67 :=
  all_lengths (k := 6) (r := 81) (s := 67) (by decide) (by decide) (factor6 n)

#print axioms exponents6
#print axioms factor6
#print axioms uniform6

end Radix
