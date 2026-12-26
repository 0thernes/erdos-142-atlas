import ParityFarkasCerts

/-!
An obstruction at q = 19, b = 734 for the specific checker checkDPCert.
All sums use integer arithmetic. The certificate assigns rational weights
with a common positive denominator to legal parallel classes and pencils.
-/

namespace AG3Q.Barrier

abbrev Five := Int × Int × Int × Int × Int
abbrev Form := Nat → Five

def empty : Five := (0,0,0,0,0)

def add5 (u v : Five) : Five :=
  (u.1 + v.1, u.2.1 + v.2.1, u.2.2.1 + v.2.2.1,
   u.2.2.2.1 + v.2.2.2.1, u.2.2.2.2 + v.2.2.2.2)

def scale5 (z : Int) (u : Five) : Five :=
  (z*u.1, z*u.2.1, z*u.2.2.1, z*u.2.2.2.1, z*u.2.2.2.2)

def dot (u v : Five) : Int :=
  u.1*v.1 + u.2.1*v.2.1 + u.2.2.1*v.2.2.1 +
  u.2.2.2.1*v.2.2.2.1 + u.2.2.2.2*v.2.2.2.2

def zero : Form := fun _ => empty
def plus (f g : Form) : Form := fun k => add5 (f k) (g k)
def times (z : Int) (f : Form) : Form := fun k => scale5 z (f k)
def slot (j : Nat) (u : Five) : Form := fun k => if k = j then u else empty

def globals (c : DPCert) : Five := (c.l0,c.gsq,c.h0,c.h1,c.h2)
def variables (c : DPCert) (k : Nat) : Five :=
  if k = 32 then globals c else c.inner.getD k empty

def eval (c : DPCert) (f : Form) : Int :=
  sumInt ((List.range 33).map fun k => dot (variables c k) (f k))

theorem eval_zero (c : DPCert) : eval c zero = 0 := by
  have e : ∀ k, dot (variables c k) (zero k) = 0 := by intro k; simp [dot,zero,empty]
  unfold eval
  simp only [e, sumInt_map_const, Int.mul_zero]

theorem eval_plus (c : DPCert) (f g : Form) : eval c (plus f g) = eval c f + eval c g := by
  unfold eval
  rw [← sumInt_map_add]
  apply sumInt_map_eq
  intro k _
  unfold dot plus add5
  simp only [Int.mul_add]
  omega

theorem eval_times (c : DPCert) (z : Int) (f : Form) : eval c (times z f) = z * eval c f := by
  unfold eval
  rw [← sumInt_map_mul_left]
  apply sumInt_map_eq
  intro k _
  unfold dot times scale5
  simp only
  grind

private theorem at_term (F : Nat → Five) (u : Five) (j n : Nat) :
    sumInt ((List.range n).map fun k => dot (F k) (slot j u k)) =
      if j < n then dot (F j) u else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, sumInt_append, ih]
    by_cases h : n = j
    · subst n; simp [slot]
    · have dz : dot (F n) (slot j u n) = 0 := by simp [slot,h,dot,empty]
      by_cases hj : j < n
      · simp [dz,hj,show j < n+1 by omega]
      · simp [dz,hj,show ¬j < n+1 by omega]

theorem eval_slot (c : DPCert) (j : Nat) (hj : j < 33) (u : Five) :
    eval c (slot j u) = dot (variables c j) u := by
  unfold eval
  rw [at_term]
  simp only [hj, ↓reduceIte]

def total {α : Type} (xs : List α) (f : α → Form) : Form :=
  xs.foldr (fun x a => plus (f x) a) zero

theorem eval_total {α : Type} (c : DPCert) (xs : List α) (f : α → Form) :
    eval c (total xs f) = sumInt (xs.map fun x => eval c (f x)) := by
  induction xs with
  | nil => exact eval_zero c
  | cons a xs ih =>
    change eval c (plus (f a) (total xs f)) = _
    rw [eval_plus, ih]
    rfl

def covered (v : List Int) (n r : Nat) (a : Int) : Bool :=
  match dpMin (v.map (fun x => -x)) n r with
  | none => true
  | some u => decide (0 ≤ a + u)

def planeRow (c : DPCert) (x : Nat) := c.inner.getD x empty
def nu (c : DPCert) (i : Nat) := c.nu.getD (i-1) []

def price (c : DPCert) (i : Nat) : Int :=
  c.h0 + (i : Int) * c.h1 + ((i*(i-1) : Nat) : Int) * c.h2

def rhs : Five := (381,10760440,137541,279654,538022)

structure Valid (c : DPCert) : Prop where
  len : c.mu.length = 32
  par : covered c.mu 19 31 c.l0 = true
  pen : ∀ i, 1 ≤ i → i ≤ 19 →
    (nu c i).length = 32 ∧ covered (nu c i) 20 (734+19*i-740) (price c i) = true
  row : ∀ x < 32, checkInnerRow 19 734 (37+x) (fun i => getInt (nu c i) x) (planeRow c x) = true ∧
    0 ≤ getInt c.mu x + c.gsq * (((37+x)*(37+x-1) : Nat) : Int) +
      innerDualVal 19 (37+x) (planeRow c x)
  negative : dot (globals c) rhs < 0

theorem extract (c : DPCert) (hq : c.q = 19) (hb : c.b = 734)
    (h : checkDPCert c = true) : Valid c := by
  simp only [checkDPCert,hq,hb,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hm⟩, hcl⟩, hp⟩, hr⟩, he⟩
  rw [list_all_iff] at hp hr
  refine ⟨hm,hcl,?_,?_,he⟩
  · intro i hi hx
    have hpi := hp (i-1) (List.mem_range.mpr (by omega))
    rw [Nat.sub_add_cancel hi] at hpi
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hpi
    refine ⟨hpi.1,?_⟩
    have hu := hpi.2
    unfold covered nu price
    cases hd : dpMin ((c.nu.getD (i-1) []).map (fun x => -x)) 20 (734+19*i-740) with
    | none => rfl
    | some u =>
      change dpMin _ (19+1) (734+19*i-(19+1)*(2*19-1)) = some u at hd
      rw [hd] at hu
      exact hu
  · intro x hx
    have hrx := hr x (List.mem_range.mpr hx)
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hrx
    exact hrx

theorem cover_sum (v : List Int) (n r : Nat) (a : Int) (xs : List Nat)
    (hl : v.length = 32) (hc : covered v n r a = true) (hn : xs.length = n)
    (hr : sumNat xs = r) (hx : ∀ x ∈ xs, x < 32) :
    0 ≤ a + sumInt (xs.map fun x => -getInt v x) := by
  obtain ⟨m,hm,hb⟩ := dpTable_le_sum (v.map (fun x => -x)) 0 r xs
    (by
      intro x hu
      simp only [Nat.sub_zero, List.length_map, hl]
      exact ⟨Nat.zero_le _,hx _ hu⟩)
    (by simp only [Nat.mul_zero,Nat.sub_zero,hr,Nat.le_refl])
  simp only [Nat.mul_zero,Nat.sub_zero,hr,hn] at hm
  have hd : dpMin (v.map (fun x => -x)) n r = some m := hm
  unfold covered at hc
  rw [hd] at hc
  simp only [decide_eq_true_eq] at hc
  simp only [Nat.sub_zero,getInt_map_neg] at hb
  omega

def p1 (s i : Nat) : Int :=
  if s%2 == 0 then (if i%2 == 0 then 1 else 0) else (if i%2 == 1 then 1 else 0)
def p2 (s i : Nat) : Int :=
  if s%2 == 0 then (if i%2 == 0 then i else 0) else (if i%2 == 0 then ((19-i : Nat) : Int) else 0)
def points (s i : Nat) : Five := (1,i,((i*(i-1) : Nat) : Int),p1 s i,p2 s i)
def plane (s : Nat) : Five :=
  (380,((20*s : Nat) : Int),((s*(s-1) : Nat) : Int),20,if s%2 == 0 then (s : Int) else ((361-s : Nat) : Int))

theorem coeff (c : DPCert) (hc : Valid c) (x : Nat) (hx : x < 32) :
    0 ≤ (planeRow c x).2.2.2.1 ∧ 0 ≤ (planeRow c x).2.2.2.2 ∧
    ∀ i, 1 ≤ i → i ≤ 19 → 37+x+19*37 ≤ 734+19*i →
      dot (planeRow c x) (points (37+x) i) ≤ getInt (nu c i) x := by
  have h := (hc.row x hx).1
  simp only [checkInnerRow,Bool.and_eq_true,decide_eq_true_eq,list_all_iff] at h
  refine ⟨h.1.1,h.1.2,?_⟩
  intro i hi hj ht
  have hv := h.2 (i-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hi] at hv
  simp only [show ¬(734 + 19*i < 37+x+19*(2*19-1)) by omega, ↓reduceIte,
    decide_eq_true_eq] at hv
  unfold dot points p1 p2
  simp only [Int.mul_one]
  rw [Int.mul_comm (planeRow c x).2.1,Int.mul_comm (planeRow c x).2.2.1]
  exact hv

def head (i : Nat) : Form :=
  slot 32 (if i = 0 then (1,0,0,0,0) else (0,0,1,i,((i*(i-1) : Nat) : Int)))

def part (i x : Nat) : Form :=
  if i = 0 then
    plus (slot 32 (0,(((37+x)*(37+x-1) : Nat) : Int),0,0,0)) (slot x (plane (37+x)))
  else times (-1) (slot x (points (37+x) i))

structure Block where
  i : Nat
  mult : Nat
  xs : List Nat

def legal (t : Block) : Bool :=
  decide (t.i ≤ 19) &&
  decide (t.xs.length = if t.i = 0 then 19 else 20) &&
  decide (sumNat t.xs = if t.i = 0 then 31 else 734 + 19*t.i - 740) &&
  t.xs.all (fun x => decide (x < 32 ∧ (t.i = 0 ∨ 37+x+19*37 ≤ 734+19*t.i)))

def linear (t : Block) : Form :=
  times t.mult (plus (head t.i) (total t.xs (part t.i)))

theorem parallel (c : DPCert) (hc : Valid c) (x : Nat) (hx : x < 32) :
    -getInt c.mu x ≤ eval c (part 0 x) := by
  have h := (hc.row x hx).2
  unfold part
  rw [ite_eq_left rfl, eval_plus, eval_slot _ _ (by decide), eval_slot _ _ (by omega)]
  have he : dot (variables c x) (plane (37+x)) = innerDualVal 19 (37+x) (planeRow c x) := by
    unfold variables
    rw [ite_eq_right (show x ≠ 32 by omega)]
    rfl
  rw [he]
  have hg : dot (variables c 32) (0,(((37+x)*(37+x-1) : Nat) : Int),0,0,0) =
      c.gsq * (((37+x)*(37+x-1) : Nat) : Int) := by simp [dot,variables,globals]
  rw [hg]
  omega

theorem pencil (c : DPCert) (hc : Valid c) (i x : Nat) (hi : 1 ≤ i) (hj : i ≤ 19)
    (hx : x < 32) (ht : 37+x+19*37 ≤ 734+19*i) :
    -getInt (nu c i) x ≤ eval c (part i x) := by
  unfold part
  rw [ite_eq_right (show i ≠ 0 by omega), eval_times, eval_slot _ _ (by omega)]
  have he : variables c x = planeRow c x := by
    unfold variables
    rw [ite_eq_right (show x ≠ 32 by omega)]
    rfl
  rw [he]
  have h := (coeff c hc x hx).2.2 i hi hj ht
  omega

theorem linear_nonneg (c : DPCert) (hc : Valid c) (t : Block) (ht : legal t = true) :
    0 ≤ eval c (linear t) := by
  simp only [legal,Bool.and_eq_true,list_all_iff,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨hj,hn⟩,hr⟩,hx⟩ := ht
  unfold linear
  rw [eval_times, eval_plus, eval_total]
  apply Int.mul_nonneg (Int.natCast_nonneg _)
  have hh : ∀ x ∈ t.xs, x < 32 := fun _ h => (hx _ h).1
  by_cases hi : t.i = 0
  · simp only [hi,↓reduceIte] at hn hr ⊢
    have h := cover_sum c.mu 19 31 _ t.xs hc.len hc.par hn hr hh
    have hm := sumInt_map_le t.xs (fun x => -getInt c.mu x) (fun x => eval c (part 0 x))
      (fun x u => parallel c hc x (hh _ u))
    have h0 : eval c (head 0) = c.l0 := by
      unfold head
      rw [eval_slot _ _ (by decide)]
      simp [dot,variables,globals]
    rw [h0]
    omega
  · simp only [hi,↓reduceIte] at hn hr
    have ip : 1 ≤ t.i := by omega
    obtain ⟨hl,hp⟩ := hc.pen t.i ip hj
    have h := cover_sum _ 20 _ _ t.xs hl hp hn hr hh
    have hm := sumInt_map_le t.xs (fun x => -getInt (nu c t.i) x)
      (fun x => eval c (part t.i x))
      (fun x u => pencil c hc t.i x ip hj (hh _ u) ((hx _ u).2.resolve_left hi))
    have h0 : eval c (head t.i) = price c t.i := by
      unfold head
      rw [eval_slot _ _ (by decide)]
      simp [hi,dot,variables,globals,price,Int.mul_comm]
    rw [h0]
    omega

def compatible (v : Five) : Bool :=
  decide (v.1 = 0 ∧ v.2.1 = 0 ∧ v.2.2.1 = 0 ∧ v.2.2.2.1 ≤ 0 ∧ v.2.2.2.2 ≤ 0)

def check (d : Nat) (ts : List Block) : Bool :=
  let F := total ts linear
  decide (0 < d) && ts.all legal && decide (F 32 = scale5 d rhs) &&
    (List.range 32).all (fun x => compatible (F x))

theorem end_negative (c : DPCert) (hnn : ∀ k < 32, 0 ≤ (planeRow c k).2.2.2.1 ∧ 0 ≤ (planeRow c k).2.2.2.2)
    (hneg0 : dot (globals c) rhs < 0) (f : Form) (d : Nat) (hd : 0 < d)
    (hg : f 32 = scale5 d rhs) (hf : ∀ x ∈ List.range 32, compatible (f x) = true) :
    eval c f < 0 := by
  have hinner : sumInt ((List.range 32).map fun k => dot (variables c k) (f k)) ≤ 0 := by
    have hl := sumInt_map_le (List.range 32) (fun k => dot (variables c k) (f k))
      (fun _ => 0) (by
        intro k hk
        have h := hf k hk
        simp only [compatible,decide_eq_true_eq] at h
        obtain ⟨ha,hb,hc',hd',he⟩ := h
        have ht := List.mem_range.mp hk
        have hn := hnn k ht
        have hv : variables c k = planeRow c k := by
          unfold variables
          rw [ite_eq_right (show k ≠ 32 by omega)]
          rfl
        rw [hv]
        have ha' := Int.mul_nonpos_of_nonneg_of_nonpos hn.1 hd'
        have hb' := Int.mul_nonpos_of_nonneg_of_nonpos hn.2 he
        simp only [dot,ha,hb,hc',Int.mul_zero]
        omega)
    simpa only [sumInt_map_const,Int.mul_zero] using hl
  have he : dot (variables c 32) (f 32) = (d : Int) * dot (globals c) rhs := by
    rw [hg]
    change dot (globals c) _ = _
    unfold dot scale5
    simp only
    grind
  have hneg := Int.mul_neg_of_pos_of_neg (show (0 : Int) < (d : Int) by omega) hneg0
  unfold eval
  rw [show 33 = 32+1 from rfl, List.range_succ, List.map_append, sumInt_append]
  simp only [List.map_cons,List.map_nil,sumInt_cons,sumInt_nil,Int.add_zero,he]
  omega

theorem reject (d : Nat) (ts : List Block) (hz : check d ts = true)
    (c : DPCert) (hq : c.q = 19) (hb : c.b = 734) : checkDPCert c = false := by
  cases hh : checkDPCert c with
  | false => rfl
  | true =>
    have hc := extract c hq hb hh
    simp only [check,Bool.and_eq_true,list_all_iff,decide_eq_true_eq] at hz
    obtain ⟨⟨⟨hd,hl⟩,hg⟩,hf⟩ := hz
    have he := end_negative c (fun k hk => ⟨(coeff c hc k hk).1,(coeff c hc k hk).2.1⟩)
      hc.negative _ d hd hg hf
    rw [eval_total] at he
    have hp := sumInt_map_nonneg ts (fun t => eval c (linear t))
      (fun t ht => linear_nonneg c hc t (hl t ht))
    omega
end AG3Q.Barrier
