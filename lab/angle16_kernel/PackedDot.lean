import Angle16Cyclic

/-!
Exact dot products by evaluation in base 2^80. All bounds are uniform
for lists of length at most 512 with 31-bit unsigned digits.
-/

namespace Angle16.Packed
open Lasserre3CyclicSOS

set_option autoImplicit false
set_option maxHeartbeats 2000000

def R : Nat := 1208925819614629174706176
def U : Nat := 2147483648
def C : Nat := 1073741824

def low : List Nat → Nat
  | [] => 0
  | x :: xs => x + R * low xs

def high : List Nat → Nat
  | [] => 0
  | y :: ys => y * R^ys.length + high ys

def dot : List Nat → List Nat → Nat
  | x :: xs, y :: ys => x*y + dot xs ys
  | _, _ => 0

def ok (xs : List Nat) := ∀ x ∈ xs, x < U

theorem head_ok {x : Nat} {xs : List Nat} (h : ok (x :: xs)) : x < U :=
  h x List.mem_cons_self

theorem tail_ok {x : Nat} {xs : List Nat} (h : ok (x :: xs)) : ok xs :=
  fun z hz => h z (List.mem_cons_of_mem _ hz)

theorem high_bound (ys : List Nat) (h : ok ys) :
    R * high ys ≤ 2 * U * R^ys.length := by
  induction ys with
  | nil => simp [high]
  | cons y ys ih =>
    have hy := head_ok h
    have h1 := Nat.mul_le_mul_right (R^ys.length) (Nat.le_of_lt hy)
    have h2 := ih (tail_ok h)
    rw [high,List.length_cons,Nat.pow_succ,Nat.mul_add]
    have h3 := Nat.mul_le_mul_left R h1
    unfold R U at *
    omega

theorem dot_bound (xs ys : List Nat) (hx : ok xs) (hy : ok ys) :
    dot xs ys ≤ xs.length * (U*U) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [dot]
  | cons x xs ih =>
    cases ys with
    | nil => simp [dot]
    | cons y ys =>
      have h := ih ys (tail_ok hx) (tail_ok hy)
      have h0 := Nat.mul_le_mul (Nat.le_of_lt (head_ok hx)) (Nat.le_of_lt (head_ok hy))
      rw [dot,List.length_cons,Nat.succ_mul]
      omega

/-- The remainder is too small to produce a carry into the target digit. -/
theorem expansion (xs ys : List Nat) (hx : ok xs) (hy : ok ys)
    (he : xs.length = ys.length) :
    ∃ l k : Nat,
      R * low xs * high ys = l + R^xs.length * (dot xs ys + R*k) ∧
      R*l ≤ 2*U*U*xs.length*R^xs.length := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨0,0,by simp [low,high,dot]⟩
    | cons => simp at he
  | cons x xs ih =>
    cases ys with
    | nil => simp at he
    | cons y ys =>
      have hn : xs.length = ys.length := by simpa using he
      obtain ⟨l,k,heq,hb⟩ := ih ys (tail_ok hx) (tail_ok hy) hn
      refine ⟨R * x * high ys + R*l, k + y * low xs, ?_, ?_⟩
      · rw [high,low,dot,List.length_cons,Nat.pow_succ,← hn]
        have aux (r u v a b z i j t : Nat)
            (h : r*u*v = i + z*(t+r*j)) :
            r*(a+r*u)*(b*z+v) =
            (r*a*v+r*i)+z*r*(a*b+t+r*(j+b*u)) := by grind
        exact aux R _ _ _ _ _ _ _ _ heq
      · have hH := high_bound ys (tail_ok hy)
        rw [← hn] at hH
        have hX := Nat.mul_le_mul (Nat.le_of_lt (head_ok hx)) hH
        rw [List.length_cons,Nat.pow_succ]
        calc
          _ = R * (x*(R*high ys) + R*l) := by grind
          _ ≤ R * (U*(2*U*R^xs.length) + 2*U*U*xs.length*R^xs.length) :=
            Nat.mul_le_mul_left R (Nat.add_le_add hX hb)
          _ = _ := by grind

theorem digit (xs ys : List Nat) (hx : ok xs) (hy : ok ys)
    (he : xs.length = ys.length) (hn : xs.length ≤ 512) :
    (R * low xs * high ys / R^xs.length) % R = dot xs ys := by
  obtain ⟨l,k,heq,hb⟩ := expansion xs ys hx hy he
  have hp : 0 < R^xs.length := Nat.pow_pos (by decide)
  have hm : 2*U*U*xs.length < R := by unfold R U; omega
  have hi := Nat.mul_lt_mul_of_pos_right hm hp
  have hlt : l < R^xs.length := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt hb hi)
  have hd := dot_bound xs ys hx hy
  have hdot : dot xs ys < R := by unfold R U at *; omega
  rw [heq,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hlt,Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hdot]

def toInt (xs : List Nat) : List Int :=
  xs.map fun (x : Nat) => (x : Int) - (C : Int)

theorem bias (xs ys : List Nat) (he : xs.length = ys.length) :
    dotList (toInt xs) (toInt ys) =
      (dot xs ys : Int) - (C : Int) * ((xs.sum : Int)+(ys.sum : Int)) +
        (xs.length : Int) * (C : Int) * (C : Int) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [dotList,toInt,dot]
    | cons => simp at he
  | cons x xs ih =>
    cases ys with
    | nil => simp at he
    | cons y ys =>
      have hh := ih ys (by simpa using he)
      change dotList (((x : Int) - C) :: toInt xs) (((y : Int) - C) :: toInt ys) = _
      rw [dotList,hh,dot,List.sum_cons,List.sum_cons,List.length_cons]
      simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_succ]
      grind

def accumulate : List Nat → Nat → Nat
  | [], d => d
  | x :: xs, d => accumulate xs (R*d+x)

theorem acc_high (xs : List Nat) (d : Nat) :
    accumulate xs d = d*R^xs.length + high xs := by
  induction xs generalizing d with
  | nil => simp [accumulate,high]
  | cons x xs ih =>
    rw [accumulate,ih,List.length_cons,Nat.pow_succ,high]
    grind

def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, v => v % U :: unpack n (v >>> 31)

theorem unpack_spec (n v : Nat) : (unpack n v).length = n ∧ ok (unpack n v) := by
  induction n generalizing v with
  | zero => simp [unpack,ok]
  | succ n ih =>
    have ht := ih (v >>> 31)
    rw [unpack,List.length_cons,ht.1]
    refine ⟨rfl,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with ha | ha
    · rw [ha]
      exact Nat.mod_lt _ (by decide)
    · exact ht.2 _ ha

structure PackedRow where
  i : Nat
  b : Nat
  v : Nat
  forward : Nat
  reverse : Nat
  total : Nat

def validRow (n : Nat) (p : PackedRow) : Bool :=
  let xs := unpack n p.v
  (p.forward == low xs) && (p.reverse == accumulate xs 0) && (p.total == xs.sum)

def compressed (n : Nat) (a b : PackedRow) : Int :=
  (((R * a.forward * b.reverse / R^n) % R : Nat) : Int) -
   (C : Int) * ((a.total : Int)+(b.total : Int)) +
   (n : Int) * (C : Int) * (C : Int)

def gramRow (n : Nat) (r : PackedRow) := toInt (unpack n r.v)

theorem exact_dot (n : Nat) (hn : n ≤ 512) (a b : PackedRow)
    (ha : validRow n a = true) (hb : validRow n b = true) :
    compressed n a b = dotList (gramRow n a) (gramRow n b) := by
  simp only [validRow,Bool.and_eq_true,beq_iff_eq,acc_high,Nat.zero_mul,Nat.zero_add] at ha hb
  obtain ⟨h1,h2⟩ := unpack_spec n a.v
  obtain ⟨h3,h4⟩ := unpack_spec n b.v
  have he := h1.trans h3.symm
  have hd := digit _ _ h2 h4 he (by omega)
  rw [h1] at hd
  unfold compressed gramRow
  rw [bias _ _ he,ha.1.1,hb.1.2,ha.2,hb.2,hd,h1]

def residual (S2 n : Nat) (μ : Nat → Int) (a b : PackedRow) : Int :=
  (S2 : Int) * μ (a.b ||| b.b) - compressed n a b

def off (S2 n : Nat) (μ : Nat → Int) (a b : PackedRow) : Int :=
  if b.i == a.i then 0 else
    let z := residual S2 n μ a b
    if z < 0 then -z else z

def rowTest (S2 n : Nat) (μ : Nat → Int) (rs : List PackedRow) (a : PackedRow) : Bool :=
  decide (sumList rs (off S2 n μ a) ≤ residual S2 n μ a a)

def expand (n : Nat) (a : PackedRow) : Nat × Nat × Int × List Int :=
  (a.i,a.b,1,gramRow n a)

theorem row_sound (S n : Nat) (hn : n ≤ 512) (μ : Nat → Int) (rs : List PackedRow)
    (hgood : rs.all (validRow n) = true)
    (hpass : rs.all (rowTest (S*S) n μ rs) = true) :
    checkDiagDomPSDSlice (S : Int) (rs.map (expand n)) (rs.map (expand n)) μ = true := by
  rw [List.all_eq_true] at hgood hpass
  simp only [checkDiagDomPSDSlice,List.all_map,List.all_eq_true,Function.comp_apply,
    expand,checkDiagDomRow,sumList_map,Int.mul_one,decide_eq_true_eq]
  intro a ha
  have h := hpass a ha
  simp only [rowTest,residual,Int.natCast_mul,decide_eq_true_eq,exact_dot n hn a a
    (hgood a ha) (hgood a ha)] at h
  apply Int.le_trans _ h
  apply sumList_le
  intro b hb
  simp only [off,residual,Int.natCast_mul,exact_dot n hn a b (hgood a ha) (hgood b hb)]
  exact Int.le_refl _

def support (p S : Nat) := (List.range p).filter (fun i => S.testBit i)

def bad (p S : Nat) : Bool :=
  let xs := support p S
  xs.any fun a => xs.any fun b => xs.any fun c =>
    decide (a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (a+c)%p = (2*b)%p)

theorem bad_of_ap {p S : Nat} (h : has3APMod p S) : bad p S = true := by
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc,he,h1,h2,h3⟩ := h
  simp only [bad,support,List.any_eq_true,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨a,⟨ha,h1⟩,b,⟨hb,h2⟩,c,⟨hc,h3⟩,hab,hac,hbc,he⟩

def basisOf (rs : List PackedRow) := rs.map PackedRow.b

def header (p n : Nat) (d obj : Int) (t : IntTree) (rs : List PackedRow) : Bool :=
  let b := basisOf rs
  decide (n = rs.length ∧ n ≤ 512 ∧ 0 < d) &&
  (rs.map PackedRow.i == List.range n) &&
  (lookupIntTree t 0 == d) &&
  (sumList (List.range p) (fun i => lookupIntTree t (1 <<< i)) == obj) &&
  b.contains 0 &&
  (List.range p).all (fun a => b.contains (1 <<< a)) &&
  (List.range p).all (fun a => (List.range p).all (fun c =>
    b.contains ((1 <<< a) ||| (1 <<< c)))) &&
  decide b.Nodup

private theorem hit {b : List Nat} {a : Nat} (h : b.contains a = true) :
    (List.range b.length).any (fun i => b.getD i 0 == a) = true := by
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem (List.contains_iff_mem.mp h)
  rw [List.any_eq_true]
  refine ⟨i,List.mem_range.mpr hi,?_⟩
  rw [list_getD_eq_getElem _ _ _ hi,he]
  simp

theorem rows_eq (rs : List PackedRow) (n : Nat) (hs : n = rs.length)
    (hix : rs.map PackedRow.i = List.range n) :
    rs.map (expand n) =
    (List.range (basisOf rs).length).map (fun i =>
      (i, (basisOf rs).getD i 0,
       (List.replicate (basisOf rs).length (1 : Int)).getD i 0,
       (rs.map (gramRow n)).getD i [])) := by
  have hb : (basisOf rs).length = n := by simp [basisOf,hs]
  rw [hb]
  apply List.ext_getElem
  · simp [hs]
  intro i hi hi'
  have hi0 : i < n := by simpa using hi'
  have hi1 : i < rs.length := by omega
  have hh : (rs[i]).i = i := by
    have h : i < (rs.map PackedRow.i).length := by simpa
    have he := List.getElem_of_eq hix h
    simpa using he
  rw [List.getElem_map,List.getElem_map,List.getElem_range]
  rw [list_getD_eq_getElem _ _ _ (by omega),
      list_getD_eq_getElem _ _ _ (by simpa),
      list_getD_eq_getElem _ _ _ (by simpa)]
  simp [expand,basisOf,hh]

theorem lower (p n : Nat) (d obj : Int) (t : IntTree) (rs : List PackedRow)
    (hh : header p n d obj t rs = true)
    (ht : checkTree (bad p) d t = true)
    (hv : rs.all (validRow n) = true)
    (hr : rs.all (rowTest 10000000000 n (lookupIntTree t) rs) = true) :
    ∃ μ, CyclicLasserrePos p 2 d μ ∧ sumList (List.range p) (fun x => μ (1 <<< x)) = obj := by
  simp only [header,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hh
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hs,hn,hd⟩,hi⟩,hnorm⟩,ho⟩,hz⟩,hu⟩,hp⟩,hnd⟩ := hh
  have hc : (basisOf rs).length = n := by simp [basisOf,hs]
  refine ⟨lookupIntTree t,⟨hd,hnorm,?_,?_,?_⟩,ho⟩
  · exact fun S hap => tree_zero t S ht (bad_of_ap hap)
  · exact fun S _ _ => tree_bounds (Int.le_of_lt hd) t S ht
  · apply primal_sos p (basisOf rs) (lookupIntTree t) 100000 (rs.map (gramRow n)) (hit hz)
    · rw [List.all_eq_true] at hu ⊢
      exact fun a ha => hit (hu a ha)
    · simp only [List.all_eq_true] at hp ⊢
      intro a ha b hb
      split
      · rfl
      · exact hit (hp a ha b hb)
    · exact hnd
    · decide
    · rw [List.all_eq_true]
      intro i hi'
      have h := List.mem_range.mp hi'
      have ht' : i < (rs.map (gramRow n)).length := by simp; omega
      rw [list_getD_eq_getElem _ _ _ ht',List.getElem_map]
      simp [gramRow,toInt,(unpack_spec n _).1,hc]
    · apply checkDiagDomPSD_of_rows _ _ _ _ _ _ (rows_eq rs n hs hi)
      exact row_sound 100000 n hn (lookupIntTree t) rs hv hr

theorem combine {α : Type} {f : α → Bool} {xs ys : List α}
    (hx : xs.all f = true) (hy : ys.all f = true) :
    (xs ++ ys).all f = true := by simp [List.all_append,hx,hy]

theorem tree_step {p : Nat} {d : Int} {k : Nat} {v : Int} {l r : IntTree}
    (h : (decide (0 ≤ v) && decide (v ≤ d) && !bad p k) = true)
    (hl : checkTree (bad p) d l = true) (hr : checkTree (bad p) d r = true) :
    checkTree (bad p) d (.node k v l r) = true := by
  rw [checkTree,h,hl,hr]
  rfl

def headInfo (p n : Nat) (d obj : Int) (t : IntTree) (rs : List PackedRow) : Bool :=
  let b := basisOf rs
  decide (n = rs.length ∧ n ≤ 512 ∧ 0 < d) &&
  (rs.map PackedRow.i == List.range n) &&
  (lookupIntTree t 0 == d) &&
  (sumList (List.range p) (fun i => lookupIntTree t (1 <<< i)) == obj) &&
  b.contains 0 &&
  (List.range p).all (fun a => b.contains (1 <<< a))

def pairsAt (p : Nat) (rs : List PackedRow) (a : Nat) : Bool :=
  (List.range p).all (fun c => (basisOf rs).contains ((1 <<< a) ||| (1 <<< c)))

theorem headJoin {p n : Nat} {d obj : Int} {t : IntTree} {rs : List PackedRow}
    (hh : headInfo p n d obj t rs = true)
    (hpair : (List.range p).all (pairsAt p rs) = true)
    (hd : decide (basisOf rs).Nodup = true) : header p n d obj t rs = true := by
  change (headInfo p n d obj t rs && (List.range p).all (pairsAt p rs) &&
          decide (basisOf rs).Nodup) = true
  rw [hh,hpair,hd]
  rfl

end Angle16.Packed
