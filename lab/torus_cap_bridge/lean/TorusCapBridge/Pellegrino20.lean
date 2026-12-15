/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

TorusCapBridge.Pellegrino20 — Pure-kernel, zero-Mathlib, zero-`Classical.choice`
Lean 4.35.0 proof of Pellegrino's Theorem (1970):
  1. `pellegrino_cap4_le_20`: Every cap set in `F_3^4` has cardinality `≤ 20`.
  2. `pel20_witness`: Explicit 20-cap in `F_3^4`, hence `M(3, 4) = r_3(F_3^4) = 20`.
  3. `reducible4_le_20`: Every midpoint-reducible subset of `(Z/3)^4` has cardinality `≤ 20`.
-/
module
public import TorusCapBridge.Cap3Unique

@[expose] public section
namespace TorusCapBridge

set_option maxRecDepth 20000
set_option maxHeartbeats 0

/-! ## Section 1: Base-3 Arithmetic on `Fin 81` (`F_3^4`) -/

def add4N (a b : Nat) : Nat :=
  ((a % 3 + b % 3) % 3) +
  3 * (((a / 3) % 3 + (b / 3) % 3) % 3) +
  9 * (((a / 9) % 3 + (b / 9) % 3) % 3) +
  27 * (((a / 27) % 3 + (b / 27) % 3) % 3)

def neg4N (a : Nat) : Nat :=
  ((3 - a % 3) % 3) +
  3 * ((3 - (a / 3) % 3) % 3) +
  9 * ((3 - (a / 9) % 3) % 3) +
  27 * ((3 - (a / 27) % 3) % 3)

def sub4N (a b : Nat) : Nat := add4N a (neg4N b)
def third4N (a b : Nat) : Nat := neg4N (add4N a b)

def smul4N (c a : Nat) : Nat :=
  ((c * (a % 3)) % 3) +
  3 * ((c * ((a / 3) % 3)) % 3) +
  9 * ((c * ((a / 9) % 3)) % 3) +
  27 * ((c * ((a / 27) % 3)) % 3)

def dot4N (d v : Nat) : Nat :=
  ((d % 3) * (v % 3) + ((d / 3) % 3) * ((v / 3) % 3) +
   ((d / 9) % 3) * ((v / 9) % 3) + ((d / 27) % 3) * ((v / 27) % 3)) % 3

theorem add4N_lt (a b : Nat) : add4N a b < 81 := by
  unfold add4N
  have h0 : (a % 3 + b % 3) % 3 < 3 := Nat.mod_lt _ (by decide)
  have h1 : ((a / 3) % 3 + (b / 3) % 3) % 3 < 3 := Nat.mod_lt _ (by decide)
  have h2 : ((a / 9) % 3 + (b / 9) % 3) % 3 < 3 := Nat.mod_lt _ (by decide)
  have h3 : ((a / 27) % 3 + (b / 27) % 3) % 3 < 3 := Nat.mod_lt _ (by decide)
  omega

theorem neg4N_lt (a : Nat) : neg4N a < 81 := by
  unfold neg4N
  have h0 : (3 - a % 3) % 3 < 3 := Nat.mod_lt _ (by decide)
  have h1 : (3 - (a / 3) % 3) % 3 < 3 := Nat.mod_lt _ (by decide)
  have h2 : (3 - (a / 9) % 3) % 3 < 3 := Nat.mod_lt _ (by decide)
  have h3 : (3 - (a / 27) % 3) % 3 < 3 := Nat.mod_lt _ (by decide)
  omega

theorem smul4N_lt (c a : Nat) : smul4N c a < 81 := by
  unfold smul4N
  have h0 : (c * (a % 3)) % 3 < 3 := Nat.mod_lt _ (by decide)
  have h1 : (c * ((a / 3) % 3)) % 3 < 3 := Nat.mod_lt _ (by decide)
  have h2 : (c * ((a / 9) % 3)) % 3 < 3 := Nat.mod_lt _ (by decide)
  have h3 : (c * ((a / 27) % 3)) % 3 < 3 := Nat.mod_lt _ (by decide)
  omega

def add4 (a b : Fin 81) : Fin 81 := ⟨add4N a.val b.val, add4N_lt a.val b.val⟩
def neg4 (a : Fin 81) : Fin 81 := ⟨neg4N a.val, neg4N_lt a.val⟩
def sub4 (a b : Fin 81) : Fin 81 := add4 a (neg4 b)
def third4 (a b : Fin 81) : Fin 81 := neg4 (add4 a b)
def smul4 (c : Fin 3) (a : Fin 81) : Fin 81 := ⟨smul4N c.val a.val, smul4N_lt c.val a.val⟩

def IsCap4 (K : Fin 81 → Bool) : Prop :=
  ∀ a b : Fin 81, a ≠ b → K a = true → K b = true → K (third4 a b) = false

def encode4 (v : Vec 4) : Fin 81 :=
  ⟨(v ⟨0, by decide⟩).val + 3 * (v ⟨1, by decide⟩).val +
   9 * (v ⟨2, by decide⟩).val + 27 * (v ⟨3, by decide⟩).val, by
    have := (v ⟨0, by decide⟩).isLt; have := (v ⟨1, by decide⟩).isLt
    have := (v ⟨2, by decide⟩).isLt; have := (v ⟨3, by decide⟩).isLt; omega⟩

def decode4 (n : Fin 81) : Vec 4 := fun i =>
  match i.val with
  | 0 => ⟨n.val % 3, Nat.mod_lt _ (by decide)⟩
  | 1 => ⟨(n.val / 3) % 3, Nat.mod_lt _ (by decide)⟩
  | 2 => ⟨(n.val / 9) % 3, Nat.mod_lt _ (by decide)⟩
  | _ => ⟨(n.val / 27) % 3, Nat.mod_lt _ (by decide)⟩

theorem encode4_decode4 : ∀ n : Fin 81, encode4 (decode4 n) = n := by decide

theorem decode4_encode4 (v : Vec 4) : decode4 (encode4 v) = v := by
  funext ⟨iv, hiv⟩
  have := (v ⟨0, by decide⟩).isLt; have := (v ⟨1, by decide⟩).isLt
  have := (v ⟨2, by decide⟩).isLt; have := (v ⟨3, by decide⟩).isLt
  have hc : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl <;> (apply Fin.ext; simp [decode4, encode4]; omega)

theorem decode4_ext {x y : Fin 81} (h : ∀ i : Fin 4, decode4 x i = decode4 y i) : x = y := by
  have := congrArg encode4 (funext h)
  rwa [encode4_decode4, encode4_decode4] at this

theorem base3_digits4 (d0 d1 d2 d3 : Nat) (h0 : d0 < 3) (h1 : d1 < 3) (h2 : d2 < 3) (h3 : d3 < 3) :
    (d0 + 3 * d1 + 9 * d2 + 27 * d3) % 3 = d0 ∧
    ((d0 + 3 * d1 + 9 * d2 + 27 * d3) / 3) % 3 = d1 ∧
    ((d0 + 3 * d1 + 9 * d2 + 27 * d3) / 9) % 3 = d2 ∧
    ((d0 + 3 * d1 + 9 * d2 + 27 * d3) / 27) % 3 = d3 := by
  have e0 : d0 + 3 * d1 + 9 * d2 + 27 * d3 = d0 + 3 * (d1 + 3 * (d2 + 3 * d3)) := by omega
  have e1 : (d0 + 3 * d1 + 9 * d2 + 27 * d3) / 3 = d1 + 3 * (d2 + 3 * d3) := by
    rw [e0, Nat.add_mul_div_left _ _ (by decide : 0 < 3), Nat.div_eq_of_lt h0, Nat.zero_add]
  have e2 : (d0 + 3 * d1 + 9 * d2 + 27 * d3) / 9 = d2 + 3 * d3 := by
    have : (d0 + 3 * d1 + 9 * d2 + 27 * d3) / 9 = ((d0 + 3 * d1 + 9 * d2 + 27 * d3) / 3) / 3 := by
      rw [Nat.div_div_eq_div_mul]
    rw [this, e1, Nat.add_mul_div_left _ _ (by decide : 0 < 3), Nat.div_eq_of_lt h1, Nat.zero_add]
  have e3 : (d0 + 3 * d1 + 9 * d2 + 27 * d3) / 27 = d3 := by
    have : (d0 + 3 * d1 + 9 * d2 + 27 * d3) / 27 = ((d0 + 3 * d1 + 9 * d2 + 27 * d3) / 9) / 3 := by
      rw [Nat.div_div_eq_div_mul]
    rw [this, e2, Nat.add_mul_div_left _ _ (by decide : 0 < 3), Nat.div_eq_of_lt h2, Nat.zero_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e0, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
  · rw [e1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
  · rw [e2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
  · rw [e3, Nat.mod_eq_of_lt h3]

theorem fin4_val_cases (k : Fin 4) : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 := by
  rcases k with ⟨v, hv⟩; omega

theorem decode4_add4 (a b : Fin 81) (k : Fin 4) :
    (decode4 (add4 a b) k).val = ((decode4 a k).val + (decode4 b k).val) % 3 := by
  rcases k with ⟨kv, hkv⟩
  have hc := fin4_val_cases ⟨kv, hkv⟩
  have hd := base3_digits4 ((a.val % 3 + b.val % 3) % 3) (((a.val / 3) % 3 + (b.val / 3) % 3) % 3)
    (((a.val / 9) % 3 + (b.val / 9) % 3) % 3) (((a.val / 27) % 3 + (b.val / 27) % 3) % 3)
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  rcases hc with rfl | rfl | rfl | rfl
  · exact hd.1
  · exact hd.2.1
  · exact hd.2.2.1
  · exact hd.2.2.2

theorem decode4_neg4 (a : Fin 81) (k : Fin 4) :
    (decode4 (neg4 a) k).val = (3 - (decode4 a k).val) % 3 := by
  rcases k with ⟨kv, hkv⟩
  have hc := fin4_val_cases ⟨kv, hkv⟩
  have hd := base3_digits4 ((3 - a.val % 3) % 3) ((3 - (a.val / 3) % 3) % 3)
    ((3 - (a.val / 9) % 3) % 3) ((3 - (a.val / 27) % 3) % 3)
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  rcases hc with rfl | rfl | rfl | rfl
  · exact hd.1
  · exact hd.2.1
  · exact hd.2.2.1
  · exact hd.2.2.2

theorem decode4_sub4 (a b : Fin 81) (k : Fin 4) :
    (decode4 (sub4 a b) k).val = ((decode4 a k).val + (3 - (decode4 b k).val) % 3) % 3 := by
  simp only [sub4, decode4_add4, decode4_neg4]

theorem decode4_smul4 (c : Fin 3) (a : Fin 81) (k : Fin 4) :
    (decode4 (smul4 c a) k).val = (c.val * (decode4 a k).val) % 3 := by
  rcases k with ⟨kv, hkv⟩
  have hc := fin4_val_cases ⟨kv, hkv⟩
  have hd := base3_digits4 ((c.val * (a.val % 3)) % 3) ((c.val * ((a.val / 3) % 3)) % 3)
    ((c.val * ((a.val / 9) % 3)) % 3) ((c.val * ((a.val / 27) % 3)) % 3)
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  rcases hc with rfl | rfl | rfl | rfl
  · exact hd.1
  · exact hd.2.1
  · exact hd.2.2.1
  · exact hd.2.2.2

theorem decode4_third4 (a b : Fin 81) (k : Fin 4) :
    (decode4 (third4 a b) k).val = (3 - ((decode4 a k).val + (decode4 b k).val) % 3) % 3 := by
  simp only [third4, decode4_neg4, decode4_add4]

theorem third4_spec (a b c : Fin 81) :
    (vAdd (decode4 a) (decode4 b) = vAdd (decode4 c) (decode4 c)) ↔ c = third4 a b := by
  have hcoord : ∀ x y z : Fin 3, ((x.val + y.val) % 3 = (z.val + z.val) % 3) ↔ z.val = (3 - (x.val + y.val) % 3) % 3 := by
    decide
  constructor
  · intro h
    apply decode4_ext; intro k; apply Fin.ext
    have hk := congrArg Fin.val (congrFun h k)
    simp only [vAdd, f3Add] at hk
    rw [decode4_third4 a b k]
    exact (hcoord (decode4 a k) (decode4 b k) (decode4 c k)).mp hk
  · intro hc
    subst hc
    funext k; apply Fin.ext
    simp only [vAdd, f3Add]
    exact (hcoord (decode4 a k) (decode4 b k) (decode4 (third4 a b) k)).mpr (decode4_third4 a b k)

theorem capSet4_iff_isCap4 (K : Fin 81 → Bool) :
    CapSet (fun v => K (encode4 v) = true) ↔ IsCap4 K := by
  constructor
  · intro hCap a b hne ha hb
    cases hc : K (third4 a b)
    · rfl
    · exfalso
      have hmid := (third4_spec a b (third4 a b)).mpr rfl
      have hda : K (encode4 (decode4 a)) = true := by rwa [encode4_decode4]
      have hdb : K (encode4 (decode4 b)) = true := by rwa [encode4_decode4]
      have hdc : K (encode4 (decode4 (third4 a b))) = true := by rwa [encode4_decode4]
      have heq := hCap (decode4 a) (decode4 b) (decode4 (third4 a b)) hda hdb hdc hmid
      have hab : a = b := by have := congrArg encode4 heq; rwa [encode4_decode4, encode4_decode4] at this
      exact hne hab
  · intro hCap x y p hx hy hp hmid
    have hmid' : vAdd (decode4 (encode4 x)) (decode4 (encode4 y)) =
        vAdd (decode4 (encode4 p)) (decode4 (encode4 p)) := by
      rwa [decode4_encode4, decode4_encode4, decode4_encode4]
    have hp_eq := (third4_spec (encode4 x) (encode4 y) (encode4 p)).mp hmid'
    by_cases heq : encode4 x = encode4 y
    · have := congrArg decode4 heq; rwa [decode4_encode4, decode4_encode4] at this
    · exfalso
      have hfalse := hCap (encode4 x) (encode4 y) heq hx hy
      rw [← hp_eq, hp] at hfalse; exact Bool.noConfusion hfalse

/-! ## Section 2: Paraboloid Exclusion Certificates (`check993`, `check984`) -/

def forbQ9Mask (q : Nat) : Nat :=
  Q9List.foldl (fun acc p => setBit27 acc (third3N q p)) 0

def forbQ9Tbl : Nat → Nat
  | 0 => 20668417 | 1 => 76394500 | 2 => 39243778 | 3 => 103050304 | 4 => 59782912
  | 5 => 88627840 | 6 => 29821960 | 7 => 74548768 | 8 => 44730896 | 9 => 302512
  | 10 => 1197784 | 11 => 600936 | 12 => 16978486 | 13 => 67225627 | 14 => 33727533
  | 15 => 2155398 | 16 => 8534211 | 17 => 4281669 | 18 => 113246798 | 19 => 56625443
  | 20 => 94373013 | 21 => 14188937 | 22 => 7209188 | 23 => 11862354 | 24 => 102240369
  | 25 => 51134748 | 26 => 85205162 | _ => 0

theorem forbQ9Tbl_eq : ∀ q : Fin 27, forbQ9Tbl q.val = forbQ9Mask q.val := by decide +kernel

theorem forbQ9_bit_of_Q9 : ∀ q p : Fin 27, Q9Bool p = true →
    getBit27 (forbQ9Tbl q.val) (third3 q p).val = 1 := by decide +kernel

theorem forbQ9_mem_of_bit : ∀ q u : Fin 27,
    getBit27 (forbQ9Tbl q.val) u.val = 1 → Q9Bool (third3 u q) = true := by decide +kernel

def avail0Lit : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 18, 22, 23, 25, 26]

theorem avail0Lit_eq : avail0Lit = (List.range 27).filter (fun u => getBit27 (forbQ9Tbl 0) u == 0) := by
  decide

def hasHits (m : Nat) : Nat → List Nat → Bool
  | 0, _ => true
  | _, [] => false
  | need + 1, u :: us =>
    if getBit27 m u == 1 then hasHits m need us else hasHits m (need + 1) us

theorem hasHits_sound (m : Nat) : ∀ (need : Nat) (l : List Nat),
    hasHits m need l = true → l.countP (fun u => getBit27 m u == 0) + need ≤ l.length
  | 0, l, _ => by have := @List.countP_le_length _ (fun u => getBit27 m u == 0) l; omega
  | _ + 1, [], h => by simp [hasHits] at h
  | need + 1, u :: us, h => by
    unfold hasHits at h
    simp only [List.countP_cons, List.length_cons]
    by_cases h1 : (getBit27 m u == 1) = true
    · simp only [h1] at h
      have h0 : (getBit27 m u == 0) = false := by
        have hv : getBit27 m u = 1 := beq_iff_eq.mp h1
        simp [hv]
      simp only [h0, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have ih := hasHits_sound m need us h
      omega
    · simp only [h1] at h
      have ih := hasHits_sound m (need + 1) us h
      cases (getBit27 m u == 0) <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] <;> omega

def countAvail3 (m0 m1 m2 : Nat) : Nat :=
  (List.range 27).countP (fun u => getBit27 m0 u == 0 && getBit27 m1 u == 0 && getBit27 m2 u == 0)

def countAvail4 (m0 m1 m2 m3 : Nat) : Nat :=
  (List.range 27).countP (fun u =>
    getBit27 m0 u == 0 && getBit27 m1 u == 0 && getBit27 m2 u == 0 && getBit27 m3 u == 0)

theorem countP_filter_eq {α : Type} (l : List α) (p q : α → Bool) :
    (l.filter p).countP q = l.countP (fun x => p x && q x) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, List.countP_cons]
    cases hp : p x
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Nat.add_zero, ih]
    · simp only [↓reduceIte, List.countP_cons, Bool.true_and, ih]

def hasLineInList (av : List Nat) : Bool :=
  av.any fun a => av.any fun b => a < b && av.contains (third3N a b)

def check993 : Bool :=
  (List.range 26).all fun i =>
    let q2 := i + 1; let m2 := forbQ9Tbl q2; let t02 := third3N 0 q2
    let av02 := avail0Lit.filter (fun u => getBit27 m2 u == 0)
    (List.range (26 - q2)).all fun dj =>
      let q3 := q2 + 1 + dj
      if t02 == q3 then true
      else
        let m3 := forbQ9Tbl q3
        let av023 := av02.filter (fun u => getBit27 m3 u == 0)
        if av023.length < 9 then true
        else av023.length == 9 && hasLineInList av023

def check984 : Bool :=
  (List.range 26).all fun i =>
    let q2 := i + 1; let m2 := forbQ9Tbl q2; let t02 := third3N 0 q2
    let av02 := avail0Lit.filter (fun u => getBit27 m2 u == 0)
    (List.range (26 - q2)).all fun dj =>
      let q3 := q2 + 1 + dj
      if t02 == q3 then true
      else
        let m3 := forbQ9Tbl q3
        let av023 := av02.filter (fun u => getBit27 m3 u == 0)
        if av023.length < 8 then true
        else
          let need := av023.length - 7
          let t03 := third3N 0 q3
          let t23 := third3N q2 q3
          (List.range (26 - q3)).all fun dk =>
            let q4 := q3 + 1 + dk
            if t02 == q4 || t03 == q4 || t23 == q4 then true
            else hasHits (forbQ9Tbl q4) need av023

theorem check993_ok : check993 = true := by decide +kernel
theorem check984_ok : check984 = true := by decide +kernel

/-! ## Section 3: The 40 Hyperplane Directions, Bases, and Double-Counting -/

def dirs40List : List Nat :=
  [1, 3, 4, 7, 9, 10, 12, 13, 16, 19, 21, 22, 25, 27, 28, 30, 31, 34, 36, 37,
   39, 40, 43, 46, 48, 49, 52, 55, 57, 58, 61, 63, 64, 66, 67, 70, 73, 75, 76, 79]

def dirBasesList : List (Nat × Nat × Nat × Nat × Nat) :=
  [(1,3,9,27,1),(3,1,9,27,3),(4,5,9,27,1),(7,4,9,27,1),(9,1,3,27,9),
   (10,3,11,27,1),(12,1,15,27,3),(13,5,11,27,1),(16,4,11,27,1),(19,3,10,27,1),
   (21,1,12,27,3),(22,5,10,27,1),(25,4,10,27,1),(27,1,3,9,27),(28,3,9,29,1),
   (30,1,9,33,3),(31,5,9,29,1),(34,4,9,29,1),(36,1,3,45,9),(37,3,11,29,1),
   (39,1,15,33,3),(40,5,11,29,1),(43,4,11,29,1),(46,3,10,29,1),(48,1,12,33,3),
   (49,5,10,29,1),(52,4,10,29,1),(55,3,9,28,1),(57,1,9,30,3),(58,5,9,28,1),
   (61,4,9,28,1),(63,1,3,36,9),(64,3,11,28,1),(66,1,15,30,3),(67,5,11,28,1),
   (70,4,11,28,1),(73,3,10,28,1),(75,1,12,30,3),(76,5,10,28,1),(79,4,10,28,1)]

theorem dirBasesList_len : dirBasesList.length = 40 := rfl

theorem dirBasesList_map_fst : dirBasesList.map (fun x => x.1) = dirs40List := rfl

def dirBasis (idx : Nat) : Nat × Nat × Nat × Nat × Nat :=
  dirBasesList.getD idx (1, 3, 9, 27, 1)

theorem dirBasis_mem (idx : Fin 40) : dirBasis idx.val ∈ dirBasesList := by
  have hdec : ∀ i : Fin 40, dirBasis i.val ∈ dirBasesList := by decide
  exact hdec idx

def sliceEmbN (idx t u : Nat) : Nat :=
  let (_, b0, b1, b2, n) := dirBasis idx
  add4N (smul4N t n) (add4N (smul4N (u % 3) b0) (add4N (smul4N ((u / 3) % 3) b1) (smul4N ((u / 9) % 3) b2)))

def sliceEmb (idx : Fin 40) (t : Fin 3) (u : Fin 27) : Fin 81 :=
  ⟨sliceEmbN idx.val t.val u.val, add4N_lt _ _⟩

def dualBasis (n : Nat) : Nat × Nat × Nat :=
  if n == 1 then (3, 9, 27)
  else if n == 3 then (1, 9, 27)
  else if n == 9 then (1, 3, 27)
  else (1, 3, 9)

def sliceInvN (idx y : Nat) : Nat :=
  27 * dot4N (dirBasis idx).1 y +
  dot4N (dualBasis (dirBasis idx).2.2.2.2).1 y +
  3 * dot4N (dualBasis (dirBasis idx).2.2.2.2).2.1 y +
  9 * dot4N (dualBasis (dirBasis idx).2.2.2.2).2.2 y

def sliceInv (idx : Fin 40) (y : Fin 81) : Fin 81 :=
  ⟨sliceInvN idx.val y.val, by
    unfold sliceInvN
    have h0 : dot4N (dirBasis idx.val).1 y.val < 3 := by unfold dot4N; exact Nat.mod_lt _ (by decide)
    have h1 : dot4N (dualBasis (dirBasis idx.val).2.2.2.2).1 y.val < 3 := by unfold dot4N; exact Nat.mod_lt _ (by decide)
    have h2 : dot4N (dualBasis (dirBasis idx.val).2.2.2.2).2.1 y.val < 3 := by unfold dot4N; exact Nat.mod_lt _ (by decide)
    have h3 : dot4N (dualBasis (dirBasis idx.val).2.2.2.2).2.2 y.val < 3 := by unfold dot4N; exact Nat.mod_lt _ (by decide)
    omega⟩

def checkOneBasis (x : Nat × Nat × Nat × Nat × Nat) : Bool :=
  let (d, b0, b1, b2, n) := x
  let (c0, c1, c2) := dualBasis n
  d < 81 && b0 < 81 && b1 < 81 && b2 < 81 && n < 81 &&
  dot4N d b0 == 0 && dot4N d b1 == 0 && dot4N d b2 == 0 && dot4N d n == 1 &&
  dot4N c0 b0 == 1 && dot4N c0 b1 == 0 && dot4N c0 b2 == 0 && dot4N c0 n == 0 &&
  dot4N c1 b0 == 0 && dot4N c1 b1 == 1 && dot4N c1 b2 == 0 && dot4N c1 n == 0 &&
  dot4N c2 b0 == 0 && dot4N c2 b1 == 0 && dot4N c2 b2 == 1 && dot4N c2 n == 0 &&
  ([1, 3, 9, 27]).all (fun e =>
    let z := 27 * dot4N d e + dot4N c0 e + 3 * dot4N c1 e + 9 * dot4N c2 e
    let t := z / 27; let u := z % 27
    add4N (smul4N t n) (add4N (smul4N (u % 3) b0) (add4N (smul4N ((u / 3) % 3) b1) (smul4N ((u / 9) % 3) b2))) == e)

/-- Verify all 40 hyperplane coordinate charts and their exact dual bases (0.2s in pure kernel)! -/
theorem checkDirBases_ok : dirBasesList.all checkOneBasis = true := by decide +kernel

theorem dirBasis_lt (idx : Fin 40) :
    (dirBasis idx.val).1 < 81 ∧ (dirBasis idx.val).2.1 < 81 ∧
    (dirBasis idx.val).2.2.1 < 81 ∧ (dirBasis idx.val).2.2.2.1 < 81 ∧ (dirBasis idx.val).2.2.2.2 < 81 := by
  have hok := List.all_eq_true.mp checkDirBases_ok (dirBasis idx.val) (dirBasis_mem idx)
  unfold checkOneBasis at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd, hb0⟩, hb1⟩, hb2⟩, hn⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  exact ⟨hd, hb0, hb1, hb2, hn⟩

theorem dirs40_double_count :
    (List.range 81).all (fun v =>
      dirs40List.countP (fun d => dot4N d v == 0) == (if v == 0 then 40 else 13)) = true := by
  decide +kernel

theorem sliceEmb_linear (idx : Fin 40) (t1 t2 : Fin 3) (u1 u2 : Fin 27) :
    sliceEmb idx ⟨(3 - (t1.val + t2.val) % 3) % 3, Nat.mod_lt _ (by decide)⟩ (third3 u1 u2) =
      third4 (sliceEmb idx t1 u1) (sliceEmb idx t2 u2) := by
  apply decode4_ext; intro k; apply Fin.ext
  have hlin : ∀ t : Fin 3, ∀ u : Fin 27,
      (decode4 (sliceEmb idx t u) k).val =
      (t.val * (decode4 ⟨(dirBasis idx.val).2.2.2.2, (dirBasis_lt idx).2.2.2.2⟩ k).val +
       (u.val % 3) * (decode4 ⟨(dirBasis idx.val).2.1, (dirBasis_lt idx).2.1⟩ k).val +
       ((u.val / 3) % 3) * (decode4 ⟨(dirBasis idx.val).2.2.1, (dirBasis_lt idx).2.2.1⟩ k).val +
       ((u.val / 9) % 3) * (decode4 ⟨(dirBasis idx.val).2.2.2.1, (dirBasis_lt idx).2.2.2.1⟩ k).val) % 3 := by
    intro t u
    have hse : sliceEmb idx t u =
        add4 (smul4 t ⟨(dirBasis idx.val).2.2.2.2, (dirBasis_lt idx).2.2.2.2⟩)
          (add4 (smul4 ⟨u.val % 3, Nat.mod_lt _ (by decide)⟩ ⟨(dirBasis idx.val).2.1, (dirBasis_lt idx).2.1⟩)
            (add4 (smul4 ⟨(u.val / 3) % 3, Nat.mod_lt _ (by decide)⟩ ⟨(dirBasis idx.val).2.2.1, (dirBasis_lt idx).2.2.1⟩)
                  (smul4 ⟨(u.val / 9) % 3, Nat.mod_lt _ (by decide)⟩ ⟨(dirBasis idx.val).2.2.2.1, (dirBasis_lt idx).2.2.2.1⟩))) := rfl
    rw [hse]
    simp only [decode4_add4, decode4_smul4]
    omega
  rw [decode4_third4, hlin, hlin, hlin]
  have hu0 : (third3 u1 u2).val % 3 = (3 - (u1.val % 3 + u2.val % 3) % 3) % 3 := by
    simpa [decode3] using decode3_third3 u1 u2 ⟨0, by decide⟩
  have hu1 : ((third3 u1 u2).val / 3) % 3 = (3 - ((u1.val / 3) % 3 + (u2.val / 3) % 3) % 3) % 3 := by
    simpa [decode3] using decode3_third3 u1 u2 ⟨1, by decide⟩
  have hu2 : ((third3 u1 u2).val / 9) % 3 = (3 - ((u1.val / 9) % 3 + (u2.val / 9) % 3) % 3) % 3 := by
    simpa [decode3] using decode3_third3 u1 u2 ⟨2, by decide⟩
  rw [hu0, hu1, hu2]
  have hsc : ∀ c x y : Nat, (((3 - (x % 3 + y % 3) % 3) % 3) * c) % 3 = (3 - (x * c + y * c) % 3) % 3 := by
    intro c x y
    have h1 : (3 - (x % 3 + y % 3) % 3) % 3 = (2 * (x % 3) + 2 * (y % 3)) % 3 := by omega
    rw [h1, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have h2 : ((2 * (x % 3) + 2 * (y % 3)) * c) % 3 = (2 * (x * c + y * c)) % 3 := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
      have hx : ((x % 3) * c) % 3 = (x * c) % 3 := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have hy : ((y % 3) * c) % 3 = (y * c) % 3 := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      omega
    omega
  have ha4 : ∀ p q r s : Nat, (p + q + r + s) % 3 = (p % 3 + q % 3 + r % 3 + s % 3) % 3 := by omega
  have ht1m : t1.val % 3 = t1.val := Nat.mod_eq_of_lt t1.isLt
  have ht2m : t2.val % 3 = t2.val := Nat.mod_eq_of_lt t2.isLt
  rw [ha4]
  have h_t := hsc (decode4 ⟨(dirBasis idx.val).2.2.2.2, (dirBasis_lt idx).2.2.2.2⟩ k).val t1.val t2.val
  rw [ht1m, ht2m] at h_t
  rw [h_t, hsc _ u1.val u2.val, hsc _ (u1.val / 3) (u2.val / 3), hsc _ (u1.val / 9) (u2.val / 9)]
  have hmul_m : ∀ x c : Nat, ((x % 3) * c) % 3 = (x * c) % 3 := fun x c => by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have hdrop : ∀ t a b c dN d0 d1 d2 : Nat,
      (t * dN + (a % 3) * d0 + (b % 3) * d1 + (c % 3) * d2) % 3 =
      (t * dN + a * d0 + b * d1 + c * d2) % 3 := by
    intro t a b c dN d0 d1 d2
    rw [ha4, hmul_m, hmul_m, hmul_m, ← ha4]
  have h2m : ∀ x : Nat, (3 - x % 3) % 3 = (2 * x) % 3 := by omega
  have ha4m : ∀ a b c d : Nat, (a % 3 + b % 3 + c % 3 + d % 3) % 3 = (a + b + c + d) % 3 := by omega
  have h2p : ∀ x y : Nat, (2 * (x % 3 + y % 3)) % 3 = (2 * (x + y)) % 3 := by omega
  rw [hdrop, hdrop, h2m, h2m, h2m, h2m, h2m, ha4m, h2p]
  omega

theorem dot4N_add4N (d a b : Nat) : dot4N d (add4N a b) = (dot4N d a + dot4N d b) % 3 := by
  unfold dot4N add4N
  have hmul : ∀ c x y : Nat, (c * ((x + y) % 3)) % 3 = (c * x + c * y) % 3 := by
    intro c x y; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add]
  have hadd4 : ∀ p q r s : Nat, (p + q + r + s) % 3 = (p % 3 + q % 3 + r % 3 + s % 3) % 3 := by omega
  have hd := base3_digits4 ((a % 3 + b % 3) % 3) (((a / 3) % 3 + (b / 3) % 3) % 3)
    (((a / 9) % 3 + (b / 9) % 3) % 3) (((a / 27) % 3 + (b / 27) % 3) % 3)
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  rw [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2, hadd4, hmul, hmul, hmul, hmul]
  clear hd; omega

theorem dot4N_smul4N (d c a : Nat) : dot4N d (smul4N c a) = (c * dot4N d a) % 3 := by
  unfold dot4N smul4N
  have hmul : ∀ p q r : Nat, (p * ((q * r) % 3)) % 3 = (q * (p * r)) % 3 := by
    intro p q r; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]; congr 1; ac_rfl
  have hadd4 : ∀ p q r s : Nat, (p + q + r + s) % 3 = (p % 3 + q % 3 + r % 3 + s % 3) % 3 := by omega
  have hd := base3_digits4 ((c * (a % 3)) % 3) ((c * ((a / 3) % 3)) % 3)
    ((c * ((a / 9) % 3)) % 3) ((c * ((a / 27) % 3)) % 3)
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  rw [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2, hadd4, hmul, hmul, hmul, hmul]
  conv => rhs; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  clear hd; omega

theorem sliceEmb_dot (idx : Fin 40) (t : Fin 3) (u : Fin 27) :
    dot4N (dirBasis idx.val).1 (sliceEmb idx t u).val = t.val := by
  have hok := List.all_eq_true.mp checkDirBases_ok (dirBasis idx.val) (dirBasis_mem idx)
  unfold checkOneBasis at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hb0⟩, hb1⟩, hb2⟩, hn⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  change dot4N (dirBasis idx.val).1 (sliceEmbN idx.val t.val u.val) = t.val
  unfold sliceEmbN
  simp only [dot4N_add4N, dot4N_smul4N, hb0, hb1, hb2, hn]
  have := t.isLt; omega

theorem sliceInv_sliceEmb (idx : Fin 40) (x : Fin 81) :
    sliceInv idx (sliceEmb idx ⟨x.val / 27, by have := x.isLt; omega⟩ ⟨x.val % 27, Nat.mod_lt _ (by decide)⟩) = x := by
  have hok := List.all_eq_true.mp checkDirBases_ok (dirBasis idx.val) (dirBasis_mem idx)
  unfold checkOneBasis at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hd0⟩, hd1⟩, hd2⟩, hdn⟩, hc00⟩, hc01⟩, hc02⟩, hc0n⟩,
    hc10⟩, hc11⟩, hc12⟩, hc1n⟩, hc20⟩, hc21⟩, hc22⟩, hc2n⟩, _⟩
  apply Fin.ext
  change sliceInvN idx.val (sliceEmbN idx.val (x.val / 27) (x.val % 27)) = x.val
  unfold sliceInvN sliceEmbN
  simp only [dot4N_add4N, dot4N_smul4N, hd0, hd1, hd2, hdn,
    hc00, hc01, hc02, hc0n, hc10, hc11, hc12, hc1n, hc20, hc21, hc22, hc2n]
  have := x.isLt; omega

theorem sliceEmb_sliceInv (idx : Fin 40) (y : Fin 81) :
    sliceEmb idx ⟨(sliceInv idx y).val / 27, by have := (sliceInv idx y).isLt; omega⟩
                 ⟨(sliceInv idx y).val % 27, Nat.mod_lt _ (by decide)⟩ = y := by
  have hok := List.all_eq_true.mp checkDirBases_ok (dirBasis idx.val) (dirBasis_mem idx)
  unfold checkOneBasis at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  have hbasis := hok.2
  have he : ∀ e ∈ ([1, 3, 9, 27] : List Nat),
      sliceEmbN idx.val (sliceInvN idx.val e / 27) (sliceInvN idx.val e % 27) = e := fun e hm =>
    beq_iff_eq.mp (List.all_eq_true.mp hbasis e hm)
  have he1 := he 1 (by decide)
  have he3 := he 3 (by decide)
  have he9 := he 9 (by decide)
  have he27 := he 27 (by decide)
  -- Linearity of `L y := sliceEmbN idx (sliceInvN idx y / 27) (sliceInvN idx y % 27)` mod 3 coordinatewise!
  have hL_coord : ∀ z : Fin 81, ∀ k : Fin 4,
      (decode4 (sliceEmb idx ⟨(sliceInv idx z).val / 27, by have := (sliceInv idx z).isLt; omega⟩
                             ⟨(sliceInv idx z).val % 27, Nat.mod_lt _ (by decide)⟩) k).val =
      (dot4N (dirBasis idx.val).1 z.val * (decode4 ⟨(dirBasis idx.val).2.2.2.2, (dirBasis_lt idx).2.2.2.2⟩ k).val +
       dot4N (dualBasis (dirBasis idx.val).2.2.2.2).1 z.val * (decode4 ⟨(dirBasis idx.val).2.1, (dirBasis_lt idx).2.1⟩ k).val +
       dot4N (dualBasis (dirBasis idx.val).2.2.2.2).2.1 z.val * (decode4 ⟨(dirBasis idx.val).2.2.1, (dirBasis_lt idx).2.2.1⟩ k).val +
       dot4N (dualBasis (dirBasis idx.val).2.2.2.2).2.2 z.val * (decode4 ⟨(dirBasis idx.val).2.2.2.1, (dirBasis_lt idx).2.2.2.1⟩ k).val) % 3 := by
    intro z k
    have hd : dot4N (dirBasis idx.val).1 z.val < 3 := by unfold dot4N; omega
    have h0 : dot4N (dualBasis (dirBasis idx.val).2.2.2.2).1 z.val < 3 := by unfold dot4N; omega
    have h1 : dot4N (dualBasis (dirBasis idx.val).2.2.2.2).2.1 z.val < 3 := by unfold dot4N; omega
    have h2 : dot4N (dualBasis (dirBasis idx.val).2.2.2.2).2.2 z.val < 3 := by unfold dot4N; omega
    have hs1 : (sliceInv idx z).val / 27 = dot4N (dirBasis idx.val).1 z.val := by
      change sliceInvN idx.val z.val / 27 = _; unfold sliceInvN; omega
    have hs2 : ((sliceInv idx z).val % 27) % 3 = dot4N (dualBasis (dirBasis idx.val).2.2.2.2).1 z.val := by
      change (sliceInvN idx.val z.val % 27) % 3 = _; unfold sliceInvN; omega
    have hs3 : (((sliceInv idx z).val % 27) / 3) % 3 = dot4N (dualBasis (dirBasis idx.val).2.2.2.2).2.1 z.val := by
      change ((sliceInvN idx.val z.val % 27) / 3) % 3 = _; unfold sliceInvN; omega
    have hs4 : (((sliceInv idx z).val % 27) / 9) % 3 = dot4N (dualBasis (dirBasis idx.val).2.2.2.2).2.2 z.val := by
      change ((sliceInvN idx.val z.val % 27) / 9) % 3 = _; unfold sliceInvN; omega
    have hse : sliceEmb idx ⟨(sliceInv idx z).val / 27, by have := (sliceInv idx z).isLt; omega⟩
                            ⟨(sliceInv idx z).val % 27, Nat.mod_lt _ (by decide)⟩ =
        add4 (smul4 ⟨(sliceInv idx z).val / 27, by have := (sliceInv idx z).isLt; omega⟩ ⟨(dirBasis idx.val).2.2.2.2, (dirBasis_lt idx).2.2.2.2⟩)
          (add4 (smul4 ⟨((sliceInv idx z).val % 27) % 3, Nat.mod_lt _ (by decide)⟩ ⟨(dirBasis idx.val).2.1, (dirBasis_lt idx).2.1⟩)
            (add4 (smul4 ⟨(((sliceInv idx z).val % 27) / 3) % 3, Nat.mod_lt _ (by decide)⟩ ⟨(dirBasis idx.val).2.2.1, (dirBasis_lt idx).2.2.1⟩)
                  (smul4 ⟨(((sliceInv idx z).val % 27) / 9) % 3, Nat.mod_lt _ (by decide)⟩ ⟨(dirBasis idx.val).2.2.2.1, (dirBasis_lt idx).2.2.2.1⟩))) := rfl
    rw [hse]; simp only [decode4_add4, decode4_smul4, hs1, hs2, hs3, hs4]; omega
  -- Check `y = add4 (smul4 y0 1) (add4 (smul4 y1 3) (add4 (smul4 y2 9) (smul4 y3 27)))`!
  apply decode4_ext; intro k; apply Fin.ext
  rw [hL_coord y k]
  have hy_dec : ∀ z : Fin 81, z.val = add4N (smul4N (z.val % 3) 1) (add4N (smul4N ((z.val / 3) % 3) 3)
      (add4N (smul4N ((z.val / 9) % 3) 9) (smul4N ((z.val / 27) % 3) 27))) := by decide +kernel
  have hy_decomp := hy_dec y
  have hdot_y : ∀ r : Nat, dot4N r y.val =
      ((y.val % 3) * dot4N r 1 + ((y.val / 3) % 3) * dot4N r 3 +
       ((y.val / 9) % 3) * dot4N r 9 + ((y.val / 27) % 3) * dot4N r 27) % 3 := by
    intro r
    conv => lhs; rw [hy_decomp]
    simp only [dot4N_add4N, dot4N_smul4N]; omega
  rw [hdot_y, hdot_y, hdot_y, hdot_y]
  -- Extract basis values at `1, 3, 9, 27` from `he1, he3, he9, he27`!
  have hb_k : ∀ e : Fin 81, sliceEmbN idx.val (sliceInvN idx.val e.val / 27) (sliceInvN idx.val e.val % 27) = e.val →
      (dot4N (dirBasis idx.val).1 e.val * (decode4 ⟨(dirBasis idx.val).2.2.2.2, (dirBasis_lt idx).2.2.2.2⟩ k).val +
       dot4N (dualBasis (dirBasis idx.val).2.2.2.2).1 e.val * (decode4 ⟨(dirBasis idx.val).2.1, (dirBasis_lt idx).2.1⟩ k).val +
       dot4N (dualBasis (dirBasis idx.val).2.2.2.2).2.1 e.val * (decode4 ⟨(dirBasis idx.val).2.2.1, (dirBasis_lt idx).2.2.1⟩ k).val +
       dot4N (dualBasis (dirBasis idx.val).2.2.2.2).2.2 e.val * (decode4 ⟨(dirBasis idx.val).2.2.2.1, (dirBasis_lt idx).2.2.2.1⟩ k).val) % 3 =
      (decode4 e k).val := by
    intro e heq
    rw [← hL_coord e k]
    exact congrArg (fun z => (decode4 z k).val) (Fin.ext heq)
  have hk1 := hb_k ⟨1, by decide⟩ he1
  have hk3 := hb_k ⟨3, by decide⟩ he3
  have hk9 := hb_k ⟨9, by decide⟩ he9
  have hk27 := hb_k ⟨27, by decide⟩ he27
  have hpoly4 : ∀ y0 y1 y2 y3
      d1 d3 d9 d27 a1 a3 a9 a27 b1 b3 b9 b27 c1 c3 c9 c27 vN v0 v1 v2 : Nat,
      (((y0 * d1 + y1 * d3 + y2 * d9 + y3 * d27) % 3) * vN +
       ((y0 * a1 + y1 * a3 + y2 * a9 + y3 * a27) % 3) * v0 +
       ((y0 * b1 + y1 * b3 + y2 * b9 + y3 * b27) % 3) * v1 +
       ((y0 * c1 + y1 * c3 + y2 * c9 + y3 * c27) % 3) * v2) % 3 =
      (y0 * ((d1 * vN + a1 * v0 + b1 * v1 + c1 * v2) % 3) +
       y1 * ((d3 * vN + a3 * v0 + b3 * v1 + c3 * v2) % 3) +
       y2 * ((d9 * vN + a9 * v0 + b9 * v1 + c9 * v2) % 3) +
       y3 * ((d27 * vN + a27 * v0 + b27 * v1 + c27 * v2) % 3)) % 3 := by
    intro y0 y1 y2 y3 d1 d3 d9 d27 a1 a3 a9 a27 b1 b3 b9 b27 c1 c3 c9 c27 vN v0 v1 v2
    have hml : ∀ p q : Nat, (p % 3 * q) % 3 = (p * q) % 3 := fun p q => by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hmr : ∀ p q : Nat, (p * (q % 3)) % 3 = (p * q) % 3 := fun p q => by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have ha4 : ∀ p q r s : Nat, (p + q + r + s) % 3 = (p % 3 + q % 3 + r % 3 + s % 3) % 3 := by omega
    rw [ha4, hml, hml, hml, hml, ← ha4]; symm; rw [ha4, hmr, hmr, hmr, hmr, ← ha4]; congr 1
    have h1 : ∀ a b c d v : Nat, (a + b + c + d) * v = a * v + b * v + c * v + d * v := fun a b c d v => by
      rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
    have h2 : ∀ u a b c d : Nat, u * (a + b + c + d) = u * a + u * b + u * c + u * d := fun u a b c d => by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
    rw [h1, h1, h1, h1, h2, h2, h2, h2]
    simp only [Nat.mul_assoc]; omega
  rw [hpoly4, hk1, hk3, hk9, hk27]
  rcases k with ⟨kv, hkv⟩
  have hc : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl <;> simp [decode4]

theorem sliceEmb_inj (idx : Fin 40) :
    ∀ x y : Fin 81,
      sliceEmb idx ⟨x.val / 27, by have := x.isLt; omega⟩ ⟨x.val % 27, Nat.mod_lt _ (by decide)⟩ =
      sliceEmb idx ⟨y.val / 27, by have := y.isLt; omega⟩ ⟨y.val % 27, Nat.mod_lt _ (by decide)⟩ → x = y := by
  intro x y hxy
  have := congrArg (sliceInv idx) hxy
  rwa [sliceInv_sliceEmb, sliceInv_sliceEmb] at this

theorem slice_card_sum (K : Fin 81 → Bool) (idx : Fin 40) :
    cardFin (fun u : Fin 27 => K (sliceEmb idx 0 u)) +
    cardFin (fun u : Fin 27 => K (sliceEmb idx 1 u)) +
    cardFin (fun u : Fin 27 => K (sliceEmb idx 2 u)) = cardFin K := by
  let f (x : Fin 81) : Fin 81 :=
    sliceEmb idx ⟨x.val / 27, by have := x.isLt; omega⟩ ⟨x.val % 27, Nat.mod_lt _ (by decide)⟩
  rw [← countP_bij f (sliceInv idx) (sliceEmb_sliceInv idx) (sliceInv_sliceEmb idx) K]
  -- Split `List.finRange 81` into 3 blocks of 27!
  have hsplit : List.finRange 81 =
      (List.finRange 27).map (fun u => (⟨u.val, by omega⟩ : Fin 81)) ++
      (List.finRange 27).map (fun u => (⟨27 + u.val, by omega⟩ : Fin 81)) ++
      (List.finRange 27).map (fun u => (⟨54 + u.val, by omega⟩ : Fin 81)) := by decide
  unfold cardFin
  rw [hsplit, List.countP_append, List.countP_append, List.countP_map, List.countP_map, List.countP_map]
  have h0 : (List.finRange 27).countP ((fun x => K (f x)) ∘ fun u : Fin 27 => (⟨u.val, by omega⟩ : Fin 81)) =
      (List.finRange 27).countP (fun u => K (sliceEmb idx 0 u)) := by
    apply List.countP_congr; intro u _
    have hd : u.val / 27 = 0 := Nat.div_eq_of_lt u.isLt
    have hm : u.val % 27 = u.val := Nat.mod_eq_of_lt u.isLt
    simp only [Function.comp, f, hd, hm]; rfl
  have h1 : (List.finRange 27).countP ((fun x => K (f x)) ∘ fun u : Fin 27 => (⟨27 + u.val, by omega⟩ : Fin 81)) =
      (List.finRange 27).countP (fun u => K (sliceEmb idx 1 u)) := by
    apply List.countP_congr; intro u _
    have hd : (27 + u.val) / 27 = 1 := by have := u.isLt; omega
    have hm : (27 + u.val) % 27 = u.val := by have := u.isLt; omega
    simp only [Function.comp, f, hd, hm]; rfl
  have h2 : (List.finRange 27).countP ((fun x => K (f x)) ∘ fun u : Fin 27 => (⟨54 + u.val, by omega⟩ : Fin 81)) =
      (List.finRange 27).countP (fun u => K (sliceEmb idx 2 u)) := by
    apply List.countP_congr; intro u _
    have hd : (54 + u.val) / 27 = 2 := by have := u.isLt; omega
    have hm : (54 + u.val) % 27 = u.val := by have := u.isLt; omega
    simp only [Function.comp, f, hd, hm]; rfl
  rw [h0, h1, h2]

theorem slice_card_eq_dot (K : Fin 81 → Bool) (idx : Fin 40) (t : Fin 3) :
    cardFin (fun u : Fin 27 => K (sliceEmb idx t u)) =
    cardFin (fun x : Fin 81 => K x && (dot4N (dirBasis idx.val).1 x.val == t.val)) := by
  let f (x : Fin 81) : Fin 81 :=
    sliceEmb idx ⟨x.val / 27, by have := x.isLt; omega⟩ ⟨x.val % 27, Nat.mod_lt _ (by decide)⟩
  rw [← countP_bij f (sliceInv idx) (sliceEmb_sliceInv idx) (sliceInv_sliceEmb idx)
        (fun x => K x && (dot4N (dirBasis idx.val).1 x.val == t.val))]
  have hsplit : List.finRange 81 =
      (List.finRange 27).map (fun u => (⟨u.val, by omega⟩ : Fin 81)) ++
      (List.finRange 27).map (fun u => (⟨27 + u.val, by omega⟩ : Fin 81)) ++
      (List.finRange 27).map (fun u => (⟨54 + u.val, by omega⟩ : Fin 81)) := by decide
  unfold cardFin
  rw [hsplit, List.countP_append, List.countP_append, List.countP_map, List.countP_map, List.countP_map]
  have h0 : (List.finRange 27).countP (fun u => K (f ⟨u.val, by omega⟩) && (dot4N (dirBasis idx.val).1 (f ⟨u.val, by omega⟩).val == t.val)) =
      if t.val = 0 then (List.finRange 27).countP (fun u => K (sliceEmb idx 0 u)) else 0 := by
    have hdot : ∀ u : Fin 27, dot4N (dirBasis idx.val).1 (f ⟨u.val, by omega⟩).val = 0 := fun u => by
      have hd : u.val / 27 = 0 := Nat.div_eq_of_lt u.isLt
      have hm : u.val % 27 = u.val := Nat.mod_eq_of_lt u.isLt
      simpa [f, hd, hm] using sliceEmb_dot idx 0 u
    by_cases ht : t.val = 0
    · simp only [ht, ↓reduceIte]
      apply List.countP_congr; intro u _
      have hd : u.val / 27 = 0 := Nat.div_eq_of_lt u.isLt
      have hm : u.val % 27 = u.val := Nat.mod_eq_of_lt u.isLt
      rw [hdot u]; simp only [beq_self_eq_true, Bool.and_true, f, hd, hm]; rfl
    · simp only [ht, ↓reduceIte]
      have hz : (List.finRange 27).countP (fun _ => false) = 0 := by decide
      rw [← hz]; apply List.countP_congr; intro u _
      have hne : (0 == t.val) = false := beq_false_of_ne (fun h => ht h.symm)
      rw [hdot u]; simp only [hne, Bool.and_false]
  have h1 : (List.finRange 27).countP (fun u => K (f ⟨27 + u.val, by omega⟩) && (dot4N (dirBasis idx.val).1 (f ⟨27 + u.val, by omega⟩).val == t.val)) =
      if t.val = 1 then (List.finRange 27).countP (fun u => K (sliceEmb idx 1 u)) else 0 := by
    have hdot : ∀ u : Fin 27, dot4N (dirBasis idx.val).1 (f ⟨27 + u.val, by omega⟩).val = 1 := fun u => by
      have hd : (27 + u.val) / 27 = 1 := by have := u.isLt; omega
      have hm : (27 + u.val) % 27 = u.val := by have := u.isLt; omega
      simpa [f, hd, hm] using sliceEmb_dot idx 1 u
    by_cases ht : t.val = 1
    · simp only [ht, ↓reduceIte]
      apply List.countP_congr; intro u _
      have hd : (27 + u.val) / 27 = 1 := by have := u.isLt; omega
      have hm : (27 + u.val) % 27 = u.val := by have := u.isLt; omega
      rw [hdot u]; simp only [beq_self_eq_true, Bool.and_true, f, hd, hm]; rfl
    · simp only [ht, ↓reduceIte]
      have hz : (List.finRange 27).countP (fun _ => false) = 0 := by decide
      rw [← hz]; apply List.countP_congr; intro u _
      have hne : (1 == t.val) = false := beq_false_of_ne (fun h => ht h.symm)
      rw [hdot u]; simp only [hne, Bool.and_false]
  have h2 : (List.finRange 27).countP (fun u => K (f ⟨54 + u.val, by omega⟩) && (dot4N (dirBasis idx.val).1 (f ⟨54 + u.val, by omega⟩).val == t.val)) =
      if t.val = 2 then (List.finRange 27).countP (fun u => K (sliceEmb idx 2 u)) else 0 := by
    have hdot : ∀ u : Fin 27, dot4N (dirBasis idx.val).1 (f ⟨54 + u.val, by omega⟩).val = 2 := fun u => by
      have hd : (54 + u.val) / 27 = 2 := by have := u.isLt; omega
      have hm : (54 + u.val) % 27 = u.val := by have := u.isLt; omega
      simpa [f, hd, hm] using sliceEmb_dot idx 2 u
    by_cases ht : t.val = 2
    · simp only [ht, ↓reduceIte]
      apply List.countP_congr; intro u _
      have hd : (54 + u.val) / 27 = 2 := by have := u.isLt; omega
      have hm : (54 + u.val) % 27 = u.val := by have := u.isLt; omega
      rw [hdot u]; simp only [beq_self_eq_true, Bool.and_true, f, hd, hm]; rfl
    · simp only [ht, ↓reduceIte]
      have hz : (List.finRange 27).countP (fun _ => false) = 0 := by decide
      rw [← hz]; apply List.countP_congr; intro u _
      have hne : (2 == t.val) = false := beq_false_of_ne (fun h => ht h.symm)
      rw [hdot u]; simp only [hne, Bool.and_false]
  change _ = (List.finRange 27).countP (fun u => K (f ⟨u.val, by omega⟩) && (dot4N (dirBasis idx.val).1 (f ⟨u.val, by omega⟩).val == t.val)) +
      (List.finRange 27).countP (fun u => K (f ⟨27 + u.val, by omega⟩) && (dot4N (dirBasis idx.val).1 (f ⟨27 + u.val, by omega⟩).val == t.val)) +
      (List.finRange 27).countP (fun u => K (f ⟨54 + u.val, by omega⟩) && (dot4N (dirBasis idx.val).1 (f ⟨54 + u.val, by omega⟩).val == t.val))
  rw [h0, h1, h2]
  rcases t with ⟨tv, htv⟩
  have hc : tv = 0 ∨ tv = 1 ∨ tv = 2 := by omega
  rcases hc with rfl | rfl | rfl <;> simp

/-! ## Section 4: Hyperplane Variance Pigeonhole & End-to-End Pellegrino Theorem -/

theorem sumFin_add {n : Nat} (f g : Fin n → Nat) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  unfold sumFin
  generalize List.finRange n = l
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift xs _ (f x + g x), foldl_add_shift xs _ (f x), foldl_add_shift xs _ (g x), ih]
    omega

theorem sumFin_const_mul {n : Nat} (c : Nat) (f : Fin n → Nat) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  unfold sumFin
  generalize List.finRange n = l
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift xs _ (c * f x), foldl_add_shift xs _ (f x), ih, Nat.mul_add]

theorem sumFin_swap {m n : Nat} (f : Fin m → Fin n → Nat) :
    sumFin (fun i => sumFin (fun j => f i j)) = sumFin (fun j => sumFin (fun i => f i j)) := by
  unfold sumFin
  generalize List.finRange m = lm
  induction lm with
  | nil =>
    simp only [List.foldl_nil]
    have hz : ∀ ln : List (Fin n), ln.foldl (fun acc _ => acc + 0) 0 = 0 := by
      intro ln; induction ln with | nil => rfl | cons _ xs ih => simpa using ih
    exact (hz (List.finRange n)).symm
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift xs _ (List.foldl (fun acc j => acc + f x j) 0 (List.finRange n)), ih]
    have hstep : ∀ ln : List (Fin n),
        ln.foldl (fun acc j => acc + (f x j + xs.foldl (fun acc2 i => acc2 + f i j) 0)) 0 =
        ln.foldl (fun acc j => acc + f x j) 0 +
        ln.foldl (fun acc j => acc + xs.foldl (fun acc2 i => acc2 + f i j) 0) 0 := by
      intro ln; induction ln with
      | nil => rfl
      | cons y ys ihy =>
        simp only [List.foldl_cons, Nat.zero_add]
        rw [foldl_add_shift ys _ (f x y + _), foldl_add_shift ys _ (f x y),
            foldl_add_shift ys _ (xs.foldl _ 0), ihy]; omega
    have heq : (List.finRange n).foldl (fun acc j => acc + xs.foldl (fun acc2 i => acc2 + f i j) (f x j)) 0 =
        (List.finRange n).foldl (fun acc j => acc + (f x j + xs.foldl (fun acc2 i => acc2 + f i j) 0)) 0 := by
      congr 1; funext acc j; congr 1; exact foldl_add_shift xs (fun i => f i j) (f x j)
    rw [heq, hstep]

theorem sumFin_exists_gt {n : Nat} (f : Fin n → Nat) (c : Nat) (h : n * c < sumFin f) :
    ∃ i : Fin n, c < f i := by
  have haux : ∀ l : List (Fin n), l.length * c < l.foldl (fun acc i => acc + f i) 0 → ∃ i ∈ l, c < f i := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      intro hlt
      simp only [List.length_cons, List.foldl_cons, Nat.zero_add] at hlt
      rw [foldl_add_shift xs f (f x)] at hlt
      by_cases hx : c < f x
      · exact ⟨x, List.mem_cons_self, hx⟩
      · have hxs : xs.length * c < xs.foldl (fun acc i => acc + f i) 0 := by
          have : (xs.length + 1) * c = xs.length * c + c := by rw [Nat.add_mul, Nat.one_mul]
          omega
        obtain ⟨y, hy, hcy⟩ := ih hxs
        exact ⟨y, List.mem_cons_of_mem _ hy, hcy⟩
  have hlen : (List.finRange n).length = n := List.length_finRange
  obtain ⟨i, _, hi⟩ := haux (List.finRange n) (by simpa [sumFin, hlen] using h)
  exact ⟨i, hi⟩

theorem hyperplane_double_count_sum (K : Fin 81 → Bool) (hcard : cardFin K = 21) :
    sumFin (fun idx : Fin 40 =>
      let n0 := cardFin (fun u : Fin 27 => K (sliceEmb idx 0 u))
      let n1 := cardFin (fun u : Fin 27 => K (sliceEmb idx 1 u))
      let n2 := cardFin (fun u : Fin 27 => K (sliceEmb idx 2 u))
      n0 * n0 + n1 * n1 + n2 * n2) = 6300 := by
  -- Express `n0^2 + n1^2 + n2^2` as `sum_{x, y in Fin 81} b2n(K x && K y && (dot d x == dot d y))`
  have hdot_diff : ∀ d x y : Fin 81,
      (dot4N d.val x.val == dot4N d.val y.val) = (dot4N d.val (sub4 x y).val == 0) := by
    intro d x y
    have hsub : dot4N d.val (sub4 x y).val = (dot4N d.val x.val + 2 * dot4N d.val y.val) % 3 := by
      have hsub_eq : (sub4 x y).val = add4N x.val (neg4N y.val) := rfl
      rw [hsub_eq, dot4N_add4N]
      have hneg_eq : neg4N y.val = smul4N 2 y.val := by
        have hdec : ∀ z : Fin 81, neg4N z.val = smul4N 2 z.val := by decide +kernel
        exact hdec y
      rw [hneg_eq, dot4N_smul4N]; omega
    rw [hsub]
    have hx : dot4N d.val x.val < 3 := by unfold dot4N; omega
    have hy : dot4N d.val y.val < 3 := by unfold dot4N; omega
    by_cases hxy : dot4N d.val x.val = dot4N d.val y.val
    · have h0 : (dot4N d.val x.val + 2 * dot4N d.val y.val) % 3 = 0 := by omega
      rw [h0]; simp only [hxy, beq_self_eq_true]
    · have h0 : (dot4N d.val x.val + 2 * dot4N d.val y.val) % 3 ≠ 0 := by omega
      simp only [beq_false_of_ne hxy, beq_false_of_ne h0]
  have hsq_eq : ∀ idx : Fin 40,
      let n0 := cardFin (fun u : Fin 27 => K (sliceEmb idx 0 u))
      let n1 := cardFin (fun u : Fin 27 => K (sliceEmb idx 1 u))
      let n2 := cardFin (fun u : Fin 27 => K (sliceEmb idx 2 u))
      n0 * n0 + n1 * n1 + n2 * n2 =
      sumFin (fun x : Fin 81 => sumFin (fun y : Fin 81 =>
        b2n (K x && K y && (dot4N (dirBasis idx.val).1 (sub4 x y).val == 0)))) := by
    intro idx
    dsimp only
    rw [slice_card_eq_dot K idx 0, slice_card_eq_dot K idx 1, slice_card_eq_dot K idx 2]
    have hcard_sq : ∀ P : Fin 81 → Bool,
        cardFin P * cardFin P = sumFin (fun x : Fin 81 => sumFin (fun y : Fin 81 => b2n (P x && P y))) := by
      intro P
      have hP : cardFin P = sumFin (fun x => b2n (P x)) := by unfold cardFin sumFin; exact countP_eq_sum _ _
      rw [hP]
      have hinner : ∀ x : Fin 81, sumFin (fun y : Fin 81 => b2n (P x && P y)) = b2n (P x) * sumFin (fun y => b2n (P y)) := by
        intro x; cases hPx : P x
        · simp only [Bool.false_and, b2n, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul]
          unfold sumFin; generalize List.finRange 81 = l; induction l with | nil => rfl | cons _ xs ih => simpa using ih
        · simp only [Bool.true_and, b2n, ↓reduceIte, Nat.one_mul]
      simp only [hinner]
      have hrm : ∀ (c : Nat) (f : Fin 81 → Nat), sumFin (fun x => f x * c) = sumFin f * c := by
        intro c f; simp only [Nat.mul_comm _ c, sumFin_const_mul]
      exact (hrm _ _).symm
    rw [hcard_sq, hcard_sq, hcard_sq, ← sumFin_add, ← sumFin_add]
    have hd_lt : (dirBasis idx.val).1 < 81 := (dirBasis_lt idx).1
    congr 1; funext x
    rw [← sumFin_add, ← sumFin_add]
    congr 1; funext y
    rw [← hdot_diff ⟨(dirBasis idx.val).1, hd_lt⟩ x y]
    have hdx : dot4N (dirBasis idx.val).1 x.val < 3 := by unfold dot4N; omega
    have hdy : dot4N (dirBasis idx.val).1 y.val < 3 := by unfold dot4N; omega
    cases K x <;> cases K y <;> simp [b2n]
    rcases (show dot4N (dirBasis idx.val).1 x.val = 0 ∨ dot4N (dirBasis idx.val).1 x.val = 1 ∨ dot4N (dirBasis idx.val).1 x.val = 2 by omega) with hx | hx | hx <;>
    rcases (show dot4N (dirBasis idx.val).1 y.val = 0 ∨ dot4N (dirBasis idx.val).1 y.val = 1 ∨ dot4N (dirBasis idx.val).1 y.val = 2 by omega) with hy | hy | hy <;>
    simp [hx, hy]
  have h1 : sumFin (fun idx : Fin 40 =>
      let n0 := cardFin (fun u : Fin 27 => K (sliceEmb idx 0 u))
      let n1 := cardFin (fun u : Fin 27 => K (sliceEmb idx 1 u))
      let n2 := cardFin (fun u : Fin 27 => K (sliceEmb idx 2 u))
      n0 * n0 + n1 * n1 + n2 * n2) =
      sumFin (fun idx : Fin 40 => sumFin (fun x : Fin 81 => sumFin (fun y : Fin 81 =>
        b2n (K x && K y && (dot4N (dirBasis idx.val).1 (sub4 x y).val == 0))))) := by
    congr 1; funext idx; exact hsq_eq idx
  rw [h1, sumFin_swap]
  have h2 : ∀ x : Fin 81,
      sumFin (fun idx : Fin 40 => sumFin (fun y : Fin 81 =>
        b2n (K x && K y && (dot4N (dirBasis idx.val).1 (sub4 x y).val == 0)))) =
      sumFin (fun y : Fin 81 => sumFin (fun idx : Fin 40 =>
        b2n (K x && K y && (dot4N (dirBasis idx.val).1 (sub4 x y).val == 0)))) :=
    fun x => sumFin_swap _
  simp only [h2]
  have hinner40 : ∀ x y : Fin 81,
      sumFin (fun idx : Fin 40 => b2n (K x && K y && (dot4N (dirBasis idx.val).1 (sub4 x y).val == 0))) =
      b2n (K x) * (b2n (K y) * (if x == y then 40 else 13)) := by
    intro x y
    cases hKx : K x <;> cases hKy : K y
    · simp only [Bool.false_and, b2n, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul]
      unfold sumFin; generalize List.finRange 40 = l; induction l with | nil => rfl | cons _ xs ih => simpa using ih
    · simp only [Bool.false_and, b2n, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul]
      unfold sumFin; generalize List.finRange 40 = l; induction l with | nil => rfl | cons _ xs ih => simpa using ih
    · simp only [Bool.true_and, Bool.false_and, b2n, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.mul_zero]
      unfold sumFin; generalize List.finRange 40 = l; induction l with | nil => rfl | cons _ xs ih => simpa using ih
    · have hb1 : b2n true = 1 := rfl
      simp only [Bool.true_and, hb1, Nat.one_mul]
      have hcnt : sumFin (fun idx : Fin 40 => b2n (dot4N (dirBasis idx.val).1 (sub4 x y).val == 0)) =
          dirs40List.countP (fun d => dot4N d (sub4 x y).val == 0) := by
        unfold sumFin
        rw [← countP_eq_sum]
        rw [← dirBasesList_map_fst, List.countP_map]
        have hmap : dirBasesList = (List.finRange 40).map (fun i => dirBasis i.val) := by decide +kernel
        conv => rhs; rw [hmap, List.countP_map]
        rfl
      rw [hcnt]
      have hdc := List.all_eq_true.mp dirs40_double_count (sub4 x y).val (List.mem_range.mpr (sub4 x y).isLt)
      have heq := beq_iff_eq.mp hdc
      rw [heq]
      have hsub0 : ((sub4 x y).val == 0) = (x == y) := by
        by_cases hxy : x = y
        · subst hxy
          have : sub4 x x = 0 := by
            apply decode4_ext; intro k; apply Fin.ext
            simp only [decode4_sub4]
            have h0 : ∀ j : Fin 4, (decode4 0 j).val = 0 := by decide
            rw [h0 k]; have := (decode4 x k).isLt; omega
          simp [this]
        · have hne0 : (sub4 x y).val ≠ 0 := by
            intro h0; apply hxy; apply decode4_ext; intro k; apply Fin.ext
            have hsub0' : sub4 x y = 0 := Fin.ext h0
            have hk := congrArg (fun z => (decode4 z k).val) hsub0'
            simp only [decode4_sub4] at hk
            have hz : ∀ j : Fin 4, (decode4 0 j).val = 0 := by decide
            rw [hz k] at hk; have := (decode4 x k).isLt; have := (decode4 y k).isLt; omega
          simp [beq_false_of_ne hxy, beq_false_of_ne hne0]
      rw [hsub0]
  simp only [hinner40]
  -- Evaluate `sum_x b2n(K x) * (sum_y b2n(K y) * (if x == y then 40 else 13))` = `40*|K| + 13*|K|*(|K|-1)` = `6300`!
  have hsum_y : ∀ x : Fin 81, K x = true →
      sumFin (fun y : Fin 81 => b2n (K y) * (if x == y then 40 else 13)) = 27 + 13 * cardFin K := by
    intro x hKx
    have hsplit_y : ∀ y : Fin 81, b2n (K y) * (if x == y then 40 else 13) =
        b2n (K y) * 13 + (if y == x then 27 * b2n (K y) else 0) := by
      intro y; by_cases hxy : x = y
      · subst hxy; simp [hKx, b2n]
      · have h1 : (x == y) = false := beq_false_of_ne hxy
        have h2 : (y == x) = false := beq_false_of_ne (fun h => hxy h.symm)
        simp [h1, h2]
    simp only [hsplit_y, sumFin_add]
    have h13 : sumFin (fun y : Fin 81 => b2n (K y) * 13) = 13 * cardFin K := by
      have : sumFin (fun y : Fin 81 => b2n (K y) * 13) = 13 * sumFin (fun y => b2n (K y)) := by
        simp only [Nat.mul_comm _ 13, sumFin_const_mul]
      rw [this]; unfold cardFin sumFin; rw [countP_eq_sum]
    have h27 : sumFin (fun y : Fin 81 => if y == x then 27 * b2n (K y) else 0) = 27 := by
      have haux : ∀ l : List (Fin 81), l.Nodup → x ∈ l →
          l.foldl (fun acc y => acc + if y == x then 27 * b2n (K y) else 0) 0 = 27 := by
        intro l; induction l with
        | nil => intro _ h; exact False.elim (List.not_mem_nil h)
        | cons z zs ih =>
          intro hnd hmem; rw [List.nodup_cons] at hnd
          simp only [List.foldl_cons, Nat.zero_add]
          rw [foldl_add_shift zs]
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · have hrest : zs.foldl (fun acc y => acc + if y == x then 27 * b2n (K y) else 0) 0 = 0 := by
              have h0 : ∀ ys : List (Fin 81), x ∉ ys →
                  ys.foldl (fun acc y => acc + if y == x then 27 * b2n (K y) else 0) 0 = 0 := by
                intro ys; induction ys with
                | nil => intro _; rfl
                | cons w ws ihw =>
                  intro hnm
                  have hne : (w == x) = false := beq_false_of_ne (fun h => hnm (h ▸ List.mem_cons_self))
                  simp only [List.foldl_cons, hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
                  exact ihw (fun h => hnm (List.mem_cons_of_mem _ h))
              exact h0 zs hnd.1
            rw [hrest, Nat.add_zero]
            simp only [beq_self_eq_true, ↓reduceIte, hKx, b2n, Nat.mul_one]
          · have hne : (z == x) = false := beq_false_of_ne (fun h => hnd.1 (h ▸ hmem'))
            simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, ih hnd.2 hmem']
      exact haux (List.finRange 81) (List.nodup_finRange 81) (List.mem_finRange x)
    rw [h13, h27]; omega
  simp only [sumFin_const_mul]
  have houter : sumFin (fun x : Fin 81 => b2n (K x) * sumFin (fun y : Fin 81 => b2n (K y) * (if x == y then 40 else 13))) =
      sumFin (fun x : Fin 81 => b2n (K x) * (27 + 13 * cardFin K)) := by
    congr 1; funext x
    cases hKx : K x
    · simp [b2n]
    · rw [hsum_y x hKx]
  rw [houter]
  have hmul : sumFin (fun x : Fin 81 => b2n (K x) * (27 + 13 * cardFin K)) =
      (27 + 13 * cardFin K) * cardFin K := by
    simp only [Nat.mul_comm (b2n _) _, sumFin_const_mul]
    unfold cardFin sumFin; rw [countP_eq_sum]
  rw [hmul, hcard]

theorem variance_forces_993_or_984 (a b c : Nat) (hsum : a + b + c = 21)
    (ha : a ≤ 9) (hb : b ≤ 9) (hc : c ≤ 9) (hbig : 155 < a * a + b * b + c * c) :
    (a = 9 ∧ b = 9 ∧ c = 3) ∨ (a = 9 ∧ b = 3 ∧ c = 9) ∨ (a = 3 ∧ b = 9 ∧ c = 9) ∨
    (a = 9 ∧ b = 8 ∧ c = 4) ∨ (a = 9 ∧ b = 4 ∧ c = 8) ∨ (a = 8 ∧ b = 9 ∧ c = 4) ∨
    (a = 8 ∧ b = 4 ∧ c = 9) ∨ (a = 4 ∧ b = 9 ∧ c = 8) ∨ (a = 4 ∧ b = 8 ∧ c = 9) := by
  have hdec : ∀ x y z : Fin 10,
      x.val + y.val + z.val = 21 → 155 < x.val * x.val + y.val * y.val + z.val * z.val →
      (x.val = 9 ∧ y.val = 9 ∧ z.val = 3) ∨ (x.val = 9 ∧ y.val = 3 ∧ z.val = 9) ∨ (x.val = 3 ∧ y.val = 9 ∧ z.val = 9) ∨
      (x.val = 9 ∧ y.val = 8 ∧ z.val = 4) ∨ (x.val = 9 ∧ y.val = 4 ∧ z.val = 8) ∨ (x.val = 8 ∧ y.val = 9 ∧ z.val = 4) ∨
      (x.val = 8 ∧ y.val = 4 ∧ z.val = 9) ∨ (x.val = 4 ∧ y.val = 9 ∧ z.val = 8) ∨ (x.val = 4 ∧ y.val = 8 ∧ z.val = 9) := by
    decide +kernel
  exact hdec ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩ hsum hbig

/-- Any three-slice 4D cap `(S0, S1, S2)` on `F_3 × F_3^3` with `|S0| = 9`, `(|S1|, |S2|) ∈ {(9,3), (8,4)}` is impossible! -/
theorem no_993_or_984_slices (S0 S1 S2 : Fin 27 → Bool)
    (hCap0 : IsCap3 S0) (hCap1 : IsCap3 S1) (hCap2 : IsCap3 S2)
    (hCross : ∀ p q : Fin 27, S0 p = true → S2 q = true → S1 (third3 p q) = false)
    (h0 : cardFin S0 = 9)
    (h12 : (cardFin S1 = 9 ∧ cardFin S2 = 3) ∨ (cardFin S1 = 8 ∧ cardFin S2 = 4)) : False := by
  -- Step 1: Apply `cap3_unique_Q9` to `S0` to get affine bijection `u ↦ p0 + lin3 c0 c1 c2 u` taking `Q9` onto `S0`!
  obtain ⟨p0, c0, c1, c2, hAffInj, hS0_Q9⟩ := cap3_unique_Q9 S0 hCap0 h0
  let φ (u : Fin 27) : Fin 27 := add3 p0 (lin3 c0 c1 c2 u)
  have hφ_bij := fin27_bij_of_inj φ hAffInj
  -- Pull back all three slices by `φ`!
  let T1 (u : Fin 27) : Bool := S1 (φ u)
  let T2 (u : Fin 27) : Bool := S2 (φ u)
  have hT1_card : cardFin T1 = cardFin S1 := countP_bij φ (fin27Inv φ) hφ_bij.1 hφ_bij.2 S1
  have hT2_card : cardFin T2 = cardFin S2 := countP_bij φ (fin27Inv φ) hφ_bij.1 hφ_bij.2 S2
  have hT1_cap : IsCap3 T1 := fun a b hne ha hb => by
    have h3 : φ (third3 a b) = third3 (φ a) (φ b) := lin3_add_third p0 c0 c1 c2 a b
    simp only [T1, h3]
    exact hCap1 (φ a) (φ b) (fun h => hne (hAffInj a b h)) ha hb
  have hT2_cap : IsCap3 T2 := fun a b hne ha hb => by
    have h3 : φ (third3 a b) = third3 (φ a) (φ b) := lin3_add_third p0 c0 c1 c2 a b
    simp only [T2, h3]
    exact hCap2 (φ a) (φ b) (fun h => hne (hAffInj a b h)) ha hb
  have hT_cross : ∀ p q : Fin 27, Q9Bool p = true → T2 q = true → T1 (third3 p q) = false := by
    intro p q hp hq
    have hS0p : S0 (φ p) = true := by rw [hS0_Q9 p]; exact hp
    have h3 : φ (third3 p q) = third3 (φ p) (φ q) := lin3_add_third p0 c0 c1 c2 p q
    simp only [T1, h3]
    exact hCross (φ p) (φ q) hS0p hq
  -- Step 2: Pick a point `q0` with `T2 q0 = true`, and shear `(T1, T2)` by `u ↦ add3 u q0` on `T2` and `u ↦ sub3 u q0` on `T1`!
  -- Check: `third3 p (add3 q q0) = sub3 (third3 p q) q0`!
  have hT2_pos : 0 < cardFin T2 := by rw [hT2_card]; rcases h12 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  obtain ⟨q0, hq0⟩ := cardFin_exists_of_pos hT2_pos
  let U1 (u : Fin 27) : Bool := T1 (sub3 u q0)
  let U2 (u : Fin 27) : Bool := T2 (add3 u q0)
  have hadd_inv : ∀ u : Fin 27, add3 (sub3 u q0) q0 = u ∧ sub3 (add3 u q0) q0 = u := by
    intro u; constructor <;> (apply decode3_ext; intro k; apply Fin.ext; simp [decode3_add3, decode3_sub3]; have := (decode3 u k).isLt; have := (decode3 q0 k).isLt; omega)
  have hU1_card : cardFin U1 = cardFin S1 := by
    rw [← hT1_card]; exact countP_bij (fun u => sub3 u q0) (fun u => add3 u q0) (fun u => (hadd_inv u).2) (fun u => (hadd_inv u).1) T1
  have hU2_card : cardFin U2 = cardFin S2 := by
    rw [← hT2_card]; exact countP_bij (fun u => add3 u q0) (fun u => sub3 u q0) (fun u => (hadd_inv u).1) (fun u => (hadd_inv u).2) T2
  have hU1_cap : IsCap3 U1 := by
    intro a b hne ha hb
    have h3 : sub3 (third3 a b) q0 = third3 (sub3 a q0) (sub3 b q0) := by
      apply decode3_ext; intro k; apply Fin.ext
      simp [decode3_sub3, decode3_third3]; have := (decode3 a k).isLt; have := (decode3 b k).isLt; have := (decode3 q0 k).isLt; omega
    have hne' : sub3 a q0 ≠ sub3 b q0 := fun h => hne (by have := congrArg (fun z => add3 z q0) h; rwa [(hadd_inv a).1, (hadd_inv b).1] at this)
    simpa [U1, h3] using hT1_cap _ _ hne' ha hb
  have hU2_cap : IsCap3 U2 := by
    intro a b hne ha hb
    have h3 : add3 (third3 a b) q0 = third3 (add3 a q0) (add3 b q0) := by
      apply decode3_ext; intro k; apply Fin.ext
      simp [decode3_add3, decode3_third3]; have := (decode3 a k).isLt; have := (decode3 b k).isLt; have := (decode3 q0 k).isLt; omega
    have hne' : add3 a q0 ≠ add3 b q0 := fun h => hne (by have := congrArg (fun z => sub3 z q0) h; rwa [(hadd_inv a).2, (hadd_inv b).2] at this)
    simpa [U2, h3] using hT2_cap _ _ hne' ha hb
  have hU2_0 : U2 0 = true := by
    have : add3 0 q0 = q0 := by apply decode3_ext; intro k; apply Fin.ext; simp [decode3_add3, decode3_zero]
    simp [U2, this, hq0]
  have hU_forb : ∀ q u : Fin 27, U2 q = true → U1 u = true → getBit27 (forbQ9Tbl q.val) u.val = 0 := by
    intro q u hUq hUu
    by_cases hnz : getBit27 (forbQ9Tbl q.val) u.val = 0
    · exact hnz
    · exfalso
      have h1 : getBit27 (forbQ9Tbl q.val) u.val = 1 := by
        have : getBit27 (forbQ9Tbl q.val) u.val < 2 := by unfold getBit27; omega
        omega
      have hpQ9 : Q9Bool (third3 u q) = true := forbQ9_mem_of_bit q u h1
      have hpqu : third3 (third3 u q) q = u := by
        apply decode3_ext; intro k; apply Fin.ext
        simp only [decode3_third3]
        have := (decode3 u k).isLt; have := (decode3 q k).isLt; omega
      let p := third3 u q
      have hsh : sub3 (third3 p q) q0 = third3 p (add3 q q0) := by
        apply decode3_ext; intro k; apply Fin.ext
        simp [decode3_sub3, decode3_add3, decode3_third3]
        have := (decode3 p k).isLt; have := (decode3 q k).isLt; have := (decode3 q0 k).isLt; omega
      have hfalse := hT_cross p (add3 q q0) hpQ9 hUq
      rw [← hsh, hpqu] at hfalse
      change U1 u = false at hfalse
      rw [hUu] at hfalse; exact Bool.noConfusion hfalse
  -- Helper: extract 2 distinct nonzero ordered points from `U2` if `|U2| ≥ 3`
  have hU2_rem0 : cardFin (fun x => if x == 0 then false else U2 x) + 1 = cardFin U2 :=
    cardFin_remove_one U2 0 hU2_0
  rcases h12 with ⟨hS1_9, hS2_3⟩ | ⟨hS1_8, hS2_4⟩
  · -- Case (9, 9, 3): pick two distinct nonzero points `a < b` in `U2`!
    obtain ⟨x1, hx1⟩ := cardFin_exists_of_pos (by omega : 0 < cardFin (fun x => if x == 0 then false else U2 x))
    have hx1_ne0 : x1 ≠ 0 := fun h => by subst h; simp at hx1
    have hU2_x1 : U2 x1 = true := by simpa [beq_false_of_ne hx1_ne0] using hx1
    have hrem1 := cardFin_remove_one (fun x => if x == 0 then false else U2 x) x1 hx1
    obtain ⟨x2, hx2⟩ := cardFin_exists_of_pos (by omega : 0 < cardFin (fun x => if x == x1 then false else if x == 0 then false else U2 x))
    have hx2_ne1 : x2 ≠ x1 := fun h => by subst h; simp at hx2
    have hx2_ne0 : x2 ≠ 0 := fun h => by subst h; simp [beq_false_of_ne hx2_ne1] at hx2
    have hU2_x2 : U2 x2 = true := by simpa [beq_false_of_ne hx2_ne1, beq_false_of_ne hx2_ne0] using hx2
    -- Order `q2 < q3`!
    let q2 : Fin 27 := if x1.val < x2.val then x1 else x2
    let q3 : Fin 27 := if x1.val < x2.val then x2 else x1
    have hq2_lt : q2.val < q3.val := by
      dsimp only [q2, q3]; split
      · assumption
      · have : x1.val ≠ x2.val := fun h => hx2_ne1 (Fin.ext h.symm); omega
    have hq2_pos : 0 < q2.val := by
      dsimp only [q2]; split
      · have : x1.val ≠ 0 := fun h => hx1_ne0 (Fin.ext h); omega
      · have : x2.val ≠ 0 := fun h => hx2_ne0 (Fin.ext h); omega
    have hq3_pos : 0 < q3.val := by omega
    have hU2_q2 : U2 q2 = true := by dsimp only [q2]; split <;> assumption
    have hU2_q3 : U2 q3 = true := by dsimp only [q3]; split <;> assumption
    have hno_line : third3N 0 q2.val ≠ q3.val := by
      intro heq
      have hne02 : (0 : Fin 27) ≠ q2 := fun h => by have := congrArg Fin.val h; omega
      have hf := hU2_cap 0 q2 hne02 hU2_0 hU2_q2
      have ht : third3 0 q2 = q3 := Fin.ext heq
      rw [ht, hU2_q3] at hf; exact Bool.noConfusion hf
    -- Apply `check993_ok` at `i = q2 - 1`, `dj = q3 - q2 - 1`!
    have hc1 := List.all_eq_true.mp check993_ok (q2.val - 1) (List.mem_range.mpr (by have := q2.isLt; omega))
    have hq2e : q2.val - 1 + 1 = q2.val := by omega
    rw [hq2e] at hc1
    have hc2 := List.all_eq_true.mp hc1 (q3.val - q2.val - 1) (List.mem_range.mpr (by have := q3.isLt; omega))
    have hq3e : q2.val + 1 + (q3.val - q2.val - 1) = q3.val := by omega
    dsimp only at hc2; rw [hq3e] at hc2
    have hcondF : (third3N 0 q2.val == q3.val) = false := beq_false_of_ne hno_line
    simp only [hcondF, Bool.false_eq_true, ↓reduceIte] at hc2
    -- Show `cardFin U1 ≤ countAvail3 m0 m2 m3`!
    let free3 (u : Fin 27) : Bool :=
      getBit27 (forbQ9Tbl 0) u.val == 0 && getBit27 (forbQ9Tbl q2.val) u.val == 0 && getBit27 (forbQ9Tbl q3.val) u.val == 0
    have hU1_sub : ∀ u : Fin 27, U1 u = true → free3 u = true := by
      intro u hUu
      simp only [free3, Bool.and_eq_true, beq_iff_eq]
      exact ⟨⟨hU_forb 0 u hU2_0 hUu, hU_forb q2 u hU2_q2 hUu⟩, hU_forb q3 u hU2_q3 hUu⟩
    have hcard_free : cardFin free3 = countAvail3 (forbQ9Tbl 0) (forbQ9Tbl q2.val) (forbQ9Tbl q3.val) := by
      unfold cardFin countAvail3
      have hm : List.range 27 = (List.finRange 27).map Fin.val := by decide
      rw [hm, List.countP_map]; rfl
    have hle_av : 9 ≤ countAvail3 (forbQ9Tbl 0) (forbQ9Tbl q2.val) (forbQ9Tbl q3.val) := by
      rw [← hcard_free, ← hS1_9, ← hU1_card]
      exact cardFin_mono hU1_sub
    let av023 : List Nat := (avail0Lit.filter (fun u => getBit27 (forbQ9Tbl q2.val) u == 0)).filter
      (fun u => getBit27 (forbQ9Tbl q3.val) u == 0)
    have hav_len : av023.length = countAvail3 (forbQ9Tbl 0) (forbQ9Tbl q2.val) (forbQ9Tbl q3.val) := by
      have hlen_c : ∀ l : List Nat, l.length = l.countP (fun _ => true) := by
        intro l; induction l with
        | nil => rfl
        | cons _ xs ih => simp only [List.length_cons, List.countP_cons, ↓reduceIte, ih]
      have hfeq : av023.length = (List.range 27).countP (fun u =>
          (getBit27 (forbQ9Tbl 0) u == 0 && getBit27 (forbQ9Tbl q2.val) u == 0) &&
          (getBit27 (forbQ9Tbl q3.val) u == 0 && true)) := by
        rw [hlen_c av023]; unfold av023; rw [avail0Lit_eq]
        rw [countP_filter_eq, countP_filter_eq, countP_filter_eq]
        apply List.countP_congr; intro x _; cases getBit27 (forbQ9Tbl 0) x == 0 <;>
          cases getBit27 (forbQ9Tbl q2.val) x == 0 <;> cases getBit27 (forbQ9Tbl q3.val) x == 0 <;> rfl
      rw [hfeq]; unfold countAvail3
      apply List.countP_congr; intro x _; simp [Bool.and_true]
    have hmem_av : ∀ u : Nat, u ∈ av023 ↔ u < 27 ∧
        getBit27 (forbQ9Tbl 0) u = 0 ∧ getBit27 (forbQ9Tbl q2.val) u = 0 ∧ getBit27 (forbQ9Tbl q3.val) u = 0 := by
      intro u; unfold av023; rw [avail0Lit_eq]
      simp only [List.mem_filter, List.mem_range, beq_iff_eq]
      constructor
      · rintro ⟨⟨⟨hlt, h0⟩, h2⟩, h3⟩; exact ⟨hlt, h0, h2, h3⟩
      · rintro ⟨hlt, h0, h2, h3⟩; exact ⟨⟨⟨hlt, h0⟩, h2⟩, h3⟩
    have hnotlt : ¬ (av023.length < 9) := by rw [hav_len]; omega
    change (if av023.length < 9 then true else av023.length == 9 && hasLineInList av023) = true at hc2
    simp only [hnotlt, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hc2
    rcases hc2 with ⟨hav9, hline⟩
    rw [hav_len] at hav9
    -- Since `U1 ⊆ free3` and `cardFin U1 = 9 = cardFin free3`, `U1 = free3`!
    have hU1_eq_free : ∀ u : Fin 27, free3 u = true → U1 u = true := by
      intro u hfu
      cases hUu : U1 u
      · exfalso
        have hrem := cardFin_remove_one free3 u hfu
        have hmono : cardFin U1 ≤ cardFin (fun x => if x == u then false else free3 x) := by
          apply cardFin_mono; intro x hUx
          by_cases hxu : x = u
          · subst hxu; rw [hUu] at hUx; exact Bool.noConfusion hUx
          · simp [beq_false_of_ne hxu, hU1_sub x hUx]
        omega
      · rfl
    -- Extract the affine line `(a, b, third3 a b)` inside `av023 = free3 = U1` -> contradicts `hU1_cap`!
    unfold hasLineInList at hline
    rcases List.any_eq_true.mp hline with ⟨a, ha_mem, hb_any⟩
    rcases List.any_eq_true.mp hb_any with ⟨b, hb_mem, hb_body⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb_body
    rcases hb_body with ⟨hab, hc_cont⟩
    have hc_mem : third3N a b ∈ av023 := List.contains_iff_mem.mp hc_cont
    obtain ⟨ha_lt, ha0, ha2, ha3⟩ := (hmem_av a).mp ha_mem
    obtain ⟨hb_lt, hb0, hb2, hb3⟩ := (hmem_av b).mp hb_mem
    obtain ⟨_, hc0, hc2', hc3⟩ := (hmem_av (third3N a b)).mp hc_mem
    have hfa : free3 ⟨a, ha_lt⟩ = true := by simp [free3, ha0, ha2, ha3]
    have hfb : free3 ⟨b, hb_lt⟩ = true := by simp [free3, hb0, hb2, hb3]
    have hfc : free3 (third3 ⟨a, ha_lt⟩ ⟨b, hb_lt⟩) = true := by
      change (getBit27 (forbQ9Tbl 0) (third3N a b) == 0 &&
              getBit27 (forbQ9Tbl q2.val) (third3N a b) == 0 &&
              getBit27 (forbQ9Tbl q3.val) (third3N a b) == 0) = true
      simp [hc0, hc2', hc3]
    have hUa : U1 ⟨a, ha_lt⟩ = true := hU1_eq_free ⟨a, ha_lt⟩ hfa
    have hUb : U1 ⟨b, hb_lt⟩ = true := hU1_eq_free ⟨b, hb_lt⟩ hfb
    have hUc : U1 (third3 ⟨a, ha_lt⟩ ⟨b, hb_lt⟩) = true := hU1_eq_free (third3 ⟨a, ha_lt⟩ ⟨b, hb_lt⟩) hfc
    have hne_ab : (⟨a, ha_lt⟩ : Fin 27) ≠ ⟨b, hb_lt⟩ := fun h => by
      have hv := congrArg Fin.val h; dsimp only at hv; omega
    have hfalse := hU1_cap ⟨a, ha_lt⟩ ⟨b, hb_lt⟩ hne_ab hUa hUb
    rw [hUc] at hfalse; exact Bool.noConfusion hfalse
  · -- Case (9, 8, 4): pick three distinct nonzero points `q2 < q3 < q4` in `U2`!
    obtain ⟨x1, hx1⟩ := cardFin_exists_of_pos (by omega : 0 < cardFin (fun x => if x == 0 then false else U2 x))
    have hx1_ne0 : x1 ≠ 0 := fun h => by subst h; simp at hx1
    have hU2_x1 : U2 x1 = true := by simpa [beq_false_of_ne hx1_ne0] using hx1
    have hrem1 := cardFin_remove_one (fun x => if x == 0 then false else U2 x) x1 hx1
    obtain ⟨x2, hx2⟩ := cardFin_exists_of_pos (by omega : 0 < cardFin (fun x => if x == x1 then false else if x == 0 then false else U2 x))
    have hx2_ne1 : x2 ≠ x1 := fun h => by subst h; simp at hx2
    have hx2_ne0 : x2 ≠ 0 := fun h => by subst h; simp [beq_false_of_ne hx2_ne1] at hx2
    have hU2_x2 : U2 x2 = true := by simpa [beq_false_of_ne hx2_ne1, beq_false_of_ne hx2_ne0] using hx2
    have hrem2 := cardFin_remove_one (fun x => if x == x1 then false else if x == 0 then false else U2 x) x2 hx2
    obtain ⟨x3, hx3⟩ := cardFin_exists_of_pos (by omega : 0 < cardFin (fun x => if x == x2 then false else if x == x1 then false else if x == 0 then false else U2 x))
    have hx3_ne2 : x3 ≠ x2 := fun h => by subst h; simp at hx3
    have hx3_ne1 : x3 ≠ x1 := fun h => by subst h; simp [beq_false_of_ne hx3_ne2] at hx3
    have hx3_ne0 : x3 ≠ 0 := fun h => by subst h; simp [beq_false_of_ne hx3_ne2, beq_false_of_ne hx3_ne1] at hx3
    have hU2_x3 : U2 x3 = true := by simpa [beq_false_of_ne hx3_ne2, beq_false_of_ne hx3_ne1, beq_false_of_ne hx3_ne0] using hx3
    -- Sort `{x1, x2, x3}` into `q2 < q3 < q4`!
    have hsort3 : ∃ q2 q3 q4 : Fin 27, 0 < q2.val ∧ q2.val < q3.val ∧ q3.val < q4.val ∧
        U2 q2 = true ∧ U2 q3 = true ∧ U2 q4 = true := by
      have h12n : x1.val ≠ x2.val := fun h => hx2_ne1 (Fin.ext h.symm)
      have h13n : x1.val ≠ x3.val := fun h => hx3_ne1 (Fin.ext h.symm)
      have h23n : x2.val ≠ x3.val := fun h => hx3_ne2 (Fin.ext h.symm)
      have h1p : 0 < x1.val := by have : x1.val ≠ 0 := fun h => hx1_ne0 (Fin.ext h); omega
      have h2p : 0 < x2.val := by have : x2.val ≠ 0 := fun h => hx2_ne0 (Fin.ext h); omega
      have h3p : 0 < x3.val := by have : x3.val ≠ 0 := fun h => hx3_ne0 (Fin.ext h); omega
      rcases Nat.lt_or_gt_of_ne h12n with h12l | h21l
      · rcases Nat.lt_or_gt_of_ne h23n with h23l | h32l
        · exact ⟨x1, x2, x3, h1p, h12l, h23l, hU2_x1, hU2_x2, hU2_x3⟩
        · rcases Nat.lt_or_gt_of_ne h13n with h13l | h31l
          · exact ⟨x1, x3, x2, h1p, h13l, h32l, hU2_x1, hU2_x3, hU2_x2⟩
          · exact ⟨x3, x1, x2, h3p, h31l, h12l, hU2_x3, hU2_x1, hU2_x2⟩
      · rcases Nat.lt_or_gt_of_ne h13n with h13l | h31l
        · exact ⟨x2, x1, x3, h2p, h21l, h13l, hU2_x2, hU2_x1, hU2_x3⟩
        · rcases Nat.lt_or_gt_of_ne h23n with h23l | h32l
          · exact ⟨x2, x3, x1, h2p, h23l, h31l, hU2_x2, hU2_x3, hU2_x1⟩
          · exact ⟨x3, x2, x1, h3p, h32l, h21l, hU2_x3, hU2_x2, hU2_x1⟩
    obtain ⟨q2, q3, q4, hq2p, h23, h34, hU2_q2, hU2_q3, hU2_q4⟩ := hsort3
    have hnl023 : third3N 0 q2.val ≠ q3.val := fun heq => by
      have hf := hU2_cap 0 q2 (fun h => by have := congrArg Fin.val h; omega) hU2_0 hU2_q2
      have ht : third3 0 q2 = q3 := Fin.ext heq; rw [ht, hU2_q3] at hf; exact Bool.noConfusion hf
    have hnl024 : third3N 0 q2.val ≠ q4.val := fun heq => by
      have hf := hU2_cap 0 q2 (fun h => by have := congrArg Fin.val h; omega) hU2_0 hU2_q2
      have ht : third3 0 q2 = q4 := Fin.ext heq; rw [ht, hU2_q4] at hf; exact Bool.noConfusion hf
    have hnl034 : third3N 0 q3.val ≠ q4.val := fun heq => by
      have hf := hU2_cap 0 q3 (fun h => by have := congrArg Fin.val h; omega) hU2_0 hU2_q3
      have ht : third3 0 q3 = q4 := Fin.ext heq; rw [ht, hU2_q4] at hf; exact Bool.noConfusion hf
    have hnl234 : third3N q2.val q3.val ≠ q4.val := fun heq => by
      have hf := hU2_cap q2 q3 (fun h => by have := congrArg Fin.val h; omega) hU2_q2 hU2_q3
      have ht : third3 q2 q3 = q4 := Fin.ext heq; rw [ht, hU2_q4] at hf; exact Bool.noConfusion hf
    -- Apply `check984_ok` at `(q2-1, q3-q2-1, q4-q3-1)`!
    have hc1 := List.all_eq_true.mp check984_ok (q2.val - 1) (List.mem_range.mpr (by have := q2.isLt; omega))
    have hq2e : q2.val - 1 + 1 = q2.val := by omega
    rw [hq2e] at hc1
    have hc2 := List.all_eq_true.mp hc1 (q3.val - q2.val - 1) (List.mem_range.mpr (by have := q3.isLt; omega))
    have hq3e : q2.val + 1 + (q3.val - q2.val - 1) = q3.val := by omega
    dsimp only at hc2; rw [hq3e] at hc2
    have hf1 : (third3N 0 q2.val == q3.val) = false := beq_false_of_ne hnl023
    simp only [hf1, Bool.false_eq_true, ↓reduceIte] at hc2
    let av023_4 : List Nat := (avail0Lit.filter (fun u => getBit27 (forbQ9Tbl q2.val) u == 0)).filter
      (fun u => getBit27 (forbQ9Tbl q3.val) u == 0)
    have hcnt4_eq : av023_4.countP (fun u => getBit27 (forbQ9Tbl q4.val) u == 0) =
        countAvail4 (forbQ9Tbl 0) (forbQ9Tbl q2.val) (forbQ9Tbl q3.val) (forbQ9Tbl q4.val) := by
      unfold av023_4 countAvail4; rw [avail0Lit_eq]
      rw [countP_filter_eq, countP_filter_eq, countP_filter_eq]
      apply List.countP_congr; intro x _
      cases getBit27 (forbQ9Tbl 0) x == 0 <;> cases getBit27 (forbQ9Tbl q2.val) x == 0 <;>
        cases getBit27 (forbQ9Tbl q3.val) x == 0 <;> cases getBit27 (forbQ9Tbl q4.val) x == 0 <;> rfl
    let free4 (u : Fin 27) : Bool :=
      getBit27 (forbQ9Tbl 0) u.val == 0 && getBit27 (forbQ9Tbl q2.val) u.val == 0 &&
      getBit27 (forbQ9Tbl q3.val) u.val == 0 && getBit27 (forbQ9Tbl q4.val) u.val == 0
    have hU1_sub : ∀ u : Fin 27, U1 u = true → free4 u = true := by
      intro u hUu
      simp only [free4, Bool.and_eq_true, beq_iff_eq]
      exact ⟨⟨⟨hU_forb 0 u hU2_0 hUu, hU_forb q2 u hU2_q2 hUu⟩, hU_forb q3 u hU2_q3 hUu⟩, hU_forb q4 u hU2_q4 hUu⟩
    have hcard_free : cardFin free4 = countAvail4 (forbQ9Tbl 0) (forbQ9Tbl q2.val) (forbQ9Tbl q3.val) (forbQ9Tbl q4.val) := by
      unfold cardFin countAvail4
      have hm : List.range 27 = (List.finRange 27).map Fin.val := by decide
      rw [hm, List.countP_map]; rfl
    have hle_av : 8 ≤ countAvail4 (forbQ9Tbl 0) (forbQ9Tbl q2.val) (forbQ9Tbl q3.val) (forbQ9Tbl q4.val) := by
      rw [← hcard_free, ← hS1_8, ← hU1_card]
      exact cardFin_mono hU1_sub
    by_cases hlt8 : av023_4.length < 8
    · have hle_len : av023_4.countP (fun u => getBit27 (forbQ9Tbl q4.val) u == 0) ≤ av023_4.length :=
        List.countP_le_length
      omega
    · change (if av023_4.length < 8 then true else
          let need := av023_4.length - 7
          let t03 := third3N 0 q3.val
          let t23 := third3N q2.val q3.val
          (List.range (26 - q3.val)).all fun dk =>
            let q4' := q3.val + 1 + dk
            if third3N 0 q2.val == q4' || t03 == q4' || t23 == q4' then true
            else hasHits (forbQ9Tbl q4') need av023_4) = true at hc2
      simp only [hlt8, ↓reduceIte] at hc2
      have hc3 := List.all_eq_true.mp hc2 (q4.val - q3.val - 1) (List.mem_range.mpr (by have := q4.isLt; omega))
      have hq4e : q3.val + 1 + (q4.val - q3.val - 1) = q4.val := by omega
      rw [hq4e] at hc3
      have hf2 : (third3N 0 q2.val == q4.val || third3N 0 q3.val == q4.val || third3N q2.val q3.val == q4.val) = false := by
        simp [beq_false_of_ne hnl024, beq_false_of_ne hnl034, beq_false_of_ne hnl234]
      simp only [hf2, Bool.false_eq_true, ↓reduceIte] at hc3
      have hhs := hasHits_sound (forbQ9Tbl q4.val) (av023_4.length - 7) av023_4 hc3
      omega

theorem shrink_cap4_to_21 (K : Fin 81 → Bool) (hCap : IsCap4 K) (hge : 21 ≤ cardFin K) :
    ∃ K' : Fin 81 → Bool, IsCap4 K' ∧ cardFin K' = 21 := by
  have haux : ∀ d : Nat, ∀ M : Fin 81 → Bool, IsCap4 M → cardFin M = 21 + d →
      ∃ K' : Fin 81 → Bool, IsCap4 K' ∧ cardFin K' = 21 := by
    intro d; induction d with
    | zero => intro M hM hc; exact ⟨M, hM, hc⟩
    | succ k ih =>
      intro M hM hc
      obtain ⟨x0, hx0⟩ := cardFin_exists_of_pos (by omega : 0 < cardFin M)
      let M1 (x : Fin 81) : Bool := if x == x0 then false else M x
      have hM1_cap : IsCap4 M1 := by
        intro a b hne ha hb
        have hne_a : a ≠ x0 := fun h => by subst h; simp [M1] at ha
        have hne_b : b ≠ x0 := fun h => by subst h; simp [M1] at hb
        have hMa : M a = true := by
          simp only [M1, beq_false_of_ne hne_a, Bool.false_eq_true, ↓reduceIte] at ha; exact ha
        have hMb : M b = true := by
          simp only [M1, beq_false_of_ne hne_b, Bool.false_eq_true, ↓reduceIte] at hb; exact hb
        have hf := hM a b hne hMa hMb
        dsimp only [M1]; split; rfl; exact hf
      have hrem : cardFin M1 + 1 = cardFin M := cardFin_remove_one M x0 hx0
      exact ih M1 hM1_cap (by omega)
  exact haux (cardFin K - 21) K hCap (by omega)

/-- **Theorem 2 (Pellegrino's Theorem, 1970 — Pure-Kernel Lean 4.35.0):**
    Every cap set in `F_3^4` has cardinality at most `20` (`r_3(F_3^4) ≤ 20`). -/
theorem pellegrino_cap4_le_20 (K : Fin 81 → Bool) (hCap : IsCap4 K) : cardFin K ≤ 20 := by
  by_cases hle : cardFin K ≤ 20
  · exact hle
  exfalso
  have hge21 : 21 ≤ cardFin K := by omega
  obtain ⟨K21, hCap21, hcard21⟩ := shrink_cap4_to_21 K hCap hge21
  have hsum := hyperplane_double_count_sum K21 hcard21
  obtain ⟨idx, hbig⟩ := sumFin_exists_gt
    (fun i : Fin 40 =>
      let n0 := cardFin (fun u : Fin 27 => K21 (sliceEmb i 0 u))
      let n1 := cardFin (fun u : Fin 27 => K21 (sliceEmb i 1 u))
      let n2 := cardFin (fun u : Fin 27 => K21 (sliceEmb i 2 u))
      n0 * n0 + n1 * n1 + n2 * n2) 155 (by omega)
  let S (t : Fin 3) (u : Fin 27) : Bool := K21 (sliceEmb idx t u)
  have hS_cap : ∀ t : Fin 3, IsCap3 (S t) := by
    intro t a b hne ha hb
    have h3 : sliceEmb idx t (third3 a b) = third4 (sliceEmb idx t a) (sliceEmb idx t b) := by
      have ht : (⟨(3 - (t.val + t.val) % 3) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = t := by
        rcases t with ⟨tv, htv⟩; apply Fin.ext; dsimp only; omega
      simpa [ht] using sliceEmb_linear idx t t a b
    have hne4 : sliceEmb idx t a ≠ sliceEmb idx t b := by
      intro heq
      have hxy := sliceEmb_inj idx ⟨t.val * 27 + a.val, by have := t.isLt; have := a.isLt; omega⟩
                                   ⟨t.val * 27 + b.val, by have := t.isLt; have := b.isLt; omega⟩
      have h1 : (t.val * 27 + a.val) / 27 = t.val := by have := a.isLt; omega
      have h2 : (t.val * 27 + a.val) % 27 = a.val := by have := a.isLt; omega
      have h3' : (t.val * 27 + b.val) / 27 = t.val := by have := b.isLt; omega
      have h4 : (t.val * 27 + b.val) % 27 = b.val := by have := b.isLt; omega
      have harg : sliceEmb idx ⟨(t.val * 27 + a.val) / 27, by have := t.isLt; have := a.isLt; omega⟩
                               ⟨(t.val * 27 + a.val) % 27, Nat.mod_lt _ (by decide)⟩ =
                  sliceEmb idx ⟨(t.val * 27 + b.val) / 27, by have := t.isLt; have := b.isLt; omega⟩
                               ⟨(t.val * 27 + b.val) % 27, Nat.mod_lt _ (by decide)⟩ := by
        simpa [h1, h2, h3', h4] using heq
      have hfin := congrArg Fin.val (hxy harg)
      dsimp only at hfin
      exact hne (Fin.ext (by omega))
    simpa [S, h3] using hCap21 _ _ hne4 ha hb
  have hS_cross : ∀ t0 t1 t2 : Fin 3, t0 ≠ t1 → t0 ≠ t2 → t1 ≠ t2 →
      ∀ p q : Fin 27, S t0 p = true → S t2 q = true → S t1 (third3 p q) = false := by
    intro t0 t1 t2 h01 h02 h12 p q hp hq
    have ht1 : (⟨(3 - (t0.val + t2.val) % 3) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = t1 := by
      rcases t0 with ⟨v0, hv0⟩; rcases t1 with ⟨v1, hv1⟩; rcases t2 with ⟨v2, hv2⟩
      have : v0 ≠ v1 := fun h => h01 (Fin.ext h)
      have : v0 ≠ v2 := fun h => h02 (Fin.ext h)
      have : v1 ≠ v2 := fun h => h12 (Fin.ext h)
      apply Fin.ext; dsimp only; omega
    have h3 : sliceEmb idx t1 (third3 p q) = third4 (sliceEmb idx t0 p) (sliceEmb idx t2 q) := by
      simpa [ht1] using sliceEmb_linear idx t0 t2 p q
    have hne4 : sliceEmb idx t0 p ≠ sliceEmb idx t2 q := by
      intro heq
      have hd0 := sliceEmb_dot idx t0 p
      have hd2 := sliceEmb_dot idx t2 q
      rw [heq] at hd0
      exact h02 (Fin.ext (hd0.symm.trans hd2))
    simpa [S, h3] using hCap21 _ _ hne4 hp hq
  have hle0 := cap3_le_9 (S 0) (hS_cap 0)
  have hle1 := cap3_le_9 (S 1) (hS_cap 1)
  have hle2 := cap3_le_9 (S 2) (hS_cap 2)
  have hsum3 : cardFin (S 0) + cardFin (S 1) + cardFin (S 2) = 21 := by
    rw [slice_card_sum K21 idx, hcard21]
  have hcases := variance_forces_993_or_984 (cardFin (S 0)) (cardFin (S 1)) (cardFin (S 2)) hsum3 hle0 hle1 hle2 hbig
  rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
                     ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
                     ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · exact no_993_or_984_slices (S 0) (S 1) (S 2) (hS_cap 0) (hS_cap 1) (hS_cap 2) (hS_cross 0 1 2 (by decide) (by decide) (by decide)) h0 (Or.inl ⟨h1, h2⟩)
  · exact no_993_or_984_slices (S 0) (S 2) (S 1) (hS_cap 0) (hS_cap 2) (hS_cap 1) (hS_cross 0 2 1 (by decide) (by decide) (by decide)) h0 (Or.inl ⟨h2, h1⟩)
  · exact no_993_or_984_slices (S 1) (S 2) (S 0) (hS_cap 1) (hS_cap 2) (hS_cap 0) (hS_cross 1 2 0 (by decide) (by decide) (by decide)) h1 (Or.inl ⟨h2, h0⟩)
  · exact no_993_or_984_slices (S 0) (S 1) (S 2) (hS_cap 0) (hS_cap 1) (hS_cap 2) (hS_cross 0 1 2 (by decide) (by decide) (by decide)) h0 (Or.inr ⟨h1, h2⟩)
  · exact no_993_or_984_slices (S 0) (S 2) (S 1) (hS_cap 0) (hS_cap 2) (hS_cap 1) (hS_cross 0 2 1 (by decide) (by decide) (by decide)) h0 (Or.inr ⟨h2, h1⟩)
  · exact no_993_or_984_slices (S 1) (S 0) (S 2) (hS_cap 1) (hS_cap 0) (hS_cap 2) (hS_cross 1 0 2 (by decide) (by decide) (by decide)) h1 (Or.inr ⟨h0, h2⟩)
  · exact no_993_or_984_slices (S 2) (S 0) (S 1) (hS_cap 2) (hS_cap 0) (hS_cap 1) (hS_cross 2 0 1 (by decide) (by decide) (by decide)) h2 (Or.inr ⟨h0, h1⟩)
  · exact no_993_or_984_slices (S 1) (S 2) (S 0) (hS_cap 1) (hS_cap 2) (hS_cap 0) (hS_cross 1 2 0 (by decide) (by decide) (by decide)) h1 (Or.inr ⟨h2, h0⟩)
  · exact no_993_or_984_slices (S 2) (S 1) (S 0) (hS_cap 2) (hS_cap 1) (hS_cap 0) (hS_cross 2 1 0 (by decide) (by decide) (by decide)) h2 (Or.inr ⟨h1, h0⟩)

/-! ## Section 5: Explicit 20-Cap Witness & Exact Reducible Equivalence `M(3, 4) = 20` -/

def pel20List : List Nat := [1, 5, 7, 8, 13, 22, 23, 24, 26, 27, 29, 30, 31, 40, 45, 46, 48, 52, 60, 74]
def pel20Bool (x : Fin 81) : Bool := pel20List.contains x.val

theorem pel20_card : cardFin pel20Bool = 20 := by decide

theorem pel20_isCap4 : IsCap4 pel20Bool := by
  intro a b hne ha hb
  have hchk : pel20List.all (fun x => pel20List.all (fun y =>
      if x == y then true else !pel20List.contains (third4N x y))) = true := by decide +kernel
  have ha_m : a.val ∈ pel20List := List.contains_iff_mem.mp ha
  have hb_m : b.val ∈ pel20List := List.contains_iff_mem.mp hb
  have h1 := List.all_eq_true.mp hchk a.val ha_m
  have h2 := List.all_eq_true.mp h1 b.val hb_m
  have hneN : (a.val == b.val) = false := beq_false_of_ne (fun h => hne (Fin.ext h))
  simp only [hneN, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at h2
  exact h2

/-- **Corollary (Midpoint-Reducible Extremum in 4D: `M(3, 4) = 20`):**
    Every midpoint-reducible subset `A ⊆ (Z/3)^4` has cardinality `≤ 20`, and `pel20Bool`
    is an explicit midpoint-reducible witness of cardinality `20`. -/
theorem reducible4_le_20 (K : Fin 81 → Bool) (hRed : Reducible (fun v : Vec 4 => K (encode4 v) = true)) :
    cardFin K ≤ 20 :=
  pellegrino_cap4_le_20 K ((capSet4_iff_isCap4 K).mp (capSet_of_reducible hRed))

theorem pel20_is_reducible :
    Reducible (fun v : Vec 4 => pel20Bool (encode4 v) = true) ∧ cardFin pel20Bool = 20 :=
  ⟨reducible_of_capSet ((capSet4_iff_isCap4 pel20Bool).mpr pel20_isCap4), pel20_card⟩

end TorusCapBridge
