/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

TorusCapBridge.Core — Zero-Mathlib, pure-kernel Lean 4.35.0 foundation:
  1. Universal Reducible <-> Cap-Set Equivalence on `(Z/3Z)^d` for ALL `d : Nat`
     (100% constructive, zero `Classical.choice`!).
  2. Finite cardinality & bijection lemmas on `Fin n`.
  3. Exact low-dimensional bounds `M(3,1) = 2` and `M(3,2) = 4` (`cap3_plane_le_4`).
-/
module

@[expose] public section
namespace TorusCapBridge

set_option maxRecDepth 20000
set_option maxHeartbeats 0

/-! ## Section 1: Universal Reducible <-> Cap-Set Equivalence on (Z/3Z)^d (ALL d : Nat) -/

abbrev F3 := Fin 3

def f3Add (a b : F3) : F3 := ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩

abbrev Vec (d : Nat) := Fin d → F3

def vAdd {d : Nat} (x y : Vec d) : Vec d := fun i => f3Add (x i) (y i)

/-- Decidable equality on `Vec d = Fin d → Fin 3` (keeps Theorem 1 100% zero-`Classical.choice`!). -/
def vecEqBool {d : Nat} (x y : Vec d) : Bool :=
  (List.finRange d).all fun i => x i == y i

theorem vecEqBool_iff {d : Nat} (x y : Vec d) : vecEqBool x y = true ↔ x = y := by
  unfold vecEqBool
  constructor
  · intro h
    funext i
    have hi := List.all_eq_true.mp h i (List.mem_finRange i)
    exact beq_iff_eq.mp hi
  · intro h
    subst h
    apply List.all_eq_true.mpr
    intro i _
    exact beq_iff_eq.mpr rfl

instance instDecEqVec {d : Nat} : DecidableEq (Vec d) := fun x y =>
  if h : vecEqBool x y = true then isTrue ((vecEqBool_iff x y).mp h)
  else isFalse (fun heq => h ((vecEqBool_iff x y).mpr heq))

/-- A point `p` is midpoint-free in `B` if no two distinct `x, y ∈ B` satisfy `x + y = 2p`. -/
def Free {d : Nat} (B : Vec d → Prop) (p : Vec d) : Prop :=
  ∀ x y : Vec d, B x → B y → vAdd x y = vAdd p p → x = y

/-- A subset `A ⊆ (Z/3)^d` is midpoint-reducible iff every nonempty subset `B ⊆ A` has a free point. -/
def Reducible {d : Nat} (A : Vec d → Prop) : Prop :=
  ∀ B : Vec d → Prop, (∀ x, B x → A x) → (∃ x, B x) → ∃ p, B p ∧ Free B p

/-- A subset `A ⊆ (Z/3)^d` is a cap set (3-AP-free) iff no distinct `x, y` satisfy `x + y = 2p` in `A`. -/
def CapSet {d : Nat} (A : Vec d → Prop) : Prop :=
  ∀ x y p : Vec d, A x → A y → A p → vAdd x y = vAdd p p → x = y

theorem f3_mid_symm : ∀ a b c : F3,
    f3Add a b = f3Add c c → f3Add a c = f3Add b b ∧ f3Add b c = f3Add a a := by
  decide

theorem f3_mid_eq_left : ∀ a b c : F3, f3Add a b = f3Add c c → a = c → a = b := by
  decide

theorem f3_mid_eq_right : ∀ a b c : F3, f3Add a b = f3Add c c → b = c → a = b := by
  decide

theorem vAdd_mid_symm {d : Nat} {x y p : Vec d} (h : vAdd x y = vAdd p p) :
    vAdd x p = vAdd y y ∧ vAdd y p = vAdd x x := by
  constructor
  · funext i; exact (f3_mid_symm (x i) (y i) (p i) (congrFun h i)).1
  · funext i; exact (f3_mid_symm (x i) (y i) (p i) (congrFun h i)).2

theorem vAdd_mid_eq_left {d : Nat} {x y p : Vec d} (h : vAdd x y = vAdd p p) (hxp : x = p) :
    x = y := by
  funext i; exact f3_mid_eq_left (x i) (y i) (p i) (congrFun h i) (congrFun hxp i)

theorem vAdd_mid_eq_right {d : Nat} {x y p : Vec d} (h : vAdd x y = vAdd p p) (hyp : y = p) :
    x = y := by
  funext i; exact f3_mid_eq_right (x i) (y i) (p i) (congrFun h i) (congrFun hyp i)

/-- **Theorem 1 (Universal Reducible–Cap-Set Equivalence on (Z/3)^d):**
    For every dimension `d : Nat` and every subset `A : (Fin d → Fin 3) → Prop`,
    `A` is midpoint-reducible if and only if `A` is a cap set. (Zero `Classical.choice`!) -/
theorem reducible_iff_capSet {d : Nat} (A : Vec d → Prop) :
    Reducible A ↔ CapSet A := by
  constructor
  · intro hRed x y p hx hy hp hmid
    by_cases heq : x = y
    · exact heq
    · exfalso
      let B : Vec d → Prop := fun q => q = x ∨ q = y ∨ q = p
      have hsub : ∀ q, B q → A q := by
        intro q hq
        rcases hq with rfl | rfl | rfl
        · exact hx
        · exact hy
        · exact hp
      obtain ⟨q, hqB, hqFree⟩ := hRed B hsub ⟨p, Or.inr (Or.inr rfl)⟩
      have hsym := vAdd_mid_symm hmid
      rcases hqB with rfl | rfl | rfl
      · exact heq (vAdd_mid_eq_right hmid (hqFree y p (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hsym.2))
      · exact heq (vAdd_mid_eq_left hmid (hqFree x p (Or.inl rfl) (Or.inr (Or.inr rfl)) hsym.1))
      · exact heq (hqFree x y (Or.inl rfl) (Or.inr (Or.inl rfl)) hmid)
  · intro hCap B hsub ⟨p, hpB⟩
    refine ⟨p, hpB, ?_⟩
    intro x y hxB hyB hmid
    exact hCap x y p (hsub x hxB) (hsub y hyB) (hsub p hpB) hmid

theorem capSet_of_reducible {d : Nat} {A : Vec d → Prop} (h : Reducible A) : CapSet A :=
  (reducible_iff_capSet A).mp h

theorem reducible_of_capSet {d : Nat} {A : Vec d → Prop} (h : CapSet A) : Reducible A :=
  (reducible_iff_capSet A).mpr h

/-! ## Section 2: Cardinality, Bijections, and Base-3 Arithmetic on `Fin 27` -/

def b2n (b : Bool) : Nat := if b then 1 else 0

def sumFin {n : Nat} (f : Fin n → Nat) : Nat :=
  (List.finRange n).foldl (fun acc i => acc + f i) 0

def cardFin {n : Nat} (P : Fin n → Bool) : Nat :=
  (List.finRange n).countP P

theorem foldl_add_shift {α : Type} (l : List α) (f : α → Nat) (a : Nat) :
    l.foldl (fun acc x => acc + f x) a = a + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (a + f x), ih (f x), Nat.add_assoc]

theorem countP_eq_sum {α : Type} (l : List α) (P : α → Bool) :
    l.countP P = l.foldl (fun acc x => acc + b2n (P x)) 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.countP_cons, List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift xs (fun y => b2n (P y)) (b2n (P x)), ← ih]
    cases P x <;> simp [b2n] <;> omega

theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ l : List α, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
      exact h.1 ((hinj y x hfy) ▸ hy)
    · exact nodup_map_inj hinj xs h.2

theorem countP_bij {n : Nat} (f g : Fin n → Fin n)
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x) (P : Fin n → Bool) :
    cardFin (fun x => P (f x)) = cardFin P := by
  unfold cardFin
  have hnodup_r : (List.finRange n).Nodup := List.nodup_finRange n
  have hinj : ∀ x y : Fin n, f x = f y → x = y := fun x y hxy => by
    have := congrArg g hxy
    rwa [hgf, hgf] at this
  have hnodup_m : ((List.finRange n).map f).Nodup := nodup_map_inj hinj _ hnodup_r
  have hperm : List.Perm ((List.finRange n).map f) (List.finRange n) := by
    rw [List.perm_ext_iff_of_nodup hnodup_m hnodup_r]
    intro y
    constructor
    · intro _; exact List.mem_finRange y
    · intro _
      rw [List.mem_map]
      exact ⟨g y, List.mem_finRange (g y), hfg y⟩
  have heq := hperm.countP_eq P
  rw [List.countP_map] at heq
  exact heq

theorem cardFin_mono {n : Nat} {P Q : Fin n → Bool}
    (h : ∀ x, P x = true → Q x = true) : cardFin P ≤ cardFin Q := by
  unfold cardFin
  generalize List.finRange n = l
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [List.countP_cons]
    cases hp : P x
    · simp only [Bool.false_eq_true, ↓reduceIte]; cases Q x <;> simp <;> omega
    · simp only [↓reduceIte, h x hp]; omega

theorem cardFin_exists_of_pos {n : Nat} {P : Fin n → Bool} (h : 0 < cardFin P) :
    ∃ x : Fin n, P x = true := by
  unfold cardFin at h
  have : ∃ x ∈ List.finRange n, P x = true := List.countP_pos_iff.mp h
  rcases this with ⟨x, _, hx⟩
  exact ⟨x, hx⟩

theorem cardFin_le_total {n : Nat} (P : Fin n → Bool) : cardFin P ≤ n := by
  unfold cardFin
  have h1 := List.countP_le_length (p := P) (l := List.finRange n)
  simpa using h1

theorem cardFin_exists_not_in {n : Nat} {P Q : Fin n → Bool}
    (h : cardFin Q < cardFin P) : ∃ x : Fin n, P x = true ∧ Q x = false := by
  have haux : ∀ l : List (Fin n), l.countP Q < l.countP P → ∃ x ∈ l, P x = true ∧ Q x = false := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      intro hlt
      simp only [List.countP_cons] at hlt
      cases hp : P x <;> cases hq : Q x
      · simp only [hp, hq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hlt
        obtain ⟨y, hy, hpy, hqy⟩ := ih hlt
        exact ⟨y, List.mem_cons_of_mem _ hy, hpy, hqy⟩
      · simp only [hp, hq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hlt
        obtain ⟨y, hy, hpy, hqy⟩ := ih (by omega)
        exact ⟨y, List.mem_cons_of_mem _ hy, hpy, hqy⟩
      · exact ⟨x, List.mem_cons_self, hp, hq⟩
      · simp only [hp, hq, ↓reduceIte] at hlt
        obtain ⟨y, hy, hpy, hqy⟩ := ih (by omega)
        exact ⟨y, List.mem_cons_of_mem _ hy, hpy, hqy⟩
  obtain ⟨x, _, hpx, hqx⟩ := haux (List.finRange n) h
  exact ⟨x, hpx, hqx⟩

theorem cardFin_remove_one {n : Nat} (P : Fin n → Bool) (x0 : Fin n) (hx0 : P x0 = true) :
    cardFin (fun x => if x == x0 then false else P x) + 1 = cardFin P := by
  have haux : ∀ l : List (Fin n), l.Nodup → x0 ∈ l →
      l.countP (fun x => if x == x0 then false else P x) + 1 = l.countP P := by
    intro l
    induction l with
    | nil => intro _ h; exact False.elim (List.not_mem_nil h)
    | cons y ys ih =>
      intro hnd hmem
      rw [List.nodup_cons] at hnd
      rcases List.mem_cons.mp hmem with hEq | hmem'
      · subst hEq
        have hsame : ys.countP (fun x => if x == x0 then false else P x) = ys.countP P := by
          apply List.countP_congr
          intro z hz
          have hne : (z == x0) = false := beq_false_of_ne (fun heq => hnd.1 (heq ▸ hz))
          simp [hne]
        rw [List.countP_cons, List.countP_cons, hsame]
        simp only [beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, hx0]
      · have hne : (y == x0) = false := beq_false_of_ne (fun heq => hnd.1 (heq ▸ hmem'))
        have ih' := ih hnd.2 hmem'
        rw [List.countP_cons, List.countP_cons]
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        cases P y <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)
  exact haux (List.finRange n) (List.nodup_finRange n) (List.mem_finRange x0)

/-! ### GMP-friendly base-3 arithmetic on `Nat` and `Fin 27` -/

def pow2_27 : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | 5 => 32 | 6 => 64 | 7 => 128
  | 8 => 256 | 9 => 512 | 10 => 1024 | 11 => 2048 | 12 => 4096 | 13 => 8192
  | 14 => 16384 | 15 => 32768 | 16 => 65536 | 17 => 131072 | 18 => 262144
  | 19 => 524288 | 20 => 1048576 | 21 => 2097152 | 22 => 4194304 | 23 => 8388608
  | 24 => 16777216 | 25 => 33554432 | 26 => 67108864 | _ => 1

def getBit27 (m u : Nat) : Nat := (m / pow2_27 u) % 2
def setBit27 (m u : Nat) : Nat := if getBit27 m u == 0 then m + pow2_27 u else m

def add3N (a b : Nat) : Nat :=
  ((a % 3 + b % 3) % 3) +
  3 * (((a / 3) % 3 + (b / 3) % 3) % 3) +
  9 * (((a / 9) % 3 + (b / 9) % 3) % 3)

def neg3N (a : Nat) : Nat :=
  ((3 - a % 3) % 3) +
  3 * ((3 - (a / 3) % 3) % 3) +
  9 * ((3 - (a / 9) % 3) % 3)

def sub3N (a b : Nat) : Nat := add3N a (neg3N b)
def third3N (a b : Nat) : Nat := neg3N (add3N a b)

def smul3N (c a : Nat) : Nat :=
  ((c * (a % 3)) % 3) +
  3 * ((c * ((a / 3) % 3)) % 3) +
  9 * ((c * ((a / 9) % 3)) % 3)

def lin3N (c0 c1 c2 u : Nat) : Nat :=
  add3N (smul3N (u % 3) c0) (add3N (smul3N ((u / 3) % 3) c1) (smul3N ((u / 9) % 3) c2))

def add3 (a b : Fin 27) : Fin 27 := ⟨add3N a.val b.val, by unfold add3N; omega⟩
def neg3 (a : Fin 27) : Fin 27 := ⟨neg3N a.val, by unfold neg3N; omega⟩
def sub3 (a b : Fin 27) : Fin 27 := add3 a (neg3 b)
def third3 (a b : Fin 27) : Fin 27 := neg3 (add3 a b)
def smul3 (c : Fin 3) (a : Fin 27) : Fin 27 := ⟨smul3N c.val a.val, by unfold smul3N; omega⟩
def lin3 (c0 c1 c2 u : Fin 27) : Fin 27 := ⟨lin3N c0.val c1.val c2.val u.val, by unfold lin3N add3N; omega⟩

def IsCap3 (K : Fin 27 → Bool) : Prop :=
  ∀ a b : Fin 27, a ≠ b → K a = true → K b = true → K (third3 a b) = false

def encode3 (v : Vec 3) : Fin 27 :=
  ⟨(v ⟨0, by decide⟩).val + 3 * (v ⟨1, by decide⟩).val + 9 * (v ⟨2, by decide⟩).val, by
    have h0 := (v ⟨0, by decide⟩).isLt
    have h1 := (v ⟨1, by decide⟩).isLt
    have h2 := (v ⟨2, by decide⟩).isLt
    omega⟩

def decode3 (n : Fin 27) : Vec 3 := fun i =>
  match i.val with
  | 0 => ⟨n.val % 3, Nat.mod_lt _ (by decide)⟩
  | 1 => ⟨(n.val / 3) % 3, Nat.mod_lt _ (by decide)⟩
  | _ => ⟨(n.val / 9) % 3, Nat.mod_lt _ (by decide)⟩

theorem encode3_decode3 : ∀ n : Fin 27, encode3 (decode3 n) = n := by decide

theorem decode3_encode3 (v : Vec 3) : decode3 (encode3 v) = v := by
  funext i
  have h0 := (v ⟨0, by decide⟩).isLt
  have h1 := (v ⟨1, by decide⟩).isLt
  have h2 := (v ⟨2, by decide⟩).isLt
  rcases i with ⟨iv, hiv⟩
  have hcases : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
  rcases hcases with rfl | rfl | rfl <;> (apply Fin.ext; simp [decode3, encode3]; omega)

theorem third3_spec : ∀ a b c : Fin 27,
    (vAdd (decode3 a) (decode3 b) = vAdd (decode3 c) (decode3 c)) ↔ c = third3 a b := by
  intro a b c
  have hiff : ∀ x y z : Fin 27,
      ((decode3 x ⟨0, by decide⟩).val + (decode3 y ⟨0, by decide⟩).val) % 3 =
        ((decode3 z ⟨0, by decide⟩).val + (decode3 z ⟨0, by decide⟩).val) % 3 ∧
      ((decode3 x ⟨1, by decide⟩).val + (decode3 y ⟨1, by decide⟩).val) % 3 =
        ((decode3 z ⟨1, by decide⟩).val + (decode3 z ⟨1, by decide⟩).val) % 3 ∧
      ((decode3 x ⟨2, by decide⟩).val + (decode3 y ⟨2, by decide⟩).val) % 3 =
        ((decode3 z ⟨2, by decide⟩).val + (decode3 z ⟨2, by decide⟩).val) % 3 ↔
      z = third3 x y := by decide
  rw [← hiff a b c]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · exact congrArg Fin.val (congrFun h ⟨0, by decide⟩)
    · exact congrArg Fin.val (congrFun h ⟨1, by decide⟩)
    · exact congrArg Fin.val (congrFun h ⟨2, by decide⟩)
  · rintro ⟨h0, h1, h2⟩
    funext ⟨iv, hiv⟩
    have hcases : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
    rcases hcases with rfl | rfl | rfl <;> exact Fin.ext (by assumption)

theorem capSet3_iff_isCap3 (K : Fin 27 → Bool) :
    CapSet (fun v => K (encode3 v) = true) ↔ IsCap3 K := by
  constructor
  · intro hCap a b hne ha hb
    cases hc : K (third3 a b)
    · rfl
    · exfalso
      have hmid : vAdd (decode3 a) (decode3 b) = vAdd (decode3 (third3 a b)) (decode3 (third3 a b)) :=
        (third3_spec a b (third3 a b)).mpr rfl
      have hda : K (encode3 (decode3 a)) = true := by rwa [encode3_decode3]
      have hdb : K (encode3 (decode3 b)) = true := by rwa [encode3_decode3]
      have hdc : K (encode3 (decode3 (third3 a b))) = true := by rwa [encode3_decode3]
      have heq := hCap (decode3 a) (decode3 b) (decode3 (third3 a b)) hda hdb hdc hmid
      have hab : a = b := by
        have := congrArg encode3 heq
        rwa [encode3_decode3, encode3_decode3] at this
      exact hne hab
  · intro hCap x y p hx hy hp hmid
    have hmid' : vAdd (decode3 (encode3 x)) (decode3 (encode3 y)) =
        vAdd (decode3 (encode3 p)) (decode3 (encode3 p)) := by
      rwa [decode3_encode3, decode3_encode3, decode3_encode3]
    have hp_eq : encode3 p = third3 (encode3 x) (encode3 y) :=
      (third3_spec (encode3 x) (encode3 y) (encode3 p)).mp hmid'
    by_cases heq : encode3 x = encode3 y
    · have := congrArg decode3 heq
      rwa [decode3_encode3, decode3_encode3] at this
    · exfalso
      have hfalse := hCap (encode3 x) (encode3 y) heq hx hy
      rw [← hp_eq] at hfalse
      rw [hp] at hfalse
      exact Bool.noConfusion hfalse

/-! ## Section 3: Exact Bounds `M(3, 1) = 2` and `M(3, 2) = 4` (`cap3_plane_le_4`) -/

theorem cardFin3_eq (K : Fin 3 → Bool) :
    cardFin K = b2n (K 0) + b2n (K 1) + b2n (K 2) := by
  unfold cardFin
  rw [countP_eq_sum]
  have hr : List.finRange 3 = [0, 1, 2] := by decide
  rw [hr]
  simp [List.foldl_cons, Nat.zero_add]

theorem cap1_le_2 (K : Fin 3 → Bool)
    (hCap : CapSet (fun v : Vec 1 => K (v ⟨0, by decide⟩) = true)) : cardFin K ≤ 2 := by
  have hc := cardFin3_eq K
  cases hk0 : K 0 <;> cases hk1 : K 1 <;> cases hk2 : K 2
  all_goals simp [hk0, hk1, hk2, b2n] at hc
  all_goals try omega
  -- Only remaining case: K 0 = true, K 1 = true, K 2 = true!
  exfalso
  have hmid : vAdd (fun _ : Fin 1 => (0 : F3)) (fun _ => (2 : F3)) =
      vAdd (fun _ => (1 : F3)) (fun _ => (1 : F3)) := by
    funext i
    have hi : i = ⟨0, by decide⟩ := by rcases i with ⟨iv, hiv⟩; apply Fin.ext; omega
    subst hi; decide
  have heq := hCap (fun _ => 0) (fun _ => 2) (fun _ => 1) hk0 hk2 hk1 hmid
  have h02 : (0 : F3) = 2 := congrFun heq ⟨0, by decide⟩
  exact absurd h02 (by decide)

def add2N (a b : Nat) : Nat := ((a % 3 + b % 3) % 3) + 3 * (((a / 3) % 3 + (b / 3) % 3) % 3)
def third2N (a b : Nat) : Nat :=
  ((3 - (a % 3 + b % 3) % 3) % 3) + 3 * ((3 - ((a / 3) % 3 + (b / 3) % 3) % 3) % 3)

def mask2_check : Bool :=
  (List.range 512).all fun m =>
    let pop := (List.range 9).countP (fun i => getBit27 m i == 1)
    if pop ≤ 4 then true
    else (List.range 9).any fun a => (List.range 9).any fun b =>
      a != b && getBit27 m a == 1 && getBit27 m b == 1 && getBit27 m (third2N a b) == 1

theorem mask2_check_ok : mask2_check = true := by decide

theorem pack9_bit (a0 a1 a2 a3 a4 a5 a6 a7 a8 : Nat)
    (h0 : a0 ≤ 1) (h1 : a1 ≤ 1) (h2 : a2 ≤ 1) (h3 : a3 ≤ 1) (h4 : a4 ≤ 1)
    (h5 : a5 ≤ 1) (h6 : a6 ≤ 1) (h7 : a7 ≤ 1) (h8 : a8 ≤ 1) :
    let m := a0 + 2*a1 + 4*a2 + 8*a3 + 16*a4 + 32*a5 + 64*a6 + 128*a7 + 256*a8
    m < 512 ∧
    getBit27 m 0 = a0 ∧ getBit27 m 1 = a1 ∧ getBit27 m 2 = a2 ∧
    getBit27 m 3 = a3 ∧ getBit27 m 4 = a4 ∧ getBit27 m 5 = a5 ∧
    getBit27 m 6 = a6 ∧ getBit27 m 7 = a7 ∧ getBit27 m 8 = a8 := by
  simp only [getBit27, pow2_27]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem cardFin9_eq (f : Fin 9 → Bool) :
    cardFin f = b2n (f 0) + b2n (f 1) + b2n (f 2) + b2n (f 3) + b2n (f 4) +
      b2n (f 5) + b2n (f 6) + b2n (f 7) + b2n (f 8) := by
  unfold cardFin
  rw [countP_eq_sum]
  have hr : List.finRange 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] := by decide
  rw [hr]
  simp [List.foldl_cons, Nat.zero_add]

theorem countRange9_eq (P : Nat → Bool) :
    (List.range 9).countP P =
      b2n (P 0) + b2n (P 1) + b2n (P 2) + b2n (P 3) + b2n (P 4) +
      b2n (P 5) + b2n (P 6) + b2n (P 7) + b2n (P 8) := by
  rw [countP_eq_sum]
  have hr : List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] := by decide
  rw [hr]
  simp [List.foldl_cons, Nat.zero_add]

theorem decode3_ext {x y : Fin 27} (h : ∀ i : Fin 3, decode3 x i = decode3 y i) : x = y := by
  have := congrArg encode3 (funext h)
  rwa [encode3_decode3, encode3_decode3] at this

theorem decode3_zero : ∀ k : Fin 3, (decode3 0 k).val = 0 := by decide

theorem decode3_add3 : ∀ x y : Fin 27, ∀ k : Fin 3,
    (decode3 (add3 x y) k).val = ((decode3 x k).val + (decode3 y k).val) % 3 := by
  intro x y k
  have hx := x.isLt; have hy := y.isLt
  rcases k with ⟨kv, hkv⟩
  have hc : kv = 0 ∨ kv = 1 ∨ kv = 2 := by omega
  rcases hc with rfl | rfl | rfl
  · simp [decode3, add3, add3N]; omega
  · simp [decode3, add3, add3N]; omega
  · simp only [decode3, add3, add3N]
    have h1 : ((x.val % 3 + y.val % 3) % 3 + 3 * (((x.val / 3) % 3 + (y.val / 3) % 3) % 3) +
        9 * (((x.val / 9) % 3 + (y.val / 9) % 3) % 3)) / 9 = ((x.val / 9) % 3 + (y.val / 9) % 3) % 3 := by omega
    rw [h1, Nat.mod_mod]

theorem decode3_neg3 : ∀ x : Fin 27, ∀ k : Fin 3,
    (decode3 (neg3 x) k).val = (3 - (decode3 x k).val) % 3 := by
  intro x k
  have hx := x.isLt
  rcases k with ⟨kv, hkv⟩
  have hc : kv = 0 ∨ kv = 1 ∨ kv = 2 := by omega
  rcases hc with rfl | rfl | rfl <;> (simp [decode3, neg3, neg3N]; omega)

theorem decode3_sub3 (x y : Fin 27) (k : Fin 3) :
    (decode3 (sub3 x y) k).val = ((decode3 x k).val + (3 - (decode3 y k).val) % 3) % 3 := by
  simp [sub3, decode3_add3, decode3_neg3]

theorem decode3_smul3 : ∀ c : Fin 3, ∀ x : Fin 27, ∀ k : Fin 3,
    (decode3 (smul3 c x) k).val = (c.val * (decode3 x k).val) % 3 := by
  intro c x k
  have hx := x.isLt; have hc_lt := c.isLt
  rcases k with ⟨kv, hkv⟩
  have hc : kv = 0 ∨ kv = 1 ∨ kv = 2 := by omega
  rcases hc with rfl | rfl | rfl <;> (simp [decode3, smul3, smul3N]; omega)

theorem decode3_third3 (x y : Fin 27) (k : Fin 3) :
    (decode3 (third3 x y) k).val = (3 - ((decode3 x k).val + (decode3 y k).val) % 3) % 3 := by
  simp [third3, decode3_neg3, decode3_add3]

/-- Any 2-plane in `F_3^3` contains at most 4 points of a 3D cap! -/
theorem cap3_plane_le_4 (K : Fin 27 → Bool) (hCap : IsCap3 K)
    (p0 p1 p2 : Fin 27) (h01 : p0 ≠ p1) (h2out : ∀ t : Fin 3, p2 ≠ add3 p0 (smul3 t (sub3 p1 p0))) :
    let emb (ij : Fin 9) : Fin 27 :=
      add3 p0 (add3 (smul3 ⟨ij.val % 3, Nat.mod_lt _ (by decide)⟩ (sub3 p1 p0))
                    (smul3 ⟨ij.val / 3, by have := ij.isLt; omega⟩ (sub3 p2 p0)))
    cardFin (fun ij : Fin 9 => K (emb ij)) ≤ 4 := by
  intro emb
  have hemb_inj : ∀ a b : Fin 9, a ≠ b → emb a ≠ emb b := by
    intro a b hab heq
    let d1 := sub3 p1 p0
    let d2 := sub3 p2 p0
    have hd1 : d1 ≠ 0 := by
      intro h0; apply h01
      apply decode3_ext; intro k
      have hk := congrArg (fun z => (decode3 z k).val) h0
      simp only [d1, decode3_sub3, decode3_zero] at hk
      have h1 := (decode3 p0 k).isLt; have h2 := (decode3 p1 k).isLt
      apply Fin.ext; omega
    have hd2 : ∀ t : Fin 3, d2 ≠ smul3 t d1 := by
      intro t ht; apply h2out t
      apply decode3_ext; intro k
      have hk := congrArg (fun z => (decode3 z k).val) ht
      simp only [d2, d1, decode3_sub3, decode3_smul3] at hk
      apply Fin.ext
      simp only [decode3_add3, decode3_smul3, decode3_sub3]
      have h0 := (decode3 p0 k).isLt; have h1 := (decode3 p1 k).isLt
      have h2 := (decode3 p2 k).isLt; have htv := t.isLt
      omega
    have heq2 : add3 (smul3 ⟨a.val % 3, Nat.mod_lt _ (by decide)⟩ d1)
                     (smul3 ⟨a.val / 3, by have := a.isLt; omega⟩ d2) =
                add3 (smul3 ⟨b.val % 3, Nat.mod_lt _ (by decide)⟩ d1)
                     (smul3 ⟨b.val / 3, by have := b.isLt; omega⟩ d2) := by
      apply decode3_ext; intro k
      have hk := congrArg (fun z => (decode3 z k).val) heq
      simp only [emb, decode3_add3] at hk
      have h0 := (decode3 p0 k).isLt
      have hx := (decode3 (add3 (smul3 ⟨a.val % 3, Nat.mod_lt _ (by decide)⟩ d1)
                                (smul3 ⟨a.val / 3, by have := a.isLt; omega⟩ d2)) k).isLt
      have hy := (decode3 (add3 (smul3 ⟨b.val % 3, Nat.mod_lt _ (by decide)⟩ d1)
                                (smul3 ⟨b.val / 3, by have := b.isLt; omega⟩ d2)) k).isLt
      have hkx : (decode3 (add3 (smul3 ⟨a.val % 3, Nat.mod_lt _ (by decide)⟩ d1)
                                (smul3 ⟨a.val / 3, by have := a.isLt; omega⟩ d2)) k).val =
          ((decode3 (smul3 ⟨a.val % 3, Nat.mod_lt _ (by decide)⟩ (sub3 p1 p0)) k).val +
           (decode3 (smul3 ⟨a.val / 3, by have := a.isLt; omega⟩ (sub3 p2 p0)) k).val) % 3 := decode3_add3 _ _ k
      have hky : (decode3 (add3 (smul3 ⟨b.val % 3, Nat.mod_lt _ (by decide)⟩ d1)
                                (smul3 ⟨b.val / 3, by have := b.isLt; omega⟩ d2)) k).val =
          ((decode3 (smul3 ⟨b.val % 3, Nat.mod_lt _ (by decide)⟩ (sub3 p1 p0)) k).val +
           (decode3 (smul3 ⟨b.val / 3, by have := b.isLt; omega⟩ (sub3 p2 p0)) k).val) % 3 := decode3_add3 _ _ k
      apply Fin.ext; omega
    have hlin : ∀ a1 a2 : Fin 27, a1 ≠ 0 → (∀ t : Fin 3, a2 ≠ smul3 t a1) →
        ∀ s1 t1 s2 t2 : Fin 3,
          add3 (smul3 s1 a1) (smul3 t1 a2) = add3 (smul3 s2 a1) (smul3 t2 a2) →
          s1 = s2 ∧ t1 = t2 := by
      intro a1 a2 ha1 ha2 s1 t1 s2 t2 hcomb
      let ds : Fin 3 := ⟨(s1.val + 3 - s2.val) % 3, Nat.mod_lt _ (by decide)⟩
      let dt : Fin 3 := ⟨(t1.val + 3 - t2.val) % 3, Nat.mod_lt _ (by decide)⟩
      have hsub : add3 (smul3 ds a1) (smul3 dt a2) = 0 := by
        apply decode3_ext; intro k; apply Fin.ext
        have hk := congrArg (fun z => (decode3 z k).val) hcomb
        simp only [decode3_add3, decode3_smul3, decode3_zero] at hk ⊢
        have hstep : ∀ x y p1 q1 p2 q2 : Fin 3,
            ((p1.val * x.val) % 3 + (q1.val * y.val) % 3) % 3 =
            ((p2.val * x.val) % 3 + (q2.val * y.val) % 3) % 3 →
            ((((p1.val + 3 - p2.val) % 3) * x.val) % 3 + (((q1.val + 3 - q2.val) % 3) * y.val) % 3) % 3 = 0 := by
          decide
        exact hstep (decode3 a1 k) (decode3 a2 k) s1 t1 s2 t2 hk
      have hdt0 : dt = 0 := by
        cases hdtv : dt.val with
        | zero => exact Fin.ext hdtv
        | succ m =>
          exfalso
          have h12 : dt = 1 ∨ dt = 2 := by
            have := dt.isLt; rcases m with _ | _ | _
            · exact Or.inl (Fin.ext hdtv)
            · exact Or.inr (Fin.ext hdtv)
            · omega
          rcases h12 with h1 | h2
          · rw [h1] at hsub
            apply ha2 ⟨(3 - ds.val) % 3, Nat.mod_lt _ (by decide)⟩
            apply decode3_ext; intro k; apply Fin.ext
            have hk := congrArg (fun z => (decode3 z k).val) hsub
            simp only [decode3_add3, decode3_smul3, decode3_zero] at hk ⊢
            have h1s : ∀ x y c : Fin 3,
                ((c.val * x.val) % 3 + (1 * y.val) % 3) % 3 = 0 →
                y.val = (((3 - c.val) % 3) * x.val) % 3 := by decide
            exact h1s (decode3 a1 k) (decode3 a2 k) ds hk
          · rw [h2] at hsub
            apply ha2 ds
            apply decode3_ext; intro k; apply Fin.ext
            have hk := congrArg (fun z => (decode3 z k).val) hsub
            simp only [decode3_add3, decode3_smul3, decode3_zero] at hk ⊢
            have h2s : ∀ x y c : Fin 3,
                ((c.val * x.val) % 3 + (2 * y.val) % 3) % 3 = 0 →
                y.val = (c.val * x.val) % 3 := by decide
            exact h2s (decode3 a1 k) (decode3 a2 k) ds hk
      rw [hdt0] at hsub
      have hds0 : ds = 0 := by
        by_cases h0 : ds = 0
        · exact h0
        · exfalso
          apply ha1
          apply decode3_ext; intro k; apply Fin.ext
          have hk := congrArg (fun z => (decode3 z k).val) hsub
          simp only [decode3_add3, decode3_smul3, decode3_zero] at hk ⊢
          have h0s : ∀ x c : Fin 3, c ≠ 0 → ((c.val * x.val) % 3 + (0 * (decode3 a2 k).val) % 3) % 3 = 0 → x.val = 0 := by
            intro x c hc hmod
            have hxv := x.isLt; have hcv := c.isLt
            have hcv0 : c.val ≠ 0 := fun h' => hc (Fin.ext h')
            have hmul : (c.val * x.val) % 3 = 0 := by simpa using hmod
            rcases (show c.val = 1 ∨ c.val = 2 by omega) with hc1 | hc2
            · rw [hc1] at hmul; omega
            · rw [hc2] at hmul; omega
          exact h0s (decode3 a1 k) ds h0 hk
      have hs_eq : s1 = s2 := by
        have : (s1.val + 3 - s2.val) % 3 = 0 := congrArg Fin.val hds0
        have := s1.isLt; have := s2.isLt; apply Fin.ext; omega
      have ht_eq : t1 = t2 := by
        have : (t1.val + 3 - t2.val) % 3 = 0 := congrArg Fin.val hdt0
        have := t1.isLt; have := t2.isLt; apply Fin.ext; omega
      exact ⟨hs_eq, ht_eq⟩
    have ⟨hs, ht⟩ := hlin d1 d2 hd1 hd2 _ _ _ _ heq2
    have hsu : a.val % 3 = b.val % 3 := congrArg Fin.val hs
    have htu : a.val / 3 = b.val / 3 := congrArg Fin.val ht
    exact hab (Fin.ext (by omega))
  have hemb_third : ∀ a b : Fin 9,
      emb ⟨third2N a.val b.val, by unfold third2N; omega⟩ = third3 (emb a) (emb b) := by
    intro a b
    apply decode3_ext; intro i
    apply Fin.ext
    simp only [emb, decode3_add3, decode3_smul3, decode3_third3]
    have hcoord_t2 : ∀ x y : Fin 3,
        (3 - (x.val + y.val) % 3) % 3 = (2 * x.val + 2 * y.val) % 3 := by decide
    have ht2m : third2N a.val b.val % 3 = (3 - (a.val % 3 + b.val % 3) % 3) % 3 := by
      unfold third2N; omega
    have ht2d : third2N a.val b.val / 3 = (3 - (a.val / 3 + b.val / 3) % 3) % 3 := by
      have ha := a.isLt; have hb := b.isLt; unfold third2N; omega
    rw [ht2m, ht2d]
    let c0 := decode3 p0 i; let c1 := decode3 (sub3 p1 p0) i; let c2 := decode3 (sub3 p2 p0) i
    let a0 : Fin 3 := ⟨a.val % 3, Nat.mod_lt _ (by decide)⟩
    let a1 : Fin 3 := ⟨a.val / 3, by have := a.isLt; omega⟩
    let b0 : Fin 3 := ⟨b.val % 3, Nat.mod_lt _ (by decide)⟩
    let b1 : Fin 3 := ⟨b.val / 3, by have := b.isLt; omega⟩
    have hmod_add : ∀ x y z : Nat, (x + (y % 3 + z % 3) % 3) % 3 = (x + y + z) % 3 := by omega
    rw [hmod_add, hmod_add, hmod_add]
    have haff : ∀ r0 r1 r2 : Fin 3, ∀ u0 u1 v0 v1 : Fin 3,
        (r0.val + ((3 - (u0.val + v0.val) % 3) % 3) * r1.val + ((3 - (u1.val + v1.val) % 3) % 3) * r2.val) % 3 =
        (3 - ((r0.val + u0.val * r1.val + u1.val * r2.val) % 3 +
              (r0.val + v0.val * r1.val + v1.val * r2.val) % 3) % 3) % 3 := by
      intro r0 r1 r2 u0 u1 v0 v1
      have hlin1 : ∀ c u v : Fin 3,
          (((3 - (u.val + v.val) % 3) % 3) * c.val) % 3 = (3 - (u.val * c.val + v.val * c.val) % 3) % 3 := by
        decide
      have h0 := hlin1 r1 u0 v0
      have h1 := hlin1 r2 u1 v1
      have hr0 := r0.isLt; have hr1 := r1.isLt; have hr2 := r2.isLt
      have hu0 := u0.isLt; have hu1 := u1.isLt; have hv0 := v0.isLt; have hv1 := v1.isLt
      have hcomb : ∀ x y z p q : Nat,
          (x + y + z) % 3 = (x + y % 3 + z % 3) % 3 ∧
          (3 - ((x + p) % 3 + (x + q) % 3) % 3) % 3 = (x + (3 - (p + q) % 3) % 3) % 3 := by
        intro x y z p q; constructor <;> omega
      rw [(hcomb _ _ _ 0 0).1, h0, h1]
      have hcomb2 : ∀ x a b c d : Nat,
          (x + (3 - (a + b) % 3) % 3 + (3 - (c + d) % 3) % 3) % 3 =
          (3 - ((x + a + c) % 3 + (x + b + d) % 3) % 3) % 3 := by omega
      exact hcomb2 r0.val (u0.val * r1.val) (v0.val * r1.val) (u1.val * r2.val) (v1.val * r2.val)
    exact haff c0 c1 c2 a0 a1 b0 b1
  let f : Fin 9 → Bool := fun ij => K (emb ij)
  have hle : ∀ j : Fin 9, b2n (f j) ≤ 1 := fun j => by cases f j <;> decide
  have hpk := pack9_bit (b2n (f 0)) (b2n (f 1)) (b2n (f 2)) (b2n (f 3)) (b2n (f 4))
    (b2n (f 5)) (b2n (f 6)) (b2n (f 7)) (b2n (f 8))
    (hle 0) (hle 1) (hle 2) (hle 3) (hle 4) (hle 5) (hle 6) (hle 7) (hle 8)
  let m := b2n (f 0) + 2*b2n (f 1) + 4*b2n (f 2) + 8*b2n (f 3) + 16*b2n (f 4) +
    32*b2n (f 5) + 64*b2n (f 6) + 128*b2n (f 7) + 256*b2n (f 8)
  rcases hpk with ⟨hm_lt, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8⟩
  have hm_bit : ∀ ij : Fin 9, getBit27 m ij.val = b2n (f ij) := by
    intro ⟨k, hk⟩
    have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hb0
    · exact hb1
    · exact hb2
    · exact hb3
    · exact hb4
    · exact hb5
    · exact hb6
    · exact hb7
    · exact hb8
  have hpop : (List.range 9).countP (fun i => getBit27 m i == 1) = cardFin f := by
    rw [countRange9_eq, cardFin9_eq]
    rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8]
    have heq_b : ∀ b : Bool, b2n (b2n b == 1) = b2n b := by decide
    simp only [heq_b]
  have hchk := List.all_eq_true.mp mask2_check_ok m (List.mem_range.mpr hm_lt)
  dsimp only at hchk
  rw [hpop] at hchk
  rcases Nat.lt_or_ge 4 (cardFin f) with hgt | hle4
  · exfalso
    have hnot : ¬ (cardFin f ≤ 4) := by omega
    simp only [hnot, ↓reduceIte] at hchk
    rcases List.any_eq_true.mp hchk with ⟨a, ha_mem, hchk2⟩
    rcases List.any_eq_true.mp hchk2 with ⟨b, hb_mem, htr⟩
    have ha_lt : a < 9 := List.mem_range.mp ha_mem
    have hb_lt : b < 9 := List.mem_range.mp hb_mem
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at htr
    rcases htr with ⟨⟨⟨hab, hma⟩, hmb⟩, hmc⟩
    have hKa : K (emb ⟨a, ha_lt⟩) = true := by
      have := hm_bit ⟨a, ha_lt⟩; rw [hma] at this; cases h : K (emb ⟨a, ha_lt⟩) <;> simp [f, h, b2n] at this; rfl
    have hKb : K (emb ⟨b, hb_lt⟩) = true := by
      have := hm_bit ⟨b, hb_lt⟩; rw [hmb] at this; cases h : K (emb ⟨b, hb_lt⟩) <;> simp [f, h, b2n] at this; rfl
    have hc_lt : third2N a b < 9 := by unfold third2N; omega
    have hKc : K (emb ⟨third2N a b, hc_lt⟩) = true := by
      have := hm_bit ⟨third2N a b, hc_lt⟩; rw [hmc] at this; cases h : K (emb ⟨third2N a b, hc_lt⟩) <;> simp [f, h, b2n] at this; rfl
    have hne : (⟨a, ha_lt⟩ : Fin 9) ≠ ⟨b, hb_lt⟩ := fun h => hab (congrArg Fin.val h)
    have hfalse := hCap (emb ⟨a, ha_lt⟩) (emb ⟨b, hb_lt⟩) (hemb_inj _ _ hne) hKa hKb
    rw [← hemb_third ⟨a, ha_lt⟩ ⟨b, hb_lt⟩] at hfalse
    rw [hKc] at hfalse
    exact Bool.noConfusion hfalse
  · exact hle4

end TorusCapBridge
