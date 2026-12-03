import LeanLRAT

/-!
# Order-32 Non-Abelian 3-AP & 4-AP Isospectral Splitting Definitions & LRAT Bridge

Zero-Mathlib Lean 4.35.0 formalization (zero `sorry`, zero `native_decide`) proving:
- Group axioms for all 14 featured order-32 groups (including all 7 Abelian order-32 groups).
- Left-translation symmetry reduction (`0 ∈ S` for any nonempty 3-AP-free or 4-AP-free subset).
- Soundness bridge from `LeanLRAT.checkLRAT` (with `0 ∈ S` + Sinz sequential counters on `1..31`)
  directly to `Upper3_32` and `Upper4_32`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 1000000

namespace NonAbelianOrder32

/-- Packed 5120-bit Cayley table for an order-32 group: entry `(a, b)` lives in bits `[5*(32*a+b) .. +4]`. -/
abbrev Table32 := Nat

def mul32 (T : Table32) (a b : Nat) : Nat := (T >>> (5 * (32 * a + b))) &&& 31

private theorem mul32_lt32 (T : Table32) (a b : Nat) : mul32 T a b < 32 := by
  unfold mul32
  have h : (T >>> (5 * (32 * a + b))) &&& 31 = (T >>> (5 * (32 * a + b))) % 32 := by
    simpa [Nat.and_two_pow_sub_one_eq_mod] using Nat.and_two_pow_sub_one_eq_mod (T >>> (5 * (32 * a + b))) 5
  rw [h]
  exact Nat.mod_lt _ (by omega)

structure IsGroup32 (T : Table32) : Prop where
  closed : ∀ a < 32, ∀ b < 32, mul32 T a b < 32
  id_left : ∀ a < 32, mul32 T 0 a = a
  id_right : ∀ a < 32, mul32 T a 0 = a
  inv_left : ∀ a < 32, ∃ b < 32, mul32 T b a = 0
  assoc : ∀ a < 32, ∀ b < 32, ∀ c < 32, mul32 T (mul32 T a b) c = mul32 T a (mul32 T b c)

def IsAbelian32 (T : Table32) : Prop :=
  ∀ a < 32, ∀ b < 32, mul32 T a b = mul32 T b a

def checkGroup32 (T : Table32) : Bool :=
  (List.range 32).all (fun a =>
    (mul32 T 0 a == a) &&
    (mul32 T a 0 == a) &&
    ((List.range 32).any (fun b => mul32 T b a == 0)) &&
    ((List.range 32).all (fun b =>
      let ab := mul32 T a b
      (List.range 32).all (fun c =>
        mul32 T ab c == mul32 T a (mul32 T b c)))))

theorem checkGroup32_sound (T : Table32) (h : checkGroup32 T = true) : IsGroup32 T := by
  unfold checkGroup32 at h
  rw [List.all_eq_true] at h
  refine ⟨fun a _ b _ => mul32_lt32 T a b, ?_, ?_, ?_, ?_⟩
  · intro a ha
    have h1 := h a (List.mem_range.mpr ha)
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    exact h1.1.1.1
  · intro a ha
    have h1 := h a (List.mem_range.mpr ha)
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    exact h1.1.1.2
  · intro a ha
    have h1 := h a (List.mem_range.mpr ha)
    simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h1
    obtain ⟨b, hb, hba⟩ := h1.1.2
    exact ⟨b, List.mem_range.mp hb, hba⟩
  · intro a ha b hb c hc
    have h1 := h a (List.mem_range.mpr ha)
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h1
    exact h1.2 b (List.mem_range.mpr hb) c (List.mem_range.mpr hc)

def checkAbelian32 (T : Table32) : Bool :=
  (List.range 32).all (fun a => (List.range 32).all (fun b => mul32 T a b == mul32 T b a))

theorem checkAbelian32_sound (T : Table32) (h : checkAbelian32 T = true) : IsAbelian32 T := by
  unfold checkAbelian32 at h
  simp only [List.all_eq_true, beq_iff_eq] at h
  intro a ha b hb
  exact h a (List.mem_range.mpr ha) b (List.mem_range.mpr hb)

def elemOrderAux (T : Table32) (x : Nat) : Nat → Nat → Nat
  | 0, _ => 32
  | fuel + 1, cur => if cur == 0 then 31 - fuel else elemOrderAux T x fuel (mul32 T cur x)

def elemOrder32 (T : Table32) (x : Nat) : Nat :=
  if x == 0 then 1 else elemOrderAux T x 31 x

def countOrder32 (T : Table32) (ord : Nat) : Nat :=
  ((List.range 32).filter (fun x => elemOrder32 T x == ord)).length

def orderProfile32 (T : Table32) : List Nat :=
  [countOrder32 T 1, countOrder32 T 2, countOrder32 T 4, countOrder32 T 8, countOrder32 T 16, countOrder32 T 32]

def AP3Free32 (T : Table32) (S : Nat → Bool) : Prop :=
  ∀ a < 32, ∀ g < 32,
    a ≠ mul32 T a g → a ≠ mul32 T (mul32 T a g) g → mul32 T a g ≠ mul32 T (mul32 T a g) g →
    ¬ (S a = true ∧ S (mul32 T a g) = true ∧ S (mul32 T (mul32 T a g) g) = true)

def AP4Free32 (T : Table32) (S : Nat → Bool) : Prop :=
  ∀ a < 32, ∀ g < 32,
    a ≠ mul32 T a g →
    a ≠ mul32 T (mul32 T a g) g →
    a ≠ mul32 T (mul32 T (mul32 T a g) g) g →
    mul32 T a g ≠ mul32 T (mul32 T a g) g →
    mul32 T a g ≠ mul32 T (mul32 T (mul32 T a g) g) g →
    mul32 T (mul32 T a g) g ≠ mul32 T (mul32 T (mul32 T a g) g) g →
    ¬ (S a = true ∧ S (mul32 T a g) = true ∧ S (mul32 T (mul32 T a g) g) = true ∧ S (mul32 T (mul32 T (mul32 T a g) g) g) = true)

def Card32 (S : Nat → Bool) : Nat := ((List.range 32).filter S).length

def Upper3_32 (T : Table32) (k : Nat) : Prop :=
  ∀ S : Nat → Bool, AP3Free32 T S → Card32 S ≤ k

def Upper4_32 (T : Table32) (k : Nat) : Prop :=
  ∀ S : Nat → Bool, AP4Free32 T S → Card32 S ≤ k

def ExactAlpha3_32 (T : Table32) (k : Nat) : Prop :=
  (∃ S : Nat → Bool, AP3Free32 T S ∧ Card32 S = k) ∧ Upper3_32 T k

def ExactAlpha4_32 (T : Table32) (k : Nat) : Prop :=
  (∃ S : Nat → Bool, AP4Free32 T S ∧ Card32 S = k) ∧ Upper4_32 T k

def memList32 (W : List Nat) (x : Nat) : Bool := W.any (fun y => y == x)

def checkAP3Witness32 (T : Table32) (W : List Nat) (k : Nat) : Bool :=
  (Card32 (memList32 W) == k) &&
  (List.range 32).all (fun a =>
    if !memList32 W a then true else
    (List.range 32).all (fun g =>
      let t1 := mul32 T a g
      let t2 := mul32 T t1 g
      if (a != t1) && (a != t2) && (t1 != t2) then
        !(memList32 W t1 && memList32 W t2)
      else true))

theorem checkAP3Witness32_sound (T : Table32) (W : List Nat) (k : Nat)
    (h : checkAP3Witness32 T W k = true) :
    ∃ S : Nat → Bool, AP3Free32 T S ∧ Card32 S = k := by
  unfold checkAP3Witness32 at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  refine ⟨memList32 W, ?_, h.1⟩
  intro a ha g hg d01 d02 d12 ⟨h0, h1, h2⟩
  have hrow := h.2 a (List.mem_range.mpr ha)
  simp only [h0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hrow
  have hcell := hrow g (List.mem_range.mpr hg)
  simp [bne_iff_ne, d01, d02, d12, h1, h2] at hcell

def checkAP4Witness32 (T : Table32) (W : List Nat) (k : Nat) : Bool :=
  (Card32 (memList32 W) == k) &&
  (List.range 32).all (fun a =>
    if !memList32 W a then true else
    (List.range 32).all (fun g =>
      let t1 := mul32 T a g
      let t2 := mul32 T t1 g
      let t3 := mul32 T t2 g
      if (a != t1) && (a != t2) && (a != t3) && (t1 != t2) && (t1 != t3) && (t2 != t3) then
        !(memList32 W t1 && memList32 W t2 && memList32 W t3)
      else true))

theorem checkAP4Witness32_sound (T : Table32) (W : List Nat) (k : Nat)
    (h : checkAP4Witness32 T W k = true) :
    ∃ S : Nat → Bool, AP4Free32 T S ∧ Card32 S = k := by
  unfold checkAP4Witness32 at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  refine ⟨memList32 W, ?_, h.1⟩
  intro a ha g hg d01 d02 d03 d12 d13 d23 ⟨h0, h1, h2, h3⟩
  have hrow := h.2 a (List.mem_range.mpr ha)
  simp only [h0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hrow
  have hcell := hrow g (List.mem_range.mpr hg)
  simp [bne_iff_ne, d01, d02, d03, d12, d13, d23, h1, h2, h3] at hcell

/-! ### Left-Translation Symmetry (`0 ∈ S`) for Any Order-32 Group -/

private theorem group32_inv_right {T : Table32} (hG : IsGroup32 T) {a b : Nat}
    (ha : a < 32) (hb : b < 32) (hba : mul32 T b a = 0) : mul32 T a b = 0 := by
  obtain ⟨c, hc, hcb⟩ := hG.inv_left b hb
  have hab : mul32 T a b < 32 := hG.closed a ha b hb
  have h1 : mul32 T c (mul32 T b a) = a := by rw [← hG.assoc c hc b hb a ha, hcb, hG.id_left a ha]
  rw [hba, hG.id_right c hc] at h1
  subst h1
  exact hcb

private theorem filter_length_bij32 (f g : Nat → Nat) (p q : Nat → Bool)
    (hf : ∀ x < 32, f x < 32 ∧ g (f x) = x)
    (hg : ∀ y < 32, g y < 32 ∧ f (g y) = y)
    (hpq : ∀ x < 32, q (f x) = p x) :
    ((List.range 32).filter p).length = ((List.range 32).filter q).length := by
  have hperm : (((List.range 32).filter p).map f).Perm ((List.range 32).filter q) := by
    have hnd1 : (((List.range 32).filter p).map f).Nodup := by
      have hnd0 : ((List.range 32).filter p).Nodup := List.nodup_range.sublist List.filter_sublist
      have hinj : ∀ a ∈ (List.range 32).filter p, ∀ b ∈ (List.range 32).filter p, f a = f b → a = b := by
        intro a ha b hb hab
        have ha' : a < 32 := List.mem_range.mp (List.mem_filter.mp ha).1
        have hb' : b < 32 := List.mem_range.mp (List.mem_filter.mp hb).1
        have := congrArg g hab
        rwa [(hf a ha').2, (hf b hb').2] at this
      have hgen : ∀ L : List Nat, L.Nodup → (∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b) → (L.map f).Nodup := by
        intro L
        induction L with
        | nil => intro _ _; exact List.nodup_nil
        | cons z zs ih =>
          intro hnd hi
          rw [List.nodup_cons] at hnd
          rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih hnd.2 (fun a ha b hb => hi a (List.mem_cons_of_mem z ha) b (List.mem_cons_of_mem z hb))⟩
          intro hm
          obtain ⟨y, hy, heq⟩ := List.mem_map.mp hm
          have := hi y (List.mem_cons_of_mem z hy) z List.mem_cons_self heq
          subst this; exact hnd.1 hy
      exact hgen _ hnd0 hinj
    have hnd2 : ((List.range 32).filter q).Nodup := List.nodup_range.sublist List.filter_sublist
    rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
    intro y
    simp only [List.mem_map, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨x, ⟨hx, hpx⟩, rfl⟩
      exact ⟨(hf x hx).1, by rw [hpq x hx, hpx]⟩
    · rintro ⟨hy, hqy⟩
      refine ⟨g y, ⟨(hg y hy).1, ?_⟩, (hg y hy).2⟩
      rw [← hpq (g y) (hg y hy).1, (hg y hy).2]; exact hqy
  rw [← hperm.length_eq, List.length_map]

theorem exists_zero_mem_ap3 {T : Table32} (hG : IsGroup32 T) {S : Nat → Bool}
    (hfree : AP3Free32 T S) (hpos : 0 < Card32 S) :
    ∃ S' : Nat → Bool, S' 0 = true ∧ AP3Free32 T S' ∧ Card32 S' = Card32 S := by
  have hne : ((List.range 32).filter S) ≠ [] := by
    intro h; unfold Card32 at hpos; rw [h] at hpos; simp at hpos
  obtain ⟨a, ha_mem⟩ := List.exists_mem_of_ne_nil _ hne
  rw [List.mem_filter, List.mem_range] at ha_mem
  obtain ⟨ha32, hSa⟩ := ha_mem
  obtain ⟨ainv, hainv32, hmulL⟩ := hG.inv_left a ha32
  have hmulR : mul32 T a ainv = 0 := group32_inv_right hG ha32 hainv32 hmulL
  let S' : Nat → Bool := fun x => S (mul32 T a x)
  have h0 : S' 0 = true := by dsimp only [S']; rw [hG.id_right a ha32]; exact hSa
  have hfree' : AP3Free32 T S' := by
    intro x hx g hg d01 d02 d12 ⟨hx0, hx1, hx2⟩
    let x' := mul32 T a x
    have hx'32 : x' < 32 := hG.closed a ha32 x hx
    have ht1 : mul32 T x' g = mul32 T a (mul32 T x g) := hG.assoc a ha32 x hx g hg
    have ht2 : mul32 T (mul32 T x' g) g = mul32 T a (mul32 T (mul32 T x g) g) := by
      rw [ht1, hG.assoc a ha32 (mul32 T x g) (hG.closed x hx g hg) g hg]
    have hinj : ∀ u v, u < 32 → v < 32 → mul32 T a u = mul32 T a v → u = v := by
      intro u v hu hv heq
      have h1 := congrArg (mul32 T ainv) heq
      rw [← hG.assoc ainv hainv32 a ha32 u hu, ← hG.assoc ainv hainv32 a ha32 v hv,
          hmulL, hG.id_left u hu, hG.id_left v hv] at h1
      exact h1
    have hxg32 := hG.closed x hx g hg
    have hxgg32 := hG.closed (mul32 T x g) hxg32 g hg
    apply hfree x' hx'32 g hg
    · intro h; rw [ht1] at h; exact d01 (hinj x (mul32 T x g) hx hxg32 h)
    · intro h; rw [ht2] at h; exact d02 (hinj x (mul32 T (mul32 T x g) g) hx hxgg32 h)
    · intro h; rw [ht2, ht1] at h; exact d12 (hinj (mul32 T x g) (mul32 T (mul32 T x g) g) hxg32 hxgg32 h)
    · rw [ht2, ht1]; exact ⟨hx0, hx1, hx2⟩
  have hcard : Card32 S' = Card32 S := by
    unfold Card32
    exact filter_length_bij32 (fun x => mul32 T a x) (fun y => mul32 T ainv y) S' S
      (fun x hx => ⟨hG.closed a ha32 x hx, by rw [← hG.assoc ainv hainv32 a ha32 x hx, hmulL, hG.id_left x hx]⟩)
      (fun y hy => ⟨hG.closed ainv hainv32 y hy, by rw [← hG.assoc a ha32 ainv hainv32 y hy, hmulR, hG.id_left y hy]⟩)
      (fun _ _ => rfl)
  exact ⟨S', h0, hfree', hcard⟩

theorem exists_zero_mem_ap4 {T : Table32} (hG : IsGroup32 T) {S : Nat → Bool}
    (hfree : AP4Free32 T S) (hpos : 0 < Card32 S) :
    ∃ S' : Nat → Bool, S' 0 = true ∧ AP4Free32 T S' ∧ Card32 S' = Card32 S := by
  have hne : ((List.range 32).filter S) ≠ [] := by
    intro h; unfold Card32 at hpos; rw [h] at hpos; simp at hpos
  obtain ⟨a, ha_mem⟩ := List.exists_mem_of_ne_nil _ hne
  rw [List.mem_filter, List.mem_range] at ha_mem
  obtain ⟨ha32, hSa⟩ := ha_mem
  obtain ⟨ainv, hainv32, hmulL⟩ := hG.inv_left a ha32
  have hmulR : mul32 T a ainv = 0 := group32_inv_right hG ha32 hainv32 hmulL
  let S' : Nat → Bool := fun x => S (mul32 T a x)
  have h0 : S' 0 = true := by dsimp only [S']; rw [hG.id_right a ha32]; exact hSa
  have hfree' : AP4Free32 T S' := by
    intro x hx g hg d01 d02 d03 d12 d13 d23 ⟨hx0, hx1, hx2, hx3⟩
    let x' := mul32 T a x
    have hx'32 : x' < 32 := hG.closed a ha32 x hx
    have hxg32 := hG.closed x hx g hg
    have hxgg32 := hG.closed (mul32 T x g) hxg32 g hg
    have hxggg32 := hG.closed (mul32 T (mul32 T x g) g) hxgg32 g hg
    have ht1 : mul32 T x' g = mul32 T a (mul32 T x g) := hG.assoc a ha32 x hx g hg
    have ht2 : mul32 T (mul32 T x' g) g = mul32 T a (mul32 T (mul32 T x g) g) := by
      rw [ht1, hG.assoc a ha32 _ hxg32 g hg]
    have ht3 : mul32 T (mul32 T (mul32 T x' g) g) g = mul32 T a (mul32 T (mul32 T (mul32 T x g) g) g) := by
      rw [ht2, hG.assoc a ha32 _ hxgg32 g hg]
    have hinj : ∀ u v, u < 32 → v < 32 → mul32 T a u = mul32 T a v → u = v := by
      intro u v hu hv heq
      have h1 := congrArg (mul32 T ainv) heq
      rw [← hG.assoc ainv hainv32 a ha32 u hu, ← hG.assoc ainv hainv32 a ha32 v hv,
          hmulL, hG.id_left u hu, hG.id_left v hv] at h1
      exact h1
    apply hfree x' hx'32 g hg
    · intro h; rw [ht1] at h; exact d01 (hinj _ _ hx hxg32 h)
    · intro h; rw [ht2] at h; exact d02 (hinj _ _ hx hxgg32 h)
    · intro h; rw [ht3] at h; exact d03 (hinj _ _ hx hxggg32 h)
    · intro h; rw [ht2, ht1] at h; exact d12 (hinj _ _ hxg32 hxgg32 h)
    · intro h; rw [ht3, ht1] at h; exact d13 (hinj _ _ hxg32 hxggg32 h)
    · intro h; rw [ht3, ht2] at h; exact d23 (hinj _ _ hxgg32 hxggg32 h)
    · rw [ht3, ht2, ht1]; exact ⟨hx0, hx1, hx2, hx3⟩
  have hcard : Card32 S' = Card32 S := by
    unfold Card32
    exact filter_length_bij32 (fun x => mul32 T a x) (fun y => mul32 T ainv y) S' S
      (fun x hx => ⟨hG.closed a ha32 x hx, by rw [← hG.assoc ainv hainv32 a ha32 x hx, hmulL, hG.id_left x hx]⟩)
      (fun y hy => ⟨hG.closed ainv hainv32 y hy, by rw [← hG.assoc a ha32 ainv hainv32 y hy, hmulR, hG.id_left y hy]⟩)
      (fun _ _ => rfl)
  exact ⟨S', h0, hfree', hcard⟩

/-! ### Exact `LeanLRAT` Soundness Bridge for Order-32 3-AP & 4-AP Upper Bounds -/

def group32AP3Clauses (T : Table32) : List LeanLRAT.Clause :=
  (List.range 32).flatMap fun a =>
    (List.range 32).flatMap fun g =>
      let t1 := mul32 T a g
      let t2 := mul32 T t1 g
      if decide (a < t2) && (a != t1) && (t1 != t2) then
        [[LeanLRAT.negLit a, LeanLRAT.negLit t1, LeanLRAT.negLit t2]]
      else []

def group32AP4Clauses (T : Table32) : List LeanLRAT.Clause :=
  (List.range 32).flatMap fun a =>
    (List.range 32).flatMap fun g =>
      let t1 := mul32 T a g
      let t2 := mul32 T t1 g
      let t3 := mul32 T t2 g
      if decide (a < t3) && (a != t1) && (a != t2) && (t1 != t2) && (t1 != t3) && (t2 != t3) then
        [[LeanLRAT.negLit a, LeanLRAT.negLit t1, LeanLRAT.negLit t2, LeanLRAT.negLit t3]]
      else []

def vars1to31 : List Nat := (List.range 31).map (· + 1)

def group32AP3Z0CNF (T : Table32) (m : Nat) : List LeanLRAT.Clause :=
  [[LeanLRAT.posLit 0]] ++ group32AP3Clauses T ++ LeanLRAT.sinzAtLeastVars vars1to31 (m - 1) 32

def group32AP4Z0CNF (T : Table32) (m : Nat) : List LeanLRAT.Clause :=
  [[LeanLRAT.posLit 0]] ++ group32AP4Clauses T ++ LeanLRAT.sinzAtLeastVars vars1to31 (m - 1) 32

private theorem card32_split_zero (S : Nat → Bool) (h0 : S 0 = true) :
    Card32 S = 1 + LeanLRAT.countTrueVars S vars1to31 := by
  unfold Card32 LeanLRAT.countTrueVars vars1to31
  have hr : List.range 32 = 0 :: (List.range 31).map (· + 1) := rfl
  rw [hr, List.filter_cons, h0]
  simp
  omega

theorem group32_ap3_z0_lrat_sound {T : Table32} (hG : IsGroup32 T) {m numVars : Nat}
    (_hm : 1 ≤ m) {steps : List LeanLRAT.LRATStep}
    (hcheck : LeanLRAT.checkLRAT numVars (group32AP3Z0CNF T m) steps = true) :
    Upper3_32 T (m - 1) := by
  intro S hfree
  by_cases hle : Card32 S ≤ m - 1
  · exact hle
  · exfalso
    have hpos : 0 < Card32 S := by omega
    obtain ⟨S', hS0, hfree', hcard'⟩ := exists_zero_mem_ap3 hG hfree hpos
    have hsplit := card32_split_zero S' hS0
    have hge : m - 1 ≤ LeanLRAT.countTrueVars S' vars1to31 := by omega
    have hdisj : ∀ v ∈ vars1to31, v < 32 ∨ 32 + LeanLRAT.sinzAuxCount vars1to31.length (vars1to31.length - (m - 1)) ≤ v := by
      intro v hv
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hv
      have hk' := List.mem_range.mp hk
      exact Or.inl (by omega)
    obtain ⟨α', hagree, hsinz⟩ := LeanLRAT.sinz_at_least_vars_extend S' vars1to31 (m - 1) 32 hge hdisj
    have hagree32 : ∀ v < 32, α' v = S' v := fun v hv => hagree v (Or.inl hv)
    have hunit : LeanLRAT.evalCNF α' [[LeanLRAT.posLit 0]] = true := by
      simp [LeanLRAT.evalCNF, LeanLRAT.evalClause, LeanLRAT.evalLit_posLit, hagree32 0 (by omega), hS0]
    have hap : LeanLRAT.evalCNF α' (group32AP3Clauses T) = true := by
      rw [LeanLRAT.evalCNF_iff]
      intro c hc
      obtain ⟨a, ha, hg⟩ := List.mem_flatMap.mp hc
      obtain ⟨g, hg', hcl⟩ := List.mem_flatMap.mp hg
      have ha32 := List.mem_range.mp ha
      have hg32 := List.mem_range.mp hg'
      dsimp only at hcl
      split at hcl
      · rename_i hcond
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
        subst hcl
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hcond
        obtain ⟨⟨h02, d01⟩, d12⟩ := hcond
        have d02 : a ≠ mul32 T (mul32 T a g) g := by omega
        have h1_32 := hG.closed a ha32 g hg32
        have h2_32 := hG.closed (mul32 T a g) h1_32 g hg32
        rw [LeanLRAT.evalClause_iff]
        cases hs0 : S' a with
        | false => exact ⟨LeanLRAT.negLit a, by simp, by rw [LeanLRAT.evalLit_negLit, hagree32 a ha32, hs0]; rfl⟩
        | true =>
          cases hs1 : S' (mul32 T a g) with
          | false => exact ⟨LeanLRAT.negLit (mul32 T a g), by simp, by rw [LeanLRAT.evalLit_negLit, hagree32 _ h1_32, hs1]; rfl⟩
          | true =>
            cases hs2 : S' (mul32 T (mul32 T a g) g) with
            | false => exact ⟨LeanLRAT.negLit (mul32 T (mul32 T a g) g), by simp, by rw [LeanLRAT.evalLit_negLit, hagree32 _ h2_32, hs2]; rfl⟩
            | true => exact False.elim (hfree' a ha32 g hg32 d01 d02 d12 ⟨hs0, hs1, hs2⟩)
      · simp at hcl
    have hsat : LeanLRAT.evalCNF α' (group32AP3Z0CNF T m) = true := by
      unfold group32AP3Z0CNF
      rw [LeanLRAT.evalCNF_append, LeanLRAT.evalCNF_append, hunit, hap, hsinz]; rfl
    exact LeanLRAT.lrat_unsat_sound numVars (group32AP3Z0CNF T m) steps hcheck α' hsat

theorem group32_ap4_z0_lrat_sound {T : Table32} (hG : IsGroup32 T) {m numVars : Nat}
    (_hm : 1 ≤ m) {steps : List LeanLRAT.LRATStep}
    (hcheck : LeanLRAT.checkLRAT numVars (group32AP4Z0CNF T m) steps = true) :
    Upper4_32 T (m - 1) := by
  intro S hfree
  by_cases hle : Card32 S ≤ m - 1
  · exact hle
  · exfalso
    have hpos : 0 < Card32 S := by omega
    obtain ⟨S', hS0, hfree', hcard'⟩ := exists_zero_mem_ap4 hG hfree hpos
    have hsplit := card32_split_zero S' hS0
    have hge : m - 1 ≤ LeanLRAT.countTrueVars S' vars1to31 := by omega
    have hdisj : ∀ v ∈ vars1to31, v < 32 ∨ 32 + LeanLRAT.sinzAuxCount vars1to31.length (vars1to31.length - (m - 1)) ≤ v := by
      intro v hv
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hv
      have hk' := List.mem_range.mp hk
      exact Or.inl (by omega)
    obtain ⟨α', hagree, hsinz⟩ := LeanLRAT.sinz_at_least_vars_extend S' vars1to31 (m - 1) 32 hge hdisj
    have hagree32 : ∀ v < 32, α' v = S' v := fun v hv => hagree v (Or.inl hv)
    have hunit : LeanLRAT.evalCNF α' [[LeanLRAT.posLit 0]] = true := by
      simp [LeanLRAT.evalCNF, LeanLRAT.evalClause, LeanLRAT.evalLit_posLit, hagree32 0 (by omega), hS0]
    have hap : LeanLRAT.evalCNF α' (group32AP4Clauses T) = true := by
      rw [LeanLRAT.evalCNF_iff]
      intro c hc
      obtain ⟨a, ha, hg⟩ := List.mem_flatMap.mp hc
      obtain ⟨g, hg', hcl⟩ := List.mem_flatMap.mp hg
      have ha32 := List.mem_range.mp ha
      have hg32 := List.mem_range.mp hg'
      dsimp only at hcl
      split at hcl
      · rename_i hcond
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
        subst hcl
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hcond
        obtain ⟨⟨⟨⟨⟨h03, d01⟩, d02⟩, d12⟩, d13⟩, d23⟩ := hcond
        have d03 : a ≠ mul32 T (mul32 T (mul32 T a g) g) g := by omega
        have h1_32 := hG.closed a ha32 g hg32
        have h2_32 := hG.closed (mul32 T a g) h1_32 g hg32
        have h3_32 := hG.closed (mul32 T (mul32 T a g) g) h2_32 g hg32
        rw [LeanLRAT.evalClause_iff]
        cases hs0 : S' a with
        | false => exact ⟨LeanLRAT.negLit a, by simp, by rw [LeanLRAT.evalLit_negLit, hagree32 a ha32, hs0]; rfl⟩
        | true =>
          cases hs1 : S' (mul32 T a g) with
          | false => exact ⟨LeanLRAT.negLit (mul32 T a g), by simp, by rw [LeanLRAT.evalLit_negLit, hagree32 _ h1_32, hs1]; rfl⟩
          | true =>
            cases hs2 : S' (mul32 T (mul32 T a g) g) with
            | false => exact ⟨LeanLRAT.negLit (mul32 T (mul32 T a g) g), by simp, by rw [LeanLRAT.evalLit_negLit, hagree32 _ h2_32, hs2]; rfl⟩
            | true =>
              cases hs3 : S' (mul32 T (mul32 T (mul32 T a g) g) g) with
              | false => exact ⟨LeanLRAT.negLit (mul32 T (mul32 T (mul32 T a g) g) g), by simp, by rw [LeanLRAT.evalLit_negLit, hagree32 _ h3_32, hs3]; rfl⟩
              | true => exact False.elim (hfree' a ha32 g hg32 d01 d02 d03 d12 d13 d23 ⟨hs0, hs1, hs2, hs3⟩)
      · simp at hcl
    have hsat : LeanLRAT.evalCNF α' (group32AP4Z0CNF T m) = true := by
      unfold group32AP4Z0CNF
      rw [LeanLRAT.evalCNF_append, LeanLRAT.evalCNF_append, hunit, hap, hsinz]; rfl
    exact LeanLRAT.lrat_unsat_sound numVars (group32AP4Z0CNF T m) steps hcheck α' hsat


/-! ### 15 Featured Order-32 Group Tables (All 7 Abelian + 8 Splitting Groups) -/

def G32_C32 : Table32 := 0x7b9ac5a928398a418820f779bd6717b56939461f7358b52507314831040fef37ace2f6ad2728c3fe6b16a4a0e629062081eee6f59c5ed5a4e5187fdd62d4941cc520c4103dcddeb38bdab49ca30ffbbc5a928398a4188207b9acd6717b56939461ff779b52507314831040f7358bce2f6ad2728c3feef37a4a0e629062081ee6b16ac5ed5a4e5187fdde6f5941cc520c4103dcd62d49bdab49ca30ffbbcdeb38398a4188207b9ac5a928b56939461ff779bd6717314831040f7358b52507ad2728c3feef37ace2f629062081ee6b16a4a0e6a4e5187fdde6f59c5ed520c4103dcd62d4941cc59ca30ffbbcdeb38bdab4188207b9ac5a928398a49461ff779bd6717b56931040f7358b52507314838c3feef37ace2f6ad272081ee6b16a4a0e62906287fdde6f59c5ed5a4e5103dcd62d4941cc520c41ffbbcdeb38bdab49ca30f779bd6717b56939461f7358b52507314831040fef37ace2f6ad2728c3fe6b16a4a0e629062081eee6f59c5ed5a4e5187fdd62d4941cc520c4103dcddeb38bdab49ca30ffbbc5a928398a4188207b9acd6717b56939461ff779b52507314831040f7358bce2f6ad2728c3feef37a4a0e629062081ee6b16ac5ed5a4e5187fdde6f5941cc520c4103dcd62d49bdab49ca30ffbbcdeb38398a4188207b9ac5a928b56939461ff779bd6717314831040f7358b52507ad2728c3feef37ace2f629062081ee6b16a4a0e6a4e5187fdde6f59c5ed520c4103dcd62d4941cc59ca30ffbbcdeb38bdab4188207b9ac5a928398a49461ff779bd6717b56931040f7358b52507314838c3feef37ace2f6ad272081ee6b16a4a0e62906287fdde6f59c5ed5a4e5103dcd62d4941cc520c41ffbbcdeb38bdab49ca307b9ac5a928398a418820

def G32_C16xC2 : Table32 := 0x7358b52507314831040ff779bd6717b56939461f6b16a4a0e629062081eeef37ace2f6ad2728c3fe62d4941cc520c4103dcde6f59c5ed5a4e5187fdd5a928398a4188207b9acdeb38bdab49ca30ffbbc52507314831040f7358bd6717b56939461ff779b4a0e629062081ee6b16ace2f6ad2728c3feef37a41cc520c4103dcd62d49c5ed5a4e5187fdde6f59398a4188207b9ac5a928bdab49ca30ffbbcdeb38314831040f7358b52507b56939461ff779bd671729062081ee6b16a4a0e6ad2728c3feef37ace2f620c4103dcd62d4941cc5a4e5187fdde6f59c5ed5188207b9ac5a928398a49ca30ffbbcdeb38bdab41040f7358b52507314839461ff779bd6717b5693081ee6b16a4a0e6290628c3feef37ace2f6ad27203dcd62d4941cc520c4187fdde6f59c5ed5a4e517b9ac5a928398a418820ffbbcdeb38bdab49ca30f779bd6717b56939461f7358b52507314831040fef37ace2f6ad2728c3fe6b16a4a0e629062081eee6f59c5ed5a4e5187fdd62d4941cc520c4103dcddeb38bdab49ca30ffbbc5a928398a4188207b9acd6717b56939461ff779b52507314831040f7358bce2f6ad2728c3feef37a4a0e629062081ee6b16ac5ed5a4e5187fdde6f5941cc520c4103dcd62d49bdab49ca30ffbbcdeb38398a4188207b9ac5a928b56939461ff779bd6717314831040f7358b52507ad2728c3feef37ace2f629062081ee6b16a4a0e6a4e5187fdde6f59c5ed520c4103dcd62d4941cc59ca30ffbbcdeb38bdab4188207b9ac5a928398a49461ff779bd6717b56931040f7358b52507314838c3feef37ace2f6ad272081ee6b16a4a0e62906287fdde6f59c5ed5a4e5103dcd62d4941cc520c41ffbbcdeb38bdab49ca307b9ac5a928398a418820

def G32_C8xC4 : Table32 := 0x5a928398a4188207b9acd671bb569794613f779f5250b31487104037358fce37aad2f68c272ef3fe4a16a290e6080626b1eec6f59a5ed584e51e7fdd42d4921cc500c4163dcddeb38bdab49ca30ffbbc398a4188207b9ac5a928b569794613f779fd671b31487104037358f5250bad2f68c272ef3fece37a290e6080626b1ee4a16aa5ed584e51e7fddc6f5921cc500c4163dcd42d49bdab49ca30ffbbcdeb38188207b9ac5a928398a494613f779fd671bb5697104037358f5250b314878c272ef3fece37aad2f6080626b1ee4a16a290e684e51e7fddc6f59a5ed500c4163dcd42d4921cc59ca30ffbbcdeb38bdab47b9ac5a928398a418820f779fd671bb5697946137358f5250b3148710403ef3fece37aad2f68c2726b1ee4a16a290e608062e7fddc6f59a5ed584e5163dcd42d4921cc500c41ffbbcdeb38bdab49ca30d671bb569794613f779f5250b31487104037358fce37aad2f68c272ef3fe4a16a290e6080626b1eec6f59a5ed584e51e7fdd42d4921cc500c4163dcddeb38bdab49ca30ffbbc5a928398a4188207b9acb569794613f779fd671b31487104037358f5250bad2f68c272ef3fece37a290e6080626b1ee4a16aa5ed584e51e7fddc6f5921cc500c4163dcd42d49bdab49ca30ffbbcdeb38398a4188207b9ac5a92894613f779fd671bb5697104037358f5250b314878c272ef3fece37aad2f6080626b1ee4a16a290e684e51e7fddc6f59a5ed500c4163dcd42d4921cc59ca30ffbbcdeb38bdab4188207b9ac5a928398a4f779fd671bb5697946137358f5250b3148710403ef3fece37aad2f68c2726b1ee4a16a290e608062e7fddc6f59a5ed584e5163dcd42d4921cc500c41ffbbcdeb38bdab49ca307b9ac5a928398a418820

theorem isGroup_G32_C8xC4 : IsGroup32 G32_C8xC4 := checkGroup32_sound G32_C8xC4 rfl

def G32_C8xC2sq : Table32 := 0x6354b424c721443005cfe775bc66d7a5653847df6b16a4a0e629062081eeef37ace2f6ad2728c3fe52d0931c8510c0173d8dd6f19b5e9594e11f7f9d5a928398a4188207b9acdeb38bdab49ca30ffbbc424c721443005cf6354bc66d7a5653847dfe775b4a0e629062081ee6b16ace2f6ad2728c3feef37a31c8510c0173d8d52d09b5e9594e11f7f9dd6f19398a4188207b9ac5a928bdab49ca30ffbbcdeb3821443005cf6354b424c7a5653847dfe775bc66d729062081ee6b16a4a0e6ad2728c3feef37ace2f610c0173d8d52d0931c8594e11f7f9dd6f19b5e95188207b9ac5a928398a49ca30ffbbcdeb38bdab4005cf6354b424c721443847dfe775bc66d7a5653081ee6b16a4a0e6290628c3feef37ace2f6ad27273d8d52d0931c8510c01f7f9dd6f19b5e9594e117b9ac5a928398a418820ffbbcdeb38bdab49ca30e775bc66d7a5653847df6354b424c721443005cfef37ace2f6ad2728c3fe6b16a4a0e629062081eed6f19b5e9594e11f7f9d52d0931c8510c0173d8ddeb38bdab49ca30ffbbc5a928398a4188207b9acc66d7a5653847dfe775b424c721443005cf6354bce2f6ad2728c3feef37a4a0e629062081ee6b16ab5e9594e11f7f9dd6f1931c8510c0173d8d52d09bdab49ca30ffbbcdeb38398a4188207b9ac5a928a5653847dfe775bc66d721443005cf6354b424c7ad2728c3feef37ace2f629062081ee6b16a4a0e694e11f7f9dd6f19b5e9510c0173d8d52d0931c859ca30ffbbcdeb38bdab4188207b9ac5a928398a4847dfe775bc66d7a5653005cf6354b424c7214438c3feef37ace2f6ad272081ee6b16a4a0e629062f7f9dd6f19b5e9594e1173d8d52d0931c8510c01ffbbcdeb38bdab49ca307b9ac5a928398a418820

def G32_C4xC4xC2 : Table32 := 0x5250b31487104037358fd671bb569794613f779f4a16a290e6080626b1eece37aad2f68c272ef3fe42d4921cc500c4163dcdc6f59a5ed584e51e7fdd5a928398a4188207b9acdeb38bdab49ca30ffbbc31487104037358f5250bb569794613f779fd671b290e6080626b1ee4a16aad2f68c272ef3fece37a21cc500c4163dcd42d49a5ed584e51e7fddc6f59398a4188207b9ac5a928bdab49ca30ffbbcdeb38104037358f5250b3148794613f779fd671bb5697080626b1ee4a16a290e68c272ef3fece37aad2f600c4163dcd42d4921cc584e51e7fddc6f59a5ed5188207b9ac5a928398a49ca30ffbbcdeb38bdab47358f5250b3148710403f779fd671bb5697946136b1ee4a16a290e608062ef3fece37aad2f68c27263dcd42d4921cc500c41e7fddc6f59a5ed584e517b9ac5a928398a418820ffbbcdeb38bdab49ca30d671bb569794613f779f5250b31487104037358fce37aad2f68c272ef3fe4a16a290e6080626b1eec6f59a5ed584e51e7fdd42d4921cc500c4163dcddeb38bdab49ca30ffbbc5a928398a4188207b9acb569794613f779fd671b31487104037358f5250bad2f68c272ef3fece37a290e6080626b1ee4a16aa5ed584e51e7fddc6f5921cc500c4163dcd42d49bdab49ca30ffbbcdeb38398a4188207b9ac5a92894613f779fd671bb5697104037358f5250b314878c272ef3fece37aad2f6080626b1ee4a16a290e684e51e7fddc6f59a5ed500c4163dcd42d4921cc59ca30ffbbcdeb38bdab4188207b9ac5a928398a4f779fd671bb5697946137358f5250b3148710403ef3fece37aad2f68c2726b1ee4a16a290e608062e7fddc6f59a5ed584e5163dcd42d4921cc500c41ffbbcdeb38bdab49ca307b9ac5a928398a418820

theorem isGroup_G32_C4xC4xC2 : IsGroup32 G32_C4xC4xC2 := checkGroup32_sound G32_C4xC4xC2 rfl

def G32_C4xC2cube : Table32 := 0x4254b214c700443635cfc675ba56d784653e77df4a16a290e6080626b1eece37aad2f68c272ef3fe52d0931c8510c0173d8dd6f19b5e9594e11f7f9d5a928398a4188207b9acdeb38bdab49ca30ffbbc214c700443635cf4254ba56d784653e77dfc675b290e6080626b1ee4a16aad2f68c272ef3fece37a31c8510c0173d8d52d09b5e9594e11f7f9dd6f19398a4188207b9ac5a928bdab49ca30ffbbcdeb3800443635cf4254b214c784653e77dfc675ba56d7080626b1ee4a16a290e68c272ef3fece37aad2f610c0173d8d52d0931c8594e11f7f9dd6f19b5e95188207b9ac5a928398a49ca30ffbbcdeb38bdab4635cf4254b214c700443e77dfc675ba56d7846536b1ee4a16a290e608062ef3fece37aad2f68c27273d8d52d0931c8510c01f7f9dd6f19b5e9594e117b9ac5a928398a418820ffbbcdeb38bdab49ca30c675ba56d784653e77df4254b214c700443635cfce37aad2f68c272ef3fe4a16a290e6080626b1eed6f19b5e9594e11f7f9d52d0931c8510c0173d8ddeb38bdab49ca30ffbbc5a928398a4188207b9aca56d784653e77dfc675b214c700443635cf4254bad2f68c272ef3fece37a290e6080626b1ee4a16ab5e9594e11f7f9dd6f1931c8510c0173d8d52d09bdab49ca30ffbbcdeb38398a4188207b9ac5a92884653e77dfc675ba56d700443635cf4254b214c78c272ef3fece37aad2f6080626b1ee4a16a290e694e11f7f9dd6f19b5e9510c0173d8d52d0931c859ca30ffbbcdeb38bdab4188207b9ac5a928398a4e77dfc675ba56d784653635cf4254b214c700443ef3fece37aad2f68c2726b1ee4a16a290e608062f7f9dd6f19b5e9594e1173d8d52d0931c8510c01ffbbcdeb38bdab49ca307b9ac5a928398a418820

def G32_C2pow5 : Table32 := 0x443214c74254b635cf84653a56d7c675be77df08062290e64a16a6b1ee8c272ad2f6ce37aef3fe10c0131c8552d0973d8d94e11b5e95d6f19f7f9d18820398a45a9287b9ac9ca30bdab4deb38ffbbc214c700443635cf4254ba56d784653e77dfc675b290e6080626b1ee4a16aad2f68c272ef3fece37a31c8510c0173d8d52d09b5e9594e11f7f9dd6f19398a4188207b9ac5a928bdab49ca30ffbbcdeb384254b635cf00443214c7c675be77df84653a56d74a16a6b1ee08062290e6ce37aef3fe8c272ad2f652d0973d8d10c0131c85d6f19f7f9d94e11b5e955a9287b9ac18820398a4deb38ffbbc9ca30bdab4635cf4254b214c700443e77dfc675ba56d7846536b1ee4a16a290e608062ef3fece37aad2f68c27273d8d52d0931c8510c01f7f9dd6f19b5e9594e117b9ac5a928398a418820ffbbcdeb38bdab49ca3084653a56d7c675be77df00443214c74254b635cf8c272ad2f6ce37aef3fe08062290e64a16a6b1ee94e11b5e95d6f19f7f9d10c0131c8552d0973d8d9ca30bdab4deb38ffbbc18820398a45a9287b9aca56d784653e77dfc675b214c700443635cf4254bad2f68c272ef3fece37a290e6080626b1ee4a16ab5e9594e11f7f9dd6f1931c8510c0173d8d52d09bdab49ca30ffbbcdeb38398a4188207b9ac5a928c675be77df84653a56d74254b635cf00443214c7ce37aef3fe8c272ad2f64a16a6b1ee08062290e6d6f19f7f9d94e11b5e9552d0973d8d10c0131c85deb38ffbbc9ca30bdab45a9287b9ac18820398a4e77dfc675ba56d784653635cf4254b214c700443ef3fece37aad2f68c2726b1ee4a16a290e608062f7f9dd6f19b5e9594e1173d8d52d0931c8510c01ffbbcdeb38bdab49ca307b9ac5a928398a418820

def G32_Q32 : Table32 := 0x4254b635cf00443214c784653a56d7c675be77df3a12a5b1ae78022190a6fc2329d2b6be33adf3be31d0952d8d73c0110c85f7e1194e95b5f19d6f9d298e84a96c6b9e008864efbf08ca74adaf8ceb7c214c74254b635cf00443e77df84653a56d7c675b190a63a12a5b1ae78022df3befc2329d2b6be33a10c8531d0952d8d73c01d6f9df7e1194e95b5f1908864298e84a96c6b9e0ceb7cefbf08ca74adaf800443214c74254b635cfc675be77df84653a56d778022190a63a12a5b1aebe33adf3befc2329d2b673c0110c8531d0952d8db5f19d6f9df7e1194e956b9e008864298e84a96cadaf8ceb7cefbf08ca74635cf00443214c74254ba56d7c675be77df846535b1ae78022190a63a12a9d2b6be33adf3befc23252d8d73c0110c8531d0994e95b5f19d6f9df7e114a96c6b9e008864298e88ca74adaf8ceb7cefbf0f779bd6717b56939461f7358b52507314831040fef37ace2f6ad2728c3fe6b16a4a0e629062081eee6f59c5ed5a4e5187fdd62d4941cc520c4103dcddeb38bdab49ca30ffbbc5a928398a4188207b9acd6717b56939461ff779b52507314831040f7358bce2f6ad2728c3feef37a4a0e629062081ee6b16ac5ed5a4e5187fdde6f5941cc520c4103dcd62d49bdab49ca30ffbbcdeb38398a4188207b9ac5a928b56939461ff779bd6717314831040f7358b52507ad2728c3feef37ace2f629062081ee6b16a4a0e6a4e5187fdde6f59c5ed520c4103dcd62d4941cc59ca30ffbbcdeb38bdab4188207b9ac5a928398a49461ff779bd6717b56931040f7358b52507314838c3feef37ace2f6ad272081ee6b16a4a0e62906287fdde6f59c5ed5a4e5103dcd62d4941cc520c41ffbbcdeb38bdab49ca307b9ac5a928398a418820

theorem isGroup_G32_Q32 : IsGroup32 G32_Q32 := checkGroup32_sound G32_Q32 rfl

def G32_19 : Table32 := 0x40d417158702c493348fc4f51f579786e59b769f58920691e61a8282b0eedcb30ed3f69ea38af2fe5050361dc51240b23ccdd4713e5fd59661ba7edd48162799a40a06a3b8accc372fdbb48e27abfabc23ccd5050361dc51240ba7eddd4713e5fd59661b3b8ac48162799a40a06abfabccc372fdbb48e27a3348f40d417158702c49b769fc4f51f579786e592b0ee58920691e61a828af2fedcb30ed3f69ea3802c493348f40d417158786e59b769fc4f51f57971a8282b0ee58920691e69ea38af2fedcb30ed3f61240b23ccd5050361dc59661ba7eddd4713e5fd50a06a3b8ac48162799a48e27abfabccc372fdbb461dc51240b23ccd50503e5fd59661ba7eddd4713799a40a06a3b8ac48162fdbb48e27abfabccc3727158702c493348f40d41f579786e59b769fc4f51691e61a8282b0ee58920ed3f69ea38af2fedcb30d671bb569794613f779f5250b31487104037358fce37aad2f68c272ef3fe4a16a290e6080626b1eec6f59a5ed584e51e7fdd42d4921cc500c4163dcddeb38bdab49ca30ffbbc5a928398a4188207b9acb569794613f779fd671b31487104037358f5250bad2f68c272ef3fece37a290e6080626b1ee4a16aa5ed584e51e7fddc6f5921cc500c4163dcd42d49bdab49ca30ffbbcdeb38398a4188207b9ac5a92894613f779fd671bb5697104037358f5250b314878c272ef3fece37aad2f6080626b1ee4a16a290e684e51e7fddc6f59a5ed500c4163dcd42d4921cc59ca30ffbbcdeb38bdab4188207b9ac5a928398a4f779fd671bb5697946137358f5250b3148710403ef3fece37aad2f68c2726b1ee4a16a290e608062e7fddc6f59a5ed584e5163dcd42d4921cc500c41ffbbcdeb38bdab49ca307b9ac5a928398a418820

theorem isGroup_G32_19 : IsGroup32 G32_19 := checkGroup32_sound G32_19 rfl

def G32_09 : Table32 := 0x42d493148700c417358fc6f59b569784e51f779f5a928290e6188206b1eedeb38ad2f69ca30ef3fe5250b21cc51040363dcdd671ba5ed594613e7fdd4a16a398a4080627b9acce37abdab48c272ffbbc21cc51040363dcd5250ba5ed594613e7fddd671b398a4080627b9ac4a16abdab48c272ffbbcce37a3148700c417358f42d49b569784e51f779fc6f59290e6188206b1ee5a928ad2f69ca30ef3fedeb3800c417358f42d493148784e51f779fc6f59b5697188206b1ee5a928290e69ca30ef3fedeb38ad2f61040363dcd5250b21cc594613e7fddd671ba5ed5080627b9ac4a16a398a48c272ffbbcce37abdab463dcd5250b21cc510403e7fddd671ba5ed5946137b9ac4a16a398a408062ffbbcce37abdab48c2727358f42d493148700c41f779fc6f59b569784e516b1ee5a928290e618820ef3fedeb38ad2f69ca30d671bb569794613f779f5250b31487104037358fce37aad2f68c272ef3fe4a16a290e6080626b1eec6f59a5ed584e51e7fdd42d4921cc500c4163dcddeb38bdab49ca30ffbbc5a928398a4188207b9acb569794613f779fd671b31487104037358f5250bad2f68c272ef3fece37a290e6080626b1ee4a16aa5ed584e51e7fddc6f5921cc500c4163dcd42d49bdab49ca30ffbbcdeb38398a4188207b9ac5a92894613f779fd671bb5697104037358f5250b314878c272ef3fece37aad2f6080626b1ee4a16a290e684e51e7fddc6f59a5ed500c4163dcd42d4921cc59ca30ffbbcdeb38bdab4188207b9ac5a928398a4f779fd671bb5697946137358f5250b3148710403ef3fece37aad2f68c2726b1ee4a16a290e608062e7fddc6f59a5ed584e5163dcd42d4921cc500c41ffbbcdeb38bdab49ca307b9ac5a928398a418820

theorem isGroup_G32_09 : IsGroup32 G32_09 := checkGroup32_sound G32_09 rfl

def G32_36 : Table32 := 0x4254b290e6004436b1eece37aa56d78c272e77df4a16a214c708062635cfc675bad2f684653ef3fe52d09398a410c017b9acdeb38b5e959ca30f7f9d5a92831c851882073d8dd6f19bdab494e11ffbbc214c708062635cf4a16aad2f684653ef3fec675b290e6004436b1ee4254ba56d78c272e77dfce37a31c851882073d8d5a928bdab494e11ffbbcd6f19398a410c017b9ac52d09b5e959ca30f7f9ddeb38004436b1ee4254b290e68c272e77dfce37aa56d708062635cf4a16a214c784653ef3fec675bad2f610c017b9ac52d09398a49ca30f7f9ddeb38b5e951882073d8d5a92831c8594e11ffbbcd6f19bdab4635cf4a16a214c708062ef3fec675bad2f6846536b1ee4254b290e600443e77dfce37aa56d78c27273d8d5a92831c8518820ffbbcd6f19bdab494e117b9ac52d09398a410c01f7f9ddeb38b5e959ca30c675ba56d784653e77df4254b214c700443635cfce37aad2f68c272ef3fe4a16a290e6080626b1eed6f19b5e9594e11f7f9d52d0931c8510c0173d8ddeb38bdab49ca30ffbbc5a928398a4188207b9aca56d784653e77dfc675b214c700443635cf4254bad2f68c272ef3fece37a290e6080626b1ee4a16ab5e9594e11f7f9dd6f1931c8510c0173d8d52d09bdab49ca30ffbbcdeb38398a4188207b9ac5a92884653e77dfc675ba56d700443635cf4254b214c78c272ef3fece37aad2f6080626b1ee4a16a290e694e11f7f9dd6f19b5e9510c0173d8d52d0931c859ca30ffbbcdeb38bdab4188207b9ac5a928398a4e77dfc675ba56d784653635cf4254b214c700443ef3fece37aad2f68c2726b1ee4a16a290e608062f7f9dd6f19b5e9594e1173d8d52d0931c8510c01ffbbcdeb38bdab49ca307b9ac5a928398a418820

def G32_38 : Table32 := 0x56a6b0c742462291cf8477aef2d7c6672ad3df0814b634e64a043215ee8c35be76f6ce253a57fe10d287b88552c203998d94f38ffa95d6e30bdb9d1890973ca45a80131dac9cb19f7eb4dea11b5fbc634e64a043215ee0814be76f6ce253a57fe8c35b6b0c742462291cf0056aef2d7c6672ad3df8477a73ca45a80131dac18909f7eb4dea11b5fbc9cb197b88552c203998d10d28ffa95d6e30bdb9d94f3842462291cf0056a6b0c7c6672ad3df8477aef2d74a043215ee0814b634e6ce253a57fe8c35be76f652c203998d10d287b885d6e30bdb9d94f38ffa955a80131dac1890973ca4dea11b5fbc9cb19f7eb4215ee0814b634e64a043a57fe8c35be76f6ce253291cf0056a6b0c742462ad3df8477aef2d7c667231dac1890973ca45a801b5fbc9cb19f7eb4dea113998d10d287b88552c20bdb9d94f38ffa95d6e30c675ba56d784653e77df4254b214c700443635cfce37aad2f68c272ef3fe4a16a290e6080626b1eed6f19b5e9594e11f7f9d52d0931c8510c0173d8ddeb38bdab49ca30ffbbc5a928398a4188207b9aca56d784653e77dfc675b214c700443635cf4254bad2f68c272ef3fece37a290e6080626b1ee4a16ab5e9594e11f7f9dd6f1931c8510c0173d8d52d09bdab49ca30ffbbcdeb38398a4188207b9ac5a92884653e77dfc675ba56d700443635cf4254b214c78c272ef3fece37aad2f6080626b1ee4a16a290e694e11f7f9dd6f19b5e9510c0173d8d52d0931c859ca30ffbbcdeb38bdab4188207b9ac5a928398a4e77dfc675ba56d784653635cf4254b214c700443ef3fece37aad2f68c2726b1ee4a16a290e608062f7f9dd6f19b5e9594e1173d8d52d0931c8510c01ffbbcdeb38bdab49ca307b9ac5a928398a418820

theorem isGroup_G32_38 : IsGroup32 G32_38 := checkGroup32_sound G32_38 rfl

def G32_12 : Table32 := 0x18820398a45a9287b9ac94613b5697d671bf779f10403314875250b7358f8c272ad2f6ce37aef3fe08062290e64a16a6b1ee84e51a5ed5c6f59e7fdd00c4121cc542d4963dcd9ca30bdab4deb38ffbbc7b9ac18820398a45a928f779f94613b5697d671b7358f10403314875250bef3fe8c272ad2f6ce37a6b1ee08062290e64a16ae7fdd84e51a5ed5c6f5963dcd00c4121cc542d49ffbbc9ca30bdab4deb385a9287b9ac18820398a4d671bf779f94613b56975250b7358f1040331487ce37aef3fe8c272ad2f64a16a6b1ee08062290e6c6f59e7fdd84e51a5ed542d4963dcd00c4121cc5deb38ffbbc9ca30bdab4398a45a9287b9ac18820b5697d671bf779f94613314875250b7358f10403ad2f6ce37aef3fe8c272290e64a16a6b1ee08062a5ed5c6f59e7fdd84e5121cc542d4963dcd00c41bdab4deb38ffbbc9ca30d671bb569794613f779f5250b31487104037358fce37aad2f68c272ef3fe4a16a290e6080626b1eec6f59a5ed584e51e7fdd42d4921cc500c4163dcddeb38bdab49ca30ffbbc5a928398a4188207b9acb569794613f779fd671b31487104037358f5250bad2f68c272ef3fece37a290e6080626b1ee4a16aa5ed584e51e7fddc6f5921cc500c4163dcd42d49bdab49ca30ffbbcdeb38398a4188207b9ac5a92894613f779fd671bb5697104037358f5250b314878c272ef3fece37aad2f6080626b1ee4a16a290e684e51e7fddc6f59a5ed500c4163dcd42d4921cc59ca30ffbbcdeb38bdab4188207b9ac5a928398a4f779fd671bb5697946137358f5250b3148710403ef3fece37aad2f68c2726b1ee4a16a290e608062e7fddc6f59a5ed584e5163dcd42d4921cc500c41ffbbcdeb38bdab49ca307b9ac5a928398a418820

def G32_Pauli2 : Table32 := 0x1447204c3625cb4354f85657a46d3e67dbc775f09066280e26a1ea4b16e8d276ac2f2ee3facf37e30c0511c8153d8972d0db4e1595e91d7f99f6f1d38824198a05b9a87a92cbca349dab0dfbb8feb3c204c3014474354f625cba46d385657c775fe67db280e2090664b16e6a1eaac2f28d276cf37eee3fa11c8130c0572d0d53d8995e91b4e15f6f1dd7f99198a0388247a92c5b9a89dab0bca34feb3cdfbb8435cb6254f014c320447c77dbe675f856d3a46574b1ea6a16e090e228066cf3faee37e8d2f2ac27672d8953d0d30c8111c05f6f99d7f1db4e9195e157a9a85b92c388a019824febb8dfb3cbcab09da346254f435cb20447014c3e675fc77dba4657856d36a16e4b1ea28066090e2ee37ecf3faac2768d2f253d0d72d8911c0530c81d7f1df6f9995e15b4e915b92c7a9a819824388a0dfb3cfebb89da34bcab0a56d784653c675be77df214c7004434254b635cfad2f68c272ce37aef3fe290e6080624a16a6b1ee94e95b5e11f7f19d6f9d10c8531c0173d0952d8d9cab4bda30ffb38debbc188a4398207b9285a9ac84653a56d7e77dfc675b00443214c7635cf4254b8c272ad2f6ef3fece37a08062290e66b1ee4a16ab5e1194e95d6f9df7f1931c0110c8552d8d73d09bda309cab4debbcffb3839820188a45a9ac7b928e775bc67dfa5653846d76354b425cf21443004c7ef37ace3fead2728c2f66b16a4a1ee29062080e6d6f19f7f9d94e11b5e9552d0973d8d10c0131c85deb38ffbbc9ca30bdab45a9287b9ac18820398a4c67dfe775b846d7a5653425cf6354b004c721443ce3feef37a8c2f6ad2724a1ee6b16a080e629062f7f9dd6f19b5e9594e1173d8d52d0931c8510c01ffbbcdeb38bdab49ca307b9ac5a928398a418820

theorem isGroup_G32_Pauli2 : IsGroup32 G32_Pauli2 := checkGroup32_sound G32_Pauli2 rfl

def G32_50 : Table32 := 0x6a1cb4b14f280c309047ac2d38d257ee3dbcf35f625ea4356e204e201466a46f285676e67fac777e5b9897a90d19881388059da91bca15dfb99feb1d53da872d2c11ca030c2495eb0b4e34d7fb8f6f3c4b14f6a1cb09047280c38d257ac2d3cf35fee3db4356e625ea01466204e285676a46f2c777ee67fa7a90d5b9893880519881bca159da91feb1ddfb9972d2c53da830c2411ca0b4e3495eb0f6f3cd7fb8090c3280474b1cb6a14fcf3dbee35f8d2d3ac257014e220466435ea6256ec77fae677e856f2a467638881198057a9895b90dfeb99dfb1dbca919da1530ca011c2472da853d2cf6fb8d7f3cb4eb095e3428047090c36a14f4b1cbee35fcf3dbac2578d2d320466014e26256e435eae677ec77faa4676856f219805388815b90d7a989dfb1dfeb999da15bca9111c2430ca053d2c72da8d7f3cf6fb895e34b4eb084653a56d7c675be77df00443214c74254b635cf8c272ad2f6ce37aef3fe08062290e64a16a6b1eeb5e1194e95f7f19d6f9d31c0110c8573d0952d8dbda309cab4ffb38debbc39820188a47b9285a9aca56d784653e77dfc675b214c700443635cf4254bad2f68c272ef3fece37a290e6080626b1ee4a16a94e95b5e11d6f9df7f1910c8531c0152d8d73d099cab4bda30debbcffb38188a4398205a9ac7b928e775bc67dfa5653846d76354b425cf21443004c7ef37ace3fead2728c2f66b16a4a1ee29062080e6d6f19f7f9d94e11b5e9552d0973d8d10c0131c85deb38ffbbc9ca30bdab45a9287b9ac18820398a4c67dfe775b846d7a5653425cf6354b004c721443ce3feef37a8c2f6ad2724a1ee6b16a080e629062f7f9dd6f19b5e9594e1173d8d52d0931c8510c01ffbbcdeb38bdab49ca307b9ac5a928398a418820

theorem isAbelian_G32_C32 : IsAbelian32 G32_C32 := checkAbelian32_sound G32_C32 rfl

theorem isAbelian_G32_C16xC2 : IsAbelian32 G32_C16xC2 := checkAbelian32_sound G32_C16xC2 rfl

theorem isAbelian_G32_C8xC4 : IsAbelian32 G32_C8xC4 := checkAbelian32_sound G32_C8xC4 rfl

theorem isAbelian_G32_C8xC2sq : IsAbelian32 G32_C8xC2sq := checkAbelian32_sound G32_C8xC2sq rfl

theorem isAbelian_G32_C4xC4xC2 : IsAbelian32 G32_C4xC4xC2 := checkAbelian32_sound G32_C4xC4xC2 rfl

theorem isAbelian_G32_C4xC2cube : IsAbelian32 G32_C4xC2cube := checkAbelian32_sound G32_C4xC2cube rfl

theorem isAbelian_G32_C2pow5 : IsAbelian32 G32_C2pow5 := checkAbelian32_sound G32_C2pow5 rfl

theorem all7_abelian32_distinct_profiles :
    ([orderProfile32 G32_C32, orderProfile32 G32_C16xC2, orderProfile32 G32_C8xC4, orderProfile32 G32_C8xC2sq, orderProfile32 G32_C4xC4xC2, orderProfile32 G32_C4xC2cube, orderProfile32 G32_C2pow5] : List (List Nat)).Nodup := by decide

theorem witness3_G32_C32 : ∃ S : Nat → Bool, AP3Free32 G32_C32 S ∧ Card32 S = 9 :=
  checkAP3Witness32_sound G32_C32 [0, 2, 8, 10, 22, 27, 28, 30, 31] 9 rfl

theorem witness4_G32_C32 : ∃ S : Nat → Bool, AP4Free32 G32_C32 S ∧ Card32 S = 13 :=
  checkAP4Witness32_sound G32_C32 [0, 1, 6, 8, 9, 10, 14, 24, 26, 27, 29, 30, 31] 13 rfl

theorem witness3_G32_C16xC2 : ∃ S : Nat → Bool, AP3Free32 G32_C16xC2 S ∧ Card32 S = 12 :=
  checkAP3Witness32_sound G32_C16xC2 [0, 1, 3, 4, 9, 11, 16, 17, 19, 20, 25, 27] 12 rfl

theorem witness4_G32_C16xC2 : ∃ S : Nat → Bool, AP4Free32 G32_C16xC2 S ∧ Card32 S = 16 :=
  checkAP4Witness32_sound G32_C16xC2 [3, 5, 6, 10, 11, 13, 14, 15, 19, 21, 22, 26, 27, 29, 30, 31] 16 rfl

theorem witness3_G32_C8xC4 : ∃ S : Nat → Bool, AP3Free32 G32_C8xC4 S ∧ Card32 S = 9 :=
  checkAP3Witness32_sound G32_C8xC4 [4, 9, 11, 12, 21, 25, 27, 30, 31] 9 rfl

theorem witness4_G32_C8xC4 : ∃ S : Nat → Bool, AP4Free32 G32_C8xC4 S ∧ Card32 S = 16 :=
  checkAP4Witness32_sound G32_C8xC4 [1, 3, 4, 9, 11, 13, 15, 21, 22, 23, 25, 26, 27, 29, 30, 31] 16 rfl

theorem witness3_G32_C8xC2sq : ∃ S : Nat → Bool, AP3Free32 G32_C8xC2sq S ∧ Card32 S = 16 :=
  checkAP3Witness32_sound G32_C8xC2sq [0, 1, 2, 3, 6, 7, 8, 9, 16, 17, 18, 19, 22, 23, 24, 25] 16 rfl

theorem witness4_G32_C8xC2sq : ∃ S : Nat → Bool, AP4Free32 G32_C8xC2sq S ∧ Card32 S = 20 :=
  checkAP4Witness32_sound G32_C8xC2sq [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27] 20 rfl

theorem witness3_G32_C4xC4xC2 : ∃ S : Nat → Bool, AP3Free32 G32_C4xC4xC2 S ∧ Card32 S = 12 :=
  checkAP3Witness32_sound G32_C4xC4xC2 [5, 6, 9, 11, 14, 15, 21, 22, 25, 27, 30, 31] 12 rfl

theorem witness4_G32_C4xC4xC2 : ∃ S : Nat → Bool, AP4Free32 G32_C4xC4xC2 S ∧ Card32 S = 20 :=
  checkAP4Witness32_sound G32_C4xC4xC2 [1, 2, 3, 5, 6, 7, 10, 12, 13, 15, 18, 20, 21, 23, 25, 26, 27, 29, 30, 31] 20 rfl

theorem witness3_G32_C4xC2cube : ∃ S : Nat → Bool, AP3Free32 G32_C4xC2cube S ∧ Card32 S = 16 :=
  checkAP3Witness32_sound G32_C4xC2cube [0, 1, 2, 3, 4, 5, 6, 7, 16, 17, 18, 19, 20, 21, 22, 23] 16 rfl

theorem witness4_G32_C4xC2cube : ∃ S : Nat → Bool, AP4Free32 G32_C4xC2cube S ∧ Card32 S = 24 :=
  checkAP4Witness32_sound G32_C4xC2cube [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] 24 rfl

theorem witness3_G32_C2pow5 : ∃ S : Nat → Bool, AP3Free32 G32_C2pow5 S ∧ Card32 S = 32 :=
  checkAP3Witness32_sound G32_C2pow5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] 32 rfl

theorem witness4_G32_C2pow5 : ∃ S : Nat → Bool, AP4Free32 G32_C2pow5 S ∧ Card32 S = 32 :=
  checkAP4Witness32_sound G32_C2pow5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] 32 rfl

theorem witness3_G32_Q32 : ∃ S : Nat → Bool, AP3Free32 G32_Q32 S ∧ Card32 S = 8 :=
  checkAP3Witness32_sound G32_Q32 [0, 11, 13, 14, 27, 28, 30, 31] 8 rfl

theorem witness4_G32_Q32 : ∃ S : Nat → Bool, AP4Free32 G32_Q32 S ∧ Card32 S = 14 :=
  checkAP4Witness32_sound G32_Q32 [1, 2, 6, 7, 8, 11, 18, 20, 23, 26, 27, 28, 30, 31] 14 rfl

theorem witness3_G32_19 : ∃ S : Nat → Bool, AP3Free32 G32_19 S ∧ Card32 S = 8 :=
  checkAP3Witness32_sound G32_19 [0, 1, 4, 5, 16, 17, 20, 21] 8 rfl

theorem witness4_G32_19 : ∃ S : Nat → Bool, AP4Free32 G32_19 S ∧ Card32 S = 20 :=
  checkAP4Witness32_sound G32_19 [0, 2, 3, 4, 5, 7, 8, 10, 11, 14, 16, 18, 19, 20, 24, 26, 27, 29, 30, 31] 20 rfl

theorem witness3_G32_09 : ∃ S : Nat → Bool, AP3Free32 G32_09 S ∧ Card32 S = 10 :=
  checkAP3Witness32_sound G32_09 [4, 7, 14, 15, 21, 22, 25, 27, 30, 31] 10 rfl

theorem witness4_G32_09 : ∃ S : Nat → Bool, AP4Free32 G32_09 S ∧ Card32 S = 18 :=
  checkAP4Witness32_sound G32_09 [0, 1, 2, 4, 5, 6, 8, 9, 10, 16, 17, 18, 20, 21, 22, 24, 25, 26] 18 rfl

theorem witness3_G32_36 : ∃ S : Nat → Bool, AP3Free32 G32_36 S ∧ Card32 S = 16 :=
  checkAP3Witness32_sound G32_36 [1, 3, 4, 6, 8, 10, 13, 15, 16, 19, 21, 22, 25, 26, 28, 31] 16 rfl

theorem witness4_G32_36 : ∃ S : Nat → Bool, AP4Free32 G32_36 S ∧ Card32 S = 20 :=
  checkAP4Witness32_sound G32_36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 18, 20, 22, 24, 26, 29, 31] 20 rfl

theorem witness3_G32_38 : ∃ S : Nat → Bool, AP3Free32 G32_38 S ∧ Card32 S = 16 :=
  checkAP3Witness32_sound G32_38 [0, 1, 2, 3, 4, 5, 6, 7, 16, 17, 18, 19, 20, 21, 22, 23] 16 rfl

theorem witness4_G32_38 : ∃ S : Nat → Bool, AP4Free32 G32_38 S ∧ Card32 S = 20 :=
  checkAP4Witness32_sound G32_38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 17, 18, 19, 20, 21, 22, 23] 20 rfl

theorem witness3_G32_12 : ∃ S : Nat → Bool, AP3Free32 G32_12 S ∧ Card32 S = 9 :=
  checkAP3Witness32_sound G32_12 [0, 2, 4, 6, 21, 25, 27, 30, 31] 9 rfl

theorem witness4_G32_12 : ∃ S : Nat → Bool, AP4Free32 G32_12 S ∧ Card32 S = 17 :=
  checkAP4Witness32_sound G32_12 [0, 2, 5, 7, 11, 13, 15, 18, 20, 21, 23, 25, 26, 27, 29, 30, 31] 17 rfl

theorem witness3_G32_Pauli2 : ∃ S : Nat → Bool, AP3Free32 G32_Pauli2 S ∧ Card32 S = 16 :=
  checkAP3Witness32_sound G32_Pauli2 [0, 1, 2, 3, 8, 9, 10, 11, 16, 17, 18, 19, 24, 25, 26, 27] 16 rfl

theorem witness4_G32_Pauli2 : ∃ S : Nat → Bool, AP4Free32 G32_Pauli2 S ∧ Card32 S = 18 :=
  checkAP4Witness32_sound G32_Pauli2 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 16, 17, 18, 19, 24, 25, 26, 27] 18 rfl

theorem witness3_G32_50 : ∃ S : Nat → Bool, AP3Free32 G32_50 S ∧ Card32 S = 16 :=
  checkAP3Witness32_sound G32_50 [2, 3, 6, 7, 8, 9, 12, 13, 16, 17, 20, 21, 26, 27, 30, 31] 16 rfl

theorem witness4_G32_50 : ∃ S : Nat → Bool, AP4Free32 G32_50 S ∧ Card32 S = 20 :=
  checkAP4Witness32_sound G32_50 [0, 1, 4, 5, 10, 11, 14, 15, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30, 31] 20 rfl


end NonAbelianOrder32
