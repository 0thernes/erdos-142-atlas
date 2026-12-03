import NonAbelianOrder32Defs

/-!
# Order-32 32-Bit Disjoint-Packing & Branching Certificate Engine

Zero-Mathlib, zero-`native_decide` constructive upper-bound verifier for `Upper4_32 T k`.
Uses left-translation symmetry (`0 ∈ S`, `cur = 1`, `avail = 4294967294`, `availPop = 31`)
and tracks `availPop` incrementally so leaf checks (`.count`, `.pack`) run in O(1) time.
-/

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 1000000

namespace NonAbelianOrder32

def hitEdge32 (S e : Nat) : Bool := (S &&& e) == e

def maskOf4_32 (a b c d : Nat) : Nat :=
  (1 <<< a) ||| (1 <<< b) ||| (1 <<< c) ||| (1 <<< d)

def popcount32 (S : Nat) : Nat :=
  ((List.range 32).filter (fun i => S.testBit i)).length

def missCount32 (S m : Nat) : Nat :=
  ((List.range 32).filter (fun i => m.testBit i && !S.testBit i)).length

def SubMask32 (cur S : Nat) : Prop :=
  ∀ i : Nat, cur.testBit i = true → S.testBit i = true

private theorem testBit_of_hitEdge32 {S e : Nat} (h : hitEdge32 S e = true) {i : Nat}
    (hi : e.testBit i = true) : S.testBit i = true := by
  unfold hitEdge32 at h
  have heq : (S &&& e) = e := beq_iff_eq.mp h
  have hb := congrArg (fun x => x.testBit i) heq
  rw [Nat.testBit_and, hi, Bool.and_true] at hb
  exact hb

/-! ### Balanced BST for O(log |E|) Edge Lookup -/

inductive NatBST32 where
  | leaf
  | node (v : Nat) (l r : NatBST32)

def insertBST32 (x : Nat) : NatBST32 → NatBST32
  | .leaf => .node x .leaf .leaf
  | .node v l r =>
      if x == v then .node v l r
      else if x < v then .node v (insertBST32 x l) r
      else .node v l (insertBST32 x r)

def ofListBST32Aux : List Nat → NatBST32 → NatBST32
  | [], t => t
  | x :: xs, t => ofListBST32Aux xs (insertBST32 x t)

def ofListBST32 (L : List Nat) : NatBST32 := ofListBST32Aux L .leaf

def memBST32 (x : Nat) : NatBST32 → Bool
  | .leaf => false
  | .node v l r =>
      if x == v then true
      else if x < v then memBST32 x l
      else memBST32 x r

private theorem memBST32_insert_imp {x y : Nat} {t : NatBST32} :
    memBST32 x (insertBST32 y t) = true → x = y ∨ memBST32 x t = true := by
  induction t with
  | leaf =>
    simp only [insertBST32, memBST32]
    intro h
    by_cases hxy : x = y
    · exact Or.inl hxy
    · have hb : (x == y) = false := beq_false_of_ne hxy
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      split at h <;> exact False.elim (Bool.false_ne_true h)
  | node v l r ihl ihr =>
    simp only [insertBST32]
    by_cases hyv : y = v
    · subst hyv; simp only [beq_self_eq_true, ↓reduceIte]; exact Or.inr
    · have hbyv : (y == v) = false := beq_false_of_ne hyv
      simp only [hbyv, Bool.false_eq_true, ↓reduceIte]
      by_cases hyl : y < v
      · simp only [hyl, ↓reduceIte, memBST32]
        intro h
        by_cases hxv : x = v
        · subst hxv; right; simp
        · have hbxv : (x == v) = false := beq_false_of_ne hxv
          simp only [hbxv, Bool.false_eq_true, ↓reduceIte] at h ⊢
          by_cases hxl : x < v
          · simp only [hxl, ↓reduceIte] at h ⊢; exact ihl h
          · simp only [hxl, ↓reduceIte] at h ⊢; exact Or.inr h
      · simp only [hyl, ↓reduceIte, memBST32]
        intro h
        by_cases hxv : x = v
        · subst hxv; right; simp
        · have hbxv : (x == v) = false := beq_false_of_ne hxv
          simp only [hbxv, Bool.false_eq_true, ↓reduceIte] at h ⊢
          by_cases hxl : x < v
          · simp only [hxl, ↓reduceIte] at h ⊢; exact Or.inr h
          · simp only [hxl, ↓reduceIte] at h ⊢; exact ihr h

theorem mem_of_memBST32_ofListBST32 {L : List Nat} {x : Nat}
    (h : memBST32 x (ofListBST32 L) = true) : x ∈ L := by
  have haux : ∀ (xs : List Nat) (t : NatBST32),
      memBST32 x (ofListBST32Aux xs t) = true → x ∈ xs ∨ memBST32 x t = true := by
    intro xs
    induction xs with
    | nil => intro t ht; exact Or.inr ht
    | cons y ys ih =>
      intro t ht
      rcases ih (insertBST32 y t) ht with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem y h1)
      · rcases memBST32_insert_imp h2 with rfl | h3
        · exact Or.inl (List.mem_cons_self ..)
        · exact Or.inr h3
  rcases haux L .leaf h with hmem | hleaf
  · exact hmem
  · exact False.elim (Bool.false_ne_true hleaf)

/-! ### Predicate-to-Bitmask Conversion & Valid 4-AP Edge Check -/

def maskOfPredAux (S : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => maskOfPredAux S n ||| (if S n then (1 <<< n) else 0)

def maskOfPred32 (S : Nat → Bool) : Nat := maskOfPredAux S 32

private theorem maskOfPredAux_testBit (S : Nat → Bool) :
    ∀ (n i : Nat), (maskOfPredAux S n).testBit i = (decide (i < n) && S i)
  | 0, i => by simp [maskOfPredAux]
  | n + 1, i => by
    unfold maskOfPredAux
    rw [Nat.testBit_or, maskOfPredAux_testBit S n i]
    by_cases hin : i < n
    · have hne : n ≠ i := by omega
      have hlt1 : decide (i < n) = true := decide_eq_true hin
      have hlt2 : decide (i < n + 1) = true := decide_eq_true (by omega)
      cases hSn : S n <;> simp [hlt1, hlt2, Nat.one_shiftLeft, hne]
    · by_cases heq : i = n
      · subst heq
        cases hSi : S i <;> simp [Nat.one_shiftLeft]
      · have hlt1 : decide (i < n) = false := decide_eq_false hin
        have hlt2 : decide (i < n + 1) = false := decide_eq_false (by omega)
        have hne : n ≠ i := fun h => heq h.symm
        cases hSn : S n <;> simp [hlt1, hlt2, Nat.one_shiftLeft, hne]

theorem maskOfPred32_testBit (S : Nat → Bool) {i : Nat} (hi : i < 32) :
    (maskOfPred32 S).testBit i = S i := by
  unfold maskOfPred32
  rw [maskOfPredAux_testBit, decide_eq_true hi, Bool.true_and]

theorem popcount32_maskOfPred32 (S : Nat → Bool) :
    popcount32 (maskOfPred32 S) = Card32 S := by
  unfold popcount32 Card32
  congr 1
  apply List.filter_congr
  intro i hi
  exact maskOfPred32_testBit S (List.mem_range.mp hi)

def avoidsEdges32 (E : List Nat) (M : Nat) : Bool :=
  E.all (fun e => !hitEdge32 M e)

def checkValidAP4Edges32 (T : Table32) (EW : List (Nat × Nat × Nat)) : Bool :=
  EW.all fun (e, a, g) =>
    let t1 := mul32 T a g
    let t2 := mul32 T t1 g
    let t3 := mul32 T t2 g
    decide (a < 32) && decide (g < 32) &&
    (a != t1) && (a != t2) && (a != t3) && (t1 != t2) && (t1 != t3) && (t2 != t3) &&
    (maskOf4_32 a t1 t2 t3 == e)

theorem avoidsEdges32_of_ap4Free {T : Table32} (hG : IsGroup32 T)
    {EW : List (Nat × Nat × Nat)} (hV : checkValidAP4Edges32 T EW = true)
    {S : Nat → Bool} (hfree : AP4Free32 T S) :
    avoidsEdges32 (EW.map Prod.fst) (maskOfPred32 S) = true := by
  unfold checkValidAP4Edges32 at hV
  rw [List.all_eq_true] at hV
  unfold avoidsEdges32
  rw [List.all_eq_true]
  intro e he
  obtain ⟨⟨e', a, g⟩, hmem, rfl⟩ := List.mem_map.mp he
  have hc := hV (e', a, g) hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ha32, hg32⟩, d01⟩, d02⟩, d03⟩, d12⟩, d13⟩, d23⟩, heq⟩ := hc
  subst heq
  cases hh : hitEdge32 (maskOfPred32 S) (maskOf4_32 a (mul32 T a g) (mul32 T (mul32 T a g) g) (mul32 T (mul32 T (mul32 T a g) g) g)) with
  | false => rfl
  | true =>
    exfalso
    have ht1 : mul32 T a g < 32 := hG.closed a ha32 g hg32
    have ht2 : mul32 T (mul32 T a g) g < 32 := hG.closed _ ht1 g hg32
    have ht3 : mul32 T (mul32 T (mul32 T a g) g) g < 32 := hG.closed _ ht2 g hg32
    have hbit : ∀ z, z < 32 → (maskOf4_32 a (mul32 T a g) (mul32 T (mul32 T a g) g) (mul32 T (mul32 T (mul32 T a g) g) g)).testBit z = true → S z = true := by
      intro z hz hmz
      have hM := testBit_of_hitEdge32 hh hmz
      rwa [maskOfPred32_testBit S hz] at hM
    apply hfree a ha32 g hg32 d01 d02 d03 d12 d13 d23
    refine ⟨hbit a ha32 ?_, hbit _ ht1 ?_, hbit _ ht2 ?_, hbit _ ht3 ?_⟩ <;>
      simp [maskOf4_32, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]

/-! ### 32-Bit Popcount / MissCount / Disjoint-Packing Engine -/

private theorem filter_partition_length32 (L : List Nat) (p q : Nat → Bool) :
    (L.filter (fun i => p i && q i)).length + (L.filter (fun i => p i && !q i)).length =
      (L.filter p).length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases p x <;> cases q x <;> simp <;> omega

private theorem filter_length_mono32 (L : List Nat) (p q : Nat → Bool)
    (h : ∀ i ∈ L, p i = true → q i = true) :
    (L.filter p).length ≤ (L.filter q).length := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    have hxs := ih (fun i hi => h i (List.mem_cons_of_mem x hi))
    simp only [List.filter_cons]
    cases hp : p x with
    | false => cases hq : q x <;> simp <;> omega
    | true =>
      have hqx := h x (List.mem_cons_self ..) hp
      simp [hqx]; omega

private theorem filter_disjoint_or_length32 (L : List Nat) (p q : Nat → Bool)
    (hdisj : ∀ i ∈ L, !(p i && q i) = true) :
    (L.filter (fun i => p i || q i)).length = (L.filter p).length + (L.filter q).length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    have hxs := ih (fun i hi => hdisj i (List.mem_cons_of_mem x hi))
    have hx := hdisj x (List.mem_cons_self ..)
    simp only [List.filter_cons]
    cases hp : p x <;> cases hq : q x <;> simp [hp, hq] at hx ⊢ <;> omega

theorem popcount32_add_missCount32 (S avail : Nat) :
    popcount32 (S &&& avail) + missCount32 S avail = popcount32 avail := by
  unfold popcount32 missCount32
  have h1 : (List.range 32).filter (fun i => (S &&& avail).testBit i) =
      (List.range 32).filter (fun i => avail.testBit i && S.testBit i) := by
    congr 1; funext i; rw [Nat.testBit_and, Bool.and_comm]
  rw [h1]
  exact filter_partition_length32 (List.range 32) (fun i => avail.testBit i) (fun i => S.testBit i)

theorem missCount32_mono (S m1 m2 : Nat) (h : SubMask32 m1 m2) :
    missCount32 S m1 ≤ missCount32 S m2 := by
  unfold missCount32
  apply filter_length_mono32
  intro i _ hi
  simp only [Bool.and_eq_true] at hi ⊢
  exact ⟨h i hi.1, hi.2⟩

theorem missCount32_disjoint_or (S m1 m2 : Nat) (hdisj : (m1 &&& m2) = 0) :
    missCount32 S (m1 ||| m2) = missCount32 S m1 + missCount32 S m2 := by
  unfold missCount32
  have heq : (List.range 32).filter (fun i => (m1 ||| m2).testBit i && !S.testBit i) =
      (List.range 32).filter (fun i => (m1.testBit i && !S.testBit i) || (m2.testBit i && !S.testBit i)) := by
    congr 1; funext i
    rw [Nat.testBit_or]
    cases m1.testBit i <;> cases m2.testBit i <;> cases S.testBit i <;> rfl
  rw [heq]
  apply filter_disjoint_or_length32
  intro i _
  have hbit := congrArg (fun x => x.testBit i) hdisj
  rw [Nat.testBit_and, Nat.zero_testBit] at hbit
  cases hm1 : m1.testBit i <;> cases hm2 : m2.testBit i <;> simp [hm1, hm2] at hbit ⊢

theorem missCount32_edge_pos {S avail cur e : Nat}
    (h32 : ∀ i, e.testBit i = true → i < 32)
    (heSub : (e &&& (cur ||| avail)) = e)
    (hcurS : SubMask32 cur S)
    (hno : hitEdge32 S e = false) :
    1 ≤ missCount32 S (e &&& avail) := by
  unfold missCount32
  cases hlen : ((List.range 32).filter (fun i => (e &&& avail).testBit i && !S.testBit i)).length with
  | succ _ => omega
  | zero =>
    exfalso
    have hnil : (List.range 32).filter (fun i => (e &&& avail).testBit i && !S.testBit i) = [] :=
      List.eq_nil_of_length_eq_zero hlen
    have hhit : hitEdge32 S e = true := by
      unfold hitEdge32
      apply beq_iff_eq.mpr
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and]
      cases hei : e.testBit i with
      | false => simp
      | true =>
        simp only [Bool.and_true]
        have hi32 : i < 32 := h32 i hei
        have hca := congrArg (fun x => x.testBit i) heSub
        rw [Nat.testBit_and, Nat.testBit_or, hei, Bool.true_and] at hca
        cases hci : cur.testBit i with
        | true => exact hcurS i hci
        | false =>
          rw [hci, Bool.false_or] at hca
          cases hSi : S.testBit i with
          | true => rfl
          | false =>
            have hmem : i ∈ (List.range 32).filter (fun j => (e &&& avail).testBit j && !S.testBit j) := by
              rw [List.mem_filter]
              exact ⟨List.mem_range.mpr hi32, by rw [Nat.testBit_and, hei, hca, hSi]; rfl⟩
            rw [hnil] at hmem
            cases hmem
    rw [hhit] at hno
    exact Bool.noConfusion hno

inductive UpperCert32 where
  | count
  | hit (e : Nat)
  | pack (es : List Nat)
  | split (v : Nat) (cIn cOut : UpperCert32)

def checkPack32 (T : NatBST32) (avail cur used : Nat) : List Nat → Bool
  | [] => true
  | e :: es =>
      let rem := e &&& avail
      memBST32 e T &&
      ((e &&& (cur ||| avail)) == e) &&
      ((rem &&& used) == 0) &&
      checkPack32 T avail cur (used ||| rem) es

def checkUpperCert32 (T : NatBST32) (avail availPop cur need : Nat) : UpperCert32 → Bool
  | .count => decide (availPop < need)
  | .hit e => memBST32 e T && hitEdge32 cur e
  | .pack es =>
      decide (es.length ≤ availPop) &&
      decide (availPop - es.length < need) &&
      checkPack32 T avail cur 0 es
  | .split v cIn cOut =>
      decide (v < 32) && avail.testBit v && (need != 0) && (availPop != 0) &&
      let av2 := avail ^^^ (1 <<< v)
      checkUpperCert32 T av2 (availPop - 1) (cur ||| (1 <<< v)) (need - 1) cIn &&
      checkUpperCert32 T av2 (availPop - 1) cur need cOut

theorem checkPack32_sound {E : List Nat} {avail cur S : Nat}
    (h32ca : ∀ i, (cur ||| avail).testBit i = true → i < 32)
    (hcurS : SubMask32 cur S)
    (hS : avoidsEdges32 E S = true) :
    ∀ (es : List Nat) (used : Nat),
      SubMask32 used avail →
      checkPack32 (ofListBST32 E) avail cur used es = true →
      missCount32 S used + es.length ≤ missCount32 S avail
  | [], used, hsub, _ => by
      simp only [List.length_nil, Nat.add_zero]
      exact missCount32_mono S used avail hsub
  | e :: es, used, hsub, hchk => by
      simp only [checkPack32, Bool.and_eq_true, beq_iff_eq] at hchk
      obtain ⟨⟨⟨hmem, heSub⟩, hdisj⟩, hrest⟩ := hchk
      have heIn : e ∈ E := mem_of_memBST32_ofListBST32 hmem
      have hno : hitEdge32 S e = false := by
        unfold avoidsEdges32 at hS
        have := (List.all_eq_true.mp hS) e heIn
        simpa using this
      have he32 : ∀ i, e.testBit i = true → i < 32 := by
        intro i hei
        have h := congrArg (fun x => x.testBit i) heSub
        rw [Nat.testBit_and, hei, Bool.true_and] at h
        exact h32ca i h
      have hpos : 1 ≤ missCount32 S (e &&& avail) := missCount32_edge_pos he32 heSub hcurS hno
      have hsub' : SubMask32 (used ||| (e &&& avail)) avail := by
        intro i hi
        rw [Nat.testBit_or, Bool.or_eq_true] at hi
        cases hi with
        | inl h1 => exact hsub i h1
        | inr h2 => rw [Nat.testBit_and, Bool.and_eq_true] at h2; exact h2.2
      have hrec := checkPack32_sound h32ca hcurS hS es (used ||| (e &&& avail)) hsub' hrest
      have hdisj' : (used &&& (e &&& avail)) = 0 := by rw [Nat.and_comm]; exact hdisj
      rw [missCount32_disjoint_or S used (e &&& avail) hdisj'] at hrec
      simp only [List.length_cons]
      omega

private theorem popcount32_split_bit (S avail v : Nat) (hv32 : v < 32) (hav : avail.testBit v = true) :
    popcount32 (S &&& avail) =
      (if S.testBit v then 1 else 0) + popcount32 (S &&& (avail ^^^ (1 <<< v))) := by
  unfold popcount32
  have hgen : ∀ n : Nat,
      ((List.range n).filter (fun i => (S &&& avail).testBit i)).length =
        (if v < n && S.testBit v then 1 else 0) +
        ((List.range n).filter (fun i => (S &&& (avail ^^^ (1 <<< v))).testBit i)).length := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.filter_append, List.filter_append, List.length_append, List.length_append, ih]
      simp only [List.filter_cons, List.filter_nil]
      by_cases hkv : k = v
      · subst hkv
        have hb1 : (S &&& avail).testBit k = S.testBit k := by rw [Nat.testBit_and, hav, Bool.and_true]
        have hb2 : (S &&& (avail ^^^ (1 <<< k))).testBit k = false := by
          rw [Nat.testBit_and, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
          simp [hav]
        have hlt1 : decide (k < k) = false := decide_eq_false (Nat.lt_irrefl k)
        have hlt2 : decide (k < k + 1) = true := decide_eq_true (Nat.lt_succ_self k)
        rw [hb1, hb2, hlt1, hlt2]
        cases S.testBit k <;> simp <;> omega
      · have hb : (S &&& (avail ^^^ (1 <<< v))).testBit k = (S &&& avail).testBit k := by
          rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
          have hne : decide (v = k) = false := decide_eq_false (Ne.symm hkv)
          simp [hne]
        have hiff : decide (v < k + 1) = decide (v < k) := by
          by_cases hvk : v < k
          · rw [decide_eq_true hvk, decide_eq_true (by omega)]
          · rw [decide_eq_false hvk, decide_eq_false (by omega)]
        rw [hb, hiff]
        cases (S &&& avail).testBit k <;> simp <;> omega
  have h32 := hgen 32
  simpa [hv32] using h32

private theorem popcount32_clear_bit (avail v : Nat) (hv32 : v < 32) (hav : avail.testBit v = true) :
    popcount32 avail = 1 + popcount32 (avail ^^^ (1 <<< v)) := by
  have h := popcount32_split_bit avail avail v hv32 hav
  have ha1 : avail &&& avail = avail := by
    apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and]; cases avail.testBit i <;> rfl
  have ha2 : avail &&& (avail ^^^ (1 <<< v)) = avail ^^^ (1 <<< v) := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
    by_cases hvi : v = i
    · subst hvi; simp [hav]
    · have hne : decide (v = i) = false := decide_eq_false hvi
      simp only [hne, Bool.xor_false]
      cases avail.testBit i <;> rfl
  rw [ha1, ha2, hav] at h
  simpa using h

theorem checkUpperCert32_sound {E : List Nat} {S : Nat} (hS : avoidsEdges32 E S = true) :
    ∀ (c : UpperCert32) (avail availPop cur need : Nat),
      popcount32 avail = availPop →
      (∀ i, (cur ||| avail).testBit i = true → i < 32) →
      SubMask32 cur S →
      checkUpperCert32 (ofListBST32 E) avail availPop cur need c = true →
      popcount32 (S &&& avail) < need
  | .count, avail, availPop, _, need, hpop, _, _, hchk => by
      simp only [checkUpperCert32, decide_eq_true_eq] at hchk
      have hle := popcount32_add_missCount32 S avail
      omega
  | .hit e, _, _, cur, _, _, _, hcurS, hchk => by
      exfalso
      simp only [checkUpperCert32, Bool.and_eq_true] at hchk
      have heIn : e ∈ E := mem_of_memBST32_ofListBST32 hchk.1
      have hhitS : hitEdge32 S e = true := by
        unfold hitEdge32
        apply beq_iff_eq.mpr
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_and]
        cases hei : e.testBit i with
        | false => simp
        | true =>
          simp only [Bool.and_true]
          exact hcurS i (testBit_of_hitEdge32 hchk.2 hei)
      unfold avoidsEdges32 at hS
      have hno := (List.all_eq_true.mp hS) e heIn
      rw [hhitS] at hno; exact Bool.noConfusion hno
  | .pack es, avail, availPop, cur, need, hpop, h32ca, hcurS, hchk => by
      simp only [checkUpperCert32, Bool.and_eq_true] at hchk
      have hle : es.length ≤ availPop := of_decide_eq_true hchk.1.1
      have hlt : availPop - es.length < need := of_decide_eq_true hchk.1.2
      have hpk := hchk.2
      have hsub0 : SubMask32 0 avail := fun i hi => by simp at hi
      have hmc := checkPack32_sound h32ca hcurS hS es 0 hsub0 hpk
      have h0 : missCount32 S 0 = 0 := by unfold missCount32; simp
      rw [h0, Nat.zero_add] at hmc
      have hpart := popcount32_add_missCount32 S avail
      omega
  | .split v cIn cOut, avail, availPop, cur, need, hpop, h32ca, hcurS, hchk => by
      simp only [checkUpperCert32, Bool.and_eq_true] at hchk
      have hv32 : v < 32 := of_decide_eq_true hchk.1.1.1.1
      have hav : avail.testBit v = true := hchk.1.1.1.2
      have hneed : need ≠ 0 := bne_iff_ne.mp hchk.1.1.2
      have hcIn := hchk.2.1
      have hcOut := hchk.2.2
      have hpop2 : popcount32 (avail ^^^ (1 <<< v)) = availPop - 1 := by
        have hclr := popcount32_clear_bit avail v hv32 hav
        omega
      have h32in : ∀ i, ((cur ||| (1 <<< v)) ||| (avail ^^^ (1 <<< v))).testBit i = true → i < 32 := by
        intro i hi
        rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow] at hi
        by_cases hvi : v = i
        · subst hvi; exact hv32
        · have hne : decide (v = i) = false := decide_eq_false hvi
          simp only [hne, Bool.or_false, Bool.xor_false] at hi
          exact h32ca i (by rw [Nat.testBit_or]; exact hi)
      have h32out : ∀ i, (cur ||| (avail ^^^ (1 <<< v))).testBit i = true → i < 32 := by
        intro i hi
        rw [Nat.testBit_or, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow] at hi
        by_cases hvi : v = i
        · subst hvi; exact hv32
        · have hne : decide (v = i) = false := decide_eq_false hvi
          simp only [hne, Bool.xor_false] at hi
          exact h32ca i (by rw [Nat.testBit_or]; exact hi)
      rw [popcount32_split_bit S avail v hv32 hav]
      cases hSv : S.testBit v with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact checkUpperCert32_sound hS cOut (avail ^^^ (1 <<< v)) (availPop - 1) cur need hpop2 h32out hcurS hcOut
      | true =>
        simp only [↓reduceIte]
        have hcurS1 : SubMask32 (cur ||| (1 <<< v)) S := by
          intro i hi
          rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hi
          cases hi with
          | inl h1 => exact hcurS i h1
          | inr h2 => subst h2; exact hSv
        have hrec := checkUpperCert32_sound hS cIn (avail ^^^ (1 <<< v)) (availPop - 1) (cur ||| (1 <<< v)) (need - 1) hpop2 h32in hcurS1 hcIn
        omega

def checkUpper4Z0_32 (T : Table32) (EW : List (Nat × Nat × Nat)) (k : Nat) (c : UpperCert32) : Bool :=
  checkValidAP4Edges32 T EW &&
  checkUpperCert32 (ofListBST32 (EW.map Prod.fst)) 4294967294 31 1 k c

theorem checkUpper4Z0_32_sound {T : Table32} (hG : IsGroup32 T)
    {EW : List (Nat × Nat × Nat)} {k : Nat} {c : UpperCert32}
    (h : checkUpper4Z0_32 T EW k c = true) :
    Upper4_32 T k := by
  unfold checkUpper4Z0_32 at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hV, hC⟩ := h
  intro S hfree
  by_cases hle : Card32 S ≤ k
  · exact hle
  · exfalso
    have hpos : 0 < Card32 S := by omega
    obtain ⟨S', hS0, hfree', hcard'⟩ := exists_zero_mem_ap4 hG hfree hpos
    let M := maskOfPred32 S'
    have hAv : avoidsEdges32 (EW.map Prod.fst) M = true := avoidsEdges32_of_ap4Free hG hV hfree'
    have hpop31 : popcount32 4294967294 = 31 := rfl
    have h32ca : ∀ i, (1 ||| 4294967294).testBit i = true → i < 32 := by
      intro i hi
      by_cases hlt : i < 32
      · exact hlt
      · exfalso
        have hge : 32 ≤ i := by omega
        have hdiv : 4294967295 / 2 ^ i = 0 := Nat.div_eq_of_lt (by
          have hpow : 4294967296 ≤ 2 ^ i := by
            have := Nat.pow_le_pow_right (by decide : 0 < 2) hge
            exact Nat.le_trans (by decide : 4294967296 ≤ 2 ^ 32) this
          omega)
        have hor : (1 ||| 4294967294 : Nat) = 4294967295 := rfl
        rw [hor] at hi
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv] at hi
    have hsub1 : SubMask32 1 M := by
      intro i hi
      have hi0 : i = 0 := by
        by_cases h0 : i = 0
        · exact h0
        · exfalso
          have hdiv : 1 / 2 ^ i = 0 := Nat.div_eq_of_lt (by
            have h1 : 1 ≤ i := by omega
            have hpow : 2 ≤ 2 ^ i := by
              have := Nat.pow_le_pow_right (by decide : 0 < 2) h1
              exact Nat.le_trans (by decide : 2 ≤ 2 ^ 1) this
            omega)
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv] at hi
      subst hi0
      rw [maskOfPred32_testBit S' (by omega)]
      exact hS0
    have hlt := checkUpperCert32_sound hAv c 4294967294 31 1 k hpop31 h32ca hsub1 hC
    have hM0 : M.testBit 0 = true := by rw [maskOfPred32_testBit S' (by omega)]; exact hS0
    have hsplit := popcount32_split_bit M 4294967295 0 (by omega) rfl
    have hxor : (4294967295 ^^^ (1 <<< 0) : Nat) = 4294967294 := rfl
    have hfull : popcount32 (M &&& 4294967295) = popcount32 M := by
      unfold popcount32
      congr 1; apply List.filter_congr
      intro i hi
      have hi32 : i < 32 := List.mem_range.mp hi
      have hall : (4294967295 : Nat).testBit i = true :=
        (by decide : ∀ x : Fin 32, (4294967295 : Nat).testBit x.val = true) ⟨i, hi32⟩
      rw [Nat.testBit_and, hall, Bool.and_true]
    rw [hxor, hfull, hM0] at hsplit
    simp only [↓reduceIte] at hsplit
    have hpc : popcount32 M = Card32 S' := popcount32_maskOfPred32 S'
    omega

end NonAbelianOrder32
