import Order64_Z8xZ8_LRAT_Certs

/-!
# Independent Pure-Kernel SAT/LRAT Proof of `α_4(ℤ_8 × ℤ_8) = 28`

This module proves `Order64Abelian.Z8xZ8.ExactMax 28` unconditionally inside Lean 4.35.0
using zero Mathlib, zero `sorry`, zero `native_decide`, and zero custom axioms, via:
1. Coset decomposition of `ℤ_8 × ℤ_8` modulo `2(ℤ_8 × ℤ_8) ≅ ℤ_4 × ℤ_4` into four
   size-16 cosets `C_{00}, C_{01}, C_{10}, C_{11}` and max-coset shift normalization
   (`|C_{00}| ≥ 8`, `|C_{pq}| ≤ |C_{00}|`, `(0,0) ∈ C_{00}`, `(0,1) ∉ C_{00}`).
2. Complete 14-bit sorted-cursor classification proving every 4-AP-free subset of `ℤ_4^2`
   with size `≥ 8` and `(0,0) ∈ S, (0,1) ∉ S` (`1,214` masks) lies in the `AGL(2, ℤ_4)`
   orbit of one of `11` canonical representatives.
3. Explicit `AGL(2, ℤ_8)` lifting of every `AGL(2, ℤ_4)` affine isomorphism (`det` odd mod 8,
   hence `det² ≡ 1 (mod 8)`), preserving 4-AP-freeness, total cardinality, and the max-coset
   caps while mapping `C_{00}` onto the canonical orbit representative.
4. Direct kernel verification (`LeanLRAT.checkLRAT` via pure `decide` in
   `Order64_Z8xZ8_LRAT_Certs.lean`) of all `11` projected 48-variable `LeanLRAT`
   unsatisfiability certificates (`4,786` RUP/LRAT steps), coupled with
   `LeanLRAT.lrat_unsat_sound` and framed Sinz sequential-counter extensions.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

namespace Order64Z8xZ8LRAT

open Order64Abelian LeanLRAT Order64Z8xZ8LRATData

private theorem mulZ8x8_eq_Z8xZ8 (u v : Fin 64) :
    (Z8xZ8.mul u v).val = mulZ8x8 u.val v.val := by
  change ((u.val / 8 + v.val / 8) % 8) * 8 + ((u.val % 8 + v.val % 8) % 8) =
    8 * ((u.val / 8 + v.val / 8) % 8) + ((u.val % 8 + v.val % 8) % 8)
  rw [Nat.mul_comm]

def mulZ4x4 (u v : Nat) : Nat :=
  4 * ((u / 4 + v / 4) % 4) + ((u % 4 + v % 4) % 4)

private theorem mulZ4x4_eq_Z4xZ4 (u v : Fin 16) :
    (Z4xZ4.mul u v).val = mulZ4x4 u.val v.val := by
  change ((u.val / 4 + v.val / 4) % 4) * 4 + ((u.val % 4 + v.val % 4) % 4) =
    4 * ((u.val / 4 + v.val / 4) % 4) + ((u.val % 4 + v.val % 4) % 4)
  rw [Nat.mul_comm]

/-! ## 1. Framed Soundness Bridge for `z8x8ProjCNF` -/

private theorem litVar_flipLit (l : Nat) : litVar (flipLit l) = litVar l := by
  unfold litVar flipLit
  by_cases h : l % 2 = 0
  · have hb : Nat.beq (Nat.mod l 2) 0 = true := Nat.beq_eq.mpr h
    simp only [hb, ↓reduceIte]
    change (l + 1) / 2 = l / 2
    omega
  · have hmod : l % 2 = 1 := by omega
    have hb : Nat.beq (Nat.mod l 2) 0 = false := by
      cases hc : Nat.beq (Nat.mod l 2) 0
      · rfl
      · exfalso; have h0 : l % 2 = 0 := Nat.beq_eq.mp hc; omega
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    change (l - 1) / 2 = l / 2
    omega

private theorem litVar_posLit (v : Nat) : litVar (posLit v) = v := by
  unfold litVar posLit; omega

private theorem litVar_negLit (v : Nat) : litVar (negLit v) = v := by
  unfold litVar negLit; omega

private theorem evalClause_congr_lt {α β : Nat → Bool} {bound : Nat} {c : Clause}
    (hagree : ∀ v, v < bound → α v = β v)
    (hlt : ∀ l ∈ c, litVar l < bound) :
    evalClause α c = evalClause β c := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    unfold evalClause
    simp only [List.any_cons]
    have hl : evalLit α l = evalLit β l := by
      unfold evalLit
      have hlv : l / 2 < bound := hlt l List.mem_cons_self
      rw [hagree (l / 2) hlv]
    have hls : ls.any (evalLit α) = ls.any (evalLit β) :=
      ih (fun l' hl' => hlt l' (List.mem_cons_of_mem l hl'))
    rw [hl, hls]

private theorem evalCNF_congr_lt {α β : Nat → Bool} {bound : Nat} {cnf : List Clause}
    (hagree : ∀ v, v < bound → α v = β v)
    (hlt : ∀ c ∈ cnf, ∀ l ∈ c, litVar l < bound) :
    evalCNF α cnf = evalCNF β cnf := by
  induction cnf with
  | nil => rfl
  | cons c cs ih =>
    unfold evalCNF
    simp only [List.all_cons]
    have hc : evalClause α c = evalClause β c :=
      evalClause_congr_lt hagree (hlt c List.mem_cons_self)
    have hcs : cs.all (evalClause α) = cs.all (evalClause β) :=
      ih (fun c' hc' => hlt c' (List.mem_cons_of_mem c hc'))
    rw [hc, hcs]

private theorem sinzVar_lt {auxBase k i j n : Nat}
    (hi : i < n - 1) (hj : j < k) (hk : 0 < k) (hkn : k < n) :
    sinzVar auxBase k i j < auxBase + sinzAuxCount n k := by
  unfold sinzVar sinzAuxCount
  simp only [hk, hkn, and_self, ↓reduceIte]
  have hm : (i + 1) * k ≤ (n - 1) * k := Nat.mul_le_mul_right k (by omega)
  rw [Nat.succ_mul] at hm
  omega

private theorem sinzAtMostLits_vars_lt (lits : List Lit) (k auxBase bound : Nat)
    (hlits : ∀ l ∈ lits, litVar l < bound)
    (haux : auxBase + sinzAuxCount lits.length k ≤ bound) :
    ∀ c ∈ sinzAtMostLits lits k auxBase, ∀ l ∈ c, litVar l < bound := by
  unfold sinzAtMostLits
  dsimp only
  by_cases hge : k ≥ lits.length
  · simp [hge]
  · simp only [hge, ↓reduceIte]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [beq_self_eq_true, ↓reduceIte]
      intro c hc l hl
      obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      subst hl
      rw [litVar_flipLit]
      exact hlits l0 hl0
    · have hkb : (k == 0) = false := by simp [hk0]
      simp only [hkb, Bool.false_eq_true, ↓reduceIte]
      have hkpos : 0 < k := by omega
      have hkn : k < lits.length := by omega
      have hgetD_lt : ∀ i, i < lits.length → litVar (lits.getD i 0) < bound := by
        intro i hi
        have h1 : lits.getD i 0 = lits[i] := by simp [List.getD_eq_getElem?_getD, hi]
        rw [h1]; exact hlits _ (List.getElem_mem hi)
      have hsv : ∀ i j, i < lits.length - 1 → j < k → sinzVar auxBase k i j < bound := by
        intro i j hi hj
        exact Nat.lt_of_lt_of_le (sinzVar_lt hi hj hkpos hkn) haux
      intro c hc l hl
      rw [List.mem_append, List.mem_append] at hc
      rcases hc with (hrow0 | hmid) | hlast
      · cases List.mem_cons.mp hrow0 with
        | inl h0 =>
          subst h0
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl
          · rw [litVar_flipLit]; exact hgetD_lt 0 (by omega)
          · rw [litVar_posLit]; exact hsv 0 0 (by omega) hkpos
        | inr htail =>
          obtain ⟨j0, hj0, rfl⟩ := List.mem_map.mp htail
          have hjlt := List.mem_range.mp hj0
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          subst hl
          rw [litVar_negLit]; exact hsv 0 (j0 + 1) (by omega) (by omega)
      · obtain ⟨i0, hi0, hmem⟩ := List.mem_flatMap.mp hmid
        have hi0lt := List.mem_range.mp hi0
        rw [List.mem_append, List.mem_append] at hmem
        rcases hmem with (hhead | hjcl) | htail
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hhead
          rcases hhead with rfl | rfl
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl
            · rw [litVar_flipLit]; exact hgetD_lt (i0 + 1) (by omega)
            · rw [litVar_posLit]; exact hsv (i0 + 1) 0 (by omega) hkpos
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl
            · rw [litVar_negLit]; exact hsv i0 0 (by omega) hkpos
            · rw [litVar_posLit]; exact hsv (i0 + 1) 0 (by omega) hkpos
        · obtain ⟨j0, hj0, hjmem⟩ := List.mem_flatMap.mp hjcl
          have hj0lt := List.mem_range.mp hj0
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hjmem
          rcases hjmem with rfl | rfl
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl
            · rw [litVar_flipLit]; exact hgetD_lt (i0 + 1) (by omega)
            · rw [litVar_negLit]; exact hsv i0 j0 (by omega) (by omega)
            · rw [litVar_posLit]; exact hsv (i0 + 1) (j0 + 1) (by omega) (by omega)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl
            · rw [litVar_negLit]; exact hsv i0 (j0 + 1) (by omega) (by omega)
            · rw [litVar_posLit]; exact hsv (i0 + 1) (j0 + 1) (by omega) (by omega)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at htail
          subst htail
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl
          · rw [litVar_flipLit]; exact hgetD_lt (i0 + 1) (by omega)
          · rw [litVar_negLit]; exact hsv i0 (k - 1) (by omega) (by omega)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlast
        subst hlast
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · rw [litVar_flipLit]; exact hgetD_lt (lits.length - 1) (by omega)
        · rw [litVar_negLit]; exact hsv (lits.length - 2) (k - 1) (by omega) (by omega)

private theorem sinzAtLeastVars_vars_lt (vars : List Nat) (m auxBase bound : Nat)
    (hvars : ∀ v ∈ vars, v < bound)
    (haux : auxBase + sinzAuxCount vars.length (vars.length - m) ≤ bound) :
    ∀ c ∈ sinzAtLeastVars vars m auxBase, ∀ l ∈ c, litVar l < bound := by
  unfold sinzAtLeastVars
  split
  · intro c hc l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    simp at hl
  · apply sinzAtMostLits_vars_lt
    · intro l hl
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hl
      rw [litVar_negLit]; exact hvars v hv
    · simpa [List.length_map] using haux

/-! ## 2. Coset Decomposition, Bijection Cardinality, and Bitmask Bridge -/

def cosetElem (p q : Nat) (hp : p < 2) (hq : q < 2) (i : Fin 16) : Fin 64 :=
  ⟨8 * (2 * (i.val / 4) + p) + (2 * (i.val % 4) + q), by omega⟩

def cosetSlice (S : Fin 64 → Bool) (p q : Nat) (hp : p < 2) (hq : q < 2) : Fin 16 → Bool :=
  fun i => S (cosetElem p q hp hq i)

private theorem cosetSlice_congr_pq (S : Fin 64 → Bool) {p1 p2 q1 q2 : Nat}
    (hp1 : p1 < 2) (hp2 : p2 < 2) (hq1 : q1 < 2) (hq2 : q2 < 2)
    (hp : p1 = p2) (hq : q1 = q2) :
    cosetSlice S p1 q1 hp1 hq1 = cosetSlice S p2 q2 hp2 hq2 := by
  subst hp; subst hq; rfl

private theorem fin64_eta_coset (e : Fin 64) (p q : Nat) (hp : p < 2) (hq : q < 2)
    (he1 : e.val / 8 % 2 = p) (he2 : e.val % 8 % 2 = q) :
    e = cosetElem p q hp hq ⟨4 * (e.val / 8 / 2) + e.val % 8 / 2, by omega⟩ := by
  apply Fin.ext
  unfold cosetElem
  dsimp only
  omega

private theorem testBit_one_shiftLeft (k i : Nat) :
    (1 <<< k).testBit i = decide (i = k) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hik : i = k
  · subst hik; simp
  · by_cases hle : k ≤ i
    · have hpos : ∃ d, i - k = d + 1 := ⟨i - k - 1, by omega⟩
      obtain ⟨d, hd⟩ := hpos
      have hf : (1 : Nat).testBit (d + 1) = false := by simp [Nat.testBit_succ]
      simp [hik, hle, hd, hf]
    · simp [hik, hle]

def mask16Go (f : Fin 16 → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let rest := mask16Go f k
    if h : k < 16 then
      if f ⟨k, h⟩ then rest ||| (1 <<< k) else rest
    else rest

def mask16Of (f : Fin 16 → Bool) : Nat := mask16Go f 16

private theorem mask16Go_testBit (f : Fin 16 → Bool) :
    ∀ (m j : Nat),
      (mask16Go f m).testBit j =
        if h : j < m ∧ j < 16 then f ⟨j, h.2⟩ else false := by
  intro m
  induction m with
  | zero => intro j; simp [mask16Go]
  | succ m ih =>
    intro j
    unfold mask16Go
    by_cases hm : m < 16
    · simp only [hm, ↓reduceDIte]
      cases hfm : f ⟨m, hm⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih j]
        by_cases hjm : j < m
        · split
          · split
            · rfl
            · omega
          · split
            · omega
            · rfl
        · by_cases hjeq : j = m
          · subst hjeq
            split
            · omega
            · split
              · exact hfm.symm
              · omega
          · split
            · omega
            · split
              · omega
              · rfl
      · simp only [↓reduceIte]
        rw [Nat.testBit_or, ih j, testBit_one_shiftLeft]
        by_cases hjm : j < m
        · have hne : j ≠ m := by omega
          simp only [hne, decide_false, Bool.or_false]
          split
          · split
            · rfl
            · omega
          · split
            · omega
            · rfl
        · by_cases hjeq : j = m
          · subst hjeq
            simp only [decide_true, Bool.or_true]
            split
            · exact hfm.symm
            · omega
          · simp only [hjeq, decide_false, Bool.or_false]
            split
            · omega
            · split
              · omega
              · rfl
    · simp only [hm, ↓reduceDIte]
      rw [ih j]
      split
      · split
        · rfl
        · omega
      · split
        · omega
        · rfl

private theorem mask16Of_testBit (f : Fin 16 → Bool) (i : Fin 16) :
    (mask16Of f).testBit i.val = f i := by
  unfold mask16Of
  rw [mask16Go_testBit]
  split
  · rfl
  · omega

private theorem mask16Of_testBit_ge16 (f : Fin 16 → Bool) {j : Nat} (hj : 16 ≤ j) :
    (mask16Of f).testBit j = false := by
  unfold mask16Of
  rw [mask16Go_testBit]
  split
  · omega
  · rfl

def maskCard16 (m : Nat) : Nat :=
  ((List.range 16).filter (fun i => m.testBit i)).length

private theorem finRange_map_val_eq_range (n : Nat) :
    (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp

private theorem subsetCard_eq_maskCard16 (f : Fin 16 → Bool) :
    subsetCard f = maskCard16 (mask16Of f) := by
  unfold subsetCard maskCard16
  rw [← finRange_map_val_eq_range 16, List.filter_map]
  have hfn : (fun i : Fin 16 => (mask16Of f).testBit i.val) = f := by
    funext i; exact mask16Of_testBit f i
  change ((List.finRange 16).filter f).length =
    (((List.finRange 16).filter (fun i : Fin 16 => (mask16Of f).testBit i.val)).map Fin.val).length
  rw [List.length_map, hfn]

private theorem subsetCard_comp_bij {n : Nat} (S : Fin n → Bool) (f g : Fin n → Fin n)
    (hfg : ∀ y, f (g y) = y) (hgf : ∀ x, g (f x) = x) :
    subsetCard (fun x => S (f x)) = subsetCard S := by
  unfold subsetCard
  have hinj : ∀ x y, f x = f y → x = y := fun x y h => by
    have := congrArg g h; rw [hgf, hgf] at this; exact this
  have hnd : ((List.finRange n).map f).Nodup :=
    (List.nodup_finRange n).map (f := f) (fun a b hne heq => hne (hinj a b heq))
  have hperm : ((List.finRange n).map f).Perm (List.finRange n) := by
    rw [List.perm_ext_iff_of_nodup hnd (List.nodup_finRange n)]
    intro y
    constructor
    · intro _; exact List.mem_finRange y
    · intro _; exact List.mem_map.mpr ⟨g y, List.mem_finRange _, hfg y⟩
  have hfilt := hperm.filter S
  have hlen := hfilt.length_eq
  rw [List.filter_map, List.length_map] at hlen
  exact hlen

private def allCosetElems : List (Fin 64) :=
  (List.finRange 16).map (cosetElem 0 0 (by omega) (by omega)) ++
  (List.finRange 16).map (cosetElem 0 1 (by omega) (by omega)) ++
  (List.finRange 16).map (cosetElem 1 0 (by omega) (by omega)) ++
  (List.finRange 16).map (cosetElem 1 1 (by omega) (by omega))

private theorem allCosetElems_nodup : allCosetElems.Nodup := by decide
private theorem allCosetElems_complete : ∀ x : Fin 64, x ∈ allCosetElems := by decide

private theorem z8x8_coset_card_sum (S : Fin 64 → Bool) :
    subsetCard S =
      subsetCard (cosetSlice S 0 0 (by omega) (by omega)) +
      subsetCard (cosetSlice S 0 1 (by omega) (by omega)) +
      subsetCard (cosetSlice S 1 0 (by omega) (by omega)) +
      subsetCard (cosetSlice S 1 1 (by omega) (by omega)) := by
  have hperm : allCosetElems.Perm (List.finRange 64) := by
    rw [List.perm_ext_iff_of_nodup allCosetElems_nodup (List.nodup_finRange 64)]
    intro x
    exact ⟨fun _ => List.mem_finRange x, fun _ => allCosetElems_complete x⟩
  have hlen := (hperm.filter S).length_eq
  unfold subsetCard cosetSlice
  rw [← hlen]
  unfold allCosetElems
  simp only [List.filter_append, List.length_append, List.filter_map, List.length_map]
  rfl

private theorem z8x8ProjCNF_sound (S : Fin 64 → Bool) (hfree : Z8xZ8.AP4Free S)
    (mask sz : Nat)
    (hmask : ∀ i : Fin 16, S (cosetElem 0 0 (by omega) (by omega) i) = mask.testBit i.val)
    (hsz : subsetCard (cosetSlice S 0 0 (by omega) (by omega)) = sz)
    (hcard : 29 ≤ subsetCard S)
    (h01 : subsetCard (cosetSlice S 0 1 (by omega) (by omega)) ≤ sz)
    (h10 : subsetCard (cosetSlice S 1 0 (by omega) (by omega)) ≤ sz)
    (h11 : subsetCard (cosetSlice S 1 1 (by omega) (by omega)) ≤ sz)
    (hunsat : ∀ α : Nat → Bool, ¬ (evalCNF α (z8x8ProjCNF mask sz) = true)) :
    False := by
  let α0 : Nat → Bool := fun v =>
    if h1 : v < 16 then S (cosetElem 0 1 (by omega) (by omega) ⟨v, h1⟩)
    else if h2 : v < 32 then S (cosetElem 1 0 (by omega) (by omega) ⟨v - 16, by omega⟩)
    else if h3 : v < 48 then S (cosetElem 1 1 (by omega) (by omega) ⟨v - 32, by omega⟩)
    else false
  have hcnt01 : countTrueVars α0 (List.range 16) = subsetCard (cosetSlice S 0 1 (by omega) (by omega)) := by
    unfold countTrueVars subsetCard cosetSlice
    rw [← finRange_map_val_eq_range 16, List.filter_map, List.length_map]
    apply congrArg List.length; apply List.filter_congr
    intro i _; simp [α0, i.isLt]
  have hcnt10 : countTrueVars α0 ((List.range 16).map (· + 16)) = subsetCard (cosetSlice S 1 0 (by omega) (by omega)) := by
    unfold countTrueVars subsetCard cosetSlice
    rw [← finRange_map_val_eq_range 16, List.map_map, List.filter_map, List.length_map]
    apply congrArg List.length; apply List.filter_congr
    intro i _
    have h1 : ¬ (i.val + 16 < 16) := by omega
    have h2 : i.val + 16 < 32 := by omega
    have hsub : i.val + 16 - 16 = i.val := by omega
    simp only [Function.comp_apply, α0, h1, ↓reduceDIte, h2, hsub]
  have hcnt11 : countTrueVars α0 ((List.range 16).map (· + 32)) = subsetCard (cosetSlice S 1 1 (by omega) (by omega)) := by
    unfold countTrueVars subsetCard cosetSlice
    rw [← finRange_map_val_eq_range 16, List.map_map, List.filter_map, List.length_map]
    apply congrArg List.length; apply List.filter_congr
    intro i _
    have h1 : ¬ (i.val + 32 < 16) := by omega
    have h2 : ¬ (i.val + 32 < 32) := by omega
    have h3 : i.val + 32 < 48 := by omega
    have hsub : i.val + 32 - 32 = i.val := by omega
    simp only [Function.comp_apply, α0, h1, h2, ↓reduceDIte, h3, hsub]
  have hr48 : List.range 48 = List.range 16 ++ (List.range 16).map (· + 16) ++ (List.range 16).map (· + 32) := by decide
  have hcnt48 : countTrueVars α0 (List.range 48) =
      subsetCard (cosetSlice S 0 1 (by omega) (by omega)) +
      subsetCard (cosetSlice S 1 0 (by omega) (by omega)) +
      subsetCard (cosetSlice S 1 1 (by omega) (by omega)) := by
    unfold countTrueVars
    rw [hr48, List.filter_append, List.filter_append, List.length_append, List.length_append]
    change countTrueVars α0 (List.range 16) +
      countTrueVars α0 ((List.range 16).map (· + 16)) +
      countTrueVars α0 ((List.range 16).map (· + 32)) = _
    rw [hcnt01, hcnt10, hcnt11]
  have hsum := z8x8_coset_card_sum S
  have hgeTot : 29 - sz ≤ countTrueVars α0 (List.range 48) := by omega
  have hdisj0 : ∀ v ∈ List.range 48,
      v < 48 ∨ 48 + sinzAuxCount (List.range 48).length ((List.range 48).length - (29 - sz)) ≤ v :=
    fun v hv => Or.inl (List.mem_range.mp hv)
  obtain ⟨α1, hagree1, hsat1⟩ := sinz_at_least_vars_extend α0 (List.range 48) (29 - sz) 48 hgeTot hdisj0
  have h1_lt48 : ∀ v, v < 48 → α1 v = α0 v := fun v hv => hagree1 v (Or.inl hv)
  have hlit01 : countTrueLits α1 coset01Lits ≤ sz := by
    have heq : countTrueLits α1 coset01Lits = countTrueVars α0 (List.range 16) := by
      unfold countTrueLits coset01Lits countTrueVars
      rw [List.filter_map, List.length_map]
      apply congrArg List.length; apply List.filter_congr; intro i hi
      have hi16 := List.mem_range.mp hi
      simp only [Function.comp_apply, evalLit_posLit]
      exact h1_lt48 i (by omega)
    omega
  have hlit10 : countTrueLits α1 coset10Lits ≤ sz := by
    have heq : countTrueLits α1 coset10Lits = countTrueVars α0 ((List.range 16).map (· + 16)) := by
      unfold countTrueLits coset10Lits countTrueVars
      rw [List.filter_map, List.length_map, List.filter_map, List.length_map]
      apply congrArg List.length; apply List.filter_congr; intro i hi
      have hi16 := List.mem_range.mp hi
      simp only [Function.comp_apply, evalLit_posLit]
      rw [h1_lt48 (16 + i) (by omega), show 16 + i = i + 16 by omega]
    omega
  have hlit11 : countTrueLits α1 coset11Lits ≤ sz := by
    have heq : countTrueLits α1 coset11Lits = countTrueVars α0 ((List.range 16).map (· + 32)) := by
      unfold countTrueLits coset11Lits countTrueVars
      rw [List.filter_map, List.length_map, List.filter_map, List.length_map]
      apply congrArg List.length; apply List.filter_congr; intro i hi
      have hi16 := List.mem_range.mp hi
      simp only [Function.comp_apply, evalLit_posLit]
      rw [h1_lt48 (32 + i) (by omega), show 32 + i = i + 32 by omega]
    omega
  have h48_le_aux1 : 48 ≤ projAux1 sz := by unfold projAux1; omega
  have haux1_le_aux2 : projAux1 sz ≤ projAux2 sz := by unfold projAux2; omega
  have haux2_le_aux3 : projAux2 sz ≤ projAux3 sz := by unfold projAux3; omega
  have hdisj1 : ∀ l ∈ coset01Lits, litVar l < projAux1 sz ∨ projAux1 sz + sinzAuxCount coset01Lits.length sz ≤ litVar l := by
    intro l hl; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
    have := List.mem_range.mp hi; rw [litVar_posLit]; exact Or.inl (by omega)
  obtain ⟨α2, hagree2, hsat2⟩ := sinz_at_most_lits_extend α1 coset01Lits sz (projAux1 sz) hlit01 hdisj1
  have h2_lt1 : ∀ v, v < projAux1 sz → α2 v = α1 v := fun v hv => hagree2 v (Or.inl hv)
  have hlit10_2 : countTrueLits α2 coset10Lits ≤ sz := by
    have heq : countTrueLits α2 coset10Lits = countTrueLits α1 coset10Lits := by
      unfold countTrueLits; apply congrArg List.length; apply List.filter_congr; intro l hl
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
      have := List.mem_range.mp hi
      rw [evalLit_posLit, evalLit_posLit, h2_lt1 (16 + i) (by omega)]
    omega
  have hdisj2 : ∀ l ∈ coset10Lits, litVar l < projAux2 sz ∨ projAux2 sz + sinzAuxCount coset10Lits.length sz ≤ litVar l := by
    intro l hl; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
    have := List.mem_range.mp hi; rw [litVar_posLit]; exact Or.inl (by omega)
  obtain ⟨α3, hagree3, hsat3⟩ := sinz_at_most_lits_extend α2 coset10Lits sz (projAux2 sz) hlit10_2 hdisj2
  have h3_lt2 : ∀ v, v < projAux2 sz → α3 v = α2 v := fun v hv => hagree3 v (Or.inl hv)
  have hlit11_3 : countTrueLits α3 coset11Lits ≤ sz := by
    have heq : countTrueLits α3 coset11Lits = countTrueLits α1 coset11Lits := by
      unfold countTrueLits; apply congrArg List.length; apply List.filter_congr; intro l hl
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
      have := List.mem_range.mp hi
      rw [evalLit_posLit, evalLit_posLit, h3_lt2 (32 + i) (by omega), h2_lt1 (32 + i) (by omega)]
    omega
  have hdisj3 : ∀ l ∈ coset11Lits, litVar l < projAux3 sz ∨ projAux3 sz + sinzAuxCount coset11Lits.length sz ≤ litVar l := by
    intro l hl; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
    have := List.mem_range.mp hi; rw [litVar_posLit]; exact Or.inl (by omega)
  obtain ⟨α4, hagree4, hsat4⟩ := sinz_at_most_lits_extend α3 coset11Lits sz (projAux3 sz) hlit11_3 hdisj3
  have h4_lt3 : ∀ v, v < projAux3 sz → α4 v = α3 v := fun v hv => hagree4 v (Or.inl hv)
  have h4_lt2 : ∀ v, v < projAux2 sz → α4 v = α2 v := fun v hv => by rw [h4_lt3 v (by omega), h3_lt2 v hv]
  have h4_lt1 : ∀ v, v < projAux1 sz → α4 v = α1 v := fun v hv => by rw [h4_lt2 v (by omega), h2_lt1 v hv]
  have h4_lt48 : ∀ v, v < 48 → α4 v = α0 v := fun v hv => by rw [h4_lt1 v (by omega), h1_lt48 v hv]
  have hsat1_4 : evalCNF α4 (sinzAtLeastVars (List.range 48) (29 - sz) 48) = true := by
    rw [evalCNF_congr_lt h4_lt1 (sinzAtLeastVars_vars_lt _ _ _ _ (fun v hv => by have := List.mem_range.mp hv; omega)
      (by simp [projAux1]))]
    exact hsat1
  have hsat2_4 : evalCNF α4 (sinzAtMostLits coset01Lits sz (projAux1 sz)) = true := by
    rw [evalCNF_congr_lt h4_lt2 (sinzAtMostLits_vars_lt _ _ _ _
      (fun l hl => by obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl; have := List.mem_range.mp hi; rw [litVar_posLit]; omega)
      (by simp [projAux2, coset01Lits]))]
    exact hsat2
  have hsat3_4 : evalCNF α4 (sinzAtMostLits coset10Lits sz (projAux2 sz)) = true := by
    rw [evalCNF_congr_lt h4_lt3 (sinzAtMostLits_vars_lt _ _ _ _
      (fun l hl => by obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl; have := List.mem_range.mp hi; rw [litVar_posLit]; omega)
      (by simp [projAux3, coset10Lits]))]
    exact hsat3
  have helemCode_sound : ∀ t : Fin 64,
      (elemCode mask t.val = 48 → S t = true) ∧
      (∀ v, elemCode mask t.val = v → v < 48 → α0 v = S t) := by
    intro t
    have hbit : 4 * (t.val / 8 / 2) + t.val % 8 / 2 < 16 := by omega
    unfold elemCode
    dsimp only
    by_cases hp0 : t.val / 8 % 2 = 0
    · by_cases hq0 : t.val % 8 % 2 = 0
      · have hcond : (t.val / 8 % 2 == 0 && t.val % 8 % 2 == 0) = true := by simp [hp0, hq0]
        simp only [hcond, ↓reduceIte]
        have hce := (fin64_eta_coset t 0 0 (by omega) (by omega) hp0 hq0).symm
        cases htb : mask.testBit (4 * (t.val / 8 / 2) + t.val % 8 / 2)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨fun h => by omega, fun v hv hlt => by omega⟩
        · simp only [↓reduceIte]
          constructor
          · intro _; rw [← hce, hmask]; exact htb
          · intro v hv hlt; omega
      · have hq1 : t.val % 8 % 2 = 1 := by omega
        have hcond1 : (t.val / 8 % 2 == 0 && t.val % 8 % 2 == 0) = false := by simp [hp0, hq1]
        have hcond2 : (t.val / 8 % 2 == 0 && t.val % 8 % 2 == 1) = true := by simp [hp0, hq1]
        simp only [hcond1, Bool.false_eq_true, ↓reduceIte, hcond2]
        have hce := (fin64_eta_coset t 0 1 (by omega) (by omega) hp0 hq1).symm
        refine ⟨fun h => by omega, fun v hv _ => ?_⟩
        subst hv
        dsimp only [α0]
        split
        · exact congrArg S hce
        · omega
    · have hp1 : t.val / 8 % 2 = 1 := by omega
      by_cases hq0 : t.val % 8 % 2 = 0
      · have hcond1 : (t.val / 8 % 2 == 0 && t.val % 8 % 2 == 0) = false := by simp [hp1]
        have hcond2 : (t.val / 8 % 2 == 0 && t.val % 8 % 2 == 1) = false := by simp [hp1]
        have hcond3 : (t.val / 8 % 2 == 1 && t.val % 8 % 2 == 0) = true := by simp [hp1, hq0]
        simp only [hcond1, hcond2, Bool.false_eq_true, ↓reduceIte, hcond3]
        have hce := (fin64_eta_coset t 1 0 (by omega) (by omega) hp1 hq0).symm
        refine ⟨fun h => by omega, fun v hv _ => ?_⟩
        subst hv
        dsimp only [α0]
        split
        · omega
        · split
          · have hfin : (⟨16 + (4 * (t.val / 8 / 2) + t.val % 8 / 2) - 16, by omega⟩ : Fin 16) =
                ⟨4 * (t.val / 8 / 2) + t.val % 8 / 2, hbit⟩ := by apply Fin.ext; dsimp only; omega
            rw [hfin]
            exact congrArg S hce
          · omega
      · have hq1 : t.val % 8 % 2 = 1 := by omega
        have hcond1 : (t.val / 8 % 2 == 0 && t.val % 8 % 2 == 0) = false := by simp [hp1]
        have hcond2 : (t.val / 8 % 2 == 0 && t.val % 8 % 2 == 1) = false := by simp [hp1]
        have hcond3 : (t.val / 8 % 2 == 1 && t.val % 8 % 2 == 0) = false := by simp [hq1]
        simp only [hcond1, hcond2, hcond3, Bool.false_eq_true, ↓reduceIte]
        have hce := (fin64_eta_coset t 1 1 (by omega) (by omega) hp1 hq1).symm
        refine ⟨fun h => by omega, fun v hv _ => ?_⟩
        subst hv
        dsimp only [α0]
        split
        · omega
        · split
          · omega
          · have hfin : (⟨32 + (4 * (t.val / 8 / 2) + t.val % 8 / 2) - 32, by omega⟩ : Fin 16) =
                ⟨4 * (t.val / 8 / 2) + t.val % 8 / 2, hbit⟩ := by apply Fin.ext; dsimp only; omega
            rw [hfin]
            exact congrArg S hce
  have hcode_le49 : ∀ t : Fin 64, elemCode mask t.val ≤ 49 := by
    intro t; unfold elemCode; dsimp only
    split
    · split <;> omega
    · split
      · omega
      · split <;> omega
  have hsatAP : evalCNF α4 (projAP4Clauses mask) = true := by
    rw [evalCNF_iff]
    intro c hc
    unfold projAP4Clauses at hc
    obtain ⟨a, ha, haMem⟩ := List.mem_flatMap.mp hc
    obtain ⟨g, hg, hgMem⟩ := List.mem_flatMap.mp haMem
    have halt : a < 64 := List.mem_range.mp ha
    have hglt : g < 64 := List.mem_range.mp hg
    dsimp only at hgMem
    split at hgMem
    · rename_i hcond
      split at hgMem
      · simp at hgMem
      · rename_i hno49
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hgMem
        subst hgMem
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hcond
        rcases hcond with ⟨⟨⟨⟨⟨h03lt, d01⟩, d02⟩, d12⟩, d13⟩, d23⟩
        have hne49 : elemCode mask a ≠ 49 ∧
            elemCode mask (mulZ8x8 a g) ≠ 49 ∧
            elemCode mask (mulZ8x8 (mulZ8x8 a g) g) ≠ 49 ∧
            elemCode mask (mulZ8x8 (mulZ8x8 (mulZ8x8 a g) g) g) ≠ 49 := by
          simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hno49
          exact ⟨hno49.1.1.1, hno49.1.1.2, hno49.1.2, hno49.2⟩
        let t0 : Fin 64 := ⟨a, halt⟩
        let gv : Fin 64 := ⟨g, hglt⟩
        let t1 := Z8xZ8.mul t0 gv
        let t2 := Z8xZ8.mul t1 gv
        let t3 := Z8xZ8.mul t2 gv
        have ht1 : t1.val = mulZ8x8 a g := mulZ8x8_eq_Z8xZ8 t0 gv
        have ht2 : t2.val = mulZ8x8 (mulZ8x8 a g) g := by rw [mulZ8x8_eq_Z8xZ8 t1 gv, ht1]
        have ht3 : t3.val = mulZ8x8 (mulZ8x8 (mulZ8x8 a g) g) g := by rw [mulZ8x8_eq_Z8xZ8 t2 gv, ht2]
        have hhit : ∀ t : Fin 64, elemCode mask t.val ≠ 49 → S t = false →
            elemCode mask t.val < 48 ∧ evalLit α4 (negLit (elemCode mask t.val)) = true := by
          intro t hne hSf
          have hle := hcode_le49 t
          have hne48 : elemCode mask t.val ≠ 48 := by
            intro h48; have := (helemCode_sound t).1 h48; rw [hSf] at this; cases this
          have hlt48 : elemCode mask t.val < 48 := by omega
          refine ⟨hlt48, ?_⟩
          rw [evalLit_negLit, h4_lt48 _ hlt48, (helemCode_sound t).2 _ rfl hlt48, hSf]; rfl
        rw [evalClause_iff]
        cases h0 : S t0
        · obtain ⟨hlt48, hev⟩ := hhit t0 hne49.1 h0
          refine ⟨negLit (elemCode mask t0.val), List.mem_map.mpr ⟨elemCode mask t0.val,
            List.mem_filter.mpr ⟨by simp [t0], decide_eq_true hlt48⟩, rfl⟩, hev⟩
        · cases h1 : S t1
          · obtain ⟨hlt48, hev⟩ := hhit t1 (by rw [ht1]; exact hne49.2.1) h1
            refine ⟨negLit (elemCode mask t1.val), List.mem_map.mpr ⟨elemCode mask t1.val,
              List.mem_filter.mpr ⟨by simp [ht1], decide_eq_true hlt48⟩, rfl⟩, hev⟩
          · cases h2 : S t2
            · obtain ⟨hlt48, hev⟩ := hhit t2 (by rw [ht2]; exact hne49.2.2.1) h2
              refine ⟨negLit (elemCode mask t2.val), List.mem_map.mpr ⟨elemCode mask t2.val,
                List.mem_filter.mpr ⟨by simp [ht2], decide_eq_true hlt48⟩, rfl⟩, hev⟩
            · cases h3 : S t3
              · obtain ⟨hlt48, hev⟩ := hhit t3 (by rw [ht3]; exact hne49.2.2.2) h3
                refine ⟨negLit (elemCode mask t3.val), List.mem_map.mpr ⟨elemCode mask t3.val,
                  List.mem_filter.mpr ⟨by simp [ht3], decide_eq_true hlt48⟩, rfl⟩, hev⟩
              · exfalso
                apply hfree
                refine ⟨t0, gv, h0, h1, h2, h3, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · intro h; exact d01 (by have := congrArg Fin.val h; rw [ht1] at this; exact this)
                · intro h; exact d02 (by have := congrArg Fin.val h; rw [ht2] at this; exact this)
                · intro h; have := congrArg Fin.val h; rw [ht3] at this; dsimp [t0] at this; omega
                · intro h; exact d12 (by have := congrArg Fin.val h; rw [ht1, ht2] at this; exact this)
                · intro h; exact d13 (by have := congrArg Fin.val h; rw [ht1, ht3] at this; exact this)
                · intro h; exact d23 (by have := congrArg Fin.val h; rw [ht2, ht3] at this; exact this)
    · simp at hgMem
  have hsatAll : evalCNF α4 (z8x8ProjCNF mask sz) = true := by
    unfold z8x8ProjCNF
    rw [evalCNF_append, evalCNF_append, evalCNF_append, evalCNF_append]
    rw [hsatAP, hsat1_4, hsat2_4, hsat3_4, hsat4]
    rfl
  exact hunsat α4 hsatAll

/-! ## 3. Complete 14-Bit Sorted-Cursor Orbit Classification of `ℤ_4^2` -/

private def isTrueZ4x4AP4 (ap : Nat) : Bool :=
  (List.range 16).any fun a =>
    (List.range 16).any fun g =>
      let t1 := mulZ4x4 a g
      let t2 := mulZ4x4 t1 g
      let t3 := mulZ4x4 t2 g
      (a != t1) && (a != t2) && (a != t3) &&
      (t1 != t2) && (t1 != t3) && (t2 != t3) &&
      (((1 <<< a) ||| (1 <<< t1) ||| (1 <<< t2) ||| (1 <<< t3)) == ap)

private theorem ap4MasksZ4x4_all_true : ap4MasksZ4x4.all isTrueZ4x4AP4 = true := by decide

private theorem z4x4_ap4free_avoids_masks (f : Fin 16 → Bool) (hfree : Z4xZ4.AP4Free f) :
    ap4MasksZ4x4.any (fun ap => (mask16Of f &&& ap) == ap) = false := by
  cases hc : ap4MasksZ4x4.any (fun ap => (mask16Of f &&& ap) == ap)
  · rfl
  · exfalso
    obtain ⟨ap, hapMem, hapHit⟩ := List.any_eq_true.mp hc
    have hapEq : (mask16Of f &&& ap) = ap := beq_iff_eq.mp hapHit
    have htrue := List.all_eq_true.mp ap4MasksZ4x4_all_true ap hapMem
    unfold isTrueZ4x4AP4 at htrue
    obtain ⟨a, ha, hg⟩ := List.any_eq_true.mp htrue
    obtain ⟨g, hgMem, hcond⟩ := List.any_eq_true.mp hg
    have halt : a < 16 := List.mem_range.mp ha
    have hglt : g < 16 := List.mem_range.mp hgMem
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨d01, d02⟩, d03⟩, d12⟩, d13⟩, d23⟩, hmaskEq⟩
    let aF : Fin 16 := ⟨a, halt⟩
    let gF : Fin 16 := ⟨g, hglt⟩
    let t1 := Z4xZ4.mul aF gF
    let t2 := Z4xZ4.mul t1 gF
    let t3 := Z4xZ4.mul t2 gF
    have ht1 : t1.val = mulZ4x4 a g := mulZ4x4_eq_Z4xZ4 aF gF
    have ht2 : t2.val = mulZ4x4 (mulZ4x4 a g) g := by rw [mulZ4x4_eq_Z4xZ4 t1 gF, ht1]
    have ht3 : t3.val = mulZ4x4 (mulZ4x4 (mulZ4x4 a g) g) g := by rw [mulZ4x4_eq_Z4xZ4 t2 gF, ht2]
    have hbitIn : ∀ x : Fin 16, ap.testBit x.val = true → f x = true := by
      intro x hx
      have h1 := congrArg (fun n => n.testBit x.val) hapEq
      rw [Nat.testBit_and, hx, Bool.and_true, mask16Of_testBit] at h1
      exact h1
    have hset : ∀ x : Fin 16,
        (((1 <<< a) ||| (1 <<< mulZ4x4 a g) |||
          (1 <<< mulZ4x4 (mulZ4x4 a g) g) |||
          (1 <<< mulZ4x4 (mulZ4x4 (mulZ4x4 a g) g) g)).testBit x.val = true) →
        ap.testBit x.val = true := fun x hx => by rw [← hmaskEq]; exact hx
    have m0 : f aF = true := hbitIn aF (hset aF (by simp [aF, Nat.testBit_or]))
    have m1 : f t1 = true := hbitIn t1 (hset t1 (by rw [ht1]; simp [Nat.testBit_or]))
    have m2 : f t2 = true := hbitIn t2 (hset t2 (by rw [ht2]; simp [Nat.testBit_or]))
    have m3 : f t3 = true := hbitIn t3 (hset t3 (by rw [ht3]; simp [Nat.testBit_or]))
    apply hfree
    refine ⟨aF, gF, m0, m1, m2, m3, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; exact d01 (by have := congrArg Fin.val h; rw [ht1] at this; exact this)
    · intro h; exact d02 (by have := congrArg Fin.val h; rw [ht2] at this; exact this)
    · intro h; exact d03 (by have := congrArg Fin.val h; rw [ht3] at this; exact this)
    · intro h; exact d12 (by have := congrArg Fin.val h; rw [ht1, ht2] at this; exact this)
    · intro h; exact d13 (by have := congrArg Fin.val h; rw [ht1, ht3] at this; exact this)
    · intro h; exact d23 (by have := congrArg Fin.val h; rw [ht2, ht3] at this; exact this)

/-- Sorted-cursor enumeration over bits `k+1..2` (starting at `k=14, mask=1, cnt=1`). -/
def checkZ4x4Cursor : Nat → Nat → Nat → List (Nat × Nat) → Option (List (Nat × Nat))
  | 0, mask, cnt, wits =>
    if cnt < 8 then some wits
    else if ap4MasksZ4x4.any (fun ap => (mask &&& ap) == ap) then some wits
    else match wits with
      | (m, _) :: rest => if m == mask then some rest else none
      | [] => none
  | k + 1, mask, cnt, wits =>
    if cnt + k + 1 < 8 then some wits
    else if ap4MasksZ4x4.any (fun ap => (mask &&& ap) == ap) then some wits
    else
      match checkZ4x4Cursor k mask cnt wits with
      | none => none
      | some wits1 => checkZ4x4Cursor k (mask ||| (1 <<< (k + 2))) (cnt + 1) wits1

private theorem checkZ4x4Cursor_ok :
    checkZ4x4Cursor 14 1 1 z4x4OrbitWits = some [] := by decide

private theorem mask_superset_ap4 {m1 m2 ap : Nat}
    (hsub : ∀ b, m1.testBit b = true → m2.testBit b = true)
    (h1 : (m1 &&& ap) = ap) : (m2 &&& ap) = ap := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_and]
  cases hap : ap.testBit b
  · simp
  · have hm1 := congrArg (fun n => n.testBit b) h1
    rw [Nat.testBit_and, hap, Bool.and_true] at hm1
    rw [hsub b hm1]; rfl

private theorem checkZ4x4Cursor_suffix :
    ∀ k mask cnt wits rem,
      checkZ4x4Cursor k mask cnt wits = some rem →
      ∀ x, x ∈ rem → x ∈ wits := by
  intro k
  induction k with
  | zero =>
    intro mask cnt wits rem h x hx
    unfold checkZ4x4Cursor at h
    split at h
    · injection h with heq; subst heq; exact hx
    · split at h
      · injection h with heq; subst heq; exact hx
      · cases wits with
        | nil => cases h
        | cons hd tl =>
          rcases hd with ⟨m, w⟩
          dsimp only at h
          split at h
          · injection h with heq; subst heq; exact List.mem_cons_of_mem (m, w) hx
          · cases h
  | succ k ih =>
    intro mask cnt wits rem h x hx
    unfold checkZ4x4Cursor at h
    split at h
    · injection h with heq; subst heq; exact hx
    · split at h
      · injection h with heq; subst heq; exact hx
      · cases h1 : checkZ4x4Cursor k mask cnt wits with
        | none => rw [h1] at h; cases h
        | some wits1 =>
          rw [h1] at h
          exact ih mask cnt wits wits1 h1 x (ih _ _ wits1 rem h x hx)

private theorem filter_length_le_add (l : List Nat) (P Q : Nat → Bool) (lo hi : Nat)
    (hagree : ∀ b ∈ l, ¬(lo ≤ b ∧ b < hi) → P b = Q b)
    (hzero : ∀ b ∈ l, lo ≤ b ∧ b < hi → Q b = false) :
    (l.filter P).length ≤
      (l.filter Q).length + (l.filter (fun b => decide (lo ≤ b ∧ b < hi))).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    have hih := ih (fun b hb => hagree b (List.mem_cons_of_mem x hb))
                   (fun b hb => hzero b (List.mem_cons_of_mem x hb))
    by_cases hx : lo ≤ x ∧ x < hi
    · have hQx := hzero x List.mem_cons_self hx
      have hdx : decide (lo ≤ x ∧ x < hi) = true := decide_eq_true hx
      simp only [hQx, hdx, ↓reduceIte, Bool.false_eq_true, List.length_cons]
      cases P x <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega
    · have hPQ := hagree x List.mem_cons_self hx
      have hdx : decide (lo ≤ x ∧ x < hi) = false := by
        cases hc : decide (lo ≤ x ∧ x < hi)
        · rfl
        · exact absurd (of_decide_eq_true hc) hx
      simp only [hPQ, hdx, Bool.false_eq_true, ↓reduceIte]
      cases Q x <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega

private theorem range16_window_le :
    ∀ k : Fin 15, ((List.range 16).filter (fun b => decide (2 ≤ b ∧ b < k.val + 2))).length ≤ k.val := by
  decide

private theorem filter_length_set_one_bit (l : List Nat) (hnd : l.Nodup) (m bit : Nat)
    (hmem : bit ∈ l) (hzero : m.testBit bit = false) :
    (l.filter (fun b => (m ||| (1 <<< bit)).testBit b)).length =
      (l.filter (fun b => m.testBit b)).length + 1 := by
  induction l with
  | nil => simp at hmem
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.filter_cons]
    by_cases hxb : x = bit
    · subst hxb
      have h1 : (m ||| (1 <<< x)).testBit x = true := by
        rw [Nat.testBit_or, testBit_one_shiftLeft]; simp
      have hxs : xs.filter (fun b => (m ||| (1 <<< x)).testBit b) = xs.filter (fun b => m.testBit b) := by
        apply List.filter_congr
        intro y hy
        have hne : y ≠ x := fun h => hnd.1 (h ▸ hy)
        rw [Nat.testBit_or, testBit_one_shiftLeft]; simp [hne]
      simp only [h1, hzero, hxs, ↓reduceIte, Bool.false_eq_true, List.length_cons]
    · have hmem' : bit ∈ xs := by
        cases List.mem_cons.mp hmem with
        | inl h => exact absurd h.symm hxb
        | inr h => exact h
      have hxEq : (m ||| (1 <<< bit)).testBit x = m.testBit x := by
        rw [Nat.testBit_or, testBit_one_shiftLeft]; simp [hxb]
      rw [hxEq]
      have hih := ih hnd.2 hmem'
      cases m.testBit x <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega

private theorem checkZ4x4Cursor_sound :
    ∀ k mask cnt wits rem,
      k ≤ 14 →
      checkZ4x4Cursor k mask cnt wits = some rem →
      ∀ full : Nat,
        (∀ b, b < 16 → mask.testBit b = true → full.testBit b = true) →
        (∀ b, 16 ≤ b → mask.testBit b = false ∧ full.testBit b = false) →
        (∀ b, (b < 2 ∨ k + 2 ≤ b) → b < 16 → full.testBit b = mask.testBit b) →
        (∀ b, 2 ≤ b → b < k + 2 → mask.testBit b = false) →
        cnt = maskCard16 mask →
        8 ≤ maskCard16 full →
        ap4MasksZ4x4.any (fun ap => (full &&& ap) == ap) = false →
        ∃ w, (full, w) ∈ wits := by
  intro k
  induction k with
  | zero =>
    intro mask cnt wits rem _ hchk full hsub hge16 hhi _ hcnt hcard hap
    have hEq : full = mask := by
      apply Nat.eq_of_testBit_eq
      intro b
      by_cases hb16 : b < 16
      · exact hhi b (by omega) hb16
      · have h16 := hge16 b (by omega)
        rw [h16.1, h16.2]
    subst hEq
    unfold checkZ4x4Cursor at hchk
    have hge8 : ¬ (cnt < 8) := by omega
    simp only [hge8, ↓reduceIte, hap, Bool.false_eq_true] at hchk
    cases wits with
    | nil => cases hchk
    | cons hd tl =>
      rcases hd with ⟨m, w⟩
      dsimp only at hchk
      split at hchk
      · rename_i hm
        have hmeq : m = full := beq_iff_eq.mp hm
        subst hmeq
        exact ⟨w, List.mem_cons_self⟩
      · cases hchk
  | succ k ih =>
    intro mask cnt wits rem hk14 hchk full hsub hge16 hhi hzero hcnt hcard hap
    have hleAdd := filter_length_le_add (List.range 16) (fun b => full.testBit b) (fun b => mask.testBit b) 2 (k + 3)
      (fun b hb hnot => hhi b (by omega) (List.mem_range.mp hb))
      (fun b hb hin => hzero b hin.1 hin.2)
    have hwin := range16_window_le ⟨k + 1, by omega⟩
    dsimp only at hwin
    rw [show k + 1 + 2 = k + 3 by omega] at hwin
    have hcardLe : maskCard16 full ≤ cnt + k + 1 := by
      unfold maskCard16 at *; omega
    have hnotlt : ¬ (cnt + k + 1 < 8) := by omega
    have hnoApMask : ap4MasksZ4x4.any (fun ap => (mask &&& ap) == ap) = false := by
      cases hma : ap4MasksZ4x4.any (fun ap => (mask &&& ap) == ap)
      · rfl
      · exfalso
        obtain ⟨ap, hapMem, hapHit⟩ := List.any_eq_true.mp hma
        have hfullHit : (full &&& ap) = ap := mask_superset_ap4 (fun b hb => by
          by_cases hb16 : b < 16
          · exact hsub b hb16 hb
          · rw [(hge16 b (by omega)).1] at hb; cases hb) (beq_iff_eq.mp hapHit)
        have htrue : ap4MasksZ4x4.any (fun ap => (full &&& ap) == ap) = true :=
          List.any_eq_true.mpr ⟨ap, hapMem, beq_iff_eq.mpr hfullHit⟩
        rw [hap] at htrue; cases htrue
    unfold checkZ4x4Cursor at hchk
    simp only [hnotlt, ↓reduceIte, hnoApMask, Bool.false_eq_true] at hchk
    cases h1 : checkZ4x4Cursor k mask cnt wits with
    | none => rw [h1] at hchk; cases hchk
    | some wits1 =>
      rw [h1] at hchk
      cases hbit : full.testBit (k + 2)
      · exact ih mask cnt wits wits1 (by omega) h1 full hsub hge16
          (fun b hbc hb16 => by
            by_cases hbeq : b = k + 2
            · subst hbeq; rw [hbit, hzero (k + 2) (by omega) (by omega)]
            · exact hhi b (by omega) hb16)
          (fun b h2 hlt => hzero b h2 (by omega))
          hcnt hcard hap
      · let mask1 := mask ||| (1 <<< (k + 2))
        have hbitLt16 : k + 2 < 16 := by omega
        have hcnt1 : cnt + 1 = maskCard16 mask1 := by
          unfold maskCard16
          rw [filter_length_set_one_bit (List.range 16) List.nodup_range mask (k + 2)
            (List.mem_range.mpr hbitLt16) (hzero (k + 2) (by omega) (by omega))]
          unfold maskCard16 at hcnt; omega
        obtain ⟨w, hw1⟩ := ih mask1 (cnt + 1) wits1 rem (by omega) hchk full
          (fun b hb16 hmb => by
            rw [Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq] at hmb
            rcases hmb with hm | rfl
            · exact hsub b hb16 hm
            · exact hbit)
          (fun b hb16 => by
            have hne : b ≠ k + 2 := by omega
            refine ⟨?_, (hge16 b hb16).2⟩
            rw [Nat.testBit_or, testBit_one_shiftLeft]
            simp [(hge16 b hb16).1, hne])
          (fun b hbc hb16 => by
            rw [Nat.testBit_or, testBit_one_shiftLeft]
            by_cases hbeq : b = k + 2
            · subst hbeq; simp [hbit]
            · simp only [hbeq, decide_false, Bool.or_false]
              exact hhi b (by omega) hb16)
          (fun b h2 hlt => by
            have hne : b ≠ k + 2 := by omega
            rw [Nat.testBit_or, testBit_one_shiftLeft]
            simp [hzero b h2 (by omega), hne])
          hcnt1 hcard hap
        exact ⟨w, checkZ4x4Cursor_suffix k mask cnt wits wits1 h1 _ hw1⟩

/-- Pointwise validation of every entry `(m, packed)` in `z4x4OrbitWits`. -/
def validWit (entry : Nat × Nat) : Bool :=
  let m := entry.1
  let packed := entry.2
  let orbIdx := packed % 16
  let r1 := packed / 16
  let a := r1 % 4
  let b := (r1 / 4) % 4
  let c := (r1 / 16) % 4
  let d := (r1 / 64) % 4
  let tx := (r1 / 256) % 4
  let ty := (r1 / 1024) % 4
  let pair := z8x8Orbits.getD orbIdx (0, 0)
  let sz := pair.1
  let omask := pair.2
  decide (orbIdx < 11) &&
  decide ((a * d + 3 * b * c) % 2 == 1) &&
  decide (maskCard16 omask == sz) &&
  (List.range 4).all fun u =>
    (List.range 4).all fun v =>
      let x := (a * u + b * v + tx) % 4
      let y := (c * u + d * v + ty) % 4
      m.testBit (4 * x + y) == omask.testBit (4 * u + v)

private theorem z4x4OrbitWits_all_valid : z4x4OrbitWits.all validWit = true := by decide

/-! ## 4. Group Automorphisms (`AGL(2, ℤ_8)` Lift) and Translation Reduction -/

private theorem z8x8_comm (x y : Fin 64) : Z8xZ8.mul x y = Z8xZ8.mul y x := by
  apply Fin.ext
  rw [mulZ8x8_eq_Z8xZ8, mulZ8x8_eq_Z8xZ8]
  unfold mulZ8x8
  omega

private theorem z8x8_inv_val (dx dy : Fin 8) :
    (Z8xZ8.inv ⟨8 * dx.val + dy.val, by omega⟩).val =
      8 * ((8 - dx.val) % 8) + ((8 - dy.val) % 8) := by
  change ((8 - (8 * dx.val + dy.val) / 8 % 8) % 8) * 8 +
      ((8 - (8 * dx.val + dy.val) % 8 % 8) % 8) =
    8 * ((8 - dx.val) % 8) + ((8 - dy.val) % 8)
  have h1 : (8 * dx.val + dy.val) / 8 = dx.val := by omega
  have h2 : (8 * dx.val + dy.val) % 8 = dy.val := by omega
  rw [h1, h2, Nat.mod_eq_of_lt dx.isLt, Nat.mod_eq_of_lt dy.isLt, Nat.mul_comm]

/-- Right translation in `Z8xZ8` preserves 4-AP-freeness and cardinality. -/
private theorem z8x8_translate_ap4free (S : Fin 64 → Bool) (hfree : Z8xZ8.AP4Free S) (s : Fin 64) :
    Z8xZ8.AP4Free (fun x => S (Z8xZ8.mul x s)) := by
  intro ⟨a, g, m0, m1, m2, m3, d01, d02, d03, d12, d13, d23⟩
  have hstep : ∀ x : Fin 64, Z8xZ8.mul (Z8xZ8.mul x g) s = Z8xZ8.mul (Z8xZ8.mul x s) g := by
    intro x; rw [Z8xZ8.mul_assoc, z8x8_comm g s, ← Z8xZ8.mul_assoc]
  have h1 : Z8xZ8.mul (Z8xZ8.mul a g) s = Z8xZ8.mul (Z8xZ8.mul a s) g := hstep a
  have h2 : Z8xZ8.mul (Z8xZ8.mul (Z8xZ8.mul a g) g) s = Z8xZ8.mul (Z8xZ8.mul (Z8xZ8.mul a s) g) g := by
    rw [hstep, h1]
  have h3 : Z8xZ8.mul (Z8xZ8.mul (Z8xZ8.mul (Z8xZ8.mul a g) g) g) s =
      Z8xZ8.mul (Z8xZ8.mul (Z8xZ8.mul (Z8xZ8.mul a s) g) g) g := by
    rw [hstep, h2]
  have hinj : ∀ x y : Fin 64, Z8xZ8.mul x s = Z8xZ8.mul y s → x = y := fun x y h => by
    have h' := congrArg (fun z => Z8xZ8.mul z (Z8xZ8.inv s)) h
    simpa [Z8xZ8.mul_assoc, Z8xZ8.mul_inv, Z8xZ8.mul_one] using h'
  apply hfree
  refine ⟨Z8xZ8.mul a s, g, m0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h1]; exact m1
  · rw [← h2]; exact m2
  · rw [← h3]; exact m3
  · intro h; exact d01 (hinj _ _ (h.trans h1.symm))
  · intro h; exact d02 (hinj _ _ (h.trans h2.symm))
  · intro h; exact d03 (hinj _ _ (h.trans h3.symm))
  · intro h; exact d12 (hinj _ _ (h1.trans (h.trans h2.symm)))
  · intro h; exact d13 (hinj _ _ (h1.trans (h.trans h3.symm)))
  · intro h; exact d23 (hinj _ _ (h2.trans (h.trans h3.symm)))

private theorem z8x8_translate_card (S : Fin 64 → Bool) (s : Fin 64) :
    subsetCard (fun x => S (Z8xZ8.mul x s)) = subsetCard S :=
  subsetCard_comp_bij S (fun x => Z8xZ8.mul x s) (fun y => Z8xZ8.mul y (Z8xZ8.inv s))
    (fun y => by rw [Z8xZ8.mul_assoc, Z8xZ8.inv_mul, Z8xZ8.mul_one])
    (fun x => by rw [Z8xZ8.mul_assoc, Z8xZ8.mul_inv, Z8xZ8.mul_one])

/-- Lifted `GL(2, ℤ_8)` linear map on `ℤ_8 × ℤ_8` for parameters `a, b, c, d < 4`. -/
def lin8 (a b c d : Nat) (e : Fin 64) : Fin 64 :=
  let x := e.val / 8
  let y := e.val % 8
  ⟨8 * ((a * x + b * y) % 8) + ((c * x + d * y) % 8), by omega⟩

/-- Explicit inverse of `lin8 a b c d` using `det² ≡ 1 (mod 8)` for odd `det`. -/
def lin8Inv (a b c d : Nat) (e : Fin 64) : Fin 64 :=
  let det := (a * d + 7 * b * c) % 8
  let x := e.val / 8
  let y := e.val % 8
  let x' := (det * (d * x + (8 - b % 8) * y)) % 8
  let y' := (det * ((8 - c % 8) * x + a * y)) % 8
  ⟨8 * x' + y', by omega⟩

private theorem lin8_hom (a b c d : Nat) (u v : Fin 64) :
    lin8 a b c d (Z8xZ8.mul u v) = Z8xZ8.mul (lin8 a b c d u) (lin8 a b c d v) := by
  apply Fin.ext
  rw [mulZ8x8_eq_Z8xZ8 (lin8 a b c d u) (lin8 a b c d v)]
  unfold lin8 mulZ8x8
  dsimp only
  rw [mulZ8x8_eq_Z8xZ8 u v]
  unfold mulZ8x8
  have h1 : (8 * ((u.val / 8 + v.val / 8) % 8) + (u.val % 8 + v.val % 8) % 8) / 8 = (u.val / 8 + v.val / 8) % 8 := by omega
  have h2 : (8 * ((u.val / 8 + v.val / 8) % 8) + (u.val % 8 + v.val % 8) % 8) % 8 = (u.val % 8 + v.val % 8) % 8 := by omega
  have h3 : (8 * ((a * (u.val / 8) + b * (u.val % 8)) % 8) + (c * (u.val / 8) + d * (u.val % 8)) % 8) / 8 =
      (a * (u.val / 8) + b * (u.val % 8)) % 8 := by omega
  have h4 : (8 * ((a * (u.val / 8) + b * (u.val % 8)) % 8) + (c * (u.val / 8) + d * (u.val % 8)) % 8) % 8 =
      (c * (u.val / 8) + d * (u.val % 8)) % 8 := by omega
  have h5 : (8 * ((a * (v.val / 8) + b * (v.val % 8)) % 8) + (c * (v.val / 8) + d * (v.val % 8)) % 8) / 8 =
      (a * (v.val / 8) + b * (v.val % 8)) % 8 := by omega
  have h6 : (8 * ((a * (v.val / 8) + b * (v.val % 8)) % 8) + (c * (v.val / 8) + d * (v.val % 8)) % 8) % 8 =
      (c * (v.val / 8) + d * (v.val % 8)) % 8 := by omega
  rw [h1, h2, h3, h4, h5, h6]
  have hx : (a * ((u.val / 8 + v.val / 8) % 8) + b * ((u.val % 8 + v.val % 8) % 8)) % 8 =
      ((a * (u.val / 8) + b * (u.val % 8)) % 8 + (a * (v.val / 8) + b * (v.val % 8)) % 8) % 8 := by
    rw [Nat.add_mod, Nat.mul_mod a, Nat.mod_mod, ← Nat.mul_mod a,
        Nat.mul_mod b, Nat.mod_mod, ← Nat.mul_mod b, ← Nat.add_mod]
    rw [← Nat.add_mod (a * (u.val / 8) + b * (u.val % 8))]
    congr 1; rw [Nat.mul_add, Nat.mul_add]; omega
  have hy : (c * ((u.val / 8 + v.val / 8) % 8) + d * ((u.val % 8 + v.val % 8) % 8)) % 8 =
      ((c * (u.val / 8) + d * (u.val % 8)) % 8 + (c * (v.val / 8) + d * (v.val % 8)) % 8) % 8 := by
    rw [Nat.add_mod, Nat.mul_mod c, Nat.mod_mod, ← Nat.mul_mod c,
        Nat.mul_mod d, Nat.mod_mod, ← Nat.mul_mod d, ← Nat.add_mod]
    rw [← Nat.add_mod (c * (u.val / 8) + d * (u.val % 8))]
    congr 1; rw [Nat.mul_add, Nat.mul_add]; omega
  rw [hx, hy]

private theorem lin8_mat_id :
    ∀ a b c d : Fin 4, (a.val * d.val + 3 * b.val * c.val) % 2 = 1 →
      let det := (a.val * d.val + 7 * b.val * c.val) % 8
      (det * (d.val * a.val + (8 - b.val) * c.val)) % 8 = 1 ∧
      (det * (d.val * b.val + (8 - b.val) * d.val)) % 8 = 0 ∧
      (det * ((8 - c.val) * a.val + a.val * c.val)) % 8 = 0 ∧
      (det * ((8 - c.val) * b.val + a.val * d.val)) % 8 = 1 := by
  decide

private theorem lin8_inv_all (a b c d : Fin 4)
    (hodd : (a.val * d.val + 3 * b.val * c.val) % 2 = 1) (e : Fin 64) :
    lin8Inv a.val b.val c.val d.val (lin8 a.val b.val c.val d.val e) = e ∧
    lin8 a.val b.val c.val d.val (lin8Inv a.val b.val c.val d.val e) = e := by
  obtain ⟨h00, h01, h10, h11⟩ := lin8_mat_id a b c d hodd
  let det := (a.val * d.val + 7 * b.val * c.val) % 8
  have hb8 : b.val % 8 = b.val := Nat.mod_eq_of_lt (by omega)
  have hc8 : c.val % 8 = c.val := Nat.mod_eq_of_lt (by omega)
  have hmod_mul_add : ∀ k u v : Nat, (k * (u % 8) + v) % 8 = (k * u + v) % 8 := fun k u v => by
    rw [Nat.add_mod, Nat.mul_mod k (u % 8), Nat.mod_mod, ← Nat.mul_mod k u, ← Nat.add_mod]
  have hmod_add_mul : ∀ u k v : Nat, (u + k * (v % 8)) % 8 = (u + k * v) % 8 := fun u k v => by
    rw [Nat.add_mod, Nat.mul_mod k (v % 8), Nat.mod_mod, ← Nat.mul_mod k v, ← Nat.add_mod]
  have hmod_out : ∀ p q : Nat, (p * (q % 8)) % 8 = (p * q) % 8 := fun p q => by
    rw [Nat.mul_mod p (q % 8), Nat.mod_mod, ← Nat.mul_mod p q]
  have hlin_comb : ∀ c1 c2 x y : Nat, c1 % 8 = 1 → c2 % 8 = 0 →
      (c1 * x + c2 * y) % 8 = x % 8 := fun c1 c2 x y hc1 hc2 => by
    rw [Nat.add_mod, Nat.mul_mod c1 x, hc1, Nat.one_mul, Nat.mul_mod c2 y, hc2, Nat.zero_mul,
        Nat.zero_mod, Nat.add_zero, Nat.mod_mod, Nat.mod_mod]
  have hlin_comb2 : ∀ c1 c2 x y : Nat, c1 % 8 = 0 → c2 % 8 = 1 →
      (c1 * x + c2 * y) % 8 = y % 8 := fun c1 c2 x y hc1 hc2 => by
    rw [Nat.add_mod, Nat.mul_mod c1 x, hc1, Nat.zero_mul, Nat.zero_mod, Nat.zero_add,
        Nat.mul_mod c2 y, hc2, Nat.one_mul, Nat.mod_mod, Nat.mod_mod]
  constructor
  · apply Fin.ext
    unfold lin8Inv lin8; dsimp only
    rw [hb8, hc8]
    have hd : (8 * ((a.val * (e.val / 8) + b.val * (e.val % 8)) % 8) +
        (c.val * (e.val / 8) + d.val * (e.val % 8)) % 8) / 8 =
        (a.val * (e.val / 8) + b.val * (e.val % 8)) % 8 := by omega
    have hm : (8 * ((a.val * (e.val / 8) + b.val * (e.val % 8)) % 8) +
        (c.val * (e.val / 8) + d.val * (e.val % 8)) % 8) % 8 =
        (c.val * (e.val / 8) + d.val * (e.val % 8)) % 8 := by omega
    rw [hd, hm]
    have hx : (det * (d.val * ((a.val * (e.val / 8) + b.val * (e.val % 8)) % 8) +
        (8 - b.val) * ((c.val * (e.val / 8) + d.val * (e.val % 8)) % 8))) % 8 = e.val / 8 := by
      rw [← hmod_out, hmod_mul_add, hmod_add_mul, hmod_out]
      have hre : det * (d.val * (a.val * (e.val / 8) + b.val * (e.val % 8)) +
          (8 - b.val) * (c.val * (e.val / 8) + d.val * (e.val % 8))) =
          (det * (d.val * a.val + (8 - b.val) * c.val)) * (e.val / 8) +
          (det * (d.val * b.val + (8 - b.val) * d.val)) * (e.val % 8) := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]; omega
      rw [hre, hlin_comb _ _ _ _ h00 h01]; omega
    have hy : (det * ((8 - c.val) * ((a.val * (e.val / 8) + b.val * (e.val % 8)) % 8) +
        a.val * ((c.val * (e.val / 8) + d.val * (e.val % 8)) % 8))) % 8 = e.val % 8 := by
      rw [← hmod_out, hmod_mul_add, hmod_add_mul, hmod_out]
      have hre : det * ((8 - c.val) * (a.val * (e.val / 8) + b.val * (e.val % 8)) +
          a.val * (c.val * (e.val / 8) + d.val * (e.val % 8))) =
          (det * ((8 - c.val) * a.val + a.val * c.val)) * (e.val / 8) +
          (det * ((8 - c.val) * b.val + a.val * d.val)) * (e.val % 8) := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]; omega
      rw [hre, hlin_comb2 _ _ _ _ h10 h11]; omega
    change 8 * ((det * (d.val * ((a.val * (e.val / 8) + b.val * (e.val % 8)) % 8) +
        (8 - b.val) * ((c.val * (e.val / 8) + d.val * (e.val % 8)) % 8))) % 8) +
        (det * ((8 - c.val) * ((a.val * (e.val / 8) + b.val * (e.val % 8)) % 8) +
        a.val * ((c.val * (e.val / 8) + d.val * (e.val % 8)) % 8))) % 8 = e.val
    rw [hx, hy]; omega
  · apply Fin.ext
    unfold lin8 lin8Inv; dsimp only
    rw [hb8, hc8]
    have hd : (8 * ((det * (d.val * (e.val / 8) + (8 - b.val) * (e.val % 8))) % 8) +
        (det * ((8 - c.val) * (e.val / 8) + a.val * (e.val % 8))) % 8) / 8 =
        (det * (d.val * (e.val / 8) + (8 - b.val) * (e.val % 8))) % 8 := by omega
    have hm : (8 * ((det * (d.val * (e.val / 8) + (8 - b.val) * (e.val % 8))) % 8) +
        (det * ((8 - c.val) * (e.val / 8) + a.val * (e.val % 8))) % 8) % 8 =
        (det * ((8 - c.val) * (e.val / 8) + a.val * (e.val % 8))) % 8 := by omega
    change 8 * ((a.val * ((8 * ((det * (d.val * (e.val / 8) + (8 - b.val) * (e.val % 8))) % 8) +
        (det * ((8 - c.val) * (e.val / 8) + a.val * (e.val % 8))) % 8) / 8) +
        b.val * ((8 * ((det * (d.val * (e.val / 8) + (8 - b.val) * (e.val % 8))) % 8) +
        (det * ((8 - c.val) * (e.val / 8) + a.val * (e.val % 8))) % 8) % 8)) % 8) +
        (c.val * ((8 * ((det * (d.val * (e.val / 8) + (8 - b.val) * (e.val % 8))) % 8) +
        (det * ((8 - c.val) * (e.val / 8) + a.val * (e.val % 8))) % 8) / 8) +
        d.val * ((8 * ((det * (d.val * (e.val / 8) + (8 - b.val) * (e.val % 8))) % 8) +
        (det * ((8 - c.val) * (e.val / 8) + a.val * (e.val % 8))) % 8) % 8)) % 8 = e.val
    rw [hd, hm]
    have h00' : (det * (a.val * d.val + b.val * (8 - c.val))) % 8 = 1 := by
      have hcomm : a.val * d.val + b.val * (8 - c.val) = (8 - c.val) * b.val + a.val * d.val := by
        rw [Nat.mul_comm b.val]; omega
      rw [hcomm]; exact h11
    have h01' : (det * (a.val * (8 - b.val) + b.val * a.val)) % 8 = 0 := by
      have hre : a.val * (8 - b.val) + b.val * a.val = 8 * a.val := by
        rw [Nat.mul_comm b.val, ← Nat.mul_add, Nat.sub_add_cancel (by omega), Nat.mul_comm]
      rw [hre, Nat.mul_left_comm]; omega
    have h10' : (det * (c.val * d.val + d.val * (8 - c.val))) % 8 = 0 := by
      have hre : c.val * d.val + d.val * (8 - c.val) = 8 * d.val := by
        rw [Nat.mul_comm c.val, ← Nat.mul_add, Nat.add_sub_of_le (by omega), Nat.mul_comm]
      rw [hre, Nat.mul_left_comm]; omega
    have h11' : (det * (c.val * (8 - b.val) + d.val * a.val)) % 8 = 1 := by
      have hcomm : c.val * (8 - b.val) + d.val * a.val = d.val * a.val + (8 - b.val) * c.val := by
        rw [Nat.mul_comm c.val]; omega
      rw [hcomm]; exact h00
    have hx : (a.val * ((det * (d.val * (e.val / 8) + (8 - b.val) * (e.val % 8))) % 8) +
        b.val * ((det * ((8 - c.val) * (e.val / 8) + a.val * (e.val % 8))) % 8)) % 8 = e.val / 8 := by
      rw [hmod_mul_add, hmod_add_mul]
      have hre : a.val * (det * (d.val * (e.val / 8) + (8 - b.val) * (e.val % 8))) +
          b.val * (det * ((8 - c.val) * (e.val / 8) + a.val * (e.val % 8))) =
          (det * (a.val * d.val + b.val * (8 - c.val))) * (e.val / 8) +
          (det * (a.val * (8 - b.val) + b.val * a.val)) * (e.val % 8) := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_left_comm _ det, Nat.mul_assoc]; omega
      rw [hre, hlin_comb _ _ _ _ h00' h01']; omega
    have hy : (c.val * ((det * (d.val * (e.val / 8) + (8 - b.val) * (e.val % 8))) % 8) +
        d.val * ((det * ((8 - c.val) * (e.val / 8) + a.val * (e.val % 8))) % 8)) % 8 = e.val % 8 := by
      rw [hmod_mul_add, hmod_add_mul]
      have hre : c.val * (det * (d.val * (e.val / 8) + (8 - b.val) * (e.val % 8))) +
          d.val * (det * ((8 - c.val) * (e.val / 8) + a.val * (e.val % 8))) =
          (det * (c.val * d.val + d.val * (8 - c.val))) * (e.val / 8) +
          (det * (c.val * (8 - b.val) + d.val * a.val)) * (e.val % 8) := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_left_comm _ det, Nat.mul_assoc]; omega
      rw [hre, hlin_comb2 _ _ _ _ h10' h11']; omega
    rw [hx, hy]; omega

private theorem gl2_f2_inj :
    ∀ a b c d p q p1 q1 : Fin 2,
      (a.val * d.val + b.val * c.val) % 2 = 1 →
      (a.val * p1.val + b.val * q1.val) % 2 = (a.val * p.val + b.val * q.val) % 2 →
      (c.val * p1.val + d.val * q1.val) % 2 = (c.val * p.val + d.val * q.val) % 2 →
      p1.val = p.val ∧ q1.val = q.val := by
  decide

private theorem z8x8_lin8_ap4free (S : Fin 64 → Bool) (hfree : Z8xZ8.AP4Free S)
    (a b c d : Nat) (ha : a < 4) (hb : b < 4) (hc : c < 4) (hd : d < 4)
    (hodd : (a * d + 3 * b * c) % 2 = 1) :
    Z8xZ8.AP4Free (fun x => S (lin8 a b c d x)) := by
  have hinv := lin8_inv_all ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ hodd
  have hinj : ∀ u v : Fin 64, lin8 a b c d u = lin8 a b c d v → u = v := fun u v h => by
    have := congrArg (lin8Inv a b c d) h
    rw [(hinv u).1, (hinv v).1] at this; exact this
  intro ⟨x0, g, m0, m1, m2, m3, d01, d02, d03, d12, d13, d23⟩
  have h1 : lin8 a b c d (Z8xZ8.mul x0 g) = Z8xZ8.mul (lin8 a b c d x0) (lin8 a b c d g) :=
    lin8_hom a b c d x0 g
  have h2 : lin8 a b c d (Z8xZ8.mul (Z8xZ8.mul x0 g) g) =
      Z8xZ8.mul (Z8xZ8.mul (lin8 a b c d x0) (lin8 a b c d g)) (lin8 a b c d g) := by
    rw [lin8_hom, h1]
  have h3 : lin8 a b c d (Z8xZ8.mul (Z8xZ8.mul (Z8xZ8.mul x0 g) g) g) =
      Z8xZ8.mul (Z8xZ8.mul (Z8xZ8.mul (lin8 a b c d x0) (lin8 a b c d g)) (lin8 a b c d g)) (lin8 a b c d g) := by
    rw [lin8_hom, h2]
  apply hfree
  refine ⟨lin8 a b c d x0, lin8 a b c d g, m0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h1]; exact m1
  · rw [← h2]; exact m2
  · rw [← h3]; exact m3
  · intro h; exact d01 (hinj _ _ (h.trans h1.symm))
  · intro h; exact d02 (hinj _ _ (h.trans h2.symm))
  · intro h; exact d03 (hinj _ _ (h.trans h3.symm))
  · intro h; exact d12 (hinj _ _ (h1.trans (h.trans h2.symm)))
  · intro h; exact d13 (hinj _ _ (h1.trans (h.trans h3.symm)))
  · intro h; exact d23 (hinj _ _ (h2.trans (h.trans h3.symm)))

private theorem z8x8_lin8_card (S : Fin 64 → Bool)
    (a b c d : Nat) (ha : a < 4) (hb : b < 4) (hc : c < 4) (hd : d < 4)
    (hodd : (a * d + 3 * b * c) % 2 = 1) :
    subsetCard (fun x => S (lin8 a b c d x)) = subsetCard S := by
  have hinv := lin8_inv_all ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ hodd
  exact subsetCard_comp_bij S (lin8 a b c d) (lin8Inv a b c d) (fun y => (hinv y).2) (fun x => (hinv x).1)

/-- `cosetSlice` of a `Z8xZ8`-translated subset by `(dx, dy)` shifts coset `(p, q)` to `((p+dx)%2, (q+dy)%2)`. -/
private theorem cosetSlice_translate_card (S : Fin 64 → Bool) (dx dy p q : Nat)
    (hdx : dx < 8) (hdy : dy < 8) (hp : p < 2) (hq : q < 2) :
    subsetCard (cosetSlice (fun x => S (Z8xZ8.mul x ⟨8 * dx + dy, by omega⟩)) p q hp hq) =
      subsetCard (cosetSlice S ((p + dx) % 2) ((q + dy) % 2) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))) := by
  let s : Fin 64 := ⟨8 * dx + dy, by omega⟩
  let f : Fin 16 → Fin 16 := fun i =>
    let e := Z8xZ8.mul (cosetElem p q hp hq i) s
    ⟨4 * (e.val / 8 / 2) + e.val % 8 / 2, by omega⟩
  let g : Fin 16 → Fin 16 := fun j =>
    let e := Z8xZ8.mul (cosetElem ((p + dx) % 2) ((q + dy) % 2) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) j) (Z8xZ8.inv s)
    ⟨4 * (e.val / 8 / 2) + e.val % 8 / 2, by omega⟩
  have hparity : ∀ i : Fin 16,
      (Z8xZ8.mul (cosetElem p q hp hq i) s).val / 8 % 2 = (p + dx) % 2 ∧
      (Z8xZ8.mul (cosetElem p q hp hq i) s).val % 8 % 2 = (q + dy) % 2 := by
    intro i
    rw [mulZ8x8_eq_Z8xZ8]
    unfold mulZ8x8 cosetElem s; dsimp only
    omega
  have hfEq : ∀ i : Fin 16,
      Z8xZ8.mul (cosetElem p q hp hq i) s =
        cosetElem ((p + dx) % 2) ((q + dy) % 2) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (f i) := fun i =>
    fin64_eta_coset _ _ _ _ _ (hparity i).1 (hparity i).2
  have hparityInv : ∀ j : Fin 16,
      (Z8xZ8.mul (cosetElem ((p + dx) % 2) ((q + dy) % 2) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) j) (Z8xZ8.inv s)).val / 8 % 2 = p ∧
      (Z8xZ8.mul (cosetElem ((p + dx) % 2) ((q + dy) % 2) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) j) (Z8xZ8.inv s)).val % 8 % 2 = q := by
    intro j
    have hinvVal : (Z8xZ8.inv s).val = 8 * ((8 - dx) % 8) + ((8 - dy) % 8) :=
      z8x8_inv_val ⟨dx, hdx⟩ ⟨dy, hdy⟩
    rw [mulZ8x8_eq_Z8xZ8, hinvVal]
    unfold mulZ8x8 cosetElem; dsimp only
    omega
  have hgEq : ∀ j : Fin 16,
      Z8xZ8.mul (cosetElem ((p + dx) % 2) ((q + dy) % 2) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) j) (Z8xZ8.inv s) =
        cosetElem p q hp hq (g j) := fun j =>
    fin64_eta_coset _ _ _ _ _ (hparityInv j).1 (hparityInv j).2
  have hfg : ∀ j : Fin 16, f (g j) = j := by
    intro j
    have h1 := hfEq (g j)
    rw [← hgEq j, Z8xZ8.mul_assoc, Z8xZ8.inv_mul, Z8xZ8.mul_one] at h1
    apply Fin.ext
    have hv := congrArg Fin.val h1
    unfold cosetElem at hv; dsimp only at hv; omega
  have hgf : ∀ i : Fin 16, g (f i) = i := by
    intro i
    have h1 := hgEq (f i)
    rw [← hfEq i, Z8xZ8.mul_assoc, Z8xZ8.mul_inv, Z8xZ8.mul_one] at h1
    apply Fin.ext
    have hv := congrArg Fin.val h1
    unfold cosetElem at hv; dsimp only at hv; omega
  have hfun : cosetSlice (fun x => S (Z8xZ8.mul x s)) p q hp hq =
      fun i => cosetSlice S ((p + dx) % 2) ((q + dy) % 2) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (f i) := by
    funext i; unfold cosetSlice; exact congrArg S (hfEq i)
  rw [hfun]
  exact subsetCard_comp_bij _ f g hfg hgf

/-- `cosetSlice` under `lin8 a b c d` permutes coset `(p, q)` to `((a*p + b*q)%2, (c*p + d*q)%2)`. -/
private theorem cosetSlice_lin8_card (S : Fin 64 → Bool)
    (a b c d : Nat) (ha : a < 4) (hb : b < 4) (hc : c < 4) (hd : d < 4)
    (hodd : (a * d + 3 * b * c) % 2 = 1)
    (p q : Nat) (hp : p < 2) (hq : q < 2) :
    subsetCard (cosetSlice (fun x => S (lin8 a b c d x)) p q hp hq) =
      subsetCard (cosetSlice S ((a * p + b * q) % 2) ((c * p + d * q) % 2)
        (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))) := by
  have hinv := lin8_inv_all ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ hodd
  let p' := (a * p + b * q) % 2
  let q' := (c * p + d * q) % 2
  have hp' : p' < 2 := Nat.mod_lt _ (by omega)
  have hq' : q' < 2 := Nat.mod_lt _ (by omega)
  let f : Fin 16 → Fin 16 := fun i =>
    let e := lin8 a b c d (cosetElem p q hp hq i)
    ⟨4 * (e.val / 8 / 2) + e.val % 8 / 2, by omega⟩
  let g : Fin 16 → Fin 16 := fun j =>
    let e := lin8Inv a b c d (cosetElem p' q' hp' hq' j)
    ⟨4 * (e.val / 8 / 2) + e.val % 8 / 2, by omega⟩
  have hparF : ∀ i : Fin 16,
      (lin8 a b c d (cosetElem p q hp hq i)).val / 8 % 2 = p' ∧
      (lin8 a b c d (cosetElem p q hp hq i)).val % 8 % 2 = q' := by
    intro i
    unfold lin8 cosetElem p' q'; dsimp only
    have hce_d : (8 * (2 * (i.val / 4) + p) + (2 * (i.val % 4) + q)) / 8 = 2 * (i.val / 4) + p := by omega
    have hce_m : (8 * (2 * (i.val / 4) + p) + (2 * (i.val % 4) + q)) % 8 = 2 * (i.val % 4) + q := by omega
    rw [hce_d, hce_m]
    have hdiv : (8 * ((a * (2 * (i.val / 4) + p) + b * (2 * (i.val % 4) + q)) % 8) +
        (c * (2 * (i.val / 4) + p) + d * (2 * (i.val % 4) + q)) % 8) / 8 =
        (a * (2 * (i.val / 4) + p) + b * (2 * (i.val % 4) + q)) % 8 := by omega
    have hmod : (8 * ((a * (2 * (i.val / 4) + p) + b * (2 * (i.val % 4) + q)) % 8) +
        (c * (2 * (i.val / 4) + p) + d * (2 * (i.val % 4) + q)) % 8) % 8 =
        (c * (2 * (i.val / 4) + p) + d * (2 * (i.val % 4) + q)) % 8 := by omega
    rw [hdiv, hmod]
    have h82 : ∀ n : Nat, n % 8 % 2 = n % 2 := fun n => by omega
    rw [h82, h82]
    have hx : (a * (2 * (i.val / 4) + p) + b * (2 * (i.val % 4) + q)) =
        2 * (a * (i.val / 4) + b * (i.val % 4)) + (a * p + b * q) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm a 2, Nat.mul_left_comm b 2, Nat.mul_add]; omega
    have hy : (c * (2 * (i.val / 4) + p) + d * (2 * (i.val % 4) + q)) =
        2 * (c * (i.val / 4) + d * (i.val % 4)) + (c * p + d * q) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm c 2, Nat.mul_left_comm d 2, Nat.mul_add]; omega
    rw [hx, hy, Nat.mul_add_mod, Nat.mul_add_mod]
    exact ⟨rfl, rfl⟩
  have hfEq : ∀ i : Fin 16,
      lin8 a b c d (cosetElem p q hp hq i) = cosetElem p' q' hp' hq' (f i) := fun i =>
    fin64_eta_coset _ _ _ _ _ (hparF i).1 (hparF i).2
  have hparAny : ∀ e : Fin 64,
      (lin8 a b c d e).val / 8 % 2 = (a * (e.val / 8 % 2) + b * (e.val % 8 % 2)) % 2 ∧
      (lin8 a b c d e).val % 8 % 2 = (c * (e.val / 8 % 2) + d * (e.val % 8 % 2)) % 2 := by
    intro e
    unfold lin8; dsimp only
    have hdiv : (8 * ((a * (e.val / 8) + b * (e.val % 8)) % 8) +
        (c * (e.val / 8) + d * (e.val % 8)) % 8) / 8 = (a * (e.val / 8) + b * (e.val % 8)) % 8 := by omega
    have hmod : (8 * ((a * (e.val / 8) + b * (e.val % 8)) % 8) +
        (c * (e.val / 8) + d * (e.val % 8)) % 8) % 8 = (c * (e.val / 8) + d * (e.val % 8)) % 8 := by omega
    rw [hdiv, hmod]
    have h82 : ∀ n : Nat, n % 8 % 2 = n % 2 := fun n => by omega
    have hmod2 : ∀ x y : Nat, (x * y) % 2 = (x * (y % 2)) % 2 := fun x y => by
      rw [Nat.mul_mod x y, Nat.mul_mod x (y % 2), Nat.mod_mod]
    constructor
    · rw [h82 (a * (e.val / 8) + b * (e.val % 8)), Nat.add_mod, hmod2 a, hmod2 b, ← Nat.add_mod]
    · rw [h82 (c * (e.val / 8) + d * (e.val % 8)), Nat.add_mod, hmod2 c, hmod2 d, ← Nat.add_mod]
  have hparG : ∀ j : Fin 16,
      (lin8Inv a b c d (cosetElem p' q' hp' hq' j)).val / 8 % 2 = p ∧
      (lin8Inv a b c d (cosetElem p' q' hp' hq' j)).val % 8 % 2 = q := by
    intro j
    let e := lin8Inv a b c d (cosetElem p' q' hp' hq' j)
    have hle := hparAny e
    have hback : lin8 a b c d e = cosetElem p' q' hp' hq' j := (hinv _).2
    rw [hback] at hle
    have hcp1 : (cosetElem p' q' hp' hq' j).val / 8 % 2 = p' := by unfold cosetElem; dsimp only; omega
    have hcp2 : (cosetElem p' q' hp' hq' j).val % 8 % 2 = q' := by unfold cosetElem; dsimp only; omega
    rw [hcp1, hcp2] at hle
    have hmodL : ∀ x y : Nat, (x * y) % 2 = ((x % 2) * y) % 2 := fun x y => by
      rw [Nat.mul_mod x y, Nat.mul_mod (x % 2) y, Nat.mod_mod]
    have hdet2 : ((a % 2) * (d % 2) + (b % 2) * (c % 2)) % 2 = 1 := by
      have h3 : (3 * b * c) % 2 = (b * c) % 2 := by
        rw [Nat.mul_assoc, Nat.mul_mod 3]; omega
      rw [Nat.add_mod, h3, ← Nat.add_mod] at hodd
      rw [Nat.add_mod, Nat.mul_mod a d, Nat.mul_mod b c, ← Nat.add_mod] at hodd
      exact hodd
    have heq1 : ((a % 2) * (e.val / 8 % 2) + (b % 2) * (e.val % 8 % 2)) % 2 =
        ((a % 2) * p + (b % 2) * q) % 2 := by
      have h := hle.1.symm; unfold p' at h
      rw [Nat.add_mod, hmodL a, hmodL b, ← Nat.add_mod] at h
      rw [Nat.add_mod (a * p), hmodL a, hmodL b, ← Nat.add_mod] at h
      exact h
    have heq2 : ((c % 2) * (e.val / 8 % 2) + (d % 2) * (e.val % 8 % 2)) % 2 =
        ((c % 2) * p + (d % 2) * q) % 2 := by
      have h := hle.2.symm; unfold q' at h
      rw [Nat.add_mod, hmodL c, hmodL d, ← Nat.add_mod] at h
      rw [Nat.add_mod (c * p), hmodL c, hmodL d, ← Nat.add_mod] at h
      exact h
    exact gl2_f2_inj ⟨a % 2, Nat.mod_lt _ (by omega)⟩ ⟨b % 2, Nat.mod_lt _ (by omega)⟩
      ⟨c % 2, Nat.mod_lt _ (by omega)⟩ ⟨d % 2, Nat.mod_lt _ (by omega)⟩
      ⟨p, hp⟩ ⟨q, hq⟩ ⟨e.val / 8 % 2, Nat.mod_lt _ (by omega)⟩ ⟨e.val % 8 % 2, Nat.mod_lt _ (by omega)⟩
      hdet2 heq1 heq2
  have hgEq : ∀ j : Fin 16,
      lin8Inv a b c d (cosetElem p' q' hp' hq' j) = cosetElem p q hp hq (g j) := fun j =>
    fin64_eta_coset _ _ _ _ _ (hparG j).1 (hparG j).2
  have hfg : ∀ j : Fin 16, f (g j) = j := by
    intro j
    have h1 := hfEq (g j)
    rw [← hgEq j, (hinv _).2] at h1
    apply Fin.ext; have hv := congrArg Fin.val h1; unfold cosetElem at hv; dsimp only at hv; omega
  have hgf : ∀ i : Fin 16, g (f i) = i := by
    intro i
    have h1 := hgEq (f i)
    rw [← hfEq i, (hinv _).1] at h1
    apply Fin.ext; have hv := congrArg Fin.val h1; unfold cosetElem at hv; dsimp only at hv; omega
  have hfun : cosetSlice (fun x => S (lin8 a b c d x)) p q hp hq =
      fun i => cosetSlice S p' q' hp' hq' (f i) := by
    funext i; unfold cosetSlice; exact congrArg S (hfEq i)
  rw [hfun]
  exact subsetCard_comp_bij _ f g hfg hgf

private theorem coset00_hom (u v : Fin 16) :
    cosetElem 0 0 (by omega) (by omega) (Z4xZ4.mul u v) =
      Z8xZ8.mul (cosetElem 0 0 (by omega) (by omega) u) (cosetElem 0 0 (by omega) (by omega) v) := by
  apply Fin.ext
  rw [mulZ8x8_eq_Z8xZ8]
  unfold cosetElem mulZ8x8; dsimp only
  rw [mulZ4x4_eq_Z4xZ4]; unfold mulZ4x4; omega

private theorem coset00_inj (u v : Fin 16)
    (h : cosetElem 0 0 (by omega) (by omega) u = cosetElem 0 0 (by omega) (by omega) v) :
    u = v := by
  apply Fin.ext
  have hv := congrArg Fin.val h
  unfold cosetElem at hv; dsimp only at hv; omega

/-- `cosetSlice S 0 0` inherits `Z4xZ4.AP4Free` from `Z8xZ8.AP4Free S`. -/
private theorem coset00_ap4free (S : Fin 64 → Bool) (hfree : Z8xZ8.AP4Free S) :
    Z4xZ4.AP4Free (cosetSlice S 0 0 (by omega) (by omega)) := by
  intro ⟨a, g, m0, m1, m2, m3, d01, d02, d03, d12, d13, d23⟩
  have h1 : cosetElem 0 0 (by omega) (by omega) (Z4xZ4.mul a g) =
      Z8xZ8.mul (cosetElem 0 0 (by omega) (by omega) a) (cosetElem 0 0 (by omega) (by omega) g) :=
    coset00_hom a g
  have h2 : cosetElem 0 0 (by omega) (by omega) (Z4xZ4.mul (Z4xZ4.mul a g) g) =
      Z8xZ8.mul (Z8xZ8.mul (cosetElem 0 0 (by omega) (by omega) a) (cosetElem 0 0 (by omega) (by omega) g))
        (cosetElem 0 0 (by omega) (by omega) g) := by
    rw [coset00_hom, h1]
  have h3 : cosetElem 0 0 (by omega) (by omega) (Z4xZ4.mul (Z4xZ4.mul (Z4xZ4.mul a g) g) g) =
      Z8xZ8.mul (Z8xZ8.mul (Z8xZ8.mul (cosetElem 0 0 (by omega) (by omega) a) (cosetElem 0 0 (by omega) (by omega) g))
        (cosetElem 0 0 (by omega) (by omega) g)) (cosetElem 0 0 (by omega) (by omega) g) := by
    rw [coset00_hom, h2]
  apply hfree
  refine ⟨cosetElem 0 0 (by omega) (by omega) a, cosetElem 0 0 (by omega) (by omega) g,
    m0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h1]; exact m1
  · rw [← h2]; exact m2
  · rw [← h3]; exact m3
  · intro h; exact d01 (coset00_inj _ _ (h.trans h1.symm))
  · intro h; exact d02 (coset00_inj _ _ (h.trans h2.symm))
  · intro h; exact d03 (coset00_inj _ _ (h.trans h3.symm))
  · intro h; exact d12 (coset00_inj _ _ (h1.trans (h.trans h2.symm)))
  · intro h; exact d13 (coset00_inj _ _ (h1.trans (h.trans h3.symm)))
  · intro h; exact d23 (coset00_inj _ _ (h2.trans (h.trans h3.symm)))

private theorem z4x4_step1 (x : Fin 16) :
    Z4xZ4.mul x ⟨1, by omega⟩ = ⟨4 * (x.val / 4) + (x.val % 4 + 1) % 4, by omega⟩ := by
  apply Fin.ext
  rw [mulZ4x4_eq_Z4xZ4]; unfold mulZ4x4; dsimp only; omega

/-- Any nonempty 4-AP-free subset of `ℤ_4 × ℤ_4` contains an element `(a, b)` with `(a, (b+1)%4)` absent. -/
private theorem z4x4_exists_true_false_step (f : Fin 16 → Bool) (hfree : Z4xZ4.AP4Free f)
    (hne : 0 < subsetCard f) :
    ∃ a b : Fin 4,
      f ⟨4 * a.val + b.val, by omega⟩ = true ∧ f ⟨4 * a.val + (b.val + 1) % 4, by omega⟩ = false := by
  have hex : ∃ i : Fin 16, f i = true := by
    unfold subsetCard at hne
    have hnil : ((List.finRange 16).filter f) ≠ [] := fun h => by rw [h] at hne; simp at hne
    obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ hnil
    exact ⟨i, (List.mem_filter.mp hi).2⟩
  obtain ⟨i, hi⟩ := hex
  let a : Fin 4 := ⟨i.val / 4, by omega⟩
  let b : Fin 4 := ⟨i.val % 4, by omega⟩
  have h0 : f ⟨4 * a.val + b.val, by omega⟩ = true := by
    have : (⟨4 * a.val + b.val, by omega⟩ : Fin 16) = i := Fin.ext (by dsimp [a, b]; omega)
    rw [this]; exact hi
  cases h1 : f ⟨4 * a.val + (b.val + 1) % 4, by omega⟩
  · exact ⟨a, b, h0, h1⟩
  · cases h2 : f ⟨4 * a.val + (b.val + 2) % 4, by omega⟩
    · refine ⟨a, ⟨(b.val + 1) % 4, Nat.mod_lt _ (by omega)⟩, h1, ?_⟩
      have heq : ((b.val + 1) % 4 + 1) % 4 = (b.val + 2) % 4 := by omega
      simpa [heq] using h2
    · cases h3 : f ⟨4 * a.val + (b.val + 3) % 4, by omega⟩
      · refine ⟨a, ⟨(b.val + 2) % 4, Nat.mod_lt _ (by omega)⟩, h2, ?_⟩
        have heq : ((b.val + 2) % 4 + 1) % 4 = (b.val + 3) % 4 := by omega
        simpa [heq] using h3
      · exfalso
        let t0 : Fin 16 := ⟨4 * a.val + b.val, by omega⟩
        let g : Fin 16 := ⟨1, by omega⟩
        have ht1 : Z4xZ4.mul t0 g = ⟨4 * a.val + (b.val + 1) % 4, by omega⟩ := by
          rw [z4x4_step1]; apply Fin.ext; dsimp [t0]; omega
        have ht2 : Z4xZ4.mul (Z4xZ4.mul t0 g) g = ⟨4 * a.val + (b.val + 2) % 4, by omega⟩ := by
          rw [ht1, z4x4_step1]; apply Fin.ext; dsimp; omega
        have ht3 : Z4xZ4.mul (Z4xZ4.mul (Z4xZ4.mul t0 g) g) g = ⟨4 * a.val + (b.val + 3) % 4, by omega⟩ := by
          rw [ht2, z4x4_step1]; apply Fin.ext; dsimp; omega
        apply hfree
        refine ⟨t0, g, h0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [ht1]; exact h1
        · rw [ht2]; exact h2
        · rw [ht3]; exact h3
        · rw [ht1]; intro h; have := congrArg Fin.val h; dsimp [t0] at this; omega
        · rw [ht2]; intro h; have := congrArg Fin.val h; dsimp [t0] at this; omega
        · rw [ht3]; intro h; have := congrArg Fin.val h; dsimp [t0] at this; omega
        · rw [ht2, ht1]; intro h; have := congrArg Fin.val h; dsimp at this; omega
        · rw [ht3, ht1]; intro h; have := congrArg Fin.val h; dsimp at this; omega
        · rw [ht3, ht2]; intro h; have := congrArg Fin.val h; dsimp at this; omega

private theorem lin8_coset00_shift_eq (a b c d tx ty : Nat) (htx : tx < 4) (hty : ty < 4) (i : Fin 16) :
    Z8xZ8.mul (lin8 a b c d (cosetElem 0 0 (by omega) (by omega) i)) ⟨8 * (2 * tx) + 2 * ty, by omega⟩ =
      cosetElem 0 0 (by omega) (by omega)
        ⟨4 * ((a * (i.val / 4) + b * (i.val % 4) + tx) % 4) + ((c * (i.val / 4) + d * (i.val % 4) + ty) % 4), by omega⟩ := by
  apply Fin.ext
  rw [mulZ8x8_eq_Z8xZ8]
  unfold mulZ8x8 lin8 cosetElem; dsimp only
  have hce_d : (8 * (2 * (i.val / 4) + 0) + (2 * (i.val % 4) + 0)) / 8 = 2 * (i.val / 4) := by omega
  have hce_m : (8 * (2 * (i.val / 4) + 0) + (2 * (i.val % 4) + 0)) % 8 = 2 * (i.val % 4) := by omega
  rw [hce_d, hce_m]
  have hx8 : (a * (2 * (i.val / 4)) + b * (2 * (i.val % 4))) % 8 =
      2 * ((a * (i.val / 4) + b * (i.val % 4)) % 4) := by
    have hmul2 : a * (2 * (i.val / 4)) + b * (2 * (i.val % 4)) =
        2 * (a * (i.val / 4) + b * (i.val % 4)) := by
      rw [Nat.mul_left_comm a 2, Nat.mul_left_comm b 2, Nat.mul_add]
    rw [hmul2]; omega
  have hy8 : (c * (2 * (i.val / 4)) + d * (2 * (i.val % 4))) % 8 =
      2 * ((c * (i.val / 4) + d * (i.val % 4)) % 4) := by
    have hmul2 : c * (2 * (i.val / 4)) + d * (2 * (i.val % 4)) =
        2 * (c * (i.val / 4) + d * (i.val % 4)) := by
      rw [Nat.mul_left_comm c 2, Nat.mul_left_comm d 2, Nat.mul_add]
    rw [hmul2]; omega
  rw [hx8, hy8]
  have hdiv : (8 * (2 * ((a * (i.val / 4) + b * (i.val % 4)) % 4)) +
      2 * ((c * (i.val / 4) + d * (i.val % 4)) % 4)) / 8 =
      2 * ((a * (i.val / 4) + b * (i.val % 4)) % 4) := by omega
  have hmod : (8 * (2 * ((a * (i.val / 4) + b * (i.val % 4)) % 4)) +
      2 * ((c * (i.val / 4) + d * (i.val % 4)) % 4)) % 8 =
      2 * ((c * (i.val / 4) + d * (i.val % 4)) % 4) := by omega
  have hd2 : (8 * (2 * tx) + 2 * ty) / 8 = 2 * tx := by omega
  have hm2' : (8 * (2 * tx) + 2 * ty) % 8 = 2 * ty := by omega
  rw [hdiv, hmod, hd2, hm2']
  omega

/-- Clean context-isolated orbit-contradiction helper (avoids exposing packed division chains to `omega`). -/
private theorem upper_of_orbit_witness (S2 : Fin 64 → Bool)
    (hS2_free : Z8xZ8.AP4Free S2) (hS2_card : 29 ≤ subsetCard S2)
    (hS2_01 : subsetCard (cosetSlice S2 0 1 (by omega) (by omega)) ≤ subsetCard (cosetSlice S2 0 0 (by omega) (by omega)))
    (hS2_10 : subsetCard (cosetSlice S2 1 0 (by omega) (by omega)) ≤ subsetCard (cosetSlice S2 0 0 (by omega) (by omega)))
    (hS2_11 : subsetCard (cosetSlice S2 1 1 (by omega) (by omega)) ≤ subsetCard (cosetSlice S2 0 0 (by omega) (by omega)))
    (orbIdx a b c d tx ty : Nat)
    (horb : orbIdx < 11) (ha : a < 4) (hb : b < 4) (hc : c < 4) (hd : d < 4) (htx : tx < 4) (hty : ty < 4)
    (hodd : (a * d + 3 * b * c) % 2 = 1)
    (hszEq : maskCard16 (z8x8Orbits.getD orbIdx (0, 0)).2 = (z8x8Orbits.getD orbIdx (0, 0)).1)
    (hpt : ((List.range 4).all fun u => (List.range 4).all fun v =>
      (mask16Of (cosetSlice S2 0 0 (by omega) (by omega))).testBit
        (4 * ((a * u + b * v + tx) % 4) + (c * u + d * v + ty) % 4) ==
      (z8x8Orbits.getD orbIdx (0, 0)).2.testBit (4 * u + v)) = true) :
    False := by
  let pair := z8x8Orbits.getD orbIdx (0, 0)
  let sz := pair.1
  let omask := pair.2
  let S2t : Fin 64 → Bool := fun x => S2 (Z8xZ8.mul x ⟨8 * (2 * tx) + 2 * ty, by omega⟩)
  let S3 : Fin 64 → Bool := fun x => S2t (lin8 a b c d x)
  have hS2t_free : Z8xZ8.AP4Free S2t := z8x8_translate_ap4free S2 hS2_free _
  have hS3_free : Z8xZ8.AP4Free S3 := z8x8_lin8_ap4free S2t hS2t_free a b c d ha hb hc hd hodd
  have hS3_card : 29 ≤ subsetCard S3 := by
    rw [z8x8_lin8_card S2t a b c d ha hb hc hd hodd, z8x8_translate_card]; exact hS2_card
  have hS2t_coset : ∀ (p q : Nat) (hp : p < 2) (hq : q < 2),
      subsetCard (cosetSlice S2t p q hp hq) = subsetCard (cosetSlice S2 p q hp hq) := by
    intro p q hp hq
    have h := cosetSlice_translate_card S2 (2 * tx) (2 * ty) p q (by omega) (by omega) hp hq
    rw [cosetSlice_congr_pq S2 _ hp _ hq (by omega) (by omega)] at h
    exact h
  have hS3_mask : ∀ i : Fin 16, S3 (cosetElem 0 0 (by omega) (by omega) i) = omask.testBit i.val := by
    intro i
    let u := i.val / 4
    let v := i.val % 4
    have hu : u < 4 := by dsimp [u]; omega
    have hv : v < 4 := by dsimp [v]; omega
    have hpt1 := List.all_eq_true.mp hpt u (List.mem_range.mpr hu)
    have hpt2 := beq_iff_eq.mp (List.all_eq_true.mp hpt1 v (List.mem_range.mpr hv))
    have hcoord := lin8_coset00_shift_eq a b c d tx ty htx hty i
    change S2 (Z8xZ8.mul (lin8 a b c d (cosetElem 0 0 (by omega) (by omega) i)) ⟨8 * (2 * tx) + 2 * ty, by omega⟩) = omask.testBit i.val
    rw [hcoord]
    have htb := mask16Of_testBit (cosetSlice S2 0 0 (by omega) (by omega))
      ⟨4 * ((a * u + b * v + tx) % 4) + ((c * u + d * v + ty) % 4), by omega⟩
    unfold cosetSlice at htb
    rw [← htb]
    change (mask16Of (cosetSlice S2 0 0 (by omega) (by omega))).testBit
      (4 * ((a * u + b * v + tx) % 4) + (c * u + d * v + ty) % 4) = omask.testBit i.val
    rw [hpt2]
    have hiEq : 4 * u + v = i.val := by dsimp [u, v]; omega
    rw [hiEq]
  have hS3_sz : subsetCard (cosetSlice S3 0 0 (by omega) (by omega)) = sz := by
    have hcardEq : subsetCard (cosetSlice S3 0 0 (by omega) (by omega)) = maskCard16 omask := by
      rw [subsetCard_eq_maskCard16]
      have hmaskEq : mask16Of (cosetSlice S3 0 0 (by omega) (by omega)) = mask16Of (fun i : Fin 16 => omask.testBit i.val) := by
        congr 1; funext i; exact hS3_mask i
      rw [hmaskEq]
      unfold maskCard16
      apply congrArg List.length; apply List.filter_congr; intro j hj
      have hj16 := List.mem_range.mp hj
      exact mask16Of_testBit (fun i : Fin 16 => omask.testBit i.val) ⟨j, hj16⟩
    rw [hcardEq, hszEq]
  have hS2_00_eq_sz : subsetCard (cosetSlice S2 0 0 (by omega) (by omega)) = sz := by
    have h00 := cosetSlice_lin8_card S2t a b c d ha hb hc hd hodd 0 0 (by omega) (by omega)
    rw [cosetSlice_congr_pq S2t (p2 := 0) (q2 := 0) _ (by omega) _ (by omega) (by omega) (by omega), hS2t_coset] at h00
    change subsetCard (cosetSlice S3 0 0 (by omega) (by omega)) = subsetCard (cosetSlice S2 0 0 (by omega) (by omega)) at h00
    omega
  have hS3_cap : ∀ (p q : Nat) (hp : p < 2) (hq : q < 2),
      subsetCard (cosetSlice S3 p q hp hq) ≤ sz := by
    intro p q hp hq
    have hlin := cosetSlice_lin8_card S2t a b c d ha hb hc hd hodd p q hp hq
    rw [hS2t_coset] at hlin
    change subsetCard (cosetSlice S3 p q hp hq) =
      subsetCard (cosetSlice S2 ((a * p + b * q) % 2) ((c * p + d * q) % 2)
        (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))) at hlin
    rw [hlin]
    by_cases hp' : (a * p + b * q) % 2 = 0
    · by_cases hq' : (c * p + d * q) % 2 = 0
      · rw [cosetSlice_congr_pq S2 _ (by omega) _ (by omega) hp' hq']; omega
      · have hq1 : (c * p + d * q) % 2 = 1 := by omega
        rw [cosetSlice_congr_pq S2 _ (by omega) _ (by omega) hp' hq1]; omega
    · have hp1 : (a * p + b * q) % 2 = 1 := by omega
      by_cases hq' : (c * p + d * q) % 2 = 0
      · rw [cosetSlice_congr_pq S2 _ (by omega) _ (by omega) hp1 hq']; omega
      · have hq1 : (c * p + d * q) % 2 = 1 := by omega
        rw [cosetSlice_congr_pq S2 _ (by omega) _ (by omega) hp1 hq1]; omega
  exact z8x8ProjCNF_sound S3 hS3_free omask sz hS3_mask hS3_sz hS3_card
    (hS3_cap 0 1 (by omega) (by omega))
    (hS3_cap 1 0 (by omega) (by omega))
    (hS3_cap 1 1 (by omega) (by omega))
    (orbit_lrat_unsat orbIdx horb)

/-! ## 5. Main Unconditional Theorems (`upper_Z8xZ8_28_lrat`, `exact_Z8xZ8_lrat`) -/

/-- **Main LRAT Upper-Bound Theorem**: No 4-AP-free subset of `ℤ_8 × ℤ_8` has cardinality `> 28`. -/
theorem upper_Z8xZ8_28_lrat : Z8xZ8.UpperBound 28 := by
  intro S hfree
  by_cases hle : subsetCard S ≤ 28
  · exact hle
  · exfalso
    have h29 : 29 ≤ subsetCard S := by omega
    -- Step 1: Shift so that C_00 attains the maximum coset cardinality (>= 8)
    have hexMax : ∃ dx dy : Fin 2,
        let S1 := fun x => S (Z8xZ8.mul x ⟨8 * dx.val + dy.val, by omega⟩)
        8 ≤ subsetCard (cosetSlice S1 0 0 (by omega) (by omega)) ∧
        subsetCard (cosetSlice S1 0 1 (by omega) (by omega)) ≤ subsetCard (cosetSlice S1 0 0 (by omega) (by omega)) ∧
        subsetCard (cosetSlice S1 1 0 (by omega) (by omega)) ≤ subsetCard (cosetSlice S1 0 0 (by omega) (by omega)) ∧
        subsetCard (cosetSlice S1 1 1 (by omega) (by omega)) ≤ subsetCard (cosetSlice S1 0 0 (by omega) (by omega)) := by
      have hsum := z8x8_coset_card_sum S
      let c00 := subsetCard (cosetSlice S 0 0 (by omega) (by omega))
      let c01 := subsetCard (cosetSlice S 0 1 (by omega) (by omega))
      let c10 := subsetCard (cosetSlice S 1 0 (by omega) (by omega))
      let c11 := subsetCard (cosetSlice S 1 1 (by omega) (by omega))
      have htr : ∀ (dx dy : Fin 2) (p q : Nat) (hp : p < 2) (hq : q < 2),
          subsetCard (cosetSlice (fun x => S (Z8xZ8.mul x ⟨8 * dx.val + dy.val, by omega⟩)) p q hp hq) =
            subsetCard (cosetSlice S ((p + dx.val) % 2) ((q + dy.val) % 2) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))) :=
        fun dx dy p q hp hq => cosetSlice_translate_card S dx.val dy.val p q (by omega) (by omega) hp hq
      by_cases h00 : c01 ≤ c00 ∧ c10 ≤ c00 ∧ c11 ≤ c00
      · refine ⟨⟨0, by omega⟩, ⟨0, by omega⟩, ?_, ?_, ?_, ?_⟩ <;>
        · simp only [htr ⟨0, by omega⟩ ⟨0, by omega⟩]; dsimp [c00, c01, c10, c11] at *; omega
      · by_cases h01 : c00 ≤ c01 ∧ c10 ≤ c01 ∧ c11 ≤ c01
        · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_, ?_, ?_, ?_⟩ <;>
          · simp only [htr ⟨0, by omega⟩ ⟨1, by omega⟩]; dsimp [c00, c01, c10, c11] at *; omega
        · by_cases h10 : c00 ≤ c10 ∧ c01 ≤ c10 ∧ c11 ≤ c10
          · refine ⟨⟨1, by omega⟩, ⟨0, by omega⟩, ?_, ?_, ?_, ?_⟩ <;>
            · simp only [htr ⟨1, by omega⟩ ⟨0, by omega⟩]; dsimp [c00, c01, c10, c11] at *; omega
          · refine ⟨⟨1, by omega⟩, ⟨1, by omega⟩, ?_, ?_, ?_, ?_⟩ <;>
            · simp only [htr ⟨1, by omega⟩ ⟨1, by omega⟩]; dsimp [c00, c01, c10, c11] at *; omega
    obtain ⟨dx, dy, hS1_00, hS1_01, hS1_10, hS1_11⟩ := hexMax
    let S1 : Fin 64 → Bool := fun x => S (Z8xZ8.mul x ⟨8 * dx.val + dy.val, by omega⟩)
    have hS1_free : Z8xZ8.AP4Free S1 := z8x8_translate_ap4free S hfree _
    have hS1_card : 29 ≤ subsetCard S1 := by rw [z8x8_translate_card]; exact h29
    -- Step 2: Even shift inside C_00 so that (0,0) ∈ C_00 and (0,1) ∉ C_00
    have hC00_free := coset00_ap4free S1 hS1_free
    obtain ⟨ea, eb, hIn, hOut⟩ := z4x4_exists_true_false_step _ hC00_free (Nat.lt_of_lt_of_le (by omega) hS1_00)
    let S2 : Fin 64 → Bool := fun x => S1 (Z8xZ8.mul x ⟨8 * (2 * ea.val) + 2 * eb.val, by omega⟩)
    have hS2_free : Z8xZ8.AP4Free S2 := z8x8_translate_ap4free S1 hS1_free _
    have hS2_card : 29 ≤ subsetCard S2 := by rw [z8x8_translate_card]; exact hS1_card
    have hS2_coset : ∀ (p q : Nat) (hp : p < 2) (hq : q < 2),
        subsetCard (cosetSlice S2 p q hp hq) = subsetCard (cosetSlice S1 p q hp hq) := by
      intro p q hp hq
      have h := cosetSlice_translate_card S1 (2 * ea.val) (2 * eb.val) p q (by omega) (by omega) hp hq
      rw [cosetSlice_congr_pq S1 _ hp _ hq (by omega) (by omega)] at h
      exact h
    have hS2_00 : 8 ≤ subsetCard (cosetSlice S2 0 0 (by omega) (by omega)) := by
      rw [hS2_coset]; exact hS1_00
    have hS2_01 : subsetCard (cosetSlice S2 0 1 (by omega) (by omega)) ≤ subsetCard (cosetSlice S2 0 0 (by omega) (by omega)) := by
      rw [hS2_coset, hS2_coset]; exact hS1_01
    have hS2_10 : subsetCard (cosetSlice S2 1 0 (by omega) (by omega)) ≤ subsetCard (cosetSlice S2 0 0 (by omega) (by omega)) := by
      rw [hS2_coset, hS2_coset]; exact hS1_10
    have hS2_11 : subsetCard (cosetSlice S2 1 1 (by omega) (by omega)) ≤ subsetCard (cosetSlice S2 0 0 (by omega) (by omega)) := by
      rw [hS2_coset, hS2_coset]; exact hS1_11
    let m2 := mask16Of (cosetSlice S2 0 0 (by omega) (by omega))
    have hm2_bit0 : m2.testBit 0 = true := by
      have h0 := mask16Of_testBit (cosetSlice S2 0 0 (by omega) (by omega)) ⟨0, by omega⟩
      rw [h0]
      unfold cosetSlice S2
      have hmul : Z8xZ8.mul (cosetElem 0 0 (by omega) (by omega) ⟨0, by omega⟩) ⟨8 * (2 * ea.val) + 2 * eb.val, by omega⟩ =
          cosetElem 0 0 (by omega) (by omega) ⟨4 * ea.val + eb.val, by omega⟩ := by
        apply Fin.ext; rw [mulZ8x8_eq_Z8xZ8]; unfold mulZ8x8 cosetElem; dsimp only; omega
      rw [hmul]; exact hIn
    have hm2_bit1 : m2.testBit 1 = false := by
      have h1 := mask16Of_testBit (cosetSlice S2 0 0 (by omega) (by omega)) ⟨1, by omega⟩
      rw [h1]
      unfold cosetSlice S2
      have hmul : Z8xZ8.mul (cosetElem 0 0 (by omega) (by omega) ⟨1, by omega⟩) ⟨8 * (2 * ea.val) + 2 * eb.val, by omega⟩ =
          cosetElem 0 0 (by omega) (by omega) ⟨4 * ea.val + (eb.val + 1) % 4, by omega⟩ := by
        apply Fin.ext; rw [mulZ8x8_eq_Z8xZ8]; unfold mulZ8x8 cosetElem; dsimp only; omega
      rw [hmul]; exact hOut
    -- Step 3: Look up `m2` in the 1,214-entry sorted `AGL(2, ℤ_4)` witness table
    have hm2_card : 8 ≤ maskCard16 m2 := by
      rw [← subsetCard_eq_maskCard16]; exact hS2_00
    have hm2_ap : ap4MasksZ4x4.any (fun ap => (m2 &&& ap) == ap) = false :=
      z4x4_ap4free_avoids_masks _ (coset00_ap4free S2 hS2_free)
    obtain ⟨packed, hwMem⟩ := checkZ4x4Cursor_sound 14 1 1 z4x4OrbitWits [] (by omega) checkZ4x4Cursor_ok m2
      (fun b _ hb => by
        by_cases hb0 : b = 0
        · subst hb0; exact hm2_bit0
        · have h1f : (1 : Nat).testBit b = false := by
            obtain ⟨d, rfl⟩ : ∃ d, b = d + 1 := ⟨b - 1, by omega⟩
            simp [Nat.testBit_succ]
          rw [h1f] at hb; cases hb)
      (fun b hb16 => by
        refine ⟨?_, mask16Of_testBit_ge16 _ hb16⟩
        obtain ⟨d, rfl⟩ : ∃ d, b = d + 1 := ⟨b - 1, by omega⟩
        simp [Nat.testBit_succ])
      (fun b hbc _ => by
        have hblt2 : b < 2 := by omega
        by_cases hb0 : b = 0
        · subst hb0; exact hm2_bit0
        · have hb1 : b = 1 := by omega
          subst hb1; exact hm2_bit1)
      (fun b h2 _ => by
        obtain ⟨d, rfl⟩ : ∃ d, b = d + 1 := ⟨b - 1, by omega⟩
        simp [Nat.testBit_succ])
      (by decide)
      hm2_card
      hm2_ap
    -- Step 4: Decode valid witness and invoke clean context-isolated orbit contradiction
    have hval := List.all_eq_true.mp z4x4OrbitWits_all_valid (m2, packed) hwMem
    unfold validWit at hval
    dsimp only at hval
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hval
    rcases hval with ⟨⟨⟨horb, hodd⟩, hszEq⟩, hpt⟩
    exact upper_of_orbit_witness S2 hS2_free hS2_card hS2_01 hS2_10 hS2_11
      (packed % 16)
      ((packed / 16) % 4)
      ((packed / 16 / 4) % 4)
      ((packed / 16 / 16) % 4)
      ((packed / 16 / 64) % 4)
      ((packed / 16 / 256) % 4)
      ((packed / 16 / 1024) % 4)
      horb
      (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide))
      hodd hszEq hpt

/-- **Exact Independent LRAT Theorem**: `α_4(ℤ_8 × ℤ_8) = 28`. -/
theorem exact_Z8xZ8_lrat : Z8xZ8.ExactMax 28 :=
  ⟨Order64Abelian.lower_Z8xZ8_28, upper_Z8xZ8_28_lrat⟩

end Order64Z8xZ8LRAT
