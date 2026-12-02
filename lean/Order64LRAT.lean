import LeanLRAT
import Order64Abelian

/-!
# Kernel-Checked LRAT Exact Bounds for Order-64 Abelian Groups (`Z_4 × Z_8`, `Z_32`, `Z_2 × Z_4 × Z_8`, `Z_2 × Z_32`, `Z_64`)

Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard Lean
axioms (`[propext, Classical.choice, Quot.sound]`, zero custom axioms) formal proofs
closing the two base order-32 groups and transferring immediately to order 64 via
`Order64Abelian.z2_doubling` and `Order64Abelian.cyclic_index2_upper`:

1. `upper_Z4xZ8_16`  : `Z4xZ8.UpperBound 16`
2. `exact_Z4xZ8`     : `Z4xZ8.ExactMax 16`
3. `exact_Z2xZ4xZ8`  : `Z2xZ4xZ8.ExactMax 32`
4. `upper_Z32_13`    : `Z32.UpperBound 13`
5. `exact_Z32`       : `Z32.ExactMax 13`
6. `exact_Z2xZ32`    : `Z2xZ32.ExactMax 26`
7. `upper_Z64_26`    : `Z64.UpperBound 26`
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 4096
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

namespace Order64LRAT

open Order64Abelian
open LeanLRAT

/-! ## 1. General Affine / Embedding Transfer and Bijection Cardinality Lemmas -/

/-- Convert a Boolean subset `S : Fin n → Bool` to a total assignment `Nat → Bool`. -/
def toAssign {n : Nat} (S : Fin n → Bool) : Nat → Bool :=
  fun v => if h : v < n then S ⟨v, h⟩ else false

/-- Transfer `AP4Free` backward along any injective affine map `f : Fin n1 → Fin n2`
    with step map `h : Fin n1 → Fin n2` (`f (a * g) = f a * h g`). -/
theorem embed_ap4_of_laws {n1 n2 : Nat} (G1 : FinGroup n1) (G2 : FinGroup n2)
    (f h : Fin n1 → Fin n2)
    (hmul : ∀ a g : Fin n1, f (G1.mul a g) = G2.mul (f a) (h g))
    (hinj : ∀ x y : Fin n1, f x = f y → x = y)
    {S : Fin n2 → Bool} (hfree : G2.AP4Free S) :
    G1.AP4Free (fun x => S (f x)) := by
  intro ⟨a, g, m0, m1, m2, m3, d01, d02, d03, d12, d13, d23⟩
  have ht1 : G2.mul (f a) (h g) = f (G1.mul a g) := (hmul a g).symm
  have ht2 : G2.mul (G2.mul (f a) (h g)) (h g) = f (G1.mul (G1.mul a g) g) := by
    rw [ht1]; exact (hmul _ g).symm
  have ht3 : G2.mul (G2.mul (G2.mul (f a) (h g)) (h g)) (h g) =
      f (G1.mul (G1.mul (G1.mul a g) g) g) := by
    rw [ht2]; exact (hmul _ g).symm
  apply hfree
  refine ⟨f a, h g, m0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht1]; exact m1
  · rw [ht2]; exact m2
  · rw [ht3]; exact m3
  · rw [ht1]; intro heq; exact d01 (hinj _ _ heq)
  · rw [ht2]; intro heq; exact d02 (hinj _ _ heq)
  · rw [ht3]; intro heq; exact d03 (hinj _ _ heq)
  · intro heq; exact d12 (hinj _ _ (ht1.symm.trans (heq.trans ht2)))
  · intro heq; exact d13 (hinj _ _ (ht1.symm.trans (heq.trans ht3)))
  · intro heq; exact d23 (hinj _ _ (ht2.symm.trans (heq.trans ht3)))

/-- Left-translation `x ↦ G.mul e x` preserves `AP4Free` in every finite group `G`. -/
theorem leftMul_ap4_transfer {n : Nat} (G : FinGroup n) (e : Fin n)
    {S : Fin n → Bool} (hfree : G.AP4Free S) :
    G.AP4Free (fun x => S (G.mul e x)) :=
  embed_ap4_of_laws G G (G.mul e) id
    (fun a g => (G.mul_assoc e a g).symm)
    (fun _ _ h => G.mul_left_cancel h)
    hfree

/-- Computable certificate for a single small finite embedding/automorphism `f`. -/
def checkEmbed4AP {n1 n2 : Nat} (G1 : FinGroup n1) (G2 : FinGroup n2)
    (f h : Fin n1 → Fin n2) : Bool :=
  (List.finRange n1).all (fun a =>
    (List.finRange n1).all (fun g => f (G1.mul a g) == G2.mul (f a) (h g))) &&
  (List.finRange n1).all (fun x =>
    (List.finRange n1).all (fun y => if f x == f y then x == y else true))

theorem embed_ap4_transfer {n1 n2 : Nat} (G1 : FinGroup n1) (G2 : FinGroup n2)
    (f h : Fin n1 → Fin n2) (hchk : checkEmbed4AP G1 G2 f h = true)
    {S : Fin n2 → Bool} (hfree : G2.AP4Free S) :
    G1.AP4Free (fun x => S (f x)) := by
  unfold checkEmbed4AP at hchk
  simp only [Bool.and_eq_true, List.all_eq_true] at hchk
  rcases hchk with ⟨hcomp, hinj⟩
  apply embed_ap4_of_laws G1 G2 f h
  · intro a g; exact beq_iff_eq.mp (hcomp a (List.mem_finRange a) g (List.mem_finRange g))
  · intro x y hxy
    have h1 := hinj x (List.mem_finRange x) y (List.mem_finRange y)
    have hbeq : (f x == f y) = true := beq_iff_eq.mpr hxy
    simp only [hbeq, ↓reduceIte, beq_iff_eq] at h1
    exact h1
  · exact hfree

def checkNodup : List Nat → Bool
  | [] => true
  | a :: as => !(as.elem a) && checkNodup as

theorem nodup_of_checkNodup : ∀ vs : List Nat, checkNodup vs = true → vs.Nodup
  | [], _ => List.nodup_nil
  | a :: as, h => by
    unfold checkNodup at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [List.nodup_cons]
    refine ⟨fun hmem => ?_, nodup_of_checkNodup as h.2⟩
    have he := List.elem_eq_true_of_mem hmem
    rw [h.1] at he
    cases he

/-- O(|vs1|) cardinality preservation along any injective map `f` mapping `vs1` into `vs2`
    of equal length. -/
theorem countTrueVars_bij_of_inj {n1 n2 : Nat} (f : Fin n1 → Fin n2) (vs1 vs2 : List Nat)
    (hinj : ∀ x y : Fin n1, f x = f y → x = y)
    (h1 : vs1.Nodup) (h2 : vs2.Nodup)
    (hlen : vs1.length = vs2.length)
    (hmaps : ∀ v ∈ vs1, ∃ hv : v < n1, (f ⟨v, hv⟩).val ∈ vs2)
    (S : Fin n2 → Bool) :
    countTrueVars (toAssign (fun x => S (f x))) vs1 = countTrueVars (toAssign S) vs2 := by
  let g : Nat → Nat := fun v => if hv : v < n1 then (f ⟨v, hv⟩).val else 0
  have hlt1 : ∀ v ∈ vs1, v < n1 := fun v hv => (hmaps v hv).1
  have hmem2 : ∀ v ∈ vs1, g v ∈ vs2 := by
    intro v hv
    obtain ⟨hvn, hm⟩ := hmaps v hv
    dsimp [g]; simp only [hvn, ↓reduceDIte]; exact hm
  have hndMap : (vs1.map g).Nodup := by
    have rec_nd : ∀ l : List Nat, l.Nodup → (∀ v ∈ l, v < n1) → (l.map g).Nodup := by
      intro l
      induction l with
      | nil => intro _ _; simp
      | cons a as ih =>
        intro hnd hlt
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hnd.2 (fun v hv => hlt v (List.mem_cons_of_mem a hv))⟩
        intro hm
        obtain ⟨b, hb, hgb⟩ := List.mem_map.mp hm
        have ha : a < n1 := hlt a List.mem_cons_self
        have hblt : b < n1 := hlt b (List.mem_cons_of_mem a hb)
        dsimp [g] at hgb
        simp only [ha, hblt, ↓reduceDIte] at hgb
        have hfeq : f ⟨b, hblt⟩ = f ⟨a, ha⟩ := Fin.ext hgb
        have heq : (⟨b, hblt⟩ : Fin n1) = ⟨a, ha⟩ := hinj _ _ hfeq
        have hba : b = a := congrArg Fin.val heq
        subst hba
        exact hnd.1 hb
    exact rec_nd vs1 h1 hlt1
  have hsub : vs1.map g ⊆ vs2 := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
    exact hmem2 v hv
  have hperm : (vs1.map g).Perm vs2 := by
    have hrev : ∀ y ∈ vs2, y ∈ vs1.map g := by
      intro y hy
      by_cases hmem : y ∈ vs1.map g
      · exact hmem
      · exfalso
        have hndCons : (y :: vs1.map g).Nodup := List.nodup_cons.mpr ⟨hmem, hndMap⟩
        have hsubCons : y :: vs1.map g ⊆ vs2 := by
          intro z hz
          cases List.mem_cons.mp hz with
          | inl h => subst h; exact hy
          | inr h => exact hsub h
        have hle := hndCons.length_le_of_subset hsubCons
        simp only [List.length_cons, List.length_map] at hle
        omega
    rw [List.perm_ext_iff_of_nodup hndMap h2]
    intro y
    exact ⟨fun hy => hsub hy, fun hy => hrev y hy⟩
  unfold countTrueVars
  have hlenEq := (hperm.filter (toAssign S)).length_eq
  rw [List.filter_map, List.length_map] at hlenEq
  rw [← hlenEq]
  congr 1
  apply List.filter_congr
  intro v hv
  have hvn := hlt1 v hv
  dsimp [g, toAssign]
  simp only [hvn, ↓reduceDIte, (f ⟨v, hvn⟩).isLt]

def checkListMaps {n1 n2 : Nat} (f : Fin n1 → Fin n2) (vs1 vs2 : List Nat) : Bool :=
  (vs1.length == vs2.length) &&
  vs1.all (fun v => if hv : v < n1 then vs2.elem (f ⟨v, hv⟩).val else false)

theorem countTrueVars_bij_check {n1 n2 : Nat} (f : Fin n1 → Fin n2) (vs1 vs2 : List Nat)
    (hinj : ∀ x y : Fin n1, f x = f y → x = y)
    (hnd1 : checkNodup vs1 = true)
    (hnd2 : checkNodup vs2 = true)
    (hmaps : checkListMaps f vs1 vs2 = true)
    (S : Fin n2 → Bool) :
    countTrueVars (toAssign (fun x => S (f x))) vs1 = countTrueVars (toAssign S) vs2 := by
  unfold checkListMaps at hmaps
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hmaps
  apply countTrueVars_bij_of_inj f vs1 vs2 hinj (nodup_of_checkNodup vs1 hnd1) (nodup_of_checkNodup vs2 hnd2) hmaps.1
  intro v hv
  have hm := hmaps.2 v hv
  by_cases hvn : v < n1
  · simp only [hvn, ↓reduceDIte] at hm
    exact ⟨hvn, List.mem_of_elem_eq_true hm⟩
  · simp [hvn] at hm

theorem countTrueVars_eq_subsetCard_of_embed {n1 n2 : Nat} (f : Fin n1 → Fin n2) (vs : List Nat)
    (hinj : ∀ x y : Fin n1, f x = f y → x = y)
    (hnd : checkNodup vs = true)
    (hmaps : checkListMaps f (List.range n1) vs = true)
    (S : Fin n2 → Bool) :
    countTrueVars (toAssign S) vs = subsetCard (fun x => S (f x)) := by
  unfold checkListMaps at hmaps
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hmaps
  have hEq := countTrueVars_bij_of_inj f (List.range n1) vs hinj List.nodup_range (nodup_of_checkNodup vs hnd) hmaps.1 (by
    intro v hv
    have hm := hmaps.2 v hv
    have hvn : v < n1 := List.mem_range.mp hv
    simp only [hvn, ↓reduceDIte] at hm
    exact ⟨hvn, List.mem_of_elem_eq_true hm⟩) S
  rw [← hEq]
  exact (subsetCard_eq_countTrue (fun x => S (f x))).symm

theorem countTrueVars_partition {n : Nat} (S : Fin n → Bool) (vs1 vs2 : List Nat)
    (hperm : (checkNodup (vs1 ++ vs2) &&
              (vs1 ++ vs2).length == n &&
              (vs1 ++ vs2).all (fun x => decide (x < n))) = true) :
    countTrueVars (toAssign S) vs1 + countTrueVars (toAssign S) vs2 = subsetCard S := by
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hperm
  rcases hperm with ⟨⟨hndAll, hlen⟩, hlt⟩
  have hnd : (vs1 ++ vs2).Nodup := nodup_of_checkNodup (vs1 ++ vs2) hndAll
  have hp : (vs1 ++ vs2).Perm (List.range n) := by
    rw [List.perm_ext_iff_of_nodup hnd List.nodup_range]
    intro x
    constructor
    · intro hx; exact List.mem_range.mpr (hlt x hx)
    · intro hx
      by_cases hmem : x ∈ vs1 ++ vs2
      · exact hmem
      · exfalso
        have hndC : (x :: (vs1 ++ vs2)).Nodup := List.nodup_cons.mpr ⟨hmem, hnd⟩
        have hsubC : x :: (vs1 ++ vs2) ⊆ List.range n := by
          intro z hz
          cases List.mem_cons.mp hz with
          | inl h => subst h; exact hx
          | inr h => exact List.mem_range.mpr (hlt z h)
        have hle := hndC.length_le_of_subset hsubC
        simp only [List.length_cons, List.length_range] at hle
        omega
  rw [subsetCard_eq_countTrue S]
  change countTrueVars (toAssign S) vs1 + countTrueVars (toAssign S) vs2 =
         countTrueVars (toAssign S) (List.range n)
  unfold countTrueVars
  rw [← (hp.filter (toAssign S)).length_eq, List.filter_append, List.length_append]

theorem countTrueVars_cons_true (α : Nat → Bool) (v : Nat) (vs : List Nat) (hv : α v = true) :
    countTrueVars α (v :: vs) = countTrueVars α vs + 1 := by
  unfold countTrueVars
  simp [hv]

/-! ## 2. Two-Counter + Symmetry CNF Soundness Bridge -/

private theorem sinzAtMostLits_vars_lt (lits : List Lit) (k auxBase : Nat)
    (hlits : ∀ l ∈ lits, litVar l < auxBase) :
    ∀ c ∈ sinzAtMostLits lits k auxBase, ∀ l ∈ c,
      litVar l < auxBase + sinzAuxCount lits.length k := by
  unfold sinzAtMostLits
  dsimp only
  by_cases hge : k ≥ lits.length
  · simp [hge]
  · simp only [hge, ↓reduceIte]
    have hflipVar : ∀ l : Nat, litVar (flipLit l) = litVar l := by
      intro l; unfold litVar flipLit
      by_cases hm : l % 2 = 0
      · have hb : Nat.beq (Nat.mod l 2) 0 = true := Nat.beq_eq.mpr hm
        simp only [hb, ↓reduceIte]; change (l + 1) / 2 = l / 2; omega
      · have hb : Nat.beq (Nat.mod l 2) 0 = false := by
          cases hc' : Nat.beq (Nat.mod l 2) 0
          · rfl
          · exfalso; have := Nat.beq_eq.mp hc'; change l % 2 = 0 at this; omega
        simp only [hb, Bool.false_eq_true, ↓reduceIte]; change (l - 1) / 2 = l / 2; omega
    by_cases hk0 : k = 0
    · subst hk0
      simp only [beq_self_eq_true, ↓reduceIte]
      intro c hc l hl
      obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      subst hl
      rw [hflipVar]
      have := hlits l0 hl0
      omega
    · have hkb : (k == 0) = false := by simp [hk0]
      simp only [hkb, Bool.false_eq_true, ↓reduceIte]
      have hkpos : 0 < k := by omega
      have hklt : k < lits.length := by omega
      have hcnt : sinzAuxCount lits.length k = (lits.length - 1) * k := by
        unfold sinzAuxCount; simp [hkpos, hklt]
      rw [hcnt]
      have hgetLt : ∀ i, i < lits.length → litVar (flipLit (lits.getD i 0)) < auxBase + (lits.length - 1) * k := by
        intro i hi
        rw [hflipVar]
        have hgetD : lits.getD i 0 = lits[i] := by simp [List.getD_eq_getElem?_getD, hi]
        have hm := hlits (lits.getD i 0) (by rw [hgetD]; exact List.getElem_mem hi)
        omega
      have hposVar : ∀ v, litVar (posLit v) = v := fun v => by unfold litVar posLit; omega
      have hnegVar : ∀ v, litVar (negLit v) = v := fun v => by unfold litVar negLit; omega
      have hsLt : ∀ i j, i < lits.length - 1 → j < k → sinzVar auxBase k i j < auxBase + (lits.length - 1) * k := by
        intro i j hi hj
        unfold sinzVar
        have hm : (i + 1) * k ≤ (lits.length - 1) * k := Nat.mul_le_mul_right k (by omega)
        rw [Nat.succ_mul] at hm
        omega
      intro c hc l hl
      rw [List.mem_append, List.mem_append] at hc
      rcases hc with (hrow0 | hmid) | hlast
      · cases List.mem_cons.mp hrow0 with
        | inl h0 =>
          subst h0
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl
          · exact hgetLt 0 (by omega)
          · rw [hposVar]; exact hsLt 0 0 (by omega) hkpos
        | inr htail =>
          obtain ⟨j0, hj0, rfl⟩ := List.mem_map.mp htail
          have hjlt : j0 < k - 1 := List.mem_range.mp hj0
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          subst hl
          rw [hnegVar]; exact hsLt 0 (j0 + 1) (by omega) (by omega)
      · obtain ⟨i0, hi0, hmem⟩ := List.mem_flatMap.mp hmid
        have hi0lt : i0 < lits.length - 2 := List.mem_range.mp hi0
        rw [List.mem_append, List.mem_append] at hmem
        rcases hmem with (hhead | hjcl) | htail
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hhead
          rcases hhead with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          · rcases hl with rfl | rfl
            · exact hgetLt (i0 + 1) (by omega)
            · rw [hposVar]; exact hsLt (i0 + 1) 0 (by omega) hkpos
          · rcases hl with rfl | rfl
            · rw [hnegVar]; exact hsLt i0 0 (by omega) hkpos
            · rw [hposVar]; exact hsLt (i0 + 1) 0 (by omega) hkpos
        · obtain ⟨j0, hj0, hjmem⟩ := List.mem_flatMap.mp hjcl
          have hj0lt : j0 < k - 1 := List.mem_range.mp hj0
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hjmem
          rcases hjmem with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          · rcases hl with rfl | rfl | rfl
            · exact hgetLt (i0 + 1) (by omega)
            · rw [hnegVar]; exact hsLt i0 j0 (by omega) (by omega)
            · rw [hposVar]; exact hsLt (i0 + 1) (j0 + 1) (by omega) (by omega)
          · rcases hl with rfl | rfl
            · rw [hnegVar]; exact hsLt i0 (j0 + 1) (by omega) (by omega)
            · rw [hposVar]; exact hsLt (i0 + 1) (j0 + 1) (by omega) (by omega)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at htail
          subst htail
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl
          · exact hgetLt (i0 + 1) (by omega)
          · rw [hnegVar]; exact hsLt i0 (k - 1) (by omega) (by omega)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlast
        subst hlast
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact hgetLt (lits.length - 1) (by omega)
        · rw [hnegVar]; exact hsLt (lits.length - 2) (k - 1) (by omega) (by omega)

/-- Two-coset Sinz + symmetry-breaking CNF on a finite group `G : FinGroup n`. -/
def groupTwoCounterCNF {n : Nat} (G : FinGroup n)
    (vars1 : List Nat) (m1 : Nat) (vars2 : List Nat) (m2 : Nat)
    (symClauses : List Clause) : List Clause :=
  let c1 := sinzAtLeastVars vars1 m1 n
  let aux2 := n + sinzAuxCount vars1.length (vars1.length - m1)
  let c2 := sinzAtLeastVars vars2 m2 aux2
  groupAP4Clauses G ++ c1 ++ c2 ++ symClauses

theorem groupTwoCounter_unsat_sound {n numVars : Nat} (G : FinGroup n)
    (vars1 : List Nat) (m1 : Nat) (vars2 : List Nat) (m2 : Nat)
    (symClauses : List Clause) (steps : List LRATStep)
    (hv1 : vars1.all (fun v => decide (v < n)) = true)
    (hv2 : vars2.all (fun v => decide (v < n)) = true)
    (hsym : symClauses.all (fun c => c.all (fun l => decide (litVar l < n))) = true)
    (hcheck : checkLRAT numVars (groupTwoCounterCNF G vars1 m1 vars2 m2 symClauses) steps = true)
    (S : Fin n → Bool) (hfree : G.AP4Free S)
    (hm1 : m1 ≤ countTrueVars (toAssign S) vars1)
    (hm2 : m2 ≤ countTrueVars (toAssign S) vars2)
    (hsymSat : evalCNF (toAssign S) symClauses = true) : False := by
  have hv1' : ∀ v ∈ vars1, v < n := fun v hv =>
    of_decide_eq_true (List.all_eq_true.mp hv1 v hv)
  have hv2' : ∀ v ∈ vars2, v < n := fun v hv =>
    of_decide_eq_true (List.all_eq_true.mp hv2 v hv)
  have hsym' : ∀ c ∈ symClauses, ∀ l ∈ c, litVar l < n := fun c hc l hl =>
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hsym c hc) l hl)
  let α := toAssign S
  let aux2 := n + sinzAuxCount vars1.length (vars1.length - m1)
  obtain ⟨α1, hagree1, hsat1⟩ :=
    sinz_at_least_vars_extend α vars1 m1 n hm1 (fun v hv => Or.inl (hv1' v hv))
  have hcount2Eq : countTrueVars α1 vars2 = countTrueVars α vars2 := by
    unfold countTrueVars
    congr 1
    apply List.filter_congr
    intro v hv
    exact hagree1 v (Or.inl (hv2' v hv))
  have hm2' : m2 ≤ countTrueVars α1 vars2 := by rw [hcount2Eq]; exact hm2
  obtain ⟨α2, hagree2, hsat2⟩ :=
    sinz_at_least_vars_extend α1 vars2 m2 aux2 hm2' (fun v hv => Or.inl (Nat.lt_of_lt_of_le (hv2' v hv) (Nat.le_add_right _ _)))
  have hagreeBase : ∀ v, v < n → α2 v = α v := by
    intro v hvn
    rw [hagree2 v (Or.inl (Nat.lt_of_lt_of_le hvn (Nat.le_add_right _ _))), hagree1 v (Or.inl hvn)]
  have hap : evalCNF α2 (groupAP4Clauses G) = true :=
    evalCNF_groupAP4Clauses G hfree (fun i => by rw [hagreeBase i.val i.isLt]; simp [α, toAssign, i.isLt])
  have hc1Sat : evalCNF α2 (sinzAtLeastVars vars1 m1 n) = true := by
    have hle1 : m1 ≤ vars1.length := by
      have : countTrueVars (toAssign S) vars1 ≤ vars1.length := List.length_filter_le _ _
      omega
    have hvars1Lt : ∀ c ∈ sinzAtLeastVars vars1 m1 n, ∀ l ∈ c, litVar l < aux2 := by
      unfold sinzAtLeastVars
      have hng : ¬ (m1 > vars1.length) := by omega
      simp only [hng, ↓reduceIte]
      have hmapLt : ∀ l ∈ vars1.map negLit, litVar l < n := by
        intro l hl
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hl
        have hlv : litVar (negLit v) = v := by unfold litVar negLit; omega
        rw [hlv]; exact hv1' v hv
      have hres := sinzAtMostLits_vars_lt (vars1.map negLit) (vars1.length - m1) n hmapLt
      simpa [List.length_map, aux2] using hres
    rw [evalCNF_congr (fun c hc l hl => hagree2 (litVar l) (Or.inl (hvars1Lt c hc l hl)))]
    exact hsat1
  have hsymSat2 : evalCNF α2 symClauses = true := by
    rw [evalCNF_congr (fun c hc l hl => hagreeBase (litVar l) (hsym' c hc l hl))]
    exact hsymSat
  have hfullSat : evalCNF α2 (groupTwoCounterCNF G vars1 m1 vars2 m2 symClauses) = true := by
    unfold groupTwoCounterCNF
    rw [evalCNF_append, evalCNF_append, evalCNF_append, hap, hc1Sat, hsat2, hsymSat2]
    rfl
  exact lrat_unsat_sound numVars _ steps hcheck α2 hfullSat

/-! ## 3. Algebraic Reduction for `Z4xZ8`: `subsetCard S ≥ 17` → Case A or Case B -/

def ey48All : List Nat := [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30]
def oy48All : List Nat := [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31]
def ey48No0 : List Nat := [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30]
def oy48No1 : List Nat := [3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31]

def z4x8SymClauses : List Clause :=
  [[posLit 0], [posLit 1], [negLit 20, posLit 16], [negLit 24, posLit 8]]

private def z4x8CosetEmb (r : Nat) (hr : r < 2) (j : Fin 16) : Fin 32 :=
  ⟨2 * j.val + r, by have := j.isLt; omega⟩

private theorem z4x8CosetEmb_inj (r : Nat) (hr : r < 2) :
    ∀ x y : Fin 16, z4x8CosetEmb r hr x = z4x8CosetEmb r hr y → x = y := by
  intro x y h; apply Fin.ext; have := congrArg Fin.val h; dsimp [z4x8CosetEmb] at this; omega

private theorem z4x8_coset_le_10 (S : Fin 32 → Bool) (hfree : Z4xZ8.AP4Free S) :
    countTrueVars (toAssign S) ey48All ≤ 10 ∧ countTrueVars (toAssign S) oy48All ≤ 10 := by
  constructor
  · rw [countTrueVars_eq_subsetCard_of_embed (z4x8CosetEmb 0 (by decide)) ey48All (z4x8CosetEmb_inj 0 (by decide)) (by decide) (by decide) S]
    exact exact_Z4xZ4.2 _ (embed_ap4_transfer Z4xZ4 Z4xZ8 (z4x8CosetEmb 0 (by decide)) (z4x8CosetEmb 0 (by decide)) (by decide) hfree)
  · rw [countTrueVars_eq_subsetCard_of_embed (z4x8CosetEmb 1 (by decide)) oy48All (z4x8CosetEmb_inj 1 (by decide)) (by decide) (by decide) S]
    exact exact_Z4xZ4.2 _ (embed_ap4_transfer Z4xZ4 Z4xZ8 (z4x8CosetEmb 1 (by decide)) (z4x8CosetEmb 0 (by decide)) (by decide) hfree)

private def z4x8Shift1 (x : Fin 32) : Fin 32 := Z4xZ8.mul ⟨1, by decide⟩ x

/-- Linear automorphism `φ_w(x, y) = ((x + a*y) mod 4, (b*y) mod 8)` of `Z4xZ8`
    mapping `(0, 1) ↦ w = (a, b)` for any `w` with `b` odd. -/
private def z4x8Lin (w x : Fin 32) : Fin 32 :=
  let a := w.val / 8
  let b := w.val % 8
  let xx := x.val / 8
  let yy := x.val % 8
  ⟨((xx + a * yy) % 4) * 8 + (b * yy) % 8, by omega⟩

private def z4x8Shear2 (x : Fin 32) : Fin 32 :=
  let xx := x.val / 8
  let yy := x.val % 8
  ⟨xx * 8 + (yy + 2 * xx) % 8, by omega⟩

private def z4x8NegX (x : Fin 32) : Fin 32 :=
  let xx := x.val / 8
  let yy := x.val % 8
  ⟨((4 - xx) % 4) * 8 + yy, by omega⟩

private theorem z4x8Lin_mul (w x y : Fin 32) :
    z4x8Lin w (Z4xZ8.mul x y) = Z4xZ8.mul (z4x8Lin w x) (z4x8Lin w y) := by
  apply Fin.ext
  have hx := x.isLt; have hy := y.isLt; have hw := w.isLt
  change (((((x.val / 8 + y.val / 8) % 4 * 8 + (x.val % 8 + y.val % 8) % 8) / 8) +
           w.val / 8 * (((x.val / 8 + y.val / 8) % 4 * 8 + (x.val % 8 + y.val % 8) % 8) % 8)) % 4) * 8 +
         (w.val % 8 * (((x.val / 8 + y.val / 8) % 4 * 8 + (x.val % 8 + y.val % 8) % 8) % 8)) % 8 =
         ((((((x.val / 8 + w.val / 8 * (x.val % 8)) % 4 * 8 + w.val % 8 * (x.val % 8) % 8) / 8) +
            (((y.val / 8 + w.val / 8 * (y.val % 8)) % 4 * 8 + w.val % 8 * (y.val % 8) % 8) / 8)) % 4) * 8) +
         ((((x.val / 8 + w.val / 8 * (x.val % 8)) % 4 * 8 + w.val % 8 * (x.val % 8) % 8) % 8 +
           ((y.val / 8 + w.val / 8 * (y.val % 8)) % 4 * 8 + w.val % 8 * (y.val % 8) % 8) % 8) % 8)
  generalize w.val / 8 = a, w.val % 8 = b, x.val / 8 = x1, x.val % 8 = y1, y.val / 8 = x2, y.val % 8 = y2
  have hd1 : ((x1 + x2) % 4 * 8 + (y1 + y2) % 8) / 8 = (x1 + x2) % 4 := by omega
  have hm1 : ((x1 + x2) % 4 * 8 + (y1 + y2) % 8) % 8 = (y1 + y2) % 8 := by omega
  have hd2 : ((x1 + a * y1) % 4 * 8 + b * y1 % 8) / 8 = (x1 + a * y1) % 4 := by omega
  have hm2 : ((x1 + a * y1) % 4 * 8 + b * y1 % 8) % 8 = b * y1 % 8 := by omega
  have hd3 : ((x2 + a * y2) % 4 * 8 + b * y2 % 8) / 8 = (x2 + a * y2) % 4 := by omega
  have hm3 : ((x2 + a * y2) % 4 * 8 + b * y2 % 8) % 8 = b * y2 % 8 := by omega
  rw [hd1, hm1, hd2, hm2, hd3, hm3]
  have hmod8 : b * ((y1 + y2) % 8) % 8 = (b * y1 % 8 + b * y2 % 8) % 8 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add, Nat.add_mod]
  have hmod4 : ((x1 + x2) % 4 + a * ((y1 + y2) % 8)) % 4 = ((x1 + a * y1) % 4 + (x2 + a * y2) % 4) % 4 := by
    have h84 : ((y1 + y2) % 8) % 4 = (y1 + y2) % 4 := by omega
    rw [Nat.add_mod ((x1 + x2) % 4), Nat.mod_mod, Nat.mul_mod a, h84, ← Nat.mul_mod, ← Nat.add_mod,
        Nat.add_mod ((x1 + a * y1) % 4), Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1
    have := Nat.mul_add a y1 y2
    omega
  rw [hmod4, hmod8]

private theorem z4x8Lin_inj (w : Fin 32) (hw : w.val % 2 = 1) :
    ∀ x y : Fin 32, z4x8Lin w x = z4x8Lin w y → x = y := by
  intro x y h
  have hval := congrArg Fin.val h
  dsimp [z4x8Lin] at hval
  have hx := x.isLt; have hy := y.isLt; have hwl := w.isLt
  have hpartX : (x.val / 8 + w.val / 8 * (x.val % 8)) % 4 = (y.val / 8 + w.val / 8 * (y.val % 8)) % 4 := by omega
  have hpartY : w.val % 8 * (x.val % 8) % 8 = w.val % 8 * (y.val % 8) % 8 := by omega
  -- Since w.val % 8 ∈ {1, 3, 5, 7}, b * b % 8 = 1!
  have hodd8 : w.val % 8 = 1 ∨ w.val % 8 = 3 ∨ w.val % 8 = 5 ∨ w.val % 8 = 7 := by omega
  have hyEq : x.val % 8 = y.val % 8 := by
    rcases hodd8 with hb | hb | hb | hb <;> rw [hb] at hpartY <;> omega
  rw [hyEq] at hpartX
  have hxEq : x.val / 8 = y.val / 8 := by omega
  apply Fin.ext; omega

private theorem z4x8_even_maps :
    ((List.finRange 32).all fun e =>
      if e.val % 2 == 0 then
        checkListMaps (Z4xZ8.mul e) ey48All ey48All &&
        checkListMaps (Z4xZ8.mul e) oy48All oy48All
      else true) = true := by decide

private theorem z4x8_lin_maps :
    ((List.finRange 32).all fun w =>
      if w.val % 2 == 1 then
        checkListMaps (z4x8Lin w) ey48All ey48All &&
        checkListMaps (z4x8Lin w) oy48All oy48All &&
        (z4x8Lin w ⟨0, by decide⟩ == ⟨0, by decide⟩) &&
        (z4x8Lin w ⟨1, by decide⟩ == w)
      else true) = true := by decide

private theorem z4x8_normalize_exists (S : Fin 32 → Bool) (hfree : Z4xZ8.AP4Free S)
    (he : 1 ≤ countTrueVars (toAssign S) ey48All)
    (ho : 1 ≤ countTrueVars (toAssign S) oy48All) :
    ∃ S' : Fin 32 → Bool,
      Z4xZ8.AP4Free S' ∧
      countTrueVars (toAssign S') ey48All = countTrueVars (toAssign S) ey48All ∧
      countTrueVars (toAssign S') oy48All = countTrueVars (toAssign S) oy48All ∧
      evalCNF (toAssign S') z4x8SymClauses = true := by
  have hfiltE : (ey48All.filter (toAssign S)) ≠ [] := by
    intro hemp; unfold countTrueVars at he; rw [hemp] at he; simp at he
  cases hfE : ey48All.filter (toAssign S) with
  | nil => exact absurd hfE hfiltE
  | cons ev _ =>
    have hevMem := List.mem_filter.mp (by rw [hfE]; exact List.mem_cons_self)
    have hevProp : ev < 32 ∧ ev % 2 = 0 := by
      have hall : ey48All.all (fun v => decide (v < 32 ∧ v % 2 = 0)) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp hall ev hevMem.1)
    let eFin : Fin 32 := ⟨ev, hevProp.1⟩
    -- Step 1: left-translate by eFin so 0 ∈ S1 while preserving Ey and Oy
    let S1 : Fin 32 → Bool := fun x => S (Z4xZ8.mul eFin x)
    have hfree1 : Z4xZ8.AP4Free S1 := leftMul_ap4_transfer Z4xZ8 eFin hfree
    have heMaps := List.all_eq_true.mp z4x8_even_maps eFin (List.mem_finRange _)
    have heCond : (eFin.val % 2 == 0) = true := by simp [eFin, hevProp.2]
    simp only [heCond, ↓reduceIte, Bool.and_eq_true] at heMaps
    have hcardE1 : countTrueVars (toAssign S1) ey48All = countTrueVars (toAssign S) ey48All :=
      countTrueVars_bij_check (Z4xZ8.mul eFin) ey48All ey48All (fun _ _ h => Z4xZ8.mul_left_cancel h) (by decide) (by decide) heMaps.1 S
    have hcardO1 : countTrueVars (toAssign S1) oy48All = countTrueVars (toAssign S) oy48All :=
      countTrueVars_bij_check (Z4xZ8.mul eFin) oy48All oy48All (fun _ _ h => Z4xZ8.mul_left_cancel h) (by decide) (by decide) heMaps.2 S
    have hS1_0 : S1 ⟨0, by decide⟩ = true := by
      have h0 : Z4xZ8.mul eFin ⟨0, by decide⟩ = eFin := Z4xZ8.mul_one eFin
      change S (Z4xZ8.mul eFin ⟨0, by decide⟩) = true
      rw [h0]
      have := hevMem.2; simp only [toAssign, hevProp.1, ↓reduceDIte] at this; exact this
    -- Step 2: pick w ∈ S1 ∩ Oy and apply z4x8Lin w so 0 ∈ S2 and 1 ∈ S2
    have ho1pos : 1 ≤ countTrueVars (toAssign S1) oy48All := by omega
    have hfiltO : (oy48All.filter (toAssign S1)) ≠ [] := by
      intro hemp; unfold countTrueVars at ho1pos; rw [hemp] at ho1pos; simp at ho1pos
    cases hfO : oy48All.filter (toAssign S1) with
    | nil => exact absurd hfO hfiltO
    | cons wv _ =>
      have hwvMem := List.mem_filter.mp (by rw [hfO]; exact List.mem_cons_self)
      have hwvProp : wv < 32 ∧ wv % 2 = 1 := by
        have hall : oy48All.all (fun v => decide (v < 32 ∧ v % 2 = 1)) = true := by decide
        exact of_decide_eq_true (List.all_eq_true.mp hall wv hwvMem.1)
      let wFin : Fin 32 := ⟨wv, hwvProp.1⟩
      have hwMaps := List.all_eq_true.mp z4x8_lin_maps wFin (List.mem_finRange _)
      have hwCond : (wFin.val % 2 == 1) = true := by simp [wFin, hwvProp.2]
      simp only [hwCond, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hwMaps
      rcases hwMaps with ⟨⟨⟨hbijE, hbijO⟩, h0eq⟩, h1eq⟩
      let S2 : Fin 32 → Bool := fun x => S1 (z4x8Lin wFin x)
      have hfree2 : Z4xZ8.AP4Free S2 :=
        embed_ap4_of_laws Z4xZ8 Z4xZ8 (z4x8Lin wFin) (z4x8Lin wFin) (z4x8Lin_mul wFin) (z4x8Lin_inj wFin hwvProp.2) hfree1
      have hcardE2 : countTrueVars (toAssign S2) ey48All = countTrueVars (toAssign S) ey48All := by
        rw [countTrueVars_bij_check (z4x8Lin wFin) ey48All ey48All (z4x8Lin_inj wFin hwvProp.2) (by decide) (by decide) hbijE S1, hcardE1]
      have hcardO2 : countTrueVars (toAssign S2) oy48All = countTrueVars (toAssign S) oy48All := by
        rw [countTrueVars_bij_check (z4x8Lin wFin) oy48All oy48All (z4x8Lin_inj wFin hwvProp.2) (by decide) (by decide) hbijO S1, hcardO1]
      have hS2_0 : S2 ⟨0, by decide⟩ = true := by change S1 (z4x8Lin wFin ⟨0, by decide⟩) = true; rw [h0eq]; exact hS1_0
      have hS2_1 : S2 ⟨1, by decide⟩ = true := by
        change S1 (z4x8Lin wFin ⟨1, by decide⟩) = true; rw [h1eq]
        have := hwvMem.2; simp only [toAssign, hwvProp.1, ↓reduceDIte] at this; exact this
      -- Step 3: apply shear2 if S2(20) = true ∧ S2(16) = false
      have hShearInj : ∀ x y : Fin 32, z4x8Shear2 x = z4x8Shear2 y → x = y := by
        intro x y h; apply Fin.ext; have hv := congrArg Fin.val h; dsimp [z4x8Shear2] at hv; have := x.isLt; have := y.isLt; omega
      let S3 : Fin 32 → Bool := if S2 ⟨20, by decide⟩ && !S2 ⟨16, by decide⟩ then fun x => S2 (z4x8Shear2 x) else S2
      have hfree3 : Z4xZ8.AP4Free S3 := by
        dsimp [S3]; split
        · exact embed_ap4_transfer Z4xZ8 Z4xZ8 z4x8Shear2 z4x8Shear2 (by decide) hfree2
        · exact hfree2
      have hcardE3 : countTrueVars (toAssign S3) ey48All = countTrueVars (toAssign S) ey48All := by
        dsimp [S3]; split
        · rw [countTrueVars_bij_check z4x8Shear2 ey48All ey48All hShearInj (by decide) (by decide) (by decide) S2, hcardE2]
        · exact hcardE2
      have hcardO3 : countTrueVars (toAssign S3) oy48All = countTrueVars (toAssign S) oy48All := by
        dsimp [S3]; split
        · rw [countTrueVars_bij_check z4x8Shear2 oy48All oy48All hShearInj (by decide) (by decide) (by decide) S2, hcardO2]
        · exact hcardO2
      have hS3_0 : S3 ⟨0, by decide⟩ = true := by
        dsimp only [S3]; split
        · change S2 (z4x8Shear2 ⟨0, by decide⟩) = true
          rw [show z4x8Shear2 ⟨0, by decide⟩ = ⟨0, by decide⟩ by decide]; exact hS2_0
        · exact hS2_0
      have hS3_1 : S3 ⟨1, by decide⟩ = true := by
        dsimp only [S3]; split
        · change S2 (z4x8Shear2 ⟨1, by decide⟩) = true
          rw [show z4x8Shear2 ⟨1, by decide⟩ = ⟨1, by decide⟩ by decide]; exact hS2_1
        · exact hS2_1
      have hS3_16_20 : S3 ⟨20, by decide⟩ = false ∨ S3 ⟨16, by decide⟩ = true := by
        dsimp only [S3]; split
        · rename_i hc
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
          right; change S2 (z4x8Shear2 ⟨16, by decide⟩) = true
          rw [show z4x8Shear2 ⟨16, by decide⟩ = ⟨20, by decide⟩ by decide]; exact hc.1
        · rename_i hnc
          cases h20 : S2 ⟨20, by decide⟩
          · exact Or.inl rfl
          · cases h16 : S2 ⟨16, by decide⟩
            · exfalso; apply hnc; rw [h20, h16]; rfl
            · exact Or.inr rfl
      -- Step 4: apply negX if S3(24) = true ∧ S3(8) = false (fixes 0, 1, 16, 20!)
      have hNegXInj : ∀ x y : Fin 32, z4x8NegX x = z4x8NegX y → x = y := by
        intro x y h; apply Fin.ext; have hv := congrArg Fin.val h; dsimp [z4x8NegX] at hv; have := x.isLt; have := y.isLt; omega
      let S4 : Fin 32 → Bool := if S3 ⟨24, by decide⟩ && !S3 ⟨8, by decide⟩ then fun x => S3 (z4x8NegX x) else S3
      refine ⟨S4, ?_, ?_, ?_, ?_⟩
      · dsimp only [S4]; split
        · exact embed_ap4_transfer Z4xZ8 Z4xZ8 z4x8NegX z4x8NegX (by decide) hfree3
        · exact hfree3
      · dsimp only [S4]; split
        · rw [countTrueVars_bij_check z4x8NegX ey48All ey48All hNegXInj (by decide) (by decide) (by decide) S3, hcardE3]
        · exact hcardE3
      · dsimp only [S4]; split
        · rw [countTrueVars_bij_check z4x8NegX oy48All oy48All hNegXInj (by decide) (by decide) (by decide) S3, hcardO3]
        · exact hcardO3
      · have hS4_0 : S4 ⟨0, by decide⟩ = true := by
          dsimp only [S4]; split
          · change S3 (z4x8NegX ⟨0, by decide⟩) = true
            rw [show z4x8NegX ⟨0, by decide⟩ = ⟨0, by decide⟩ by decide]; exact hS3_0
          · exact hS3_0
        have hS4_1 : S4 ⟨1, by decide⟩ = true := by
          dsimp only [S4]; split
          · change S3 (z4x8NegX ⟨1, by decide⟩) = true
            rw [show z4x8NegX ⟨1, by decide⟩ = ⟨1, by decide⟩ by decide]; exact hS3_1
          · exact hS3_1
        have hS4_16_20 : S4 ⟨20, by decide⟩ = false ∨ S4 ⟨16, by decide⟩ = true := by
          dsimp only [S4]; split
          · change S3 (z4x8NegX ⟨20, by decide⟩) = false ∨ S3 (z4x8NegX ⟨16, by decide⟩) = true
            rw [show z4x8NegX ⟨16, by decide⟩ = ⟨16, by decide⟩ by decide,
                show z4x8NegX ⟨20, by decide⟩ = ⟨20, by decide⟩ by decide]
            exact hS3_16_20
          · exact hS3_16_20
        have hS4_8_24 : S4 ⟨24, by decide⟩ = false ∨ S4 ⟨8, by decide⟩ = true := by
          dsimp only [S4]; split
          · rename_i hc
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
            right; change S3 (z4x8NegX ⟨8, by decide⟩) = true
            rw [show z4x8NegX ⟨8, by decide⟩ = ⟨24, by decide⟩ by decide]; exact hc.1
          · rename_i hnc
            cases h24 : S3 ⟨24, by decide⟩
            · exact Or.inl rfl
            · cases h8 : S3 ⟨8, by decide⟩
              · exfalso; apply hnc; rw [h24, h8]; rfl
              · exact Or.inr rfl
        rw [evalCNF_iff]
        intro c hc
        simp only [z4x8SymClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl
        · rw [evalClause_iff]; exact ⟨posLit 0, by simp, by rw [evalLit_posLit]; exact hS4_0⟩
        · rw [evalClause_iff]; exact ⟨posLit 1, by simp, by rw [evalLit_posLit]; exact hS4_1⟩
        · rw [evalClause_iff]
          rcases hS4_16_20 with h20 | h16
          · exact ⟨negLit 20, by simp, by rw [evalLit_negLit]; change !(S4 ⟨20, by decide⟩) = true; rw [h20]; rfl⟩
          · exact ⟨posLit 16, by simp, by rw [evalLit_posLit]; exact h16⟩
        · rw [evalClause_iff]
          rcases hS4_8_24 with h24 | h8
          · exact ⟨negLit 24, by simp, by rw [evalLit_negLit]; change !(S4 ⟨24, by decide⟩) = true; rw [h24]; rfl⟩
          · exact ⟨posLit 8, by simp, by rw [evalLit_posLit]; exact h8⟩

/-! ## 4. Algebraic Reduction for `Z32`: `subsetCard S ≥ 14` → Case A or Case B -/

def e32All : List Nat := [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30]
def o32All : List Nat := [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31]
def e32Mod4All : List Nat := [0, 4, 8, 12, 16, 20, 24, 28, 2, 6, 10, 14, 18, 22, 26, 30]
def o32Mod4All : List Nat := [1, 5, 9, 13, 17, 21, 25, 29, 3, 7, 11, 15, 19, 23, 27, 31]
def e32Mod4No0 : List Nat := [4, 8, 12, 16, 20, 24, 28, 2, 6, 10, 14, 18, 22, 26, 30]
def o32Mod4No1 : List Nat := [5, 9, 13, 17, 21, 25, 29, 3, 7, 11, 15, 19, 23, 27, 31]
def e32No02 : List Nat := [4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30]
def c0Z32 : List Nat := [0, 4, 8, 12, 16, 20, 24, 28]
def c2Z32 : List Nat := [2, 6, 10, 14, 18, 22, 26, 30]

def z32SymA : List Clause := [[posLit 0], [posLit 1]]
def z32SymB : List Clause := [[posLit 0], [posLit 2], [negLit 30, posLit 4], [negLit 17, posLit 1]]

private def z32Coset2Emb (r : Nat) (hr : r < 2) (j : Fin 16) : Fin 32 :=
  ⟨2 * j.val + r, by have := j.isLt; omega⟩

private def z32Coset4Emb (r : Nat) (hr : r < 4) (j : Fin 8) : Fin 32 :=
  ⟨4 * j.val + r, by have := j.isLt; omega⟩

private theorem z32Coset2Emb_inj (r : Nat) (hr : r < 2) :
    ∀ x y : Fin 16, z32Coset2Emb r hr x = z32Coset2Emb r hr y → x = y := by
  intro x y h; apply Fin.ext; have := congrArg Fin.val h; dsimp [z32Coset2Emb] at this; omega

private theorem z32Coset4Emb_inj (r : Nat) (hr : r < 4) :
    ∀ x y : Fin 8, z32Coset4Emb r hr x = z32Coset4Emb r hr y → x = y := by
  intro x y h; apply Fin.ext; have := congrArg Fin.val h; dsimp [z32Coset4Emb] at this; omega

private theorem z32_coset2_le_8 (S : Fin 32 → Bool) (hfree : Z32.AP4Free S) :
    countTrueVars (toAssign S) e32All ≤ 8 ∧ countTrueVars (toAssign S) o32All ≤ 8 := by
  constructor
  · rw [countTrueVars_eq_subsetCard_of_embed (z32Coset2Emb 0 (by decide)) e32All (z32Coset2Emb_inj 0 (by decide)) (by decide) (by decide) S]
    exact exact_Z16.2 _ (embed_ap4_transfer Z16 Z32 (z32Coset2Emb 0 (by decide)) (z32Coset2Emb 0 (by decide)) (by decide) hfree)
  · rw [countTrueVars_eq_subsetCard_of_embed (z32Coset2Emb 1 (by decide)) o32All (z32Coset2Emb_inj 1 (by decide)) (by decide) (by decide) S]
    exact exact_Z16.2 _ (embed_ap4_transfer Z16 Z32 (z32Coset2Emb 1 (by decide)) (z32Coset2Emb 0 (by decide)) (by decide) hfree)

private theorem z32_coset4_le_5 (S : Fin 32 → Bool) (hfree : Z32.AP4Free S) :
    countTrueVars (toAssign S) c0Z32 ≤ 5 ∧ countTrueVars (toAssign S) c2Z32 ≤ 5 := by
  constructor
  · rw [countTrueVars_eq_subsetCard_of_embed (z32Coset4Emb 0 (by decide)) c0Z32 (z32Coset4Emb_inj 0 (by decide)) (by decide) (by decide) S]
    exact exact_Z8.2 _ (embed_ap4_transfer Z8 Z32 (z32Coset4Emb 0 (by decide)) (z32Coset4Emb 0 (by decide)) (by decide) hfree)
  · rw [countTrueVars_eq_subsetCard_of_embed (z32Coset4Emb 2 (by decide)) c2Z32 (z32Coset4Emb_inj 2 (by decide)) (by decide) (by decide) S]
    exact exact_Z8.2 _ (embed_ap4_transfer Z8 Z32 (z32Coset4Emb 2 (by decide)) (z32Coset4Emb 0 (by decide)) (by decide) hfree)

private def z32Shift1 (x : Fin 32) : Fin 32 := Z32.mul ⟨1, by decide⟩ x
private def z32Id (x : Fin 32) : Fin 32 := x

private def z32Lin (u x : Fin 32) : Fin 32 := ⟨(u.val * x.val) % 32, by omega⟩
private def z32Refl2 (x : Fin 32) : Fin 32 := ⟨(34 - x.val) % 32, by omega⟩
private def z32NegStep (g : Fin 32) : Fin 32 := ⟨(32 - g.val) % 32, by omega⟩
private def z32Mul17 (x : Fin 32) : Fin 32 := ⟨(17 * x.val) % 32, by omega⟩

private theorem z32Lin_mul (u x y : Fin 32) :
    z32Lin u (Z32.mul x y) = Z32.mul (z32Lin u x) (z32Lin u y) := by
  apply Fin.ext
  change (u.val * ((x.val + y.val) % 32)) % 32 = ((u.val * x.val) % 32 + (u.val * y.val) % 32) % 32
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add, Nat.add_mod]

/-- Explicit multiplicative inverse mod 32 for odd `u` (via Euler's theorem `u^15 mod 32`). -/
private def invMod32 (u : Nat) : Nat := (u ^ 15) % 32

private theorem invMod32_mul (u : Fin 32) (hu : u.val % 2 = 1) :
    (invMod32 u.val * u.val) % 32 = 1 := by
  have hall : ((List.finRange 32).all fun x =>
      if x.val % 2 == 1 then (invMod32 x.val * x.val) % 32 == 1 else true) = true := by decide
  have h1 := List.all_eq_true.mp hall u (List.mem_finRange u)
  have hc : (u.val % 2 == 1) = true := by simp [hu]
  simp only [hc, ↓reduceIte, beq_iff_eq] at h1
  exact h1

private theorem z32Lin_inj (u : Fin 32) (hu : u.val % 2 = 1) :
    ∀ x y : Fin 32, z32Lin u x = z32Lin u y → x = y := by
  intro x y h
  have hv : (u.val * x.val) % 32 = (u.val * y.val) % 32 := congrArg Fin.val h
  have hinv := invMod32_mul u hu
  have h1 : x.val = (invMod32 u.val * ((u.val * x.val) % 32)) % 32 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_mod (invMod32 u.val * u.val),
        hinv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt x.isLt]
  have h2 : y.val = (invMod32 u.val * ((u.val * y.val) % 32)) % 32 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_mod (invMod32 u.val * u.val),
        hinv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt y.isLt]
  apply Fin.ext
  rw [h1, hv, ← h2]

private theorem z32_even_maps :
    ((List.finRange 32).all fun e =>
      if e.val % 2 == 0 then
        checkListMaps (Z32.mul e) e32All e32All &&
        checkListMaps (Z32.mul e) o32All o32All
      else true) = true := by decide

private theorem z32_lin_maps :
    ((List.finRange 32).all fun u =>
      if u.val % 2 == 1 then
        checkListMaps (z32Lin u) e32All e32All &&
        checkListMaps (z32Lin u) o32All o32All &&
        (z32Lin u ⟨0, by decide⟩ == ⟨0, by decide⟩) &&
        (z32Lin u ⟨1, by decide⟩ == u)
      else true) = true := by decide

private theorem z32_normalize_A (S : Fin 32 → Bool) (hfree : Z32.AP4Free S)
    (he : 1 ≤ countTrueVars (toAssign S) e32All)
    (ho : 1 ≤ countTrueVars (toAssign S) o32All) :
    ∃ S' : Fin 32 → Bool,
      Z32.AP4Free S' ∧
      countTrueVars (toAssign S') e32Mod4All = countTrueVars (toAssign S) e32All ∧
      countTrueVars (toAssign S') o32Mod4All = countTrueVars (toAssign S) o32All ∧
      evalCNF (toAssign S') z32SymA = true := by
  have hfiltE : (e32All.filter (toAssign S)) ≠ [] := by
    intro hemp; unfold countTrueVars at he; rw [hemp] at he; simp at he
  cases hfE : e32All.filter (toAssign S) with
  | nil => exact absurd hfE hfiltE
  | cons ev _ =>
    have hevMem := List.mem_filter.mp (by rw [hfE]; exact List.mem_cons_self)
    have hevProp : ev < 32 ∧ ev % 2 = 0 := by
      have hall : e32All.all (fun v => decide (v < 32 ∧ v % 2 = 0)) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp hall ev hevMem.1)
    let eFin : Fin 32 := ⟨ev, hevProp.1⟩
    let S1 : Fin 32 → Bool := fun x => S (Z32.mul eFin x)
    have hfree1 : Z32.AP4Free S1 := leftMul_ap4_transfer Z32 eFin hfree
    have heMaps := List.all_eq_true.mp z32_even_maps eFin (List.mem_finRange _)
    have heCond : (eFin.val % 2 == 0) = true := by simp [eFin, hevProp.2]
    simp only [heCond, ↓reduceIte, Bool.and_eq_true] at heMaps
    have hcardE1 : countTrueVars (toAssign S1) e32All = countTrueVars (toAssign S) e32All :=
      countTrueVars_bij_check (Z32.mul eFin) e32All e32All (fun _ _ h => Z32.mul_left_cancel h) (by decide) (by decide) heMaps.1 S
    have hcardO1 : countTrueVars (toAssign S1) o32All = countTrueVars (toAssign S) o32All :=
      countTrueVars_bij_check (Z32.mul eFin) o32All o32All (fun _ _ h => Z32.mul_left_cancel h) (by decide) (by decide) heMaps.2 S
    have hS1_0 : S1 ⟨0, by decide⟩ = true := by
      have h0 : Z32.mul eFin ⟨0, by decide⟩ = eFin := Z32.mul_one eFin
      change S (Z32.mul eFin ⟨0, by decide⟩) = true
      rw [h0]
      have := hevMem.2; simp only [toAssign, hevProp.1, ↓reduceDIte] at this; exact this
    have ho1pos : 1 ≤ countTrueVars (toAssign S1) o32All := by omega
    have hfiltO : (o32All.filter (toAssign S1)) ≠ [] := by
      intro hemp; unfold countTrueVars at ho1pos; rw [hemp] at ho1pos; simp at ho1pos
    cases hfO : o32All.filter (toAssign S1) with
    | nil => exact absurd hfO hfiltO
    | cons uv _ =>
      have huvMem := List.mem_filter.mp (by rw [hfO]; exact List.mem_cons_self)
      have huvProp : uv < 32 ∧ uv % 2 = 1 := by
        have hall : o32All.all (fun v => decide (v < 32 ∧ v % 2 = 1)) = true := by decide
        exact of_decide_eq_true (List.all_eq_true.mp hall uv huvMem.1)
      let uFin : Fin 32 := ⟨uv, huvProp.1⟩
      have huMaps := List.all_eq_true.mp z32_lin_maps uFin (List.mem_finRange _)
      have huCond : (uFin.val % 2 == 1) = true := by simp [uFin, huvProp.2]
      simp only [huCond, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at huMaps
      rcases huMaps with ⟨⟨⟨hbijE, hbijO⟩, h0eq⟩, h1eq⟩
      let S2 : Fin 32 → Bool := fun x => S1 (z32Lin uFin x)
      refine ⟨S2, embed_ap4_of_laws Z32 Z32 (z32Lin uFin) (z32Lin uFin) (z32Lin_mul uFin) (z32Lin_inj uFin huvProp.2) hfree1, ?_, ?_, ?_⟩
      · have hmod4 : countTrueVars (toAssign S2) e32Mod4All = countTrueVars (toAssign S2) e32All :=
          countTrueVars_bij_check z32Id e32Mod4All e32All (fun _ _ h => h) (by decide) (by decide) (by decide) S2
        rw [hmod4, countTrueVars_bij_check (z32Lin uFin) e32All e32All (z32Lin_inj uFin huvProp.2) (by decide) (by decide) hbijE S1, hcardE1]
      · have hmod4 : countTrueVars (toAssign S2) o32Mod4All = countTrueVars (toAssign S2) o32All :=
          countTrueVars_bij_check z32Id o32Mod4All o32All (fun _ _ h => h) (by decide) (by decide) (by decide) S2
        rw [hmod4, countTrueVars_bij_check (z32Lin uFin) o32All o32All (z32Lin_inj uFin huvProp.2) (by decide) (by decide) hbijO S1, hcardO1]
      · have hS2_0 : S2 ⟨0, by decide⟩ = true := by change S1 (z32Lin uFin ⟨0, by decide⟩) = true; rw [h0eq]; exact hS1_0
        have hS2_1 : S2 ⟨1, by decide⟩ = true := by
          change S1 (z32Lin uFin ⟨1, by decide⟩) = true; rw [h1eq]
          have := huvMem.2; simp only [toAssign, huvProp.1, ↓reduceDIte] at this; exact this
        rw [evalCNF_iff]
        intro c hc
        simp only [z32SymA, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · rw [evalClause_iff]; exact ⟨posLit 0, by simp, by rw [evalLit_posLit]; exact hS2_0⟩
        · rw [evalClause_iff]; exact ⟨posLit 1, by simp, by rw [evalLit_posLit]; exact hS2_1⟩

private theorem z32_normalize_B (S : Fin 32 → Bool) (hfree : Z32.AP4Free S)
    (he : 7 ≤ countTrueVars (toAssign S) e32All) :
    ∃ S' : Fin 32 → Bool,
      Z32.AP4Free S' ∧
      countTrueVars (toAssign S') e32All = countTrueVars (toAssign S) e32All ∧
      countTrueVars (toAssign S') o32All = countTrueVars (toAssign S) o32All ∧
      evalCNF (toAssign S') z32SymB = true := by
  have h4 := z32_coset4_le_5 S hfree
  have hsplitE : countTrueVars (toAssign S) c0Z32 + countTrueVars (toAssign S) c2Z32 =
      countTrueVars (toAssign S) e32All := by
    have hperm : countTrueVars (toAssign S) (c0Z32 ++ c2Z32) = countTrueVars (toAssign S) e32All :=
      countTrueVars_bij_check z32Id (c0Z32 ++ c2Z32) e32All (fun _ _ h => h) (by decide) (by decide) (by decide) S
    rw [← hperm]
    unfold countTrueVars
    rw [List.filter_append, List.length_append]
  have hc0pos : 1 ≤ countTrueVars (toAssign S) c0Z32 := by omega
  have hc2pos : 1 ≤ countTrueVars (toAssign S) c2Z32 := by omega
  have hf0ne : c0Z32.filter (toAssign S) ≠ [] := by
    intro hemp; unfold countTrueVars at hc0pos; rw [hemp] at hc0pos; simp at hc0pos
  cases hf0 : c0Z32.filter (toAssign S) with
  | nil => exact absurd hf0 hf0ne
  | cons av _ =>
    have havMem := List.mem_filter.mp (by rw [hf0]; exact List.mem_cons_self)
    have hf2ne : c2Z32.filter (toAssign S) ≠ [] := by
      intro hemp; unfold countTrueVars at hc2pos; rw [hemp] at hc2pos; simp at hc2pos
    cases hf2 : c2Z32.filter (toAssign S) with
    | nil => exact absurd hf2 hf2ne
    | cons bv _ =>
      have hbvMem := List.mem_filter.mp (by rw [hf2]; exact List.mem_cons_self)
      have havProp : av < 32 ∧ av % 4 = 0 := by
        have hall : c0Z32.all (fun v => decide (v < 32 ∧ v % 4 = 0)) = true := by decide
        exact of_decide_eq_true (List.all_eq_true.mp hall av havMem.1)
      have hbvProp : bv < 32 ∧ bv % 4 = 2 := by
        have hall : c2Z32.all (fun v => decide (v < 32 ∧ v % 4 = 2)) = true := by decide
        exact of_decide_eq_true (List.all_eq_true.mp hall bv hbvMem.1)
      let aFin : Fin 32 := ⟨av, havProp.1⟩
      -- Step 1: left-translate by aFin so 0 ∈ S1 and (bv - av) mod 32 ∈ S1
      let S1 : Fin 32 → Bool := fun x => S (Z32.mul aFin x)
      have hfree1 : Z32.AP4Free S1 := leftMul_ap4_transfer Z32 aFin hfree
      have haMaps := List.all_eq_true.mp z32_even_maps aFin (List.mem_finRange _)
      have haCond : (aFin.val % 2 == 0) = true := by simp [aFin]; omega
      simp only [haCond, ↓reduceIte, Bool.and_eq_true] at haMaps
      have hcardE1 : countTrueVars (toAssign S1) e32All = countTrueVars (toAssign S) e32All :=
        countTrueVars_bij_check (Z32.mul aFin) e32All e32All (fun _ _ h => Z32.mul_left_cancel h) (by decide) (by decide) haMaps.1 S
      have hcardO1 : countTrueVars (toAssign S1) o32All = countTrueVars (toAssign S) o32All :=
        countTrueVars_bij_check (Z32.mul aFin) o32All o32All (fun _ _ h => Z32.mul_left_cancel h) (by decide) (by decide) haMaps.2 S
      have hS1_0 : S1 ⟨0, by decide⟩ = true := by
        have h0 : Z32.mul aFin ⟨0, by decide⟩ = aFin := Z32.mul_one aFin
        change S (Z32.mul aFin ⟨0, by decide⟩) = true
        rw [h0]
        have := havMem.2; simp only [toAssign, havProp.1, ↓reduceDIte] at this; exact this
      -- Step 2: linear scaling by odd u = ((bv + 32 - av) % 32) / 2 maps 2 ↦ (bv - av) mod 32
      let uFin : Fin 32 := ⟨((bv + 32 - av) % 32) / 2, by omega⟩
      have huOdd : uFin.val % 2 = 1 := by dsimp [uFin]; omega
      have huMaps := List.all_eq_true.mp z32_lin_maps uFin (List.mem_finRange _)
      have huCond : (uFin.val % 2 == 1) = true := by simp [huOdd]
      simp only [huCond, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at huMaps
      rcases huMaps with ⟨⟨⟨hbijE, hbijO⟩, h0eq⟩, _⟩
      let S2 : Fin 32 → Bool := fun x => S1 (z32Lin uFin x)
      have hfree2 : Z32.AP4Free S2 :=
        embed_ap4_of_laws Z32 Z32 (z32Lin uFin) (z32Lin uFin) (z32Lin_mul uFin) (z32Lin_inj uFin huOdd) hfree1
      have hcardE2 : countTrueVars (toAssign S2) e32All = countTrueVars (toAssign S) e32All := by
        rw [countTrueVars_bij_check (z32Lin uFin) e32All e32All (z32Lin_inj uFin huOdd) (by decide) (by decide) hbijE S1, hcardE1]
      have hcardO2 : countTrueVars (toAssign S2) o32All = countTrueVars (toAssign S) o32All := by
        rw [countTrueVars_bij_check (z32Lin uFin) o32All o32All (z32Lin_inj uFin huOdd) (by decide) (by decide) hbijO S1, hcardO1]
      have hS2_0 : S2 ⟨0, by decide⟩ = true := by change S1 (z32Lin uFin ⟨0, by decide⟩) = true; rw [h0eq]; exact hS1_0
      have hS2_2 : S2 ⟨2, by decide⟩ = true := by
        have hmul2 : Z32.mul aFin (z32Lin uFin ⟨2, by decide⟩) = ⟨bv, hbvProp.1⟩ := by
          apply Fin.ext
          change (av + ((((bv + 32 - av) % 32) / 2) * 2) % 32) % 32 = bv
          omega
        change S (Z32.mul aFin (z32Lin uFin ⟨2, by decide⟩)) = true
        rw [hmul2]
        have := hbvMem.2; simp only [toAssign, hbvProp.1, ↓reduceDIte] at this; exact this
      -- Step 3: reflection x ↦ (2 - x) mod 32 swaps 0↔2, 4↔30, preserves E and O
      have hReflInj : ∀ x y : Fin 32, z32Refl2 x = z32Refl2 y → x = y := by
        intro x y h; apply Fin.ext; have hv := congrArg Fin.val h; dsimp [z32Refl2] at hv; have := x.isLt; have := y.isLt; omega
      let S3 : Fin 32 → Bool := if S2 ⟨30, by decide⟩ && !S2 ⟨4, by decide⟩ then fun x => S2 (z32Refl2 x) else S2
      have hfree3 : Z32.AP4Free S3 := by
        dsimp [S3]; split
        · exact embed_ap4_transfer Z32 Z32 z32Refl2 z32NegStep (by decide) hfree2
        · exact hfree2
      have hcardE3 : countTrueVars (toAssign S3) e32All = countTrueVars (toAssign S) e32All := by
        dsimp [S3]; split
        · rw [countTrueVars_bij_check z32Refl2 e32All e32All hReflInj (by decide) (by decide) (by decide) S2, hcardE2]
        · exact hcardE2
      have hcardO3 : countTrueVars (toAssign S3) o32All = countTrueVars (toAssign S) o32All := by
        dsimp [S3]; split
        · rw [countTrueVars_bij_check z32Refl2 o32All o32All hReflInj (by decide) (by decide) (by decide) S2, hcardO2]
        · exact hcardO2
      have hS3_0 : S3 ⟨0, by decide⟩ = true := by
        dsimp only [S3]; split
        · change S2 (z32Refl2 ⟨0, by decide⟩) = true
          rw [show z32Refl2 ⟨0, by decide⟩ = ⟨2, by decide⟩ by decide]; exact hS2_2
        · exact hS2_0
      have hS3_2 : S3 ⟨2, by decide⟩ = true := by
        dsimp only [S3]; split
        · change S2 (z32Refl2 ⟨2, by decide⟩) = true
          rw [show z32Refl2 ⟨2, by decide⟩ = ⟨0, by decide⟩ by decide]; exact hS2_0
        · exact hS2_2
      have hS3_4_30 : S3 ⟨30, by decide⟩ = false ∨ S3 ⟨4, by decide⟩ = true := by
        dsimp only [S3]; split
        · rename_i hc
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
          right; change S2 (z32Refl2 ⟨4, by decide⟩) = true
          rw [show z32Refl2 ⟨4, by decide⟩ = ⟨30, by decide⟩ by decide]; exact hc.1
        · rename_i hnc
          cases h30 : S2 ⟨30, by decide⟩
          · exact Or.inl rfl
          · cases h4 : S2 ⟨4, by decide⟩
            · exfalso; apply hnc; rw [h30, h4]; rfl
            · exact Or.inr rfl
      -- Step 4: automorphism x ↦ 17*x fixes ALL even elements pointwise (0,2,4,30), swaps 1↔17!
      have h17Inj : ∀ x y : Fin 32, z32Mul17 x = z32Mul17 y → x = y := by
        intro x y h; exact z32Lin_inj ⟨17, by decide⟩ (by decide) x y h
      let S4 : Fin 32 → Bool := if S3 ⟨17, by decide⟩ && !S3 ⟨1, by decide⟩ then fun x => S3 (z32Mul17 x) else S3
      refine ⟨S4, ?_, ?_, ?_, ?_⟩
      · dsimp only [S4]; split
        · exact embed_ap4_of_laws Z32 Z32 z32Mul17 z32Mul17 (z32Lin_mul ⟨17, by decide⟩) h17Inj hfree3
        · exact hfree3
      · dsimp only [S4]; split
        · rw [countTrueVars_bij_check z32Mul17 e32All e32All h17Inj (by decide) (by decide) (by decide) S3, hcardE3]
        · exact hcardE3
      · dsimp only [S4]; split
        · rw [countTrueVars_bij_check z32Mul17 o32All o32All h17Inj (by decide) (by decide) (by decide) S3, hcardO3]
        · exact hcardO3
      · have hS4_0 : S4 ⟨0, by decide⟩ = true := by
          dsimp only [S4]; split
          · change S3 (z32Mul17 ⟨0, by decide⟩) = true
            rw [show z32Mul17 ⟨0, by decide⟩ = ⟨0, by decide⟩ by decide]; exact hS3_0
          · exact hS3_0
        have hS4_2 : S4 ⟨2, by decide⟩ = true := by
          dsimp only [S4]; split
          · change S3 (z32Mul17 ⟨2, by decide⟩) = true
            rw [show z32Mul17 ⟨2, by decide⟩ = ⟨2, by decide⟩ by decide]; exact hS3_2
          · exact hS3_2
        have hS4_4_30 : S4 ⟨30, by decide⟩ = false ∨ S4 ⟨4, by decide⟩ = true := by
          dsimp only [S4]; split
          · change S3 (z32Mul17 ⟨30, by decide⟩) = false ∨ S3 (z32Mul17 ⟨4, by decide⟩) = true
            rw [show z32Mul17 ⟨4, by decide⟩ = ⟨4, by decide⟩ by decide,
                show z32Mul17 ⟨30, by decide⟩ = ⟨30, by decide⟩ by decide]
            exact hS3_4_30
          · exact hS3_4_30
        have hS4_1_17 : S4 ⟨17, by decide⟩ = false ∨ S4 ⟨1, by decide⟩ = true := by
          dsimp only [S4]; split
          · rename_i hc
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
            right; change S3 (z32Mul17 ⟨1, by decide⟩) = true
            rw [show z32Mul17 ⟨1, by decide⟩ = ⟨17, by decide⟩ by decide]; exact hc.1
          · rename_i hnc
            cases h17 : S3 ⟨17, by decide⟩
            · exact Or.inl rfl
            · cases h1 : S3 ⟨1, by decide⟩
              · exfalso; apply hnc; rw [h17, h1]; rfl
              · exact Or.inr rfl
        rw [evalCNF_iff]
        intro c hc
        simp only [z32SymB, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl
        · rw [evalClause_iff]; exact ⟨posLit 0, by simp, by rw [evalLit_posLit]; exact hS4_0⟩
        · rw [evalClause_iff]; exact ⟨posLit 2, by simp, by rw [evalLit_posLit]; exact hS4_2⟩
        · rw [evalClause_iff]
          rcases hS4_4_30 with h30 | h4
          · exact ⟨negLit 30, by simp, by rw [evalLit_negLit]; change !(S4 ⟨30, by decide⟩) = true; rw [h30]; rfl⟩
          · exact ⟨posLit 4, by simp, by rw [evalLit_posLit]; exact h4⟩
        · rw [evalClause_iff]
          rcases hS4_1_17 with h17 | h1
          · exact ⟨negLit 17, by simp, by rw [evalLit_negLit]; change !(S4 ⟨17, by decide⟩) = true; rw [h17]; rfl⟩
          · exact ⟨posLit 1, by simp, by rw [evalLit_posLit]; exact h1⟩

/-- Combine Case A (`|Ey| ≥ 10, |Oy| ≥ 7`) and Case B (`|Ey| ≥ 9, |Oy| ≥ 8`) LRAT checks
    into an unconditional `Z4xZ8.UpperBound 16`. -/
theorem z4x8_upper_of_cases {stepsA stepsB : List LRATStep}
    (hA : checkLRAT 242 (groupTwoCounterCNF Z4xZ8 ey48No0 9 oy48No1 6 z4x8SymClauses) stepsA = true)
    (hB : checkLRAT 242 (groupTwoCounterCNF Z4xZ8 ey48No0 8 oy48No1 7 z4x8SymClauses) stepsB = true) :
    Z4xZ8.UpperBound 16 := by
  intro S hfree
  by_cases hle : subsetCard S ≤ 16
  · exact hle
  · exfalso
    have hsum : countTrueVars (toAssign S) ey48All + countTrueVars (toAssign S) oy48All = subsetCard S :=
      countTrueVars_partition S ey48All oy48All (by decide)
    have hcos := z4x8_coset_le_10 S hfree
    let S0 : Fin 32 → Bool :=
      if countTrueVars (toAssign S) ey48All ≥ countTrueVars (toAssign S) oy48All
      then S else fun x => S (z4x8Shift1 x)
    have hfree0 : Z4xZ8.AP4Free S0 := by
      dsimp [S0]; split
      · exact hfree
      · exact leftMul_ap4_transfer Z4xZ8 ⟨1, by decide⟩ hfree
    have hgeEO : countTrueVars (toAssign S0) ey48All ≥ countTrueVars (toAssign S0) oy48All ∧
                 countTrueVars (toAssign S0) ey48All + countTrueVars (toAssign S0) oy48All ≥ 17 ∧
                 countTrueVars (toAssign S0) ey48All ≤ 10 ∧
                 countTrueVars (toAssign S0) oy48All ≤ 10 := by
      dsimp [S0]; split
      · rename_i hge; omega
      · rename_i hlt
        have he1 : countTrueVars (toAssign (fun x => S (z4x8Shift1 x))) ey48All =
            countTrueVars (toAssign S) oy48All :=
          countTrueVars_bij_check z4x8Shift1 ey48All oy48All (fun _ _ h => Z4xZ8.mul_left_cancel h) (by decide) (by decide) (by decide) S
        have ho1 : countTrueVars (toAssign (fun x => S (z4x8Shift1 x))) oy48All =
            countTrueVars (toAssign S) ey48All :=
          countTrueVars_bij_check z4x8Shift1 oy48All ey48All (fun _ _ h => Z4xZ8.mul_left_cancel h) (by decide) (by decide) (by decide) S
        omega
    obtain ⟨S', hfree', heEq, hoEq, hsymSat⟩ := z4x8_normalize_exists S0 hfree0 (by omega) (by omega)
    have hS'0 : toAssign S' 0 = true := by
      have hc := (evalCNF_iff (toAssign S') z4x8SymClauses).mp hsymSat [posLit 0] (by simp [z4x8SymClauses])
      obtain ⟨l, hl, hev⟩ := (evalClause_iff _ _).mp hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      subst hl; rwa [evalLit_posLit] at hev
    have hS'1 : toAssign S' 1 = true := by
      have hc := (evalCNF_iff (toAssign S') z4x8SymClauses).mp hsymSat [posLit 1] (by simp [z4x8SymClauses])
      obtain ⟨l, hl, hev⟩ := (evalClause_iff _ _).mp hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      subst hl; rwa [evalLit_posLit] at hev
    have hErem : countTrueVars (toAssign S') ey48All = countTrueVars (toAssign S') ey48No0 + 1 :=
      countTrueVars_cons_true (toAssign S') 0 ey48No0 hS'0
    have hOrem : countTrueVars (toAssign S') oy48All = countTrueVars (toAssign S') oy48No1 + 1 :=
      countTrueVars_cons_true (toAssign S') 1 oy48No1 hS'1
    by_cases hcaseA : countTrueVars (toAssign S') ey48All ≥ 10
    · exact groupTwoCounter_unsat_sound Z4xZ8 ey48No0 9 oy48No1 6 z4x8SymClauses stepsA
        (by decide) (by decide) (by decide) hA S' hfree' (by omega) (by omega) hsymSat
    · exact groupTwoCounter_unsat_sound Z4xZ8 ey48No0 8 oy48No1 7 z4x8SymClauses stepsB
        (by decide) (by decide) (by decide) hB S' hfree' (by omega) (by omega) hsymSat

/-- Combine Case A (`|E| ≥ 8, |O| ≥ 6`) and Case B (`|E| ≥ 7, |O| ≥ 7`) LRAT checks
    into an unconditional `Z32.UpperBound 13`. -/
theorem z32_upper_of_cases {stepsA stepsB : List LRATStep}
    (hA : checkLRAT 284 (groupTwoCounterCNF Z32 e32Mod4No0 7 o32Mod4No1 5 z32SymA) stepsA = true)
    (hB : checkLRAT 284 (groupTwoCounterCNF Z32 e32No02 5 o32All 7 z32SymB) stepsB = true) :
    Z32.UpperBound 13 := by
  intro S hfree
  by_cases hle : subsetCard S ≤ 13
  · exact hle
  · exfalso
    have hsum : countTrueVars (toAssign S) e32All + countTrueVars (toAssign S) o32All = subsetCard S :=
      countTrueVars_partition S e32All o32All (by decide)
    have hcos := z32_coset2_le_8 S hfree
    let S0 : Fin 32 → Bool :=
      if countTrueVars (toAssign S) e32All ≥ countTrueVars (toAssign S) o32All
      then S else fun x => S (z32Shift1 x)
    have hfree0 : Z32.AP4Free S0 := by
      dsimp [S0]; split
      · exact hfree
      · exact leftMul_ap4_transfer Z32 ⟨1, by decide⟩ hfree
    have hgeEO : countTrueVars (toAssign S0) e32All ≥ countTrueVars (toAssign S0) o32All ∧
                 countTrueVars (toAssign S0) e32All + countTrueVars (toAssign S0) o32All ≥ 14 ∧
                 countTrueVars (toAssign S0) e32All ≤ 8 ∧
                 countTrueVars (toAssign S0) o32All ≤ 8 := by
      dsimp [S0]; split
      · rename_i hge; omega
      · rename_i hlt
        have he1 : countTrueVars (toAssign (fun x => S (z32Shift1 x))) e32All =
            countTrueVars (toAssign S) o32All :=
          countTrueVars_bij_check z32Shift1 e32All o32All (fun _ _ h => Z32.mul_left_cancel h) (by decide) (by decide) (by decide) S
        have ho1 : countTrueVars (toAssign (fun x => S (z32Shift1 x))) o32All =
            countTrueVars (toAssign S) e32All :=
          countTrueVars_bij_check z32Shift1 o32All e32All (fun _ _ h => Z32.mul_left_cancel h) (by decide) (by decide) (by decide) S
        omega
    by_cases hcaseA : countTrueVars (toAssign S0) e32All ≥ 8
    · obtain ⟨S', hfree', heEq, hoEq, hsymSat⟩ := z32_normalize_A S0 hfree0 (by omega) (by omega)
      have hS'0 : toAssign S' 0 = true := by
        have hc := (evalCNF_iff (toAssign S') z32SymA).mp hsymSat [posLit 0] (by simp [z32SymA])
        obtain ⟨l, hl, hev⟩ := (evalClause_iff _ _).mp hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        subst hl; rwa [evalLit_posLit] at hev
      have hS'1 : toAssign S' 1 = true := by
        have hc := (evalCNF_iff (toAssign S') z32SymA).mp hsymSat [posLit 1] (by simp [z32SymA])
        obtain ⟨l, hl, hev⟩ := (evalClause_iff _ _).mp hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        subst hl; rwa [evalLit_posLit] at hev
      have hErem : countTrueVars (toAssign S') e32Mod4All = countTrueVars (toAssign S') e32Mod4No0 + 1 :=
        countTrueVars_cons_true (toAssign S') 0 e32Mod4No0 hS'0
      have hOrem : countTrueVars (toAssign S') o32Mod4All = countTrueVars (toAssign S') o32Mod4No1 + 1 :=
        countTrueVars_cons_true (toAssign S') 1 o32Mod4No1 hS'1
      exact groupTwoCounter_unsat_sound Z32 e32Mod4No0 7 o32Mod4No1 5 z32SymA stepsA
        (by decide) (by decide) (by decide) hA S' hfree' (by omega) (by omega) hsymSat
    · obtain ⟨S', hfree', heEq, hoEq, hsymSat⟩ := z32_normalize_B S0 hfree0 (by omega)
      have hS'0 : toAssign S' 0 = true := by
        have hc := (evalCNF_iff (toAssign S') z32SymB).mp hsymSat [posLit 0] (by simp [z32SymB])
        obtain ⟨l, hl, hev⟩ := (evalClause_iff _ _).mp hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        subst hl; rwa [evalLit_posLit] at hev
      have hS'2 : toAssign S' 2 = true := by
        have hc := (evalCNF_iff (toAssign S') z32SymB).mp hsymSat [posLit 2] (by simp [z32SymB])
        obtain ⟨l, hl, hev⟩ := (evalClause_iff _ _).mp hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        subst hl; rwa [evalLit_posLit] at hev
      have hErem1 : countTrueVars (toAssign S') e32All = countTrueVars (toAssign S') (2 :: e32No02) + 1 :=
        countTrueVars_cons_true (toAssign S') 0 (2 :: e32No02) hS'0
      have hErem2 : countTrueVars (toAssign S') (2 :: e32No02) = countTrueVars (toAssign S') e32No02 + 1 :=
        countTrueVars_cons_true (toAssign S') 2 e32No02 hS'2
      exact groupTwoCounter_unsat_sound Z32 e32No02 5 o32All 7 z32SymB stepsB
        (by decide) (by decide) (by decide) hB S' hfree' (by omega) (by omega) hsymSat


/-! ## 5. Kernel-Checked LRAT Certificates for `Z4xZ8` and `Z32` (Pure `decide`, Zero `native_decide`) -/

set_option maxHeartbeats 40000000

-- Z4xZ8 Case A (|Ey| ≥ 10, |Oy| ≥ 7): 208 steps, 2968 hints
private def lrat_Z4xZ8_A_c0 : List LRATStep := [
  .add 886 [140,115,59,63] [525,510,511,524,278],
  .add 887 [49,33] [882,885,213],
  .add 888 [206,44,36,141] [596,582,538,568,552,554,566,539,580,887,595],
  .add 889 [193,206,59,63] [594,595,428,430,608,624,622],
  .add 890 [88] [882,468,469,455,456,109,449],
  .add 891 [100] [890,482],
  .add 892 [112] [891,495],
  .add 893 [124] [892,508],
  .add 894 [114,59,63] [890,891,497,496,483,210],
  .add 895 [32,180,141] [884,539,567,553],
  .add 896 [155,192,33,180] [553,568,566,567,554,580,389],
  .add 897 [21,205,41,142,59,63] [882,607,9,624,622,621,608,444],
  .add 898 [24,20,142,59,63] [890,891,496,527,511,513,526,498,212,483],
  .add 899 [167,142,48,180,59,63] [882,890,566,567,579,884,593,607,897,898,278,288,526,623,621,512,608,624,498,208,483],
  .add 900 [41,37,142,48,33,59,63] [882,890,338,894,886,538,551,564,578,593,607,897,898,278,288,526,623,621,512,608,624,498,208,483],
  .add 901 [20,205,142,33,59,63] [882,890,898,607,278,288,526,623,621,512,608,624,498,208,483],
  .add 902 [192,48,180,59,63] [882,894,886,538,895,551,896,540,527,899,552,900,565,579,580,593,19,901,455,210,280,513,511,499,526,485,470,161,157,608,624,622],
  .add 903 [207,59,63] [609,610,623,444],
  .add 904 [180,59,63] [894,903,886,889,895,902,887],
  .add 905 [206,59,63] [889,904,581],
  .add 906 [59,63] [903,905],
  .add 907 [21,53,219,153,33,192] [882,622,623,551,581,624,25,896,396,126,540,567,565,527,552,580,513,250,175,499,449,486,457,472],
  .add 908 [53,219,153,33,192] [882,891,907,622,623,551,581,496,624,25,896,511,540,526,527,112,317,513,455,565,498,580,484,171,470],
  .add 909 [40,102,57,153,192] [882,890,484,483,551,581,471,565,567,580,552,19,66,457,449],
  .add 910 [45,29,17,90,219] [622,623,624,66,171,449,470,456],
  .add 911 [20,24,219,141,142,206] [890,891,496,622,623,527,511,624,513,526,498,484,483,910,888,64,159,449,470,456],
  .add 912 [219,141,33,192,206] [882,622,623,538,25,581,896,624,551,540,527,911,513,396,126,499,909,565,567,486,497,580,552,511,526,171,64,472,449,457],
  .add 913 [12,8,104,57,45] [455,486,470,472,485,457,76,449],
  .add 914 [178,45,153,33] [566,551,552,565,389],
  .add 915 [37,57,53,45,153,33,192] [882,119,389,25,581,896,909,540,527,513,499,498,913,175],
  .add 916 [57,53,45,153,33,192] [882,890,891,25,915,581,896,552,540,567,13,526,511,497,496,484,483,175,76,470,449,456],
  .add 917 [41,61,53,142] [882,890,891,13,9,526,496,512,511,498,208,483],
  .add 918 [102,77,61,53,45,142] [890,891,484,483,470,282,161,157,496,526,511],
  .add 919 [20,77,61,53,45,142] [918,527,498,514,512,513,500,526,208,171,485,470],
  .add 920 [45,218,153,33,48,192] [882,914,581,896,579,540,593,527,607,608,514,916,501,621,624,917,567,552,119,455,919,175,60,449,457,472,486,487,499,282,513],
  .add 921 [141,33,48,192,206] [882,890,891,538,912,581,896,551,920,540,564,888,578,580,593,565,607,608,13,917,526,624,621,25,511,497,496,484,483,60,159,449,470,456],
  .add 922 [24,21,53,140,33,192] [882,892,509,525,524,523,511,317,321,536,497,455,484,470,471,161,457,580,449,565,60,550],
  .add 923 [404,291,26,38,63] [883,797,696,777,716,757,736,738,755,718,775,697,796,36],
  .add 924 [43,55,291,350,26,63] [883,54,402,697,739,718],
  .add 925 [20,53,140,33,63] [882,883,891,496,525,906,510,511,512,880,524,37,49,311,498,860,321,840,484,455,819,470,799,3,33,172,301,779,625,759,635,655,676,696,923,716,817,736,838,859,924,798,777,757,756,738,737,136,718,636,698,657,678],
  .add 926 [5,46,38,50,33,63] [882,883,59,1,67,348,906,625,880,635,860,655,840,676,819,696,923,799,716,817,779,736,838,759,859,924,798,777,757,756,738,737,136,718,636,698,657,678],
  .add 927 [291,26,366,25,21,53,63] [696,757,716,738,737,736,718,223,756,698,697,359,291,678,140,625,657,636],
  .add 928 [91,25,21,140] [484,525,497,512,510,499,524,485,202],
  .add 929 [53,140,33,192,63] [882,883,925,906,922,880,928,37,49,247,860,926,840,449,819,456,799,470,779,3,33,172,301,759,625,635,655,676,927,923,777,817,798,838,924,859],
  .add 930 [366,55,233,14,26,18] [757,635,738,655,718,676,698,696,678,716,657,736,737,636,756,335],
  .add 931 [38,406,367,55,291,26,63] [799,777,779,798,759,924],
  .add 932 [138,21,25] [890,893,523,522,510,202,497,483],
  .add 933 [188,151,33] [577,549,564,562,563,550,576,389],
  .add 934 [21,25,52,140,33,48,63] [882,883,932,288,928,247,536,471,933,591,606,621,624,116,289,422,457,926,449],
  .add 935 [25,52,140,33,48,63] [882,883,891,288,934,525,906,496,512,880,510,498,860,523,524,484,536,311,933,840,591,606,621,624,289,422,926,819,449,456,470,3,33,172,301,625,635,655,676,923,817,838,859,930,931],
  .add 936 [65,217,50,90,21,33,63] [882,883,456,471,906,470,457,880,3,33,172,301,252,860,625,624,840,635,621,655,51,35,676,819,923,817,838,859,930,931],
  .add 937 [57,5,50,21,33,63] [883,51,35,926],
  .add 938 [33,48,192,206,63] [883,890,891,892,921,525,929,935,509,511,523,524,497,496,536,484,483,933,309,591,606,936,449,937,621,624,41,53,926],
  .add 939 [138,21] [892,523,932,509],
  .add 940 [45,50,46,38,5,63] [882,883,239,28,59,1,906,625,880,635,860,655,840,676,819,923,817,838,859,930,931],
  .add 941 [5,205,45,37,21,63] [883,60,608,622,623,624,51,35,448,940],
  .add 942 [21,32,48,192,63] [882,939,884,537,581,551,895,567,565,525,552,579,580,19,593,941,449,457,471,484,928,497,511],
  .add 943 [48,192,206,63] [890,891,938,581,884,942,895,496,525,510,511,512,523,498,537,483,909,551,623,565,579,593,607,608,621,208,624],
  .add 944 [20,77,37,128,49] [891,496,512,511,498,173,484,470],
  .add 945 [37,45,140,49,63] [882,883,19,525,885,455,944,257,386,249,940,449,457,471,484,928,497,511],
  .add 946 [138] [891,523,939,510,496],
  .add 947 [150] [946,536],
  .add 948 [162] [947,549],
  .add 949 [140,33,63,192] [887,929,943,610],
  .add 950 [152,192,63] [946,538,537,949],
  .add 951 [140,192,63] [525,949,581,950,512,884,567,551,552,565,580,945,943,942,609,498,623,909],
  .add 952 [192,63] [581,950,951,895,887,943,609,610,908],
  .add 953 [102,129,168,33,63] [883,890,484,483,887,952,471,595,609,610,623,433,214,418,926,449,456,457,470,130,219,526,554,540],
  .add 954 [131,180,53] [882,527,568,540,555,553,542,567,528,317],
  .add 955 [29,180,33,153,63] [882,883,887,952,595,609,610,623,321,13,954,433,382,318,25,567,513,926,552,499,449,486,457,471,472,485,219],
  .add 956 [166,28,33,153,63] [882,891,553,552,887,952,540,594,595,526,607,609,610,623,433,25,511,497,496,484,60,936,449],
  .add 957 [180,33,153,63] [882,891,568,955,887,952,555,956,595,542,567,609,528,622,623,624,25,396,513,496,498,511,953],
  .add 958 [17,233,14,18,26,50,53,63] [883,214,418,635,906,655,880,676,860,923,840,817,819,838,859,930,931],
  .add 959 [46,38,233,14,18,26,50,63] [635,906,655,880,676,860,923,840,817,819,838,859,930,931],
  .add 960 [157,45,33] [555,887,597,583,570,569,556,389],
  .add 961 [21,233,14,18,26,50,57,63] [883,51,35,959],
  .add 962 [33,153,63] [882,883,890,887,957,952,597,582,595,47,45,960,239,28,609,610,625,542,622,623,433,958,961,529,624,25,483,515,498,500,513,528,321,171,913],
  .add 963 [233,14,57,50,53,45,141,63] [882,239,28,538,952,961,958,962,885,884,539,597,595,583,609,569,622,555,554,624,541,19,919,455],
  .add 964 [61,20,77,57,53,45,32] [445,919,884,597,541,583,555,569],
  .add 965 [20,7,57,53,45,155,32] [882,883,3,95,1,449,456,964,624,622,609,596,583,569,555,554,541,19,527,913,514,500]
]

private def lrat_Z4xZ8_A_c1 : List LRATStep := [
  .add 966 [8,142,21,65,12,57,45] [913,457,527,499,472,514,513,512,501,526,487,242],
  .add 967 [195,57,53] [596,597,609,438,622,624],
  .add 968 [7,57,53,45,155,32] [882,883,3,95,1,965,967,449,583,569,555,554,541,19,966],
  .add 969 [57,50,53,45,141,63] [882,883,967,538,583,962,884,539,569,968,555,554,625,541,19,963,527,33,59,514,913,449,500,966],
  .add 970 [50,53,45,141,63] [882,883,969,538,952,623,962,594,609,884,539,607,596,595,621,583,885,624,569,214,418,282,555,554,940,541,19,449,527,455,457,513,919,499,175,486,472],
  .add 971 [53,45,141,63] [970,952,433,439,623,595,609],
  .add 972 [45,141,63] [882,971,538,952,610,962,594,596,595,884,539,608,583,885,623,569,76,555,554,449,541,19,159,527,913,966,514,500],
  .add 973 [195] [596,609,610,623,967],
  .add 974 [183] [973,583],
  .add 975 [141,180,63] [538,895,962],
  .add 976 [33,140,57,53,63] [882,25,525,925,433,952,511,937,594,497,449,607,484,936],
  .add 977 [102,77,37,57] [890,484,483,159,470],
  .add 978 [21,180,57,53,63] [882,883,946,51,35,975,433,525,976,884,537,567,552,60,375,12,449,456,977,497,511,928,470,3,33,625,959],
  .add 979 [180,57,53,63] [882,883,891,946,975,978,433,525,976,496,512,884,537,511,498,567,37,49,552,375,12,977,456,449,59,1,959,625],
  .add 980 [5,45,50,57,63] [882,883,890,59,1,972,239,28,76,625,525,483,961,512,498],
  .add 981 [103,77,140,45,53] [497,525,511,512,498,928,175,470],
  .add 982 [57,53,63] [882,883,890,973,979,433,582,980,972,239,28,449,456,981,484,483,470,214,418,3,33,625,959],
  .add 983 [102,77,53,63] [882,883,890,946,973,974,484,483,982,952,470,214,418,623,594,3,33,609,607,625,595,621,887,439,624,884,537,569,555,541,918,582,567,552,375,12,959],
  .add 984 [141,32,63] [973,972,975,582],
  .add 985 [53,63] [883,891,946,973,982,952,623,594,609,607,595,621,885,887,439,624,214,418,884,537,984,282,525,511,497,496,983,456,449,940,60,582,552,567],
  .add 986 [5,37,63] [882,883,59,1,375,12,952,985,625,594,610,608,595,622,885,624,435,41,53,959],
  .add 987 [37,63] [986,952,985,449,594,610,608,456,595,623,977,887,497,984,510,525,524,944,248],
  .add 988 [103,63] [497,952,985,510,594,610,608,595,623,887,984,525,524,512,248,498],
  .add 989 [63] [882,883,890,891,946,973,952,985,987,988,594,610,608,484,483,595,622,623,887,624,884,537,984,435,552,567,582,239,28,980,910,449,524,456,510,470,496,3,33,961,625],
  .add 990 [483] [989,881],
  .add 991 [465] [990,879],
  .add 992 [447] [991,860],
  .add 993 [55,18,26,50,53,233,14,38,46,57] [990,930,436,878,777,858,797,838,817],
  .add 994 [366,22,30,51,271] [883,757,675,737,695,717,715,697,735,676,756,34],
  .add 995 [27,59,43,368,22,30,233,14] [883,300,360,636,758,657,737,677,717,697],
  .add 996 [51,53,37,233,14,38,46,57] [882,883,990,991,22,330,431,635,859,655,839,675,994,819,695,777,799,798,797,779,817,759,837,739,857,878,995,716,718,737,697,758,676,48],
  .add 997 [445,53,57] [990,991,858,859,878,436],
  .add 998 [22,30,404,50,37,233,14,38,46] [882,883,990,797,635,777,655,757,675,737,695,716,715,371,735,755,756,775,360,795,878,815,857,836],
  .add 999 [15,90] [882,883,33,59,470,449,456],
  .add 1000 [7,90] [882,883,3,1,470,449,456],
  .add 1001 [308,25,21,271] [696,675,676,695,221],
  .add 1002 [445,25,21] [990,991,858,859,878,244],
  .add 1003 [30,37,50,25,38,46,21,90] [1002,999,1000,838,625,817,635,998,797,655,240,777,1001,716,757,737],
  .add 1004 [31,51,32] [882,946,973,330,410,884,537,552,582,567],
  .add 1005 [22,30,406,54,51,309,38,46,90] [883,990,799,999,1000,779,625,759,635,739,655,994,777,797,798,817,837,857,878,995,716,718,737,697,758,676,48],
  .add 1006 [23,51,32] [882,946,973,22,10,884,537,552,582,567],
  .add 1007 [51,21,90,49] [883,991,257,386,999,1000,885,887,625,207,1004,1006,635,859,655,839,675,819,695,1005],
  .add 1008 [54,309,30,50,38,46] [883,990,991,859,715,838,735,817,755,797,775,777,795,757,756,815,737,836,716,857,360,878],
  .add 1009 [309,30,50,21,49] [882,883,946,973,990,257,386,885,887,1008,884,537,246,878,858,838,817,797,777,757,737,716,303,371,582,552,567],
  .add 1010 [308,21,271,17] [696,675,676,695,201],
  .add 1011 [55,26,18,31,406,38,90] [883,40,999,1000,798,625,777,930],
  .add 1012 [21,90,49] [882,883,946,973,990,991,992,1007,999,1000,885,887,257,386,840,625,884,537,819,635,655,1010,1009,243,204,676,1011,716,859,736,838,755,817,775,797,795,777,815,757,836,738,857,718,878,697,272,14,552,582,567],
  .add 1013 [31,50,29,25,90,49] [882,883,946,973,990,991,992,840,39,55,275,308,999,1000,887,819,1011,625,884,537,859,635,838,655,817,676,797,696,777,716,757,736,738,755,718,775,697,795,815,836,857,878,272,14,552,582,567],
  .add 1014 [309,30,50,29,49] [882,883,946,973,990,39,55,885,887,1008,884,537,312,878,858,838,817,797,777,757,737,716,303,371,582,552,567],
  .add 1015 [308,29,25,271] [696,675,676,695,259],
  .add 1016 [50,29,25,90,49] [1013,999,1000,1014,625,1015,635,655],
  .add 1017 [90,49,140] [883,891,991,999,1000,1012,885,887,525,625,496,511,635,510,655,524,1015,1016,39,55,1006,209,1004,859,1005,839,819],
  .add 1018 [91,140] [484,525,497,512,511,498,928],
  .add 1019 [46,38,22,30,54,51,426,309,90] [1005,819],
  .add 1020 [188] [947,948,577,933,563,884],
  .add 1021 [47,29,25,203] [883,318,422,37,624,606,621],
  .add 1022 [39,29,25,203] [883,49,382,289,606,624,621],
  .add 1023 [23,51,90] [1006,346,274,470,449,456],
  .add 1024 [54,46,38,30,51,90] [991,859,1023,999,1000,839,625,1019,635,695,655,675],
  .add 1025 [55,51,25,140] [891,281,283,524,496,510],
  .add 1026 [47,25,140] [883,891,1020,422,37,1018,1017,624,591,1021,606,524,621,510,51,496],
  .add 1027 [39,25,140] [883,891,1020,49,289,1018,1017,624,591,606,1022,621,524,35,510,496],
  .add 1028 [38,54,90,46,51] [1024,1004,81,158,449,470,456],
  .add 1029 [51,25,140] [1025,1026,1027,1018,1028],
  .add 1030 [114,328,31,271] [890,891,497,496,483,204,1010,716],
  .add 1031 [328,31,25,140] [1018,999,1000,625,635,655,1030,510,524,1015,275,716],
  .add 1032 [33,59,31,90] [332,350,449,470,456],
  .add 1033 [31,54,25,140] [882,946,973,990,1026,1027,1029,1031,1018,736,755,775,795,815,836,857,878,26,14,1032,582,884,537,567,552],
  .add 1034 [308,25,140] [891,1018,999,1000,625,635,655,1015,1001,524,496,510],
  .add 1035 [32,180,36] [946,884,537,567,552],
  .add 1036 [29,30,309,50,38,46,25,90] [882,973,990,1008,314,878,858,838,817,797,777,757,737,716,303,371,582,1035,63,176,449,470,456],
  .add 1037 [30,25,140] [882,891,973,1026,1027,1029,1034,1018,1008,1036,524,510,496,1002,1003,838,817,797,777,757,737,716,303,582,1035,63,176,449,470,456],
  .add 1038 [25,140] [882,883,973,990,1026,1027,1029,1037,1018,1033,1031,40,736,755,775,796,817,838,858,878,26,14,1032,582,1035],
  .add 1039 [39,140] [883,890,892,1020,1027,525,1018,1017,509,511,591,524,497,382,483,214,53,606,624,621],
  .add 1040 [31,55,140] [890,891,990,525,1018,1038,1039,511,497,496,483,243,204,207,246,1011,878,818,858,838],
  .add 1041 [47,140] [883,890,891,1020,525,1018,1017,1038,511,591,497,496,483,51,418,41,606,624,621],
  .add 1042 [55,140] [882,890,891,973,990,1040,525,1018,1038,1039,1041,511,999,1000,497,496,625,483,207,246,635,878,655,858,1010,838,817,797,777,757,737,716,303,371,582,1035,63,176,449,470,456],
  .add 1043 [140] [882,890,891,973,990,525,1018,1038,1039,1041,1042,511,999,1000,1028,497,496,625,483,635,655,1010,1008,1030,736,755,775,795,815,836,857,878,26,14,1032,582,1035],
  .add 1044 [152] [1043,538],
  .add 1045 [59,90,31] [882,973,1043,14,1032,582,895]
]

private def lrat_Z4xZ8_A_c2 : List LRATStep := [
  .add 1046 [32,28,20,90,17] [882,973,974,1043,884,895,539,569,581,582,555,554,19,541,455,526,470,944,219,595,623,609],
  .add 1047 [219,19,23] [622,623,624,263],
  .add 1048 [90,26,38,31,54,46,17] [990,1043,999,1000,1045,1028,625,878,635,857,655,836,675,815,795,775,755,736,716,696,1010,695,676,1047,225,609,1046,887,595,921],
  .add 1049 [206,33] [1043,887,595,921],
  .add 1050 [45,270,33] [883,45,47,655,625,635],
  .add 1051 [270,33,103] [882,883,973,1044,1050,1049,582,609,610,622,623,954,624,288,513,498,396,567,552,98,187,625,655,635],
  .add 1052 [37,423,23,54] [882,990,22,272,836,878,857],
  .add 1053 [180,36,61,53] [1044,568,552,554,567,540,917],
  .add 1054 [33,103,310,26,38,31,54,46] [882,973,990,1049,1051,609,610,622,623,228,624,676,696,697,716,736,755,775,795,815,1052,1053,582,10,414,836,878,857],
  .add 1055 [53,61,32,17] [882,973,974,1043,884,895,539,208,569,582,555,554,541,19,527,455,513,919,499,175,60,486,472,449,457],
  .add 1056 [57,32,17] [882,973,974,1043,884,895,539,569,582,555,554,66,541,19,159,449,527,913,966,514,500],
  .add 1057 [32,17] [1043,895,1056,581,623,594,608,607,1055,621,624],
  .add 1058 [31,103,310,54,46,17] [883,1057,1049,609,610,623,214,297,1054],
  .add 1059 [308,271,219] [696,675,676,695,1047],
  .add 1060 [103,310,54,366,46,17] [883,1058,757,1057,737,1049,1051,609,610,1059,622,623,214,1008,716,624,994,261],
  .add 1061 [90,54,46,17] [883,999,1000,1057,625,1049,635,609,610,655,622,623,214,1059,624,1028,1008,328,1048],
  .add 1062 [311,348,207] [717,738,609,610,737,718,623,297],
  .add 1063 [27,55,207] [882,973,303,371,609,610,582,622,1053,624],
  .add 1064 [103,404,46,17] [883,797,1057,1049,1051,609,610,1059,214,777,757,1062,1060,1063,716,736,737,755,40,775,796],
  .add 1065 [404,46,17] [883,797,1064,1057,484,1049,999,1000,1061,609,610,625,1063,623,214,635,431,777,655,993,757,1059,228,716,737],
  .add 1066 [366,46,17] [757,1065,1057,817,1049,609,610,1062,623,997,838,431,1061,1060,484],
  .add 1067 [26,22,30,309,271,368,51] [883,716,759,737,739,758,718,34,697,676],
  .add 1068 [46,17] [882,883,973,990,1065,1066,1057,817,1049,837,609,610,622,623,997,214,624,839,838,777,819,431,798,799,1061,857,196,90,779,484,878,625,1051,996,1059,1053,582,14,10,1067,995],
  .add 1069 [17] [883,1057,1068,1049,418,610],
  .add 1070 [102] [890,1069,483],
  .add 1071 [49] [1069,885],
  .add 1072 [32] [882,973,974,1043,1071,884,895,539,569,581,582,555,554,595,541,19,609,610,455,622,623,624,964,175,60,966,449],
  .add 1073 [206] [1072,1049],
  .add 1074 [218] [1073,609],
  .add 1075 [52] [1073,610],
  .add 1076 [230] [1074,622],
  .add 1077 [56] [1074,623],
  .add 1078 [60] [1076,624],
  .add 1079 [25] [882,1072,1077,25],
  .add 1080 [21,45] [882,974,1069,1072,1075,1077,1078,1079,175,396,126,960,913,569,542,499,529,513,515,527,501,540,487,554,472,60,457,449],
  .add 1081 [45] [1070,1072,1075,1077,1078,1079,960,1080,542,498,529,513,515,528,500,321,171,913],
  .add 1082 [181] [973,1081,582],
  .add 1083 [131] [1075,1082,954],
  .add 1084 [36] [1075,1078,1082,1053],
  .add 1085 [117] [1079,1083,513],
  .add 1086 [105] [1085,499],
  .add 1087 [20] [1070,1085,498],
  .add 1088 [91] [1069,1086,485],
  .add 1089 [9] [1072,1078,1087,116],
  .add 1090 [5] [1075,1084,1087,60],
  .add 1091 [79] [1088,471],
  .add 1092 [64] [1090,449],
  .add 1093 [] [1089,1091,1092,457]
]

private def lrat_Z4xZ8_A : List LRATStep := lrat_Z4xZ8_A_c0 ++ lrat_Z4xZ8_A_c1 ++ lrat_Z4xZ8_A_c2

-- Z4xZ8 Case B (|Ey| ≥ 9, |Oy| ≥ 8): 501 steps, 7122 hints
private def lrat_Z4xZ8_B_c0 : List LRATStep := [
  .add 886 [292] [883,677,678,660,661,32,652],
  .add 887 [308] [886,695],
  .add 888 [324] [887,712],
  .add 889 [340] [888,729],
  .add 890 [358,19] [887,888,889,748,747,731,730,260,713],
  .add 891 [358] [886,748,890,731,696,714],
  .add 892 [374] [891,765],
  .add 893 [379,43,35,428] [786,822,803,805,821,787,378],
  .add 894 [23,47,39,296,55] [883,85,271,143,652,681,662],
  .add 895 [55,165,210,27] [882,303,371,565,597,581],
  .add 896 [30,35,22,450,26,46,38,295] [883,845,697,827,715,809,734,791,753,773,771,755,789,736,807,717,825,698,844,356],
  .add 897 [31,431,54,33,13] [350,158,880,842,861],
  .add 898 [22,54,26,46,38,33,13] [882,883,863,3,33,845,652,827,661,809,679,791,697,715,734,752,769,787,805,823,897,896,753,772],
  .add 899 [54,26,46,38,33,13] [882,883,898,3,33,346,162,652,880,661,861,679,842,697,823,714,732,750,767,785,803,804,821,36,840,881,859,878],
  .add 900 [27,5,46,17,29,311,38,33] [883,63,348,206,292,715,881,733,879,751,861,769,843,787,825,805,807,823,789,841,770,859,38,878],
  .add 901 [26,46,17,29,13,38,33] [882,883,899,3,33,237,312,209,652,880,661,862,679,844,698,825,716,807,734,789,752,771,769,753,787,40,806],
  .add 902 [109,138,23,27] [504,521,520,505,240],
  .add 903 [92] [882,471,472,456,457,109,449],
  .add 904 [106] [903,487],
  .add 905 [120] [904,502],
  .add 906 [134] [905,517],
  .add 907 [231,23,27] [634,635,650,299],
  .add 908 [32,155,200] [884,554,586,570],
  .add 909 [45,294,33] [883,45,47,679,652,661],
  .add 910 [294,155,328,214,48,53,27] [883,553,602,908,909,601,585,569,98,187,652,679,661],
  .add 911 [37,294,41,33] [883,98,187,679,652,661],
  .add 912 [7,94] [882,883,3,1,473,449,457],
  .add 913 [23,482,54,45,429] [882,414,10,840,878,859],
  .add 914 [59,380,45,345,27] [882,883,52,14,751,770],
  .add 915 [45,345,38,46,27] [882,303,750,28,767,881,785,879,803,861,821,843,825,807,789,914,878,859,841,840,823,410,805,751,787,769],
  .add 916 [17,168,55,51,27] [904,553,209,207,537,503,521,519,505,535,489,552,176,63,473,449,457],
  .add 917 [33,16,154,53,55,27] [176,63,538,449,523,457,508,473,492,490,475,506,458,521,112,537],
  .add 918 [53,55,51,44,27] [882,903,425,371,431,650,634,618,601,585,569,553,916,488,917,504,552,519,536,535,520,281],
  .add 919 [32,151,198,36] [884,550,584,567],
  .add 920 [16,51,55,27] [882,903,885,488,371,303,918,504,635,519,618,534,601,919,585,176,63,569,449,553,457,538,473,523,490,506,507,522,283],
  .add 921 [51,55,27] [882,920,371,303,918,916,635,569,619,585,603,601,586,618,884,21],
  .add 922 [41,156,24,61,53,109] [882,392,539,522,27,505],
  .add 923 [48,215,65,12,33,44,36] [882,620,618,457,603,634,635,473,587,649,650,489,571,651,25,504,555,520,922,586,569,553,538,537,522,321,506,458,491,475],
  .add 924 [49,33] [882,885,213],
  .add 925 [169,61,8,29,96,40,214] [568,602,584,586,601,569,171,64,475,449,458],
  .add 926 [124,8,167,53,40,214,16] [903,506,456,488,490,505,474,473,458,161,449,601,250,584,567],
  .add 927 [58,54,431,21,17] [880,861,841,842,859,249,878,881],
  .add 928 [328,21,295,17] [716,697,698,715,201],
  .add 929 [54,449,431,17,21] [861,927,879,210,881],
  .add 930 [53,381,17,21] [883,214,418,788,789,805,807,823,825,843,929,207,246,844,880,862],
  .add 931 [347,414,55,38] [883,752,807,769,789,787,771,806,753,402],
  .add 932 [150,17,21] [905,906,534,533,518,242],
  .add 933 [49,43,35,294,21] [194,104,679,652,661],
  .add 934 [33,210,7,294,165] [883,909,597,98,581,565],
  .add 935 [7,35,294,48,17,21] [106,932,216,357,549,651,648,631,614,598,934,884,550,582,566],
  .add 936 [32,196,151] [884,550,582,566],
  .add 937 [35,294,43,48,17,21] [883,935,932,652,549,661,679,180,363,255,651,648,631,614,598,936,909,187,597,565,581],
  .add 938 [43,398,34,329,45,33] [733,342,398,915,789,734,770,752],
  .add 939 [362,329,17,21] [752,733,734,751,204],
  .add 940 [414,397,34,329,45,33] [807,806,938],
  .add 941 [27,34,45,33,17,21] [882,883,204,241,303,28,909,45,47,881,928,652,879,939,861,770,843,788,826,940,825,342,808,790,789,772,43,753,662,735,681,717,699],
  .add 942 [398,26,415,34,295,45,17,21] [882,790,824,928,772,939,734,754,770,753,736,789,243,410,14,718,698,700,880,927,717,862,894,844,825],
  .add 943 [433,431,17,21] [843,929,246,207,880,844,862],
  .add 944 [34,45,33,17,21] [941,909,928,939,770,788,940,824,942,943,826,825,808,342],
  .add 945 [45,33,17,21] [882,944,909,355,339,928,733,939,915,769,734,787,805,823,943,825,807,931,789,927,771,14,753],
  .add 946 [54,23,31,431,17,21] [929,927,842,324],
  .add 947 [39,227,17,21] [883,214,35,53,631,651,648],
  .add 948 [329,26,364,35,431,414,38,48,17,21] [939,734,754,753,931,769,736,243,946,787,717,806,698,937],
  .add 949 [15,35,227,17,21] [180,363,255,631,651,648],
  .add 950 [294,14,35,48,17,21] [679,935,661,652],
  .add 951 [7,35,227,17,21] [106,216,357,631,651,648],
  .add 952 [56,243,52,329,35,38,48,17,21] [882,883,650,648,733,939,932,633,651,769,549,616,396,41,787,805,823,943,825,807,789,771,948,52,915,927,599,371,582,565],
  .add 953 [46,295,35,38,48,17,21] [883,928,939,769,787,805,823,943,825,807,789,771,948,204,241,52,753,927,735,207,717,842,698,860,295,878,881],
  .add 954 [35,227,48,17,21] [883,947,949,950,928,953,418,51,631,952],
  .add 955 [381,56,227,17,21] [883,930,947,631,789,648,807,651,824,41,943,825],
  .add 956 [415,46,17,21] [824,825,943],
  .add 957 [26,360,17,21] [886,888,730,750,749,732,243,714,696],
  .add 958 [360,17,21] [887,957,204,241,749,713,731],
  .add 959 [61,43,294,17] [220,403,679,652,661],
  .add 960 [43,294,56,227,17] [959,651,648,631,90,196,652,679,661],
  .add 961 [56,34,227,17,21] [883,958,955,947,768,770,787,939,928,960,806,956,418,41,631,651,648],
  .add 962 [34,227,17,21] [883,961,958,947,51,768,956,787,807,806,789,251,405,770,652,939,661,928,679],
  .add 963 [26,227,17,21] [883,962,947,954,949,951,257,652,956,661,807,679,789,928,771,939,734,754,769,931,753,736,787,243,805,698,823,717,946],
  .add 964 [227,17,21] [883,962,963,947,954,949,951,204,241,52,257,652,956,661,807,679,789,928,771,939,753,769,735,787,717,805,698,823,356,927,842,295,860,881,878],
  .add 965 [55,27,226,151] [882,371,615,549,600,895,919,614,924]
]

private def lrat_Z4xZ8_B_c1 : List LRATStep := [
  .add 966 [431,49,27,38,17,21] [882,883,886,943,213,257,964,241,932,958,825,936,615,965,599,927,929,915,38,842,733,768,928,715,787,696,806,138,182,660,679],
  .add 967 [49,27,38,17,21] [882,883,213,257,966,964,932,958,936,823,615,767,805,599,785,787,915,804,768,733,933,928],
  .add 968 [430,397,37,33] [824,805,806,340,823],
  .add 969 [27,38,17,21] [882,883,967,964,932,614,965,549,598,564,936,945,597,581,580,565,911,12,928,881,939,879,769,861,787,843,968,826,927,38,770,789,807,808,956,388],
  .add 970 [33,43,38,17,21] [924,945,964,932,614,597,549,581,564,565,580,340,911,956,953,928,807,939,789,770],
  .add 971 [43,431,38,17,21] [882,883,970,969,964,932,936,615,598,599,614,257,182,104,956,652,807,661,789,679,771,928,734,931,753,927,14],
  .add 972 [47,380,17,21] [883,257,964,932,614,549,598,564,936,945,597,581,580,565,911,367,928,770,939],
  .add 973 [33,378,17,21] [924,945,769,964,932,614,597,939,549,581,928,564,565,911,580],
  .add 974 [378,17,21] [769,973,964,932,958,939,936,768,928,598,614,194,92,679,652,661],
  .add 975 [46,38,17,21] [956,974,787,805,806,823,971],
  .add 976 [38,17,21] [883,975,964,932,257,972,614,789,598,807,936,824,970,943,808,826],
  .add 977 [26,17,21] [883,963,976,932,386,549,614,564,598,936,945,597,581,580,565,911,44,42,364,351,928,652,939,734,770,788,968,806,943,956,826,43,808,662,790,681,772,754,753,736,243,718,700],
  .add 978 [17,21] [882,883,964,976,977,932,386,241,204,965,549,614,564,598,936,945,597,581,580,565,911,44,42,364,351,12,928,652,881,939,879,770,861,788,843,806,826,956,808,43,790,662,772,681,753,699,735,717],
  .add 979 [210,33,167] [598,566,583,581,582,567,597,366],
  .add 980 [37,447,23,27] [882,12,272,371,881,878,859],
  .add 981 [63,33,96,197,56,27,21] [882,28,348,301,924,599,449,475,616,458,632,116,648,651],
  .add 982 [44,183,56,214,21] [882,583,601,978,599,584,885,616,27,632,651,648],
  .add 983 [447,56,23,27,21] [882,903,980,907,978,885,488,618,902,536,551,567,982,28,303,414,881,859,878],
  .add 984 [428,363] [822,769,805,786,788,804,770,893],
  .add 985 [56,23,429,27,21] [882,903,983,907,978,840,885,488,10,22,618,902,982,536,567,551],
  .add 986 [451,61,57] [862,863,880,440],
  .add 987 [56,44,183,21] [650,982,978,634,885,618],
  .add 988 [38,244,381,45,183,27,345,16] [882,883,634,789,28,303,915,885,881,618,879,602,861,843,826,808,342,387,18,20,908,584,449,538,600,457,616,473,633,490,37,506,522],
  .add 989 [65,12,16,56,29,227,33,126] [457,508,473,492,490,475,507,458,126,321,651,631,648],
  .add 990 [5,109,39,29,227,37,140] [883,78,382,651,648,631,60,49,505,522],
  .add 991 [25,47,56,227] [883,37,422,631,651,648],
  .add 992 [16,124,39,29,227,33,37,140] [883,903,488,506,505,382,990,490,449,474,458,321,126,631,651,648],
  .add 993 [17,56,39,227] [883,214,53,631,651,648],
  .add 994 [39,29,227,33,37,140] [883,382,993,992,522,49,289,631,651,648],
  .add 995 [153,210] [551,598,566,979,582,884],
  .add 996 [27,449,37] [882,12,371,861,881,879],
  .add 997 [38,347,33,432,55,37] [752,931,826,825,340,367,808,770,789],
  .add 998 [33,432,55,26,37] [882,883,187,98,826,8,652,661,679,698,716,734,752,997,337,365,770,808,788,790,806,772,825,754,43,736,662,718,681,700],
  .add 999 [124,95] [506,489,490,505,978],
  .add 1000 [48,201,112,35,47,37] [882,883,620,602,603,165,73,618,16,449,635,458,418,475,492],
  .add 1001 [52,215,39] [883,635,617,618,633,885,649,53,651],
  .add 1002 [215,32,47,39] [883,903,1001,884,418,37,885,488,620,618,604,634,588,650,572,51,318,556,505,539,522],
  .add 1003 [53,32,47,39,37] [882,883,903,905,418,37,884,1002,488,518,602,504,534,908,520,550,538,537,536,522,382,552,926,505,568,119,987],
  .add 1004 [56,16,52,214,32,47,37] [903,650,885,488,884,633,504,616,519,600,534,584,936,568,598,552,614,536,991,520],
  .add 1005 [16,32,47,39,37] [883,903,488,1002,1003,602,1004,908,51,318,505,537,521],
  .add 1006 [57,17,214,32,39,37] [882,883,904,382,35,159,602,884,503,908,519,537,535,521,552,999,568,473,584,456,601,119],
  .add 1007 [32,47,39,37] [883,904,884,1002,1005,978,1006,503,993,519,615,534,600,936,584,598,568,614,552,39,535],
  .add 1008 [29,17,433,55] [209,312,844,880,862],
  .add 1009 [17,433,33,39,55,37] [882,883,904,978,1008,924,214,53,503,651,519,649,535,633,995,616,614,600,993,11,520,537,553,568,583,584,599,366],
  .add 1010 [185,214,33,37] [585,602,601,586,366],
  .add 1011 [57,140,109,33,47] [882,883,11,51,522,505],
  .add 1012 [199,124,244,167,214,16,33,37] [882,600,601,885,616,16,366,633,926],
  .add 1013 [28,214,16,33,47,37] [903,1010,885,488,570,504,555,519,539,535,1011,551,995,650,614,991,520,522,537,1012,505,553,568,584,987,366],
  .add 1014 [153,124,56,29,214,16,33,39,37] [903,551,995,650,885,488,614,1012,505,994,538,553,568,584,987,366],
  .add 1015 [124,56,29,214,433,33,39,55,37] [903,1008,488,1014,504,536,520,314,281,880,844,862],
  .add 1016 [45,96,169,56,29,214,33,37] [882,16,366,568,924,925,584,651,600,648,616,632],
  .add 1017 [214,433,47,39,55,37] [882,883,1007,924,1010,1009,570,1013,555,318,540,650,1015,521,536,995,614,994,991,538,524,553,508,568,492,583,1016,601,599,584,616,13,633],
  .add 1018 [47,39,55,26,37] [1007,998,924,1017,1001,618,634,649,650,651,431,986,844],
  .add 1019 [50,347,34,42,433,46,37] [882,846,844,827,862,808,880,790,26,772,753],
  .add 1020 [33,39,55,26,37] [882,883,187,98,337,365,998,8,1018,652,829,661,810,679,792,698,774,716,734,1019,22,330,717,755,736],
  .add 1021 [467,51,55] [879,880,881,434],
  .add 1022 [56,139,32,39,37] [882,883,650,536,884,552,634,551,568,584,600,615,993,885,618,616,602,601,633,908,16,49,926,538,522],
  .add 1023 [16,57,32,39] [883,903,885,488,35,382,884,620,505,604,521,588,537,572,908,556,602,539,1001,522,49],
  .add 1024 [57,32,39,37] [883,1023,214,1006,1001],
  .add 1025 [17,56,32,39] [883,904,978,993,884,503,615,519,600,534,584,936,568,598,552,614,535,39],
  .add 1026 [56,32,37,39] [883,903,1025,1022,885,488,504,519,520,534,49,289,936,651,598,648,614,631],
  .add 1027 [32,39,37] [1024,1026],
  .add 1028 [39,55,37,26] [1020,1027],
  .add 1029 [52,16,56,32,37] [882,903,885,488,650,884,504,633,519,616,534,600,936,584,598,599,568,614,16,552,631,456,536,535,648,521,651,999,157,473],
  .add 1030 [138,53,109,55,26,37] [882,883,521,504,8,1028,999,505,520,912,60,244,37,283,652,449,880,661,457,862,473,844,33,825,679,931,698,734,716],
  .add 1031 [16,56,32,55,26,37] [882,903,885,488,1029,650,884,1030,634,536,618,552,602,568,908,584,538,537,600,601,523,616,16,508,632,492,648,925,651],
  .add 1032 [414,227,53,17,56,38,18,55,26] [886,931,696,734,714,716,732,698,750,960,806,787,769,768,751,180,154,679,660],
  .add 1033 [139,53,17,56,32,38,18,55,26] [883,536,418,650,884,552,634,568,584,600,615,1032,825,1008,537,908,602,618,425,437,844,880,862],
  .add 1034 [213,228,53,17,56,38,18,55,26] [883,615,616,418,1032,425,437,825,844,880,862],
  .add 1035 [53,56,32,55,26,37] [882,883,904,1031,884,1027,8,978,418,1033,503,521,520,519,999,208,534,651,936,648,598,632,1034,600,599,584,16,568,456,552,473,535,286,1008,614,825,1032],
  .add 1036 [212,52,123,56,32,37] [882,600,519,884,584,534,568,936,552,598,599,536,535,16,521,520,456,999,473,286,171,614,651,631,648],
  .add 1037 [56,32,55,26,37] [882,883,886,904,650,1031,1035,1027,8,633,978,696,503,714,1036,732,615,616,750,631,648,651,41,446,427,880,862,844,825,931,734,716,698,960,806,787,769,768,751,363,154,679,660],
  .add 1038 [61,49,57,38,18,55,26] [883,886,427,885,986,696,41,844,714,825,732,931,750,734,716,698,959,806,787,769,768,751,363,154,679,660],
  .add 1039 [7,80,214,32,37] [882,883,1,912,42,449,999,458,521,119,536,601,552,584,568],
  .add 1040 [65,80,214,12,32,37] [882,457,458,884,473,119,999,601,521,584,536,568,552],
  .add 1041 [49,52,32,55,26,37] [882,883,904,885,884,1027,8,1037,219,978,1038,503,651,519,649,633,617,602,908,538,523,507,491,475,1039,1040,652,449,661,59,66,679,601,698,584,716,568,734,552,931,535,55,1008,825],
  .add 1042 [122] [903,904,504,503,488,978],
  .add 1043 [136] [1042,519],
  .add 1044 [150] [1043,534],
  .add 1045 [152,57,38,18,55,26] [882,883,1042,1043,536,535,521,520,314,281,318,999,880,912,862,652,844,661,825,931,734,716,698,679,33,59,473,449,457]
]

private def lrat_Z4xZ8_B_c2 : List LRATStep := [
  .add 1046 [29,15,414,57,38,361] [186,198,806,768,787],
  .add 1047 [34,414,38,345,55] [883,807,750,789,768,770,787,751,806,402],
  .add 1048 [46,432,261,55,26,37] [882,886,825,1028,931,734,8,716,696,698,714,715,680,732,22,272,662,1047,150,136,881,751,878,769,860,787,842,805,823],
  .add 1049 [49,47,32,55,26,37] [883,885,1041,418],
  .add 1050 [47,65,12,32,55,26,37] [883,1049,457,884,1037,620,473,318,604,999,588,521,572,537,556,908,539,602,522,618,37,635],
  .add 1051 [53,433,57,55] [436,431,844,880,862],
  .add 1052 [433,229,57,55] [1051,633,649,651,441,986,844],
  .add 1053 [52,215,32,55,26,37] [635,618,1041],
  .add 1054 [65,12,432,32,55,26,37] [882,886,457,1050,825,884,1027,1037,8,473,1048,590,696,999,652,574,714,521,558,732,1047,88,357,537,541,908,602,1053,106,291,490,524,507],
  .add 1055 [5,432,55,26,37] [882,883,59,1,826,8,1028,652,661,1048,679,73,18,698,808,716,789,734,770,752],
  .add 1056 [432,32,55,26,37] [882,883,826,1055,1027,8,449,1054,3,33,652,661,1048,679,165,20,698,808,716,789,734,770,752],
  .add 1057 [32,55,26,37] [882,884,1027,1037,1056,8,1051,1052,1045,1041,616,552,600,568,584],
  .add 1058 [164] [1044,549],
  .add 1059 [42,34,46,347,433,38,37] [882,829,1019,810,330,791,753,772],
  .add 1060 [34,46,55,26,37] [882,883,829,1057,998,8,1028,811,98,187,843,793,652,860,774,661,679,698,716,734,1059,40,755,736,717,272,36,878,881],
  .add 1061 [58,30,43,35,46,295,465,38,26] [883,880,878,862,881,896,54],
  .add 1062 [43,46,55,26,37] [882,883,40,1060,1057,998,8,1028,98,187,843,652,860,661,679,1061,698,272,717,896,736,862,755,1021,773,846,791,827,809],
  .add 1063 [30,46,55,26,37] [882,883,829,1062,1057,998,8,1028,810,98,187,791,652,773,661,755,679,736,698,717,22,272,844,880,862],
  .add 1064 [31,433,37] [882,26,330,880,844,862],
  .add 1065 [55,26,37] [882,883,1057,998,8,1028,98,187,1064,652,1063,661,340,367,679,812,698,793,716,774,734,755,753,736,772,717,791,22,810,846,828],
  .add 1066 [33,18,22,30,47,26,37] [883,98,187,340,367,1065,652,863,661,845,679,828,698,810,717,792,736,774,755],
  .add 1067 [57,139,32,63,51,47] [883,318,537,433,448,908,651,602,649,617,633],
  .add 1068 [125,32,63,51,47] [883,521,884,536,1067,552,650,568,634,584,619,600,604,615,588,991,572,522,556,538,539,908,55,602,618],
  .add 1069 [53,56,124,32,63,59,47,37] [882,883,903,1042,1044,418,37,428,650,884,550,488,520,634,505,536,618,552,926,568,119,987],
  .add 1070 [56,124,37,32,63,59,47] [883,1042,1069,1036,1029,615,41,631,651,648],
  .add 1071 [467,51,30,47,26,37] [882,883,903,1043,879,880,22,881,375,1066,884,1068,999,1070,51,318,433,448,505,535,651,488,552,649,219,568,633,473,584,617,456,601,119],
  .add 1072 [57,35,32,47,37] [882,883,51,318,165,73,353,449,590,457,574,473,558,999,541,521,525,537,509,908,602,1000,617,885,418,41,633,651,649],
  .add 1073 [18,32,51,30,47,26,37] [882,886,696,884,1027,22,1071,1065,715,861,734,843,753,826,771,809,789,791,808,773,772,20,18,755,1072,449,736,650,457,717,634,473,698,619,999,604,521,588,536,572,552,556,568,540,584,600,615,991,960,524,522,885,508,538,1000,908],
  .add 1074 [32,51,30,47,26,37] [882,883,887,1027,1073,22,1071,1065,356,375,713,861,881,732,843,751,826,770,809,789,791,807,808,772,824,138,753,841,734,859,715,878,697,91,680,652,662],
  .add 1075 [51,30,47,26,37] [882,883,22,1071,1074,1065,861,98,187,340,367,843,652,826,661,808,679,790,697,772,715,753,734],
  .add 1076 [33,30,47,26,37] [883,98,187,340,367,1075,1065,652,863,661,844,679,826,697,808,714,790,732,772,751,753,770,734,789,716,43,699,662,681],
  .add 1077 [23,397,50,54,37] [882,883,272,805,880,822,861,840,842,859,824,878,806,881,36],
  .add 1078 [34,38,50,30,26,37] [882,886,887,888,730,1065,749,863,768,844,787,826,1077,809,713,791,732,772,751,753,770,734,789,715,807,696,824,375,842,881,861,879],
  .add 1079 [30,47,37,26] [882,883,1075,1076,884,1027,1078,165,73,1072,449,650,457,634,473,619,999,604,521,588,536,572,552,556,568,540,584,600,615,991,524,522,508,538,539,908,55,1000],
  .add 1080 [5,7] [882,883,1],
  .add 1081 [7,13] [882,883,3],
  .add 1082 [55,19,37] [882,8],
  .add 1083 [51,23,45] [882,10],
  .add 1084 [25,57,33] [882,25],
  .add 1085 [63,27,37] [882,12],
  .add 1086 [31,59,45] [882,14],
  .add 1087 [5,35,39] [882,15],
  .add 1088 [9,45,37] [882,16],
  .add 1089 [13,35,39] [882,17],
  .add 1090 [43,5,47] [882,18],
  .add 1091 [43,13,47] [882,20],
  .add 1092 [51,23,37] [882,22],
  .add 1093 [55,45,19] [882,24],
  .add 1094 [31,59,37] [882,26],
  .add 1095 [45,63,27] [882,28],
  .add 1096 [15,13] [882,883,33],
  .add 1097 [35,19,51] [883,34],
  .add 1098 [57,21,39] [883,35],
  .add 1099 [63,43,23] [883,54],
  .add 1100 [25,53,47] [883,37],
  .add 1101 [59,35,27] [883,38],
  .add 1102 [49,29,39] [883,39],
  .add 1103 [17,61,47] [883,41],
  .add 1104 [11,39,47] [883,43],
  .add 1105 [15,41,37] [883,187,884],
  .add 1106 [7,45,33] [883,45],
  .add 1107 [11,39,47] [1104],
  .add 1108 [15,45,33] [883,47],
  .add 1109 [25,53,39] [883,49],
  .add 1110 [21,57,47] [883,51],
  .add 1111 [61,17,39] [883,53],
  .add 1112 [29,49,47] [883,55],
  .add 1113 [5,15] [882,883,59],
  .add 1114 [5,43,39] [882,70],
  .add 1115 [35,5,47] [882,73],
  .add 1116 [7,33,37] [883,98],
  .add 1117 [9,45,37] [1088],
  .add 1118 [35,13,47] [882,165],
  .add 1119 [13,43,39] [882,168],
  .add 1120 [15,33,37] [883,187],
  .add 1121 [53,17,39] [883,214],
  .add 1122 [63,45,19] [882,239],
  .add 1123 [61,41,21] [882,27],
  .add 1124 [59,23,37] [882,272],
  .add 1125 [25,57,33] [882,11]
]

private def lrat_Z4xZ8_B_c3 : List LRATStep := [
  .add 1126 [61,25,39] [883,289],
  .add 1127 [45,55,27] [882,303],
  .add 1128 [41,29,53] [882,13],
  .add 1129 [29,57,47] [883,318],
  .add 1130 [51,31,37] [882,330],
  .add 1131 [55,27,37] [882,371],
  .add 1132 [63,19,37] [882,375],
  .add 1133 [57,29,39] [883,382],
  .add 1134 [41,29,53] [1128],
  .add 1135 [61,41,21] [1123],
  .add 1136 [51,31,45] [882,410],
  .add 1137 [59,23,45] [882,414],
  .add 1138 [53,17,47] [883,418],
  .add 1139 [25,61,47] [883,422],
  .add 1140 [108,16] [903,488],
  .add 1141 [24,138] [1042,520],
  .add 1142 [28,152] [1043,535],
  .add 1143 [166,32] [1044,550],
  .add 1144 [180,36] [1058,565],
  .add 1145 [18,310] [886,696],
  .add 1146 [22,326] [887,713],
  .add 1147 [26,342] [888,730],
  .add 1148 [376,34] [891,766],
  .add 1149 [38,392] [892,783],
  .add 1150 [36,32,198] [1044,919],
  .add 1151 [196,32] [1044,936],
  .add 1152 [55,27,226] [1044,965],
  .add 1153 [212,52,56,32,37] [1042,1036],
  .add 1154 [48,139,56,32,47,37] [536,650,884,1143,995,552,634,614,568,618,991,584,602,601,600,908,1088,616,538,633,522,1138,926],
  .add 1155 [139,56,32,47,37] [1154,650,885,1112,1138,537,633,908,617,602],
  .add 1156 [56,32,37,47] [1155,1141,1100,991,1153,615],
  .add 1157 [138,32,47,37] [521,1141,884,1156,999,1100,1139,1110,1129,651,505,1142,649,1140,552,633,219,568,617,473,584,601,456,1088],
  .add 1158 [52,215,47] [635,617,618,633,885,649,1103,651],
  .add 1159 [32,47,37] [884,1156,1157,1110,1129,537,908,602,1158,1100,1138,885,1140,620,505,604,522,588,539,572,556],
  .add 1160 [26,47,37] [1065,1079,1159,1094,1130,367,1116,1120,880,652,861,661,842,679,968,697,788,714,770,732,752,750,734,768,716,787,699,1104,681,662],
  .add 1161 [394,261,34,14,47] [786,1148,768,785,750,1104,733,662,716,681,699],
  .add 1162 [31,47,37] [1094,1130,1159,1160,340,367,1116,1120,1085,1131,652,881,1161,878,804,859,822,840],
  .add 1163 [313,47,37] [716,1162,1159,1160,733,340,367,996,751,843,770,826,788,808,968,790,841,772,980,753,717,735],
  .add 1164 [47,37] [1162,1163,1159,1160,699,340,367,1116,1120,1131,996,681,652,843,662,661,826,1107,679,808,697,789,714,770,731,751,749,733,768,715,787,1077,1092],
  .add 1165 [53,40,32,7,15,43,294,27,328] [912,407,90,999,885,522,620,538,604,910,588,618,572,634,556,650,539,186],
  .add 1166 [16,52,139,15,43,37] [885,635,1120,618,1029,602,186,908,537],
  .add 1167 [22,397,344,328,37] [1146,715,805,1164,732,697,823,1085,1131,996,680,841,881,843,859,825,878,806,134,660,662,679,652,1105,1120,912,1165,999,521,536,1166,552,403,568,651,584,649,600,633,617,616,602,320,908,537],
  .add 1168 [397,344,328,37] [805,1167,1164,823,1092,841,1077,980,1065],
  .add 1169 [26,344,34,30,37] [1065,1147,1160,732,749,714,1146,768,1145,1092,1124,786,1132,803,881,821,878,840,859],
  .add 1170 [43,39,37] [365,1027],
  .add 1171 [410,377,37] [803,784,785,802,1170],
  .add 1172 [23,27,429,37] [1092,980,840],
  .add 1173 [344,328,34,30,37] [1168,1169,1148,1164,1171,821,1172,1146,715,731,697,749,768,787,1027,1116,1120,652,679,661],
  .add 1174 [414,381,37] [807,788,789,806,1170],
  .add 1175 [328,34,30,37] [1173,1164,751,770,1174,825,843,996,1065,863,861,844,879,1092,881,715,1132,1145],
  .add 1176 [34,30,37] [1175,1164,733,751,770,1174,825,843,996,1065,734,863,753,845,772,827,790,809,808,791,1170],
  .add 1177 [39,35,37] [1027,337],
  .add 1178 [33,294,37] [1116,1120,652,679,661],
  .add 1179 [17,52,7,32,63,51,35] [309,912,216,999,651,521,649,537,633,908,617,602],
  .add 1180 [52,7,32,63,51,35,37] [635,1179,912,885,1029,999,618,88,521,602,537,908],
  .add 1181 [7,32,63,51,35,37] [912,1180,999,439,433,291,650,522,634,538,618,908,602],
  .add 1182 [53,125,15,32,63,51,35] [439,433,359,650,522,634,538,618,908,602],
  .add 1183 [433,30,37] [843,1176,1164,1177,996,1065,863,861,845,844,879,827,1092,1097,881,896,1145,1178,715,1181,734,652,753,661,771,679,789,1096,1113,808,449,457,473,999,521,1182,1166,309,363,537,651,908,649,602,633,617],
  .add 1184 [329,30,37] [733,1176,1183,1164,1177,751,825,769,1174,787,771,805,753,823,734,841,1085,1131,1101,859,881,878],
  .add 1185 [22,446,30,37] [1146,1176,1184,1164,731,715,749,1145,767,1097,1171,840,821],
  .add 1186 [215,52,23,27] [617,635,633,618,649,296,651],
  .add 1187 [95,154,19,23,27] [489,999,538,902,522,537,259],
  .add 1188 [214,19,23,27,294,32,37] [602,908,1187,474,912,652,661,679,1096,1113,1040,449],
  .add 1189 [27,482,294,32,30,37] [1164,1131,1176,1101,878,859,1185,907,1172,821,1171,767,749,731,714,1145,1188,1186,618,264],
  .add 1190 [23,429,54,482,37] [1092,1124,840,878,859],
  .add 1191 [482,294,32,30,37] [879,1189,1027,1176,1184,1164,1065,1147,861,749,767,1171,821,1190,1146,715,732,1145,751,1097,769,842,787,823,805],
  .add 1192 [63,30,37] [1085,1132,1176,1184,1065,1145,1177,714,715,732,1092,1077,751,787,769],
  .add 1193 [295,30,37] [697,1184,1192,1164,714,715,716,881,731,698,749,1082,767,1190,1171,821],
  .add 1194 [30,37] [1192,1193,881,1178,1191],
  .add 1195 [53,27,410,23,294,32,37] [264,299,907,884,1143,1151,1027,1194,618,598,1149,602,614,802,908,960,538,1140,902,536,537,552,275,568,522,584,926,601,1117],
  .add 1196 [94,214,294,32,37] [474,912,652,661,679,1096,1113,1040,449],
  .add 1197 [27,410,37,23,294,32] [1195,1194,1186,602,1196,908,489,999,538,902,522,537,275],
  .add 1198 [214,19,294,32,37] [602,1196,1194,908,999,538,521,522,537,308],
  .add 1199 [52,215,19,23] [635,617,618,633,229,649,651],
  .add 1200 [19,23,294,32,37] [1198,1194,1199,266,228,618,650,634],
  .add 1201 [26,327,23,482,37] [1160,732,1065,750,1190,767,821,1171],
  .add 1202 [23,294,32,482,37] [1200,1164,1145,714,1201,1172,1197,821],
  .add 1203 [49,229,19,27,31] [323,231,633,651,649],
  .add 1204 [27,22,294,32,464,37] [1164,1194,1130,1131,859,840,821,1171,767,750,733,715,1145,1198,617,1203,618,634,635,650,228],
  .add 1205 [294,32,482,37] [1202,1191,1164,1094,1130,1146,878,1204,1065,732,859,750,840,767,821,1171]
]

private def lrat_Z4xZ8_B_c4 : List LRATStep := [
  .add 1206 [26,32,482,37] [1065,1205,1194,1094,1130,697,878,714,859,1201,840,715,984,734,752],
  .add 1207 [32,482,37] [1205,1206,1164,1194,1094,1130,697,1131,878,859,840,821,1171,767,750,733,716,715,698,293],
  .add 1208 [27,482,37] [1131,1207,1164,1194,1094,1130,1178,878,697,859,840,821,1171,767,750,733,716,715,698,293],
  .add 1209 [482,37] [1207,1208,1194,1094,1130,1064,1178,998,878,697,859,714,840,1201,984,715,752,734],
  .add 1210 [313,37] [716,1163,1194,1094,1130,1064,1209,880,825,881,1174,1085,771,1065,734,754,861,752,736,842,769,717,823,786,1099,804],
  .add 1211 [37] [1164,1194,1094,1130,1209,1210,880,881,1085,1132,1065,1145,698,861,714,1178,842,732,1027,823,750,805,767,787,785,769,804,752,1099,734,715],
  .add 1212 [180] [1211,1144],
  .add 1213 [194] [1212,581],
  .add 1214 [49,229,31,19] [323,231,633,651,649],
  .add 1215 [231,31,19] [634,635,650,228],
  .add 1216 [215,31,19] [617,1215,1214,618],
  .add 1217 [33,215,63,19] [1211,924,172,67,1122,449,923],
  .add 1218 [217] [619,620,634,635,649,650,651,429],
  .add 1219 [203] [1218,604],
  .add 1220 [189] [1219,589],
  .add 1221 [173] [1211,1220,573],
  .add 1222 [159] [1221,557],
  .add 1223 [94,294] [912,652,661,679,1096,1113,473,449,457],
  .add 1224 [63,215,19,153] [1211,1218,1122,1217,552,603,884,569,586],
  .add 1225 [49,432,29,15,379] [1112,1102,401,787,825,806],
  .add 1226 [32,15,379,215,19,361,125] [1211,1218,1219,884,521,588,536,571,552,1224,554,569,881,538,537,586,879,522,603,1093,861,843,1225,618,634,635,650,1100,1109,1046,825],
  .add 1227 [33,65,12,215,294] [1211,924,909,923],
  .add 1228 [53,432,25,7,379] [1100,1109,407,825,787,806],
  .add 1229 [32,379,215,19,361,294] [1211,1218,1219,884,1223,588,999,571,521,1226,554,536,679,538,537,552,1224,661,522,569,881,652,586,879,603,1093,861,843,1228,635,1001,1158,618,787,825,320,806],
  .add 1230 [5,294] [1080,1113,652,679,661],
  .add 1231 [155,214,294] [1211,553,602,569,908,585,909,601],
  .add 1232 [33,214,294] [1211,924,909,1231,1223,601,538,999,522,521,1125,536,537,650,551,567,583,584,599,1128,616,633],
  .add 1233 [214,294] [1211,602,1232,1223,884,999,586,521,569,536,552],
  .add 1234 [35,57,53,154,294] [538,1223,999,522,291,359,652,679,661],
  .add 1235 [245,53,32,347,294] [1211,1218,1219,649,650,884,752,1223,651,588,999,986,571,521,845,554,536,537,1234,552,1129,1133,770,569,827,789,586,809,807,603,791,825,772,844,753,1136],
  .add 1236 [53,32,347,294] [1211,1219,1235,884,752,1223,1233,634,588,999,617,618,571,521,632,885,554,537,1121,1138,538,522,208,651,648,1234,770,789,807,825,843,1008,861,879,880,881,444],
  .add 1237 [32,347,294] [1211,1218,884,1236,752,1223,1233,635,1001,1158,769,999,617,618,787,521,633,885,536,649,650,552,651,569,986,959,586,845,806,603,827,825,808,844,789,1136,771,753],
  .add 1238 [13,294] [1081,1096,652,679,661],
  .add 1239 [360,215,26] [750,1147,732,749,714,1216,1145],
  .add 1240 [53,15,361,328,294] [1211,1218,1219,1096,1113,1223,1233,449,999,1227,521,884,536,588,552,571,569,554,586,538,603,522,1100,1109,287,359,768,1226,787,1145,806,715,825,1083,1137,844,880,862],
  .add 1241 [15,361,328,294] [1211,1218,1219,1096,1113,1240,1223,1233,449,635,999,617,1227,618,521,633,884,885,536,649,650,588,552,651,571,569,986,363,554,586,768,537,603,1226,1225,1145,844,715,1083],
  .add 1242 [379,361,328,294] [1211,1218,1219,1241,1223,1230,1233,1238,679,999,449,661,521,1227,652,536,884,1229,552,588,1145,569,571,715,586,554,603,538,537,1083,1137,522,880,862,844,1228,635,1001,1158,618,787,825,320,806],
  .add 1243 [294,26] [1211,1219,1223,1230,1233,1238,999,449,617,1239,521,1227,632,884,1237,588,734,571,1241,1242,554,679,768,538,537,661,522,652,102,88,651,648],
  .add 1244 [362,215,26] [752,1243,734,697,716,714,698,732,1216,751],
  .add 1245 [19,23,215] [1199,226,266,650,618,634],
  .add 1246 [328,215,295] [716,697,698,715,1245],
  .add 1247 [29,245,365,22,30,26] [649,650,1243,651,1129,1133,986,845,896,827,772,809,791],
  .add 1248 [25,450,53,365,22,30,26] [1100,1109,845,1243,827,896,809,772,791],
  .add 1249 [433,466,57,53] [843,1051,861],
  .add 1250 [383,432,48,215] [1211,790,826,807,809,808,825,791,1090,1091,1002,449,398,923],
  .add 1251 [47,35,126,57,53] [1138,1110,1118,1115,507,449,490,457,473],
  .add 1252 [245,53,19,215,26] [1211,1222,649,650,1216,1245,1243,651,1246,986,445,734,753,771,1247,1248,788,1142,541,1224,524,881,879,1249,1250,772,1251,825,896,806,1111,1087,1089,1023,449,398,923],
  .add 1253 [467,49,53] [879,880,881,428],
  .add 1254 [53,19,215,26] [1216,1245,1252,1243,634,1246,618,734,885,1253,753,1121,1138,862,896,845,772,827,791,809],
  .add 1255 [19,215,26] [1216,1245,1254,617,1243,1001,1158,633,1246,649,650,734,651,753,986,845,896,827,772,809,791],
  .add 1256 [433,54,450,61,49] [843,844,861,435,879,881],
  .add 1257 [52,215,26] [635,1001,1158,617,1255,1243,1244,618,633,698,1246,769,649,650,734,787,651,805,986,1038,823,1256,841,825,859,807,806,789,771,754,753,736,717,1099,881,879,878,861,324,842],
  .add 1258 [46,482,448,54,38,432,215,26] [825,1255,1243,1244,807,698,1246,769,789,734,787,771,805,754,753,823,736,841,842,717,859,262,878],
  .add 1259 [47,57,38,416,53,363] [1211,1218,1221,1222,1100,1110,1129,1138,541,1140,524,505,1251,522,770,539,789,555,556,808,571,342,587,603],
  .add 1260 [57,448,54,38,432,215,26] [826,1257,1244,1259,769,1258,787,881,805,433,823,842],
  .add 1261 [54,38,466,432,215,26] [861,617,1244,1260,632,769,650,648,787,634,651,805,618,885,1103,1258,823,881,842,435],
  .add 1262 [38,466,432,215,26] [1261,826,1257,1243,1244,1246,734,931,825,1259,1138,650,885,634,618],
  .add 1263 [466,432,215,26] [1211,1218,1219,1262,1255,1257,1243,1244,1109,698,1121,1246,885,1140,734,1250,618,634,650,1098,1133,1023,505,522,539,555,571,587,588,603,377,772,770,754,753,788,736,1136,940,718,717,824,825,700,842,894,861],
  .add 1264 [467,53,215] [879,880,1253,881,618,444,634,650],
  .add 1265 [215,26] [1257,1264,862,1263,843,844,1249,861,425,650,618,634],
  .add 1266 [185,39,48,56,53,200] [1211,585,1109,1121,587,586,600,1140,571,616,555,632,922,648,651],
  .add 1267 [39,48,56,53,214] [1211,1109,1121,602,1141,1266,536,569,551,553,552,538,537,522,1134,321,926],
  .add 1268 [40,24,55,53,433,214] [1211,1141,602,536,586,551,569,553,552,538,537,522,321,1008,926],
  .add 1269 [24,38,55,450,53,433,26] [1211,1141,845,844,1243,1265,828,1268,811,1128,793,537,553,569,585,601,1093,1136,1083,698,717,736,755,774,408,896],
  .add 1270 [45,366,51,55,26] [1093,1136,1083,755,1243,698,717,736],
  .add 1271 [466,56,53,433,26] [1211,862,843,1265,845,844,861,425,1267,1269,1100,281,283,827,1142,809,551,791,567,773,583,1270,601,599,585,616,569,632,553,648,537,651,521,279,505,1140],
  .add 1272 [25,44,154,63,48,59,56,53] [1211,278,537,280,1142,521,551,505,567,1140,583,208,599,651,616,648,632],
  .add 1273 [24,154,55,53,433,214] [1141,1268,537,1128],
  .add 1274 [154,55,56,53,433,26] [1243,1265,1271,1273,879,880,1253,1021,1100,1109,881,846,1272,827,1093,1086,1137,809,698,717,791,736,773,755],
  .add 1275 [55,56,53,433,26] [1211,1274,1243,1265,1271,553,602,880,1253,1021,569,1267,846,585,586,828,601,811,1093,1086,1137,793,698,717,736,755,773,774,791,408,809,827],
  .add 1276 [45,450,38,63,59,53,26] [1211,1122,1086,1137,845,1243,1265,698,717,828,602,735,736,811,753,755,793,1248,774,1141,896,536,355,408,552,586,569],
  .add 1277 [56,53,433,26] [1211,1271,1275,1265,879,880,1253,863,881,1267,1276,601,585,569,553,1272,1141,536,537,551,1134,567,584],
  .add 1278 [57,53,433] [1249,879,880,881,444],
  .add 1279 [53,433,26] [1277,1278],
  .add 1280 [44,228,57,214] [1211,601,1150,924,1125,616,1141,599,536,583,551,567],
  .add 1281 [435,467] [845,846,863,1021],
  .add 1282 [416,139,383,45,57,200] [809,790,791,808,1133,398,537,908],
  .add 1283 [155,228,200] [1211,553,908,569,924,585,616,600],
  .add 1284 [139,154,434,383,45,57,200] [1282,537,827,1129],
  .add 1285 [467,59,57,52,26] [1211,879,1281,1243,1265,881,602,443,651,649,633,1283,1280,1086,1137,1122,698,717,736,755,773,1284,1141,278,1084,1142,884,552,586,569]
]

private def lrat_Z4xZ8_B_c5 : List LRATStep := [
  .add 1286 [466,57,433,26] [1211,862,843,1265,845,844,861,602,1052,1283,1280,1270,773,1284,1141,1084,281,884,1142,586,552,569],
  .add 1287 [57,433,26] [1286,1279,880,1285],
  .add 1288 [32,153,200] [1211,884,552,586,569],
  .add 1289 [138,467,433,26] [1211,521,1141,879,880,1281,1279,1287,1243,1265,881,650,602,280,278,633,505,1142,1140,551,995,1288,567,924,583,616,614,599,991,993,1086,1137,1122,827,698,809,717,791,736,773,755],
  .add 1290 [467,433,26] [1211,879,880,1289,1279,1287,1265,881,536,650,602,551,995,1288,633,567,924,1283,616,614,538,537,600,631,212,278,584,648,1140,522,651,505,1123],
  .add 1291 [29,51,55,140,56,52] [1211,209,281,650,885,1140,1141,522,633,616,505,536,600,551,995,567,614,584,631,1135,648,651],
  .add 1292 [433,26] [1211,843,1279,1287,1290,1265,650,862,861,602,633,845,844,1283,538,1291,1142,537,551,995,1288,521,1141,567,924,283,583,616,614,505,599,991,1140,1270,827,993,773,809,791],
  .add 1293 [55,38,45,414,26] [1093,931,1243,698,734,716],
  .add 1294 [313,448,38,45,46,26] [716,843,825,734,807,752,789,769,771,787,753,805,1136,823,842],
  .add 1295 [38,45,46,466,26] [1243,1292,697,825,714,807,1293,732,789,861,750,771,1294,767,698,785,1122,803,881,821,913,715,734,753,1086,1136,878,840,859],
  .add 1296 [39,25,56,227] [1126,1109,631,651,648],
  .add 1297 [138,466,56,153,26] [1211,521,1141,650,551,995,1265,567,602,583,1288,924,614,991,1296,1295,987,599,505,616,1140,632,633,648,279,651],
  .add 1298 [466,56,28,26] [1211,650,1142,1265,1297,602,537,587,1288,553,1283,571,924,569,632,633,555,585,586,1266,648,601,651,1295,1100,1138,922,1140],
  .add 1299 [45,467,33,26] [879,880,909,1292,881,1086,1137,826,1122,809,698,792,717,736,755,773,774,791,339],
  .add 1300 [56,28,26] [1211,650,1298,1142,1265,879,880,551,602,881,567,1288,583,924,1299,601,599,585,616,569,633,553,537,1272,1141],
  .add 1301 [59,28,26] [1211,1142,1300,1243,1265,1292,697,602,826,1288,1084,1141,537,553,569,585,601,1299,1086,1137,1282,715,734,753,772,339,355,1295],
  .add 1302 [47,229,57,33,140] [1011,1140,1138,1103,633,651,649],
  .add 1303 [28,26] [1211,1142,1300,1265,1301,602,880,587,1288,571,1084,555,1141,539,537,522,553,1283,569,1302,585,601,1295,1098,505,1140,1111,1121,651,633,649],
  .add 1304 [46,34,42,466,45,26] [1243,1292,697,825,714,806,732,788,750,770,768,752,751,786,734,1136,804,716,823,698,842,1093,861],
  .add 1305 [39,33,45,26] [339,398,1108,1106,1299,1292,1304,652,826,1107,1161,808,662,804,790,681,822,772,699,754,736,718,717,700,1122,1093,881,913],
  .add 1306 [33,45,26] [909,1305,1299,1292,697,1295,826,714,355,342,808,732,789,750,770,768,752,751,787,734,1136,806,716,824,698,842,1093,861],
  .add 1307 [47,25,227,29] [1129,991],
  .add 1308 [467,25,29] [879,880,278,881],
  .add 1309 [45,26] [1211,1306,1265,1303,1150,602,600,1288,615,536,1141,1308,1307,1295,1133,1296],
  .add 1310 [8,94,38,46,26] [1211,456,474,1223,1265,1292,1309,473,458,825,601,449,1150,899,931,344,734,698,716],
  .add 1311 [313,5,25,46,26] [1211,1213,716,1265,1292,1303,1309,734,825,1308,597,601,752,807,1150,769,924,1125,614,1296,931,789,787,861,771,805,753,823,81,842],
  .add 1312 [124,25,46,26] [1211,1212,1213,999,1243,1265,1292,1303,1309,697,825,1308,597,601,714,807,862,1150,732,924,1125,614,650,1296,789,1310,112,633,631,616,648,599,651,582,1123,505,1140,901,473,457,449,1311,698,308,203,751,896,770],
  .add 1313 [25,46,26] [1211,1312,1265,1303,1309,521,601,536,1150,551,924,1125,567,650,583,584,599,1128,616,633],
  .add 1314 [19,46,26] [1211,1255,1313,1243,1292,1303,1309,1141,697,825,601,536,714,807,1150,551,732,924,567,583,584,599,1128,616,633,649,650,651,1133,326,986,263,789,751,896,770],
  .add 1315 [46,26] [1211,1313,1314,1243,1265,1292,1303,1309,1141,698,825,601,536,716,807,585,1150,551,734,569,924,567,752,553,583,584,769,538,599,1128,522,616,999,633,650,1133,789,931,787,771,899,805,806,754,473,823,736,457,841,717,449,859,1099,77,878,881],
  .add 1316 [26] [1211,1213,1265,1303,1309,1315,597,601,1129,1112,650,614,1307,1141,536,551,567,583,584,599,1128,616,633],
  .add 1317 [155,200,244,29] [1211,553,1283,569,633,586,1134],
  .add 1318 [23,395,29,47] [1211,1316,907,292,258,1129,1112,618,1140,1141,650,602,536,1317,551,1288,538,567,522,505,985,987,822,342,804],
  .add 1319 [17,38,29,47] [1211,1213,1316,1138,1103,206,292,1129,1112,1158,651,650,1233,648,633,697,631,616,715,614,1152,600,733,995,597,1150,751,536,355,342,1141,770,1308,789,861,808,843,826],
  .add 1320 [25,38,29,47] [1211,1213,1316,1307,1308,1100,275,258,1112,615,614,1152,861,1158,600,597,843,1233,1150,355,342,826,697,808,715,789,733,770,751],
  .add 1321 [38,29,47] [1211,1316,1319,1320,1129,1112,1140,1141,650,536,634,551,618,567,602,1233,583,1317,1288,697,538,523,522,508,999,505,492,912,981,987,652,881,1108,355,342,1127,1161,1318,804,715,822,733,988,770,914,751,878,1136,859,840],
  .add 1322 [24,39,140,48,56] [1211,1141,522,650,536,634,551,995,618,567,614,1267,993,633,631,1140,616,648,505,600,651,584,1123],
  .add 1323 [29,47] [1211,1213,1316,1321,1129,1112,1107,650,634,618,602,1267,1317,633,538,616,1322,600,1307,1308,275,258,1150,614,1152,861,597,843,1108,1106,339,398,826,652,808,662,790,681,772,699,753,717,735],
  .add 1324 [25,39,47] [1100,1323,1158,1142,602,995,1288,924,1125,614,991],
  .add 1325 [56,213,39] [650,615,634,993,885,616,618,633,1267],
  .add 1326 [200,229,57,47] [1211,587,1323,571,1142,555,1288,539,1302],
  .add 1327 [48,39,47] [1211,1218,1316,1107,1324,1323,1141,537,553,569,585,600,1325,616,1326,602,603,618,1001,1002,1108,1106,339,907,297,1278,652,1250,662,772,681,753,699,735,717],
  .add 1328 [39,47] [1324,1327,1323,1141,924,537,908,1002,602],
  .add 1329 [49,47] [885,924,1112,1138,1142,1158,1288,602],
  .add 1330 [215,47] [1222,1316,1158,1323,1328,1329,1100,1138,541,618,524,634,650,1110,297,1278,507,826,490,1259,1223,751,1246,733],
  .add 1331 [53,47] [1211,1100,1138,1323,1330,1141,1140,602,537,587,1283,553,571,632,1326,569,555,648,586,651,922],
  .add 1332 [56,47] [650,1323,1329,1330,1331,1142,602,633,995,1283,614,537,991,1141],
  .add 1333 [47] [1323,1330,1332,1142,602,1326,1288,1283,1125,537,1141],
  .add 1334 [28,214,57,24,52] [1211,1316,1333,602,1233,1141,587,697,537,571,553,1283,555,569,633,539,585,586,649,522,601,651,261,1135,715,505,733,1140,915,1111],
  .add 1335 [155,29,214,57] [1211,1316,1333,553,602,1233,1133,569,1317,697,585,649,601,651,915,261,733,715],
  .add 1336 [61,124,29,214,33,57,183] [1316,1333,261,328,999,1233,1133,697,715,733,915,751,601,769,584,787,1135,805,505,823,1140,841,900,449,457,473,176,301,859,881,878,879,1101,861,770,843,789,825,807],
  .add 1337 [33,57,24,52] [1211,1316,1333,924,1141,635,536,618,551,1233,1334,567,697,1335,1133,714,538,731,522,1336,651,649,633,1280,1095,1127,915,881,733,716,715,698,913,222,821,749,803,767,785],
  .add 1338 [32,24,52] [1211,1218,1219,1316,1333,884,1141,588,536,571,1288,554,602,603,538,1001,915,522,733,999,1246,1223],
  .add 1339 [24,52] [1211,1316,1333,1141,1338,635,536,924,1337,551,995,618,614,650,567,602,1233,631,633,583,697,648,1283,616,651,538,537,600,599,522,1322,584,915,1135,733,505,715,1140,292],
  .add 1340 [328,38,228,25] [1211,1316,1333,716,617,602,1233,697,698,714,715,731,258,222,1142,749,551,1288,767,567,924,785,583,616,803,599,821,1095,1127,913,881],
  .add 1341 [38,56,52] [1211,1212,1213,1316,1333,650,1339,633,617,1340,1233,733,697,915,597,601,1150,924,614,616,631,599,648,583,582,651,567,1135,551,536,1142,521,1308,275,999,505,751,1140,769,900,787,449,805,457,823,473,841,176,301,859,861,881,878,843,1101,825,770,807,789],
  .add 1342 [56,52] [1211,1213,1316,1333,1341,1339,1001,1325,1296,1233,600,1152,697,1150,924,614,995,597,1142,339,1308,275,258,861,715,843,733,825,751,940,770,788],
  .add 1343 [39,52] [1001,1339,1342,602,1084,1133,1288,1142],
  .add 1344 [201,52] [1218,1316,1333,602,603,1339,1342,1343,617,1186,915,633,1146,733,649,731,1246,651,328,749,1241,1242,679,768,661,102,652],
  .add 1345 [54,58,52] [1316,1333,880,1339,1342,1343,1344,861,1084,1288,843,536,1142,825,521,275,258,807,999,789,1223,771,697,753,715,735,733,717,751,698,769,770,787,1097,805,842,823],
  .add 1346 [58,52] [1211,1316,1333,880,1345,1339,1342,1343,1344,862,1127,921,1084,1288,844,1150,536,1142,825,601,521,275,258,931,999,735,1223,717,1246,698,733,295,751,881,769,878,787,860,805,842,823],
  .add 1347 [52] [1316,1333,1339,1342,1343,1344,1346,1084,1288,1101,536,1142,521,1308,275,258,314,999,861,1223,843,697,825,715,807,733,789,751,770],
  .add 1348 [328,379,361,22] [715,1242,697],
  .add 1349 [57,34] [1222,1316,1333,1347,299,297,1278,1146,825,731,807,749,768,1348,733,751,770,788,789,806,1109,1121,1098,1133,1114,1119,541,449,524,457,507,473,490],
  .add 1350 [39,56] [1347,1121,650,885,634,1267,618],
  .add 1351 [16,449,44,56] [1211,1213,1316,1347,885,597,650,614,634,618,601,585,1150,569,553,538,917,523,861,879,880,881,1272,348,301,1141,449,537,989],
  .add 1352 [139,198] [1211,1347,536,585,551,569,567,553,584,537,1134],
  .add 1353 [196] [1211,1212,1347,583,582,567,1134,551,1142],
  .add 1354 [198,17,213,56] [1211,1347,1150,1352,924,1141,616,279,632,651,648],
  .add 1355 [433,44,56] [1316,1347,1353,843,599,1351,1354,601,1264,862,861,844,921],
  .add 1356 [345,34] [1316,1333,1347,1353,1349,650,1350,634,915,599,1355,825,807,789,770,751,325,618,601,1352,1354,521,1141,1140,276,505],
  .add 1357 [22,34] [1146,1356,731,733,715,697,1145,1230,1233,1238,449,1216,1227,749,1229,768],
  .add 1358 [44,34] [1316,1347,1353,599,1349,1357,907,264,618,601,1352,1354,902,1140],
  .add 1359 [34] [1316,1333,1148,1349,1357,1358,1350,1095,1127,785,881,803,913,821],
  .add 1360 [59] [1316,1359,1101],
  .add 1361 [467] [1360,880],
  .add 1362 [45,38,23,295] [1316,1333,1095,1127,915,697,881,733,714,913,716,731,821,698,803,293,785,749,767],
  .add 1363 [23,214] [1316,1347,1353,299,264,1233,1267,1362,599,601,1352,1354,902,1140],
  .add 1364 [44,214] [1211,1316,1333,1347,1353,1360,599,601,1233,1363,585,1150,1352,697,569,521,1141,715,553,506,1109,1084,733,491,1354,1140,917,505,981,276,881,751,878,769,859,787,841,805,823],
  .add 1365 [45,345] [1316,1333,1347,1359,915,1121,1350,339,1023]
]

private def lrat_Z4xZ8_B_c6 : List LRATStep := [
  .add 1366 [214] [1233,1363,1364,697,1365,715,733],
  .add 1367 [228] [1366,617],
  .add 1368 [242] [1367,632],
  .add 1369 [45] [1211,1219,1347,1359,1366,1365,733,1246,1223,909,999,884,588,571,554,538,522,359,291,679,652,661],
  .add 1370 [201] [1218,1369,603],
  .add 1371 [56] [1347,1366,1368,1370,650,648,634,651,618,885,924,279,1288,1141,536],
  .add 1372 [31] [1316,1347,1371,297],
  .add 1373 [23] [1316,1347,1371,299],
  .add 1374 [433] [1347,1371,1278],
  .add 1375 [415] [1333,1374,825],
  .add 1376 [399] [1375,807],
  .add 1377 [295,38] [1316,1333,1359,1360,1361,1366,1372,1373,1376,1246,789,733,771,751,753,769,735,787,717,805,698,823,1097,842,860,861,878,230,881],
  .add 1378 [294] [1347,1359,1366,1370,1371,1230,1238,1234,449,908,1227],
  .add 1379 [38] [1378,1377],
  .add 1380 [17] [1347,1379,1121],
  .add 1381 [13] [1359,1379,1089],
  .add 1382 [5] [1359,1379,1087],
  .add 1383 [49] [1380,885],
  .add 1384 [32] [1371,1379,1380,1023],
  .add 1385 [64] [1382,449],
  .add 1386 [] [1211,1366,1369,1381,1383,1384,1385,923]
]

private def lrat_Z4xZ8_B : List LRATStep := lrat_Z4xZ8_B_c0 ++ lrat_Z4xZ8_B_c1 ++ lrat_Z4xZ8_B_c2 ++ lrat_Z4xZ8_B_c3 ++ lrat_Z4xZ8_B_c4 ++ lrat_Z4xZ8_B_c5 ++ lrat_Z4xZ8_B_c6

-- Z32 Case A (|E| ≥ 8, |O| ≥ 6): 1242 steps, 23080 hints
private def lrat_Z32_A_c0 : List LRATStep := [
  .add 997 [328] [996,742,743,721,722,34,711],
  .add 998 [348] [997,764],
  .add 999 [368] [998,785],
  .add 1000 [53,82,51,31] [996,359,462,491,481],
  .add 1001 [41,217,36,286,15] [996,48,200,707,652,689,671],
  .add 1002 [17,251,31,286] [996,37,359,688,707],
  .add 1003 [189,37,21,238] [621,657,638,640,656,622,169],
  .add 1004 [41,219,21,53,270] [995,422,25,690,654,672],
  .add 1005 [9,219,37,270] [995,127,17,654,690,672],
  .add 1006 [168,48,99,45,40,21] [583,526,565,544,546,563,527,582,261],
  .add 1007 [47,50,351,416,13,17,53] [995,28,834,224,811,788],
  .add 1008 [50,34,14,566,6,13,17,22,53,21,37] [995,996,997,765,992,359,230,787,971,809,949,831,926,853,903,876,880,899,857,922,1007,945,970,968,947,991,924,274,9,901,711,723,878,745,855,767,833,789,811],
  .add 1009 [34,14,566,6,13,17,22,53,21,37] [996,997,765,1008,359,230,787,225,267,808,991,968,945,922,899,876,853,831,830,810,56,788],
  .add 1010 [23,51,270,235] [995,996,11,24,690,671],
  .add 1011 [55,51,17,238,203] [996,225,43,637,656],
  .add 1012 [15,51,254,219] [995,208,343,673,654],
  .add 1013 [412,50] [996,998,999,831,807,809,830,787,786,766,49,745,721,723,744,711,435],
  .add 1014 [268,203] [689,636,672,653,655,654,670,671,637,688,259],
  .add 1015 [412,351] [996,831,1013,787,810,808,788,830,56],
  .add 1016 [7,186,40,56,81,37,61] [995,996,1,101,507,601,525,582,544,564,563,546,300,527,508],
  .add 1017 [412] [996,997,1013,1015,766,765,745,387,721,723,744,711,42],
  .add 1018 [150,133,32,81,61,40,37] [564,563,546,300,527,508],
  .add 1019 [51,22,17,435,38,30,21,544,37] [995,208,267,876,968,899,945,922],
  .add 1020 [47,330,29,5,49] [995,22,250,745,711,723],
  .add 1021 [350,17,29,5,6,21,49,61,37] [995,996,997,998,1017,766,765,215,43,87,853,270,412,1020,994,991,968,1019,945,922,899,877,876,855,7,210,786,832,809],
  .add 1022 [456,393,5,49] [995,996,1017,877,1,855,853,832,876,210],
  .add 1023 [395,458,5,49] [995,996,833,879,1,855,857,878,834,210],
  .add 1024 [50,478,21,351,5,49] [995,900,787,1023,809,811,1022,788,899,263],
  .add 1025 [21,37,351,5,522,49] [995,996,1017,270,412,1,945,853,922,1024,24,208,899,876],
  .add 1026 [255,21,5] [691,692,708,77,710],
  .add 1027 [49,26,45,456,5] [995,996,1017,1022,1,810,853,789,876,768,246,154,746,723,711],
  .add 1028 [21,456,51,5,170,185] [995,996,1017,1026,1,585,617,853,634,876,33,208,1012,343,79,481,636,652,490,618,671,275,689,710,708,707,1001,690,311,13,508,1027,527,567,546,548,565,529,584,510,231,491],
  .add 1029 [255,5] [691,692,708,709,710,84],
  .add 1030 [221,100,414,50,15,65,5] [995,997,998,655,833,811,1029,673,674,656,7,786,788,809,765,832,64,198,510,491],
  .add 1031 [42,414,26,50] [996,998,786,833,811,809,788,832,766,744,721,722,255,711],
  .add 1032 [28,203,53,5] [636,1029,654,674,673,656,80,637],
  .add 1033 [350,152,21,53,40,15,5] [995,996,997,766,765,33,13,744,64,481,721,203,190,565,491,546,510,528],
  .add 1034 [25,99,61,152,53,40,29,5] [307,369,565,527,546],
  .add 1035 [463,524,15] [904,948,925,927,926,947,905,193],
  .add 1036 [34,354,504,61,33,18,58,49,26,53,42,50,6] [995,996,997,765,769,59,57,788,746,994,991,811,723,834,711,857,351,156,160,879,901,968,924,946],
  .add 1037 [61,33,49,53,29,15,5] [995,996,59,79,372,210,203,57,13,1,994,721,991,744,969,766,948,1035,788,883,811,861,1023,838,815,792,1036,73,16,382,947,901,924],
  .add 1038 [252,203,53,5] [672,636,655,653,637,671,271],
  .add 1039 [101,152,61,53,29,15,5] [995,528,566,25,546,548,565,529,1037],
  .add 1040 [83,100,152,61,53,40,29,5] [509,510,1034],
  .add 1041 [49,480,61,53,29,15,5] [995,996,210,203,902,13,343,7,1,721,881,744,859,766,836,788,813,811,790,1023,767,901,382],
  .add 1042 [22,33,544,38,30,61,26,42,50,29,6] [995,969,947,1031,924,855,901,877,879,899,857,922,835,945,813,968,790,22,250,768,711,746,723],
  .add 1043 [53,29,15,5,170,185] [995,996,25,440,70,13,343,7,87,1,1029,618,994,1038,690,708,710,29,212,584,481,1039,490,1040,491,43,359,230,226,991,508,969,947,924,902,1041,881,565,859,546,837,527,815,1042,792,215,62,769,711,746,722,723,744,190,767,637,790,655,813,673,836,198],
  .add 1044 [20,25,187,254] [995,619,674,637,657,655,639,673,620,6],
  .add 1045 [203,286,28,5] [1014,707,1032],
  .add 1046 [119,152,13,5] [547,566,565,548,75],
  .add 1047 [168,37,101,13,5] [583,528,1046,529,177,371,546,582,564],
  .add 1048 [522,309,21,37,30,49,5,22,33] [995,996,1017,1025,412,1,766,945,853,744,922,192,899,876],
  .add 1049 [544,523,309,45,38,30,49,5,22] [969,968,947,447,436,426,924,744,901,766,1023,788,811],
  .add 1050 [375,45,21,30,49,5,22,33] [995,996,812,412,87,1,1023,994,901,992,924,971,947,949,970,926,436,368,903,813,881,836,859],
  .add 1051 [268,47,235,21,30,49,5,22,33] [995,996,689,447,66,670,412,87,671,721,688,994,1048,1049,744,1050,426,991,790,26,767],
  .add 1052 [47,235,286,21,30,49,5,22,33] [995,996,447,66,1051,708,412,87,721,707,994,744,271,445,766,671,1024,690,922,1050,426,945,790,1049,767,991,26],
  .add 1053 [456,45,21,49,5,33] [995,996,1017,1027,1,192,853,876],
  .add 1054 [53,46,235,270,21,30,49,5,22,33] [995,996,271,412,87,671,994,690,992,1053,970,899,947,922,924,945,901,968,1023,991,26,453,162,374,811,711,789,723,767,745],
  .add 1055 [21,49,5,151,33,13] [995,996,412,270,87,35,63,275,180,994,710,582,708,600,617,634,652,670,1052,1054,707,689,688,671,1053,1050,899,922,945,968,991,26,162,374,392,711,790,723,767,745],
  .add 1056 [38,311,42,34,30,45,49,5] [995,996,745,11,87,1,767,994,790,992,812,971,1023,949,901,926,924,903,947,881,970,859,447,436,837,746,815,769,792],
  .add 1057 [55,37,29,13,33,45,49,5] [995,996,26,162,392,9,51,45,35,101,711,994,723,992,1056,971,315,363,83,950,746,928,769,905,792,883,815,861,838],
  .add 1058 [39,34,460,29,13,33,45,49,6] [995,315,239,363,334,881,721,859,744,836,767,813,789,790,811,7,834,880,857],
  .add 1059 [38,501,544,30,29,45,49,5] [995,996,945,11,1049,968,721,250],
  .add 1060 [39,460,29,13,33,45,49,5] [995,996,16,1,1058],
  .add 1061 [20,185,33,252,45,49,5] [995,996,998,1017,617,672,11,87,1,635,655,994,853,653,654,637,671,618,1057,51,991,969,948,926,903,1060,1059,922,899,1022,876,343,7,809,786],
  .add 1062 [33,252,45,49,5,151] [82,582,600,1061,1055,77,264,618,710,1045],
  .add 1063 [218,32,12,45,49,136,5,151] [995,636,21,618,600,582,231,27,138,548,481,529,491,510],
  .add 1064 [28,32,12,45,49,136,5,151] [995,1063,1029,21,654,674,673,656,17,391,481,548,529,510,491,231,582,600,618,1045,637,710,77],
  .add 1065 [456,221,100,65,219,5] [995,996,1017,877,1,1029,855,853,674,876,656,343,1030],
  .add 1066 [15,332,18,39,45,49] [996,36,154,746,711,723],
  .add 1067 [50,58,18,34,39,30,544,45,49,6] [995,996,997,765,969,11,787,948,809,926,832,903,855,881,859,836,813,791,769,1066,878,880,901,857,924,834,946,811,968,788,426],
  .add 1068 [20,203,219,32,12,45,49,5] [995,996,997,1014,637,11,87,1,1029,21,655,994,674,673,657,656,17,391,639,440,397,481,620,707,602,710,584,57,566,991,548,529,1065,510,899,491,37,922,1059,239,16,83,721,765,1067,208,436,968,946,924,901,878,855,832,810,789,788,767,430,744],
  .add 1069 [203,219,5,32,12,45,49] [1068,77,264,710,1045],
  .add 1070 [219,32,12,28,45,49,5] [995,1069,654,1029,21,618,673,600,17,391,583,481,566,490,1064,508,564,527,546],
  .add 1071 [65,134,218,32,12,45,5] [995,490,547,21,508,529,527,510,545,546,491,562,422,231,635,580,616,598],
  .add 1072 [41,199,286,36,28,45,49] [995,422,633,416,652,707,671,689],
  .add 1073 [32,12,28,45,49,5] [995,1070,21,636,506,618,525,600,543,583,560,566,1064,564,1071,481,17,140,138,710,578,596,614,1072,544,546,562,527,580,508,598,489,616,130,634,707,652,689,671],
  .add 1074 [216,165,9,12,28,45,49] [634,596,616,614,597,633,1073,120],
  .add 1075 [286,269,24,56,9,40,12,28,45] [995,708,707,17,691,130,673,489,654,508,636,526,618,544,600,562,582,580,563,598,599,616,1073,635,120],
  .add 1076 [9,40,12,28,45,49] [995,17,138,12,675,506,656,524,542,560,578,1074,652,671,689,1075,710,140,273,597,637,616,618,635,599,654,580,673,562,691,544,709,526,130,508,489]
]

private def lrat_Z32_A_c1 : List LRATStep := [
  .add 1077 [36,40,237,20,56,81,12,28] [675,673,507,656,691,1029,637,708,709,618,710,599,580,562,544,526,525,508,369],
  .add 1078 [61,37,40,20,56,65,12,28,45,49] [995,393,300,490,709,508,691,526,674,544,656,562,637,580,618,600,599,582,1073,564,8,546,491,528,510],
  .add 1079 [24,116,65,49] [995,528,490,510,508,491,527,373],
  .add 1080 [40,237,20,56,65,12,28,45,49] [995,672,490,689,1077,1078,710,708,707,691,674,656,637,618,600,582,564,546,1079,21,304,599,491,580,509,562,526,544],
  .add 1081 [237,20,49,56,65,12,28,45] [1080,391,416,673,709,691],
  .add 1082 [20,201,56,65,12,28,45,49] [1081,635,654],
  .add 1083 [36,169,12,28] [675,600,656,618,638,636,620,654,601,673,1029],
  .add 1084 [21,56,65,12,28,45,49] [995,269,422,1079,546,564,582,600,1083,618,395,710,708,1045,691,601,674,620,656,638],
  .add 1085 [56,65,12,28,45,49] [995,1084,490,1082,507,616,524,598,580,562,545,1079,21,419,597,542,578,560],
  .add 1086 [114,49,65] [995,526,490,509,507,491,525,373],
  .add 1087 [52,20,40,49,65,4,12,28] [709,1086,691,544,674,562,656,579,637,597,618,616,599,635,581,654,564,672,673,546,689,1079,707,300,710],
  .add 1088 [20,49,65,4,57,12,28] [995,1086,27,544,1087,562,437,29,579,710,597,708,616,690,635,672,654],
  .add 1089 [271,57] [995,708,709,710,29],
  .add 1090 [434,351,53,25] [995,1017,854,853,113,434,832,788,810],
  .add 1091 [34,478,14,53,25,37,21,49] [995,997,765,900,1090,878,876,856,899,835,24,263,256,286,813,790,721,767,744],
  .add 1092 [478,14,53,25,37,21,49] [995,1017,900,1091,878,94,853,855,876,899,24,263,256,1031],
  .add 1093 [112] [523,524,506,507,489,490,118,481],
  .add 1094 [128] [1093,541],
  .add 1095 [164,48] [995,1093,1094,579,559,561,578,543,542,526,19,509,489,491,508,481,122],
  .add 1096 [372,311,51] [996,789,745,768,766,746,788,430],
  .add 1097 [216,545,25,12,165,51] [995,996,634,596,616,614,597,633,87,305,994,991],
  .add 1098 [19,55,270,12,41,165,28] [995,9,252,691,673,597,654,616,634,635,652,422,671,690],
  .add 1099 [21,235,55,270,53,41,48,51] [995,422,1004,186,460,305,225,690,636,489,671,618,508,271,599,526,580,543,561],
  .add 1100 [201,55,270,53,41,48,28,51] [995,634,691,186,460,652,674,1099,656,637,635,618,654,600,672,673,582,690,1005,563,362,481,545,490,527,509,508,491,221],
  .add 1101 [56,81,32,45,184,48] [995,507,600,525,582,543,563,561,545,580,527,599,508,21],
  .add 1102 [37,45,57,238,12,41,48] [995,397,17,362,19,656,422,481,491,637,509,618,527,600,545,583,563,565,581,547,599,529,21,510],
  .add 1103 [31,352,61,45,57] [995,353,384,355,721,767,744],
  .add 1104 [30,6,50,522,33,14,45,41] [995,996,1017,853,946,876,11,924,899,901,922,878,945,855,403,315,1031],
  .add 1105 [6,50,522,61,33,14,45,57,41] [995,996,1104,946,11,1103,925,789,903,811,880,833,857,855,834,878,410,901,945,923],
  .add 1106 [50,522,61,33,29,45,57,41] [995,996,998,946,200,11,925,1105,903,441,102,109,104,880,711,786,858,723,809,836,832,813,854,790,876,768,1103,899,746,922,315,945],
  .add 1107 [25,236,45,269,57,12,41,48] [995,996,1017,221,309,439,269,21,655,11,1095,481,637,597,491,618,616,509,599,635,581,654,563,200,25,420,545,707,527,710,45,994,991,968,1106,405,350,111,945,853,922,876,899],
  .add 1108 [29,33,41,61,456,45,57] [996,998,1017,200,876,854,853,441,111,109,832,786,809],
  .add 1109 [434,50,13,41,45] [995,1017,854,853,3,189,102,832,711,809,723,787,745,766],
  .add 1110 [50,100,13,33,41,61,456,45,57] [995,997,1109,877,876,856,372,174,765,788,811,833,834,855,189],
  .add 1111 [100,13,57,33,41,61,456,45] [1017,1110,111,465,853,876],
  .add 1112 [33,41,61,456,45,57,254] [995,362,1108,422,86,27,673,1095,654,597,635,617,616,599,1111,581,528,563,545],
  .add 1113 [98,57,41] [995,509,19,491,489,481,508,122],
  .add 1114 [57,61,13,456,41,45,254] [995,19,27,1113,86,173,10,1112,674,656,527,637,545,619,563,601,581,583,599,565,617,547,635,529,654,673,6,17,510,481,491],
  .add 1115 [119,56,186,13] [547,602,564,584,582,1046,601],
  .add 1116 [169,100,61,13,45,41] [995,600,173,10,186,617,709,635,691,654,673,6,17,399,510,481,491],
  .add 1117 [5,150,13,45,32,41] [995,21,2,75,563,481,545,490,527,508],
  .add 1118 [65,82,24,4,28,61,254,20,32,56,41] [490,491,508,399,527,673,545,654,562,635,580,617,599],
  .add 1119 [434,61,13,45,41] [1017,853,1109,111],
  .add 1120 [24,4,100,32,65,56,28,61,254,20,41] [1118,510],
  .add 1121 [32,456,61,13,45,41] [995,996,173,10,1119,186,876,709,212,691,481,674,1114,656,637,619,1115,529,1116,582,1117,1120,419,221,563,491,545,509,527],
  .add 1122 [25,148,33,65,41] [995,419,221,561,491,543,509,526],
  .add 1123 [456,61,13,45,41] [995,996,1121,173,10,1119,421,186,362,876,709,212,691,481,1114,673,490,654,635,617,599,580,562,1122,545,508,1079,526,561,543],
  .add 1124 [65,24,148] [490,508,562,526,545,543,1079,561],
  .add 1125 [13,45,41,167,9] [995,186,422,2,17,709,599,691,617,673,635,653,654,671,184,689,710,707],
  .add 1126 [286,219,36,41] [995,708,653,691,671,673,689,654,707,25],
  .add 1127 [164,56,9] [995,1095,578,12,560,506,543,526,525,508,8,489],
  .add 1128 [311,352,479,13,29,544,61,41] [995,745,768,767,746,384,332,176,922,968,945],
  .add 1129 [331,522,372,479,33,13,29,9] [766,789,788,767,178,330,945,922],
  .add 1130 [18,310,372,479,33,13,29,9,61] [995,996,721,723,45,139,711,994,22,991,968,1129,744,15,176,922,945],
  .add 1131 [414,50,479,33,13,29,9,61,41] [995,996,997,833,45,139,811,994,789,991,1128,1130,250,119,968,945,922,330,357,765,832,787,809],
  .add 1132 [166,115,32,48] [581,543,563,561,545,544,580,527,1113],
  .add 1133 [24,32,48,13,184,29] [995,506,600,525,583,1132,565,599,547,2,529,481,510,490,491,508,65,527,546],
  .add 1134 [115,40,32,48,13,184,29] [995,1132,544,600,599,563,583,2,582,565,481,344,546,491,527,509],
  .add 1135 [80,25] [995,489,490,4,481],
  .add 1136 [32,48,13,184,29,199] [995,1133,6,311,600,1135,507,525,1132,1134,599,65,21,2,63,481,633,491,651,509,669,527,688,545,707,563,710,582,86],
  .add 1137 [11,45,522,415,14,41,31,22] [996,102,152,855,945,878,923,901],
  .add 1138 [355,438,57,58,29] [791,858,812,836,834,814,857,792,109],
  .add 1139 [151,20,36,52,25,184] [995,581,600,598,599,582,615,21,86,633,710,651,707,669,688],
  .add 1140 [434,371,58,49,29] [1017,854,853,832,455,809],
  .add 1141 [333,354,566,33,501,22,46,30,13,14,58] [995,768,769,789,366,991,968,946,945,924,18,901,811,878,834,856],
  .add 1142 [39,332,57,13,49,29] [995,176,746,341,239,723,711],
  .add 1143 [392,309,34] [996,997,810,765,789,788,787,767,809,744,430],
  .add 1144 [289,436,34,332,13,58,49,29] [995,722,1143,832,855,319,3,746,723],
  .add 1145 [566,545,332,57,13,14,58,49,29] [995,996,992,991,1089,14,397,187,27,138,1142,293,51,970,472,43,481,947,491,924,509,901,878,1144,711,162,149,690,527,671,546,653,564,635,581,617,600,599,583,307,1046,510,529],
  .add 1146 [29,252,32,20,55,57,13] [995,996,420,43,397,489,671,507,653,525,635,617,600,1134,583,138,566,481,548,491,529,509,510,527,311,546,1139,564],
  .add 1147 [25,233,286,44,13] [995,6,311,669,707,688],
  .add 1148 [49,44,32,20,55,57,13] [995,996,57,138,1089,27,710,481,690,1086,672,1146,544,654,562,635,579,617,596,600,613,583,631,566,650,548,1147,529,1079,510,546,491,564,182,581,671,598,652,615,633],
  .add 1149 [182,24,11,55,13] [995,598,506,162,149,274,525,543,1132,560,1148,580,578,1124,597,481,2],
  .add 1150 [36,24,11,28,55,13] [995,996,506,1149,162,149,274,525,615,692,633,673,652,654,671,635,690,617,708,709,1089,600,710,186,582,57,544,563],
  .add 1151 [61,134,82,37,24,32,55] [996,139,481,490,491,508,399,527,546],
  .add 1152 [48,56,24,11,28,55,13] [995,506,1150,162,149,1149,274,525,692,615,674,633,656,652,637,670,619,688,602,1115,584,529,565,510,1151,710,708,707,690,186,672,544,654,563,635,582,617,600],
  .add 1153 [56,24,11,28,55,13] [995,996,1152,506,162,149,1149,274,57,525,615,710,633,708,652,690,670,672,688,654,707,635,186,617,544,600,562,582,580,564,599,546,2,1079,481],
  .add 1154 [24,11,28,55,13] [995,506,1150,1153,162,149,274,525,1089,1148,182,690,1132,672,654,635,617,600,599,1047,2,510,481,491],
  .add 1155 [11,28,55,13] [995,162,149,274,1154,1135,6,311,507,709,525,690,671,652,633,615,598,1132,1148,419,580,544,562],
  .add 1156 [214,149,49,13] [632,579,615,596,598,613,580,631,180]
]

private def lrat_Z32_A_c2 : List LRATStep := [
  .add 1157 [28,215,165,286,25,13] [995,650,6,311,1147,707,269,21,689,597,671,615,652,633],
  .add 1158 [14,435,33,46,22,57,58,29,49,13] [996,876,45,51,899,994,922,992,970,948,926,903,880,1138,1141,1142,1145,945,968],
  .add 1159 [20,49,25,289,55,13] [995,996,997,51,419,12,6,311,57,481,710,1086,707,544,689,562,671,579,1156,653,1157,635,339,307,617,597,599,615,580,633,187,293,472,1146,651,765,45,1147,787,994,1140,992,1158,970,343,7,246,328,948,723,926,746,903,769,881,792,860,815,838],
  .add 1160 [49,25,289,55,13] [995,996,1093,419,12,1159,57,542,481,269,180,710,560,1086,1147,578,544,651,562,634,1156,580,617,1157,599,63],
  .add 1161 [21,40,29,48,25,13] [995,269,169,63,14,257,1135,311,507,709,525,690,544,671,563,653,582,636,601,619],
  .add 1162 [32,56,186,40,16,48,97,13] [995,602,525,584,544,565,563,546,582,527,601,509,2,491,481],
  .add 1163 [5,33,233,25,13] [995,21,72,1147,710],
  .add 1164 [253,29,52,13] [689,709,707,690,710,173],
  .add 1165 [421,15,504,22,55] [860,927,881,905,903,883,926,861,98],
  .add 1166 [15,29,25,289,55,13] [995,996,1093,209,328,343,200,339,43,1135,6,311,722,1160,542,1161,507,1164,744,561,671,653,635,617,1139,563,544,526,525,509,35,45,366,491,994,767,481,992,790,2,813,599,836,580,858,187,879,970,901,948,1165,838,815,792,769,746,723,168,119,924,947],
  .add 1167 [30,14,26,524,57,9,34,22,58,29,289,13] [995,948,722,926,1143,903,832,880,1138,769,746,723,3,119,855,947,878,924,901],
  .add 1168 [29,25,289,55,13] [995,996,1093,339,43,1166,1135,6,311,1160,420,507,1164,1095,542,1161,671,561,653,635,617,1139,563,544,526,525,509,35,45,366,491,994,481,992,2,139,597,599,710,615,580,633,187,651,970,1147,948,443,927,1167,905,54,168,335,882,723,860,746,838,769,815,792],
  .add 1169 [9,28,165,25,55,13] [995,996,2,139,597,710,615,1157,632],
  .add 1170 [214,440,331,31,58,165,25,55] [995,996,632,54,596,615,613,597,631,1,73,305,859,767,836,790,813],
  .add 1171 [524,22,311,31,14,58,28,165,25,55,13] [995,996,948,745,54,927,905,882,860,1170,838,1157,710,384,15,746,769,792,814,815,836,18,858,947,880,925,903],
  .add 1172 [61,525,22,311,31,14,58,55] [995,996,59,384,15,54,994,746,992,769,971,970,792,349,448,814,949,836,927,859,905,882],
  .add 1173 [22,311,13,31,14,58,28,165,25,55] [995,996,1171,1172,710,1157,632,615,597,87,41,994,970,992],
  .add 1174 [23,28,48,25,13] [995,996,11,35,1095,1135,6,311,507,709,525,690,1132,671,598,652,615,634,632,633,617,1157,599,710,275],
  .add 1175 [31,14,58,25,289,55,13] [168,1160,1168,723,1095,1174,1173],
  .add 1176 [5,19,61,218,48,25,55,13] [995,188,374,9,252,275,1135,635,507,617,525,1139,544,563],
  .add 1177 [45,6,546,30,14,58,22,25,309,55,13] [995,996,26,439,970,1143,948,832,926,855,903,878,880,901,857,924,834,947,176,18,744,811,767,789],
  .add 1178 [19,61,30,14,58,28,48,25,309,55,13] [995,996,3,9,59,139,1174,1095,311,994,481,709,992,691,1177,673,690,654,671,1176,652,597,634,615,617,633,599,167,10,581,491,563,509,544,526],
  .add 1179 [4,216,61,65,48,25,13] [995,634,1095,617,597,599,615,581,633,563,167,10,544,491,526,509],
  .add 1180 [216,61,65,48,25,13] [1179,490,72,275,507,525,633,1132,615,598],
  .add 1181 [61,14,58,25,289,55,13] [995,996,59,57,1175,722,1168,139,6,311,994,1178,1174,481,709,992,723,1180,745,652,671,690,26,439,1177,767,970,96,948,790,926,812,903,834,880,856,858,878,836,901,813,924,18,947],
  .add 1182 [214,65,48,25,13] [632,1095,615,596,598,597,613,581,631,563,167,545,491,509,526,527,544,177],
  .add 1183 [115,398,42,26,15,58,132,166,524,34,61,22,48,25,289,13] [995,1132,465,948,722,815,744,792,767,769,790,746,813,723,836,3,168,859,926,881,903],
  .add 1184 [58,25,289,55,13] [995,996,1135,1160,1168,6,311,507,1095,1174,1169,709,481,691,1182,673,1157,654,710,59,1181,1180,994,209,328,652,992,671,690,26,269,439,21,635,970,617,948,1139,599,1165,563,838,1183,526,525,509,465,491,815,166,792,723,769,746],
  .add 1185 [25,289,55,13] [995,1093,1135,1184,1160,1168,6,311,268,1095,1169,709,481,691,1182,673,1157,654,710,635,1180,471,617,652,671,690,21,1101,599,580,561,1122,542],
  .add 1186 [65,132,166,24] [995,490,545,508,1124,528,526,580,510,544,491,19],
  .add 1187 [40,166,48,24] [1093,542,581,506,561,563,580,1186,544,481,526,525,125,508,489],
  .add 1188 [36,268,33,28,199,9] [689,632,671,650,652,669,633,688,120],
  .add 1189 [33,28,286,166,48,24,13] [995,581,1187,1095,177,563,186,597,1186,707,615,481,1188,371,17,580,688,561,670,543,652,526,633,508,116,489],
  .add 1190 [166,48,24,55,13] [996,581,1187,506,420,563,1186,481,139,710,1189,525,1132],
  .add 1191 [9,41,167,55,13] [995,996,139,2,186,1125,420,710,599,707,617,688,634,670,652],
  .add 1192 [250,65,28,41,167,48,24,13] [670,490,598,652,508,615,634,632,617,650,600,599,669,177,1047,527,510,545,491,563,182,582],
  .add 1193 [268,65,28,41,167,48,24,13] [995,689,490,1192,598,672,688,615,654,422,633,635,652,617,671,600,599,1047,362,510,1101,491,19],
  .add 1194 [5,45,186,61,41,13] [995,177,86,1117,1115,582,529,1116],
  .add 1195 [45,41,48,24,55,13] [995,996,422,186,1190,420,1191,709,481,691,1193,674,707,656,710,637,619,1194,599,601,617,583,635,565,654,547,673,362,1151,529,510],
  .add 1196 [41,48,24,55,13] [995,996,186,1195,1190,420,1191,709,690,598,481,672,615,1193,654,707,710,10,633,635,652,617,671,600,599,399,1047,491,510],
  .add 1197 [168,5,44,48,24,55,13] [995,996,583,2,1190,1196,565,481,598,546,490,615,528,508,632,510,526,527,491,544,43,563,650,582,469,371,86,669,710,688,707],
  .add 1198 [286,28,201,5,44] [708,634,690,652,672,670,671,654,688,635,707,271],
  .add 1199 [28,201,5,44,13] [1198,710,275,188,635,709,654,690,672],
  .add 1200 [5,44,48,24,55,13] [995,996,1196,1197,2,600,481,617,1199,43,63,70,491,635,1164,510,653,672,671,528,655,397,546,637,565,619,584,602],
  .add 1201 [20,252,151,29,201,4] [995,635,672,653,655,671,637,397,619,582,601],
  .add 1202 [252,151,29,201,4,13] [995,1201,169,14,671,582,653,601,636,619],
  .add 1203 [29,44,48,24,55,13] [996,692,1200,1190,1196,43,599,489,617,508,526,544,563,1202,1164,690,336,708,1089,673,710,655,139,638,481,621,491,603,510,584,528,565,546],
  .add 1204 [5,7] [995,996,1],
  .add 1205 [5,9,13] [995,2],
  .add 1206 [19,7,13] [995,3],
  .add 1207 [17,9,25] [995,4],
  .add 1208 [21,31,11] [995,5],
  .add 1209 [37,25,13] [995,6],
  .add 1210 [43,15,29] [995,7],
  .add 1211 [37,19,55] [995,9],
  .add 1212 [21,61,41] [995,10],
  .add 1213 [23,45] [995,996,11],
  .add 1214 [9,49,25] [995,12],
  .add 1215 [15,27,53] [995,13],
  .add 1216 [21,57,29] [995,14],
  .add 1217 [27,31,61] [995,15],
  .add 1218 [35,39,5] [995,16],
  .add 1219 [37,45,9] [995,17],
  .add 1220 [39,51,13] [995,18],
  .add 1221 [57,17,41] [995,19],
  .add 1222 [43,63,21] [995,20],
  .add 1223 [5,45,25] [995,21],
  .add 1224 [47,11,29] [995,22],
  .add 1225 [23,51,37] [995,24],
  .add 1226 [53,29,41] [995,25],
  .add 1227 [35,45,55] [995,26],
  .add 1228 [41,57,49] [995,27],
  .add 1229 [59,47,53] [995,28],
  .add 1230 [53,57,61] [995,29],
  .add 1231 [7,15,11] [996,32],
  .add 1232 [15,9,21] [996,33],
  .add 1233 [23,33,13] [996,35],
  .add 1234 [27,39,15] [996,36],
  .add 1235 [31,17,45] [996,37],
  .add 1236 [39,21,57] [996,39]
]

private def lrat_Z32_A_c3 : List LRATStep := [
  .add 1237 [5,47,25] [996,41],
  .add 1238 [27,51,11] [996,42],
  .add 1239 [17,29,55] [996,43],
  .add 1240 [59,23,31] [996,44],
  .add 1241 [63,33,29] [996,45],
  .add 1242 [7,37,41] [996,46],
  .add 1243 [47,39,11] [996,47],
  .add 1244 [15,53,41] [996,48],
  .add 1245 [19,43,59] [996,49],
  .add 1246 [27,7,47] [996,50],
  .add 1247 [31,49,13] [996,51],
  .add 1248 [53,25,39] [996,53],
  .add 1249 [43,31,55] [996,54],
  .add 1250 [47,57,37] [996,55],
  .add 1251 [51,43,59] [996,56],
  .add 1252 [61,49,55] [996,57],
  .add 1253 [59,63,55] [996,58],
  .add 1254 [63,61] [995,996,59],
  .add 1255 [35,31,5] [995,73],
  .add 1256 [57,61,5] [995,86],
  .add 1257 [5,63] [995,996,87],
  .add 1258 [7,33,37] [996,101],
  .add 1259 [59,7,53] [995,113],
  .add 1260 [37,9,29] [995,127],
  .add 1261 [9,57,49] [995,138],
  .add 1262 [9,61,55] [996,139],
  .add 1263 [5,9,61] [995,140],
  .add 1264 [39,31,11] [996,152],
  .add 1265 [45,11,55] [995,162],
  .add 1266 [59,51,11] [996,163],
  .add 1267 [7,63,11] [996,165],
  .add 1268 [39,27,13] [995,176],
  .add 1269 [53,41,13] [995,186],
  .add 1270 [47,57,13] [996,187],
  .add 1271 [59,7,13] [995,189],
  .add 1272 [15,29,41] [996,200],
  .add 1273 [51,15,37] [995,208],
  .add 1274 [15,43,55] [996,209],
  .add 1275 [15,9,61] [996,212],
  .add 1276 [17,41,25] [995,221],
  .add 1277 [17,33,49] [995,8],
  .add 1278 [39,53,17] [996,230],
  .add 1279 [17,57,9] [995,233],
  .add 1280 [27,43,19] [996,243],
  .add 1281 [47,19,29] [995,250],
  .add 1282 [59,19,11] [996,255],
  .add 1283 [43,23,21] [995,263],
  .add 1284 [21,45,25] [995,269],
  .add 1285 [21,31,49] [996,270],
  .add 1286 [21,11,55] [995,274],
  .add 1287 [27,47,23] [996,288],
  .add 1288 [23,57,13] [996,293],
  .add 1289 [25,53,13] [995,311],
  .add 1290 [15,27,55] [996,328],
  .add 1291 [15,51,29] [995,343],
  .add 1292 [31,53,17] [996,359],
  .add 1293 [35,31,61] [995,384],
  .add 1294 [37,57,29] [995,397],
  .add 1295 [63,33,37] [996,398],
  .add 1296 [47,19,37] [995,400],
  .add 1297 [27,39,53] [995,409],
  .add 1298 [39,31,59] [996,410],
  .add 1299 [39,21,49] [996,412],
  .add 1300 [41,49,25] [995,419],
  .add 1301 [41,29,55] [996,420],
  .add 1302 [21,45,41] [995,422],
  .add 1303 [27,51,43] [996,430],
  .add 1304 [47,23,43] [996,433],
  .add 1305 [45,47,25] [996,439],
  .add 1306 [40,130] [1093,542],
  .add 1307 [34,350] [997,765],
  .add 1308 [370,42] [998,786],
  .add 1309 [434,6] [1017,853],
  .add 1310 [271,53,44,48,24,55,13] [708,1089,692,1200,1203,1196,710,1262,468,481,673,490,654,508,636,526,619,544,601,563,582],
  .add 1311 [114,53,24,13] [526,506,508,525,490,132,481],
  .add 1312 [53,44,48,24,55,13] [1311,1310,1190,1200,1203,1196,544,690,599,563,672,617,654,634,636,652,619,671,601,583,582,565,469,182,546,489,527,508],
  .add 1313 [44,48,24,55,13] [1312,1190,1200,1203,709,599,690,617,672,634,654,652,635,670,671,688,175,707,710],
  .add 1314 [252,28,201,4,45,40,48,24] [672,634,654,652,636,635,671,619,1219,601,481,1006,490,508],
  .add 1315 [37,99,61,220,4,45,40,48,13] [526,395,544,637,563,619,601,583,582,565,371,546,527],
  .add 1316 [28,4,52,48,24,55,13] [709,1196,1313,1187,691,599,674,617,656,1314,689,707,710,1262,481,490,508,1315,673,654,636,635,619,1006,601]
]

private def lrat_Z32_A_c4 : List LRATStep := [
  .add 1317 [4,52,48,24,55,13] [1316,1196,1187,1239,1164,599,489,617,508,1202,526,563,544],
  .add 1318 [29,52,48,24,55,13] [1239,1301,1164,1317,1313,672,1205,264,655,481,637,491,619,510,602,528,585,546,567,565,548,584,529,82],
  .add 1319 [101,170,5,45,40,48] [528,585,546,567,565,548,584,529,82],
  .add 1320 [58,311,50,462,42,6,34,55] [745,883,767,861,790,838,813,815,836,792,859,769,882,746,1290],
  .add 1321 [252,28,65,5,45,40,48,24,289,55] [672,654,490,1204,1257,1213,1227,636,508,994,1307,619,526,992,602,544,971,1319,563,950,510,491,231,76,1235,582,584,788,928,600,565,905,617,546,634,635,527,652,225,374,671,811,723,833,1320,855,198,394,368,878,970,901,947,924],
  .add 1322 [59,375,30,37,17,61,546,6,22,13] [198,394,812,971,949,833,926,855,903,878,880,901,857,924,835,947,813,970,179],
  .add 1323 [52,48,289,55,13] [709,1185,691,1196,1313,1317,1318,674,1213,1227,1204,1257,1205,656,994,481,992,490,1321,971,508,689,950,526,707,544,710,563,1256,77,582,637,600,619,617,602,635,1319,584,654,510,565,673,491,1151,1211,1235,76,723,928,745,905,767,790,812,1322,1320,834,1273,363,857,949,880,926,903],
  .add 1324 [58,311,33,460,462,42,5,34,55] [745,1204,767,1320,790,79,812,880,834,857],
  .add 1325 [5,48,289,55,13] [1204,1257,1323,1185,1205,994,70,1032,1269,1313,481,992,619,1213,1227,490,971,602,508,950,1319,510,491,1235,76,231,1278,928,584,949,905,565,926,546,903,527,374,723,745,1324,767,1229,790,970,812,947,833,924,855,901,879,878,857,79,835,813],
  .add 1326 [42,50,458,6,34,309,55] [879,1307,857,788,835,811,813,833,790,855,767,878,744,1290],
  .add 1327 [50,458,6,59,34,289,55] [722,1326,1274,1245,878,723,855,745,833,767,811,789],
  .add 1328 [239,53,13] [674,675,691,468,708,710],
  .add 1329 [51,17,238,4,151,53,55] [460,1011,582,619,601],
  .add 1330 [168,99,28,17,201,151,45,40,48,13] [1006,582,635,1089,182,654,691,673],
  .add 1331 [57,237,17,13] [1089,182,691,673],
  .add 1332 [6,42,58,460,50,462,17,34,289,55,13] [1320,1307,723,788,166,811,880,834,857],
  .add 1333 [42,58,460,61,50,462,17,34,289,55,13] [1332,881,1206,329,860,723,746,838,769,815,792],
  .add 1334 [58,61,50,38,17,45,289,55,13] [1254,951,1213,1235,722,1227,994,928,1143,992,905,832,971,949,926,903,1333,1274,224,880,970,858,947,836,924,813,901,791,878,769,855,1206,329,723,746],
  .add 1335 [61,17,48,289,55,13] [1254,1323,1325,1185,994,1328,1278,1292,1269,1311,1313,992,544,1213,1227,563,1329,1334,1259,1229,1327,970,901,947,924],
  .add 1336 [17,48,289,55,13] [1335,1323,1325,1185,1239,710,1328,1278,1292,1269,1311,1313,1190,708,656,951,544,1213,1227,130,599,691,638,928,563,481,617,621,905,1329,490,603,508,1330,601,619,636,637,654,1331,673,584,1211,565,723,546,527,1258,1295,994,1009,1274,198,1320],
  .add 1337 [42,460,6,58,50,34,309,55] [881,1307,859,788,836,811,813,834,790,857,767,880,744,1290],
  .add 1338 [460,6,58,50,34,289,55] [722,1337,1274,880,857,834,811,789,767,745,744,723,1280],
  .add 1339 [205,254,238,45] [638,657,655,656,639,673,259],
  .add 1340 [101,170,53,40,48,13] [528,585,546,567,565,548,584,529,469],
  .add 1341 [254,16,4,53,45,40,48,24,13] [674,1339,489,621,508,603,1340,510,491,481,1219,132,673,527,655,546,565,583,584,601,619,636,637,654,1216],
  .add 1342 [48,289,55,13] [1323,1325,1336,1185,1328,1269,1313,1341,691,708,710,1262,173,481,656,491,638,510,621,1340,603],
  .add 1343 [45,28,101,170,4,40,53,30,49,289,55] [1213,1227,528,437,453,1252,722,546,584,710,564,566,708,582,548,691,601,529,674,619,656,636,637,654,1299,673,951,1211,392,1295,1258,928,723,994,1326,905,992,901,1320,924,1229,947,970],
  .add 1344 [218,151,4,49,13] [636,581,619,599,601,617,582,635,180],
  .add 1345 [28,219,101,170,4,40,53,30,49,289,55] [1343,654,1252,672,710,690,708],
  .add 1346 [59,458,34,50,53,289,55] [1259,1327],
  .add 1347 [458,460,34,29,53,289,55,13] [879,1342,858,453,1346,1338,836,319,1206,813,723,791,746,769],
  .add 1348 [101,170,4,53,289,55,13] [528,1269,1342,1252,546,1247,453,710,564,708,581,1344,691,599,1345,617,336,1202,673,690,655,1213,1227,437,584,582,566,601,548,619,529,637,1241,1299,994,992,971,949,926,903,881,1347,860,901,924,947,970,1229,426,1281,1338,838,723,319,815,746,792,769],
  .add 1349 [29,82,53,49,55] [1239,458,491,481],
  .add 1350 [16,45,28,82,4,53,254,49,24,13] [489,491,1269,508,481,1219,132,673,527,654,546,1344,564],
  .add 1351 [7,58,37,38,17,34,22,50,289,55,13] [1206,92,951,1342,1247,723,928,392,746,905,769,792,815,838,860,882,211,1165,994,949,992,971],
  .add 1352 [58,37,38,17,34,22,50,289,55,13] [1351,1211,951,1342,1247,723,928,392,1320,905],
  .add 1353 [45,82,4,53,289,55,13] [1213,1269,1328,1289,1342,1252,1227,453,437,1349,710,656,708,691,1350,1278,130,481,1079,546,564,1344,582,654,601,673,619,1352,637,1259,1253,198,994,1009],
  .add 1354 [4,188,53,289,55,13] [603,1269,1289,1311,1342,1252,1348,544,710,510,562,708,1353,1349,690,672,654,1344,564,546,1079,481,1261,132,580,527,599,508,617,489,635,116],
  .add 1355 [57,44,32,13,55,49] [180,1148],
  .add 1356 [44,32,151,28,5,49,55,13] [1355,582,1199,600,617],
  .add 1357 [17,5,53,289,55,13] [1239,1278,1292,76,1204,1257,1325,1205,75,1289,453,722,994,1277,481,992,1079,971,546,949,564,926,1356,1213,1227,903,1326,1338,901,1229,924,970,947],
  .add 1358 [45,5,53,289,55,13] [1213,440,1227,1223,1029,1204,1257,1325,1205,75,1357,1032,453,1247,994,437,481,619,992,1115,491,1079,971,510,546,950,529,564,928,374,1055,582,905,723,600,617,635,654,673,392,1056,1320,83],
  .add 1359 [5,53,289,55,13] [1325,1205,75,1358,1289,70,481,1199,1079,617,546,600,564,1356,582,469],
  .add 1360 [205,270] [638,691,655,674,1339,672,690],
  .add 1361 [53,289,55,13] [1359,1342,1252,1354,710,621,708,1360],
  .add 1362 [29,134,4,115,250,49,24,55] [1301,546,544,1079,562,481,1261,1260,580,669,599,651,617,634],
  .add 1363 [56,216,4,115,49,13] [634,543,617,560,599,578,580,597,562,615,544,633,266],
  .add 1364 [4,115,250,289,55,13] [670,1342,1160,653,1344,564,1362,652,1363,1261,1228,481,546,1079],
  .add 1365 [33,250,289,55,13] [670,1342,1160,653,1277,489,508,526,1364,1205,75,481,1079,491,546,510,564,581,1055,598,635,615,617,633,600,651,1047,669],
  .add 1366 [44,289,55,13] [1342,1160,1361,1252,506,710,707,1014,688,619,1365,1355,525,1115,1364,529,1205,75,510,481,1079,491,546,1239,564,1356],
  .add 1367 [17,234,151,5,45,55] [1239,231,582,652,600,634,617],
  .add 1368 [234,5,289,55,13] [653,1342,1160,1361,1366,1205,636,75,1252,481,619,710,1079,707,546,689,564,1367,1062,491,510,529,1115,1046,180,583,635,600,617],
  .add 1369 [5,289,55,13] [1204,1257,1368,1342,1361,1366,1247,994,1252,1213,1227,992,710,971,707,950,689,928,671,905,1211,392,723,1056,1220,83,1320],
  .add 1370 [37,289,55,13] [1209,1342,1361,1366,1369,1252,1219,391,710,481,707,1079,689,1014,546,672,619,564,601,1344,582,654,1294],
  .add 1371 [65,134,36,4,45,49,24,55] [1124,1079,1252,579,546,710,597,1301,1072,615],
  .add 1372 [28,9,36,4,268,49,97,13] [1261,1127,689,597,671,615,652,1188,1363,525],
  .add 1373 [289,55,13] [1342,1160,1361,1366,1369,1370,1252,506,710,707,689,671,653,1344,564,1371,481,1261,1372,1301,1239,546,489,508,526,527,544,120,562,635,580,617,599],
  .add 1374 [49,4,55,13] [1252,1373,710,711,708,1155,1265,1286,149,1301,1239,690,1355,489,672,507,655,525,637,1363,619,651,601,1147,582,508,564,527,546],
  .add 1375 [4,55,13] [1374,1373,711,1155,1265,1286,149,1301,1239,692,1313,489,1289,1044,507,1164,1162,1146],
  .add 1376 [55,13] [1373,1375,711,1205,1155,1286,149,481,1301,1239,70,490,491,1164,507,672,1146,655,637,619,1162,1115,307,529,510],
  .add 1377 [11,17,29,49,5,13] [1224,143,141,1239,1247,1204,1257,1309,994,876,991,899,968,922,946,945,924,83,239,1218,901,721,1143,878,832,855],
  .add 1378 [39,34,396,289,29,49,13] [1268,1220,239,813,723,791,746,769],
  .add 1379 [34,396,22,17,29,49,5,13] [1307,1377,1239,1247,1257,711,994,722,1378,991,1143,969,1022,947,899,924,922,901,945,1023,968,224,179,788,811],
  .add 1380 [47,372,17,29,49,5,13] [224,1020,788,766],
  .add 1381 [50,38,22,17,29,49,5,13] [1239,1247,1204,1257,1309,994,991,969,947,924,901,1023,811,1380,968,945,922,899,876,1022,1210,809,1308],
  .add 1382 [22,58,17,29,49,5,13] [61,1239,63,1247,1029,1204,1257,344,65,307,481,1309,994,1079,991,546,969,564,948,582,926,600,903,617,881,635,859,836,1379,1218,1381,179,1012,968,876,945,899,922],
  .add 1383 [458,437,351,50,29,49,5] [1023,878,811,1210,788],
  .add 1384 [15,501,376,34,17,29,49,5,13] [1210,1377,1239,166,1257,792,711,723,994,769,991,746,1268,447,945,968],
  .add 1385 [58,37,17,29,49,5,13] [1382,284,1239,1204,1257,1247,1225,215,711,994,1307,722,991,1143,969,832,948,855,926,1383,904,900,883,922,861,838,815,1384,882,859,836,813,1378,791,945,769,968,1281,447,723,746],
  .add 1386 [47,34,374,23,29,49,5] [1020,1304,767,790],
  .add 1387 [50,59,17,29,49,5,13] [1271,334,459,210,1377,1239,1257,1381,711,994,215,991,1307,969,947,924,902,880,857,835,813,1386,968,945,922,900,1023,811,789,788,767,1245,745,723],
  .add 1388 [56,32,29,49,5,13] [1204,1257,78,307,1376,63,1247,70,75,1309,994,481,709,1164,991,1079,672,546,655,564,637,582,619,600,1115,617,529,635,510,653,491,671,1385,334,210,1387,876,179,1010,968,899,945,922],
  .add 1389 [32,29,49,5,13] [1388,78,307,63,70,1294,344,481,1164,671,491,653,510,635,529,617,1046,600,583],
  .add 1390 [36,44,151,252,52,20,5] [671,581,653,598,635,615,617,633,600,651,582,669,1256,688,710,707],
  .add 1391 [51,29,49,5,13] [1220,1291,455,1247,1389,1257,1376,1309,1233,994,991,876,969,899,947,922,924,945,901,968,1023,878,1281,1224,447,812,855,711,791,723,1096,746,810,768,769,832,790,379],
  .add 1392 [47,29,49,5,13] [1281,1224,447,1391,1247,1389,1204,1257,1376,711,1233,994,991,723,969,746,948,768,926,789,903,811,881,1023,859,901,924,947,334,1218,1378,836],
  .add 1393 [39,352,37,33,29,49,13] [1268,239,361,721,767,744],
  .add 1394 [29,49,5,13] [1391,78,307,1247,75,1389,1204,1257,1392,1376,63,70,481,1233,1309,994,991,1164,1079,968,546,946,564,924,1062,901,1390,1023,811,789,1393,945,922,899,876,1022,1210,809,1308],
  .add 1395 [456,50,61,33,49,5] [1022,1204,809,1309,1308,876,372],
  .add 1396 [523,45,22,37,38,30,49,544,5] [968,1049,1296,721]
]

private def lrat_Z32_A_c5 : List LRATStep := [
  .add 1397 [61,456,33,49,5] [1395,1204,79,1309,876],
  .add 1398 [456,37,49,5,13] [1022,1209,75,1204,1205,1394,1309,481,876,1079,1273,546,809,564,787,766,1307,745,174,582,600,617,1199,154,246,711,723],
  .add 1399 [22,37,38,49,5,13] [1209,1398,75,1257,1376,1205,1247,1394,899,994,991,481,922,1079,945,546,968,1396,564,1270,1199,582,617,600],
  .add 1400 [37,38,49,5,13] [1209,1399,75,1205,1394,1213,1288,481,1199,1079,617,546,600,564,582],
  .add 1401 [23,36,49,5,13] [1213,1288,75,1205,1394,1199,1306,481,617,560,1086,600,578,544,582,562,564,1156,580,546,598,1079,615,1157,1289,710,709,275,690,633,671,652],
  .add 1402 [25,44,36,49,5,13] [1289,1300,307,1214,709,481,690,1086,671,544,652,562,579,1156,1157,710,1256,275,580,633,598,615],
  .add 1403 [44,36,49,5,13] [1402,75,1205,1394,481,1199,1079,617,546,600,564,581,582,598,1089,180,615,690,633,671,652],
  .add 1404 [57,36,49,5,13] [1261,180,1403,1029,1394,481,1223,82,231,673,491,654,510,635,529,617,1046,600,583],
  .add 1405 [456,53,45,49,5] [1027,1204,1215,1309,876],
  .add 1406 [38,49,5,13] [1400,75,1029,1204,1257,1376,1205,1247,1394,1401,1403,1404,673,994,991,481,1223,654,969,1079,636,947,546,619,924,564,602,1115,901,582,584,879,600,857,617,634,635,652,1055,275,671,529,710,689,510,707,491,1405,899,922,945,968,447,426,179,1007,1031,1033,855,878],
  .add 1407 [36,49,5,13] [1403,1404,75,1406,1029,1205,1394,1223,1299,673,481,654,1079,635,546,617,564,600,582],
  .add 1408 [45,37,34,58,50,39,30,49,544,6] [1213,1307,1067,787,1296,246,809,968,832,946,855,924,878,901],
  .add 1409 [49,5,13] [75,1406,1407,1204,1257,1376,1205,1247,1394,1209,1220,83,1218,994,991,481,1079,1408,546,1199,564,617,600,582,1047,182,510,491],
  .add 1410 [132,99,5,13] [545,526,527,544,177],
  .add 1411 [116,58,482,39,44,37,5,13] [528,1220,1218,1268,1209,1204,1409,1205,510,481,491,490,1278,182,508,1410,527,563,1233,582,903,600,881,617,859,1199,836,63,813,635,791,653,769,670,746,688,707,710,220,721,723,744,711,767,141,789,880,811,857,834],
  .add 1412 [33,117,44,37,5,13] [177,371,545,546,1409,563,565,582,584,600,602,617,619,1199,336,63,1164,637,672,655],
  .add 1413 [29,117,44,37,5,13] [1294,336,1260,63,1164,1412,1209,1409,481,672,1133,655,617,637,635,619,653,602,1115,670,584,529,688,565,510,707,546,491,710,399],
  .add 1414 [168,37,5,13] [1047,1209,1409,1205,510,481,491,490,182,508,582,1410,563],
  .add 1415 [39,44,37,5,13] [1220,1218,1268,1209,1414,1204,1257,1376,1205,600,994,991,481,617,969,490,1199,948,508,336,63,1413,927,635,528,527,653,510,1233,670,491,905,688,394,883,707,1411,861,710,926,838,220,222,1264,815,792,711,769,723,746],
  .add 1416 [50,42,26,34,58,460,17,6,13] [1307,881,788,859,811,836,834,813,857,790,880,767,166,744,721],
  .add 1417 [31,58,38,61,17,22,29,5,13] [1217,1255,222,1254,1239,1204,1307,994,788,991,810,969,832,947,855,925,903,1416,179,1291,968,878,945,901,923],
  .add 1418 [51,30,38,17,22,29,5,13] [179,1291,1239,1204,1257,1309,994,876,991,899,968,922,945],
  .add 1419 [14,50,30,58,38,17,22,5,13] [1204,1257,1376,1309,994,876,991,899,969,922,947,945,924,968,901,224,878,1308,855,809,832],
  .add 1420 [58,38,61,17,22,29,5,13] [1417,1254,1239,1204,1418,994,1419,991,1210,166,141,969,711,947,723,924,745,901,766,879,788,857,811,834],
  .add 1421 [30,44,37,5,13] [1415,1209,1414,1204,1257,1205,1376,600,1309,994,481,617,991,490,1199,508,63,70,1413,635,528,527,653,510,1233,670,491,688,1418,707,710,1420,198,876,899,922,945,968,224,217,1042],
  .add 1422 [308,59] [721,722,1282,711],
  .add 1423 [44,37,5,13] [1415,1421,1209,1414,1204,1257,1205,1376,1255,600,994,481,617,991,490,1199,969,508,63,1413,947,635,528,527,925,653,510,1233,313,670,491,903,222,1002,710,1420,1422,198,744,880,767,857,790,835,812,813,833,179,855,968,878,945,901,923],
  .add 1424 [14,26,38,30,17,22,5,13] [1204,1257,1376,1309,994,876,991,899,969,922,947,945,924,968,901,179,224,878,1031,855],
  .add 1425 [456,33,61,17,37,5] [877,1258,855,1309,876,198,1273,372,832,1308,809],
  .add 1426 [15,332,501,17,37,544,13] [166,141,711,723,746,1268,217,945,968],
  .add 1427 [42,50,58,501,17,37,5,13] [1204,1257,1423,1376,994,1213,1235,991,969,948,926,903,881,859,836,813,790,768,1426,1419,1218,1268,1416],
  .add 1428 [51,501,17,544,13] [179,1220,968,945],
  .add 1429 [501,38,17,37,5,13] [945,1257,1423,1376,994,1213,1235,991,1428,968,224,217,1427,1424,198],
  .add 1430 [456,17,37,6,13] [877,1309,855,876,198,1273,166,141,832,711,809,723,787,745,766],
  .add 1431 [17,37,5,13] [1204,1257,1423,1376,1430,994,1213,1235,899,991,922,969,1428,1429,948,1218,394,926,1307,1427,903,787,224,881,809,968,859,832,946,836,855,924,813,901,791,878,769,1426],
  .add 1432 [47,310,39,37] [1296,1243,723,711],
  .add 1433 [28,203,5,13] [1045,1029,710,674,275,656,637],
  .add 1434 [203,45,5,13] [1014,1433,70,173,707,710],
  .add 1435 [37,5,13] [1431,1423,1209,1409,1205,489,1434,481,508,619,491,1410,602,510,563,1319,581,1194,1269,177,710,529,707,1115,1193,1294],
  .add 1436 [268,45,28,5,13] [689,1223,1409,1435,1205,671,481,652,490,634,508,617,1410,600,563,583,582,581,565,82,1193,527,546],
  .add 1437 [456,21,185,17,53,170,5,13] [877,1028,1204,855,1309,833,876,811,190,141,1215,789,711,768,723,746],
  .add 1438 [45,286,28,5,13] [1213,1223,1434,1436,1029,1204,1257,1409,1435,1376,1205,619,707,994,673,481,602,1311,1269,991,654,490,1340,544,969,508,510,563,491,231,1235,1278,582,584,947,600,565,924,617,546,901,635,527,879,1437,857,899,922,945,1428,968,368,1007,1419,1033],
  .add 1439 [53,168,5,13] [1289,1311,1269,583,1409,1205,544,565,481,563,546,490,582,508,469,527],
  .add 1440 [286,28,5,13] [1438,1409,1435,1205,1199,481,617,490,600,1439,707,688,669,650,632,1182,615,508,598,526,1132,1189],
  .add 1441 [28,5,13] [1440,1029,1409,1435,1205,710,1095,673,481,1256,275,596,654,490,635,613,507,617,631,600,650,582,563,1410,509,508,491,1163,1276,525,544],
  .add 1442 [25,5,13] [1135,1209,1223,1289,1409,1441,1205,507,63,1164,481,1390,563,1410,509,491,344,1276,1306,544,561,525,580,1163,598,651,615,633],
  .add 1443 [5,13] [1409,1435,1441,1442,1205,63,70,1164,481,671,490,653,508,635,1410,617,563,600,1133,1390,582,82],
  .add 1444 [6,50,45,29,57,33,9,41,13] [1309,1213,1270,1241,1261,309,1196,1272,994,876,991,899,968,946,1104,925,313,357,353,903,721,880,744,857,1129,834,811],
  .add 1445 [50,45,29,57,33,9,41,13] [1444,1213,1270,1241,1261,309,1196,1109,1272,1271,1206,109,88,994,876,711,991,899,723,968,745,946,1129,925,811,903,834,880,856,858,878,836,901,813,924,790,330,767],
  .add 1446 [51,522,14,29,22,9,13] [1220,97,335,945,1309,922,876,899],
  .add 1447 [6,61,522,29,33,9,41,13] [1309,1275,946,1233,876,925,1446,899,903,1131,880,855,857,878,901,923,924,945,330,357,178,1307,834,788,811],
  .add 1448 [29,57,33,9,41,199,13] [1288,1270,1294,1216,1261,309,469,1241,1196,1272,633,994,651,991,669,968,946,1446,925,1445,903,688,880,707,858,710,1447,1271,1206,109,88,836,1308,711,813,809,723,790,832,1128,854,899,876],
  .add 1449 [352,311,479,45,61,57,13] [768,1103,1254,1270,1376,746,922,994,1268,991,945,968],
  .add 1450 [50,45,61,57,33,9,41,13] [1213,1254,1270,1275,1262,1123,994,899,991,968,946,1105,925,1271,1206,88,903,711,880,723,858,1449,836,789,813,811,790,834,403,856,945,878,923,901],
  .add 1451 [99,24,48,166,13] [526,1095,581,1187,1190,1132,1443,543,597,563,1269,1233,561,615,1186,709,580,481,691,1270,1448,371,1189,710,1254,1212,994,633,991,652,968,671,690,1450,1112,1220,350,899,945,922],
  .add 1452 [30,61,522,479,22,17,9,13] [922,1275,946,945,924,1268,178,1220,478,220,901,721,878,744,856,766,834,788,811],
  .add 1453 [61,522,479,33,217,17,9,41,13] [1275,946,1233,132,399,925,1452,709,903,1293,357,1217,350,1235,880,690,858,671,836,652,813,1447,791,1206,88,769,711,746,723],
  .add 1454 [522,479,24,48,166,13] [946,506,1095,581,1187,1451,1443,597,563,1269,508,1113,615,1186,489,580,481,116,561,633,543,651,525,1233,1453,710,707,1189,331,1272,1446,669,1002,688,922,924,1104,945,901,1271,1206,1268,878,721,856,744,834,1129,811],
  .add 1455 [286,479,24,48,166,13] [1454,506,1095,581,1187,1190,1451,1443,597,563,508,1113,615,1186,489,580,481,116,561,633,543,651,525,1233,1189,331,1272,1241,669,994,1002,991,922,969,968,1428,948,224,1281,1224,332,926,711,903,723,880,745,858,767,790,813,835,836,857,1271],
  .add 1456 [30,397,524,14,61,22,17] [835,948,856,926,878,903,901,880,924,858,947,836,478],
  .add 1457 [479,24,48,166,13] [506,1454,1455,581,1187,1190,1451,710,563,508,1113,1254,1186,489,580,994,481,561,991,1275,543,969,968,525,948,179,224,449,160,1233,241,927,711,905,723,882,745,860,767,790,813,1456,357,1217,838,746,815,769,792],
  .add 1458 [61,456,17,9,13] [1275,876,854,1309,232,329,1271,1206,832,721,809,744,787,766],
  .add 1459 [24,48,166,13] [506,1095,1457,581,1187,1451,1443,597,563,1269,508,1113,615,1186,489,580,481,561,116,543,633,525,651,1233,899,1458,710,707,1189,331,1272,669,876,688,1309,1109,97],
  .add 1460 [434,50,45,29,48,166,13] [854,1309,1109,1271,1306,832,561,809,580,1308,109],
  .add 1461 [7,479,14,50,9,522,33,29,22,25,13] [1271,1206,88,946,711,925,723,903,745,880,1129,858,811,836,834,813,856,791,878,901,924,330,313,769,746],
  .add 1462 [27,479,522,29,25,13] [1268,295,945,922],
  .add 1463 [19,479,9,522,29,25,13] [168,119,922,945],
  .add 1464 [14,435,50,9,45,33,29,22,25,13] [876,1305,1241,1376,899,994,991,968,946,1462,1463,1461,925,721,903,744,880,1129,857,811,833,834,855,135,878,924,901],
  .add 1465 [399,440,13] [837,860,859,838,1271],
  .add 1466 [7,332,395,289,522,29,22,25,13] [1271,1206,723,834,746,856,1462,877,899],
  .add 1467 [50,9,45,33,29,22,48,166,13] [1460,1241,1459,1376,1464,994,1305,1210,115,194,991,711,1307,968,788,946,811,925,833,903,881,1465,815,792,769,1466,855,877,899,1462,1463,746,723],
  .add 1468 [9,45,33,29,22,48,166,13] [1467,1241,1459,1376,1291,994,1305,1446,991,968],
  .add 1469 [6,51,522,33,29,22,25,13] [1309,1220,1291,945,876,923,899,901,1462,922,878,330,168,855,721,833,1143,744,812,832,767,1251,790],
  .add 1470 [479,354,7,51,522,33,29,25,13] [1462,1206,1220,945,922,330,106,769,711,746,723],
  .add 1471 [51,45,33,29,22,48,166,13] [1220,1291,1241,1459,1376,994,1305,991,968,945,1469,923,1271,1206,901,721,878,856,834,812,791,1470,899,876,854,832,810,1096,723,711,1238,102,744,1306,766,561,788,580,109],
  .add 1472 [456,58,435,50,45,29,25] [877,876,856,1210,194,834,1307,811,788],
  .add 1473 [15,395,34,7,376,522,29,22,25,13] [1210,1231,792,711,769,1466],
  .add 1474 [34,331,7,50,522,29,22,25,13] [767,1271,946,789,925,811,903,834,881,856,1465,815,1473,880,878,858,901,836,923,924,813,945,791,1264,769,711,1466],
  .add 1475 [7,45,33,29,22,48,166,13] [1271,1206,1471,1460,1241,1459,1376,721,994,1305,1472,991,899,968,1462,946,744,766,1474,330,194,924,922,901,945,878,856,834,811,788,109,403,580,1306,561],
  .add 1476 [35,45,33,29,22,48,166,13] [366,330,1471,1460,1475,1241,1459,994,1305,194,991,876,968,899,946,1104,1462,922,924,1306,945,901,561,878,580,855,341,833,1031,711,811,722,789,744,768,766,746,787,723,809,1245,832]
]

private def lrat_Z32_A_c6 : List LRATStep := [
  .add 1477 [308,14,393,6,502,22,25,13] [721,1422,168,832,924,855,901,878],
  .add 1478 [14,34,6,435,50,522,29,22,25,13] [1307,876,946,787,899,925,809,1462,903,1477,880,744,857,767,835,789,813,811,791,790,833,834,769,855,1245,746,878,723,901,711,923,924,945,1264],
  .add 1479 [286,22,48,184,13] [1095,1376,1443,597,599,615,581,1459,632,563,1157,1136,1241,257,994,633,991,651,1147,1471,1460,1475,1476,1305,1468,1307,968,481,946,1478,925,1272,1210,903,544,788,881,526,811,1465,509,833,815,491,855,792,141,166,877,769,711,899,723,1462,746],
  .add 1480 [15,6,29,50,61,22,48,166,13] [1272,1210,1254,1275,581,1459,1376,1306,994,481,563,561,991,544,580,526,1270,174,509,968,1307,491,946,788,141,166,925,811,711,903,833,723,881,855,1465,877,815,899,792,1462,769,746],
  .add 1481 [522,14,6,33,29,50,61,22,25,13] [946,1309,1478,876,330,899,924,922,1462,901,945,878,414,855,711,833,1031,722,811,744,789,766,768,787,746,809,723,832,1245],
  .add 1482 [6,33,29,50,61,22,48,166,13] [1309,1480,1241,1459,1376,876,1481,994,899,991,969,968,948,1270,160,1281,927,580,711,723,905,561,882,1306,1465,1122,332,815,481,1131,129,855,792,878,769,901,746,1268,295,947,924],
  .add 1483 [47,354,7,29,61,48,166,13] [1270,1281,1224,1246,580,711,561,723,1306,746,332,769],
  .add 1484 [14,33,29,50,61,22,48,166,13] [1241,1482,1459,1376,994,1271,1206,96,991,721,1308,969,809,948,832,927,854,905,876,882,899,1465,815,792,1483,968,946,1462,744,766,1474,788,330,811,924,834,901,856,878],
  .add 1485 [29,50,22,48,184,13] [1095,1479,1376,1443,597,710,599,615,1254,1459,1136,994,1482,1484,991,1206,1272,1231,1306,711,561,723,580,745,1270,174,968,1474],
  .add 1486 [15,479,332,522,18,7,61] [1231,711,723,746,1234,1217,945,922],
  .add 1487 [34,354,522,42,58,18,7,50,61,22] [1307,769,946,788,721,925,811,903,834,856,877,899,1486,880,878,858,901,836,924,813,1217,790,744,767],
  .add 1488 [14,30,522,309,42,58,50,22,13] [946,1308,924,809,901,832,878,854,856,876,834,899,811,922,788,945,766,1268,744],
  .add 1489 [522,7,28,50,61,22,25,48,13] [946,1206,1209,1289,96,1271,925,721,709,903,881,1465,815,792,1487,1293,1488,1275,194,481,690,1180,671,652],
  .add 1490 [47,28,61,48,166,13] [1270,1441,1095,1459,580,597,1209,1289,1305,561,615,709,690,1306,671,1212,652,633],
  .add 1491 [216,61,25,132,48,13] [1180,1135,1095,1443,481,507,597,615,633,1212,375,544,525],
  .add 1492 [30,14,9,6,522,50,22,13] [1309,946,876,924,899,901,922,878,945,855,178,1268,1031],
  .add 1493 [9,57,45,6,522,50,61,22,13] [1275,946,1492,925,135,1103,903,789,880,811,857,834],
  .add 1494 [14,17,57,45,6,522,50,61,22,25,13] [1235,1309,946,924,876,901,899,878,922,855,945,833,414,220,811,711,789,723,1449],
  .add 1495 [40,45,6,522,50,61,22,48,166,13] [1306,1187,946,561,581,580,563,1493,544,481,526,509,491,1494,1235,206,194,141,166,924,711,901,723,879,745,857,767,835,790,813],
  .add 1496 [39,289,332,41,61,13] [1268,407,746,723],
  .add 1497 [15,479,41,45,376,522,61,25,13] [206,194,202,792,769,711,1496,945,922,1217,168,746,723],
  .add 1498 [332,311,289,479,41,522,61,13] [746,1496,1217,945,922],
  .add 1499 [333,374,479,41,45,522,61] [768,791,790,769,403,1293,945,922],
  .add 1500 [289,18,332,479,41,522,61,13] [723,1498],
  .add 1501 [18,332,14,41,45,522,61,22,25,13] [721,1123,899,1500,711,414,945,922,1293,357,1137,1143,832],
  .add 1502 [50,22,48,184,13] [1485,1479,1376,1443,710,599,1254,1490,581,1459,994,563,1209,1289,991,1491,709,968,652,946,1489,671,925,690,903,1495,1123,881,899,1465,815,1497,880,857,835,813,1499,1501,168,407,922,945],
  .add 1503 [41,45,500,51,61,22,13] [1123,350,899,922],
  .add 1504 [45,6,500,51,61,22,48,166,13] [1503,1309,923,581,1459,1306,901,563,1135,561,544,507,580,525,465,876,878,899,855,922,833,1293,168,1103,812,721,790,1143,1251,832],
  .add 1505 [6,522,22,48,184,13] [1502,1095,1479,1443,1220,597,710,599,945,615,581,1459,1504,563,1209,1289,1491,709,690,671,652,1136,1469],
  .add 1506 [522,22,48,184,13] [1505,1502,1479,1443,1206,1271,1220,710,599,945,111,232,581,1459,923,1306,489,563,1209,1289,96,901,561,507,1491,544,709,580,526,525,509,465,491,878,481,856,88,97,834,711,652,812,723,671,790,1096,690,810,1449,832,899,854,876],
  .add 1507 [22,48,184,13] [1502,1506,1095,1479,1376,1443,1220,597,710,599,615,1254,1459,994,991,969,968,947,1270,1490,310,1281,580,1291,1136,711,561,723,1306,745,350,332,111,1122,924,767,481,901,129,878,790,855,812,833],
  .add 1508 [48,184,13] [1095,1507,1443,597,1233,599,615,1136,1459,1174],
  .add 1509 [25,132,32,49] [1135,1300,507,544,525],
  .add 1510 [47,398,29,289,34,17,23,13] [1287,1281,1304,723,179,746,815,769,792],
  .add 1511 [61,217,41,17,9,23,49,13] [1254,126,156,1252,399,1269,183,1275,1213,1247,994,711,709,991,722,690,969,1143,671,948,832,652,926,904,882,1465,1510,968,946,924,902,880,858,836,1378,945,922,900,878,856,855,1144,834,455,768,811,789],
  .add 1512 [23,184,13] [1213,1288,1233,1508,1443,599,580,562,545,1509,527,1079,506,508,481,525,489,544,1363,1269,651,1511,710,707,688,670,669,652,1260],
  .add 1513 [522,45,29,80,184,13] [1213,489,490,1135,1508,1443,1235,481,506,1277,1261,599,525,580,562,544,1272,1446,1492,1109,1206,1271,876,721,899,1488,922,403,945],
  .add 1514 [47,333,376,45,29,41,49] [415,332,769,792],
  .add 1515 [7,50,45,29,80,184,13] [1204,1206,1271,1213,489,490,1135,1513,1508,1376,1247,599,1277,481,506,1261,319,993,580,88,525,971,562,711,950,544,723,928,1272,746,905,768,882,789,1465,811,815,834,1514,856,970,968,878,991,901,994,924,185,947,769,403,792],
  .add 1516 [524,503,34,42,6,50,29,17,184,13] [948,947,1508,1512,1247,926,1268,334,903,1416],
  .add 1517 [34,42,6,50,14,29,17,184,13] [1307,788,1239,1508,1512,1247,811,993,833,971,855,950,878,928,901,905,924,882,1516,1465,969,970,815,991,1281,1224,792,994,711,769,327,723,746],
  .add 1518 [35,523,29,41,49,13] [332,185,1301,968,994,991],
  .add 1519 [50,45,29,80,184,13] [1515,1213,489,490,1135,1513,1508,1376,1443,1247,1277,481,506,993,599,1279,525,580,562,544,1272,1518,1517,415,403,968,970,991,947,994,924,345,327,901,721,878,744,855,767,833,789,811],
  .add 1520 [29,268,80,184,13] [489,490,1135,1508,1512,1376,1443,1247,1277,481,506,993,599,1279,1260,525,580,1363,562,651,544,669,1272,688,1519,1513,1220,455,436,1518,968,970,991,947,994,924,345,327,901,721,878,1143,744,855,767,833,832,812,1251,790],
  .add 1521 [268,80,184,13] [1520,489,490,1135,1508,1443,1277,481,506,1279,1372,525,1219,1363,688,652,670],
  .add 1522 [6,395,524,14,61,17,22,30] [833,948,855,926,878,903,901,880,924,857,947,834,478],
  .add 1523 [80,184,13] [489,490,1135,1521,1508,1512,1376,1443,1247,481,506,1277,599,1279,525,580,562,544,1269,707,710,1254,1275,1458,994,899,991,922,1452,969,968,1428,1456,224,449,813,1307,790,788,767,811,1522,1206,1246,721,744],
  .add 1524 [39,374,289,61,41,9,13] [178,790,1496,768],
  .add 1525 [7,50,61,9,184,13] [1204,1206,1271,88,1254,1275,1262,1508,1512,1523,599,711,994,1214,1261,1247,508,580,723,991,526,562,745,969,544,766,948,787,926,809,903,832,880,854,858,876,836,899,813,922,1524,945,968,129,449,790,767],
  .add 1526 [50,61,9,184,13] [1525,1254,1275,1262,1263,1508,1512,1523,994,599,1214,1261,1247,508,991,580,1492,969,562,968,948,545,129,449,926,527,903,241,160,880,711,857,723,835,745,813,767,790],
  .add 1527 [61,9,184,13] [1254,1275,1526,1262,1263,1508,1512,1523,994,1220,599,1214,1261,1247,508,991,580,526,969,562,947,545,544,924,527,111,901,1309,878,876,855,899,833,922,812,945,968,129,449,241,160,790,711,767,723,745],
  .add 1528 [250,217,9] [670,651,652,669,1260],
  .add 1529 [51,9,184,13] [1508,1512,1523,1527,1376,1443,1214,1261,507,508,710,599,526,580,1363,562,1528,545,544,527,1269,707,688,1219,436,1001,1372,1446,1241,968,994,991],
  .add 1530 [522,9,184,13] [946,1529,1508,1512,1523,1527,1443,1214,1261,1247,507,508,710,599,924,526,580,901,1363,562,1528,545,544,527,1269,707,688,1219,1109,1001,1372,876,1492,878,899,1206,1271,319,856,721,834,744,811,1129],
  .add 1531 [9,184,13] [1529,1530,1508,1512,1523,1527,1376,1443,1214,1261,1247,507,508,710,993,599,526,971,580,1363,950,562,1528,928,545,544,905,527,1269,707,688,1219,1001,1372,882,1241,1518,1465,994,815,991,969,968,948,129,1514,1281,1224,926,711,903,723,880,745,746,767,1246,790,857,813,835],
  .add 1532 [47,45,184,13] [1270,1305,1531,1443,481,599,1124,580],
  .add 1533 [148,65,49] [562,1086,1124,544,1300],
  .add 1534 [6,42,522,14,50,184,13] [1309,946,1508,1512,1247,876,924,899,901,922,878,945,855,1268,1031],
  .add 1535 [42,522,14,50,184,13] [1534,1508,1512,1247,1206,1271,721,1488],
  .add 1536 [7,43,184,13] [1204,1508,1531,599,481,581,1533,564,579,580,1156,1228,109,546,1079,96,1157,710],
  .add 1537 [522,14,50,184,13] [946,1535,1508,1512,1531,1443,1247,924,1536,481,599,901,1309,1533,581,878,876,579,580,1156,564,855,899,1228,833,922,546,811,945,1079,789,1268,768,746,1142,1157,710,414,711,722,723,744,1245,766,832,787,809],
  .add 1538 [14,50,46,184,13] [1537,1508,1512,1531,1376,1443,1247,968,481,993,599,991,1533,970,581,994,579,580,1156,948,564,1254,185,1228,926,710,1307,546,903,787,1079,880,809,1157,306,832,1138,769,1142,947,924,901,878,855,1144,1267,711],
  .add 1539 [63,311,376,34,15,184,13] [1254,1257,1508,1531,710,599,327,481,581,746,1533,564,769,579,580,1156,792,1228,1210,546,1157,1079],
  .add 1540 [29,522,353,376,34,15,50,184,13] [1210,946,1508,1512,1247,790,924,813,901,835,879,858,857,836,1271],
  .add 1541 [50,45,184,13] [1213,1532,1508,1531,1376,1443,1247,1538,481,993,599,154,246,1533,970,581,711,579,580,1156,948,564,723,1228,174,926,546,745,903,1079,767,881,1465,815,1539,994,991,968,946,1540,924,1157,901,710,879,206,858,790,813,835,836,857,1271],
  .add 1542 [395,436,13] [833,856,855,834,1271],
  .add 1543 [7,45,184,13] [1204,1206,1271,1536,1213,1532,1541,1508,1531,1376,599,721,1220,455,1247,481,581,1533,564,579,580,1156,1228,438,546,994,1079,991,1157,968,710,945,232,922,491,899,509,527,465,876,854,832,810,1143,788,1096,766,723,744,711,320],
  .add 1544 [45,184,13] [1213,1532,1541,1543,1508,1531,1376,1443,1220,1309,1247,481,599,1533,580,438,994,991,968,945,922,899,877,876,855,1542,154,246,174,812,711,721,1143,723,832,745,1251,767,790],
  .add 1545 [456,435,184,13] [877,876,1508,1531,1544,1443,1542,481,599,1533,581,579,580,564,597,1089,1228,180,174,615,690,546,1307,633,1079,651,171,1147,671,710,652,206,1291,788,811],
  .add 1546 [6,184,13] [1309,1508,1512,1531,1544,1376,1443,1545,1247,481,993,599,899,1533,581,922,579,580,564,597,1089,1270,1228,180,615,690,970,546,633,948,1079,651,926,171,1147,903,671,710,881,652,1254,1465,994,991,968,945,1220,1142,1538,815,768,174,1540],
  .add 1547 [184,13] [1508,1512,1531,1544,1546,1376,1443,481,1206,599,1533,721,581,579,580,564,597,1089,1270,1228,180,615,690,546,633,1079,651,171,1147,671,710,652,1254,455,319,994,1538,744,991,174,968,1474],
  .add 1548 [23,235,49,35,29,13] [1213,670,382,688,710,708,707,690,336,671],
  .add 1549 [44,286,235,29,13] [708,670,690,688,671,707,336],
  .add 1550 [37,24,45,49,40,29,13] [1435,1260,336,1547,481,1164,617,1079,1202,546,564],
  .add 1551 [286,20,49,35,29,15,13] [708,174,1272,1443,1547,691,617,635,653,1549,194,1550,673,671,655,1164,637,458,619,481,601,1079,582,546,564],
  .add 1552 [36,254,65,20,49,56,40,29,13] [673,1443,1547,655,617,637,635,619,653,601,671,582,1164,564,1289,546,1079],
  .add 1553 [49,35,29,15,7,13] [174,1272,1204,94,1547,1551,617,710,1275,173,481,692,490,1086,1552,544,336,1258,1018,1164,1202],
  .add 1554 [37,48,40,29,7,13] [1209,1435,336,1258,1508,506,1164,525,617,1202,544,563],
  .add 1555 [252,36,48,29,15,13] [671,1508,1272,1443,653,617,1202,635,563,1232,1161,544,481,526,490,508],
  .add 1556 [44,16,24,253,36,48,56,40,15,4] [692,489,690,673,508,708,709,655,526,710,638,544,1275,621,563,481,603,582,491,601,510,620,1340]
]

private def lrat_Z32_A_c7 : List LRATStep := [
  .add 1557 [35,29,15,7,13] [1553,174,1272,1204,1554,1555,1164,1289,107,1556,184,1341,710,691,708],
  .add 1558 [45,48,461,53,40,29,13] [1213,184,903,70,1289,1376,710,993,708,971,691,1341,1235,1278,926,949],
  .add 1559 [48,461,253,36,29,15,13] [902,1164,1272,1376,1443,1289,1558,690,708,1089,710,1556,1254,1278,1292,994,924,991,947,969],
  .add 1560 [44,503,49,253,36,40,29,13] [692,690,1164,1376,708,1089,458,710,481,1254,1552,994,1299,991,947,969],
  .add 1561 [253,36,34,29,311,15,50,13] [1164,1272,1215,1210,1376,746,993,769,971,792,815,1465,881,902,1559,1247,458,924,481,1560,1213,184,437,903,710,926,708,949,691,1299,1552],
  .add 1562 [36,34,29,311,15,50,13] [1561,1272,1443,1547,1555,671,617,653,1202,635,564,1232,546,481,1079,257,214,527,491,509],
  .add 1563 [29,15,50,7,13] [1272,1204,1206,1231,1557,1547,711,617,723,1562,1209,1260,336,1554,481,1164,1079,1202,546,564],
  .add 1564 [252,28,15,7,13] [672,1441,654,1547,636,617,619,634,635,601,652,1232,583,671,481,1209,1258,1242,490,508,527,546,564,565,1344],
  .add 1565 [21,37,49,15,50,7,13] [169,175,1247,94,1299,1206,1231,1376,1564,710,711,993,689,708,723,971,707,690,745,949,1215,1213,767,926,746,903,789,769,881,811,1465,1542,815,877,792,899,1222,426,922,994,945,991,968],
  .add 1566 [53,151,20,37,49,253,28,13] [1328,468,1435,656,710,637,708,619,690,601,437,582],
  .add 1567 [65,20,37,40,49,253,28,7,13] [490,1209,1435,689,1258,1079,546,564,1566,709,707,691,710,674,656,637,619,601,1016,583,182,566,491,548,510,529],
  .add 1568 [37,40,49,15,50,7,13] [1565,1563,1547,1564,617,1567,635,481,1275,1005,710,708],
  .add 1569 [20,36,40,49,28,15,13] [675,1441,1547,656,617,637,635,619,654,601,673,691,708,709,1089,710,1289,582,1275,564,481,546,1079],
  .add 1570 [355,376,480,21,50,58] [791,792,813,1283,836,901,858,879],
  .add 1571 [61,38,34,21,30,15,50,7,13] [1254,1563,1206,1271,1564,1231,1376,994,711,991,723,969,745,947,767,924,789,902,811,881,1542,1465,877,815,1570,769,746,1215,1246,709,968,690,1486,1213,899],
  .add 1572 [40,49,15,50,7,13] [1568,1247,1563,1204,1564,1569,689,1299,94,1232,1571,481,710,708,707,691,1289,673,1079,654,546,1344,564],
  .add 1573 [49,15,50,7,13] [1572,1563,1547,1269,266,1242,617,709,635,691,654,673],
  .add 1574 [20,36,48,28,13] [675,1441,1547,656,617,637,635,619,654,601,673,691,709,1089,1289,1311,1269,582,544,563],
  .add 1575 [271,40,36,15,50,7,13] [708,709,675,1563,1573,1204,710,1289,656,1574,1275,638,481,621,603,1340,510,491,1278,1292,107,1571],
  .add 1576 [40,36,15,50,7,13] [1575,1563,1573,1204,1564,691,690,1574,673,1232,1284,654,481,636,490,619,508,601,1006],
  .add 1577 [36,15,50,7,13] [1576,1563,1573,1564,1269,1574,709,1302,690],
  .add 1578 [21,32,40,37,48,253,15,13] [1232,1209,1435,175,689,481,710,490,708,707,508,691,1360,690,1341,527,621,182,546,603,584,565],
  .add 1579 [286,20,151,40,37,48,253,28,13] [708,1209,1435,689,691,690,707,674,1341,656,182,637,582,619,601],
  .add 1580 [15,50,7,13] [1563,1573,1577,1204,1564,1258,1209,1242,1578,506,525,544,563,1579,710,468,1275,709,481,691,690,490,674,508,656,1315],
  .add 1581 [20,151,28,40,37,48,13] [1441,1209,1547,617,635,654,672,1579,710,468,709,691,690,1005,674,481,656,490,1315,508],
  .add 1582 [253,286,32,40,37,48,13] [689,708,707,1209,1435,691,1360,690,1341,621,1219,182,603,481,584,490,565,508,546,527],
  .add 1583 [37,48,7,13] [1209,1435,1242,1258,1554,506,525,544,563,1581,175,710,1582,672,654,636,619,601,583,582,565,182,546,489,527,508],
  .add 1584 [252,24,40,36,48,13] [671,1443,1547,653,617,635,634,652,1202,563,544,526,508,489,490,116,481],
  .add 1585 [47,374,34,17,7,13] [1246,224,790,1206,767,721,744],
  .add 1586 [24,286,40,48,50,7,13] [708,1583,1580,1204,1206,1271,1376,691,1584,721,993,689,690,971,707,1213,1341,1235,1278,107,949,1143,926,832,903,854,880,876,858,899,836,922,813,945,791,1585,968,769,991,994,228,1267,746,711,723],
  .add 1587 [286,40,48,50,7,13] [1586,1095,1583,1204,1547,1289,597,617,707,615,689,632,671,1157,653,1161,635],
  .add 1588 [45,25,61,36,48,13] [1284,184,1574],
  .add 1589 [25,61,40,36,48,13] [1289,1588,1547,709,690,617,671,634,653,652,635,1161],
  .add 1590 [17,21,116,53,24,61,50,7,13] [107,116,1278,1292,1254,1580,1206,329,1376,481,994,721,744,490,991,767,508,969,789,527,947,811,1233,924,1542,901,878],
  .add 1591 [44,40,48,50,7,13] [692,1583,1587,1204,673,710,655,1589,638,1584,621,690,603,709,1089,584,1311,1340,565,544,510,546,563,582,601,619,636,637,654,1590,489,491,508,481,527,340],
  .add 1592 [53,40,48,50,7,13] [1328,1289,1591,1583,1587,1204,710,1230,184,1574,656,638,621,603,584,1340,565,510,546,1590,489,491,508,481,527,132],
  .add 1593 [40,48,50,7,13] [1591,1592,1583,1587,1204,709,710,691,1589,184,673,1574,654,636,619,601,1006,508,489,490,116,481],
  .add 1594 [21,52,41,251] [1212,1302,688,710,707],
  .add 1595 [48,50,7,13] [1583,1593,1547,1269,617,634,651,669,1594,1574,635,1164,653,671],
  .add 1596 [41,219,7,13] [1269,653,1242,709,671,691,1164,673,654],
  .add 1597 [36,52,219,13] [709,653,691,671,673,1164,654],
  .add 1598 [28,52,20,49,7,13] [709,1547,617,635,654,1597,1596,672,1005,1567,481],
  .add 1599 [52,20,49,7,13] [709,1598,1204,1547,1164,617,1202,635,564,1597,1596,546,1209,1005,1079,481],
  .add 1600 [37,20,49,7,13] [1242,1599,1547,468,336,617,710,635,708,654,1005,672,481,1567],
  .add 1601 [28,36,53,40,20,49,13] [1441,675,1289,1547,656,617,637,635,619,654,601,673,691,692,1089,582,564,546,1079,481,132,130,527,489,508],
  .add 1602 [271,65,29,36,40,20,49,13] [708,1089,1552,710,692,184],
  .add 1603 [20,49,7,13] [1599,1600,1547,1269,1601,617,458,635,481,653,1602,671,691,690,1552,437],
  .add 1604 [45,459,353,38,30,49,14,50,58,546] [1213,901,971,924,949,947,926,970,903,426,880,790,858,813,836],
  .add 1605 [29,36,53,50,7,13] [70,1289,1269,1580,1595,1206,1271,1603,1376,1547,1247,458,319,721,1299,94,993,617,481,744,767,971,1079,789,949,546,811,926,564,1542,904,1202,1344,878,882,653,1604,1465,1549,1560,815,710,924,901,1570,156,769,711,746,723],
  .add 1606 [44,28,36,24,21,49,13] [692,1441,266,1547,673,617,654,634,1344,652,564,671,546,690,1079,708,481,710,273],
  .add 1607 [47,374,45,34,49,309,7] [426,1246,790,744,767],
  .add 1608 [45,50,7,13] [1213,1595,1376,1247,1206,1271,1603,1580,993,721,1299,94,971,1143,949,832,926,854,903,876,880,899,858,922,836,945,813,791,1607,769,968,991,994,1267,327,711,746,723],
  .add 1609 [36,53,50,7,13] [1605,1289,1595,1608,1603,1606],
  .add 1610 [53,50,7,13] [1289,1269,1609,1595,1608,1204,1603,169,1258,468,710,708,690,672,654,1344,564,546,1079,527,481,508,116,489],
  .add 1611 [37,52,44,21,13] [169,175,1547,710,617,707,634,688,652,670],
  .add 1612 [50,7,13] [1595,1608,1610,1204,1547,1603,266,709,1611,617,690,1597,634,671,1344,651,652,564,669,546,688,707,710,273,481,1079,214,257,491,527,509],
  .add 1613 [36,44,28,49,21,13] [1606,1547,1289,617,709,634,690,652,671],
  .add 1614 [44,49,21,7,13] [1299,1285,1206,1271,1612,94,1376,721,455,1143,993,1613,832,1611,1273,1225,854,445,876,970,899,947,922,924,945,901,968,878,991,1542,994,812,1222,327,790,744,767],
  .add 1615 [14,49,21,7,13] [1299,1285,1614,1206,1271,1612,94,1376,1213,436,721,1143,993,970,832,947,854,924,876,901,899,878,922,1542,945,812,968,791,991,769,994,1267,327,711,746,723],
  .add 1616 [49,21,7,13] [266,1299,1285,1614,1615,1204,1206,1271,1612,94,1376,1213,1284,436,1273,1231,1232,103,993,970,711,481,947,723,1079,924,546,901,564,879,1344,858,1597,836,1215,814,746,792,769],
  .add 1617 [15,27,21,7,13] [1580,1232,1291,1215,1616,1204,1273,481,1564,709,1597,490,690,636,1302,1284,619,508,601,1006],
  .add 1618 [27,42,34,21,7,13] [1268,1246,1617,1616,1206,1612,1376,1583,1238,324,993,711,970,723,947,745,924,767,790,812,1542,878,900,901,922,1213,256,945,968,991,994,1254,425,710,1584,708,690],
  .add 1619 [40,24,44,48,7,13] [692,1583,1204,1612,673,1584,655,690,638,708,709,1089,621,710,603,232,584,1340,489,565,510,508,546,491,527,481,132],
  .add 1620 [41,251,21,13] [1269,1594],
  .add 1621 [44,21,7,13] [1616,1547,1583,617,634,651,669,1620,1619,1589,1147,710],
  .add 1622 [286,481,269,24,45,40,48,51,13] [708,707,1220,1376,1443,691,993,1341,1235,179,924,970,947],
  .add 1623 [481,21,7,13] [923,1616,1621,1204,1612,1583,1376,1302,1284,1220,675,1584,945,689,1622,710,1254,232,184,994,489,656,991,508,638,969,968,1006,621,947,1270,601,603,924,584,619,565,636,546,1597,528,1000,510],
  .add 1624 [42,34,21,7,13] [1618,1621,1623,1206,1271,1213,901,721,879,744,858,767,836,790,814,812,792,1542,769,878,746,1231,723,711],
  .add 1625 [34,21,7,13] [1624,1616,1621,1623,1204,1206,1271,1612,1583,1376,1222,103,1283,272,1303,1302,1284,901,721,1220,675,994,878,1143,991,1542,832,812,854,791,876,769,899,746,723,711,1208,88,922,481,945,1428,491,968,510,1224,528,656,546,638,565,621,584,603],
  .add 1626 [65,21,7,13] [490,1616,1621,1625,1204,1583,1302,1284,675,508,1006,601,619,636,1597,107,491,1341,510,691,1340,708,603,710,621,184,638,656],
  .add 1627 [21,7,13] [1616,1621,1625,1626,1204,1612,1583,1302,1284,388,481,675,120,97,116,656,489,638,508,621,527,603,546,584,565],
  .add 1628 [7,13] [1204,1612,1627,1547,1603,617,1583,635,1574,1597,1596,97,1289,1311,1619,481,544,173,490,563,710,508,708,691,673,655,637,619,601,583,582,565,469,546,527],
  .add 1629 [99,168,29,40,48,13] [526,583,1443,1547,544,565,617,563,546,1202,582,527,1164,469],
  .add 1630 [168,29,40,24,48,219,13] [1629,508,489,490,481,1279,1260,582,1597,563,1311,544],
  .add 1631 [29,40,24,48,20,13] [1443,1547,617,635,1630,601,619,637,655,672,1164,336,673,691,692,708,173,710],
  .add 1632 [40,24,48,20,13] [1631,1547,1574,1581,617,563,635,544,526,1311,508,709,490,1005,481],
  .add 1633 [28,24,48,20,13] [1441,1574,1459,1632,1547,1269,617,709,635,691,1005,654,674,481,672,656,1193,690,637,707,362,619,710,601,399,583,491,565,510,547,529],
  .add 1634 [24,48,20,13] [1632,1633,1443,1547,1269,1164,617,1202,635,563,1597,545,1260,331,481,527,490,508],
  .add 1635 [25,219,13] [1209,1289,1597],
  .add 1636 [41,52,20,13] [709,1547,617,635,653,1597,1635,670,1005,1634,481,1228,391,690,688,672,707,655,654,710,637,331,399,619,491,1115,510,529]
]

private def lrat_Z32_A_c8 : List LRATStep := [
  .add 1637 [29,52,20,13] [1164,709,1636,1443,1547,617,635,1202,1597,1635,564,1005,1634,546,481,1079],
  .add 1638 [52,20,13] [709,1636,1637,1443,1547,691,617,674,635,656,1597,1635,637,1005,1634,619,481,1079,601,546,583,564,566,582,548,182,371,529,491,510],
  .add 1639 [28,20,13] [1638,1547,1289,1269,617,1634,635,1601,654,468,672,710,1566,708,564,1005,546,481,1079],
  .add 1640 [20,13] [1638,1639,1547,1289,1269,336,617,1634,635,458,653,481,671,1602,691,690,1552,437],
  .add 1641 [51,17,22,49,29,13] [1220,1291,179,1239,1247,455,1640,993,1309,970,876,947,899,924,922,901,1428,878,991,1542,855,994,812,185,1222,327,1307,788,790,810,767,832,744,1422],
  .add 1642 [436,26,34,50,13] [1542,1307,811,1628,787,789,855,809,767,832,744,1422],
  .add 1643 [26,458,34,50,45,49,13] [1642,879,1628,878,857,154,246,835,711,813,723,791,746,769],
  .add 1644 [458,34,50,17,45,49,53,13] [879,1643,1307,1278,1235,1213,1376,1628,857,1215,228,1309,1007,876,994,899,991,922,968,945],
  .add 1645 [34,50,17,45,49,53,13] [1644,1278,1235,1213,1376,1628,901,993,924,971,947,949,969,970,926,991,1229,224,903,994,1416,327],
  .add 1646 [14,544,50,45,38,30,49,53,6] [969,1213,1309,947,876,924,899,901,922,878,945,855,968,1229,426,832,1308,809],
  .add 1647 [17,45,49,29,53,13] [1278,1235,1213,1239,1628,1641,1645,470,994,991,969,1646,947,154,1215,246,1210,924,711,901,723,879,746,857,768,835,790,813],
  .add 1648 [50,544,45,38,30,49,29,53,6] [969,1646,1213,947,154,1215,246,1210,924,711,901,723,879,746,857,768,835,790,813],
  .add 1649 [270,49,29,53,13] [1360,1247,1226,458,1376,1443,1547,1628,1640,1289,621,481,617,1309,1299,180,1079,603,546,584,564,566,1202,548,690,1213,1647,491,510,529,1241,994,991,1648,1291,445,876,968,899,945,922],
  .add 1650 [51,49,29,53,13] [1220,1291,445,453,455,1247,1649,1226,458,1443,1640,1289,1309,708,481,1079,876,710,546,1254,564,994,1344,991,653,968,945,922,900,899,878,1548,286,156,1283,1542,711,812,723,790,745,767],
  .add 1651 [23,374,61,49,53,21] [382,286,156,1283,790,711,767,723,745],
  .add 1652 [14,49,29,53,13] [1226,458,1649,1650,1376,1443,1547,1628,1640,1289,336,1247,481,708,617,1309,1299,1079,710,876,546,1254,184,564,994,1202,991,1560,924,902,880,857,835,813,1651,899,901,922,878,945,855,968,1229,1224,1281,832,711,809,723,787,745,766],
  .add 1653 [22,395,457,480,544,38,30,53,6] [899,901,922,879,945,857,968,834,1229],
  .add 1654 [49,29,53,13] [1652,203,1226,458,1649,1650,1210,1376,1443,1547,1628,1640,1289,336,1247,1215,721,481,708,617,1299,1079,1031,744,710,546,855,766,1254,184,564,877,788,994,1202,811,991,1560,924,1653,382,156,1562,711,723],
  .add 1655 [80,13] [489,490,1640,481,116],
  .add 1656 [205,29,13] [638,1360,1640,655,708,169,673,710,692,184],
  .add 1657 [47,50,29,53,13] [1229,1224,1281,1270,1656,1269,1654,1289,1376,1443,1628,1655,711,621,508,723,603,745,584,1340,766,565,510,787,546,809,527,832,1233,1241,132,855,994,481,877,991,491,969,1278,1292,224,947,788,924,811,1653],
  .add 1658 [50,29,53,13] [1657,1656,1269,1654,1289,1376,1443,1628,1640,1655,621,508,1309,1216,603,584,1340,565,510,546,527,1233,1241,132,994,481,991,491,968,1278,1292,945,922,899,877,876,855,1215,1210,1031],
  .add 1659 [29,53,13] [1656,1658,1269,1654,1289,1376,1443,1628,1640,1655,621,1291,508,1309,1216,603,876,584,1340,565,510,546,1000,527,1233,1241,132,899,994,481,922,991,491,1428],
  .add 1660 [501,544,51,53,13] [1428,1220,1328,1269,1289,1659,1443,1655,945,508,656,968,638,445,1270,621,603,584,1340,565,510,546,491,527,481,132],
  .add 1661 [101,15,51,53,13] [528,1244,1291,1328,1443,1640,546,656,564,638,621,603,1340,180,1344,584,1012,566,691,548,708,529,710,465],
  .add 1662 [456,51,53,13] [877,1289,1628,1640,855,1542,1309,812,876,791,1215,1661,1232,510,481,491,141,166,711,723,1096,746,810,768,769,832,790,379],
  .add 1663 [31,51,53,13] [1247,1000,1328,1269,1289,1659,1443,510,656,1340,638,603,621],
  .add 1664 [23,51,53,13] [1213,1288,1233,1225,1328,1269,1289,1659,1443,1640,1655,1613,508,656,527,638,546,621,565,603,584],
  .add 1665 [153,63,51,170,28,4] [583,584,601,1089,438,619,690,636,672,654],
  .add 1666 [48,51,53,13] [1328,1269,1289,1659,1662,1663,1664,1376,1443,1655,656,508,1311,899,638,544,922,621,563,1660,603,991,994,1254,1665,710,565,708,546,691,527,469,1295,582,673,601,654,619,636],
  .add 1667 [116,49,53,13] [1289,1655,508,1079,527,481,132],
  .add 1668 [51,53,13] [1666,445,453,1662,1664,1220,1269,1659,1663,1443,1640,1667,993,899,546,970,922,564,947,1660,1344,924,991,654,901,994,1254,1222,262,327,710,708,691,1012,673,878,457,1542,711,812,722,790,744,767],
  .add 1669 [63,49,53,13] [1254,1257,185,1667,1328,1269,1289,1659,1668,1640,710,546,656,180,708,564,638,691,1344,621,654,603,672,673,584,690,1219,1295,566,1645,481,548,491,529,510],
  .add 1670 [45,49,53,13] [1213,1247,1669,1668,1376,1628,1640,994,1299,991,969,1646,947,1215,154,246,924,711,723,746,768,789,811,1542,1653,877],
  .add 1671 [49,53,13] [1667,1670,1269,1659,1443,1640,546,1613,564,468,1344,710,654,708,672,690],
  .add 1672 [456,33,61,50,53,6] [877,1309,855,876,1215,372,1031],
  .add 1673 [271,53,13] [708,1089,1289,1668,1376,1443,1628,1655,1328,1269,1659,1671,710,508,656,1254,638,994,621,991,603,969,584,1340,565,510,546,527,1672,1233,132,899,481,491,1278,1292,947,922,924,945,1653,968,811,224,241,160,788,711,766,723,745],
  .add 1674 [61,53,13] [468,1289,1673,1443,1547,1655,1269,1659,1671,1311,1584,691,617,508,544,690,673,1341,563,1330,654,601,636,619],
  .add 1675 [56,53,13] [1289,1668,1673,1376,1443,1628,1655,1269,1659,1671,1311,691,1360,508,544,621,563,603,582,584,1340,601,565,510,619,546,636,527,654,1233,132,673,481,1295,491,994,1278,1292,1430,991,899,969,922,947,945,924,968,1653,224,1296,217,811,788,721,744,766],
  .add 1676 [53,13] [1289,1673,1674,1675,1443,1655,1269,1659,1671,691,710,469,508,527,546,565,583,601,619,636,654,672,673,1582],
  .add 1677 [237,13] [672,1640,1676,689,709,707,691,710,673,175],
  .add 1678 [37,57,13] [1209,1435,1294,371,1547,1640,1676,617,175,1611,180,710,1302,1314,1582],
  .add 1679 [57,13] [1089,1678,1443,1547,1640,1655,1676,1597,617,180,1216,636,634,619,651,652,601,669,671,1620,690,1284,1006,508],
  .add 1680 [98,36,13] [509,1547,1640,1655,1676,1679,617,507,508,1597,634,167,1284,636,651,491,619,669,1147,481,1620,710,1214,375,1162],
  .add 1681 [25,36,13] [1289,1635,1680,1443,1547,1640,1679,709,636,617,1284,619,634,690,601,651,671,582,669,652,564,1620,257,546,527],
  .add 1682 [36,13] [1680,1681,1443,1547,1640,1676,1679,526,617,1597,634,636,651,619,669,601,1620,582,544,564,563,546,1079,527,481,120,273,688,710,707],
  .add 1683 [13] [1443,1547,1640,1676,1677,1679,1682,617,1209,169,175,1611,1219,654,710,1302,481,636,707,619,689,601,1314,582,1079,564,546],
  .add 1684 [45,24,49,21,37] [1683,1302,259,395,1219,710,481,1079,1085,546,261,437,564,1073,707,581,1014,599,618],
  .add 1685 [28,167,286,44] [1683,598,708,690,616,672,1198,654,599,636,618],
  .add 1686 [169,286,21,37] [1683,600,708,618,1360,1014,620,707,601,271],
  .add 1687 [56,168,286,149,40,44,24,49,37] [580,582,1685,564,1260,546,481,1079],
  .add 1688 [286,149,40,24,49,21,37] [1686,1684,1687,1216,1261,1685,481,581,1079,564,546],
  .add 1689 [57,167,61,44,49,21] [1683,1089,1216,1256,690,599,672,618,654,636],
  .add 1690 [28,169,44,21,37] [1683,600,692,618,674,636,656,654,638,672,620,690,601,709,1032],
  .add 1691 [5,40,32,24,49,21,37] [1683,1204,1257,80,506,1684,1285,1299,994,709,525,1360,544,620,562,602,1688,710,1263,1256,1252,481,584,991,490,566,969,1018,548,947,582,529,924,1690,510,902,491,881,1021,859,1025,837,968,267,1296,217,1224,815,711,723,746,768,789,811,1023,901,1283,382,792,769],
  .add 1692 [397,6,17,460,37] [835,881,857,859,880,836,198],
  .add 1693 [14,22,6,50,17,29,544,61,38,30,37] [1309,969,876,1522,899,811,922,789,945,768,968,1296,217,1224,746,711,723],
  .add 1694 [6,50,17,53,29,61,49,21,37] [1278,1292,1239,1254,994,991,969,947,924,902,1692,813,1651,1693,901,198,1210,203,1215,879,721,744,857,766,834,788,811],
  .add 1695 [15,310,7,53,49] [203,723,1231,711],
  .add 1696 [50,17,53,29,61,49,21,37] [1694,107,1278,1292,1239,1254,329,1259,1307,994,787,991,1140,969,947,924,902,881,860,838,815,1570,769,746,1695,876,880,858,836,813,1651,899,922,945,968,1296,1224,723,711],
  .add 1697 [40,32,24,49,21,37] [1683,1691,506,1684,1285,1299,525,692,544,674,562,1003,1688,603,710,1254,273,1252,994,481,991,490,1018,581,1689,584,582,566,1690,601,548,620,529,1360,510,709,491,1696,1225,455,1019,1309],
  .add 1698 [51,17,41,49,21,37] [1225,1273,267,225,260,1299,1242,993,1309,970,1019,947,991,924,994,901,1222,262,457,242,878,711,855,723,833,745,812,767,790],
  .add 1699 [63,22,17,41,49,21,37] [1222,262,457,242,1698,1285,1299,1242,711,951,723,928,745,905,767,790,813,1692,903,926,949,971,993,1320,1253],
  .add 1700 [55,374,17,41,24,49,21,37] [1286,1239,1252,1211,392,790,391,1221,711,710,768,723,1685,746,580,325,1533,481],
  .add 1701 [395,458,17,6,37] [833,879,855,857,878,834,198],
  .add 1702 [311,544,22,50,17,6,38,30,37] [745,969,1309,766,947,787,924,809,901,1701,811,789,768,746,217,968,945,922,899,877,876,855,198,832],
  .add 1703 [15,56,41,44,24,21] [1272,1212,1232,710,481,1685,1124,580],
  .add 1704 [18,26,47,310,352,286,56,44,24,21] [721,744,723,767,711,265,1224,481,1685,1124,580],
  .add 1705 [22,17,41,24,49,21,37] [1698,1699,391,1221,1703,1212,1285,1299,1242,994,710,1309,992,876,971,899,949,922,926,945,903,1692,813,1700,991,969,1702,968,947,1296,217,924,1704,901,789,1701,811],
  .add 1706 [544,311,42,23,50,17,6,38,30,37] [969,745,947,766,924,788,902,811,1692,1701,813,900,790,922,768,945,746,968,217],
  .add 1707 [566,47,397,545,17,14,286,6,56,44,24,49,21] [992,991,1285,1299,971,1239,949,1685,926,580,904,1533,882,481,859,131,836],
  .add 1708 [63,333,42,50,14,6,49,21] [262,1285,1299,769,951,792,928,815,906,837,884,859,861,882,838,904,1253,926,993,949,971],
  .add 1709 [333,17,41,24,49,21,37] [768,391,1221,1703,1212,1698,1705,1285,1299,1242,284,710,1283,213,711,1708,790,723,994,813,1706,992,1707,1692,970,902,947,924],
  .add 1710 [55,27,17,286,56,44,24,37] [1239,325,1685,481,580,1124],
  .add 1711 [17,41,24,49,21,37] [391,1221,1212,1698,1705,1709,1285,1299,284,1242,710,1283,213,711,723,745,1706,746,217,1710,993,991,970,994,947,262,924,767,902,790,1692,813],
  .add 1712 [32,24,49,21,37] [1684,1697,1212,1228,1711,710,489,1686,508,582,527,564,545,547,562,529,580,510,1685,491,1260,481],
  .add 1713 [395,480,9,14,6,37] [833,902,855,880,878,857,901,834,402],
  .add 1714 [374,523,333,9,566,49,21,37] [791,768,769,790,265,392,968,991],
  .add 1715 [22,333,9,14,33,49,21,37] [1258,1295,1285,1299,1309,994,876,992,899,971,922,949,945,926,1714,903,812,880,1713,857,924,834,947,131,970],
  .add 1716 [333,9,14,165,41,33,49,21,37] [768,1715,1242,1295,1285,1299,1225,402,1283,994,790,992,813,971,836,949,859,926,882,904]
]

private def lrat_Z32_A_c9 : List LRATStep := [
  .add 1717 [23,50,544,27,9,14,6,49,21,37] [402,1283,1287,1285,1299,1308,968,809,945,832,922,855,900,878],
  .add 1718 [22,544,9,14,33,49,21,37] [969,1258,1285,1299,947,1309,924,876,901,899,878,922,855,945,968,368,1296,265,832,721,1143],
  .add 1719 [27,9,14,165,41,33,49,21,37] [325,1242,1295,994,991,1718,1225,1717],
  .add 1720 [23,50,26,310,14,165,41,33,49,21,37] [1683,1283,284,1212,331,1242,1295,1285,1299,1031,711,710,994,855,723,708,878,1098,1296,900,991,968,922,945],
  .add 1721 [55,310,21,37] [1211,1286,723,711],
  .add 1722 [41,24,49,21,37] [391,1212,1228,1711,1712,710,1703,489,1295,331,508,994,1685,526,580,543,1533,560,481,578,1719,1716,746,1721,991,1718,1225,1720],
  .add 1723 [23,374,26,61,49,21,37] [1283,284,790,382,711,767,722,744],
  .add 1724 [47,310,61,33,37] [1296,160,723,711],
  .add 1725 [478,14,24,49,21,37] [900,1722,1712,1277,878,1258,489,855,1309,508,833,876,526,899,544,1225,1283,562,811,1688,788,710,1307,382],
  .add 1726 [50,351,58,14,480,6,21] [787,902,809,880,832,857,855,834,878,811,901,788,1283],
  .add 1727 [14,24,49,21,37] [1722,1725,1285,1299,1712,1277,922,1258,1295,489,945,994,508,526,544,562,1688,710,1252,991,969,968,947,1724,368,924,745,766,1726,1225,1096,901,810,878,832,855],
  .add 1728 [24,49,21,37] [1722,1727,1285,1299,1684,1712,1232,1273,192,1258,1295,481,994,1124,1079,1688,546,710,564,1252,372,581,991,1689,969,582,947,1690,924,1042,902,1723,881,813,859,835,836,857,368,879,968,900,945,922],
  .add 1729 [33,523,6,15,311,42,50,149,286,44,25,37] [1295,296,994,1685,992,580,1250,380,476,970,968,1035,991,1320],
  .add 1730 [59,545,15,49,21,37] [476,1728,1214,1284,268,300,481,991,710,1533,994,580,306,1685],
  .add 1731 [46,6,15,23,50,49,21,37] [972,1283,284,1285,1299,1728,949,711,235,256,926,723,746,904,768,883,790,861,813,835,857,879,900,922,945,968,1730,838,836,815,859,792,881,769,902,262,924,994,947,992,970],
  .add 1732 [6,15,23,50,49,21,37] [1731,1213,1728,1214,1300,1250,300,481,710,1533,1686,580,582,1685,564,296,214,546,491,527,509],
  .add 1733 [49,56,65,21,37] [1728,1300,1533,1284,300,580,710,1685,1686,296,214,582,491,564,509,546,527],
  .add 1734 [148,25,48,65] [1135,561,507,543,1306,525,1122],
  .add 1735 [33,219,167,44,25,37] [296,1685,654,710,672,369,690,709],
  .add 1736 [28,115,167,44,48,56,21,37] [1685,1690,710,582,1212,563,544],
  .add 1737 [25,47,15,21,37] [1683,1135,1250,1237,1305,1232,507,692,481,674,1733,1734,1003,580,603,599,584,618,565,636,1735,525,1736,1272,214,546,491,527,509],
  .add 1738 [117,48,56,21,37] [1683,545,563,582,1686,710,395,1212,692,546,674,565,1003,584,602,603,620,80,1360,709],
  .add 1739 [29,17,58,26,33,47,15,37] [1239,1258,1295,1296,1224,1273,1210,994,711,991,723,969,746,1035,883,861,838,815,792,769,361,346,215,1702],
  .add 1740 [47,15,21,37] [1250,1737,1232,1728,481,1738,490,1124,528,508,580,510,526,527,491,368,192,1739,1736,1302,395,1006,710,1686],
  .add 1741 [45,48,81,21,37] [1302,1284,395,508,710,1006,1686],
  .add 1742 [22,502,331,61,17,42,6,50,37] [925,766,788,903,811,1692,1701,813,901,790,924,767,1293],
  .add 1743 [115,56,33,15,21,37] [543,1258,1295,192,1273,1232,1740,994,481,992,490,1733,970,1741,1738,561,1035,528,580,883,1736,861,1272,1210,296,544,510,563,491,582,198,190,1239,1686,838,721,991,710,815,744,968,792,946,1742,143,215,711,769,723,746],
  .add 1744 [56,33,15,21,37] [1683,1743,1232,526,481,490,1733,508,1741,257,1734,580,1735,1685,636,710,618,72,599],
  .add 1745 [61,184,57,65,21,37] [1212,477,1256,491,599,509,581,526,544,563,1728,300],
  .add 1746 [49,33,15,21,37] [1285,1299,1258,1295,192,1744,1273,1740,380,476,951,1732,994,1307,928,905,992,787,883,970,809,861,947,832,838,924,855,815,877,1570,899,769,922,746,945,1721,968,991],
  .add 1747 [22,33,15,21,37] [1683,1258,1295,192,1744,1746,1273,1232,1740,380,476,994,1089,1216,1236,261,481,1307,992,690,787,970,672,809,947,654,832,925,636,855,903,618,877,881,1745,899,859,710,836,1685,813,581,791,563,769,1186,746,1721,991,968,945,922,237,1208,723,711],
  .add 1748 [33,15,21,37] [1683,1258,1295,192,1744,1746,1747,1273,1232,1740,380,476,994,1089,1216,1236,261,1283,481,1307,992,690,788,970,672,811,1035,654,834,883,636,857,861,618,879,838,1745,900,815,710,792,1685,769,581,746,563,1721,1186,991,235,968,723,945,711,922,1208],
  .add 1749 [56,48,44,15,21,37] [1738,1232,1748,481,527,490,509,508,507,491,214,1734,525,580,1736],
  .add 1750 [48,44,15,21,37] [1683,1749,1232,1748,1089,1216,481,690,490,672,507,654,525,636,1132,618,1685,1745,710],
  .add 1751 [23,26,15,21,37] [1213,1225,1283,1232,1740,1750,481,1285,1299,1728,1732,284,1733,235,94,294,711,476,994,723,992,746,970,769,947,792,924,815,902,838,881,860],
  .add 1752 [49,7,26,15,21,37] [1683,1285,1299,1728,1214,300,1204,94,1258,1751,1273,1740,1284,1509,481,710,972,562,1733,949,579,1216,476,272,926,597,903,616,881,634,860,652,838,670,815,688,792,707,769,1695,746],
  .add 1753 [48,15,21,37] [1750,1232,1741,481,490],
  .add 1754 [26,15,21,37] [1751,1273,1232,1740,1748,1753,481,972,1285,1299,1728,1300,300,1752,1733,949,1284,710,1216,380,476,926,1685,1307,903,581,787,881,564,809,859,546,832,836,527,855,813,509,877,791,491,899,769,190,922,746,945,1721,723,968,711,991,457,994],
  .add 1755 [15,21,37] [1683,1232,1740,1753,1754,481,1728,300,1290,1215,1733,1533,1284,710,707,1216,380,579,688,1307,670,652,634,616,597,1257,1025,994,968,991],
  .add 1756 [58,351,50,416,49,6,21,37] [834,1285,1299,1728,1214,1755,811,481,1726,788,1733,924,392,1250,947,993,970],
  .add 1757 [351,50,22,49,6,21,37] [1285,1299,1728,1214,1300,300,1309,1755,1284,481,710,876,1733,899,1216,1250,922,1685,972,945,581,949,968,564,926,546,903,880,857,1756,268,993,991,970,994,947,1222,1295,924,788,527,901,811,509,1701,491],
  .add 1758 [350,545,49,21,37] [766,1307,745,262,1721,994,991],
  .add 1759 [22,49,6,21,37] [1285,1299,1728,1214,1309,1755,481,876,1733,899,1250,922,945,968,1758,1757,396,305,994,991],
  .add 1760 [49,6,21,37] [1285,1299,1728,1214,1759,1755,481,1225,1283,256,284,235,1733,1031,711,1250,855,723,972,878,746,949,900,768,1708,926,922,790,994,904,945,813,882,968,859,991,836,268],
  .add 1761 [166,24,65,48] [581,1186,563],
  .add 1762 [28,167,27,115,23,48,21,37] [1213,1685,1736,710,287],
  .add 1763 [480,23,55,50,6,21,37] [902,1283,1721,1760,1755,880,745,857,766,835,1726,813,402,268,790,481,1761,768,490,746,508,526,1762,1294,1239,1738,491,528,510],
  .add 1764 [502,481,42,23,311,55,50,6,14] [925,924,904,1240,882,1320,859,277,836,746,813,768,790],
  .add 1765 [58,333,116,56,39,504,42,23,50,48,6,14,37] [768,927,1213,790,906,813,884,836,861,859,838,882,815,904,792,926,769,346,1293,376,527,710,1306,509,561,580,1685,1260,215,481,491],
  .add 1766 [59,100,39,23,55,21,37] [402,268,394,481,510,491],
  .add 1767 [524,23,55,50,6,21,37] [948,1283,1721,1763,1755,1760,1764,947,1236,1738,528,1766,1765,746,256,325,258,481,527,490,508],
  .add 1768 [96] [506,507,1135],
  .add 1769 [32,166,48] [1768,1132,525],
  .add 1770 [55,9,23,6,21,37] [1721,1232,325,1262,1219,1260,402,1225,1283,1767,1760,746,710,1685,1769,1295,994,992,971,970,950,265,769,792,815,838,861,884,906,927,928,949,279],
  .add 1771 [333,354,524,33,9,50,6,14,37] [768,769,789,361,346,811,947,1713,924],
  .add 1772 [30,38,544,479,58,9,50,6,14,21] [969,922,947,945,924,968,1726,265,1307],
  .add 1773 [38,33,9,23,6,21,37] [1295,1232,1225,1283,402,1770,994,1308,991,809,969,832,947,855,925,878,904,900,882,1772,859,346,1208,836,1307,711,813,1726,722,790,923,767,945,744,968,1287],
  .add 1774 [33,9,23,6,21,37] [1295,120,375,1773,1232,1225,1283,402,1770,1260,1760,994,710,1236,361,258,991,1685,1738,580,1307,969,561,1726,948,543,1765,526,746,1432,968,946,924,1208,711,723,235,213,508,489],
  .add 1775 [9,23,6,21,37] [1683,1768,1774,1213,1260,1760,1769,525,1685,1736,710,1089,1256,1005,599,636,618],
  .add 1776 [28,32,65,44,48,21,37] [1768,1690,1769,525,583,1685,1736,565,710,1212,477,546,491,527,509],
  .add 1777 [32,65,44,48,21,37] [1776,490,1294,1738,527,509,508,491,214],
  .add 1778 [38,397,311,544,17,42,23,6,14,37] [969,1225,947,1706,925,1240,904,836,882,859],
  .add 1779 [29,23,6,21,37] [1294,1260,259,1225,1283,1755,1760,1738,481,528,1777,1295,257,994,510,491,1239,143,215,213,991,711,969,723,948,745,767,790,813,1778,258,394,746,1765],
  .add 1780 [544,483,39,23] [969,925,948,946,926,968,279],
  .add 1781 [39,17,23,6,21,37] [213,1213,1755,1775,1760,1283,394,1225,721,481,1777,1295,258,361,994,744,992,767,971,790,950,813,836,859,882,904,1780,991,1721,1767,746,970,769,349,792,928,815,906,838,884,861],
  .add 1782 [27,28,65,23,48,21,37] [256,490,1761,508,1762,526],
  .add 1783 [24,17,28,65,44,48,21,37] [1761,490,1685,508,710,526,477,1736],
  .add 1784 [167,25,28,33,44,37] [1683,1685,1735,710,636,72,618,599],
  .add 1785 [17,23,6,21,37] [1213,213,1781,1283,1225,1775,1779,1755,1760,721,481,1783,1777,1734,1782,1784,1295,744,1031,580,994,766,855,1250,992,878,970,900,1767,991,968,945,923,922,1726,1240],
  .add 1786 [166,23,6,21,37] [1283,1225,1775,1779,1755,1760,481,1769,1782,1761,1295,1031,235,1734,994,855,721,580,992,878,744,1250,1236,970,900,766,1767,991,968,945,923,922,1726,1240],
  .add 1787 [23,6,21,37] [1213,1775,1785,1786,1779,1760,1690,481,491,1685,583,1777,710,565,1784,1212,510,546,528],
  .add 1788 [28,24,65,167,48,21,37] [490,1741,1783,1685,1690,491,710,583,510,1212,565,528,546],
  .add 1789 [31,18,354,26,33,21,37] [1208,346,711,769,723,746],
  .add 1790 [30,351,502,50,544,61,17,29,6,21,37] [924,1787,1755,1726,1693,394],
  .add 1791 [331,502,50,544,17,169,29,6,21,37] [1683,766,1686,1787,710,1742,1790,222,1292,601,709,620,1360],
  .add 1792 [308,50,544,61,17,29,6,21,37] [721,722,1787,1755,220,711,1693,1208],
  .add 1793 [50,26,17,169,29,33,6,21,37] [1686,1239,1295,1787,1755,710,994,991,969,1792,948,744,927,1791,905,946,947,882,968,394,361,859,1432,836,746,813,769,791],
  .add 1794 [39,502,26,61,17,33,6,21,37] [394,361,220,925,1787,1755,721,903,1143,880,832,857,855,834,878,812,901,791,924,1789],
  .add 1795 [26,17,169,82,29,33,6,21,37] [1683,1686,1793,1239,1295,1309,1787,710,267,994,991,968,946,1794,1019,945,1208,346,1292,923,711,709,901,722,1360,1701,744,620,812,767,601,790,222],
  .add 1796 [24,65,167,6,21,37] [1728,1788,490,1309,1787,1755,1294,259,508,1738,1777,526,528,1295,331,544,510,994,563,491,582,1795,1239,1686,313,258,991,710,1693,1019]
]

private def lrat_Z32_A_c10 : List LRATStep := [
  .add 1797 [65,167,6,21,37] [490,1796,1760,1741,1777,296,1784],
  .add 1798 [167,6,21,37] [1683,1768,1797,1760,481,1260,1219,1685,710,375,1263,525,599,1736,618,1089,636,1005],
  .add 1799 [27,41,57,9,6,21,37] [325,1228,1250,1236,1232,1309,1787,1798,876,899,1769,1295,994,991,968,945,923,922,1713,1208,346,260,711,1307,811,789,788,767,1280,745,723],
  .add 1800 [31,26,41,416,33,21,37] [1208,346,260,835,711,813,722,791,744,1789,767,789,790,811,1245,834],
  .add 1801 [41,57,9,6,21,37] [1799,1250,1236,1228,1232,1309,1787,1798,876,899,1769,1295,994,992,970,947,925,903,880,857,1800,922,924,945,1713,901,968,812,878,991,791,855,1721,746,768,1771,789,790,810,1251,832],
  .add 1802 [30,26,57,9,6,21,37] [1250,1236,1801,1232,1261,1309,1787,1798,972,949,876,899,1769,1187,926,922,1295,903,945,994,880,968,992,857,991,970,835,1721,305,746,813,1771,791],
  .add 1803 [26,57,9,6,21,37] [1802,1250,1236,1801,1232,1261,1787,1798,1769,1187,1295,297,237,994,1789,992,792,970,814,947,835,925,857,903,880],
  .add 1804 [57,9,6,21,37] [1250,1236,1801,1803,1232,1261,1309,1787,1798,325,876,899,1769,1187,1295,994,991,968,945,923,922,1713,1208,346,297,237,812,711,723,790,745,767],
  .add 1805 [25,289,374,34,31,37] [297,237,790,723,767,745],
  .add 1806 [31,27,9,130,6,21,37] [1683,1768,325,1217,1232,1804,543,1306,1787,1208,710,1127,526,525,260,711,1295,346,258,994,1307,991,969,947,925,903,880,857,835,813,1805,508,489,1002,217,1528,968,634,945,616,923,597,1713,222,811,788],
  .add 1807 [27,9,130,6,21,37] [1768,325,1806,1232,543,1309,1787,525,876,899,1295,258,922,994,945,991,968,969,368,1296,265,947,721,924,1143,901,832,878,855],
  .add 1808 [544,38,9,21,34,30,6,37] [969,1232,1760,1309,1787,1798,947,876,899,1769,924,922,901,945,878,968,855,368,1296,832,721,1143],
  .add 1809 [38,9,21,34,30,33,37] [1232,1258,1295,1787,1808,994,992,991,971,1721,325,949,746,926,769,903,791,880,812,857,835,834,814,813,1251,792],
  .add 1810 [55,42,98,26,398,21,34,37] [1721,746,769,792,815,225,305,489,508],
  .add 1811 [9,21,34,30,33,37] [1232,1809,1307,1258,1295,1236,258,1299,1787,1798,994,580,992,561,971,543,1306,950,526,390,928,788,905,810,882,859,837,1810,991,969,948,926,903,880,857,835,814,792,769,746,1432,968,946,924,1713,901,812,878,790,855,767,832,744,1422],
  .add 1812 [21,34,30,33,37] [1755,1811,1258,1295,481,1309,1787,1798,1760,994,1761,876,992,1734,899,971,580,922,1250,1236,949,945,926,968,903,991,1286,305,268,711,1338],
  .add 1813 [11,167,47,33,55] [1224,160,1265,1685,710],
  .add 1814 [289,374,460,58,18,55,6,34] [723,791,1338,745,769,767,746,790,1303],
  .add 1815 [148,166,65] [1533,1124,1734],
  .add 1816 [22,58,14,30,33,546,55,38,65,6,34,37] [971,949,1211,926,721,903,1143,880,832,857,855,834,878,812,901,1814,924,711,947,970,1250,1813,580,1815],
  .add 1817 [164,9] [1095,1127,1261],
  .add 1818 [11,55,9,166,132] [1683,1768,1265,1286,1262,1817,545,710,596,708,614,690,633,1528,688,707,467,124,1769,525,527,1509,1261,453,458,544,508,652,1098,1244,489,671,721,1710,1278,457,284,392,1242,744,994,1031,766,992,855,788,971,878,811,949,901,926,924,903,947,880,970,857,1229,834],
  .add 1819 [37,47,311,17,41,49,55,9] [1683,1219,392,1242,399,1760,1817,710,596,708,614,1005,633,635,1528,616,688,1002,597,707,1257,1229,445,378,1278,994,1320,992,904,971,926,949],
  .add 1820 [47,311,17,41,49,55,9] [1683,1819,745,1239,1207,1279,1252,1817,766,710,596,708,614,632,1072,650,690,669,671,688,1002,652,707,634,633,1229,445,378,1278,1244,616,767,597,1204,1257,76,1024,994,790,1772,813,1707],
  .add 1821 [21,50,480,18,58,6,55,9] [1286,1232,1726,711,766,723,745],
  .add 1822 [234,20,49,9] [1683,653,635,1817,616,596,597,614,78,633,652],
  .add 1823 [253,49,286,9] [1683,689,1214,1261,708,707,690,416,458,1075],
  .add 1824 [114,24,49] [1768,526,525,508,1277,489],
  .add 1825 [17,483,526,53,251,286] [1278,949,1292,926],
  .add 1826 [49,252,527,53,9] [1683,1214,672,971,1817,458,992,654,994,1257,597,616,634,635,652,1728,671],
  .add 1827 [37,23,527,270,9] [1683,1005,971,972,1817,992,993,994,1257,112,597,1787,616,635],
  .add 1828 [23,527,53,270,9] [1683,1213,1827,971,1817,690,671,992,1826,653,994,636,1257,618,597,599,616,1769,634,340,652],
  .add 1829 [53,462,218,527,9] [1683,636,971,972,1817,618,992,993,1229,994,1262,1257,112,137,254,710,597,599,708,616,635,1286,265,711,723,1320,453,305,1769,1187,340,1100],
  .add 1830 [462,218,36,527,9] [1683,1829,636,971,1817,618,992,993,994,1262,1257,710,597,599,707,616,581,689,634,635,564,671,1528,652,1594,688,1239,1241,546,1284,489,527,508],
  .add 1831 [52,463,166,21,251,286,506] [1594,707,688,1213,1284,905,1187,928,1285],
  .add 1832 [218,36,527,506,9] [1683,636,1830,971,1817,618,992,993,994,1262,1257,710,597,599,708,616,634,635,1528,1831,1828,905,928,1285,1769,120,340,690,652,671],
  .add 1833 [36,527,506,9] [1683,1832,971,972,653,992,993,671,994,1262,689,1257,710,707,708,1126,1823,691,1360,690,673,620,1305,130,654,601,489,1241,583,508,565,527,546],
  .add 1834 [527,506,9] [1683,971,1833,1817,992,993,1260,1219,994,1262,1257,1295,710,597,708,1685,616,1005,1769,635,1214,1728],
  .add 1835 [55,30,17,546,53,49,166,37,38,9] [1207,1279,1824,453,392,580,1211,325,562,721,744,1818,544,766,711,1244,1242,788,723,811,1820,1713,970,924,947],
  .add 1836 [478,17,53,5,41,49,37,9] [900,1204,1263,80,1244,878,1309,710,1822,876,855,708,899,1010,284,286,402,711,832,723,809,745,787,766],
  .add 1837 [17,5,49,286,37,38,9] [1683,1277,1207,1279,1204,1257,78,1728,1824,1073,1685,994,1822,580,992,670,562,688,1002,544,707,1835,1244,1836,991,922,969,945,947,968,924,217,445,1296,378,1713,811,721,789,744,767],
  .add 1838 [544,523,331,50,30,53,41,37,38,9] [969,968,1244,1242,947,378,924,767,1713,789,811],
  .add 1839 [55,376,50,18,33,546,53,49,166,37,9] [392,325,467,1258,1214,1824,1261,580,792,711,562,723,544,746,1244,769,1771,378,970],
  .add 1840 [331,544,50,30,33,53,41,37,38,9] [766,969,1838,1258,1244,947,945,1309,876,924,922,1713,899,811,280,788],
  .add 1841 [50,18,30,33,53,5,49,166,37,38,9] [721,1295,1258,1214,1824,1261,580,951,994,1309,562,1834,992,544,949,1244,926,876,904,882,859,837,815,1839,991,1840,745,744,723,447,711,968,284,945,899,922],
  .add 1842 [51,30,457,566,53,49,37,38] [453,445,1225,991,968,899,945,922],
  .add 1843 [30,5,49,286,37,38,9] [1683,1204,1257,78,708,1837,1817,1214,1261,1219,1309,1760,994,489,1824,1685,1822,508,580,670,562,688,545,544,707,527,1244,876,1842,1841,1098,1296,286,991,968,899,945,922],
  .add 1844 [460,311,58,34,6,50,53] [881,745,767,859,789,836,811,813,834,791,857,769,880,746,1215],
  .add 1845 [38,501,289,34,33,544,50,53,37] [945,1258,969,968,947,1229,1296,925,723,904,1844,883,903,861,280,1287,838,746,815,769,792],
  .add 1846 [458,58,309,34,6,50,53] [879,1143,857,832,834,855,811,878,789,1215,767,744],
  .add 1847 [55,460,289,34,31,6,50,37] [1211,1249,881,723,859,745,837,767,815,790,792,813,769,835,746,857,1290,880],
  .add 1848 [14,397,524,22,31,6] [835,948,857,927,880,905,903,882,925,859,947,836,1298],
  .add 1849 [39,15,311,42,420,34,31,50] [1298,1234,838,746,815,769,792],
  .add 1850 [311,42,544,289,22,31,33,50,37] [1683,745,969,1258,346,767,948,790,927,813,905,835,1848,883,857,1755,861,879,1849,901,947,923,925,1845,945,903,968,881,1250,859,837,815,792,769,746,1217,313,710,707,689,672,654,635,616,598,580,1815,481,1817,1219,596,688,614,1528,633],
  .add 1851 [9,268,20,37] [1683,1817,1219,596,688,614,1528,633],
  .add 1852 [29,83,134,33,37] [331,296,546,510,528],
  .add 1853 [268,56,16,20,33,37] [1683,689,1014,1851,672,618,481,600,491,582,564,1852,654,635,616,598,580,1815],
  .add 1854 [48,83,61,152,56,238,20,33,37] [1683,565,509,1852,526,656,543,637,561,618,580,600,599,582,421,563,544],
  .add 1855 [4,167,83,56,270,20,33,37] [1683,599,691,1360,618,674,620,637,601,656,582,1852,564],
  .add 1856 [56,52,15,16,33,37] [1683,709,1273,1755,1853,1258,1295,691,1360,707,994,674,620,710,602,1275,372,584,481,1308,491,809,1854,1252,1533,300,991,580,1079,1855,421,210,1022,546,564,582,600,618,637,655,656,672,690,1213,246,154,899,711,723,1850,922,1059,1067,361],
  .add 1857 [135,65,28,57,20,33] [1683,564,1089,581,691,598,674,616,656,635,637,654,618,672,599,690,82],
  .add 1858 [167,184,28,57,33] [599,1256,82,710,1685],
  .add 1859 [500,18,53,58,34,50,6,33] [923,721,1846,902,900,1844,922,723,351,711],
  .add 1860 [53,134,115,65,150,58,34,46,50,15,566,6,33] [1244,992,546,544,970,563,1035,203,1079,1859,1248,945,968,991,1274,467,1320,711,723],
  .add 1861 [268,165,20,28,57,33] [1683,689,596,672,614,654,633,635,652,616,670,597,688,82],
  .add 1862 [219,82,25,53,57,37] [1089,1294,1005,654,481,672,491,690,304],
  .add 1863 [55,58,34,15,460,6,37] [1211,1274,1273,721,1337],
  .add 1864 [15,30,38,33,53,57,37] [1273,476,380,1258,1295,1250,1307,994,787,992,809,970,832,947,855,924,877,902,1863,991,968,945,1859,922,247,899],
  .add 1865 [114,32] [1768,525],
  .add 1866 [198,181] [1683,614],
  .add 1867 [200,183] [1683,616],
  .add 1868 [185,202] [1683,618],
  .add 1869 [187,204] [1683,620],
  .add 1870 [189,206] [1683,622],
  .add 1871 [203,219,5,32,45,49] [1683,1069],
  .add 1872 [5,45,134,32,65,218] [1683,1071],
  .add 1873 [5,32,49,28,45] [1683,1073],
  .add 1874 [9,45,40,28,24,286,56,269] [1683,1075],
  .add 1875 [9,45,28,40,49] [1683,1076],
  .add 1876 [237,36,40,20,56,81,28] [1683,1077]
]

private def lrat_Z32_A_c11 : List LRATStep := [
  .add 1877 [169,28,36] [1683,1083],
  .add 1878 [45,49,28,65,56] [1683,1085],
  .add 1879 [4,65,28,20,57,49] [1683,1088],
  .add 1880 [51,25,545,216,165] [1683,1097],
  .add 1881 [55,19,270,41,165,28] [1683,1098],
  .add 1882 [41,45,57,238,37,48] [1683,1102],
  .add 1883 [45,236,48,269,57,25,41] [1683,1107],
  .add 1884 [351,50,58,14,480,6,33,53] [787,902,809,880,832,857,855,834,878,811,901,788,280],
  .add 1885 [55,310,53,33,37] [467,1211,711,723],
  .add 1886 [53,35,50,58,14,33,57,37] [361,346,1258,1250,1295,1309,994,876,992,970,947,924,1884,766,745,1885,991,968,945,922,900,899,878,280,323,855,1031],
  .add 1887 [23,165,52,33,57,37] [1213,709,1258,1294,690,1787,672,1861,654,707,635,710,1867,1256,597],
  .add 1888 [165,35,50,58,14,33,57,37] [361,346,1886,1258,1089,1294,1250,1295,1887,1309,994,876,992,899,970,922,947,945,924,968,901,991,878,1227,1211,855,690,721,832,672,809,654,787,1308,636,766,392,1868,745,744,1858,1721,325,1861,635,481,707,1867,1761,710,597,72],
  .add 1889 [164] [579,1095,1817,1533,481],
  .add 1890 [180] [1889,596],
  .add 1891 [198] [1890,1866],
  .add 1892 [214] [1891,632],
  .add 1893 [49,57,52,33,37] [1889,1261,1294,1258,1760,481,1879,1861,1256,707,710],
  .add 1894 [20,61,48,57,270,33,37] [1889,477,1256,1294,691,597,674,1867,656,635,637,1005,654,1868,481,672,1858,491,690,581,509,362,563,526,544],
  .add 1895 [61,354,34,57,52,33,37] [1089,1893,1258,1894,1798,1212,1812,1187,355,237,1789],
  .add 1896 [50,58,14,57,52,33,37] [1889,1888,1294,1250,1893,1887,1258,1295,994,992,970,948,927,905,882,859,836,813,791,1895,710,707,1861,1798,1812,1804,1208,481,711,1761,1805],
  .add 1897 [58,268,57,52,33,37] [1889,1014,1294,1250,1893,1887,1258,1295,1868,1861,1309,994,1858,1755,1804,1236,876,992,1896,481,899,970,1761,947,305,925,991,903,968,880,945,857,922,834,346,1208,812,711,1805],
  .add 1898 [268,57,52,33,37] [1889,1014,1897,1294,1250,1893,1887,1258,1295,1868,476,1861,1309,994,1858,1804,1236,876,481,899,1761,268,991,968,945,923,922,901,346,1208,878,711,855,1805,833,812],
  .add 1899 [57,52,33,37] [1089,1294,1893,1898,707,710,1894,395,375,690,481,672,1745,654,1868,636],
  .add 1900 [21,61,56,6,37] [1760,1798,1212,580,1306,561],
  .add 1901 [166,48,61,52,33,37] [1889,709,1899,1258,580,1900,1815,481,1005,1263,635,597,1867],
  .add 1902 [4,40,167,48,20,52,33,37] [1889,597,599,709,1899,1867,1868,691,1360,635,637,674,1869,1005,656,601,481,296,582,490,563,508,544,526],
  .add 1903 [59,14,501,30,22,29,17,61,33,37] [478,945,1241,1239,1258,994,991,969,1693,968,1522,1251,217,1724,812,746,790,768],
  .add 1904 [38,14,501,30,22,29,17,61,33,37] [1903,945,1241,1239,1258,994,991,969,1693,968,947,1724,924,1096,901,810,878,832,855],
  .add 1905 [14,501,45,29,17,61,33,37] [1213,1235,1241,1239,1258,1904,994,991,361,315,220,363,969,721,1522,744,811,767,789],
  .add 1906 [39,352,15,17,61,33,37] [361,220,767,1234,721,744],
  .add 1907 [15,186,29,17,61,33,37] [1273,1755,1275,372,198,602,1241,331,296,1294,1239,1277,1258,481,1308,994,991,490,809,969,508,832,948,526,855,544,877,563,582,600,601,1868,1043,637,709,655,672,690,1213,1235,899,922,926,903,1692,813,790,1906,945,1042,968,217],
  .add 1908 [501,30,38,186,29,17,61,33,37] [945,1907,1241,1239,1258,1904,994,991,1225,968,1724,1304,1706],
  .add 1909 [478,42,457,5,29,17,33,37] [900,899,1204,1701,1225,215,811,1307,788],
  .add 1910 [270,501,29,17,61,33,37] [1360,1260,331,296,1294,1277,1258,1869,481,1900,1907,490,1905,508,690,526,672,544,655,563,637,582,1868,600],
  .add 1911 [501,30,29,17,61,33,37] [1910,1294,1258,709,1900,393,1278,692,1908,674,1869,657,639],
  .add 1912 [53,478,29,17,61,33,37] [1230,369,393,1260,331,1277,1258,692,481,1309,1900,674,490,657,508,639,526,1869,544,1907,563,876,582,899,601,280,1909],
  .add 1913 [478,29,17,61,33,37] [1912,1260,331,296,1294,1277,1258,709,1901,481,1900,490,1902,508,1425,526,899,544,1213,563,690,582,672,600,655,1868,637],
  .add 1914 [30,29,17,61,33,37] [1911,1913,922],
  .add 1915 [29,17,61,33,37] [1260,331,296,1294,1914,1277,1258,481,1235,1292,1900,490,709,508,690,526,672,544,655,563,637,582,1868,600],
  .add 1916 [61,218,52,48,33,37] [1901,1258,598,1798,1867,635],
  .add 1917 [31,28,17,33,37] [1889,1891,346,1235,1292,1277,1258,1295,709,1899,994,690,992,672,971,654,950,1916,929,710,1685,1002,580,670,1815,561,652,481,543,1306,634,633,526,1867,1755,1787,1807,260,1208,597,907,711,222,884,722,861,744,767,790,813,1848,969,970,991,368,1810,838],
  .add 1918 [21,52,30,17,33,37] [1755,1899,1812,1277,1258,1295,361,1309,1787,1798,994,876,899,580,992,922,1815,561,971,945,481,1807,949,265,926,970,968,903,991,1692,1721,225,813,746,791,1771],
  .add 1919 [52,286,28,17,33,37] [1889,1891,707,1917,1277,689,1918,672,633,1851,654,652,481,635,670,1867,688,598,597,1223,1761],
  .add 1920 [55,332,5,41,53,33,37] [81,1885,746],
  .add 1921 [47,42,416,41,53,17,37] [1296,217,1229,378,721,834,744,812,767,790],
  .add 1922 [42,22,5,9,41,53,30,17,33,37] [1891,1204,1257,1263,80,1278,1244,1309,994,710,633,951,876,992,1528,1834,899,1825,922,903,945,880,857,1921,970,968,947,991,924,1920,1713,768,812,790],
  .add 1923 [22,5,9,41,53,30,17,33,37] [1922,1204,1257,1278,1244,76,1309,994,876,991,899,969,922,947,945,924,968,901,1296,1229,378,878,721,1143,855,832],
  .add 1924 [166,56,20,53,30,17,33,37] [1889,580,1278,1258,1277,1295,1815,561,951,994,481,1306,1834,399,1244,949,710,926,708,904,1005,882,635,859,1867,597,1923,1225,280,62,402,1308,711,836,809,813,832,790,855,768,878,1920,900,991,922,945,1845,968,378],
  .add 1925 [17,130,544,41,53,37] [543,1242,399,1221,1276,1226,1244,1292,1278,526,1865,1309,710,876,508,362,490,1685,481,1924,1812,1787,265,899,968,922,945],
  .add 1926 [22,30,38,544,41,53,37] [969,1242,1244,947,1309,876,924,899,901,922,878,945,855,968,1296,1229,378,721,832,1143],
  .add 1927 [30,130,544,41,53,37] [543,1925,969,1242,1244,526,1865,489,509,508,491,1248,481,1926,947,1225,280,402,924,1308,1884,809,1307,832,378,855,968,878,945,900,922],
  .add 1928 [130,544,41,53,37] [543,1925,1927,1242,1244,526,1865,489,346,351,509,508,1307,711,491,1000,1248,297,788,481,1845,811,923,1713],
  .add 1929 [9,33,34,480,31,41,53,37] [462,1258,1307,351,1244,711,1713,1884,811,789,788,767,1245,745,723],
  .add 1930 [50,33,34,480,31,14,6,53] [1307,351,1884,711,1240,901,878,855,833,811,789,788,767,1245,745,723],
  .add 1931 [33,34,480,31,41,53,37] [1258,351,1226,1244,362,1929,711,1930,481,1225,350,901,710,878,1685,855,1815,833,580,812,364,1805,1761],
  .add 1932 [135,168,41] [564,583,582,565,1228],
  .add 1933 [57,32,41,53,37] [1089,1228,1226,1230,691,1769,710,674,1685,1882],
  .add 1934 [286,20,32,81,28,48,56] [708,1769,691,1685,674,1101,656,1868,637],
  .add 1935 [32,16,28,53,6,37,48,56] [489,1769,1798,1934,710,393,692,674,656,637,1868,600,599,582,1263,563,481,545,491,527,509],
  .add 1936 [167,33,28,37,41] [1258,362,1798,692,1685,674,710,656,421,637,599,1868],
  .add 1937 [31,53,37,48,56,41] [1292,1226,1244,1242,489,1935,1295,1936,346,994,580,992,1815,561,971,481,543,1928,462,526,991,508,325,1885,1249,1248,746,949,769,927,792,906,815,884,837,861,859,838,882,1240,905],
  .add 1938 [480,353,9,14,6,37] [1713,789,812,811,810,790,1225,1251,901,832,878,855],
  .add 1939 [374,503,333,9,53,37,41] [791,768,769,790,376,378,137,947,994,970,992],
  .add 1940 [43,333,9,30,53,37,41] [137,390,768,1244,1242,994,951,1938,992,1834,924,949,1939,947,926,812,970,1229,1304,834,903,857,880],
  .add 1941 [47,418,42,333,53,41] [1229,378,836,769,814,792],
  .add 1942 [38,333,9,30,53,37,41] [951,768,1940,1260,1219,1244,1242,1834,790,1938,949,924,926,947,904,882,859,1941,970,992,993,994,1262,1253,1295,710,836,1685,813,1769,453],
  .add 1943 [547,16,9,53,37,41] [1889,992,993,1260,1242,994,1262,1257,1295,710,597,1933,1935,708,1867,1760,1005,635],
  .add 1944 [58,484,377,14,6,37] [906,814,884,836,861,859,838,882,815,905,1225],
  .add 1945 [333,9,30,53,37,41] [1940,1942,1244,1242,376,1278,769,1943,792,971,814,950,835,928,857,1944,880,402,1229,903,970,926,948],
  .add 1946 [547,59] [992,993,994,1253],
  .add 1947 [23,59,24,28,37,41] [1889,1213,1242,402,68,692,1787,481,597,674,1124,1867,656,635,637,654,1868,672,599,690,580,1089],
  .add 1948 [59,30,39,53,37,41] [1422,1946,376,1297,390,1248,1226,1244,1229,1259,744,1947,970,767,948,790,926,812,903,833,880,855,857,878,835,901,814,813,924,792,1266,946,769,711,968,746,723,479,1211,994,991],
  .add 1949 [482,22,58,42,26,34,39,14,6,37] [904,903,1307,882,880,788,859,857,810,836,834,832,814,812,811,855,792,790,878,769,767,901,746,744,1432,721,722,1211,711,1264,161,924,994,946,991,968],
  .add 1950 [63,39,53,37,41] [1889,1254,1257,1295,1226,1278,1242,710,597,1933,1935,708,1867,1760,416,690,635,672,654],
  .add 1951 [46,483,58,566,42,26,34,39,14,6,37] [925,992,946,970,968,948,991,927,926,1211,1944,1264,792,711,769,723,746],
  .add 1952 [47,58,566,42,26,34,39,14,6,37] [1432,992,746,971,769,950,792,1944,927,928,948,349,969,991],
  .add 1953 [58,39,53,37,41] [376,1297,390,1226,1244,1278,1248,1950,1242,489,994,508,1952,526,1951,543,904,1949,882,1225,859,836,813,790,767,744,721,247,286,1935,561,1936,580],
  .add 1954 [39,53,41,37] [1953,1948,1298],
  .add 1955 [375,480,14,6,37] [812,902,833,880,855,857,878,835,901,813,1225],
  .add 1956 [23,59,28,37,41] [1889,1213,1947,402,68,1242,692,1300,481,597,1787,674,1734,1867,635,656,654,637,672,1868,690,599,1089,580]
]

private def lrat_Z32_A_c12 : List LRATStep := [
  .add 1957 [166,65,56] [1815,580],
  .add 1958 [65,63,53,37,41] [490,1254,1295,1226,1242,710,1933,1957,1798,1685,1934,391],
  .add 1959 [63,53,37,41] [1889,1254,1257,1295,1958,1226,1242,710,597,481,708,1867,1219,1005,1685,635,1769,1760],
  .add 1960 [32,166,9,53,37,41] [1889,1933,1769,580,1954,1242,136,1760,1300,562,710,545,708,527,1005,508,635,489,1867,1837,597],
  .add 1961 [49,5,286,166,9,53,37,41] [1204,1257,1823,1960,1260,1244,1954,994,1826,1843,992,949,124,462,346,927,711,1930,923,1845,991,1211,1839,814,1944,1956,1229,1848,970],
  .add 1962 [31,48,5,33,9,53,37,41] [124,462,1292,346,1937,1204,1257,1244,1954,711,1943,1930,1250,431,71,994,923,970,723,1845,947,991,925,1764,1847,903],
  .add 1963 [5,286,166,9,53,37,41] [1204,1257,1961,1769,1244,1954,994,1962,1945,1920,991,969,1928,1926,947,561,1225,402,924,580,1884,1886,1307],
  .add 1964 [21,166,9,53,37,41] [1960,1954,1959,1242,994,1760,1787,1804,1937,580,1945,1926,561,991,1807,1885,746],
  .add 1965 [55,332,33,9,53,37] [325,1885,746],
  .add 1966 [30,48,166,9,53,37,41] [1945,1769,1959,1242,1244,1954,1965,994,991,969,1928,1926,947,561,1225,402,924,580,1884,1886,1307],
  .add 1967 [48,166,9,53,37,41] [1889,1769,1966,1964,1962,1937,597,1089,1867,1005,635],
  .add 1968 [166,9,41,53,37] [1889,1964,1967,136,710,708,1963,1005,597,635,1867],
  .add 1969 [9,53,37,41] [1260,1219,1968,1242,1936,1685,1933,710,399,136,1935],
  .add 1970 [48,167,53,37,41] [1226,1969,1242,1936,481,1798,1933,1935,490,399,1934,710],
  .add 1971 [167,53,37,41] [1970,1226,1969,1242,1300,416,1760,1936,481,692,1685,674,710,656,399,637,491,1868,510,600,529,1932,547],
  .add 1972 [544,30,5,53,37,41] [969,1204,1969,1971,1244,1954,947,481,1926,924,1957,1225,68,1933,1886,1884,1307],
  .add 1973 [30,5,53,37,41] [1972,1204,1257,1969,1971,1244,1954,994,481,992,991,1957,1211,81,466,1250,1933,460,721,744,970,766,947,1884,924],
  .add 1974 [31,53,37,41] [1959,1969,1971,1242,1954,994,481,992,1957,1228,1250,1933,1761,970,351,346,237,297,947,711,1931,925,723,923,904,945,968,991,466,460,1320],
  .add 1975 [53,37,41] [1889,1226,1959,1969,1971,1974,1242,1244,1954,994,481,1973,1957,597,1089,1933,1867,362,690,672,654,635,1812,1787,1926,991,466,460,1888],
  .add 1976 [119,168] [547,583,1932,566,548],
  .add 1977 [255,41,168,133] [691,692,709,1089,416,582,563],
  .add 1978 [41,33,168,237,28,133,65] [1977,672,673,1975,362,709,690],
  .add 1979 [28,101,20,65,4] [1889,658,528,639,597,545,1869,1867,601,635,1976,654,529,1978,546,564,1857,582],
  .add 1980 [57,237,29] [1089,1294,691,673],
  .add 1981 [205,20] [1360,639,709,657,658,674,675,692,333],
  .add 1982 [255,117,168] [691,545,1977,1089,546,582,564],
  .add 1983 [166,117,65] [581,545,1957,564,563,546,1228],
  .add 1984 [101,20,83,65,4] [528,1979,1981,1983,1869,599,601,1868,1976,1982,637,529,655,1980,673,582,1852,564],
  .add 1985 [255,25,168,99] [691,1982,708,709,527,710,369],
  .add 1986 [56,20,83,65,4] [1957,1981,509,1984,599,1869,510,1868,601,1985,637,582,674,655,564,656,673,1852,527,545,546,563,1300],
  .add 1987 [221,57,238] [655,656,1980],
  .add 1988 [28,57,254,20,115,65,4] [1889,1879,1089,674,597,656,1867,637,635,1868,654,599,672,673,581,690,1882,563,544],
  .add 1989 [41,45,269,236,57,25] [1300,1883],
  .add 1990 [39,373,416,49,45,29,33] [363,811,334,834],
  .add 1991 [333,22,522,49,45,29,33,14,6] [768,946,1309,789,925,876,903,899,880,857,1990,945,923,922,901,330,878,769,855,791,833,812],
  .add 1992 [22,522,61,49,45,29,33,311,14,6] [1991,1309,746,876,313,315,899,922,945],
  .add 1993 [522,61,6,49,45,29,33,311,14] [1992,1213],
  .add 1994 [20,311,83,14,65,6,4] [1889,509,1984,510,1986,597,526,1089,1867,691,635,674,1988,653,1987,1294,1980,637,671,1868,689,690,599,1989,1305,581,1983,544,527,563,1241,437,994,707,710,1252,1993,991,968],
  .add 1995 [37,57,21,115,6] [1798,1760,581,1769,563,1899,544,1975],
  .add 1996 [57,118,21,83,6,217] [1089,1216,509,652,526,1995,671,690,261,1284,529,510],
  .add 1997 [25,29,253,134,21,99] [1284,257,690,527,709,546,1226],
  .add 1998 [29,253,251,134,21,83] [509,1997,510,528,546,1226,1594],
  .add 1999 [168,21,83,65,6,4] [1889,1976,509,597,1867,634,651,1996,582,1957,564,1798,599,669,1868,636,653,671,1998,654,673,692,1302,1006,1878],
  .add 2000 [311,83,4,14,65,6] [1994,1999,600,601,1868,1869,636,638,1360,653,655,708,709,1089,670,672,710,1254,1212,1900,994,675,1877,673,657,1998,692,640,1284,1870,510,603,584,566,565,548,1285,1299,1252,529,991,1993,1648,968,436],
  .add 2001 [57,19,83,457,65,6,4] [1889,1089,509,597,691,1360,526,1867,674,1869,1987,601,1999,1988,1984,637,635,1294,1980,1281,510,1868,653,671,599,689,690,581,1983,1213,1989,353,527,899,544,922,1241,563,994,437,239,707,945,710,968,1252,991],
  .add 2002 [83,14,289,65,6,4] [1889,2000,723,1309,597,876,1867,2001,634,1957,1986,651,1798,599,1999,675,669,1877,1868,601,657,1281,636,1869,640,653,1360,1870,671,708,709,603,1998,710,584,565,1254,1252,1285,286,239,994,991,899,968,922,945],
  .add 2003 [25,45,269,54,57,17,14,289,6] [1305,1213,1235,304,1309,707,876,710,899,1254,922,994,991,968,946,945,924,405,478,220,901,723,878,745,855,766,832,787,809],
  .add 2004 [29,57,14,289,65,6,4] [1889,1216,1294,1980,1089,2002,597,655,491,1867,637,1239,635,1868,653,599,671,1983,689,690,2003,1761,1079],
  .add 2005 [36,28,57,65,4] [1889,1089,597,691,1867,673,634,654,652,636,635,671,1868,690,599,1284,1983,1761,1079],
  .add 2006 [20,28,57,17,65,4] [1889,2005,1089,490,597,691,1867,1988,635,526,1865,509,508,1899,1862],
  .add 2007 [57,14,289,65,6,4] [2004,2002,1309,2005,491,876,1250,2006,1995,1236,1787,1865,899,1899,1917,1295,1812,922,994,945,968,991,466,460,1886],
  .add 2008 [20,36,29,56,17,65,4] [1981,1957,490,1869,599,601,1868,582,637,655,673,691,692,1982,709,1226,304,508,1079,526,563,544],
  .add 2009 [270,24,21,253,56,65,4] [1360,690,1302,490,1869,508,601,1006,582,1079,564,546],
  .add 2010 [47,480,53,21,29,17,14,289,6] [1229,267,1281,1726,723,766,745],
  .add 2011 [36,29,14,289,65,6,4] [2007,2002,1957,1309,491,599,876,1239,2008,1868,214,636,653,671,2009,708,709,710,1278,1292,1254,994,991,969,947,924,2010,968,945,922,900,899,878,215,213,1283,855,723,833,745,812,767,790],
  .add 2012 [25,150,253,37,29,269,17,81] [1276,296,1865,544,1018,710,708,707,690,304],
  .add 2013 [61,115,150,37,29,17,81] [399,1915,1018,544],
  .add 2014 [150,253,81,37,29,269,17] [2012,508,526,2013,710,708,707,690,333],
  .add 2015 [29,14,289,65,6,4] [2011,2007,2002,490,1957,1798,599,491,1981,1868,1869,1014,637,601,655,582,672,2014],
  .add 2016 [36,28,203,56,65] [675,1877,656,636,490,637,654,673,692,1302,1284,1878,508,1006],
  .add 2017 [14,289,4,65,6] [2007,2015,1957,599,1868,2016,1798,637,656,674,691,692,708,709,393,710],
  .add 2018 [83,25,116,150,45,269,57,29,289,65,6,4] [509,1305,1213,1980,2015,526,527,1989,1291,1210,194,544,1241,563,994,437,246,707,723,710,745,1252,767,991,790,968,813,946,835,925,857,903,879,881,901,859,923,924,836,945,1298],
  .add 2019 [25,116,150,45,269,57,29,289,65,6,4] [1305,2018,1213,2015,491,1291,1210,194,304,1235,1239,1307,707,788,710,811,1254,833,994,855,991,877,968,899,946,922,924,945,901,478,879,834,857],
  .add 2020 [57,36,29,289,65,6,4] [1889,1089,1980,1216,2015,597,655,1272,1867,637,635,1868,653,599,671,581,1983,689,690,2019,1079,1187],
  .add 2021 [270,25,203,36] [691,636,673,653,655,671,637,690,1284],
  .add 2022 [25,56,36,65,6,4] [1957,599,1868,2021,708,709,710,226,491,1986,1284,1999,692,601,673,1869,655,638],
  .add 2023 [270,24,56,36,65,4] [691,1957,673,599,655,1868,637,636,2009,653,671],
  .add 2024 [20,56,36,29,65,4] [1986,2008,491],
  .add 2025 [83,21,61,53,253,152,36,50,29,65,6,4] [1216,1254,1212,1999,2022,994,601,510,1869,528,638,546,655,565,673,1252,1285,1299,692,991,1648],
  .add 2026 [36,29,289,65,6,4] [675,722,2017,2020,2022,657,1291,1210,1957,2024,2023,640,599,708,709,1870,1868,710,1215,603,636,1254,744,1031,584,653,994,766,855,671,788,877,2025,811,491,190,1239,1278,1292,723,991,746,969,947,924,902,1653,881,215,859,769,837,792,815],
  .add 2027 [29,289,65,6,4] [2026,2017,490,1294,1755,1957,1981,1986,599,1869,491,1868,601,1014,637,582,655,2014,672],
  .add 2028 [36,28,4,65] [2005,2016,1957,1868,599],
  .add 2029 [57,20,28,65,4] [1089,2006,691,491,1988,509,526],
  .add 2030 [289,65,4,6] [2017,2027,2028,1755,2029,1957,599,1868,637,656,674,691,692,708,709,393,710],
  .add 2031 [83,14,116,150,45,269,57,29,65,6,4] [509,2002,528,1213,1980,1309,526,527,711,510,876,1241,1265,1224,341,1989,2001,899,994,544,721,991,563,968,437,945,707,923,922,710,901,330,1103,878,1143,789,855,833,832,811,1266],
  .add 2032 [63,45,269,166,57,29] [1254,1241,710,1769,707,437],
  .add 2033 [14,500,116,150,45,269,57,29,65,6,4] [2031,1213,1309,491,876,1235,899,922],
  .add 2034 [57,36,65,6,4] [1889,1089,675,2028,2030,597,1987,1216,711,1867,637,1224,341,635,1868,653,599,671,581,1983,689,690,2032,1213,1265,994,991,968,945,2033,1291,1210,1272,154,563,1187,544,194,526,1307,509,788,491,811,1235,833,922,855,899,877],
  .add 2035 [49,457,522,61,21,11] [1299,156,899,945,1208,922],
  .add 2036 [457,253,61,53,152,21,29,251,11,65] [1254,1208,1286,1224,994,991,968,2035,565,1998,491,143,1278,899,945,922]
]

private def lrat_Z32_A_c13 : List LRATStep := [
  .add 2037 [36,65,6,4] [1889,675,2028,2034,1309,2027,2022,597,657,1957,2024,711,2023,1867,640,599,708,709,634,1870,1868,710,651,603,636,669,584,653,671,2036,877,876,855,1291,1210,1215,1031],
  .add 2038 [29,65,6,4] [490,2037,1294,1957,599,1798,1868,1981,1986,637,1014,1869,491,655,601,672,582,2014],
  .add 2039 [57,65,6,4] [2037,2038,1309,2030,1250,2029,711,1208,1286,1798,1755,1760,1787,1236,1769,876,1295,899,994,922,991,945,968],
  .add 2040 [65,6,4] [2037,2038,2039,1957,599,1798,1868,637,656,674,691,692,708,709,393,710],
  .add 2041 [83,132,57,9] [509,545,526,528,544,510,309],
  .add 2042 [30,522,289,14,33,45,57,29,9,6] [946,1213,1309,924,876,901,899,878,922,855,945,833,405,119,315,811,723,789,746,768],
  .add 2043 [522,289,61,33,45,57,29,9,6] [946,1275,1213,925,2042,903,330,313,353,135,880,723,1138,746,769],
  .add 2044 [30,375,524,14,45,57,6] [812,948,1213,833,926,855,903,878,880,901,857,924,835,947,813,405],
  .add 2045 [375,524,14,45,57,29,9,6] [2044,1213,1848,335,813],
  .add 2046 [289,544,61,45,166,57,29,9,6] [969,1275,1261,2045,1769,2043,968,1281,1305,449,723,1187,745,415,767,790],
  .add 2047 [57,29,36,6,4] [1889,1089,1216,1980,1309,597,2040,655,1867,481,637,635,1261,1868,653,599,671,1769,689,690,1241,340,707,1213,994,710,1262,1275,991,876,2046,899,711,341,160,968,945,923,922,901,353,135,1293,878,721,1143,855,832],
  .add 2048 [48,353,47,24,30,524,61,148,166,14,45,6] [1187,561,1213,415,543,790,526,812,508,1522,489],
  .add 2049 [47,24,30,61,148,166,289,14,45,29,9,6] [1254,1213,1281,449,1262,994,723,991,745,969,767,948,2048,926,426,436,903,790,813,880,835,857],
  .add 2050 [48,522,24,30,166,14,45,6] [1187,1769,1213,1309,1104,876,363,899,945,922],
  .add 2051 [24,30,61,148,166,289,14,45,29,9,6] [1254,2049,1262,562,1213,1309,994,991,876,968,899,946,2050,922,924,1824,945,901,544,119,403,334,878,723,855,745,832,766,810,788],
  .add 2052 [30,184,61,166,289,14,45,56,29,9,6] [1254,1262,1213,580,1309,994,991,2051,876,1305,1214,899,968,1769,561,922,1306,945,1104,363],
  .add 2053 [31,61,289,14,45,29,9,6] [135,335,1217,1293,1254,1262,722,1213,744,767,994,991,789,969,811,1848,834,813,857,791,880,769,903,746,925,723,947,119],
  .add 2054 [61,166,289,14,45,270,56,29,36,9,6] [2053,580,2052,2051,1868,2021],
  .add 2055 [166,289,14,253,270,56,29,36,9,6] [689,690,2054,710,707,1823,340,1769],
  .add 2056 [21,45,253,150,9] [1302,120,1865,544,563,273,1823,710],
  .add 2057 [30,61,11,14,132,166,45,29,9,6] [1254,1262,1224,1213,1309,994,991,968,876,946,899,924,922,901,945,878,119,414,855,721,2050,1824,334,544,832,403,810,1308,788,809,766,1238,744],
  .add 2058 [61,11,14,132,166,45,29,9,6] [1254,1262,2057,1224,1213,994,991,135,335,1293,1264,968,1307,945,787,923,809,901,832,878,855],
  .add 2059 [286,166,253,29,9] [1823,689,1769,707,340],
  .add 2060 [253,270,29,36,6,4] [690,691,1360,2040,2047,673,1869,481,655,601,582,2056,637,1868,599,2059,580,710,562,1275,2058,2055,711],
  .add 2061 [45,132,21,9] [1302,120,544,1865],
  .add 2062 [61,166,21,9] [273,375,1769],
  .add 2063 [218,56,29,9,4] [1889,636,597,1868,1867,599,634,635,2062,580,1528,710,562,2061,688,707,1226,340,544,1865],
  .add 2064 [29,36,6,4] [675,2047,2040,657,481,640,2063,1870,653,603,671,584,2060,709,1226,340,458,1865,565,544,546,563,527,582,601,1869,638,639,655,673,692,1284,130,508,489],
  .add 2065 [270,28,36,9,4] [1889,691,597,673,1867,654,634,636,635,652,1868,671,599,690,581,2056],
  .add 2066 [45,28,36,9,4] [1889,1877,2065,675,597,708,709,1089,656,1867,710,130,582,634,489,652,671,2056,635,637,654,1868,1876,599,416,580,1769,561,369,543,508,526],
  .add 2067 [36,6,4] [1889,2064,2040,597,481,1867,2065,2066,708,692,710,673,654,636,635,1868,2062,599],
  .add 2068 [57,37,9,6,201] [1089,1804,1005,635],
  .add 2069 [271,148,37,9] [708,709,710,1975,136,1306,561],
  .add 2070 [148,37,9,6,201] [2069,1219,2068,634,1005,1528,635,688,1900,1760,710,561,707,1306,1975],
  .add 2071 [6,4] [1889,2067,597,2040,1867,481,1260,1219,2068,2070,692,580,674,599,1798,656,1868,637],
  .add 2072 [41,544,61,33,45,29,57,9,7] [1272,969,1213,111,104,109,441,102,948,1106,711,927,968,723,905,332,1246,746,882,769,860,792,838,815],
  .add 2073 [57,36,9,4] [1889,1089,1261,675,597,2071,2065,1987,1867,97,109,1216,637,635,1308,1868,653,809,599,671,1769,690,2059,441,244,1241,1213,710,832,994,1275,1262,854,876,991,899,969,2072,948,1187,927,1305,905,968,882,946,860,925,838,903,815,880,792,858,1487,836,330,813,922,790,945,768,414,315,746,711,723],
  .add 2074 [17,479,311,41,45,61,50,9,7] [1235,329,746,1213,1254,1275,1262,768,994,991,969,1456,813,790,1499,415,968],
  .add 2075 [48,45,61,50,148,166,9,7] [1213,1254,1275,1262,1263,561,1769,1219,994,991,2066,543,1306,441,244,969,526,102,948,711,927,723,905,745,882,766,860,787,838,809,815,832,854,876,899,2074,489,508,1305,96,968,788,792,946,811,1487,834,330,856,924,878,901],
  .add 2076 [33,41,49,45,544,14,61,50,29,7] [441,244,102,319,1213,969,721,711,744,948,723,766,927,746,787,905,1140,882,876,860,899,838,815,1514,968,946,1499,925,813,903,836,880,858],
  .add 2077 [34,416,374,289,26,50] [791,722,744,769,767,746,789,790,723,811,1245,834],
  .add 2078 [311,17,41,26,45,61,50,9,7] [746,2074,1213,1275,768,899,789,876,811,854,833],
  .add 2079 [45,61,29,148,166,9,7] [1213,1254,1275,562,1262,97,994,545,991,2075,319,1214,1824,544,102,2076,711,527,722,508,744,489,766,1235,2078,787,723,220,1281,968,945,922,899,876,854,1140,1031,1245],
  .add 2080 [29,166,36,9,4] [2073,2071,2063,580,653,562,671,2059,710,2079,690,709,1226,340,544,1865],
  .add 2081 [166,36,9,4] [1889,2080,597,2066,2065,1867,692,708,673,710,654,2062,635],
  .add 2082 [270,45,36,9,4] [691,1360,2065,2073,2081,673,1869,2063,599,655,601,653,1868,582,671,637,2056],
  .add 2083 [45,29,36,9,4] [2082,675,2073,709,657,130,1226,340,458,640,489,1865,1870,544,603,563,584,582,565,601,546,1869,527,639,508,1284],
  .add 2084 [29,36,9,4] [2083,2073,692,2063,673,653,655,671,638,690,1869,709,601,1226,340,458,582,1865,563,544],
  .add 2085 [36,9,4] [2081,2084,599,2066,1868,692,636,673,654],
  .add 2086 [166,149,32,9] [1769,580,1261],
  .add 2087 [9,4] [2071,2085,1242,1258,1219,1260,1865,692,544,674,562,656,2086,599,1685,1868,710,636,637,136,1005,1736,1089],
  .add 2088 [48,269,166,29,45,4] [581,1769,1213,2071,2087,563,441,244,1241,481,721,994,1186,1957,992,1305,1980,109,1883,970,544,948,526,509,491,1235,304,1239,926,707,991,903,710,968,881,329,232,946,860,744,924,838,766,901,815,788,792,811,1487,834,194,856,878],
  .add 2089 [58,522,395,61,50,25,42,18,45,7] [946,834,1213,925,856,903,881,860,838,815,792,1487,194,1293,878,924,901],
  .add 2090 [166,36,29,45,4] [1889,1213,597,2071,2087,1867,481,1983,1957,104,109,1216,721,635,653,671,689,2088,2032,319,455,437,1079,994,744,1031,707,1305,766,854,710,788,1252,811,991,968,2089,441,334,527,945,509,491,1235,922,899,877,876,856,1231,194,835,711,2077,813],
  .add 2091 [57,203,238,29] [1987,1216,637],
  .add 2092 [134,36,29,45,4] [1889,675,2090,1213,597,2071,2087,599,1867,481,1868,634,490,636,2091,651,653,2024,669,671,1302,1284,1998,2009,546,508,491,708,709,527,1235,1239,710,1259,1278,107,244,1241,232,329,721,994,744,991,767,969,789,947,811,924,834,901,856,879,878,858,1210,836,790,813],
  .add 2093 [36,29,45,4] [1889,675,2090,2092,1213,597,2071,2087,657,599,1867,481,640,1868,634,1870,636,2091,651,603,653,584,2024,669,671,565,1284,2009,94,319,455,1285,1299,708,709,1307,710,1259,787,1254,1252,1140,994,993,991,971,969,949,947,926,924,903,901,881,879,860,858,838,836,815,813,1570,769,746,1695,876,878,2036,856,711,2077],
  .add 2094 [29,45,4] [2093,2071,2087,1242,1294,333,259,481,1957,1981,490,599,1869,1868,1016,1014,710,707],
  .add 2095 [21,37,45,81] [1284,1684,1741],
  .add 2096 [45,4] [2094,2071,2087,481,490,2028,1242,2095,1258,1981,2029,1865,1869,1878,544,601,563,582],
  .add 2097 [57,36,29,4] [1889,1089,1216,597,2096,1867,690,635,671,653],
  .add 2098 [36,29,4] [1889,2097,597,2087,2096,1867,481,692,634,490,2024,1957,673,651,599,655,669,1868,638,636,1869,653,601,671,582,690,564,709,1998,1226,491,546,214,508,1079,526,563,544],
  .add 2099 [48,29,4] [2098,2071,2087,2096,1242,1258,1294,481,1865,1777,544,1981,563,1869,582,601],
  .add 2100 [29,4] [2098,2099,2087,1294,481,490,1957,1733,599,1981,1986,1868,1869,491,1014,637,601,655,582,672,2014],
  .add 2101 [57,4] [1889,1089,597,2071,2087,2096,2100,690,1867,481,2029,672,634,2028,1755,1236,272,388,654,652,1258,1250,636,670,1777,972,1868,688,1285,1728,949,599,1745,926,1983,710,904,527,707,882,509,1259,1092,860,491,922,838,92,945,1810,968,993,991,970,994,947,396,151,924,711,902,722,880,744,858,767,836,790,813],
  .add 2102 [4] [2071,2087,2096,2100,2101,481,692,1957,490,2028,674,1685,1242,656,710,638,1016,1869],
  .add 2103 [63] [2102,1257],
  .add 2104 [7] [2102,1204],
  .add 2105 [255] [2102,1029],
  .add 2106 [567] [2103,994],
  .add 2107 [434] [2104,1309],
  .add 2108 [239] [2105,674],
  .add 2109 [547] [2106,992],
  .add 2110 [527] [2109,971],
  .add 2111 [507] [2110,950],
  .add 2112 [45,57,36,29] [2102,2108,1216,2091,82,440,1223,344,1256,1868,489,710,600,508,707,1976,527,689,529,545,671,510,562,653,491,635,481,1867,2086,598],
  .add 2113 [48,166,53,16,29] [581,1769,1226,563,340,544,481,526,491,509],
  .add 2114 [57,36,29] [1891,2102,1089,2112,1216,1256,344,690,633,710,671,651,653,669,635,688,1867,707,598,1226,581,2113,564,1261,307,546,481,1079],
  .add 2115 [166,48,24,56,29] [2102,1187,580,65,561,489,543,508,526],
  .add 2116 [48,45,36,29] [2102,2105,440,1223,264,673,2114,2115,655,598,637,1867,1868,635,600,653,582,671,563,689,545,707,528,710,510,1263,481,490,491,508,65,526,544]
]

private def lrat_Z32_A_c14 : List LRATStep := [
  .add 2117 [45,36,29] [2102,2105,1223,264,2116,673,2114,78,655,481,637,1957,1079,1868,598,600,1867,1976,582,635,564,546,65,1126,491,710,510,421,529],
  .add 2118 [166,48,36,29] [1891,2102,1769,2114,2117,1957,2115,481,257,72,340,633,710,1528,707,688],
  .add 2119 [20,48,36,29] [2102,2105,2118,673,2114,2117,598,655,1867,637,635,1868,653,600,671,582,690,563,708,709,710,1226,1263,544,481,526,1865,490,508,72],
  .add 2120 [9,48,36,29] [2102,1263,2118,2114,2117,710,598,708,1867,690,634,671,1528,653,688,636,707,1868,1226,340,600,1865,582,544,563],
  .add 2121 [253,61,48,36,29] [2102,2104,2105,2106,2107,1256,1263,2118,2119,673,2117,481,598,1212,655,690,490,1867,638,709,634,1869,651,602,669,584,565,546,1998,491,226,1239,1292,1278,508,991,526,527,969,544,947,563,924,582,600,1043,876,2036,711,2010,968,945,922,900,899,878,215,1283,289,855,1307,833,788,811],
  .add 2122 [61,48,36,29] [2102,1256,1263,2121,2119,481,671,1212,490,653,636,1868,600,582,563,544,526,1865,508,72],
  .add 2123 [48,36,29] [2118,2119,2120,2122,2114,2117,598,481,710,1867,490,708,634,690,651,671,669,653,688,636,707,1868,1226,600,582,563,544,526,1865,508,257],
  .add 2124 [20,36,29] [2102,2105,673,2114,2117,2123,655,307,78,637,481,1868,1957,1079,600,598,582,1867,564,635,546,653,1226,671,709,690],
  .add 2125 [50,33,396,289,457,53,61,21,49] [2102,2104,2105,2106,813,375,722,1256,1900,72,1252,421,1285,1299,1651,481,673,991,899,1079,655,969,922,546,638,947,945,564,1869,924,968,582,602,1229,447,600,1877,744,1043,766,1726],
  .add 2126 [33,396,289,457,53,61,21,49] [2102,2106,2125,1252,1285,1299,445,289,991,968,899,945,922],
  .add 2127 [61,36,29] [2102,2104,2105,2106,2107,1256,1263,673,2117,2123,2124,481,655,307,1252,1285,1299,1212,1957,1079,638,991,598,546,1869,969,1867,564,602,947,634,582,584,924,651,600,566,902,669,1868,548,636,653,671,690,709,1041,876,880,2036,857,711,835,2126,529,510,491,2010,968,945,922,900,899,1023,1651,812],
  .add 2128 [36,29] [2102,2114,2117,2123,2127,307,78,710,481,708,1957,1079,690,598,671,1867,653,634,636,651,1868,669,600,688,582,707,564,1226,546],
  .add 2129 [41,61,118,24,29] [2102,65,421,1263,529,481,510,491],
  .add 2130 [61,48,45,29] [2102,2105,2108,1256,1263,2127,1339,1223,481,1869,490,602,508,584,565,547,2129,546,1319,527,510,1915,491],
  .add 2131 [48,45,29] [2102,2123,2130,333,1223,1219,1294,710,481,707,490,1014,508,1868,526,600,1101,582,331,563,544],
  .add 2132 [30,45,29] [2102,2104,2106,1213,440,1223,264,2117,2131,1219,1294,391,481,1957,1079,598,546,1867,564,635,582,600,1868,1014,1871,707,710,1252,1397,991,899,922,1059,239,363,361,334,1067],
  .add 2133 [45,29] [2102,2104,2105,2106,2108,1213,1339,440,1223,264,2117,2131,2132,1869,1219,1294,391,1235,348,1255,602,481,491,1307,584,510,788,566,810,548,529,313,1853,1856,707,710,1252,991,969,1848,814,792,769,746,1724,968,946,925,903,880,857,1990,945,923,1955,901,790,878,767,855,744,832,1422],
  .add 2134 [33,61,134,29] [2102,1263,2127,1915,481,1852,491],
  .add 2135 [41,61,48,29] [2102,65,1226,1212,1256,1263,421,2133,709,481,690,491,672,509,655,527,637,545,1868,563,600,582],
  .add 2136 [61,48,29] [2102,2104,1256,1263,2127,2135,2133,481,1900,490,1981,1869,602,584,565,546,2134,527,1865,509,508,544,491,563,226,582,709,600,690,1868,672,637,655],
  .add 2137 [114,29] [526,1865,2128,296,1260,508,481,490],
  .add 2138 [48,29] [2104,2123,2136,2133,2137,1260,1294,710,481,708,1957,690,598,1798,672,1867,655,635,637,653,1868,670,600,688,582,707,563,1226,544],
  .add 2139 [22,459,373,58,26,39,30,14,544,37] [2102,2104,901,1218,969,924,948,946,926,968,903,1949,404,880,811,857,834],
  .add 2140 [39,30,33,61,29] [2102,2104,2106,2111,1218,928,1256,1263,2127,72,2134,1915,1900,2133,2138,481,564,491,1981,1252,239,334,582,510,1869,991,721,600,602,969,1143,1868,584,948,832,637,855,655,672,690,709,1297,1039,744,1944,878,767,789,2139,280,289,792,1036],
  .add 2141 [22,30,33,61,29] [2102,2104,2106,2140,1256,1263,2127,72,2134,1915,1900,2133,2138,481,564,491,1981,1252,1397,582,510,1869,991,899,600,602,969,922,1868,584,947,945,637,924,968,655,1020,672,766,690,709,1039,1842,1229,1884],
  .add 2142 [30,33,61,29] [2102,2104,2106,2140,2141,1256,1263,2127,72,2134,1915,1900,2133,2138,382,284,481,564,491,1981,1252,711,582,510,1869,991,600,602,969,1868,584,947,637,924,655,672,690,709,1039,286,280,1955,723,790,745,767],
  .add 2143 [39,289,26,31,14,484,29] [2102,2104,1218,1298,2128,2138,348,1944,239,792,723,769,746],
  .add 2144 [33,61,29] [2102,2104,2106,2142,1256,1263,2127,72,2134,1915,1900,2133,2138,1255,313,481,348,564,491,1981,1252,582,510,1869,991,600,602,969,1868,584,948,637,927,655,672,690,709,1039,351,711,722,2143,744,767,790,1955,923,945,1845,968,445],
  .add 2145 [168,61,29] [2102,1976,1256,1263,2138,582,481,307,564,1079,2129,546],
  .add 2146 [61,29] [2102,2104,2106,2107,1256,1263,2127,1900,2144,2145,2133,2138,481,1981,600,307,1252,1869,1868,991,602,637,969,584,655,566,672,690,709,1226,1043,548,876,529,510,491,1292,1278,1842,1693,947,382,284,286,924,711,723,1955,745,1386,767,968,789,945,811,922,1023,900],
  .add 2147 [37,29] [2102,2133,2138,1260,1294,2146,307,1728,481,710,1957,1124,708,598,690,1867,672,635,655,653,637,670,1868,688,600,707,1687,1226],
  .add 2148 [29] [2128,2147],
  .add 2149 [232] [1892,2148,650],
  .add 2150 [221] [2108,2148,656],
  .add 2151 [61,48,36] [2102,2105,2148,1256,1263,673,1877,654,481,582,490,1957,563,598,1867,635,1212,544,526,1865,508,72],
  .add 2152 [22,34,544,30,14,38,53,33] [2102,2104,2107,969,876,947,899,924,922,901,945,878,968,855,66,1229,721,832,1143],
  .add 2153 [34,544,30,41,38,21,53,33,270] [2102,2104,1307,969,1244,947,2152,924,289,68,1726],
  .add 2154 [478,41,21,53,57,270] [2102,2104,2107,900,1244,878,876,855,899,423,1283,323,1031],
  .add 2155 [544,523,30,41,38,21,53,33,270] [2153,968,378],
  .add 2156 [30,9,41,21,132,53,166,57,33,270] [1889,2102,2104,2106,2109,2110,2148,1232,1236,2154,949,922,926,945,904,2155,882,991,859,1881,466,460,467,81,836,1821,711,813,924,723,791,947,746,970,769,378],
  .add 2157 [544,397,523,14,38,53] [2104,969,968,947,1229,925,836,904,859,882],
  .add 2158 [9,41,21,132,53,166,57,33,270] [2102,2104,2106,2110,1232,2156,2041,1236,1255,351,1000,1930,71,431,949,711,923,927,723,945,906,745,884,767,861,790,813,2157,991,466,81,838,746,815,769,792],
  .add 2159 [30,25,41,216,53,57,33,270] [1889,1891,2102,2104,2106,2109,2148,1237,1248,1244,633,2154,970,922,947,945,924,2155,991,1880,1881,466,81,1726,721,744,766],
  .add 2160 [41,216,132,53,166,57,33,270] [1891,2102,2104,2106,2109,1244,633,1228,1236,2158,481,1761,1237,2159,970,1255,351,260,71,431,947,711,1930,925,723,923,904,945,968,991,466,1320],
  .add 2161 [478,14,25,21,33] [2102,2104,2107,900,876,878,899,855,1283,289,256,1031],
  .add 2162 [14,30,25,216,53,57,33] [1889,1891,2102,2104,2106,2109,1237,633,1248,970,2161,947,922,924,945,968,991,1880,374,466,467,1726,711,766,723,745],
  .add 2163 [30,82,25,216,53,57,33] [1891,2102,2104,2109,2162,1237,633,1248,79,1232,64,312,970,947,481,924,491,902,190,1844,721,723,1846,711,901,62],
  .add 2164 [57,33,48,36] [1891,2102,2104,2109,2148,2149,1089,82,1256,669,690,710,688,671,1685,707,652,581,633,563,1236,2160,544,1187,526,1237,509,970,2163,947,1255,1292,351,71,431,1000,925,491,711,904,481,723,1232,745,882,767,859,790,813,836,1848,1240],
  .add 2165 [268,56,33,36] [1891,2148,689,1188,671,481,652,1957,634,598,1867],
  .add 2166 [45,41,53,56,48,218] [2102,1223,1302,635,1867,598,1957,580,481,561,130,543,489,526,508],
  .add 2167 [39,98,53] [1278,1248,508,489],
  .add 2168 [55,50,17,30,38,9,166,41,53,132,270] [2102,2104,2110,252,1818,76,81,949,1244,711,926,723,904,746,882,768,859,790,813,835,836,857,68,880,903],
  .add 2169 [50,17,30,38,21,9,166,41,53,132,33,270] [2102,2104,2106,2107,2168,1232,991,876,2155,945,922,900,899,878,1283,68,855,1308,832,809],
  .add 2170 [17,30,38,21,9,166,41,53,132,33,270] [2102,2106,2107,2169,1232,225,289,876,991,899,2155,922,945],
  .add 2171 [30,98,216,9,166,41,53,132,33,270] [1889,1891,2102,2104,2106,2109,2167,633,1244,2170,489,508,1237,2161,970,922,947,945,924,968,991,1880,252,1821,268],
  .add 2172 [41,33,48,36] [1891,2102,2104,2105,2106,2109,2148,2164,421,2165,673,1877,710,707,654,582,708,1244,2166,563,690,1685,671,1957,580,652,481,561,633,543,526,509,2167,2171,1255,1292,351,1000,1930,489,711,923,508,945,1237,968,970,991,947,252,268,1249,925,723,1320,904],
  .add 2173 [33,48,36] [2102,2148,2164,2165,2172,2151,1877,1306,710,582,561,563,580,544,1685,526,1223,508,1874,490,481],
  .add 2174 [48,36] [2102,2105,2148,2151,2173,673,1877,710,1769,654,583,598,1685,565,1867,1223,1872,635,481,1302,1006,2061,508,563,489,582,1279],
  .add 2175 [33,57,36] [1891,2102,2104,2106,2148,2149,1089,82,1256,669,2174,690,688,710,1261,671,707,1685,481,652,581,1983,1086,633,564,1079,1285,1237,2162,79,64,312,1860],
  .add 2176 [55,14,50,480,17,21,25,53,57] [2102,2104,1286,268,76,711,1726,1308,722,766,809,744,832,323,855,901,878],
  .add 2177 [14,50,30,17,21,25,53,57] [2102,2104,2106,2107,2109,876,1278,1237,970,947,924,2176,991,968,945,922,900,899,878,1283,256,855,1031],
  .add 2178 [50,17,21,25,53,57,49] [2102,2104,2109,1292,1278,1237,2177,970,64,312,190,947,721,924,1846,902,901,1844,62,723,711],
  .add 2179 [23,374,17,21,25] [2102,1283,62,213,256,790,711,768,723,746],
  .add 2180 [57,36] [1889,1891,2102,2107,2148,2149,1089,1256,2175,669,2174,710,1261,1873,1685,481,690,688,1983,671,707,1079,527,652,1248,1237,509,633,491,1285,2178,1880,968,945,922,900,1023,812,2179,899,876,1022,64,190,1143,721],
  .add 2181 [45,52,36] [2102,2148,2174,2180,1873,2165,1878,707,481,710,1263],
  .add 2182 [52,36] [2102,2148,2149,709,2181,669,2180,690,688,671,707,652,710,634,1263,1867,481,598,1957],
  .add 2183 [45,36] [2148,2174,2180,2182,1878,416,481,1875],
  .add 2184 [22,459,395,14,38,30,53] [2104,2109,2110,901,949,924,926,947,903,970,880,1229,857,834],
  .add 2185 [353,50,9,36] [2102,2104,2110,2148,789,1263,2174,2180,2182,2183,811,710,1214,1823,1023,1685,1824,671,580,1822,562,1299,1285,1232,544,949,2184,68,926,1283,904,790,882,813,859,836],
  .add 2186 [55,332,41,132,166,9] [2102,1818,252,81,746,711,723],
  .add 2187 [50,33,9,36] [2102,2104,2106,2107,2148,2185,1263,2174,2180,2182,2183,768,710,1214,1823,708,1685,1824,671,580,1822,562,1299,1285,1232,544,876,2186,991,2155,945,922,900,899,878,1283,68,855,1308,832,809],
  .add 2188 [51,9,36] [2102,2106,2107,2148,1263,2174,2180,2182,2183,710,445,453,1214,1823,462,1685,991,1824,671,580,968,1822,562,1299,1232,544,945,876,423,922,899],
  .add 2189 [479,544,50,38,30,21,9,53] [2104,922,1232,945,1772,968,131],
  .add 2190 [9,36] [2102,2104,2106,2107,2148,1263,2188,2174,2180,2182,2183,2185,2187,710,1823,768,1865,1685,671,580,1822,562,1299,1285,1232,544,876,2186,991,2189,900,899,878,1283,68,855,1308,832,809],
  .add 2191 [36] [2102,2105,2148,673,1877,2174,2180,2182,2183,2190,654,582,481,564,1957,598,1685,1867,710,635,1212,546,1079,72,226,527,491,509],
  .add 2192 [30,46,41,132,33,21,9] [2102,2104,2106,2107,2109,2191,970,1232,1798,1787,1812,876,899,1218,922,947,945,924,968,1938,991,768,2186],
  .add 2193 [9,48,52] [2102,2104,2109,2148,2191,1263,1219,710,1685,707,581,1769,1851,563,1899,1919,1232,1787,580,489,561,543,1306,526,508,1237,970,2192,1255,1208,260,1848,711,813,1805],
  .add 2194 [57,134,48,52] [2102,2148,2191,1256,1899,2193,710,1769,481,707,1685,689,1872,672,654],
  .add 2195 [20,48,52] [2102,2148,2150,2191,637,2193,709,1868,481,600,490,583,565,2194,582,1957,563,598,1867,635,654,672,690,1223,1101,508,1936,526,544],
  .add 2196 [48,52] [2104,2191,2193,2195,481,1798,1769,1957,1899]
]

private def lrat_Z32_A_c15 : List LRATStep := [
  .add 2197 [9,52] [2102,2104,2191,1263,2196,710,1760,707,1851],
  .add 2198 [57,52] [1891,2102,2104,2148,2191,1256,1899,2196,710,1760,1873,707,633,688,652,670],
  .add 2199 [52] [2104,2148,2191,709,2196,2197,2198,1760,481,1957,1878,598,690,1867,672,635,654],
  .add 2200 [41] [2191,2199,1975],
  .add 2201 [21] [2102,2191,2199,271],
  .add 2202 [203] [2150,2201,637],
  .add 2203 [130] [2200,1306],
  .add 2204 [216] [1891,2201,633],
  .add 2205 [185] [2202,1868],
  .add 2206 [234] [2148,2204,652],
  .add 2207 [169] [2205,600],
  .add 2208 [153] [2207,583],
  .add 2209 [30,38,57,33,9] [2104,2106,2107,2109,2191,2199,2206,1864,1089,1250,876,970,947,924,1938,768,1965,991,968,945,922,900,899,878,280,1010,323,855,1031],
  .add 2210 [14,397,31,462,524,9] [2104,2191,1848,882,402,859,836],
  .add 2211 [9,48] [2102,2104,2109,2148,2191,2199,2200,2203,1263,1219,561,710,1685,1769,1187,580,1237,1248,970,2209,947,1255,124,462,297,237,925,711,723,904,1805,813,2210,476,1729,1859,945],
  .add 2212 [22,50,30,38,33,57,65] [1889,2104,2106,2107,2109,2191,2199,1864,1250,876,899,922,945,968,991,466,1816,1888],
  .add 2213 [23,374,17,33,57] [2102,2199,280,323,247,62,790,711,768,723,746],
  .add 2214 [33,57,48] [2104,2106,2107,2109,2148,2191,2199,2200,2205,1858,1250,2211,1187,581,970,481,1248,563,947,544,526,509,491,1292,1864,924,876,1955,2213,2212,899,460,922,991,945,968],
  .add 2215 [57,48] [2102,2148,2200,2208,1256,2214,565,2211,710,1769,546,481,1685,527,490,1223,508],
  .add 2216 [48] [2102,2191,2200,2201,2203,2207,561,2211,2215,481,582,580,490,563,598,544,1867,526,1865,635,508,1223,1735],
  .add 2217 [9] [2102,2191,2200,2207,2216,1263,1219,1261,1214,710,1824,1687,544,562],
  .add 2218 [64] [2217,481],
  .add 2219 [114] [2216,2218,1086],
  .add 2220 [148] [2216,2218,1533],
  .add 2221 [30,33,57] [2104,2106,2107,2109,2148,2191,2199,2205,2216,2218,1250,1858,1983,970,1079,1248,947,1864,924,876,1955,1842,2212,280,323,247,284,790,711,768,723,746],
  .add 2222 [14,397,31,57] [2102,2104,2106,2109,2148,2191,2199,2216,2218,835,1255,1292,71,431,1256,1250,437,857,491,710,970,880,509,1685,1848,902,1983,1225,284,923,1079,527,711,1248,1845,723,947,991,1764],
  .add 2223 [50,33,57] [2102,2104,2106,2148,2191,2199,2201,2205,2216,2218,2219,2221,351,1858,1857,1250,1255,711,581,1983,1079,1805,813,2222,476,1860],
  .add 2224 [33,57] [2102,2104,2106,2148,2191,2199,2205,2216,2218,2221,351,1858,2223,1250,1255,711,1983,79,460,1079,991,1248,1805,968,1955,945,923],
  .add 2225 [22,14,50,57] [2102,2104,2106,2107,2109,2148,2191,2199,2216,2218,876,1256,1250,2224,437,899,710,970,1685,1983,1079,527,1248,509,947,491,1292,922,924,945,901,968,878,991,855,466,76,832,1308,809],
  .add 2226 [353,50,57] [2102,2104,2106,2109,2148,2191,2199,2216,2218,789,1256,1250,2224,437,811,710,970,1023,1685,900,1983,1079,527,1248,509,947,491,1292,922,924,945,902,968,1692,991,813,76,790],
  .add 2227 [23,332,57] [2191,2199,2216,323,247,284,746,711,723],
  .add 2228 [50,57] [2191,2199,2216,2226,768,2227,2225,1215,380,203,767,721,744],
  .add 2229 [57] [2102,2106,2107,2148,2191,2199,2216,2218,1256,2224,2228,437,710,1273,1685,876,1983,1079,527,1248,509,1842,1000],
  .add 2230 [151] [2207,2229,582],
  .add 2231 [166] [2220,2229,580],
  .add 2232 [45] [2148,2216,2218,2229,1878],
  .add 2233 [135] [2230,564],
  .add 2234 [286] [2148,2231,2232,1685],
  .add 2235 [117] [2200,2233,546],
  .add 2236 [60] [2234,710],
  .add 2237 [24] [2216,2218,2235,1079],
  .add 2238 [] [2191,2216,2236,2237,300]
]

private def lrat_Z32_A : List LRATStep := lrat_Z32_A_c0 ++ lrat_Z32_A_c1 ++ lrat_Z32_A_c2 ++ lrat_Z32_A_c3 ++ lrat_Z32_A_c4 ++ lrat_Z32_A_c5 ++ lrat_Z32_A_c6 ++ lrat_Z32_A_c7 ++ lrat_Z32_A_c8 ++ lrat_Z32_A_c9 ++ lrat_Z32_A_c10 ++ lrat_Z32_A_c11 ++ lrat_Z32_A_c12 ++ lrat_Z32_A_c13 ++ lrat_Z32_A_c14 ++ lrat_Z32_A_c15

-- Z32 Case B (|E| ≥ 7, |O| ≥ 7): 1560 steps, 31749 hints
private def lrat_Z32_B_c0 : List LRATStep := [
  .add 999 [178,141,59,63] [592,571,572,370,591],
  .add 1000 [82] [995,996,490,491,2,481],
  .add 1001 [100] [1000,510],
  .add 1002 [118] [1001,529],
  .add 1003 [136] [1002,548],
  .add 1004 [236,199,43,47] [653,632,633,652,415],
  .add 1005 [218,181,43,47,18,55,59,63] [995,996,634,613,614,461,58,112,406,28,30,1004,633,392,955,719,998,718,673,68,81,935,730,694,916,750,715,896,476,431,875,770,854,791,833,812],
  .add 1006 [41,219,43,52,47,296] [995,415,716,654,696,674,675,694,27,715],
  .add 1007 [44,40,219,181,43,258,55] [654,676,675,392,656,614,635],
  .add 1008 [43,47,55,24,33,59,63] [995,996,1000,76,365,368,370,374,30,511,718,532,716,553,696,574,594,613,1005,1004,1006,1007,426,82,673,715,694],
  .add 1009 [48,219,52,33,296] [996,653,716,673,696,694,675,715,654,82],
  .add 1010 [219,416,47,55,33,59,63] [995,996,66,28,58,30,112,719,718,730,1009,447,210,833,813,793,772,751,162,164,654,715,674,694],
  .add 1011 [49,218,416,337,47,18,24,28,33,59] [995,996,1000,447,210,373,368,833,770,511,791,532,812,553,68,574,633,594,613],
  .add 1012 [14,396,48,319,52,18,55,197,59,63] [995,996,813,750,30,793,770,718,772,791,751,812,162,164,68,715,631,694,652,673],
  .add 1013 [394,104,218,319,55,33,179,59,63] [995,996,811,750,374,611,30,791,769,718,771,770,789,751,210,810,162,164,467,68,715,631,694,652,673],
  .add 1014 [26,395,48,434,47,18,55,197,59,63] [995,831,853,852,112,28,58,833,197,719,1012,730],
  .add 1015 [47,55,24,33,179,59,63] [996,1000,66,406,446,112,58,1008,370,368,611,955,719,998,935,730,915,750,894,873,853,1010,634,1011,615,596,576,555,534,1013,1014,81,633,613,612,594,217,574,511,553,532],
  .add 1016 [17,319,37,492,18,55,59,63] [996,234,394,76,198,913,58,751,892,998,772,871,793,851,813,832],
  .add 1017 [319,122,37,27,492,55,33,197,59,63] [995,996,1000,533,9,383,325,1016,481,511,513,532,492,67,192,258,20,327,913,1012,892,832,871,851],
  .add 1018 [27,218,55,24,33,179,59,63] [996,1000,81,633,461,58,1015,370,611,613,612,955,719,934,594,574,553,1017,730,92,99,511,532],
  .add 1019 [198,14,12,20,26,474,18,24,28,179,59,63] [995,996,1000,613,612,87,594,719,998,574,729,553,532,512,511,492,234,394,481,749,894,402,770,873,791,853,812,833],
  .add 1020 [17,237,41,52,33,296] [995,8,673,19,694,715],
  .add 1021 [7,218,55,24,33,179,59,63] [995,996,99,112,113,114,189,211,441,634,1018,374,461,370,30,719,998,615,955,718,729,596,934,576,914,555,1019,534,632,633,652,68,1020,513,492,481,60,749,770,791,812,833,853,873,893,894,913,74],
  .add 1022 [39,9,52,319,26,492,18,55,197,59,63] [996,74,128,83,473,1012,913,833,893,853,873],
  .add 1023 [20,237,52,16,415,12,319,26,200,492,18,55,24,28,197,59,63] [995,996,1000,511,851,615,914,58,30,532,596,998,718,553,576,871,574,555,594,534,614,513,492,481,1022,894,892,873,913,852,392,431,673,715,694],
  .add 1024 [21,453,358,319,492,55,63] [995,274,20,751,913,772,892,473],
  .add 1025 [39,52,104,358,12,319,26,492,18,55,197,59,63] [996,473,1022,772,481,751,492,234,513],
  .add 1026 [52,358,415,12,217,319,26,200,492,18,55,24,28,197,59,63] [996,851,615,914,58,596,998,576,871,555,1024,534,1025,894,892,873,913,852,76,513,1023,492,652,481,135],
  .add 1027 [199,319,26,218,492,55,24,33,197,59,63] [996,632,633,750,634,914,370,374,58,177,68,769,895,998,789,875,810,855,831,835,851,814,871,793,1026,467,365,751,913,772,892,473],
  .add 1028 [218,55,24,33,179,59,63] [995,996,1000,1018,370,374,611,1015,1021,461,58,955,719,998,934,730,1027,613,612,594,1016,574,511,553,533,532,1013,20,831,913,851,893,871,873,1024,853,793,833,813],
  .add 1029 [455,219,492,33,59,63] [995,996,893,914,30,913,894,718,365,83,1009],
  .add 1030 [23,181,258,43,219,55,59] [995,996,68,429,1007],
  .add 1031 [11,52,219,55,296,63] [995,996,162,164,654,715,674,694],
  .add 1032 [43,416,219,55,24,33,59,63] [995,996,1000,365,20,834,76,370,374,30,58,511,718,719,532,716,1009,1031,729,553,696,210,749,574,770,594,791,1030,814,812,793,833,772,69,751,730],
  .add 1033 [52,472,219,55,33,59,63] [995,996,374,30,58,718,719,998,1009,1031,729,210,83,749,770,892,791,871,811,851,832,831,813,69,793,730,772,751],
  .add 1034 [396,339,53,472,18,63] [995,996,813,771,87,793,791,998,772,811,812,13,199,831,892,851,871],
  .add 1035 [55,24,33,179,59,63] [995,996,1028,374,1015,461,58,955,719,998,934,1029,873,853,1032,913,1033,467,113,730,751,1034,832,833,851,409,871,892],
  .add 1036 [397,416,472,53,34] [995,832,833,851,409,871,892],
  .add 1037 [339,27,396,472,53,63] [995,996,13,409,1034,87,772,892,998,792,871,811,812,830,236,850],
  .add 1038 [27,396,319,46,53,42,530,33,63] [995,996,13,409,750,954,87,770,934,998,790,913,809,1037,892,828,751,871,351,848,850,869,830,890,810,911,289,932,953],
  .add 1039 [11,432,26,337,53,33] [351,769,850,788,829,809,808,790,789,770,142],
  .add 1040 [432,396,53,42,530,33,59,63] [995,996,851,954,28,113,87,934,719,998,913,730,750,1038,1039,831,751,811,771,1034,792,790,479,772,809,79,829,953,849,932,869,911,890],
  .add 1041 [53,42,219,530,33,59,63] [995,996,954,28,113,87,934,719,998,913,1029,730,873,853,1036,1040,871,891,892,911,479,932,1034,953,751,161],
  .add 1042 [493,49,52,219,530,296,63] [996,933,954,953,934,85,436,715,654,694,674],
  .add 1043 [47,414,14,49,33,63] [995,996,447,831,66,87,811,719,791,729,770,748,750,768,730,789,105,810],
  .add 1044 [377,46,396,38,42,530,33,34] [996,811,812,830,289,849,953,869,932,890,911],
  .add 1045 [336,52,219,33,59,63] [995,996,750,30,87,718,719,729,730,749,441,164,654,715,674,694],
  .add 1046 [7,393,19,432,49,59] [996,69,829,360,850],
  .add 1047 [31,124,45,11,16,49,59] [995,459,5,534,135,513,481,492],
  .add 1048 [42,219,530,24,33,59,63] [995,996,1041,87,30,370,1045,719,998,718,1009,373,210,83,1042,770,913,790,892,809,871,828,851,832,1043,1044,792,791,772,1046,730,751,164,457,715,694,674,655,654,636,616,596,576,555,1047,850,848,830,869,810,890,289,911,953,932],
  .add 1049 [394,357,43,63] [811,790,791,810,249],
  .add 1050 [11,395,434,16,49,52,43,219,24,28,59,63] [995,996,164,457,148,30,831,718,852,715,694,674,655,654,636,1047,616,555,596,576],
  .add 1051 [31,16,49,52,20,43,219,24,28,296,59] [996,459,431,348,715,694,674,655,654,636,135,616,481,596,492,576,513,555,534],
  .add 1052 [219,530,24,33,59,63] [995,996,1048,365,370,87,30,1045,20,719,998,718,1009,373,210,83,1042,1051,770,1029,1049,873,830,1050,852,850,832,1043,831,871,69,892,730,912,751,932,772,953,792,289,812],
  .add 1053 [359,22,30,38,512,33,34] [996,792,935,812,916,832,896,852,875,873,854,894,834,914,814,934,793,66],
  .add 1054 [49,43,218,512,24,33,59,63] [995,996,1000,373,210,83,634,935,370,87,20,511,916,719,998,532,896,729,553,875,574,594,613,614,633,348,457,68,854,749,1053,770,772,1049,751,730,69,833,831,812,852,791,873,253,894,934,914],
  .add 1055 [46,14,376,455,43,530,63] [995,996,893,954,87,912,934,719,932,914,729,953,894,161,411,749,791,770],
  .add 1056 [336,104,59,63] [995,996,750,87,719,729,730,749,189,234,60,513,481,492],
  .add 1057 [11,48,52,20,218,24,28,33,296,63] [996,1000,234,164,634,511,715,532,694,553,673,574,594,613,614,632,633,652,362],
  .add 1058 [181,337,48,43,218,530,33,59,63] [995,996,613,634,365,30,87,632,633,614,718,998,362,390,652,673,694,715,476,85,431,770,953,1049,933,830,914,850,894,871,873,892,852,912,831,932,317],
  .add 1059 [22,357,14,38,37,17,10,43,530,33,63] [996,1049,398,222,954,719,998,1053,935,772,916,751,896,730,875,92,854,833,831,812,852,791,873,66,1055],
  .add 1060 [37,17,84,10,337,43,530,33,59,63] [394,198,770,1059,170,402,492,481],
  .add 1061 [43,24,33,179,59,63] [995,996,1000,20,1035,365,30,370,87,974,718,719,998,954,1052,729,1054,1057,749,1058,594,574,553,532,512,511,222,1060,612,632,633,1020,1004,652,934,228,441,403,914,730,894,751,873,771,852,1049,831],
  .add 1062 [17,434,395,52,41,217,33,59,63] [996,421,718,1020,652,228,219,831,852],
  .add 1063 [38,395,52,122,41,217,48,42,530,33,59,63] [995,996,1000,830,421,954,87,849,718,935,998,869,915,890,894,911,873,1062,511,532,368,422,932,652,953,673,85,694,715],
  .add 1064 [21,491,397,39,41,436,530,33,59] [368,258,932,833,953,854,260],
  .add 1065 [357,52,122,41,217,48,42,530,33,59,63] [995,996,1000,790,421,68,954,87,810,718,935,998,1063,915,479,895,791,875,812,832,851,871,891,911,1064,532,511,1020,652,228,219,833,854],
  .add 1066 [395,52,122,41,217,48,42,530,33,59,63] [995,996,1000,1063,1065,533,87,16,771,1056,719,770,79,953,933,913,893,873,1062,511,532,99,258,730,831,751,852,5],
  .add 1067 [52,122,41,217,48,42,530,24,33,59,63] [995,996,1000,1065,1066,533,421,68,1052,87,370,771,810,1056,718,719,769,789,242,532,1057,511,751,1020,730,652,441],
  .add 1068 [53,42,530,33,59,63] [995,996,28,113,954,87,934,719,998,913,730,893,873,853,1036,1040,871,891,892,911,479,932,1034,953,751,161],
  .add 1069 [19,413,472,57,59,63] [995,996,479,71,87,892,850,998,871],
  .add 1070 [48,217,41,42,530,24,33,59,63] [995,996,421,68,1068,1052,370,87,718,1067,634,719,998,553,729,574,594,614,362,652,673,694,715,85,164,476,953,749,770,933,790,913,810,893,830,873,1069,853,791,812,832,833,851,317,871,932,891,911],
  .add 1071 [47,18,416,49,218,24,33,59,63] [368,634,370,615,1011,596,1056,576,534,555],
  .add 1072 [18,49,41,42,530,24,33,59,63] [995,996,210,83,68,954,1052,87,935,719,998,915,729,894,748,873,768,853,789,1071,810,934,913,892,871,851,832,831,1044,69,791,730,770,750],
  .add 1073 [49,41,42,530,24,33,59,63] [995,996,1000,373,210,83,1072,68,954,1052,370,87,511,242,66,634,719,998,532,934,729,553,913,748,574,892,768,594,871,788,614,851,808,457,832,1046,1044,730,792,751,772],
  .add 1074 [19,122,37,48,41,52,42,218,512,24,33,59,63] [996,1000,479,252,242,66,533,398,331,421,68,974,532,934,1056,719,998,718,511,913,1057,198,892,770,871,790,851,810,832,831,1044,92,792,730,772,751],
  .add 1075 [20,358,41,24,33,179,59,63] [995,996,1000,421,177,370,1035,1061,87,718,974,1068,1073,719,1009,1057,954,1070,935,632,915,613,612,594,574,553,1074,532,511,198,772,1019,751,92,730],
  .add 1076 [14,319,21,434,18,337,22] [995,770,853,791,834,812,814,832,793,852,772,5,751],
  .add 1077 [434,41,24,33,179,59,63] [995,996,853,421,68,370,1035,1061,87,834,718,974,1068,1073,719,998,814,1009,954,1070,632,613,612,594,574,553,533,1074,1056,793,769,1075,789,99,368,810,730,1076,79,192,953,831,932,851,911,871,891],
  .add 1078 [41,24,33,179,59,63] [995,996,1000,1077,370,1035,1061,87,974,1073,998,954,1070,873,935,632,893,915,613,612,913,894,594,934,394,574,368,511,553,532]
]

private def lrat_Z32_B_c1 : List LRATStep := [
  .add 1079 [47,20,24,33,179,59,63] [995,996,1000,66,1078,370,1035,1061,87,974,719,998,954,1052,935,633,915,613,612,594,574,553,532,511,234,198,394,217,894,1019,873,189,853,730,833,751,813,772,793],
  .add 1080 [20,24,33,179,59,63] [995,996,1000,1079,1078,370,1035,1061,87,974,719,998,954,1052,934,634,633,913,615,613,612,596,594,576,574,555,553,534,532,1056,511,234,198,394,770,892,790,871,809,851,832,1044,792,791,772,751,730,360,92,850,829],
  .add 1081 [17,319,46,37,42,530,33,59,63] [996,234,198,394,751,398,954,772,998,934,792,913,1044,892,832,871,851],
  .add 1082 [397,472,21,33,34] [832,893,851,873,871,853,892,833,258],
  .add 1083 [14,38,319,46,21,337,42,530,33,34] [995,996,770,954,790,934,809,913,828,1082,892,1044,871,792,772,751,5,850,848,830,869,810,890,289,911,953,932],
  .add 1084 [38,319,46,21,337,42,530,33,34] [995,996,1083,769,79,192,788,953,807,932,827,911,890,869,849,848,829,5,809,751,790,771],
  .add 1085 [22,375,26,18,396,434,319,21] [995,812,810,791,831,771,852,751,5],
  .add 1086 [24,33,179,59,63] [995,996,1080,1035,1061,99,368,87,974,719,998,954,730,934,750,1084,913,769,258,479,893,1082,789,873,813,1085,793,199,770,772,791,751,811,5,831,852],
  .add 1087 [21,25,33,59,63] [995,996,268,99,368,312,87,20,974,719,998,954,730,934,750,1084,913,770,258,479,893,1082,791,873,813,811,793,831,772,852,751,5],
  .add 1088 [513,59,63] [954,955,974,461],
  .add 1089 [379,26,179,25,33,492,59,63] [995,996,813,914,87,833,895,998,853,875,873,855,854,893,1029,835,913,814,297,68,612,633],
  .add 1090 [43,31,48,179,25,33,296,63] [995,996,365,431,297,21,715,612,694,632,673,652],
  .add 1091 [53,338,33,55,59,299] [995,113,467,730,751],
  .add 1092 [336,200,20,25,28,59,63] [995,996,1056,87,534,719,554,729,574,749,594,151,614],
  .add 1093 [11,52,48,179,25,296,63] [995,996,164,151,21,715,612,694,632,673,652],
  .add 1094 [417,48,179,25,33,492,296,63] [995,996,853,914,87,895,998,875,873,854,893,1090,913],
  .add 1095 [27,65,218,16,39,20,28,55] [995,996,81,176,492,633,513,613,534,594,554,574],
  .add 1096 [43,416,39,179,25,33,55,59,63] [995,996,20,365,76,74,411,611,72,306,312,83,87,481,718,1093,719,1009,729,1095,749,833,770,1012,791,730,812,108],
  .add 1097 [396,39,179,25,33,55,59,63] [995,996,813,611,72,374,312,83,87,793,718,719,772,729,1091,1012,1093,730,749,108,770,812,791],
  .add 1098 [39,179,25,33,55,492,59,63] [995,996,1097,72,268,306,83,718,1094,1096,833,913,81,409,1033,633,612,394,325,1095,481],
  .add 1099 [415,48,38,179,25,33,492,296,63] [995,996,851,914,87,894,998,873,871,852,892,1090,913],
  .add 1100 [48,179,25,33,55,492,59,63] [995,996,611,1098,72,268,374,306,312,87,718,719,1099,729,832,813,793,772,1091,1093,1009,1012,749,730,770,189,791,811,812,831,68,633,613,612,594,325,92,574,481,554,492,534,513],
  .add 1101 [11,52,40,179,25,55,296,63] [151,1031,633,612],
  .add 1102 [338,179,25,33,55,492,59,63] [995,996,1100,21,72,1098,374,268,914,306,312,87,373,419,302,718,894,719,998,481,716,873,729,1091,696,1101,676,749,751,656,770,730,635,791,189,69,811,492,831,513,851,852,534,871,554,892,574,913,594,297,614],
  .add 1103 [179,25,33,55,492,59,63] [995,996,1100,1102,72,1098,374,268,914,306,312,87,373,419,302,772,718,894,998,481,793,716,873,813,1089,853,832,327,834,851,852,492,814,871,513,892,534,913,554,365,297,574,696,612,594,1030,633],
  .add 1104 [25,33,55,492,59,63] [995,996,1000,1001,1103,374,268,306,312,87,999,530,719,998,552,550,532,570,512,511,590,8,118,76,481,913,492,893,6,189,311,873,610,730,853,1012,832,833,851,176,871,892],
  .add 1105 [33,55,492,59,63] [995,996,1000,1001,1002,374,1104,370,87,549,1086,719,998,570,999,590,551,531,530,511,99,20,274,8,730,913,1016,751,1082,610,771,813,1034,791,793,1012,811,1024,192,871,831,851],
  .add 1106 [178,48,24,55,492,59,63] [995,996,1000,1001,1002,999,549,1105,30,87,551,569,589,591,718,719,998,531,530,570,512,511,20,274,14,63,65,264,913,715,492,893,481,873,345,127,853,610,631,652,673,694,113,1036,730,1034,751],
  .add 1107 [21,199,36,238,53,24,55,492,59,63] [995,996,1000,20,274,655,113,1105,87,913,719,998,893,730,873,751,853,771,1036,790,1034,1037,809,479,242,829,892,633,635,871,654,614,850,264,593,219,572,511,551,531],
  .add 1108 [28,20,36,238,53,24,32] [995,1000,1001,530,655,551,636,572,616,593,595,614,574,634,635,553,654,186,532,512,511,492,130,481],
  .add 1109 [36,238,53,179,24,55,492,59,63] [995,996,1086,612,1107,1108,25,440,633,654],
  .add 1110 [29,199,238,53] [995,996,25,440,633,654],
  .add 1111 [53,48,24,55,492,59,63] [995,996,1000,1106,1105,466,30,113,87,718,719,715,730,695,675,655,1109,636,67,9,617,1016,597,511,532,553,573,593,613,1110,576,574,555,595,534,615,513,634,635,654,186,17,492,481],
  .add 1112 [57,20,10,45,358,28,202,24,32,59,299] [995,996,1000,231,617,511,597,532,576,553,555,574,534,595,513,616,476,17,772,481,751,492,730,189],
  .add 1113 [45,41,28,48,24,55,492,59,63] [995,996,1000,1001,422,162,252,81,68,1111,1105,26,914,30,87,530,895,718,719,551,875,716,729,572,855,696,749,593,835,675,769,814,655,789,793,636,810,1112,831,715,851,694,871,673,653,634,615,614,595,574,553,532,511,76,394,913,892],
  .add 1114 [17,37,453,55,492,59] [996,76,394,913,892],
  .add 1115 [21,337,18,26,22,55,492,63] [995,996,20,769,87,913,789,998,893,810,873,831,853,851,833,871,812,892,791,473,770],
  .add 1116 [41,28,48,24,55,492,59,63] [995,996,1000,1001,252,81,68,1113,1111,1105,30,87,718,998,716,696,675,654,634,615,595,574,553,533,1056,769,1115,789,530,532,810,551,511,831,572,851,593,871,614,1114],
  .add 1117 [219,17,52,48,296] [996,653,716,673,696,694,675,715,654,231],
  .add 1118 [17,337,40,52,179,48,55,492,59,63] [995,996,30,87,718,719,998,1117,633,612,1114,198,9,871,770,1016,851,791,730,811,92,831],
  .add 1119 [28,48,24,55,492,59,63] [995,996,1000,1116,1111,1106,1086,30,87,611,718,719,998,716,696,675,655,635,615,595,574,553,533,1056,1118,511,513,531,532,551,20,572,913,593,893,613,614,873,633,9,853,653,654,673,17,694,481,715,492,476,189,730,1012,832,833,851,176,871,892],
  .add 1120 [219,200,103,29,52,48,24,32,296] [995,653,673,694,715,397,14,614,532,593,553,573],
  .add 1121 [40,103,29,52,179,48,24,32,296] [995,996,611,716,631,696,675,655,635,1120,633,613,612,593,397,573,715,553,694,532,673,264,652],
  .add 1122 [122,18,26,22,103,55,492,59,63] [533,532,1115,1056],
  .add 1123 [21,18,26,22,55,492,63] [995,996,1115,274,87,749,719,729],
  .add 1124 [336,181,41,52,55,296,63] [995,996,750,87,719,729,730,749,1031,153,634,614],
  .add 1125 [11,217,52,48,55,296,63] [995,996,164,162,715,652,694,673],
  .add 1126 [44,181,29,52,48,296] [995,613,716,632,696,652,675,673,654,694,634,715,614,397],
  .add 1127 [13,10,18,26,41,436,59,299] [995,996,68,357,189,854,730,833,751,812,771,791],
  .add 1128 [15,453,29,55,492,63] [995,473,7,892,913],
  .add 1129 [103,48,24,55,492,59,63] [995,996,1111,1119,1106,914,1105,30,87,718,998,1121,252,81,68,1122,553,573,593,1126,1124,769,789,810,831,851,871,1128,770,791,812,833,853,873,893,894,913,403],
  .add 1130 [48,24,55,492,59,63] [995,996,1000,1111,1129,1119,1106,87,511,719,234,65,729,749,1118],
  .add 1131 [102,65,434,49,59,63] [995,996,1000,512,511,492,327,459,210,87,234,189,852,719,730,831,751,811,772,792],
  .add 1132 [376,432,10,49,59,299] [996,792,210,729,772,749,751,770,730,790,791,809,1046],
  .add 1133 [432,10,29,49,55,59,63] [995,996,851,210,87,832,719,813,1132,811,831,248,69,793,730,772,751],
  .add 1134 [7,377,181,43,416,49,55,278,59] [995,996,113,69,392,833,696,614,812,634,1030],
  .add 1135 [396,359,377,43,63] [813,812,793,249],
  .add 1136 [377,181,43,10,434,49,55,59,63] [995,996,853,392,428,210,87,834,614,718,719,634,716,1134,730,751,772,1135,832,833,852,248,431,793,715,814,695,1030],
  .add 1137 [10,29,24,55,492,59,63] [995,996,370,1130,914,210,87,83,78,1133,894,719,998,481,871,873,729,1131,892,749,913,770,1049,20,532,553,573,593,1136,791,248,240,831,852],
  .add 1138 [29,24,55,492,59,63] [995,996,1000,370,1137,1130,30,234,164,162,274,457,718,511,715,532,695,553,676,573,656,593,614,634,635,1031,25],
  .add 1139 [11,28,49,24,32,55,296,63] [995,996,1000,234,164,162,274,457,511,715,532,695,553,676,574,656,595,636,616],
  .add 1140 [41,357,416,55,59] [996,252,81,68,791,833,812],
  .add 1141 [43,122,55,63] [995,996,1000,76,20,511,532],
  .add 1142 [432,10,49,55,59,63] [995,996,851,210,87,832,719,813,1132,811,831,248,69,793,730,772,751],
  .add 1143 [24,55,492,59,63] [995,996,1130,1138,914,1105,30,87,210,83,894,718,719,998,873,1139,729,1142,749,871,770,892,913,1141,1049,552,572,593,1136,791,248,240,831,852],
  .add 1144 [259,55,296,59] [695,716,715,696,466],
  .add 1145 [19,57,55,492,59,63] [995,996,248,479,164,71,914,1143,87,894,312,719,998,873,729,852,749,831,770,1049,790,913,809,1069,829],
  .add 1146 [43,357,57,44,28,32,55,436,59,63] [995,996,1141,431,86,854,552,718,1140,572,1144,593,613,1007,633],
  .add 1147 [414,57,55,492,59,63] [995,996,1000,1001,832,86,466,164,1105,1143,1145,87,813,718,21,268,306,312,719,793,1144,530,729,772,550,749,751,570,770,730,591,791,811,812,831,68,69,1118,675,511,654,532,633,552,613,572,593],
  .add 1148 [57,55,492,59,63] [995,996,1000,1001,86,466,164,1147,914,1105,1143,87,718,851,895,21,268,306,312,719,998,1144,871,875,530,729,550,749,570,770,591,1146,913,893,892,873,83,853,675,1140,654,1118,633,511,613,532,593,552,572],
  .add 1149 [216,20,28,25,32] [995,1000,1001,632,530,613,550,593,570,572,591,552,611,532,631,511,221],
  .add 1150 [41,276,25,32,55,418,59,63] [995,996,1000,419,221,695,21,268,306,252,81,312,68,87,675,511,1149,835,814,719,654,532,652,793,634,552,673,772,572,694,593,113,614,730,151,751],
  .add 1151 [16,40,258,20,28,25,32] [995,996,1000,511,676,21,532,656,552,635,572,615,593,595,613,614,574,633,6,554,654,534,675,513,12,492,481],
  .add 1152 [181,55,492,59,63] [995,996,613,914,1105,1143,1148,87,30,895,21,268,306,998,718,875,1144,715,855,676,1150,656,1151,633,635,234,654,614,675,1114,1142,871],
  .add 1153 [55,492,59,63] [995,996,1001,1152,914,1105,1143,1148,87,30,594,593,895,268,306,998,718,574,572,875,530,1144,715,554,552,855,550,1150,534,532,1141,570,1151,1056,512,913,591,4,893,481,873,492,1131,311,1118],
  .add 1154 [121,84,140,28,198,32,17] [995,550,551,4,570,481,591,492,612,6],
  .add 1155 [25,21,84,17] [995,167,4,492,481],
  .add 1156 [84,140,28,198,48,32,17,44,40,296] [995,996,1001,1002,1154,530,1155,549,570,591,611,612,631,80,652,673,694,715,182,233,492,481],
  .add 1157 [28,198,48,160,32,17,44,40,46,59,63] [995,996,572,87,1088,30,552,998,934,718,533,1153,1156,1056,974,512,531,532,550,551,20,570,312,591,770,612,790,394,396,809,953,932,911,890,869,849,830,829,810,256],
  .add 1158 [103,122,29,198,48,32,40,59,63] [995,996,531,532,306,30,551,718,999,1121,612,67]
]

private def lrat_Z32_B_c2 : List LRATStep := [
  .add 1159 [21,84,177,276,29,48,10,44,40,492,59,63] [995,996,20,63,913,87,492,893,719,998,481,873,345,127,853,610,631,652,673,694,113,1036,730,1034,751],
  .add 1160 [198,48,160,32,17,44,40,46,59,63] [995,996,1001,1002,1157,573,344,234,306,1088,30,553,549,934,718,1158,569,715,512,589,1159,530,551,999,611,612,631,127,652,481,673,492,694,336],
  .add 1161 [48,160,32,17,44,40,46,59,63] [995,996,1160,234,87,1088,30,633,719,998,934,718,654,1117,1153,675,113,974,695,730,715,751,85,771,953,790,932,809,912,893,873,853,1036,1034,1037,1069,829],
  .add 1162 [43,359,434,17,63] [996,792,222,1135,852,832],
  .add 1163 [432,49,10,59,299] [996,851,1132,210,832,811,813,812,830,831,850,236,69,793,730,772,751],
  .add 1164 [49,17,492,59,63] [995,996,83,210,234,914,87,894,719,998,873,729,1163,749,871,770,892,913,1162,222,1049,772,852,831,751,69,730],
  .add 1165 [32,180,17,44,40,46,59,63] [593,1088,1161,934,1164],
  .add 1166 [179,7,17,44,40,46,59,63] [995,996,611,1,113,234,1088,30,631,719,934,718,652,729,1153,1164,673,749,974,1117,694,633,715,613,612,85,1165,198,394,92,953,1086,770,932,1099,790,912,831,809,811,829,791,1069],
  .add 1167 [7,17,44,40,46,59,63] [995,1001,189,1166,1088,592,999,934,552,1164,1161,99,530,532,551,512,4,492,481],
  .add 1168 [13,177,25,52,17,44,40,46,59,63] [995,996,189,181,6,312,234,87,1088,30,610,719,998,934,718,631,730,1153,1164,652,751,974,673,772,953,694,792,932,715,811,912,830,893,849,1069,873,869,793,853,1162,813,911,833,890,176],
  .add 1169 [25,52,198,33,17,44,40,46,59,63] [995,996,1001,4,312,306,1087,234,1167,87,1088,481,530,719,998,934,550,730,914,1153,570,751,974,590,772,1168,492,512,532,552,999,612,394,1081,894,1162,873],
  .add 1170 [21,33,339,319,337,46,59,63] [995,996,20,771,87,1088,790,998,934,1153,913,974,893,1082,1084,873,813,479,258,793,1085,772,199],
  .add 1171 [24,121,33,59,63] [1086,551,999],
  .add 1172 [52,33,17,44,40,46,59,63] [995,996,1001,234,1167,8,87,30,728,719,718,749,730,1009,751,633,1170,1169,530,1171],
  .add 1173 [33,17,44,40,46,59,63] [1172,1088,365,934,1068,1153,974],
  .add 1174 [17,44,40,46,59,63] [995,996,234,1167,1173,87,1088,30,1165,719,998,934,718,613,730,914,1153,1164,716,633,751,974,697,654,1117,677,675,656,695,635,715,614,85,198,394,953,772,894,932,792,873,912,811,853,830,1036,1069,1034],
  .add 1175 [57,472,53,59,63] [995,996,164,893,113,87,719,998,730,873,751,853,771,1036,790,1037,1034,809,829,1069],
  .add 1176 [339,42,53,46,59,63] [995,996,771,87,1088,790,998,934,809,1153,913,974,893,873,853,1036,1037,1034,829,479,849,892,869,871,890,851,850,911,831,932,810,953,354],
  .add 1177 [198,179,123,11,32,63] [613,612,593,151,573,553],
  .add 1178 [123,160,59,63] [552,573,572,553,306],
  .add 1179 [160,65,53,16,59,63] [995,996,1000,1178,511,533,531,513,492,311,70,551,572],
  .add 1180 [181,11,258,44,40,63] [613,676,656,633,635,654,614,675,457],
  .add 1181 [49,9,160,121] [995,996,78,12,572,551],
  .add 1182 [42,53,32,44,40,46,59,63] [995,996,1000,1176,113,1174,1088,30,87,511,934,718,719,531,913,730,550,1175,751,715,695,1180,593,1179,1178,481,532,1181,67,675,654,633,612,1158,591,570],
  .add 1183 [57,53,46,59,63] [996,85,466,1175,974,912,953,932],
  .add 1184 [53,32,44,40,46,59,63] [995,996,1000,113,1183,1182,1174,1088,30,87,20,511,934,718,719,998,532,914,715,730,1178,695,593,676,613,1180,656,633,751,635,654,614,675,348,83,210,894,772,873,792,1135,852,832],
  .add 1185 [49,472,84,160,121,59,63] [995,996,1181,83,210,892,1178,87,481,533,998,492,1056,871,459,327,770,850,790,829,809],
  .add 1186 [256,32,16,44,40,492,59,63] [995,1000,674,511,654,531,633,550,613,593,1178,533,532,513,20,913,1185,673,1158,652,570,631,591,611],
  .add 1187 [160,490,57,258,32,16,44,40,59,63] [995,996,1000,1178,912,511,87,533,532,531,998,1056,513,20,14,550,1185,911,572,570,675,891,551,591,654,871,312,633,851,770,612,832,790,6,492,481,402,810,812,830,791,1069],
  .add 1188 [32,44,40,46,59,63] [995,996,1174,1184,1088,30,87,934,718,719,998,1153,1186,716,974,694,696,715,85,164,953,932,912,1187,593,613,633,654,675,83,1163,892,871],
  .add 1189 [11,181,44,40,296,63] [996,164,1180,715,695],
  .add 1190 [473,257,33,530,492,46,296,63] [996,912,913,932,365,953,694,85,715],
  .add 1191 [49,472,10,59,2] [996,83,719,998,892,1163,871],
  .add 1192 [181,44,40,46,59,63] [995,996,613,1188,87,1088,30,633,934,718,654,1153,1189,674,974,1190,1191,1009,1041,365],
  .add 1193 [53,33,530,59,63] [365,1068],
  .add 1194 [57,42,44,40,46,59,63] [995,996,1000,86,85,164,1183,1174,1192,1188,87,1088,718,511,594,370,719,998,934,531,574,729,1153,913,1171,554,749,974,1191,312,1087,534,770,953,1009,532,513,790,932,633,552,911,999,891,612,871,371,851,492,832,481,402,810,812,830,791,1069],
  .add 1195 [42,44,40,46,59,63] [995,996,1000,1194,1174,1188,87,1088,30,511,934,718,531,1153,913,715,1171,974,1087,1193,532,694,552,674,999,654,611,633,631,612,652,151,673,1191],
  .add 1196 [49,472,395,43,59,2] [996,83,1191,998,892,148,871,831,851],
  .add 1197 [472,395,43,52,84,237,179,25,33,40,59,63] [995,996,830,72,87,718,998,1196,1009,1090,633,850,612,871,6,892,492,74,481],
  .add 1198 [44,40,46,59,63] [995,996,1000,1001,1195,1188,1174,1192,1088,30,20,370,365,511,594,934,718,530,532,574,1153,1171,552,554,974,312,999,534,611,1056,513,631,770,652,1049,1197,912,1190,932,673,953,12,181,481,492],
  .add 1199 [200,395,181,434,16,49,32,43,45,63] [995,996,615,614,595,21,20,17,348,575,555,481,852,534,831,513,327,492],
  .add 1200 [395,181,434,16,49,276,32,43,45,40,63] [995,996,1000,1199,511,695,21,20,635,532,676,655,553,657,674,637,694,617,137,440,597,481,574,576,595,555,616,534,348,513,852,492,831,327],
  .add 1201 [49,51,43,45,40,492,59,63] [995,996,1000,1001,85,379,56,21,914,1164,83,210,30,20,719,511,894,718,530,532,873,715,1171,1178,695,593,676,1200,657,1049,637,770,617,750,1056,597,730,534,455,555,576],
  .add 1202 [15,200,51,32,141] [995,208,343,614,572,593],
  .add 1203 [17,395,14,43,45,46,59,63] [995,996,219,76,386,228,831,429,1088,974,852,934,873,914,1055,895,812,875,833,854],
  .add 1204 [29,103,48,179,32,45,40,296] [995,996,440,21,1121],
  .add 1205 [259,46,59,63] [995,695,30,718,716,715,696,1183],
  .add 1206 [37,122,45,53,46,59,63] [995,996,1000,80,532,113,1088,87,511,934,719,998,234,198,394,914,730,894,751,873,1176,772,1162],
  .add 1207 [40,53,238,46,59,63] [995,996,1000,1198,440,113,655,1088,87,21,635,934,719,615,1153,730,974,1193,595,574,553,1206,614,1108,593,20,572,1176,551,751,531,234,511],
  .add 1208 [45,53,238,46,59,63] [995,996,1001,21,440,113,1207,655,87,186,422,636,719,530,617,730,1171,750,597,1108,576,17,555,481,534,492,513,234,198,751,770,1176,1203,1049],
  .add 1209 [43,142,41,53,63] [995,20,137,554,186,481,534,492,512,513,532,221,553],
  .add 1210 [24,103,200,28,32,53] [996,531,615,551,595,572,574,593,553,614,532,80],
  .add 1211 [53,238,46,59,63] [995,996,1000,1208,1207,1088,68,113,87,654,25,934,719,998,634,1153,730,615,974,750,1193,595,574,1209,913,1176,893,751,873,234,853,511,1036,1210,812,312,151,770,614,791,593,242,1178,532],
  .add 1212 [36,84,179,161,200,25,41,52,48,296] [995,996,614,612,21,593,632,177,652,492,673,481,694,309,715],
  .add 1213 [470,357,22,59,63] [995,996,891,790,87,810,998,830,871,849,851,869,832,890,812,479,791],
  .add 1214 [51,179,25,52,48,296,63] [995,996,85,396,612,21,715,632,694,652,673],
  .add 1215 [36,179,161,20,200,28,25,16,41,52,48,296] [1212,614,513,594,534,574,554],
  .add 1216 [20,25,16,41,48,46,59,63] [995,996,1000,21,511,1205,1088,30,68,312,306,87,532,675,934,718,719,998,552,1178,1211,654,1153,729,999,1214,1093,634,974,749,1215,953,770,932,790,1213,912,810,911,830,297,390,850,892,871],
  .add 1217 [25,16,41,48,46,59,63] [995,996,1000,1216,511,1205,30,68,312,306,87,20,1087,268,531,675,718,719,974,550,1211,729,570,591,1214,1093,953,749,932,770,911,1213],
  .add 1218 [28,44,42,32,141,24,22,48,46,59,63] [995,996,572,1205,1088,30,87,593,675,934,718,719,613,1211,654,1153,729,632,634,974,652,614,673,694,715,85,164,476,953,749,932,770,911,1213],
  .add 1219 [21,16,41,48,46,59,63] [995,996,1000,20,422,10,511,1217,1205,68,718,531,551,675,1171,999,1211,1218,14,63,1126,715,593,694,1178,673,533,652,513,632,492,612,481,127],
  .add 1220 [37,472,29,20,24,16,41,52,48,59,63] [995,996,331,127,893,397,30,68,87,481,718,998,715,873,694,673,653,634,615,595,575,555,534,1056,513,769,492,788,425,357,808,829,852,850,831,871,810,892,789,479],
  .add 1221 [42,29,16,41,48,46,59,63] [995,996,1000,370,25,306,511,1219,1205,1088,30,68,87,532,675,934,718,719,998,1178,655,1153,913,593,636,974,1220,1126,616,614,595,634,575,653,555,673,534,694,1056,513,715,769,85,164,953,932,911,891,1213,871,771,851,751,730,189,104,492,789,481,810,123,831],
  .add 1222 [36,434,14,43,45,20,24,16,41,52,202,48,59,63] [995,996,1000,1001,616,415,403,530,511,1088,30,87,1171,532,934,718,998,595,1178,1153,575,593,974,555,614,534,634,1056,653,770,673,1049,694,830,715,85,431,953,850,932,871,912,892],
  .add 1223 [29,16,41,48,46,59,63] [995,996,1000,370,25,306,1221,511,1219,1205,1088,30,87,7,532,675,934,718,998,1178,655,914,593,636,1126,403,894,873,1222,127,397,481,715,694,673,653,634,615,595,575,555,534,1056,513,770,492,1049,425,357,831,852],
  .add 1224 [16,41,48,46,59,63] [995,996,1000,511,1217,1219,1223,1205,1088,30,68,87,531,532,675,934,718,719,998,1171,553,655,1211,914,574,636,895,595,617,875,615,616,597,634,576,653,654,555,673,17,534,694,481,513,715,492,164,1112,425,357,792,854,812,833],
  .add 1225 [181,236,200,17,22,474,59,63] [995,996,613,614,234,198,394,87,632,894,719,998,652,873,729,219,228,852,749,831,770,810,790],
  .add 1226 [32,180,236,17,41,492,59,63] [995,996,1001,1002,593,221,65,68,87,1178,572,549,570,998,533,551,591,1056,530,20,422,242,913,652,632,612,198,394,770,892,791,871,812,851,832],
  .add 1227 [41,48,46,59,63] [995,996,1001,1224,221,19,1205,1088,30,68,87,234,675,934,718,719,1211,914,715,729,694,1117,749,673,634,1225,1226,1171,530,99,730,751,1170],
  .add 1228 [33,10,45,46,59,63] [995,996,1001,21,441,87,1171,728,719,530,749,730,751,1170],
  .add 1229 [21,32,198,17,45,492,59,63] [995,996,1002,20,264,234,219,228,386,21,87,913,549,719,893,570,729,873,591,749,852,612,831,198,811,770,790,791,810,213],
  .add 1230 [17,48,46,59,63] [995,996,1001,234,1227,1205,1088,30,87,1198,675,934,718,719,998,21,219,228,1228,1211,914,1117,633,613,1229,593,530,1178,551,532,999,572,512,612,127,198,394,481,894,492,873,189,852,730,831,751,811,772,792],
  .add 1231 [48,46,59,63] [995,996,1000,1227,1230,1205,1088,30,87,1198,511,675,934,718,719,998,21,531,655,1211,1153,1171,551,635,974,999,615,1121,595,574,572,553,593,533,532,613,614,513,20,633,17,913,653,481,673,492,694,189,715,730,85,164,476,751,953,772,932,792,911,811,891,830,871,1069,851,793,832,813],
  .add 1232 [21,40,46,59,63] [995,996,1000,20,1198,1205,1231,1088,30,87,21,264,676,210,83,262,934,718,657,913,1164,637,1191,892,511,164,5,457,871,531,715,616,850,1171,551,595,830,572,574,811,593,553,614,533,635,1056,655,770,674,790,791,694,810,286],
  .add 1233 [11,181,143,32,202,45,40,49,296,63] [996,164,457,614,715,616,635,595,655,574,674,440,694],
  .add 1234 [40,46,59,63] [995,996,1000,1001,1198,1205,1231,1232,1088,30,87,21,676,530,934,718,657,1171,1153,1164,637,974,511,532,553,1178,593,1233,1191,912,913,932,1201,953],
  .add 1235 [162,20,12,24,16,49] [996,1000,575,511,555,532,534,553,513,574,492,78,481],
  .add 1236 [238,183,41,49] [655,615,636,634,616,654,391],
  .add 1237 [43,276,32,41,16,49,240,63] [995,996,20,75,419,1235,595,1236,674,694,25,137,416,481,656,492,636,513,617,534,597,555,576],
  .add 1238 [183,36,276,41,49,240] [1236,616,674,636,694,656,416]
]

private def lrat_Z32_B_c3 : List LRATStep := [
  .add 1239 [46,59,63] [995,996,1000,1205,1231,1234,1088,30,210,83,68,87,676,419,75,27,934,718,719,998,1164,715,729,511,748,531,768,1171,1237,913,1191,892,457,871,1238,595,1235,5,242,850,789,830,810],
  .add 1240 [11,162,12,24,49,59,63] [995,996,234,1235,1239,131,22,481,574,492,553,513,533],
  .add 1241 [21,357,26,38,22,41,494,63] [995,996,20,242,87,915,791,998,894,812,873,833,853],
  .add 1242 [434,181,17,357,238,26,22,47,59] [995,853,790,833,810,812,831,791,852,400,219,614,654,634],
  .add 1243 [49,32,41,59,63] [995,996,1001,419,75,27,210,83,68,1239,87,1088,30,28,447,719,998,935,718,729,916,715,896,694,875,674,1236,595,1240,749,770,1241,530,1235,551,65,572,593,1242,873,894,915,1006,222,634,854,614,833,400,812,791],
  .add 1244 [336,20,32,41,59,63] [995,996,750,1056,1243,1239,87,30,533,28,719,718,1178,729,730,716,593,749,102,696,153,675,614,654,634],
  .add 1245 [183,20,32,41,59,63] [995,996,615,1243,68,1239,87,1088,30,634,28,719,998,935,718,653,1006,716,673,915,696,694,895,675,715,875,655,654,164,855,636,21,616,397,400,317,1112,835,793,814],
  .add 1246 [24,28,20,32,41,59,63] [995,996,1000,1001,530,1245,1243,68,1239,1088,30,551,595,28,935,718,572,574,593,553,613,532,511,19,1117,715,634,694,673,1004,1225,915],
  .add 1247 [28,37,20,32,41,59,63] [995,996,1246,1245,1243,1239,30,21,221,6,1149,595,28,718,652,574,673,554,694,534,715,513,309,492,481],
  .add 1248 [37,20,32,41,59,63] [995,996,1000,1247,1245,1243,1239,87,1088,30,306,65,25,22,250,332,127,397,595,719,935,718,511,481,715,575,532,694,555,1178,673,534,593,513,613,492,1004,425,915,1127,895,875],
  .add 1249 [13,436,18,10,41,59,63] [995,996,425,87,1127,719],
  .add 1250 [29,20,32,41,59,63] [995,996,1000,306,65,25,1244,1245,1248,1243,68,1239,1088,30,511,769,595,22,250,332,935,718,532,789,575,1178,810,555,593,534,1126,614,513,415,634,915,653,895,673,875,694,1249,715,492,85,481,135,123,831,852,873,893,894,913,406,933,974,953],
  .add 1251 [20,32,41,59,63] [995,996,1000,1001,530,1245,1248,1250,1243,1239,30,550,595,1246,570,574,28,718,21,221,591,554,716,511,534,696,532,513,675,1178,1212,654,634],
  .add 1252 [25,28,32,41,59,63] [995,996,1000,419,312,221,1251,68,1239,87,30,511,20,242,268,28,301,719,998,718,531,974,729,550,570,591,1093,1214,749,953,770,933,791,913,812,893,833,873,853],
  .add 1253 [16,28,32,41,59,63] [995,996,1000,511,1252,1243,1251,1239,87,1088,30,531,551,20,131,242,422,28,719,998,935,718,572,915,481,716,593,895,696,613,875,675,632,654,652,634,673,615,614,694,595,715,574,164,317,553,1127,533,492,513],
  .add 1254 [28,32,41,59,63] [995,996,1252,1253,1243,1251,68,1239,87,1088,30,234,19,20,131,242,28,998,935,718,715,915,481,1117,694,895,634,673,875,1225,1249,593,492,572,512,551,531],
  .add 1255 [32,41,59,63] [995,996,1243,1251,1254,1239,30,131,422,65,25,63,718,481,492,1126,513,593,533,1178],
  .add 1256 [41,59,63] [995,996,1000,1001,68,1255,1239,87,1088,30,370,368,66,28,998,935,718,530,916,1171,419,312,221,301,1009,511,634,532,1092,552,1178,770,999,1215,791,1214,812,833,853,1094,873,933,953,974,406,896,894,875,915,854,297],
  .add 1257 [16,104,48,377,33,59,63] [995,996,1000,511,513,1239,1256,87,1088,30,531,28,368,998,935,718,1171,532,916,1009,301,552,633,999,612,1214,6,492,481,402,812,833,853,1094,873,933,953,974,406,896,894,875,915,854,297],
  .add 1258 [179,17,48,395,33,59,63] [995,996,611,1086,1239,1256,87,1088,30,301,28,66,998,935,718,831,1117,1214,633,612,394,1099,933,953,974,1014,76,873,915,894],
  .add 1259 [48,33,28,59,63] [995,996,1001,1239,1256,87,1088,30,28,368,66,719,998,935,718,530,1009,1171,634,633,312,301,1092,613,770,594,791,574,811,554,534,1257,234,4,1258,481,592,1178,532,512,492,189,224,730,915,751,895,772,875,793,855,813,835,833,814,853,854,279,873,894],
  .add 1260 [434,33,28,59,63] [995,996,1001,853,1259,1239,1256,87,30,373,210,447,28,368,66,719,718,1043,833,530,716,852,813,1171,696,459,793,21,12,676,772,656,481,635,492,1092,513,770,534,791,554,812,574,105,594,730,1189,751],
  .add 1261 [181,43,493,49,200,59,63] [995,613,614,1239,1256,30,633,392,28,718,1042,974],
  .add 1262 [33,28,59,63] [995,996,1000,1259,1260,373,1239,1256,87,1088,30,210,83,511,28,368,66,447,998,935,718,531,873,916,716,1171,894,896,696,21,12,914,915,875,676,656,481,635,1092,1261,770,594,791,574,554,534,513,492,459,170,854,812,833],
  .add 1263 [43,122,160,49,47,63] [995,1000,1001,20,532,530,512,511,1181,224,481,492],
  .add 1264 [20,160,49,59,63] [995,996,1001,530,1178,1239,83,1088,87,1181,532,1263,935,998,481,915,1131,894,873],
  .add 1265 [17,530,21,49,59,63] [1164,1239,933,267,953],
  .add 1266 [160,49,28,59,63] [996,1178,1264,572,1239,83,1088,533,1263,262,131,935,915,481,894,873,1131,531,551,268,974,1265,513,1185,492,913,181,933,953],
  .add 1267 [55,434,181,26,14,59,63] [995,996,853,613,1239,1256,28,30,87,833,633,112,718,719,813,730,1031,751,772,792,793,811,400,831,614,852,635,71,655,715,674,694],
  .add 1268 [11,181,49,59,63] [995,996,164,457,1239,1256,28,30,614,718,635,715,655,694,674],
  .add 1269 [42,181,49,59,63] [995,996,613,1268,83,1239,1256,210,28,1088,30,87,633,1191,447,935,718,998,913,915,1042,894,974,873,1267],
  .add 1270 [49,28,59,63] [995,996,83,1262,1266,1239,1256,210,28,30,87,593,447,718,719,998,613,1268,1269,716,729,633,426,696,749,1007,654,770,974,674,1049,1042,694,831,914,715,894,431,873,852],
  .add 1271 [181,28,59,63] [995,996,1000,613,1262,1270,1239,1256,28,1088,30,87,633,935,718,719,998,653,716,1117,673,696,511,694,675,715,655,654,164,635,21,615,614,595,400,17,317,476,574,481,553,533,532,513,20,492,915,189,895,730,875,751,855,772,835,793,813,814,833,408,853,894,873],
  .add 1272 [219,140,48,52,296] [995,996,1000,716,1117,696,511,675,531,654,551,21],
  .add 1273 [45,28,59,63] [995,996,1000,1001,1002,21,1262,1270,1271,1239,1256,28,1088,30,87,549,593,935,718,998,570,1178,572,591,533,1272,551,611,1056,633,531,530,612,511,20,400,267,228,198,394,1229,915,770,894,933,791,873,953,811,1014,974],
  .add 1274 [17,28,59,63] [995,996,234,1262,1270,1271,1273,1239,1256,28,30,87,593,718,719,998,1178,572,1117,729,633,749,1156,512,531,532,550,551,20,267,570,312,301,268,591,770,974,612,953,400,394,933,791,913,811,892,831,871,851],
  .add 1275 [28,59,63] [995,1000,1262,1270,1271,1274,1239,1256,28,30,593,511,718,1178,572,531,532,533,1272,550,551,131,513,633,570,481,591,492,612,6],
  .add 1276 [103,48,59,63] [995,531,1239,1256,28,30,1275,718,306,370,1121,551,999],
  .add 1277 [179,236,198,17,84,337,29,40,47,494,59,34] [995,611,612,250,631,198,394,217,127,652,770,481,219,791,492,811,224,831,915,852,894,873],
  .add 1278 [48,59,63] [995,996,1000,1001,1276,1239,1256,28,1275,87,306,1088,30,512,511,22,719,998,935,718,1117,344,729,715,633,749,694,673,1277,999,551,530,131,63,481,492],
  .add 1279 [42,17,59,63] [995,996,234,1239,1275,1278,87,370,1088,250,83,210,447,1269,719,998,935,593,915,1264,894,1265,873,974,853,112,833,730,813,751,793,772],
  .add 1280 [17,59,63] [995,996,1279,1239,28,1275,1278,370,30,20,76,1164,718,1264,974,593,1042,1261,634],
  .add 1281 [43,59,63] [995,20,1239,1256,28,1275,1278,370,30,1264,426,718,593,716,613,696,633,676,654,656,674,635,694,614,715,397],
  .add 1282 [29,59,63] [996,1278,1280,1281,370,78,1269,481,593,1178,1264,533,63,513,492],
  .add 1283 [59,63] [1275,1282],
  .add 1284 [40,181,276,44,21] [996,613,695,633,676,654,656,674,635,694,614,80],
  .add 1285 [493,337,200,41,32,21,141,49,63] [996,933,1256,952,993,973,972,954,953,81,935,934,1202,423,406,770,1241],
  .add 1286 [432,26,47,337,18,63] [851,769,831,789,811,809,791,829,770,850,358],
  .add 1287 [47,472,337,18,21,42,49,29,63] [995,996,447,893,769,262,87,1283,1286,873,789,719,993,871,853,891,892,833,911,408,406,931,1085,972,730,951,455],
  .add 1288 [511,26,492,41,21,63] [996,952,1256,242,993,973,972,953,1123,423],
  .add 1289 [26,46,492,337,41,21,42,63] [995,996,1288,769,242,87,932,789,998,911,809,891,829,871,849,851,869,831,890,811,810,791,199,770],
  .add 1290 [32,161,21,42,141,49,29,63] [995,996,593,264,262,14,78,87,1283,997,719,993,718,729,715,1284,242,25,694,674,654,634,614,457,749,1285,913,1287,1289,81,69,972,730,952,751,932,771,911,791,891,811,871,830,850,849,260,869,951,889,930,909],
  .add 1291 [3,7] [995,996,1],
  .add 1292 [9,13] [995,996,2],
  .add 1293 [13,7,19] [995,3],
  .add 1294 [9,25,17] [995,4],
  .add 1295 [31,11,21] [995,5],
  .add 1296 [13,37,25] [995,6],
  .add 1297 [15,43,29] [995,7],
  .add 1298 [19,55,37] [995,9],
  .add 1299 [23,45,3] [995,11],
  .add 1300 [9,25,49] [995,12],
  .add 1301 [27,15,53] [995,13],
  .add 1302 [57,21,29] [995,14],
  .add 1303 [31,61,27] [995,15],
  .add 1304 [35,39] [995,996,16],
  .add 1305 [9,45,37] [995,17],
  .add 1306 [39,51,13] [995,18],
  .add 1307 [17,57,41] [995,19],
  .add 1308 [43,21,63] [995,20],
  .add 1309 [45,25] [995,996,21],
  .add 1310 [11,47,29] [995,22],
  .add 1311 [51,23,37] [995,24],
  .add 1312 [53,41,29] [995,25],
  .add 1313 [45,35,55] [995,26],
  .add 1314 [57,41,49] [995,27],
  .add 1315 [53,47,59] [995,28],
  .add 1316 [25,47,3] [996,41],
  .add 1317 [9,7,11] [996,60],
  .add 1318 [17,11,23] [996,62]
]

private def lrat_Z32_B_c4 : List LRATStep := [
  .add 1319 [13,21,29] [996,63],
  .add 1320 [25,35,15] [996,64],
  .add 1321 [17,41,29] [996,65],
  .add 1322 [19,47,33] [996,66],
  .add 1323 [23,41,59] [996,68],
  .add 1324 [7,27,49] [996,69],
  .add 1325 [13,53,29] [996,70],
  .add 1326 [31,19,57] [996,71],
  .add 1327 [35,31] [995,996,73],
  .add 1328 [39,43,9] [996,74],
  .add 1329 [13,41,49] [996,75],
  .add 1330 [55,43,17] [996,76],
  .add 1331 [9,49,29] [996,78],
  .add 1332 [15,51,33] [996,79],
  .add 1333 [37,53,21] [996,67],
  .add 1334 [27,55,41] [996,81],
  .add 1335 [39,49,59] [996,83],
  .add 1336 [57,51,63] [996,85],
  .add 1337 [3,63] [995,996,87],
  .add 1338 [7,53,59] [995,113],
  .add 1339 [9,37,29] [995,127],
  .add 1340 [9,57,49] [995,138],
  .add 1341 [9,61] [995,996,140],
  .add 1342 [55,11,45] [995,162],
  .add 1343 [11,57,63] [996,164],
  .add 1344 [27,39,13] [995,176],
  .add 1345 [13,33,41] [996,177],
  .add 1346 [13,41,53] [995,186],
  .add 1347 [13,7,59] [995,189],
  .add 1348 [15,51,37] [995,208],
  .add 1349 [15,49,59] [996,210],
  .add 1350 [17,25,41] [995,221],
  .add 1351 [31,43,17] [996,222],
  .add 1352 [57,17,45] [996,231],
  .add 1353 [9,57,17] [995,233],
  .add 1354 [17,11,63] [996,234],
  .add 1355 [19,47,29] [995,250],
  .add 1356 [19,55,41] [996,252],
  .add 1357 [43,21,23] [995,263],
  .add 1358 [21,45,29] [996,264],
  .add 1359 [37,53,21] [1333],
  .add 1360 [55,11,21] [995,274],
  .add 1361 [23,51,33] [996,289],
  .add 1362 [27,25,47] [996,301],
  .add 1363 [25,49,29] [996,307],
  .add 1364 [13,25,53] [995,311],
  .add 1365 [25,15,59] [996,312],
  .add 1366 [15,51,29] [995,343],
  .add 1367 [57,17,29] [996,344],
  .add 1368 [19,55,33] [996,374],
  .add 1369 [57,37,29] [995,397],
  .add 1370 [19,47,37] [995,400],
  .add 1371 [37,53,21] [1359],
  .add 1372 [27,39,53] [995,409],
  .add 1373 [25,41,49] [995,419],
  .add 1374 [45,41,21] [995,422],
  .add 1375 [23,51,41] [996,423],
  .add 1376 [23,43,45] [995,429],
  .add 1377 [31,57,43] [996,431],
  .add 1378 [53,45,29] [996,440],
  .add 1379 [27,47,49] [996,447],
  .add 1380 [102,16] [1000,511],
  .add 1381 [120,20] [1001,530],
  .add 1382 [24,138] [1002,549],
  .add 1383 [28,156] [1003,568],
  .add 1384 [27,46,33,21,42,49,63] [1239,258,1324,262,1337,993,719,973,730,750,1084],
  .add 1385 [47,33,21,42,49,29,63] [1355,1310,368,45,262,993,719,973,729,954,749,935,1287,915,913,933,952,953,972,1332,1361,455,406,730,894,1076,873],
  .add 1386 [55,10,355,26,46,33,21,42,63] [1368,789,1239,1337,809,993,719,998,829,973,849,954,869,934,913,1123,1082,1361,813,953,793,932,911,890,473,108,772,730,751],
  .add 1387 [468,355,26,49,29,34] [889,788,869,807,849,827,829,847,809,867,789,888,239],
  .add 1388 [55,355,26,46,33,21,42,63] [1360,1386],
  .add 1389 [337,33,21,42,49,29,63] [769,1385,1283,1337,262,1384,993,719,1387,1388,973,909,972,954,930,951,934,1332,455,1361,913,770,730,893,1082,790,1084,873,1085,239],
  .add 1390 [21,42,16,49,29,63] [1319,1380,1331,1363,1283,1337,262,531,481,993,719,551,492,973,729,513,748,533,767,553,786,573,805,1290,1389,1385,750,749,1384,730,1295,1360,825,455,846,972,953,867,951,932,930,911,909,891,1387,888,871,768,239,850,199,787,829,808],
  .add 1391 [468,336,49,29,63] [889,750,1337,719,998,729,730,869,748,749,1324,849,767,1387,829,768,89,294,787,808],
  .add 1392 [375,55,470,26,7,34] [809,891,829,871,849,851,869,831,890,810,108],
  .add 1393 [336,161,42,49,29,63] [750,1391,909,1331,1283,1337,997,993,719,998,718,973,729,730,748,749,1324,455,1343,1310,953,715,930,932,695,951,911,972,1392,211,1342,768,789,1356,1368,1180,593],
  .add 1394 [7,46,26,337,42,49,29,63] [1291,455,769,1283,998,1387,993,909,973,930,953,951,932,972,911,1392,211,790,770],
  .add 1395 [356,181,40,319,337,296,49,63] [771,770,751,154,1189],
  .add 1396 [55,319,432,19,26,337,161,296,49,63] [851,1356,1368,1298,831,593,614,1395,635,790,655,809,810,674,829,286,850,694,1326,715],
  .add 1397 [19,26,161,42,49,29,63] [1393,1331,239,1355,1283,1337,769,997,1394,993,719,998,1387,718,730,973,909,954,930,934,913,892,871,851,1396,831,972,811,951,792,1366,770,772,790,751,810,292],
  .add 1398 [377,510,26,42,63] [811,933,1337,831,913,998,851,893,871,873,891,892,853,852,911,833,932,812,279]
]

private def lrat_Z32_B_c5 : List LRATStep := [
  .add 1399 [528,319,18,489,26,337,42,29,63] [952,1398,791,771,770,751,1366,1310,951,930],
  .add 1400 [356,55,319,451,337,42,29,63] [771,770,473,1283,751,1366,890,993,1310,911,973,932,953],
  .add 1401 [472,453,14,51,319,18,26,63] [893,892,161,1304,751,873,772,853,793,833,813],
  .add 1402 [319,18,489,26,337,42,29,63] [769,1399,1283,1337,789,993,998,809,973,972,829,954,849,935,869,915,1400,791,811,1398,831,953,851,1366,871,1401,913,934,406,1310,894,751,873,772,853,793,833,813],
  .add 1403 [26,161,42,49,29,63] [1393,1397,1283,1337,769,993,719,998,1387,909,1402,730,455,1394,1286,112,871,972,891,951,911,931],
  .add 1404 [468,18,337,63] [889,769,1337,789,998,809,869,828,849,847,830,867,811,810,888,791,199,770],
  .add 1405 [18,50,181,27,337,42,296,49,63] [1404,613,1269,1379,1324,1337,909,993,930,719,998,973,951,730,953,972,932,1334,911,1395,633,891,791,871,811,851,830,832,849,813,869,793,890,473,1372,772,1031,751],
  .add 1406 [50,181,27,337,42,49,29,63] [1269,769,1379,1331,1337,993,788,997,998,807,718,826,1405,239,248,972,951,930,909,888,867,847,846,828,236,808],
  .add 1407 [19,375,38,46,27,42,63] [248,809,1283,1337,828,993,998,972,952,932,911,890,869,849,848,830,236,810],
  .add 1408 [42,16,49,29,63] [1380,1390,1331,1363,1283,1337,532,997,993,998,553,718,973,573,954,1393,1403,1379,327,934,1235,913,594,1406,1336,318,1366,715,892,770,695,871,790,676,851,1407,657,832,791,1044,812,595,1375,1311,616,637],
  .add 1409 [23,163,222,51] [1375,1311,1361,637,595,616],
  .add 1410 [27,377,51,38,16,49,29,63] [1379,327,1408,1331,1363,1283,1336,316,1308,997,993,1235,718,973,715,954,695,934,676,914,657,894,1409,873,812,832,852,313,348,595,1237,616,637],
  .add 1411 [22,26,319,38,18,14,29,63] [750,1283,1337,770,993,998,791,973,812,954,833,935,853,873,894,914,915,933,934,952,953,972,427],
  .add 1412 [51,38,18,16,49,29,63] [1336,1380,1408,1331,1363,455,1366,1337,1308,997,719,532,718,730,553,715,750,573,695,770,676,791,1410,1411,1375,1311,1361,1376,593,656,614,635],
  .add 1413 [47,338,23,29,63] [1310,105,1337,751,719,730],
  .add 1414 [40,11,199,55,44,161,43,296,63] [633,1189,1031,593,467],
  .add 1415 [26,23,38,18,16,49,29,63] [1412,1380,1408,1331,1363,1297,1283,1337,1308,1376,997,993,719,998,532,718,973,729,553,953,748,573,933,768,592,914,789,894,809,873,829,853,849,833,869,813,890,793,910,772,1413,930,932,951,912,972,892,392,871,612,851,831,1049,770,749,1414,1329,1312,1124,1235,594],
  .add 1416 [23,38,18,16,49,29,63] [1415,1412,1408,1331,1363,1297,1283,1337,1379,1324,327,1308,1376,997,993,719,998,730,1235,718,973,750,953,770,932,1049,912,830,892,871,850,348,1377,313,715,595,695,616,676,636,656],
  .add 1417 [11,395,50,38,16,49,29,63] [1343,457,1310,830,1380,1408,1331,1363,1283,1337,849,1308,997,993,998,869,532,718,973,890,553,715,953,910,573,695,932,930,592,676,912,951,612,892,972,871,1342,851,850,1414,831,313,1237],
  .add 1418 [38,18,16,49,29,63] [1412,1416,1408,1297,1283,1337,993,719,998,973,729,953,748,933,768,914,789,894,810,873,1417,853,749,834,770,814,791,793,812,772,833,751,1324,730],
  .add 1419 [26,510,10,22,18,14,49,29,63] [933,1283,1337,914,993,719,998,895,729,875,749,855,770,835,791,814,812,793,833,772,853,751,873,730,893,455,912,931,932,951,112,972],
  .add 1420 [510,10,22,18,14,49,29,63] [1419,1337,1379,1324,719,998,932,730,912,751,893,772,873,793,853,814,834],
  .add 1421 [10,22,39,18,43,49,29,63] [1335,1328,1308,1363,1297,993,997,1420,973,718,952,953,972,1336,1306,337,392,453,715,1235,694,594,674,614,655,634,635,654,403],
  .add 1422 [26,22,18,16,49,29,63] [1380,1408,1418,1331,1363,1297,1283,1337,1308,1304,1421,997,993,719,532,457,1310,161,718,973,729,553,953,748,573,932,768,592,912,789,612,893,810,873,831,853,851,833,871,812,891,791,910,770,930,951,972,1342,1414,1329,1312,1124,1235,594],
  .add 1423 [22,18,16,49,29,63] [1422,1408,1418,1331,1363,327,1372,1308,1421,997,1235,1343,457,718,594,715,614,694,634,674,655,654,635,403],
  .add 1424 [27,276,36,44,39,20,16,24,49,63] [327,1372,694,1235,674,594,654,614,634],
  .add 1425 [181,36,11,44,296,29,63] [614,1343,1189,634,715,1312,654,694,674],
  .add 1426 [180,23,20,43,16,24,49] [594,1380,1235,532,170,553,593,573],
  .add 1427 [11,181,44,49,29,63] [457,1331,1425,997,718],
  .add 1428 [13,201,44,49,29] [1292,1329,1325,997,635,718,656,716,676,696],
  .add 1429 [52,201,44,296,49] [634,716,654,696,674,676,694,656,715,635,1314],
  .add 1430 [36,23,20,43,16,49,29] [1376,1331,1363,997,1426,718,614,716,1429,1428,697,1312,280,1235,678,595,658,616,637],
  .add 1431 [18,16,49,29,63] [1423,1408,1363,1283,1337,1418,1376,1308,1297,1426,993,719,998,408,1427,1430,729,749,1311,348,392,770,972,1049,951,830,930,850,910,871,891],
  .add 1432 [37,413,38,46,43,49,63] [348,392,850,1283,1337,993,998,972,871,952,892,932,912],
  .add 1433 [181,44,16,49,29,63] [1427,1408,1431,1331,1363,1297,1337,1308,239,1355,997,719,718,729,716,749,697,770,678,1049,658,830,1432,614,1429,1428,1312,365,1235,637,595,616],
  .add 1434 [180,46,19,14,43,16,24,49,63] [594,411,1308,1380,1283,1337,1235,532,993,719,998,327,1293,553,730,573,750,593,770,1368,1049,972,831,952,851,932,871,912,892],
  .add 1435 [415,46,19,43,63] [851,411,1283,1337,993,998,973,871,954,892,934,912,914,932,894,952,873,972,852,240],
  .add 1436 [395,16,49,29,63] [830,1408,1431,1331,1363,1297,239,1355,1283,1337,849,1432,997,1434,1435,993,998,869,718,1433,614,831,890,716,1378,248,910,696,972,930,676,952,951,932,1336,912,715,892,694,871,674,850,655,313,635,1237],
  .add 1437 [16,49,29,63] [1380,1408,1431,1436,1331,1363,1297,1355,1337,1308,1049,997,1434,719,532,770,718,1433,729,553,750,749,716,1378,730,696,102,244,676,1233,657,637],
  .add 1438 [43,394,337,29,63] [1049,1297,770],
  .add 1439 [14,394,49,29,63] [811,1437,1337,792,1354,719,772,751,729,730,749,1324,770,1438,791,1394,1355],
  .add 1440 [357,394,49,29,63] [790,1049,811,1439,1437,1331,1363,810,791,191,190,166,481,1403,492,573,512,553,532],
  .add 1441 [394,49,29,63] [1439,1440,1437,1337,1297,771,1354,719,751,729,730,749,1324,294,769,1394,810,1355,789],
  .add 1442 [26,15,42,49,29,63] [1349,1366,1441,1337,993,831,998,973,851,953,871,933,891,1128,911,972,931,951],
  .add 1443 [15,42,49,29,63] [1349,1366,1442,1441,1337,993,1379,830,998,973,849,953,869,932,889,911,909,890,930,473,951,972],
  .add 1444 [39,27,42,49,29,63] [1304,1335,239,318,1379,1324,1408,1443,1337,993,1354,719,973,730,953,751,932,772,911,793,891,813,871,832,851],
  .add 1445 [27,42,49,29,63] [1379,1324,1444,1408,1443,1283,1337,728,1354,993,719,998,749,973,730,770,954,751,790,934,772,1407,913,793,892,813,871,832,851],
  .add 1446 [493,42,49,29,63] [933,1408,1443,1445,1283,1337,1354,993,719,998,747,973,729,768,954,953,749,1387,934,455,909,1355,730,1402],
  .add 1447 [42,49,29,63] [1408,1443,1445,1446,1441,1337,1354,831,913,719,998,747,851,893,729,768,871,873,749,1387,892,853,770,909,239,833,1402,791,812,730,408,1394],
  .add 1448 [455,49,29,63] [893,1437,1447,1283,912,337,993,931,972,952,951,933,932,914,404,894],
  .add 1449 [49,29,63] [1437,1441,1447,1448,1337,1354,1351,1297,719,998,873,852,1162,831,772,1324,751,730],
  .add 1450 [46,528,453,27,63] [952,891,932,910,912,930,892,951,318],
  .add 1451 [19,46,7,27,413,43,63] [248,238,93,1283,850,993,871,972,1450],
  .add 1452 [453,220,24,23,46,7,27,43,63] [1450,1283,993,973,972,1141,1334,108,553,635,892,573,912,932,953,1361,1311,593,614],
  .add 1453 [46,396,7,27,337,43,29,63] [1324,100,1438,1308,1297,109,830,770,717,1451,791,697,812,677,276,1376,656,1452,871,850,1303,313,1351,718,1380,715,532,695,553,675,573,593,613,1126,1110],
  .add 1454 [396,7,27,337,43,29,63] [1453,1297,1355,105,770,812,791],
  .add 1455 [7,27,434,337,43,29,63] [1324,100,1454,1308,109,1283,832,1381,993,851,852,871,1303,313,1351,295,718,1380,551,715,532,571,695,553,591,675,573,593,613,1110,1126,1121,1334,415,972,1450],
  .add 1456 [27,434,10,43,29,63] [1308,1449,1297,1283,1337,993,719,998,729,749,1455,730,751,772,792,1135,1162,832,1380,851,852,532,871,1303,313,1377,295,552,553,718,571,573,715,591,593,695,613,675,1110,1126,1121,1334,415,972,1450],
  .add 1457 [61] [997,1341],
  .add 1458 [297] [1457,718],
  .add 1459 [279] [1458,716],
  .add 1460 [261] [1459,697],
  .add 1461 [243] [1460,678],
  .add 1462 [181,44,238,48,29] [1458,613,1126,1110],
  .add 1463 [53,23,7,43,63,29] [1458,137,1378,1325,365,434,109,1308,1449,481,715,492,695,512,675,532,1462,553,593,573],
  .add 1464 [161,216,180,29] [592,593,632,611,612,331,631],
  .add 1465 [50,23,453,7,46,548] [891,973,910,953,930,932,951,912,972,892,108],
  .add 1466 [23,453,7,43,46,63,29] [1458,1357,1376,1283,1449,1463,109,1381,993,715,550,1465,694,569,1361,1375,1311,673,589,610,652,631],
  .add 1467 [40,36,218,159,55,31,11,48,63] [1458,633,590,612,610,591,631,467,1125],
  .add 1468 [36,180,218,55,65,31,11,20,63,29] [1458,1354,1449,1380,532,552,571,1467,1312,1125,632,1464,612,573,591,554,149,534,492,513],
  .add 1469 [415,7,43,396,46,63,29] [1458,851,1435,1291,1297,1283,1449,432,1308,109,871,719,993,715,891,1466,729,973,695,910,812,675,930,791,1055,770,873,749,852,1354,106,1317,1380,951,481,532,972,1342,654,1462,594,1468,575,297,555,553,534,573,513,593,492,149],
  .add 1470 [44,217,161,276,43,63,29] [652,695,1449,673,675,694,1462,365,593],
  .add 1471 [37,394,7,43,63,29] [1458,1369,1438,1291,1297,1449,1308,715,719,729,748,749,768,1354,153,151,1380,532,553,573,592,611,631,1470,1376,1204,810,244,789],
  .add 1472 [45,36,123,11,394,220,7,355,43] [1309,1376,102,553,810,635,573,789,614,244,593],
  .add 1473 [32,180,36,123,11,238,63,29] [1458,593,552,1449,573,571,553,591,1093,612,1110],
  .add 1474 [7,43,396,46,26,63,29] [1458,1291,1308,1297,1469,1449,109,719,831,715,729,1471,1438,695,748,749,675,768,1317,1354,655,481,1380,532,552,1472,571,1462,590,1473,610,365,694,673,652,1464,631,573,1345,554,492,534,513],
  .add 1475 [43,396,46,26,63,29] [1458,1308,1297,1474,813,1283,1337,1449,993,719,998,973,730,750,1438,770,831,851,1435,871,791,793,891,812,772,910,1376,751,930,1343,1354,292,715,1380,953,951,695,532,932,972,675,912,654,1462,893,892,873,1328,852,481,1468,151,553,573,1464,1470],
  .add 1476 [339,53,37,396,46,26,63,29] [771,1475,1283,1337,790,993,998,809,973,829,954,849,934,869,913,889,1034,909,1298,930,972,952,951,1398,1366,792,772],
  .add 1477 [15,528,7,373,42,46,26,63,29] [1366,294,1291,951,808,998,930,829,909,849,889,869],
  .add 1478 [528,7,337,37,42,46,26,63,29] [952,1291,769,932,998,788,911,1477,891,770,871,790,851,809,831,829,810,849,1311,869,951,889,930,909]
]

private def lrat_Z32_B_c6 : List LRATStep := [
  .add 1479 [37,161,44,396,46,26,63,29] [1458,1369,1339,1475,1283,1337,1449,715,481,993,719,998,695,973,729,675,1462,594,593,1464,575,296,652,555,673,694,1325,1371,1476,492,534,513,1354,749,751,730,1478,972,211,1298,770,791,1044,812,108],
  .add 1480 [19,55,36,161,220] [1368,1356,593,635,614],
  .add 1481 [276,257,199,48,29] [695,694,675,1110],
  .add 1482 [468,411,57,63] [889,1343,1337,719,998,729,869,749,848,1404,1326],
  .add 1483 [161,44,396,46,26,63,29] [1458,1460,592,1479,1283,1337,1449,1475,612,993,719,998,677,632,973,729,656,652,673,1481,715,1336,1343,953,749,932,769,911,788,807,827,1482,909,930,951,972,1480,1402,789,730,1392],
  .add 1484 [138,29] [550,1382,531,1381,1380,214],
  .add 1485 [26,373,337,42,63,9,29] [769,1283,1337,345,993,719,998,1404,789,973,909,1402,730,97,953,933,1398,913,791,893,770,873,211,294,972,810,1477,831,197,852],
  .add 1486 [470,47,377,63] [891,811,1337,830,998,849,871,869,851,850,890,832,279,812],
  .add 1487 [47,14,18,63,17,21] [1283,1337,1354,267,1308,993,719,998,973,729,953,749,933,770,913,791,1486,911,931,951,972,112,406,730,892,751,871,772,851,793,832,813],
  .add 1488 [397,34,472,48,36,40,276,44,21,157] [1082,893,589,873,610,853,631,1036,652,694,673],
  .add 1489 [415,34,46,42,530,9,29] [851,954,871,934,891,913,911,893,932,873,953,852,335],
  .add 1490 [511,548,17,21] [952,973,972,953,225],
  .add 1491 [392,355,17,21] [809,788,789,808,213],
  .add 1492 [470,433] [891,870,871,890,1304],
  .add 1493 [433,54,51,490,46,566,9] [1492,912,910,911,930,1328,950,892,970,871,991,379],
  .add 1494 [43,27,394,6,14,51,21] [430,1357,719,810,730,790,750,770],
  .add 1495 [316] [728,729,1291,719],
  .add 1496 [334] [1495,748],
  .add 1497 [352] [1496,767],
  .add 1498 [370] [1497,786],
  .add 1499 [468,431] [889,868,869,888,1304],
  .add 1500 [529,566,44,103,11,24,27,48,36] [1458,971,992,991,972,1144,1360,1334,675,532,654,553,633,573,612,592],
  .add 1501 [336,411,27,29,23,9,50,42] [1495,750,749,847,1339,1331,1310,1318,276,1317,730,1380,719,1299,1337,994,1500,951,930,909,1499,848,1327,152,867,888],
  .add 1502 [411,14,27,29,23,9,50,42,376] [1458,1501,1339,1331,276,770,791,119,236,1355,345,848,994,1499,992,909,973,930,953,951,932,971,972,911,991,1334,443,1368,890,1144,869,675,215,654,1380,633,531,612,551,591,571],
  .add 1503 [14,27,29,23,9,50,42,376] [1495,1496,768,1502,828,809,790,789,770,750,749,1317,34,730,719],
  .add 1504 [336,238,20,15,24,29,23,9] [1495,750,749,1339,1318,1317,1380,730,532,719,553,1299,200,573,654,592,633,612],
  .add 1505 [3,199,238,15,29,23] [1299,200,633,654],
  .add 1506 [44,527,199,11,238,27,48,29,23] [1458,654,632,633,652,1323,1334,673,970,1481,991,715,994,1343],
  .add 1507 [11,429,20,15,27,48,36,29,23,50,42] [1458,1459,1310,1318,1301,276,1380,696,532,675,553,573,592,612,1505,998,867,887,907,928,949,1506,202,633,1121,1009],
  .add 1508 [45,318,411,15,27,23,9,50,42] [443,1299,123,291,719,994,730,991,91,970,848,949,1499,929,909],
  .add 1509 [468,411,15,23] [1499,847,848,1327,193,867,888],
  .add 1510 [3,489,15,27,23,50] [1337,328,288,994,930,992,951,972],
  .add 1511 [40,44,52,20,24,48,36,29] [1458,1459,696,1381,675,551,654,571,633,590,612,610,592,631,573,652,553,673,532,694,1380,715,1367],
  .add 1512 [27,29,23,9,50,42,376] [1459,276,1339,1503,117,1331,1301,191,696,791,675,771,1504,769,789,809,828,847,1509,1507,909,751,929,1510,1508,949,719,1511,730,1323,1334,294,970,994,991],
  .add 1513 [47,374,29] [1495,1310,1355,749,789,769],
  .add 1514 [10,374,26,29,23,9,50,42] [1495,749,790,1513,769,771,770,788,789,751,807,1485,119,827,994,1509,992,909,973,930,953,951,932,971,972,911,991,474,890,869,848,91,44,730,719],
  .add 1515 [337,11,374,23] [769,790,789,770,142],
  .add 1516 [19,3,11,46,26,29,23,9,50,42] [1496,142,1337,255,119,768,994,991,788,971,807,951,827,930,847,909,1499,888,848,867,1327],
  .add 1517 [29,23,9,50,42,412] [1458,1496,1497,1331,830,811,1512,829,809,1514,1515,1513,1317,750,730,719,1337,1516,994,787,789,992,807,768,827,33,1509,909,930,951,971,972,991,1144,339,675,1504],
  .add 1518 [529,179,566,44,15,23,9] [1458,971,992,991,972,1144,402,1349,1323,675,612,654,633],
  .add 1519 [59,123,44,15,28,23,9] [1460,402,1349,1323,1365,553,677,574,656,594,635,614],
  .add 1520 [25,546,508,3,15,391,23,50,42] [1316,1320,930,826,909,845,1509,865,827,328,36,970,886,949,907,928],
  .add 1521 [446,409] [866,845,846,865,1327],
  .add 1522 [15,527,35,11,28,23,9] [998,389,157,1318,1299,33,994,970,1380,991,532,1519],
  .add 1523 [35,18,11,23,9,50,42,412] [1458,1496,1497,998,1304,1327,389,146,787,1318,1299,1517,994,807,1380,992,826,1521,886,907,928,949,1522,768,789,809,828,829,848,1499,909,930,951,971,972,991,325,1144,1334,1360,676,532,656,552,635,572,614,592,594,593,612,574,467,633,553,1009,1300],
  .add 1524 [59,3,27,411,34,11,28,23,9,50,42] [1458,1283,402,291,1323,44,288,848,1318,994,1499,869,1380,992,909,973,930,953,951,932,972,911,1144,1360,890,532,1335,552,675,572,654,592,633,612],
  .add 1525 [3,27,411,34,11,28,23,9,50,42] [1337,1524,288,847,867,994,991,971,951,930,909,1499,888,848,152],
  .add 1526 [546,179,258,489,27,9,50] [971,929,951,949,930,970,1379,325,1334,443,675,612,654,633],
  .add 1527 [508,38,63,489,15,411,34,42] [931,930,358,911,848,890,869],
  .add 1528 [58,179,15,27,411,34,11,23,9,50,42] [1458,1459,993,1301,1509,696,909,1526,991,994,199,1527,951,972,325,1334,1031,612,633],
  .add 1529 [393,18,11,23,9,50,42,412] [828,829,1317,1318,1523,830,1517,1380,811,1525,791,719,730,750,770,117,532,552,572,592,1528,291,1519],
  .add 1530 [40,258,181,44,11,23] [676,613,656,633,635,654,614,675,284],
  .add 1531 [37,52,47,237,3,11,23] [1458,284,55,673,715,694],
  .add 1532 [411,163,508,3,15,34,11,23,9,42] [1458,1459,594,931,1299,1509,613,911,909,632,930,652,47,890,869,848,124,696,1531,614,634,1429,654,675],
  .add 1533 [18,11,23,9,50,42,412] [1496,1497,787,1523,1318,1317,1517,1529,807,1380,809,826,1515,789,1521,750,768,730,719,1337,1299,33,994,532,1519,991,971,951,1520,553,574,1532,827,288,36,328,886,970,907,949,928],
  .add 1534 [468,411,3,11] [1499,847,848,1327,152,867,888],
  .add 1535 [3,391,19,11,50,42] [1337,255,34,994,991,827,971,1534,951,909,929,930,949,155,970],
  .add 1536 [508,489,451,19,11,42] [931,930,911,245,890],
  .add 1537 [549] [992,993,994,1283],
  .add 1538 [531] [1537,973],
  .add 1539 [513] [1538,954],
  .add 1540 [495] [1539,935],
  .add 1541 [27,52,529,47,9,103,11] [1459,1537,1362,1379,696,972,1310,531,551,675,325,443,1334,572,654,592,633,612],
  .add 1542 [63,26,432,18,47,6] [1337,1286,719,750,730],
  .add 1543 [432,413,529,47,9,23,11] [1537,851,850,971,972,1317,124,1318,1310,1295,1342,155,1380,532,1541,552,1542,831,572,994,811,592,991,1518,791,44,770,719,750,730],
  .add 1544 [50,47,509,9,23,42,11] [1458,1537,1538,953,951,1318,146,1310,933,971,972,1380,913,1342,1360,155,532,1533,552,1543,572,871,592,892,408,994,991,402,1323,1144,1335,612,675,633,654],
  .add 1545 [529,566,51,47] [1537,971,972,991,446],
  .add 1546 [59,51,28,47,9,16,23] [1459,1461,291,1323,131,1315,1361,1380,658,532,696,1151,1409,553,574],
  .add 1547 [47,509,9,23,42,11] [1460,1461,1544,950,1318,1310,1361,292,1375,1311,1546,1380,994,991,970,1342,1360,658,532,1409,552,574,572,553,593,1300,614,677,635,656],
  .add 1548 [259,55,51] [1458,1459,695,696,715,460],
  .add 1549 [55,51,9,23,11] [1548,1318,1361,1375,1311,1342,1360,1530,1380,1381,532,593,552,1181,571,675,591,654,612,633],
  .add 1550 [51,509,9,23,42,11] [1459,1537,1549,950,1547,1318,1361,292,1375,1311,1317,972,970,1380,994,952,991,531,932,291,163,463,354,204,550,911,1493,719,850,730,830,750,811,1515,770,809,791,828,829,848,869,890,119,1335,1372,570,696,591,675,612,654,633],
  .add 1551 [32,198,180,141,9] [593,571,572,591,1339,612],
  .add 1552 [40,218,258,509,9,23,42,11] [1537,1538,633,1547,1550,1318,1317,613,953,951,1380,932,972,911,1360,1492,532,851,552,1551,1368,1533,849,850,1327,869,890,352,152,719,730,750,770,791,811,831,325,313,612,572,592],
  .add 1553 [41,509,9,23,42,11] [1537,1538,1323,1547,1550,1317,953,951,932,971,972,911,991,1356,1334,1492,994,1533,1337,1398,389,849,850,719,791,869,730,890,750,352,770],
  .add 1554 [258,509,9,23,42,11] [1537,1550,1553,1292,1318,951,1552,972,1342,1360,1530,654,594,675,1235,1300],
  .add 1555 [509,9,11,23,42] [1458,1537,1550,1554,951,695,971,972,715,1144,1343,991,994],
  .add 1556 [259,470,47,9,23,11] [1458,1459,1497,695,696,1492,146,1317,715,124,850,323,247,829,787,809,807,1515,827,750,848,730,869,719,890,47],
  .add 1557 [51,238,28,121,23] [1361,1311,1375,655,550,635,570,614,591,593,612,572,633,551,654,1309],
  .add 1558 [413,34,470,47,23] [849,1492,869,850,890,279]
]

private def lrat_Z32_B_c7 : List LRATStep := [
  .add 1559 [51,258,28,47,9,121,23] [1458,1361,1311,1557,675,436,445,1429,1181,614,593],
  .add 1560 [9,23,489,42,11] [1496,1555,1317,1318,931,930,1380,911,1556,1310,146,531,1559,1558,1533,142,1536,768,869,788,807,1535,719,730,750,1515,809,828,829,848,236],
  .add 1561 [31,299,47,412,19,23,11] [283,236,730,829,750,809,1515],
  .add 1562 [50,47,412,19,23,489,42,11] [1496,1537,146,155,142,929,972,768,949,951,788,970,1536,807,869,1535,719,1561,848,828,809,1515,750,730,253,105,991,994],
  .add 1563 [27,239,47,23] [1458,1459,1379,675,695,696,715,323],
  .add 1564 [259,19,23] [1458,1459,695,696,247,715],
  .add 1565 [29,142,44,32,40,36,57,258,103] [1302,532,552,553,571,1363,591,675,612,654,633],
  .add 1566 [140,19,103,23] [552,531,532,551,235],
  .add 1567 [122,29,65,16] [533,1380,513,532,492,1319],
  .add 1568 [57,30,6,13,26,472,29,23,11] [293,341,719,998,892,730,871,750,850,1515,829,809],
  .add 1569 [160,19,65,23,42,11] [1458,1539,573,1318,554,1380,1566,571,572,590,1355,1567,934,553,913,1309,235,1363,276,534,513,492,1293,1325,168,1296,1568,610,715,694,673,652,632,631,612,1345,591],
  .add 1570 [41,509,19,23] [1537,1356,1375,972,951],
  .add 1571 [55,161,240,19,11] [1342,1298,1480,656],
  .add 1572 [33,528,19,23,489] [1361,1322,930,951],
  .add 1573 [46,19,23,489,42,11] [1458,1537,1564,930,1554,676,950,1570,481,1569,1571,972,970,952,1572,951,932,593,1311,292,911,614,1530,994,635,1299,991,655,719,998,354,674,675,286,1335,694,890,715,869,104,848,730,828,750,809,1515],
  .add 1574 [51,47,181,258,23,11] [1311,1375,614,1530,635,436,655,675],
  .add 1575 [19,23,489,42,11] [1537,1573,155,1564,1560,1322,146,972,481,1569,593,1574,951,1562,931,1558,911],
  .add 1576 [49,45,412,47,18,11] [1496,1379,154,829,768,809,789],
  .add 1577 [374,220,48,45,547,32,181,28,18,23,11] [1458,1496,1515,789,1309,613,1299,1318,750,768,719,1380,730,294,202,994,633,635,991,653,614,1210,673,476,694,715],
  .add 1578 [15,27,220,48,45,181,47,11] [1458,202,1301,613,633,635,653,614,673,317,694,715],
  .add 1579 [45,412,547,32,258,181,47,18,23,11] [1458,1309,1576,830,675,613,1299,1318,1310,811,655,719,1380,791,1577,809,829,1578,770,750,730,102,633,635,653,614,1210,673,317,694,715],
  .add 1580 [54,32,258,181,527,50,47,18,23,42,11] [1458,1537,972,613,970,951,146,632,931,911,1492,1558,830,1579,811,1530,652,791,1323,991,994,1337,105,1542,1343,719,730,1379,715,750,673,770,694,1301],
  .add 1581 [200,318,123,41,32,181,47,11] [615,614,1310,595,153,574,730,553,719,1316],
  .add 1582 [49,202,41,20,32,23,11] [1329,1373,1318,284,1235,616,595],
  .add 1583 [32,258,181,527,50,47,18,65,23,42,11] [676,1580,1310,1318,1342,1360,1380,656,1530,532,636,1582,675,654,634,615,614,595,574,554,553,534,1296,513,492],
  .add 1584 [25,6,37,58,50,47,23,42,11] [1316,1362,151,146,719,994,730,991,750,971,1515,951,809,931,829,911,1558],
  .add 1585 [37,105,237,41,44,258,527,50,47,23,42,11] [1458,153,284,673,1323,675,1310,1584,654,634,615,596,576,555,534,1360,1333,970,694,991,715,994,1343],
  .add 1586 [44,258,181,527,50,47,18,65,23,42,11] [1458,1537,1530,613,1583,1318,1323,632,1345,652,492,513,1585,614,634,654,675,1563,1429,467,972,970,951,991,931,994,911,105,1542,1492],
  .add 1587 [41,356,299,45,11] [202,102,770,730,750],
  .add 1588 [258,181,527,50,47,18,65,23,42,11] [1458,1537,1586,613,1583,146,1299,1342,719,972,970,951,931,911,1492,1558,830,1576,811,791,1587,633,1009,1315,991,994,105,1542,730,1301,750,770],
  .add 1589 [3,144,20,57,47,65,16,23] [1316,555,293,534,492,513],
  .add 1590 [7,15,470,55,411,34,23] [98,108,848,890,869],
  .add 1591 [259,527,50,47,18,65,23,42,11] [1458,1459,1461,1496,1497,695,696,787,146,1310,1318,715,1315,323,807,1343,827,994,991,971,970,951,1342,1360,467,931,658,911,638,1558,829,809,1515,789,750,768,1590,730,719,1589,55,576,618,597],
  .add 1592 [3,180,28,47,65,16,23] [1316,594,1380,574,531,553,551,533,572,513,593,492,35],
  .add 1593 [21,356,432,547,33,299,47,18,23] [368,991,994,105,1542,730,192,750,770],
  .add 1594 [54,33,299,142,527,50,47,18,23,42,11] [1458,1496,1537,972,970,554,146,1310,1318,951,1380,931,911,1492,1558,830,1533,811,481,791,1593,532,534,552,553,513,572,1362,492,592,829,1364,1296,1345,809,612,633,1515,789,1009,750,768,1349,730,991,105,994],
  .add 1595 [33,527,50,47,18,65,23,42,11] [1591,1310,1318,1588,594,1592,574,719,554,1594,1360,149,534,492,513],
  .add 1596 [50,47,18,65,23,507,42,11] [1496,1497,1537,787,949,146,1310,1318,807,1595,1591,1380,1588,531,593,572,552,551,532,1362,1295,1360,827,848,972,970,869,951,931,911,1558,890,829,408,809,994,789,991,768,1365],
  .add 1597 [59,472,239,51,34,47,18,23] [1459,1496,354,1315,1563,204,696,768,675,789,1335,809,892,829,871,850],
  .add 1598 [55,51,28,23,11] [1342,1360,1548,1361,1375,1318,1530,1381,1151,593,551,572],
  .add 1599 [258,15,470,411,51,47,65,23,11] [1458,1366,1361,1318,1574,1380,593,531,572,1557,552,674,675,533,532,445,513,694,492,715,180],
  .add 1600 [21,57,470,411,34,11] [1295,158,848,890,869],
  .add 1601 [47,18,65,23,507,42,11] [1458,1459,1460,1496,1497,1537,1596,146,787,1318,1310,1361,1375,292,1598,807,1380,994,972,531,952,1557,933,1563,913,827,1597,991,970,950,931,911,1558,829,809,789,768,1599,695,696,715,445,1600,677,532,657,552,1409,1202,574,635,553,656,1309],
  .add 1602 [59,51,432,26,18,23] [1496,354,204,850,768,829,789,809],
  .add 1603 [51,57,432,26,527,18,23,11] [1311,1361,1375,292,1602,1318,994,991,1380,970,1342,1548,1598,1530,1565,593,573],
  .add 1604 [29,180,40,59,55,57,20,16,11] [1369,594,339,1342,466,1380,1511,532,1235,553,149,573,593],
  .add 1605 [57,432,26,20,509,18,65,23,11] [1458,1537,1343,950,1318,994,1603,1380,951,532,971,972,552,991,1342,1144,1323,1530,594,1604,574,572,554,593,534,149,513,492],
  .add 1606 [28,180,55,20,65,16,11] [594,1380,574,532,554,552,534,572,513,593,492,149],
  .add 1607 [59,432,26,20,509,18,65,23,11] [1458,1537,1323,1602,1605,1318,951,715,1380,972,695,532,1342,1530,594,1606,575,339,555,553,534,573,513,593,492,149],
  .add 1608 [161,44,29,58,258,396,26,509,46,23,11] [1483,994,991,971,951,1361,1375,593,1530],
  .add 1609 [55,29,58,276,396,26,20,509,46,65,23,11] [1342,695,1318,1608,1567,573,552,554,553,571,534,1363,513,492,1325,1296,149,694,591,673,612,652,632],
  .add 1610 [54,58,509,23,11] [1537,972,950,951,970,292,991,994],
  .add 1611 [142,63,41,179,20,65,16,11] [1458,554,1380,534,532,513,553,492,1373,1364,1093],
  .add 1612 [25,163,63,41,179,202,55,11] [1458,151,1373,616,1093,595,467],
  .add 1613 [53,24,41,28,55,258,20,23,11] [467,1342,676,1318,656,1380,636,1210,1582,634,675,654],
  .add 1614 [432,396,26,20,509,46,18,65,23,11] [1458,1605,1607,1610,1318,715,1342,1380,695,1609,532,676,1606,1598,552,656,613,1530,951,572,636,632,971,592,991,994,1611,574,1612,1613,1031,1125,634,284,614],
  .add 1615 [34,26,20,509,46,18,65,23,42,11] [1537,1538,1539,934,913,1318,893,873,853,833,1614,1492,871,911,892,932,952,953,971,972,1375,292,1306,1548,1598,1342,1530,994,492,594,991,513,575,339,534,555],
  .add 1616 [26,20,509,46,18,65,23,42,11] [1538,1539,1615,934,913,1327,389,893,994,874,854,833,1614,1492,911,932,952,953,971,463,991],
  .add 1617 [58,566,27,123,509,23,11] [1610,991,1342,1334,971,951,1361,1548,1598,1530,276,593,553,573],
  .add 1618 [528,59,27,159,509,46,18,23,42,11] [1458,1459,1496,952,951,1323,354,204,932,1318,1311,1361,463,768,911,1380,591,789,531,612,809,633,828,848,869,890,1372,1335,696,675,655,1557,635,276,1120],
  .add 1619 [59,20,509,46,18,65,23,42,11] [1458,1537,1323,1616,1318,1380,532,552,571,1618,972,1342,1144,1530,594,1606,575,276,555,553,534,573,513,593,492,149],
  .add 1620 [20,509,46,18,65,23,42,11] [1458,1616,1619,1318,1610,1380,1342,1334,532,1617,994,1189,594,1606,575,276,555,553,534,573,513,593,492,149],
  .add 1621 [23,489,42,11] [1537,929,1560,1575,1318,481,1380,1601,531,930,1620,1360,972,1610,952,951,932,911,1492,1602,256,1618,551,571],
  .add 1622 [18,470,27,34,51,30,22] [1496,1497,787,1492,808,850,828,830,848,810,869,789,890,768,195],
  .add 1623 [354,19,299,11] [1496,769,768,89,750,730],
  .add 1624 [143,162,48,32,52,21] [1459,573,574,696,593,1358,675,1462],
  .add 1625 [24,142,218,85,32,39,59] [553,634,512,533,531,513,551,394,571,614,591,593,612,572,633,1321],
  .add 1626 [179,216,7,11] [611,632,631,153,612],
  .add 1627 [470,27,65,51,21,59,22,11] [1458,1492,42,463,1295,850,719,1622,830,1623,810,788,790,808,828,848,1600,869,715,890,258,1335,195,1344,1372,770,492,694,750,512,673,730,531,653,550,634,615,595,1624,1625,1309,652,1626,591,571,570,552,1567,214],
  .add 1628 [236,199,21] [653,632,633,652,1374],
  .add 1629 [27,65,51,21,59,22,42,11] [1458,1459,1537,1627,1360,911,972,952,932,1315,1310,1379,1362,368,267,696,1380,675,531,655,551,572,593,613,1628,673,694,715,317,614,634,635,654,1374],
  .add 1630 [52,257,48,32,181,219,40,374,411,34,51,21,42,11] [1458,1459,1496,1537,696,694,1272,1360,675,715,972,655,1600,952,635,911,932,1202,614,768,1370,789],
  .add 1631 [53,451,374,299,510,59,42] [1338,1315,790,730,932,750,911,769,770,890,789,205],
  .add 1632 [48,32,181,40,219,52,374,411,34,51,21,42,11] [653,1630,673],
  .add 1633 [49,451,374,299,510,59,42] [1496,1335,1349,790,890,768,770,911,789,750,932,253,730],
  .add 1634 [219,48,52,374,411,34,51,21,42,11] [1458,1459,1009,1272,696,675,654,1374,1358,1632,572,593],
  .add 1635 [45,32,198,356,65,299,51,21,59] [1309,1358,613,1382,593,570,572,591,551,612,531,1348,512,770,492,750,1347,730],
  .add 1636 [14,374,26,299,510,30,59,22,42] [1496,768,790,789,788,770,808,750,829,730,850,253,1492,932,911],
  .add 1637 [65,51,21,59,22,42,11] [1498,1537,463,163,1360,806,1629,1295,719,972,827,952,848,933,869,913,893,873,852,831,810,1636,1631,1633,1332,1365,1634,634,1202,551,531,512,1380,492,141],
  .add 1638 [21,509,59,22,42,11] [1537,1360,1283,1295,972,994,952,951,163,1637,719,481,1317,131,730,932,750,1493,769,850,788,830,808,810,829,790,117,770]
]

private def lrat_Z32_B_c8 : List LRATStep := [
  .add 1639 [24,162,32,48,85,52,20] [1458,575,512,1381,532,555,551,553,534,571,574,513,591,1321,1121],
  .add 1640 [181,218,7,11] [613,634,633,614,153],
  .add 1641 [32,180,39,48,85,52,7,20,11] [1458,594,593,512,532,1639,552,1309,571,572,591,341,1626,715,652,694,673],
  .add 1642 [160,44,33,39,48,85,52,20,11] [1458,573,512,532,554,553,552,534,571,572,513,590,341,296,1350,715,610,631,694,652,673],
  .add 1643 [218,39,48,7,19,20,59,11] [1458,1317,1640,1293,1338,481,594,492,512,1641,532,441,1642,592,1626,652,673,694,715,341,574,554,553,534,513,1350,394,633,612],
  .add 1644 [14,374,510,51,20,59,22,42,11] [1458,1459,1496,768,790,789,463,163,788,770,719,808,750,828,730,106,1338,253,1636,848,696,932,1324,869,675,911,890,1643,653,654,673,104,694,715],
  .add 1645 [7,104,219,48,59,11] [1458,1317,1347,1338,1117,481,513,492],
  .add 1646 [238,201,15,11] [655,634,635,202,654],
  .add 1647 [374,510,51,20,59,22,42,11] [1458,1459,1498,1644,463,163,1332,1381,1365,1349,806,719,551,1202,1646,675,695,696,715,1338,1631,1301,730,869,827,750,848,769,1326,789],
  .add 1648 [15,48,395,510,51,121,59,42,11] [1459,1332,1365,551,1202,1646,675,696,1315,1301,932,831,911,851,1492],
  .add 1649 [53,451,395,510,59,42] [1315,932,911,1492,890,851,1372,831],
  .add 1650 [26,395,510,51,121,59,22,42,11] [831,933,463,163,913,851,719,893,1492,871,873,911,892,853,852,932,1335,833,106,245,1648,812,730,791,770,750],
  .add 1651 [219,39,48,52,51] [1458,1459,653,696,673,675,694,654,715,405],
  .add 1652 [57,39,28,47,27,52,51,20] [317,1379,1362,1381,1651,551,634,572,614,592,594,593,612,574,633,553,367,532,1380],
  .add 1653 [198,39,24,28,20,59] [613,1381,594,551,574,572,553,592,532,612,1380,394],
  .add 1654 [39,357,47,27,52,434,51,20,59,22,11] [1458,1310,1652,1379,1344,1362,1651,245,715,1653,634,791,694,632,615,812,673,832,652,852,315,135,595,1639,481,492],
  .add 1655 [47,510,51,20,59,22,42,11] [1458,1315,1310,933,463,1647,1381,163,913,810,719,893,830,1650,873,450,1379,1362,730,1648,551,750,572,770,1654,892,871,851,850,832,812,791,1326,1370,1322,715,593,694,614,673,634,653],
  .add 1656 [28,24,236,164,12,31,39,20,59] [576,1653,555,632,534,652,219,135,513,481,492],
  .add 1657 [24,19,182,12,31,39,27,52,20,59] [1458,1326,596,1335,715,694,673,1656,119,313,481,595,1639,492],
  .add 1658 [510,51,20,59,22,42,11] [1458,1655,932,463,1647,1381,163,911,810,550,719,1492,830,1650,851,850,849,324,832,869,730,812,1649,890,750,1306,1335,195,770,1651,791,634,1326,615,715,1657,694,1309,295,237,673,652,570,632,590,612,610,592,631,572,1350,552,1380,532],
  .add 1659 [18,25,12,39,414,492,30,55,299,34,20,59,22,11] [1458,1496,1309,147,1365,1335,832,339,1144,768,812,675,789,791,654,810,770,831,750,1334,730,633,1317,1640,481,492,1606,1641,1642,394,592,612],
  .add 1660 [25,12,39,414,492,30,55,299,34,20,59,22,11] [1458,1309,1659,1335,1381,339,1144,1356,1298,1368,550,675,570,654,591,633,612],
  .add 1661 [15,141,200,51] [1332,1202],
  .add 1662 [28,355,24,39,414,55,20,59,22,11] [1458,1460,1653,1335,1342,1381,1144,677,551,675,572,654,1571,633,789,1334,810,831],
  .add 1663 [18,104,29,14,24,48,12,39,414,55,299,20,22,11] [1496,768,832,1342,789,812,810,791,831,770,1334,1372,750,1511,730,92,325,513,481,492],
  .add 1664 [39,414,492,55,51,20,59,22,11] [1496,1304,1335,1342,1548,464,163,1306,1381,675,719,1660,551,654,571,634,1661,768,1662,1462,594,575,555,534,1663,1356,1298,1368,633,612,591],
  .add 1665 [14,24,412,55,299,20,59,22,11] [1458,1496,768,830,1342,1381,1144,788,810,551,676,808,790,789,829,770,1356,1298,1571,750,572,730,1338,1324,1511],
  .add 1666 [24,412,55,51,20,59,22,11] [1548,163,1381,719,551,1665,1661,1349,1646,675],
  .add 1667 [51,20,59,22,42,11] [1458,1496,1537,1539,463,163,1381,1283,1658,719,550,994,952,972,1545,1548,464,934,913,893,873,852,1664,892,871,850,830,1666,810,1365,339,790,768,770,570,788,789,750,808,1356,1298,1368,730,829,1151,591,1338,1324,1117,612,633],
  .add 1668 [140,393,25,55,510,20,59,42,11] [1458,552,828,1309,339,933,1381,532,913,512,1380,1350,1294,481,492,1364,149,1154,633,1272,654,1335,459,674,892,848,694,715,472,871,869,850,890,829,911,1362,932],
  .add 1669 [30,395,25,510,42] [830,933,850,913,1492,893,911,932,1362,1316,831,998,852,873],
  .add 1670 [433,31,55,510,42] [1492,1327,933,911,871,913,932,892,349],
  .add 1671 [25,509,59,22,42,11] [1458,1496,1537,1538,1309,1365,1638,1667,768,953,951,788,972,808,339,1144,1668,676,572,592,1571,789,810,830,1669,849,1327,1670,869,851,832,831,812,1362,1334,791,932,770,911,750,890,1335,410,675,719,654,730,633,1640,1317,612,481,92,1606],
  .add 1672 [395,470,31,509,59,22,42,11] [1458,1496,1537,1538,830,1492,1327,1671,1638,1667,849,851,869,1381,953,951,831,1649,890,551,972,1334,1335,352,571,1342,768,1662,1511,313,394,591,1380,1121],
  .add 1673 [39,374,31,55,20,59,11] [1496,410,352,790,719,768,770,789,750,360,730],
  .add 1674 [14,412,374,24,55,20,59,22,11] [1496,768,1665,789,719,255],
  .add 1675 [355,48,15,412,374,24,240,55,20,22,11] [788,789,1342,1381,808,1356,1298,1571,551,829,572,1301,1511],
  .add 1676 [470,31,509,59,22,42,11] [1458,1497,1537,1672,1327,1671,1638,1667,810,951,972,1144,1673,676,890,869,849,1674,1349,98,1675,769,750,730,719,328,255,829,787,808],
  .add 1677 [40,218,3,48,179,52,47,44] [1458,633,611,612,631,55,652,715,673,694],
  .add 1678 [37,3,15,28,47,24,44,20,59] [1458,55,1349,198,1315,715,1380,694,532,673,553,652,574,632,594,613],
  .add 1679 [354,6,47,24,258,44,20,59,11] [1458,1496,769,768,1315,1381,1310,750,1349,551,730,675,572,719,654,1646,592,1678,1677,614,612,594,593,632,574,652,553,1020,532,1380],
  .add 1680 [31,509,59,22,42,11] [1458,1537,1538,1676,1671,1638,1667,911,1381,953,951,932,551,972,448,1315,1310,572,1342,1144,155,1670,1679,592,851,789,611,810,831,1334,1379,631,675,652,654,673,633,694,612,715,317],
  .add 1681 [198,37,18,28,47,30,24,472,20,59,22] [1496,613,1653,892,594,872,574,852,553,532,1380,217,198,831,768,810,789],
  .add 1682 [37,47,48,30,24,472,55,20,59,22,11] [1458,1370,1315,1310,893,1342,1144,1681,874,675,632,854,654,652,633,673,153,1140,694,715,476,55,770,719,750,730],
  .add 1683 [47,48,30,24,472,55,20,59,22,11] [1458,1315,1310,1682,1342,1144,1381,675,551,654,572,634,592,614,612,594,593,632,633,574,652,553,1020,532,1380],
  .add 1684 [41,412,55,22] [1497,1356,1334,787,829,808],
  .add 1685 [393,40,318,15,470,48,30,24,55,20,59,11] [1458,828,157,1492,1144,1342,848,869,850,675,890,829,654,1344,1372,633,613,1653,594,1511,1339,575,198,481,555,492,534,513],
  .add 1686 [48,509,59,22,42,11] [1460,1497,1537,1538,677,1671,1680,1638,1667,953,951,933,972,913,1683,932,911,1492,850,830,1684,810,1674,1675,769,750,1685,808,787,1623,255,719],
  .add 1687 [412,14,24,55,20,59,22,11] [830,1674,810],
  .add 1688 [509,59,11,22,42] [1496,1537,1538,1671,1680,1686,1638,1667,1335,1349,953,951,768,933,972,913,1687,892,850,872,1492,871,852,911,150,932,789,1379,810,831],
  .add 1689 [413,55,470,47] [849,1492,850,1327,349,869,890],
  .add 1690 [44,354,238,24,20,47,59,11] [1459,654,1315,1310,696,1679,1317,1347,1640,481,594,492,574,512,553,532],
  .add 1691 [18,15,48,24,31,412,47,59,22,11] [1459,1497,787,1295,830,1315,808,1310,810,696,829,789,675,1690,655,219,1578,1380,594,532,574,553],
  .add 1692 [15,48,24,31,412,47,59,22,11] [1459,1691,1295,1315,1310,1322,1370,1381,696,551,675,572,1646,593,614],
  .add 1693 [14,31,374,59,11] [1496,768,790,789,770,255,360,750,719,730],
  .add 1694 [31,412,47,59,22,11] [830,810,1693,1365,1349,1692],
  .add 1695 [19,30,59,489,42,11] [150,255,1621,1688,719,1536,1623,869,788,848,808,828],
  .add 1696 [33,39,27,354,47,59,11] [1459,368,1335,1372,315,1362,696,1690,675],
  .add 1697 [2,431,27,354,470,47,59,11] [1459,1496,719,998,869,1362,1379,769,768,1315,1310,890,750,696,1344,1696,730,675,1317,1646,481,615,492,595,574,553,1625,533,1645],
  .add 1698 [181,27,15,47,59,11] [1458,1459,613,1379,1301,632,696,675,655,1646,1578,614,652,476,673,715,694],
  .add 1699 [21,180,35,15,47,59,11] [368,131,593,1320,1310,481,572,551,531,512,1380,492,141],
  .add 1700 [412,59,489,42,11] [1458,1459,1496,1497,830,1621,1688,810,931,930,1513,911,1315,1694,696,1695,787,789,808,768,828,829,1365,1349,848,1698,675,1697,594,47,574,890,553,869,1699,1381,1690,532,551,202,1380,572,198,1117,592,612,633],
  .add 1701 [354,299,48,20,47,59,11] [1459,1496,769,768,1315,750,1365,696,730,675,1317,1347,1646,1690,481,615,441,492,595,1639],
  .add 1702 [45,24,27,299,356,39,31,52,59,11] [1459,1587,1335,1344,315,1295,135,696,481,675,492,655,1639,635,595,615],
  .add 1703 [59,489,42,11] [1458,1459,1621,1700,1688,849,931,930,911,1315,1310,1492,696,851,850,832,1327,1295,812,869,890,1536,1335,47,791,675,719,1701,789,810,831,1362,1702,1653,654,632,634,633,652,673,694,715,1307,317,1380,614,532,594,553,574],
  .add 1704 [63,218,52,48,20,24,28,11] [1458,1354,1057,634,1380,615,532,595,553,574],
  .add 1705 [199,17,52,48,44] [1458,632,1117,652,633,673,1307,694,715],
  .add 1706 [31,38,431,546,42,11] [1327,869,971,890,911,931,950,951,970,464],
  .add 1707 [33,413,546,53,42,11] [351,467,850,970,1492,950,911,931],
  .add 1708 [33,53,26,546,22,42,47,11] [1497,1707,1322,829,787,808],
  .add 1709 [21,413,34,57,472,11] [1295,158,850,892,871],
  .add 1710 [50,26,546,22,42,507,47,11] [1497,949,971,970,951,155,931,787,911,808,1689,829],
  .add 1711 [489,546,392,53,26,42,47,11] [1460,1496,1497,1498,929,1621,808,1708,1710,1310,806,788,787,445,827,768,1623,155,1370,677,719,970,657,1316,48,387,950,637,1536,616,869,595,848,574,1295,359,553,1380,532],
  .add 1712 [411,448,468,11] [847,867,1534,998],
  .add 1713 [19,468,26,47,11] [1496,1498,245,888,1712,827,807,806,788,142,768],
  .add 1714 [468,392,26,47,11] [1496,1497,1713,809,787,789,807,808,768,827,1509],
  .add 1715 [392,53,26,42,47,11] [1497,1714,1315,909,1621,1711,808,991,788,787,994,1623,1337,719],
  .add 1716 [354,19,489,26,42,47,11] [1458,1496,1498,768,1322,155,1623,1575,1703,719,806,1337,1535,1316,387,827,994,991,970,950,1536,869,849,848,829,1295,1326,1715,1381,715,551,694,1202,674,1646],
  .add 1717 [3,413,452,38,19,489,42,11] [1498,1337,255,849,1575,994,806,991,1535,1706,387,850,871],
  .add 1718 [19,489,26,42,47,11] [1537,245,1575,1703,155,1716,972,788,952,808,933,829,913,849,892,1717,719,998,871,869,851,850,1536,831,1706,951,810,991,106,790,994,730,197,750,770]
]

private def lrat_Z32_B_c9 : List LRATStep := [
  .add 1719 [31,356,51,63,299,47,11] [106,197,730,770,750],
  .add 1720 [51,63,2,489,26,42,47,11] [1497,1537,1540,292,161,719,998,1718,915,787,894,808,873,829,853,833,812,791,1719,850,852,871,831,892,810,913,789,933,769,952,750,972,730,112],
  .add 1721 [433,50,63,34,42,47] [1537,1538,1492,871,953,911,933,931,913,951,892,972,406],
  .add 1722 [63,2,489,26,42,47,11] [1496,1497,1720,998,1718,1621,1721,787,851,808,831,829,810,850,789,197,768],
  .add 1723 [489,26,42,355,54,566,47,11] [1703,1718,789,991,1621,810,970,831,950,851,931,1492,911],
  .add 1724 [26,42,11,355,54,566,47] [1723,909,1499,1714,849,829],
  .add 1725 [39,394,355,31,47,11] [279,245,810,789],
  .add 1726 [392,337,11] [809,769,1515,788,808],
  .add 1727 [23,355,31,51,566,47,11] [1458,1318,1375,1361,1295,464,1310,1380,1381,532,1557,552,1563,572,1724,593,1376,1377,1530,715,695],
  .add 1728 [239,276,51,47] [674,695,694,675,445],
  .add 1729 [15,238,141,51,11] [1332,1202,1646],
  .add 1730 [201,238,43,47] [634,655,654,635,415],
  .add 1731 [53,200,43,31,28,11] [124,351,615,1295,1351,481,595,1380,574,1210,554,1364,534,492,513],
  .add 1732 [32,200,123,43,31,28] [615,552,595,572,574,593,553,614,297],
  .add 1733 [43,22,337,31,474,51,34,47,11] [1458,1351,1377,404,1310,1295,1380,715,894,532,1728,873,552,1730,1729,853,1732,1731,770,1322,694,791,812,833,1362,1379,553,673,574,1004,594,613],
  .add 1734 [357,376,546,42,22,31,47,11] [790,791,810,245,830,1706,849],
  .add 1735 [31,51,566,2,47,11] [1459,1327,106,464,1545,719,1295,952,730,1381,933,750,914,769,1727,1733,1667,1724,991,1362,1379,970,551,950,931,911,1492,851,832,812,1734,770,1729,1301,675,696],
  .add 1736 [52,201,239,51,47] [1458,1459,696,675,1429,436],
  .add 1737 [26,489,355,414,42,47,11] [1718,1621,831,789,810],
  .add 1738 [18,27,22,337,472,30,51,34] [769,893,789,873,810,852,830,832,850,812,871,791,892,770,195],
  .add 1739 [337,42,30,51,566,34,47,11] [769,1545,1726,952,828,933,848,913,1499,869,893,909,873,1621,1703,852,991,1737,1738,155,1536,970,950],
  .add 1740 [355,394,26,42,51,566,47,11] [1724,1310,155,1598,789,810],
  .add 1741 [42,51,566,2,47,11] [1496,1497,1545,719,998,1735,952,1739,933,750,913,730,893,1317,450,873,481,852,831,1740,768,1623,1332,787,807,827,848,1499,909,1621,1703,808,991,829,850,1492,871,911,892,931,1306,950,492,970,512,1360,1548,532,552,1202,1729,1736,675,445],
  .add 1742 [354,43,51,299] [1496,769,768,103,750,730],
  .add 1743 [120,51,47] [531,1381,1380,267],
  .add 1744 [22,394,25,355,54,38,30,566,2,47] [810,1362,788,719,998,790,789,808,829,850,871,892,912,931,950,970,991,1365,253,770,730,750],
  .add 1745 [140,51,566,2,47,11] [552,1743,1741,1545,719,998,1735,551,1742,404,427,952,1362,933,914,894,873,852,831,1744,1318,1357,1380,532],
  .add 1746 [25,20,51,566,2,47,11] [1459,1460,1309,1362,1741,1745,1545,719,998,1735,1310,1742,404,427,572,952,933,914,894,873,852,831,1744,1318,1375,1361,1311,1151,593,696,614,445,635,677,656],
  .add 1747 [23,24,20,43,51,28,11] [1461,1318,1376,1380,658,532,1409,553,574],
  .add 1748 [395,414,54,38,43,30,566,34,11] [830,831,850,148,871,991,892,970,912,950,931],
  .add 1749 [23,51,566,2,47,11] [1741,1310,1357,1746,1747],
  .add 1750 [51,566,2,47,11] [1741,1745,1749,1545,719,998,1735,404,1310,427,572,952,1742,933,788,914,808,894,873,852,1748,810,790,789,1322,1370,593,614,1730,1736,1315,991,970,950,931,912,892,871,850,829,450,1301,730,770,750],
  .add 1751 [372,299,11] [1497,788,787,1623],
  .add 1752 [181,27,7,15,47,11] [1459,1379,1640,1301,696,675,655,654,1578],
  .add 1753 [102,65,15,11] [512,1380,492,141],
  .add 1754 [27,7,15,47,11] [1362,1752,1317,1310,594,481,574,1753,553,531,532,551,192,572,593],
  .add 1755 [43,546,17,50,413] [1351,1330,850,970,1492,949,910,929],
  .add 1756 [17,58,50,413,26,22,47,11] [849,1354,1499,994,991,1755,909,1710,929],
  .add 1757 [20,179,180,33,413,26,65,15,22,47,11] [1458,594,1332,849,1753,1310,574,1499,532,554,553,534,1309,1365,1756,1606,513,492,1364,1296,1345,612,633,654,674,694,715,1343,994,991,970,949,929,910,909,1492,1377,850],
  .add 1758 [21,50,33,413,7,11] [1537,1360,1295,99,972,850,951,1492,931,910,911,929,1308,949,994,970,991],
  .add 1759 [59,20,354,299,47,11] [1496,768,1701,1349],
  .add 1760 [55,43,44,49,181,33,11] [1458,467,1429,392,614],
  .add 1761 [43,257,44,49,546,181,50,33,413,11] [1458,1760,970,949,929,910,1492,850,348,351,614,1429],
  .add 1762 [42,546,50,469,26,22,47,11] [909,1710,929],
  .add 1763 [49,43,546,219,181,33,413,15,11] [154,654,1332,674,1761],
  .add 1764 [546,219,181,33,413,26,15,22,47,11] [1458,1332,849,1499,1762,1763,1009,467,351,970,850,949,1492,929,910],
  .add 1765 [33,354,22,2,47,11] [1458,1496,769,768,719,998,1310,750,1332,1751,730,808,1317,1754,829,481,1758,1753,1759,532,552,572,592,1757,1640,1764,991,994,197,850,1721,365,1006,1009,1189,154],
  .add 1766 [49,547,32,413,26,103,15,2,47,11] [1458,154,1349,991,1310,994,1343,1354,197,457,715,850,695,1492,676,910,656,1722,636,1237,1308,616,532,1151,595,553,574],
  .add 1767 [63,43,48,32,103,318,47,11] [1458,1343,1354,1308,1310,715,532,695,552,675,572,1730,593,615,1581,595,1151,574,553],
  .add 1768 [43,48,547,32,354,299,47,11] [1458,1496,769,768,1310,750,730,1317,481,1753,531,1767,994,991,1315,1759,1365,272,551,715,572,694,593,673,1640,653],
  .add 1769 [547,32,413,354,2,47,11] [1496,849,769,768,719,1499,750,730,1317,1754,481,1753,1766,1768,909,1703,1722,991,994],
  .add 1770 [42,354,22,2,47,11] [1496,769,768,1765,719,750,1751,730,808,1754,829,849,1769,1499,909,1762,1722,1750,994],
  .add 1771 [49,123,181,20,44,55,16,43,32,65,7,28] [1458,1461,658,392,638,618,614,597,1429,576,434,555,553,534,574,513,595,492,616,1329,637],
  .add 1772 [55,16,43,32,103,7,28,11] [1459,1460,1342,1360,1317,532,481,1606,1640,1771,654,677,675,656,696,636,434,1210,553,635,574,153,595,616],
  .add 1773 [354,22,2,47,11] [1458,1496,769,768,1765,1770,719,1310,750,1751,1742,730,808,1317,1754,829,481,1769,1753,1755,1772,970,949,929,910,1492,850,1295,1377,532,715,1732,695,1646,676,675,674,154,348,694,656,434,636,553,616,574,595],
  .add 1774 [470,103,451,413,32,43,355,47,11] [1458,1492,890,1310,851,850,1295,1377,1725,532,715,831,1732,695,1379,1730,675],
  .add 1775 [201,220,48,395,55,434,43,47] [1458,1730,635,675,1334,695,831,715,852,1377],
  .add 1776 [200,395,123,32,434,43,28,47] [615,1732,595,852,574,831,553,1362],
  .add 1777 [48,201,395,44,55,434,43,47] [1460,677,1775,656],
  .add 1778 [413,32,50,43,546,355,22,34,47,11] [849,971,1755,869,1310,951,1380,931,1774,912,910,893,929,873,949,970,1342,1360,155,532,789,810,1776,1777,1379,831,851,852,871,349,892],
  .add 1779 [32,50,43,546,355,393,22,34,47,11] [1458,1778,828,1310,830,829,810,1362,1379,789,1382,1370,155,245,570,970,591,949,612,929,1004,910,673,890,869,848,1326,1295,715,695,694,675,1108],
  .add 1780 [432,48,103,395,33,43,47,11] [1458,851,830,1310,831,850,1362,351,1295,1377,532,715,553,694,574,673,594,1004,613],
  .add 1781 [48,395,33,50,43,546,34,47,11] [1458,830,1755,971,1310,1380,951,1780,931,1492,871,912,910,892,893,929,1328,873,949,481,970,1360,467,349,1009,852,1095,831],
  .add 1782 [50,43,546,355,393,22,34,47,11] [1779,971,1322,951,789,931,810,912,1781,893,1379,873,831,851,852,1492,871,910,892,929,349,949,970],
  .add 1783 [49,414,14,161,200,63,47,11] [457,1043,614,593],
  .add 1784 [32,48,14,200,434,63,43,47,11] [1354,1308,1310,1380,532,1767,1776,750,1049,770],
  .add 1785 [43,546,22,2,47,11] [1458,971,1773,998,1310,952,788,933,808,914,1782,1750,404,427,994,894,970,1343,1354,1308,873,950,715,1380,532,931,1728,552,912,1730,1729,572,892,871,851,1783,1784,1780,1322,810,789],
  .add 1786 [38,413,42,546,34,11] [849,971,1706,952,850,933,871,913,892],
  .add 1787 [51,39,2,47,11] [1750,161,994],
  .add 1788 [413,50,42,546,47] [849,971,1499,951,909,931,929,911,949,1689,970],
  .add 1789 [50,42,546,355,449,22,47,11] [1788,830,810,789,155,245,970,888,949,909,929],
  .add 1790 [546,22,2,47,11] [1458,1785,1773,719,998,788,808,828,847,867,1789,1743,1750,1787,994,1786,1343,830,829,715,810,1362,450,1728,790,551,730,1729,750,770],
  .add 1791 [432,357,202,24,103,22,47,11] [851,790,1310,832,810,812,830,791,850,1322,1370,1295,616,532,595,553,574],
  .add 1792 [51,42,22,2,47,11] [1458,1537,1540,1743,1750,1787,915,719,998,994,894,1751,1343,1354,873,808,715,1380,828,1728,847,655,867,636,888,909,1722,1362,450,551,730,1729,750,770,1791,871,892,913,933,952,972,155,464,791,852,812,832],
  .add 1793 [357,27,50,42,547,22,34,47,11] [1458,790,1362,1379,810,830,849,1499,909,1703,991,994,1343,1354,1721,715,1380,1791,695,636,675,655],
  .add 1794 [259,547,47,11] [1458,1459,695,696,715,1315,1343,991,994],
  .add 1795 [239,59,50,258,355,393,22,34,47,11] [1458,1537,1538,674,1315,953,675,694,933,1379,1335,715,914,829,894,849,873,869,890,910,1703,1377,850,852,871,831,892,810,912,789,931,155,951,972],
  .add 1796 [19,453,50,47,11] [1537,155,245,892,972,912,951,931],
  .add 1797 [433,26,57,238,59,50,355,22,34,47,11] [1537,1538,1492,871,953,1310,910,1796,933,1703,789,914,1730,1377,810,831,852,873,893,894,912,158,1328,931,481,951,972,1330,1342,1606,654,613,614,633,390],
  .add 1798 [26,57,238,59,50,355,393,22,34,47,11] [1797,829,851,850,831,1326,810,789]
]

private def lrat_Z32_B_c10 : List LRATStep := [
  .add 1799 [430,59,411,22,47,11] [849,848,1694],
  .add 1800 [42,469,59,11] [1703,909],
  .add 1801 [39,20,31,256,43,59,28,47] [1335,673,1351,1004,1380,1653,532,297,552,612,572,592],
  .add 1802 [31,566,22,2,47,11] [1458,1537,1538,1327,1295,1750,719,1310,1773,1790,1751,953,1794,991,808,933,1795,1315,1694,914,849,1499,1800,1730,1377,1351,148,715,1380,694,532,1801,1732,894,1322,873,789,853,810,833,831,812,851,791,871,892,912,931,951,972,448,730,750,770,1349,1365,673,553,1004,574,613,594],
  .add 1803 [566,22,2,47,11] [1458,1537,1538,1750,1802,719,998,1310,1773,1790,1751,953,1794,991,808,933,1795,1315,828,914,1799,1499,1800,148,1798,829,715,850,694,871,1796,789,810,831,852,873,893,894,912,1335,1328,931,673,481,951,1004,972,613,1330,1360,1606],
  .add 1804 [236,48,43,63,47,11] [1004,1354,1308,1310,613,1380,594,532,574,552,553,572,151,592,612],
  .add 1805 [48,43,63,258,47,11] [1458,1804,1343,1354,1308,675,1310,673,715,1380,1381,1730,694,550,615,365,137,570,595,591,1210,1151,481,574,1611],
  .add 1806 [32,44,49,161,43,63,240,11] [1458,593,1343,1354,1189,715,1237],
  .add 1807 [43,63,258,47,11] [1458,1805,1343,1354,1308,676,1310,426,457,715,1380,532,552,572,592,1806,612,365,694,1429,674,614,654,594,633,574,1373,553],
  .add 1808 [26,22,2,47,11] [1803,1773,1790,994,788,1794,1807,808,1722,829,909,849,1499],
  .add 1809 [468,355,449,411,47,11] [1499,888,849,848,830,1725],
  .add 1810 [430,202,24,103,355,411,22,47,11] [849,848,1310,830,1295,810,532,789,553,1322,1370,574,616,595],
  .add 1811 [19,451,489,50,42,47,11] [1537,155,1536,972,951],
  .add 1812 [22,2,47,11] [1458,1773,719,998,1803,1790,1808,1310,788,994,1794,1362,1379,808,1343,1354,1807,675,828,715,1380,1792,655,847,1793,1721,636,867,1810,1809,869,909,1811,789,810,830,850,1295,197,532,770,553,750,574,730,594,1640,653,654,673,1587,694,635,351,1210],
  .add 1813 [42,469,23,11] [909,1621],
  .add 1814 [27,39,43,16,23,28,47] [1362,1563,1344,1328,1730,1357,481,615,492,596,513,576,534,555],
  .add 1815 [200,219,163,43,23,11] [1458,615,594,595,280,614,1009,284],
  .add 1816 [33,201,219,43,23] [1458,1376,280,1429,1009],
  .add 1817 [220,183,201,7,11] [636,635,616,153],
  .add 1818 [163,7,43,23,11] [1458,1460,1461,594,1640,1376,1815,658,1816,595,1817,656,676,677,695,284,715,616,1314,637],
  .add 1819 [470,431,2,47,11] [1458,1459,1499,719,998,1812,1310,1813,869,1318,1558,1357,890,1380,1814,1328,532,829,481,552,1726,572,750,730,1818,574,554,553,534,147,513,696,492,170,593,1151,1640,1006],
  .add 1820 [52,219,181,43,23,47,11] [1458,1459,696,1006,1376,1530],
  .add 1821 [219,142,181,43,2,47,11] [554,719,998,1812,1318,1820,1357,1376,1380,1315,534,654,532,513,1563,553,147,434,1364,730,492,750,481,1726,124,137,829,994,850,1750,991,871,971,892,951,912,931],
  .add 1822 [142,32,43,2,47,11] [719,998,1812,1310,1318,1357,1380,532,552,553,572,1362,593,613,1821,634,1640,633,614,1732,730,1375,1323,390,151,750,994,1726,991,829,971,850,951,871,931,892,912],
  .add 1823 [31,25,183,44,43] [1458,1377,297,715,616,695,636,676,656],
  .add 1824 [25,32,43,2,47,11] [1461,1538,1309,1822,719,998,1812,1310,1362,658,573,574,1318,593,1818,595,1409,1380,730,615,1823,953,750,634,1730,933,1726,1820,914,829,147,894,850,873,871,852,1796,892,831,912,811,931,791,951,770,971,1766,1794,675],
  .add 1825 [258,239,181,32,43,23,11] [676,675,1357,1376,656,1530,636,1582],
  .add 1826 [49,57,183,222,23,11] [284,1314,616,637],
  .add 1827 [32,43,2,47,11] [1458,1460,1461,719,998,1812,1822,1824,1310,1357,1376,573,574,1747,658,593,1818,595,730,615,750,1730,1726,1825,1563,829,695,1794,715,971,1826,1377,951,677,850,931,656,871,912,636,635,892,616,390],
  .add 1828 [163,26,41,48,43,2,47,11] [1458,1459,594,1827,719,998,1812,613,1361,280,1818,1323,1004,696,1820,730,673,1807,634,750,694,994,614,1726,715,991,390,829,1377,971,850,951,871,931,892,912],
  .add 1829 [41,48,431,2,47,11] [1458,1459,1499,1819,719,998,1812,1310,1813,910,1318,1357,1375,1323,1827,929,1380,532,280,949,552,696,1006,572,1807,634,592,994,991,971,970,951,1334,931,1828,912,574,553,1215,297,390,153,892,730,871,750,850,1726,829],
  .add 1830 [48,431,2,47,11] [1458,1459,1829,1499,719,998,1812,1310,1813,1318,1357,1376,1827,1380,532,1361,170,280,552,696,1009,572,1530,1807,633,592,594,994,612,574,554,553,534,1362,297,513,492,481,1317,1328,402,730,991,750,971,1726,951,829,931,850,912,871,892],
  .add 1831 [431,2,47,11] [1458,1499,1830,1812,1310,1813,284,426,1318,1357,1827,170,280,1429,614,594,1426,574,1300,554,481,534,492,513],
  .add 1832 [26,2,47,11] [719,1812,1831,1751,849,807,829,827,1726,848,750,283,730],
  .add 1833 [31,2,47,11] [1458,1295,719,1812,1831,1832,1310,1318,283,236,849,1362,1379,1380,730,830,532,750,811,553,1726,791,574,828,770,594,1301,1509,613,1813,1004,1377,673,715,694],
  .add 1834 [2,47,11] [1496,719,998,1812,1831,1832,1833,1751,848,807,828,826,809,1726,846,750,867,730,1754,768,789,1322,245,1827,888,1813],
  .add 1835 [23,47,11] [1834,288,433,1813,1534,1714,828],
  .add 1836 [42,413,26,47,11] [1496,849,1834,1499,1337,47,1800,909,994,991,971,1706,1786,952,850,933,1492,913,911,892,931,872,950,852,970,1737,157,768],
  .add 1837 [19,35,507,43,47,11] [155,998,150,1337,251,994,949,991,970],
  .add 1838 [546,509,43,47] [971,950,951,427,970],
  .add 1839 [201,220,52,43,47] [1458,634,635,1006],
  .add 1840 [35,355,507,30,43,26,47,11] [1458,1537,998,1304,146,1837,789,1310,1337,1316,810,994,831,852,872,892,912,931,1838,1794,991,676,1315,379,951,972,1342,1360,1330,656,1380,1839,532,615,553,574,594,595,613,1760,614,1004,673,55,694,715],
  .add 1841 [355,433,30,43,26,47,11] [1538,1492,1834,1835,910,1337,47,929,994,1840,871,892,912,931,1838,991,255,163,789,953,810,933,831,914,852,894,873],
  .add 1842 [181,200,48,52,43,3,47] [1458,613,614,1004,55,673,715,694],
  .add 1843 [59,354,433,43,47,11] [1458,1459,1496,1537,1315,768,1310,1834,47,696,209,1365,1349,163,675,972,1730,951,1842,931,594,912,574,892,553,871,1699,1381,1690,532,551,202,1380,572,198,1117,592,612,633],
  .add 1844 [30,413,26,47,11] [1458,1460,1496,1836,850,1310,1834,47,1492,1841,1337,1316,910,768,1843,994,929,209,991,1838,970,931,949,912,1743,1348,1332,892,551,871,1729,1661,1728,1736,715,378,445,187,635,677,656,657,1352,637,1380,616,595,574,553,533,532,513,33,492,481],
  .add 1845 [200,31,43,47,11] [1295,1351,1310,1834,1380,1731,1316,532,553,574,594,614,1842,348],
  .add 1846 [413,26,47,11] [1458,849,1836,1844,1834,47,1327,1377,1845,1337,54,869,715,1730,994,890,674,1728,910,694,929,1315,949,991,970],
  .add 1847 [201,122,40,48,43,15,3,47] [1458,1460,1730,533,635,677,675,656,695,715,187,1352,1380,513,532,492,33,481],
  .add 1848 [53,43,372,3,28,47] [1460,1496,1497,788,787,1316,768,1322,1370,203,48,677,657,637,616,595,574,553,1847,1210,614,1380,593,190,572,1381,551],
  .add 1849 [120,372] [1496,1497,531,1381,788,787,1380,768,190],
  .add 1850 [43,239,372,3,28,47] [1458,1459,1497,1848,787,1849,1316,1322,1370,696,551,675,572,426,593,1429,614],
  .add 1851 [26,47,11] [1496,1497,1310,1834,1835,1846,1316,829,808,1714,788,787,1849,768,1322,1370,551,572,593,614,1646,1850,1718,909],
  .add 1852 [42,54,47,11] [1497,1851,1834,1835,42,1337,34,994,787,808,828,1534,909,1800,929,991,949,970],
  .add 1853 [161,122,180,43,15,27,47] [1458,592,593,1301,192,1379,1009,532,1380,217,612,1004,633,1020],
  .add 1854 [15,47,11] [1459,1851,1310,1834,1362,1379,1301,328,696,1852,675,1730,1842,594,574,553,1853,572,551,531,1381,1753,33,481],
  .add 1855 [43,47,11] [1458,1496,1851,1854,1310,1834,1835,47,42,1362,1379,148,768,1337,34,788,789,994,808,810,991,1782,830,1838,1327,850,1755,931,1492,1380,912,910,531,892,929,551,872,949,572,970,592,1342,1360,1334,1777,532,1776,467,1677,1009],
  .add 1856 [47,11] [1496,1851,1854,1855,1834,1835,42,768,1337,34,788,789,994,808,810,828,830,1534,1788,1800,991],
  .add 1857 [546,27,3,42,11] [1496,1497,971,34,42,1856,951,787,930,807,909,826,1534,1521,828,809,789,768,328,36,970,886,949,907,928],
  .add 1858 [28,180,24,103,15,27] [594,531,574,551,553,572,532,593,192],
  .add 1859 [27,3,42,11] [1459,1496,1497,1337,34,1857,42,994,787,991,1800,1499,1534,849,828,809,808,789,1318,1299,1533,1323,768,1380,481,1301,1365,696,1530,594,1858,575,1567,555,553,573,593,192,35,534,492,513],
  .add 1860 [59,3,42,11] [1497,1800,255,1859,1534,787,827,807],
  .add 1861 [390,11] [1496,1497,1498,807,806,788,787,768,142],
  .add 1862 [42,469,3,15,121,19,11] [1800,909,1337,550,1856,1861,930,994,1535,950,991,1348,1332,1366,970,570,1342,1360,1356,1548,591,676,612,1571,633,572,654,552,551,675,532,1300,1753,481],
  .add 1863 [102,25,15,11] [1380,1753,1294,481],
  .add 1864 [140,372,19,411,11] [1496,552,788,1849,1751,1856,533,768,551,719,1320,1365,1863,1337,1534,532,994,908,1360,1295,33,190,991,928,848,481,513,970,869,492,950,949,1306,930,890,910],
  .add 1865 [276,239,15,19] [695,674,675,694,203],
  .add 1866 [53,44,201,3,15,19] [1460,203,48,635,677,656],
  .add 1867 [372,19,411,11] [1458,1496,788,1849,1751,1864,1856,768,719,1337,1534,255,994,908,1862,991,928,209,970,950,949,930,251,1661,1729,910,634,1865,715,1377,848,869,890,405,1866,1429,1651],
  .add 1868 [141,15,52,51,19,11] [1458,1459,696,1661,1729,675,246,1429],
  .add 1869 [20,140,15,11] [1381,552,551,532,1863],
  .add 1870 [35,51,19] [998,387],
  .add 1871 [57,21,34,373,26,11] [1537,1360,807,1856,972,827,952,1600,932,911,912,1357,1709,808,829],
  .add 1872 [23,469,21,11] [1813,1357],
  .add 1873 [21,51,19,26,11] [1458,1537,1360,1295,1870,1856,1861,972,827,952,1867,848,932,1871,1499,912,715,1872,893,808,873,829,852,850,831,1492,871,810,910,911,892,790,930,1308,1306,1328,950,994,481,970,492,991,512,255,205,1335,531,719,770,550,750,730,1338,99,694,1651,673,1640,1628,594,1635,1624,652,1625,1626,591,571,570,552,1567,214],
  .add 1874 [140,472,43,413,20,34,51] [552,1381,532,551,512,1380,1294,1351,481,850,492,871,1306,892],
  .add 1875 [102,472,43,413,34,51] [512,1380,1351,850,871,892,1306,1328,492,481],
  .add 1876 [59,356,39,20,51,19,11] [255,205,1335,719,770,750,730,1338,1643,1651],
  .add 1877 [30,472,240,43,22,51,19,26,11] [1498,893,806,1870,1873,827,1856,873,1867,852,808,831,829,810,850,790,1492,871,910,892,930,1306,1328,411,1876,950,481,994,991,492,970,1330,1571,513,573,534,554],
  .add 1878 [25,236,179,31,43] [1309,652,297,632,612]
]

private def lrat_Z32_B_c11 : List LRATStep := [
  .add 1879 [52,59,39,31,276,43,20,51] [1459,696,1335,1306,1328,1351,694,675,1651,481,673,634,492,615,513,596,534,554,573,592,1878,555,1656,575,594,595,1462,363],
  .add 1880 [59,39,31,276,43,20,51,11] [1335,1879,1306,1328,1351,695,675,147,351,481,1380,655,492,532,636,513,553,617,534,573,597,555,593,576,613,1110],
  .add 1881 [15,141,276,51,19,11] [1865,1729],
  .add 1882 [3,54,31,451,19,11] [1337,152,1856,255,994,890,991,910,970,930,950],
  .add 1883 [472,276,43,22,51,19,26,11] [1498,695,806,1870,1873,827,1856,676,1867,1877,808,240,93,829,849,1874,869,1881,1882,719,730,750,770,790,810,831,851,1435,1492,871,994,910,892,930,1880,950,991,970],
  .add 1884 [276,43,22,51,19,26,11] [1537,1539,695,1883,1870,1873,1856,676,912,934,932,914,952,895,971,972,875,464,1368,1356,1330,1571,854,1380,573,833,532,553,1151,1475,339,994,991],
  .add 1885 [55,57,43,20,51,19,11] [1342,1368,1356,1298,1548,1330,676,1380,1571,532,573,552,1565,572],
  .add 1886 [43,22,51,19,26,11] [1458,1460,1498,1537,806,1884,1870,1873,827,1856,715,1867,1343,1377,1885,808,994,972,829,952,850,932,1492,871,912,910,1877,892,930,677,950,1335,970,991],
  .add 1887 [259,527,58,51,11] [1458,695,1548,970,715,991,1343,994],
  .add 1888 [54,527,58,42,451,51,11] [1537,972,970,1852,952,991,932,994,911,161,890],
  .add 1889 [22,51,19,26,11] [1498,1539,806,1886,1870,1873,827,1856,1667,1867,934,808,913,829,849,1499,869,909,1536,950,1888,464,850,1492,871,911,892,932,161,952,994,971,991],
  .add 1890 [468,51,26,11] [1499,1861,849,827,829,1534,848,1726,719,106,750,730],
  .add 1891 [51,19,11,26] [1890,1873,1889,1318,1813,1376,1361,1311,1375,1564,1530,1380,593,532,1566,573,553,571,572,591,1363,612,675,633,654],
  .add 1892 [49,23,43,19,11] [1458,286,284,1318,1357,1376,1429,1380,1430,614,1566,594,1426,572,574,1300,593,554,481,170,534,492,513],
  .add 1893 [28,23,527,43,19,11] [1318,1357,1376,1564,249,1892,1380,676,994,675,1566,654,572,592,1571,970,991,1323,1530,633,594,593,612,574,170,402,554,481,534,492,513],
  .add 1894 [161,23,527,43,19,11] [1458,592,1376,1564,249,1892,1893,676,994,675,1462,1464,1571,654,593,652,970,280,673,991,694,1323,715,633,1369,612],
  .add 1895 [33,23,527,43,19,26,11] [1458,1537,280,1368,170,1318,1357,1376,249,1892,1893,1894,1861,972,970,1380,994,573,827,1572,991,532,1566,554,553,910,150,1323,571,534,296,590,513,610,492,631,481,652,1328,673,890,694,869,715,848,1326],
  .add 1896 [198,32,84,25,180,141] [1551,571,481,591,492,612,1296],
  .add 1897 [23,527,43,19,26,11] [1318,1357,1376,1564,249,1892,1893,1894,1895,1380,675,994,1462,573,532,1566,654,554,553,534,513,1896,633,1323,1356,991,970],
  .add 1898 [54,29,413,22,527,43,50,26,11] [1537,972,970,1297,1856,951,930,910,1492,851,850,832,831,1475,810,994,1693,991],
  .add 1899 [29,527,43,19,26,11] [1458,1496,1538,1897,1297,1889,1355,768,953,788,932,808,912,829,893,1898,874,1342,1360,1368,1356,1298,240,1330,854,850,1380,833,1492,532,1475,910,552,994,930,571,951,591,971,612,991,633,339,1144,1007,553,593,573],
  .add 1900 [55,40,28,413,43,50,19,11] [1458,1342,1360,155,1368,1298,240,1330,1381,850,1380,550,1492,532,570,910,552,591,930,572,612,951,1571,1414,971,676,994,991,1144],
  .add 1901 [54,527,43,19,26,11] [1537,972,970,1897,1889,1856,1861,951,827,930,1867,910,808,1492,829,851,850,849,831,1327,810,869,890,411,994,991,205,1693],
  .add 1902 [527,43,19,26,11] [1897,1899,1901,1889,1861,1356,827,1900,1867,829,808],
  .add 1903 [43,19,26,11] [1902,1891,1856,1861,949,827,928,908,1499,1534,849,848,719,829,93,730,1726,750],
  .add 1904 [40,28,63,125,222,7,19,11] [1458,637,554,617,574,594,1189,1309,244,555,597,576],
  .add 1905 [239,276,23,19] [674,695,694,675,286],
  .add 1906 [44,238,143,63,161,7,396,26,11] [654,1856,1640,1483,594,574],
  .add 1907 [392,19,26,11] [1458,1538,809,1726,1891,1903,1856,1861,790,750,953,1535,827,932,719,998,847,1867,911,730,867,808,1492,1317,1293,887,1564,1318,1813,851,481,492,907,676,1380,1499,832,1569,513,928,657,1571,848,592,949,1295,1326,360,970,534,715,991,554,1905,994,655,1906,636,244,1587,593,1904,1233,1204],
  .add 1908 [19,26,11] [1458,1537,1538,1891,1903,1907,1856,1861,953,1535,829,932,719,998,849,911,1499,869,1492,1813,909,1800,1536,890,851,850,951,831,1295,971,972,810,991,1342,1368,1356,352,790,994,1189,770,1354,593,750,573,730,554,1317,1293,534,481,492,513],
  .add 1909 [20,160,509,124,63,65,258,11] [1458,1537,573,534,1354,513,1380,492,532,552,553,571,572,1364,181,1363,1093,951,591,972,149],
  .add 1910 [54,509,42,58,451,11] [1537,972,950,951,1888],
  .add 1911 [42,124,63,7,258,22,26,11] [1458,1497,1539,1283,1337,1354,1317,1908,1856,998,481,787,934,808,913,829,893,849,873,1499,869,853,909,833,930,812,1910,791,1342,1360,211,770,1909,534,1483,513,1606,492,1189,1124,1346],
  .add 1912 [55,13,43,63,7,11] [1458,149,1141,1330,552,1380,571,1772,591,1449,1325,1626,1125],
  .add 1913 [48,256,52,28,20,63,11] [1458,673,1354,653,1380,1704,532,1093,552,592,572],
  .add 1914 [52,28,13,20,63,276,11] [694,1354,674,1913,1380,655,1329,457,532,635,614,552,594,572,574,592,553,612,1309,633,654],
  .add 1915 [124,63,7,276,22,26,11] [1458,1537,1337,1354,1317,695,1856,998,1380,481,676,1911,657,1308,534,532,513,552,492,1912,972,952,932,912,893,873,853,833,1475,1914,572,434,1346,365,553,637,593,1210,1189,1233,635,675,655],
  .add 1916 [53,28,43,125,63,7,258,11] [434,365,676,555,657,576,638,597,617,618,637,153],
  .add 1917 [28,43,125,63,7,276,11] [1308,554,695,574,1916,594,694,1640,674,1913,655,654,457,102,614,635],
  .add 1918 [43,63,7,276,22,26,11] [1537,1539,432,1915,1856,554,1917,934,573,1475,914,592,832,833,895,1626,851,875,1470,1492,854,1342,910,106,972,930,951],
  .add 1919 [63,7,276,22,26,11] [1497,1539,1283,1337,1915,1918,695,1908,1856,998,554,676,787,934,573,808,913,829,893,849,873,1499,869,853,909,833,930,1910,1342,656,1906,1483,636,674,675,574,694,457,467,616,595],
  .add 1920 [42,566,7,413,11] [849,1856,1499,1800,909,991,930,971,952,951,932,106,911,850,1492],
  .add 1921 [528,509,43,7,299,22,26,11] [952,951,1742,1291,1908,1856,932,106,789,998,912,810,893,831,873,852],
  .add 1922 [529,43,566,7,276,11] [1537,971,972,1317,991,1342,1360,1330,481,1338,1347,694,492,674,513,654,534,1640,594,1606,575,339,555],
  .add 1923 [7,299,276,22,26,11] [1496,1291,1751,1919,808,1908,1856,998,994,829,1920,849,1922,1499,869,1921,908,930,928,910,1492,890,851,850,831,1295,106,1351,810,949,1380,789,532,768,552,1297,352,572,970,592,991,1626,1338,1335,1365,694,673,1653,653,652,633,102],
  .add 1924 [59,528,43,415,276,11] [952,851,1856,932,1492,912,910,893,930,951,379,871,873,892,852,1295,1880],
  .add 1925 [528,566,43,415,276,11] [952,1924,851,1856,932,991,1492,912,910,893,930,950,951,970,464,852,872,873,892,1304],
  .add 1926 [51,141,59,55,337,258,22,26,11] [1539,1890,446,1800,379,464,769,1908,934,789,914,810,895,831,875,852,854,873,833,894,812,1335,791,675,770,1729],
  .add 1927 [435,472] [872,893,892,873,1304],
  .add 1928 [566,43,337,276,22,26,11] [1537,1538,769,695,1908,1856,789,810,831,851,1925,971,972,991,1360,1330,1380,532,552,1926,953,932,912,1927,853,852,833,1327,812,871,791,892,770,352],
  .add 1929 [39,63,337,22,26,11] [1537,1538,161,769,1908,1856,953,789,932,810,912,831,1927,851,853,852,1492,833,910,812,930,791,951,770,972,352],
  .add 1930 [63,337,22,26,11] [1537,1538,1539,1337,1929,769,1908,1856,998,789,934,810,914,831,894,851,873,871,852,892,912,932,952,953,972,464],
  .add 1931 [337,276,22,26,11] [1539,769,1726,1930,1908,1856,789,829,994,934,810,849,1928,831,1499,913,1800,909,851,1927,991,930,870,852,971,1910,952,1670],
  .add 1932 [566,511,318,276,469,11] [1538,952,953,971,991,1800,56,1922,719,730],
  .add 1933 [63,276,22,26,11] [1337,1930,1919,719,750,730],
  .add 1934 [299,276,22,26,11] [1923,1931,730,750],
  .add 1935 [529,276,22,26,11] [1496,1498,1537,971,972,1933,1934,806,1931,1908,827,1856,994,719,750,991,1534,1860,1932,54,209,932,768,912,789,1927,810,852,831],
  .add 1936 [470,3,413,11] [1492,849,850,1327,152,869,890],
  .add 1937 [276,22,26,11] [1496,1497,1933,1934,1935,1908,1856,994,719,952,787,932,808,829,1936,910,911,930,1925,950,951,831,56,810,991,789,970,768,209],
  .add 1938 [528,3,22,26,11] [1458,1496,1497,952,1337,1937,1908,1856,932,994,715,787,912,808,1927,829,1936,910,911,930,1377,950,951,852,56,831,991,810,970,789,209,768],
  .add 1939 [3,22,26,11] [1458,1496,1498,1537,1538,1337,1938,806,1937,1908,827,1856,994,971,972,715,1534,991,1800,56,1377,209,953,768,932,789,912,810,1927,831,852],
  .add 1940 [435,529,22,26,11] [1458,1537,1538,1539,1927,971,972,1937,1939,1856,912,1360,715,998,934,932,1343,873,914,913,953,994,894,1330,460,991,1335,1328,341,1651,481,1606,634,613,614,633,390],
  .add 1941 [529,22,26,11] [1458,1496,1497,1537,971,972,1940,1937,1939,1908,1342,1360,715,719,787,1343,808,994,829,991,849,1144,1499,1800,1377,1330,852,1380,831,532,810,789,769,768,750,1297,1365,1349,730,553,675,574,654,594,1640],
  .add 1942 [43,528,299,57,22,18,26,46] [1497,1377,952,787,932,808,912,829,1927,850,852,1492,831,910,810,930,789,951,1742],
  .add 1943 [22,26,11] [1458,1497,1941,1908,1856,1937,1939,952,787,715,719,932,808,1343,1942,829,994,1920,911,730,1492,750,851,769,831,789,810],
  .add 1944 [468,23,18,411,26] [1496,1499,1509,849,768,829,789,809],
  .add 1945 [31,527,15,318,43,23] [91,730,719,1337,209,44,994,970,991],
  .add 1946 [44,223] [1461,658],
  .add 1947 [241,48] [1460,677],
  .add 1948 [52,259] [1459,696],
  .add 1949 [277,56] [1458,715],
  .add 1950 [336,10] [1495,749],
  .add 1951 [354,14] [1496,768],
  .add 1952 [372,18] [1497,787],
  .add 1953 [475,42] [1540,915],
  .add 1954 [46,493] [1539,934],
  .add 1955 [511,50] [1538,953],
  .add 1956 [54,529] [1537,972],
  .add 1957 [33,219,52,48] [1458,1009],
  .add 1958 [52,219,11,63,55] [1458,1031]
]

private def lrat_Z32_B_c12 : List LRATStep := [
  .add 1959 [63,14,43,455,46,376] [1538,1055],
  .add 1960 [25,48,179,11,52,63] [1458,1093],
  .add 1961 [25,40,179,11,55,52,63] [1458,1101],
  .add 1962 [219,17,48,52] [1458,1117],
  .add 1963 [24,32,48,40,103,52,29,179] [1458,1121],
  .add 1964 [52,48,11,217,55,63] [1458,1125],
  .add 1965 [181,29,48,44,52] [1458,1126],
  .add 1966 [259,55,59] [1458,1144],
  .add 1967 [40,181,63,11,44] [1458,1189],
  .add 1968 [40,32,45,179,103,48,29] [1458,1204],
  .add 1969 [25,63,48,179,51,52] [1458,1214],
  .add 1970 [41,200,36,25,48,179,28,20,161,16,52] [1458,1215],
  .add 1971 [219,140,48,52] [1458,1272],
  .add 1972 [201,49,44,52] [1458,1429],
  .add 1973 [453,7,50,23,46] [1537,1465],
  .add 1974 [29,9,42,34,415,46] [1538,1489],
  .add 1975 [17,21,511] [1537,1490],
  .add 1976 [3,58,527,15,43] [1337,209,994,970,991],
  .add 1977 [58,392,26,11] [809,1943,1856,1861,1726,1908,789,1954,827,750,1944,1951,914,908,1813,1872,895,928,285,949,1976,1945,719,998,730,875,1317,294,1973,854,481,994,871,833,991,1614,970,930,1590,910],
  .add 1978 [392,26,11] [809,1977,1943,1861,1908,789,1323,1318,827,1944,1951,1380,1813,1872,1349,1365,532,1297,1376,1947,553,656,574,635,594,1815,613,633],
  .add 1979 [59,15,26,11] [1349,1365,1943,1978,1908,1947,1318,1323,828,1944,1380,1813,1872,532,1297,1376,553,656,574,635,594,1815,613,633],
  .add 1980 [57,15,26,11] [1343,1979,1943,1978,1856,1908,994,828,829,1944,991,1813,971,285,1377,951,850,930,1492,910],
  .add 1981 [546,451,527,50,15,413,46] [971,970,951,930,910,1492,890,850,352],
  .add 1982 [15,26,11] [1943,1978,1979,1980,1856,1908,1318,828,829,1949,1944,849,908,1813,1872,928,1297,285,949,1955,1976,932,998,912,869,1927,1981,853,991,833,994,199,892,890,871,910,850,930,1610,1614,481,124,694,1958,1913,634,457,1300,1426,614],
  .add 1983 [432,509,63,396,26,11] [851,1283,1337,1943,1982,1856,1908,831,1610,719,811,1360,791,1614,770,481,750,1317,730],
  .add 1984 [509,63,472,58,26,11] [1337,1354,1343,1927,1943,1978,1856,1908,998,1380,1949,853,1610,828,1944,695,833,1342,1360,1813,676,1983,532,1475,656,871,552,636,892,572,1328,592,481,1606,1530,390,1611,616,614,574,634,595,1816],
  .add 1985 [63,472,58,26,11] [1337,1354,1343,1984,1927,1943,1978,1982,1856,1908,719,998,1380,1949,930,853,828,829,1944,695,910,909,833,849,1872,1492,1475,869,532,851,890,552,831,1328,572,1049,481,592,770,750,730,1818,1917,574,534,553,1611,513,1151,492,170],
  .add 1986 [50,58,26,11] [1955,1943,1978,1982,1856,1908,932,828,829,1951,1944,912,789,908,1985,928,994,949,991,971,970,951,930,910,1492,1936,851,719,998,831,1392,811,730,791,750,770],
  .add 1987 [470,51,26,11] [1492,1891,1978,1982,851,829,831,1936,850,811,719,106,791,730,770,750],
  .add 1988 [58,26,11] [1986,1943,1856,1890,1987,1318,1375,1361,1311,1813,1872,910,1380,1376,930,532,950,1610,552,1887,1598,571,1430,591,675,612,654,633],
  .add 1989 [55,51,26,11] [1342,1360,1548,1943,1988,1318,1375,1361,1598,339,1380,1530,532,593,553,573],
  .add 1990 [51,26,11] [1890,1891,1989,1943,1988,1856,1813,1872,1956,1318,292,1375,1361,1311,1602,463,1376,952,1380,994,871,1946,932,532,1409,912,1493,552,575,892,481,571,1306,1335,591,492,612,513,633,534,1651,555,147],
  .add 1991 [470,26,11] [1492,1943,1978,1982,1988,1908,851,828,829,1323,1944,831,849,850,1936,1813,1872,811,1327,1377,719,1376,791,869,1949,770,890,695,750,1328,1335,1530,730,481,1347,1338,492,694,1641,673,1642,652,592,1626],
  .add 1992 [160,55,59,123] [573,552,553,572,339],
  .add 1993 [25,26,11] [1309,1943,1978,1988,1990,1991,1856,1908,1318,1323,828,910,1944,1380,930,1703,1872,532,951,1956,1966,1992,339,1530,592,593,1606,280,481,402,1300,612,1957,633],
  .add 1994 [26,11] [1943,1978,1988,1990,1991,1993,1856,1908,1318,1323,828,910,1944,1380,930,1703,1872,532,951,1376,553,1956,573,1966,592,1530,611,594,1426,593,631,574,280,652,1604,673,1949,694],
  .add 1995 [18,84,50,23,14,59,11] [1951,1994,789,148,809,1800,828,1499,1712,849,888,1533,1344,481,492],
  .add 1996 [19,33,23,20,59,11] [255,150,1908,1861,719,148,236,826,1800,846,1499,867,848,888,828,1372,1335,1726,1957,750,1643,730],
  .add 1997 [33,23,25,20,59,11] [1361,1996,1318,1323,1309,1365,1994,1995,1951,148,276,513,789,1800,534,809,1499,554,828,574,848,594,351,1530,1948],
  .add 1998 [23,25,20,59,11] [1318,1323,1997,1994,276,1151,695,1948,1949,323],
  .add 1999 [25,20,59,11] [1365,1998,1994,1951,148,788,1800,808,1499,828,849,848,830,1693,810],
  .add 2000 [22,20,59,11] [1943,1999,148,1800,1859,1499,719,849,1751,830,808,810,828,790,1712,848,888,1693,1372,1335,1344,205,1948,1702,675,789,654,769,750,730,1317,1640,481,594,1753,492,1639,1858,313],
  .add 2001 [15,20,59,11] [1365,1349,2000,1861,1994,1318,1323,142,204,826,148,1301,1800,1859,1948,1499,1509,719,998,675,849,828,1646,1533,1726,615,481,750,730,91,1347,846,492,867,513,888,534,555,575,594,595,1530,315],
  .add 2002 [392,20,59,11] [809,1726,2000,2001,1861,1994,750,1951,1693,826,148,789,846,1800,1859,150,1564,867,719,888,730,1372,1335,1643,675,653,654,673,104,694,1949],
  .add 2003 [20,59,11] [1999,2000,2001,2002,1994,1318,1323,828,148,1800,1859,1499,1712,719,849,848,888,830,354,236,1372,811,1995,1948,791,513,1702,534,1530,555,594,575],
  .add 2004 [59,11] [2003,1861,1994,1295,826,148,846,1800,1859,1499,719,998,848,1751,867,828,808,888,1726,1318,1323,256,1372,258,1335,1344,158,750,1380,1948,675,1949,730,531,655,694,1317,551,635,673,481,571,615,653,492,591,595,1625,1963,574],
  .add 2005 [21,23,11] [1295,1318,1357,1872,1861,1994,1380,1859,1499,826,256,531,719,998,848,846,551,867,828,571,888,1726,1372,258,158,750,591,1949,730,1626,694,1324,673,653,652,1640,1358,593,572],
  .add 2006 [145,179,7,52,103,11] [575,1948,1994,594,1324,1640,675,654,1957,655,102,595,635,615],
  .add 2007 [24,7,52,374,23,11] [1291,1317,1318,2005,1861,1994,998,481,1380,532,826,553,573,592,2006,555,534,513,492,1344,1293,789,1951,91,846,867,888,1813,1297,1818,574],
  .add 2008 [7,52,374,23,11] [1317,2007,1948,1318,2005,1856,1861,1994,2004,481,1309,276,1380,1381,532,826,1324,552,1521,675,572,654,1557,592,1640,1960,594,593,1606,994,574,991,554,970,534,949,513,928,492,1344,170,886,907],
  .add 2009 [25,448,179,15,44,43,52,409] [1320,867,846,1377,297,1878,1949,612,694,674,673,654,1373,633],
  .add 2010 [49,181,44,52,23,11] [1972,284,614],
  .add 2011 [52,392,23,11] [1948,809,1318,2005,2008,1856,1861,1994,2004,1726,1380,532,826,750,552,730,719,1299,1859,42,34,789,1951,1976,36,1297,949,572,928,592,908,888,2009,1858,613,2010,632,675,652,1646,673,614,694,1949,1377,380,846,867],
  .add 2012 [392,23,11] [809,2011,1318,2005,1861,1994,1726,1301,1372,826,750,1951,789,34,144,236,719,846,730,867,1317,1293,888,481,1813,492,434,1818,513,575,534,555],
  .add 2013 [43,24,53,23,11] [1376,280,1318,2005,1994,1380,532,323,553,1949,573,695,593,613,1825,1110,654,1210,634],
  .add 2014 [468,38,411,11] [888,1712],
  .add 2015 [53,23,11] [1318,2005,2012,1856,1994,2004,1380,532,828,1372,323,552,2014,1949,908,1813,695,928,1376,280,2013,276,1151,572,1375,1334,1373,593,949,675,970,654,991,634,994,614,151],
  .add 2016 [181,25,507,44,23,11] [1318,2005,2015,1994,2004,1380,532,1948,2010,276,552,1530,572,1375,1334,592,949,1960,970,994,991],
  .add 2017 [25,507,43,23,11] [1309,2016,1318,2005,2015,1994,2004,594,1380,532,276,574,552,572,554,592,593,534,1361,170,513,949,492,481,1300,1960,1957,994,991,970,1334,325,633,612],
  .add 2018 [180,507,43,23,11] [594,2017,1376,1318,2005,2015,1994,575,555,1426,1380,532,1948,534,675,553,513,573,574,592,593,1361,170,949,492,1506,481,612,1339],
  .add 2019 [507,43,23,11] [2017,2018,1376,2005,2015,1994,2004,2010,1965,1948,675,1747,1530,654,949,1334,1704,970,994,991],
  .add 2020 [43,23,11] [1376,2019,1318,2005,2012,2015,1856,1994,928,828,908,1499,1534,2014,1509,849,848,719,1344,1328,830,1377,236,481,811,1949,492,791,694,513,770,534,750,554,730,573,1324,592,673,1626,652],
  .add 2021 [23,11] [1318,2005,2012,2015,2020,1856,1994,2004,1380,828,1859,1813,719,1499,1712,2014,1509,849,848,887,1344,830,236,907,811,928,791,770,750,730,1317,1324,108,106,481,949,492,970,513,991,534,994,554,573,592,2006,1960,555],
  .add 2022 [529,197,52,48,11] [971,1956,1994,2004,991,1334,994,631,1964],
  .add 2023 [55,374,31,39,179,238,11] [1342,352,1994,654,1951,1334,789,633,1298,612],
  .add 2024 [50,179,52,20,48,42,11] [611,1948,675,2022,1856,1994,2004,2021,951,1859,930,719,909,1751,1499,808,849,828,830,848,1712,2014,810,887,790,2023,907,928,949,970,991,994,1354,1343,1960,1380,1949,532,694,553,1913,573,313,593,1963,1965,1587],
  .add 2025 [468,51,299,11] [1499,1890,1751,2021,849,808,830,828,810,848,2014,790,106,195,730,770,750],
  .add 2026 [31,51,179,52,121,48,42,11] [1327,464,106,1856,1994,2004,2021,1859,719,2025,730,909,750,930,769,950,1910,970,869,991,849,994,830,1343,1960,810,1949,551,790,789,1881,770],
  .add 2027 [179,52,20,48,42,11] [611,2024,1381,2022,1856,1994,2004,2021,320,2026,952,1859,932,719,911,1751,2025,1622,808,909,828,930,848,950,869,890,1888,1651,1334,1298,633,612],
  .add 2028 [39,51,30,178,52,139,48,42,11] [1304,161,569,1856,1994,2004,2021,994,1859,991,719,971,2025,952,909,932,930,911,950,1622,970,1342,1334,1368,1298,589,591,610,570,631,341,652,1949,673,694],
  .add 2029 [51,30,52,20,48,42,11] [1948,2027,1381,675,1856,1994,2004,2021,550,1954,1859,320,2028,913,719,892,1751,2025,871,808,909,850,828,930,830,848,950,810,869,890,1888,911,932,952,971,991,994,1354,248,1380,789,532,1951,552,1729],
  .add 2030 [30,52,20,48,42,11] [2029,1856,1994,2004,2021,1955,1859,932,719,998,911,1751,1492,808,850,828,830,848,810,1499,869,909,890,930,951,1910,971,991,994,248,473,789,1951],
  .add 2031 [63,31,142,52,20,48,11] [1354,1343,1994,1380,1949,532,694,553,1913,295],
  .add 2032 [123,31,160,27] [552,573,572,553,295],
  .add 2033 [29,31,178,121,27] [313,295,591,551,571],
  .add 2034 [52,20,48,42,11] [2030,1381,2027,1994,2004,2021,1327,2033,592,572,573,2032,551,1869,2031,532,1951,994,512,1380,991,1294,481,492,1344,168,1786,789,830,810],
  .add 2035 [17,199,25,509,48,11] [1354,1350,1309,950,2004,994,633,991,654,971,970,675,951,1548],
  .add 2036 [25,28,31,509,53,20,48,11] [1309,351,950,1364,124,1947,1994,2004,656,481,636,492,512,532,2032,593,613,2035,513,534,554,574,595,615,616,635,151,1334,994,970,991],
  .add 2037 [546,31,509,11] [971,950,951,970,464],
  .add 2038 [31,509,53,20,48,11] [2037,124,351,1994,2004,991,481,994,1354,1343,1380,1949,532,695,2032,675,592,655,1177,636,1110,617,2036,597,1210,576,635,555,425,534,492,513]
]

private def lrat_Z32_B_c13 : List LRATStep := [
  .add 2039 [20,48,42,11] [2034,1856,1994,2004,2021,1954,1372,1301,1859,913,1951,998,892,788,871,808,828,2014,909,930,2038,848,850,869,830,890,1910,810,911,789,932,248,952,994,971,991],
  .add 2040 [21,42,11] [1295,1360,1856,1994,2004,2021,1859,719,998,1751,808,828,848,1499,869,909,1910,930],
  .add 2041 [468,42,11] [1499,2040,1856,1994,2004,2021,849,2039,1859,830,1324,719,810,730,1751,2025,790,750,808,769,770,828,789,1869,154,848,1712,2014,1326,887,352,239,1949,907,572,1865,928,592,654,949,970,991,994,1354,457,1424,612,1373,633],
  .add 2042 [54,63,42,11] [1852,1956,1283,1337,1354,1343,2040,2041,1994,2021,719,998,1380,1949,2039,909,532,1324,930,552,730,1910,951,750,869,769,849,830,810,790,789,770,1881],
  .add 2043 [31,42,11] [1295,2041,1856,1994,2004,2039,909,930,2037,991,994,1354,1343,2042,327,1380,1949,1342,1334,532,695,1180,2032,594,593,592,1235,467,1961],
  .add 2044 [63,42,11] [1354,1343,2042,2040,1994,1949,1342,1334,2039,327,695,1180,1449,594,1606,1235,481,1300],
  .add 2045 [42,11] [2040,2041,2043,2044,1856,1994,2004,2021,2039,909,994,1859,1324,930,991,719,998,730,971,1751,750,952,951,808,932,828,911,848,1492,869,850,890,830,195,810,770,790],
  .add 2046 [51,374,20,6,11] [790,1994,2045,430,719,730,1742,750,789,770,1301,1869,1868],
  .add 2047 [337,50,374,20,30,546,11] [769,1726,790,1856,1994,2045,789,828,770,848,1301,1869,1297,1499,1948,572,908,676,1571,928,970,949],
  .add 2048 [374,20,6,30,546,11] [2046,1856,1994,2004,2021,2045,2047,750,730,719,34,1952,789,808,1951,828,1976,1534,949,908,928],
  .add 2049 [372,11] [1751,1952,1994,719,34],
  .add 2050 [3,11] [1291,1337,1856,1994,2004,2021,2045,2049,994,430,808,991,828,971,1534,951,908,930,928,910,949,1936,970,830,1360,54,810,2048],
  .add 2051 [546,30,6,50,20,11] [971,2048,1856,2021,951,810,930,830,910,850,1492],
  .add 2052 [453,63,376,337,472,11] [892,1856,1994,2045,1450,411,1956,791,473,770],
  .add 2053 [30,6,50,20,11] [2051,1955,1856,1994,2004,2021,2045,2049,2050,991,932,808,719,998,994,912,828,730,1927,848,750,852,869,769,832,812,2052,871,850,830,810,789,248,411,1956,890,951,910,930],
  .add 2054 [19,63,470,179,276,103,337,20,11] [1908,144,2045,411,890,869,849,830,1438,1049,770,1301,1865,694,1913,1646,154,457,614,654,612,1858,633,1373],
  .add 2055 [63,470,179,276,16,337,20,11] [1337,1492,1380,769,1994,2021,2045,998,851,2054,832,789,812,810,791,830,770,849,1301,1297,869,694,1913,890,674,154,457,1424,654,612,1373,633],
  .add 2056 [18,546,376,337,50,11] [791,769,1856,2021,2050,770,789,998,810,830,849,1499,869,908,1981,928,949],
  .add 2057 [470,6,50,20,11] [1492,2053,1856,1994,2004,2021,2045,2049,2050,851,1377,1351,808,719,832,1949,1380,828,730,812,532,750,2032,592,2055,994,991,2056,240,970,949,928,908,1499,2014,849,1372,1344,1328,830,694,481,810,674,492,790,513,770,534,1297,1646,554,615,574,596,594,576,614,555,237],
  .add 2058 [6,50,20,11] [2053,2057,1856,1994,2004,2045,1377,1351,910,1949,1380,930,695,532,951,2037,676,2032,1956,991,592,1342,1334,994,611,656,631,635,1180,1470,1731,594,694,1914,1913,1961,1235],
  .add 2059 [529,63,7,20,11] [1956,1354,1317,1994,2045,1342,1334,1141,481,1324,1912,1967,552,492,594,571,513,575,590,534,555,151,434,610,2022],
  .add 2060 [30,355,470,432,63,11] [788,850,1337,2021,2045,808,830,998,828,810,848,789,869,411,890],
  .add 2061 [52,470,63,7,20,11] [1492,1354,1343,1994,2045,1380,1949,1324,532,694,1913,673,1297,653,1951,1640,2060,2032,313,593],
  .add 2062 [63,50,20,11] [1337,2058,1856,1994,2021,2045,998,2059,1450,951,871,930,910,2061,1372,1301,890,1951,869,2060,849,93,830,789,810],
  .add 2063 [431,217,276,546,48,50,11] [1499,971,1856,1994,2050,908,951,998,928,930,869,949,910,890,970,1372,1342,694,652,673],
  .add 2064 [31,50,20,11] [2058,2062,1994,2004,2021,2045,93,994,1324,1377,1351,991,1949,1380,695,532,675,2032,592,1626,2063,849,830,810,789,1951,1301,1297,1646,694,1732,673,1957,1878,1640,1858],
  .add 2065 [50,20,11] [2064,2058,2062,1856,1994,2004,2021,2045,2049,2050,1317,994,1324,808,998,481,991,828,971,848,951,1499,869,930,908,910,928,1492,890,949,850,1372,1344,970,830,1948,492,1342,1330,810,675,654,1095,1640,1297,1641,1951,1368,789],
  .add 2066 [29,50,469,19,17,15,3] [1355,43,1297,1956,909,951,930],
  .add 2067 [489,508,528,161,200,23,19] [930,1572,1370,593,614],
  .add 2068 [23,19,17,15,9,3] [2021,190,191,1353,1294,1337,1299,1950,1381,1949,551,994,769,1865,788,654,807,634,827,1661,1509,2066,908,572,592,1518,951,2067,909,49,433,1976,928,949],
  .add 2069 [47,28,238,19,24,17,20,15] [1322,1370,1381,1108,551,572,593,614,634,1962,654,246],
  .add 2070 [55,161,220,19] [1298,1480],
  .add 2071 [486,393,17,15,3] [908,828,1499,847,849,848,866,829,1351,36,907,886],
  .add 2072 [50,42,507,54,46,411,19,15,566] [949,1956,847,970,951,991,930,205,909,888,1499,867,848,1327],
  .add 2073 [51,28,238,19,24,17,20,15] [1332,1348,1381,1108,551,1661,634,1962,654,246],
  .add 2074 [28,487,411,238,19,24,17,20,15,3] [2069,2073,928,655,1381,1337,949,551,994,572,2070,2072,49,1976],
  .add 2075 [19,17,15,9,3] [190,1353,1294,2068,1337,2050,1949,994,1950,1865,769,788,808,828,2071,2074,1355,43,1297,1366,928,2072],
  .add 2076 [26,470,375,15] [1492,809,851,829,831,849,850,810,1327,193,869,890],
  .add 2077 [50,42,46,179,17,15,9,3] [1955,2045,2075,932,1950,911,769,789,809,2076,828,328,1956,951,930,909,1499,1509,849,810,830],
  .add 2078 [42,46,238,28,17,15,9,3] [2045,2075,33,1294,1337,1950,1381,994,769,551,789,572,592,2077,1332,1348,1557,1661,1108,810,634,830,1962,654,1349,37,991,850,971,1492,952,911,932],
  .add 2079 [50,43,46,179,375,17,15,3] [1330,809,1351,1956,2071,951,928,930,949,910,1976,1492,2076,1349,198,850,1301,1962,612,830,633,810,1323],
  .add 2080 [46,238,28,17,15,9,3] [2078,1351,33,1294,2075,2050,1330,1381,1950,1956,551,769,952,572,789,932,592,912,2079,1927,430,1557,852,831,810],
  .add 2081 [395,50,42,47,179,17,15,9,3] [830,1955,1788,1337,933,994,913,991,1927,1349,198,1315,612,1705,37,850,852,1492,831,911,328,931,1956,951],
  .add 2082 [50,42,47,179,17,15,9,3] [2081,2045,2075,1337,1950,994,769,789,810,288,1299,2076,1518,911,951,931],
  .add 2083 [51,47,238,28,24,17,20,15] [1332,1348,1743,1108,551,1661,634,1962,654,436],
  .add 2084 [238,28,17,15,9,3] [2080,33,1353,1294,2075,1337,2050,2083,1381,1949,994,1950,551,769,572,789,592,2082,433,810,830,1755,991,1349,198,1315,612,694,1004,673],
  .add 2085 [28,17,15,9,3] [2084,33,1353,1294,2075,1337,2050,674,1381,1949,994,1950,694,551,695,769,1301,48,130,572,676,675,789,656,592,1349,809,635,991,829,1661,1755,2082,2077],
  .add 2086 [17,15,9,3] [2085,33,1294,2075,2050,1321,43,1297,1366,1331,1339,1950,1956,769,951,789,931,911,1492,2076,1301,1511,37,1299,850,810,830],
  .add 2087 [55,220,470,161,15,3] [2070,328,2050,2076,1950,789,769],
  .add 2088 [393,468,15,3] [828,1499,847,849,848,829,1327,36,867,888],
  .add 2089 [468,15,3] [2088,2050,809,1950,769,788,789,807,808,191,1509,827],
  .add 2090 [50,161,46,42,15,3] [1955,932,2089,1337,911,909,994,930,951,971,1956,991,2087,1349,1966,655,675],
  .add 2091 [238,219,32,36,28,123] [655,654,636,1309,616,553,595,574],
  .add 2092 [529,239,15,566] [971,1956,991,1349,1966,675],
  .add 2093 [26,393,470,239,15,355] [2076,829,1492,789,850,1865,1326,1949],
  .add 2094 [27,239,527,15,3] [1301,1337,328,1948,994,970,675,991,1349],
  .add 2095 [28,46,42,123,15,3] [2045,552,1337,2089,1950,572,994,909,769,2090,930,788,1332,1348,1661,950,634,2091,2094,2092,952,932,911,2076,2093,789,808,1299,1564,1866,675,1972],
  .add 2096 [46,42,123,15,3] [2095,1337,2089,1366,994,909,2090,930,573,951,553,971,1365,991],
  .add 2097 [51,28,47,123,15,3] [1332,1348,1316,552,553,1661,574,634,595,2091,616,1736,48,445,637,1947,657],
  .add 2098 [239,50,42,15,9,3] [2045,1337,2089,1950,994,909,769,2092,929,788,951,949,931,2094,911,2076,2093,789,808,1865,1564,1949,675,1340],
  .add 2099 [470,59,413,3] [1492,849,850,1327,410,869,890],
  .add 2100 [26,22,220,50,161,47,42,3] [1994,1955,1337,1950,933,994,769,913,788,1927,808,829,1788,991,2099,911,931,951,1956,2070,789,810,831,851,852,1670],
  .add 2101 [19,202,163,47] [1322,1370,595,616],
  .add 2102 [22,375,220,50,161,47,42,15,3] [2100,810,1337,328,830,994,1956,1788,951,991,931,2099,911],
  .add 2103 [28,42,15,9,3] [2045,2089,33,2086,1337,1950,909,1380,994,769,532,552,2096,2097,572,1316,2098,553,655,574,636,2101,789,809,2102,1299,1510,1519,829,991,1788],
  .add 2104 [42,15,9,3] [2103,33,2086,1366,1339,1380,2098,532,655,2096,1316,1513,553,573,592,2102,612,1505],
  .add 2105 [238,47,15,9,3] [655,1856,1316,2104,33,2086,636,1950,1297,1730,1381,1380,769,551,532,1661,553,574,594,2101,613,614,789,1305,654,1678,633,1976,48,949,1842,929,1379,910,2076],
  .add 2106 [19,239,393,50,43,15,3] [49,243,2050,1976,1950,949,769,929,2093,910],
  .add 2107 [415,452,434] [851,871,852,1327],
  .add 2108 [47,15,9,3] [1856,2105,2104,33,2086,1328,1950,1297,209,433,1380,769,1850,1956,532,808,2097,2106,951,789,931,810,912,1927,892,2107,831,1301,1379,1948,675],
  .add 2109 [50,15,9,3] [2089,2104,2108,33,2086,2050,908,1297,209,928,1380,1950,1956,949,532,769,951,1976,930,49,910,789,2099,830,810,1299,1519],
  .add 2110 [15,9,3] [2104,2108,2109,33,2086,2050,1297,1332,1348,56,430,285,1380,1950,1976,532,769,950,552,788,930,1661,808,910,634,2093,2091],
  .add 2111 [22,238,50,28,47,42,9,3] [655,1856,1316,2110,1337,1950,770,994,790,810,830,1788,991,2099,1315,131,911,1381,931,551,951,572,1956,592,2100,1334,1379,443,654,1677],
  .add 2112 [238,50,28,47,42,9,3] [2111,1955,1856,1316,2110,1337,1299,288,933,1950,770,994,654,913,790,809,829,1788,991,131,44,1323,281,850,633,871,1653,892],
  .add 2113 [52,239,9] [1948,674,675,694,1340,1949],
  .add 2114 [412,47,375,3] [830,809,810,829,288],
  .add 2115 [50,47,42,9,3] [1955,1856,1316,2110,1337,933,1950,770,994,913,790,1927,2114,853,1788,991,2099,1315,131,911,2113,931,2112,951,1331,1339,1355,1956,791,1140,1511,291,443,812,833],
  .add 2116 [415,510,42,3] [851,933,1337,1492,913,994,911,1927,931,2107,852,950,892,1670,970,410,991],
  .add 2117 [238,201,32,36,48,28,24] [655,634,635,2091,654,1374,532,1108,1380,1962],
  .add 2118 [22,28,414,472,51,413,24,47,357,9] [832,1743,790,812,551,810,791,572,831,1322,1370,1870,593,1379,614,2117,2113,462,1372,850,892,871]
]

private def lrat_Z32_B_c14 : List LRATStep := [
  .add 2119 [28,414,472,51,47,9,3] [1743,1856,1316,2110,1950,770,790,2114,2118,288,1559,831,1564,811,791],
  .add 2120 [47,42,9,3] [1856,2115,1337,2110,1950,994,770,1545,952,933,2116,913,832,2119,1355,791,811,812,831,288],
  .add 2121 [55,19,238,27,28,51,9] [1356,443,1368,1298,654,633,612,591,570,550,1382,1381,305],
  .add 2122 [54,413,46,42,3] [1956,849,1337,952,1499,994,932,909,911,930,2099,950,991,970],
  .add 2123 [415,472,42,3] [2116,1927,1337,952,2107,852,994,971,892,991,410],
  .add 2124 [19,55,9,27,28,51] [2121,1548,2113,675,453],
  .add 2125 [22,28,51,42,9,3] [2045,2120,2110,1950,1954,770,913,790,2123,810,832,830,831,812,2122,791,2124],
  .add 2126 [238,27,44,23,28,51] [654,1557,1375,1311,1361,633,1381,612,256,591,1382,570],
  .add 2127 [27,28,51,42,9,3] [2125,2045,2120,2110,1299,1950,770,2126,2113,323,1949,695,1905,675,791,453,811,2122,830],
  .add 2128 [28,51,42,9,3] [2125,2127,2045,2120,2110,1299,1950,1954,770,913,790,2123,809,831,829,811,2122,791,1548,676,656,2070,572,1566,1380,225,1294,1381,551],
  .add 2129 [22,29,51,396,472,357,9] [812,790,335,791,810,1870,119,830,892,850,871],
  .add 2130 [19,51,42,9,3] [1870,2128,2045,2120,1974,335,2110,1331,119,1950,1954,832,770,913,2129,790,892,1299,1375,1361,1564,809,871,675,850,654,1462,829,633,1551,276,1566,551,1380,1381,213],
  .add 2131 [51,42,9,3] [2128,2130,2045,2120,2110,1331,1950,1954,770,913,791,2123,811,832,830,831,2129,2122,276,1299,1375,1361,1548,43,675,1380,654,1462,531,633,1551,551],
  .add 2132 [413,50,46,42,3] [849,1955,1337,1499,932,994,909,911,930,2099,951,991,971],
  .add 2133 [42,9,3] [2045,2120,2131,2110,1950,2132,770,830,790,811,810,809,791,1299,1517,828,829,1564,236,676,848,656,1499,909,930,951,1956,2070,572,1566,1380,213,1294,1381,551],
  .add 2134 [47,51,9,3] [1856,2110,2133,1337,1950,770,1328,433,430,56,994,790,810,991,831,1838,931,912,1927,892,2107],
  .add 2135 [51,9,3] [2134,2110,2133,1337,2050,1328,430,56,994,1950,991,770,971,790,952,809,932,829,912,1927,892,2107,831,811,810,791,1299,1375,1361,1357,1564,1870,676,871,1875,656,850,532,635,335,1732],
  .add 2136 [472,415,38] [1927,892,2107],
  .add 2137 [27,28,47,9,3] [1379,288,1856,1316,2110,2133,2135,1337,1950,1328,243,994,770,791,812,832,2136,912,931,1838,951,991,1956,1315,131,443,1334,2113,1381,654,551,1677,572,592],
  .add 2138 [26,47,9,3] [1994,2110,2133,2135,1337,1950,1328,433,1955,994,770,933,790,914,810,894,831,874,2136,912,931,1838,951,991,1956,49,54,791,854,812,833],
  .add 2139 [47,9,3] [1856,1316,2138,2110,2133,2135,1337,1950,1379,288,2137,243,1328,994,770,1339,791,812,832,2136,912,931,1838,951,991,1956,1315,131,443,1334,1511],
  .add 2140 [22,9,3] [2110,2133,2135,2139,2050,1328,1955,932,1950,912,770,2136,790,832,810,812,831,791,243],
  .add 2141 [470,413,38] [1492,890,849,850,869,1327],
  .add 2142 [27,9,3] [2110,2133,2135,2139,2140,1337,2050,1328,243,1299,1357,994,1950,770,791,811,830,2141,910,930,951,971,1956,991,1330,1334,325,1966,1380,676,532,656,1992,635,592,614,612,593,633,280,654,2113],
  .add 2143 [9,3] [2110,2133,2135,2139,2142,1337,2050,1328,1955,932,994,1950,912,770,2136,790,831,809,811,829,791,2141,49,910,991,930,971,951],
  .add 2144 [19,27,472,51,47,3] [1743,1870,1856,1316,1379,1322,1370,1355,1950,551,572,593,614,2117,1736,1728,1301,1372,1949,770,892,1326,790,871,2114,850],
  .add 2145 [27,376,472,51,47,3] [2144,1743,1856,1316,1379,791,1950,551,770,1661,1332,1348,1301,1366,2117,1736],
  .add 2146 [238,201,32,36,28,51,24,47] [634,2117,654,436],
  .add 2147 [374,51,47,3] [790,1513,1743,1856,1316,2143,1950,551,481,769,770,789,1661,1332,1348,2097,2146,533,1736,1728,1866,1949,1352,187,513,492],
  .add 2148 [27,396,472,51,47,3] [2145,288,812],
  .add 2149 [19,239,23,141,51,47] [1322,1370,1355,1728,572,1949,593,247,614,1736],
  .add 2150 [51,47,42,3] [1743,1856,1337,2143,2147,1316,1950,994,481,551,1545,571,952,933,2116,913,832,2148,831,811,810,1375,1311,1361,1299,591,612,633,654,1728,2149,1949,791,187,770,492,1366,2097,512,533,532,513,267],
  .add 2151 [413,470,47,42,3] [2099,2150,1337,1788,994,991],
  .add 2152 [19,27,47,42,3] [1322,1370,1355,1379,322,1362,1856,2150,2143,1956,1950,951,481,931,911,2151,2114,790,770,1301,1948,675,2117,614,1858,512,1380,492,166],
  .add 2153 [27,47,42,3] [288,2152,1856,2150,1950,1955,769,2116,789,832,2114,812,2151,791,911,770,931,328,951,1956],
  .add 2154 [22,19,47,42,3] [1322,1370,1355,1856,2150,2153,1337,1316,1950,1955,994,1382,769,2116,570,788,831,591,808,810,612,829,790,2151,1788,770,911,991,931,1349,1315,951,1956,2092,1356,655,633,2070,1971,572],
  .add 2155 [413,19,47,42,3] [2151,1370,1355,2154,2150,2143,1316,911,1299,1564,481,931,676,951,1570,656,1956,635,2070,614,572,1592,551,213,1381],
  .add 2156 [41,527,23,19,566] [1356,1323,970,991],
  .add 2157 [19,47,42,3] [2154,1856,2150,1322,1370,1355,2155,1337,2143,1316,1299,1564,1950,2114,994,481,676,790,656,770,2089,909,929,949,2156,635,614,593,1592,572,213,551,1381],
  .add 2158 [28,178,198,39,59,24,47] [1653,1382,368,570,591],
  .add 2159 [47,42,3] [1856,2150,2153,2157,1337,2143,1316,1950,1955,994,481,769,933,2116,789,913,831,2114,810,811,2151,1788,1299,791,911,991,770,931,1315,281,44,1323,1349,951,1948,850,675,1956,871,654,892,633,1677,592,2158,1992,43,1567],
  .add 2160 [18,23,50,42,3] [2021,2159,1950,2132,769,830,789,811,809,791,829,770,1510,2089,909],
  .add 2161 [26,23,50,42,3] [1994,2160,1955,2159,1337,1950,932,2132,994,769,911,829,788,809,807,790,827,770,2089,908,909,928,930,2072,951,971,991,44,205,474,848,890,869],
  .add 2162 [28,160,32,40,19,23,3] [572,1299,2143,1566,481,512,1380,492,213,293,1381,1949,1154,1905,633,654],
  .add 2163 [23,50,42,3] [2021,1299,2160,2161,2159,1337,2143,1950,1564,191,236,994,481,676,770,656,790,809,828,848,1499,909,930,951,1570,971,1956,991,1368,2070,1992,2162,43,1567],
  .add 2164 [50,42,3] [2163,2045,2159,1337,1950,2132,994,769,830,788,810,808,790,789,828,829,770,2089,328,908,2072,928],
  .add 2165 [26,18,23,42,3] [1994,2159,2164,1337,1950,1954,994,769,913,789,2123,831,811,791,770,204,2076,991,911,971,932,952],
  .add 2166 [15,27,23,42,3] [2089,288,1299,2164,909,1366,2126,930,2094,950],
  .add 2167 [28,55,27,23,51,3] [1548,1334,1299,1311,1361,2126,2143,676,674,675,481,656,453,635,694,614,1949,593,293,572,492,552,512,531,532,551,256],
  .add 2168 [18,23,42,3] [2165,2021,1299,2159,2164,2143,2166,1950,1375,1311,1361,481,770,791,811,830,2122,1548,2167,676,276,43,656,1567,635,553,614,573,593],
  .add 2169 [16,29,19,32,40,36,44,23,65] [1380,1567,1564,1566,676,571,656,591,635,612,614,633,593,654,573,675,553,1363],
  .add 2170 [23,42,3] [2021,1299,2168,2159,2164,2143,1950,1564,1375,1311,1361,481,676,656,635,614,593,2162,2169,1366,43,213,1367,770,2122,1381,1949,790,1905,809,654,829,633,276,612,551,591,571],
  .add 2171 [18,42,3] [2045,2159,2170,1950,1954,769,913,789,2123,810,832,830,831,812,2122,791,328,770],
  .add 2172 [138,55,51] [550,1382,1381,305],
  .add 2173 [239,26,42,3] [1994,2159,2170,1337,1950,1954,994,769,913,788,2123,808,831,810,790,770,2092,2093,952,911,932],
  .add 2174 [26,42,3] [1994,2173,2159,2164,2170,2171,1950,655,1954,769,913,788,2123,808,831,829,810,2122,790,2172,1368,1298,1356,770,635,1366,1202,570,591,612,633,654,1309,551,531,1381,1380,225],
  .add 2175 [15,42,3] [2089,2159,2164,2171,2174,1337,909,1366,1332,1348,328,994,930,950,2094,970,991,1365,1349,2117,614,1202,1858,551,1380,1381,190],
  .add 2176 [239,55,413,19,51,46,42,566] [674,1548,1870,1954,675,913,453,694,1949,1326,850,1492,871,911,892,932,1335,952,991,971],
  .add 2177 [120,55,51] [531,1381,1380,225],
  .add 2178 [28,121,160,238,139,32,36,40] [570,572,591,551,612,1309,633,654],
  .add 2179 [42,3] [2045,2159,2164,2171,1337,2143,2170,2174,2175,1950,994,481,770,790,810,830,2122,2176,2172,2177,1368,1298,1356,655,2070,573,2178,43,1567,553,1992,2032,1669,991,952,971],
  .add 2180 [437,474] [874,895,894,875,1304],
  .add 2181 [55,26,18,436,22,3] [1994,2179,1950,209,54,770,854,791,833,812],
  .add 2182 [26,18,50,22,3] [1994,1955,1337,1950,933,994,769,914,789,2180,810,2181,831,1956,851,951,1492,931,910,912,929,1927,2136,949,852,970,410,991],
  .add 2183 [28,180,59,103,24,47] [594,531,574,551,553,572,532,593,368],
  .add 2184 [55,27,18,474,47,3] [288,1362,328,1334,1379,1856,1337,2143,2179,1950,994,481,54,1330,770,1380,791,812,832,852,1927,912,931,1838,991,1315,1966,675,1730,1842,2183,1567,1992,592,593,1957,1677,1313,315,873,894],
  .add 2185 [102,47,3] [512,1380,2143,2179,224,481,492],
  .add 2186 [50,26,47,3] [1994,1316,2185,1337,2179,433,1950,531,994,2182,769,551,49,1322,1370,1355,788,991,572,808,1838,593,931,614,912,1730,1927,2106,770,790,810,831,851,852,1492,240,910,970,929,949],
  .add 2187 [26,47,3] [2186,1337,2179,433,404,56,2147,994,991,810,1838,831,931,2136,912],
  .add 2188 [15,28,47,3] [1316,2185,2187,2179,1379,1858,1301,1842,1948,1730,675],
  .add 2189 [415,47,3] [851,2187,1337,2179,1492,430,243,994,910,1955,929,933,949,914,2184,1956,970,951,991,931,912,1927,2136,852,410],
  .add 2190 [47,3] [1856,2187,2189,2179,433,1950,243,832,812,791,770,1297,2188],
  .add 2191 [55,18,434,26,3] [1994,2179,1950,209,54,770,852,791,831,811],
  .add 2192 [18,23,50,26,3] [1952,2021,1955,1337,2190,807,1950,932,994,827,769,912,1944,789,1927,908,809,2191,928,829,1956,949,951,970,930,991,910,2099],
  .add 2193 [55,19,23,3] [1368,1298,1356,1564,1299,2143,2179,676,481,1330,656,1380,2169,2070,1566,572],
  .add 2194 [468,26,3] [1499,2089,1994,849,1950,829,770,809,790],
  .add 2195 [18,50,26,3] [2192,2182],
  .add 2196 [50,26,3] [1955,2195,1994,2194,1337,2179,2190,932,49,1950,908,994,912,991,928,1927,949,970,1976,2193,54,770,852,790,831,810],
  .add 2197 [18,26,3] [1994,2196,1337,2179,2190,1950,56,994,769,991,789,971,952,932,912,1927,2191,970,950,930,910,891,2076,2107,770,831,791,811],
  .add 2198 [23,26,3] [2021,1299,2196,2197,1337,2143,2179,2190,1950,56,1375,1311,1361,285,1870,1564,2193,994,481,1357,991,770,676,1956,970,790,656,952,950,809,635,932,930,829,614,912,910,1874,593,1492,572,850,2169,1351]
]

private def lrat_Z32_B_c15 : List LRATStep := [
  .add 2199 [55,26,3] [1994,2196,2198,1337,2179,2190,1950,56,994,54,209,991,770,971,790,952,810,932,831,912,852,1927],
  .add 2200 [26,3] [1994,2196,2197,2198,2199,1337,2143,2179,2190,1950,56,1956,994,481,769,991,952,788,970,932,808,950,912,829,930,1927,910,891,1492,2141,2107,850,1306,831,1377,1351,492,810,1949,513,790,533,770,552,1297,1865,1332,1348,1202,2091,634],
  .add 2201 [181,59,40,55,23,43] [613,1966,633,1030],
  .add 2202 [55,23,3] [2021,1337,2143,2179,2190,2200,54,209,2193,1950,994,481,1330,1357,430,1334,770,791,1380,532,811,830,850,1492,910,930,951,971,991,2201,1992,594,593,575,170,492,513,534,554,555,574,276],
  .add 2203 [413,54,3] [849,1956,1337,2179,2190,2200,1499,994,430,908,951,928,930,949,910,970,2099,991],
  .add 2204 [23,3] [2021,2202,1299,2179,2190,2200,1950,2203,1357,430,243,769,830,1381,789,811,791,770,2089,1297,908,928,949,1976,2094,1323,1365,654,551,633,572,613,592,1858,2079,1380],
  .add 2205 [3] [2050,2179,2190,2200,2204,1950,430,243,769,1955,789,932,810,912,830,1927,2203,54,209,852,770,832,791,812],
  .add 2206 [298] [2205,719],
  .add 2207 [35] [2205,998],
  .add 2208 [59,28,472,40,55,23,43] [2205,2004,1966,2201,1330,1376,1357,1191,594,1380,532,675,574,1992,654,554,592,593,633,534,612,170,513,402,492,481],
  .add 2209 [30,63,377,14,50,23,43,46] [2206,2207,811,1955,2021,932,830,912,850,1927,871,852,1973,832,730,1135,751,772],
  .add 2210 [31,28,123,40,23,43] [1377,552,1376,1949,572,695,592,676,611,656,631,635,652,1732,280,694,674,673,654,348,633,612],
  .add 2211 [28,377,14,50,40,55,23,43,46] [811,1955,1330,1357,932,830,1380,912,532,2208,2210,2209,850,994,1492,991,910,971,930,951],
  .add 2212 [59,24,29,472,40,55,23,43] [2205,2004,1966,2201,1191,1330,1376,1357,594,675,1380,575,654,532,555,633,1992,534,592,593,513,612,170,492,402,481],
  .add 2213 [14,18,50,55,23,43,46,27] [1955,1330,1334,2021,1357,932,1380,1950,912,532,770,1927,791,811,2211,830,276,1456,2212,553,994,991,573,971,592,951,930,910,1492,2141,850,1372,313,1963,348,1430],
  .add 2214 [413,451,527,30,58,15,50,23,46] [2207,850,1981,1955,932,871,991,912,892,994,199],
  .add 2215 [18,50,55,23,43,46,27] [2206,2207,2213,1955,1330,1334,2021,1297,1357,932,1380,1950,912,532,769,2208,2210,789,809,828,1509,848,908,869,928,949,2214,830,811,791,771,751,730,294,1590,994,910,991,930,971,951],
  .add 2216 [160,123,23,27] [573,552,553,572,276],
  .add 2217 [19,161,55,44,23] [1564,2070,676,656],
  .add 2218 [55,23,43,46,27] [1334,1376,1357,1330,1380,532,2216,592,2217,2215,1311,1361,1548,612,593,633,1007],
  .add 2219 [14,28,358,18,470,23,43,27] [2206,772,1492,2021,1376,1357,751,1950,730,770,1324,791,811,830,850,2141,1377,1351,1372,1949,1380,694,532,673,2216,2210,652,592,390,632,612],
  .add 2220 [413,15,470,23] [2141,1492,193,850],
  .add 2221 [28,18,50,23,43,46,27] [2206,2207,1955,2021,1376,1357,2218,932,1950,1956,912,769,951,1927,789,930,809,910,828,891,2107,832,813,793,2219,2220,1301,1509,830,1948,908,811,928,791,949,771,970,751,730,1945,1324,294,848,675,994,869,654,991,890,1323,1365,633,1653],
  .add 2222 [18,50,23,43,46,27] [2221,2021,1376,1357,2218,1297,1950,1956,770,951,791,930,811,910,830,1492,2141,850,1328,1372,1377,1351,313,481,1949,1567,694,2216,674,593,1462,348,1430],
  .add 2223 [50,23,43,46,27] [2205,2207,1955,2222,2021,1376,1357,2218,932,1564,249,191,236,1950,1956,912,994,770,951,790,930,809,910,828,848,1499,869,908,890,928,1328,1344,949,481,970,2156,492,991,512,1191,532,675,2216,654,592,633,613,612,594,394,575,513,534,554,555,574,276],
  .add 2224 [259,23,27] [695,1948,1949,323],
  .add 2225 [23,43,46,27] [2206,2207,2021,2224,1376,1357,2218,2223,1950,676,1956,1311,1361,285,1375,656,952,770,635,932,614,912,593,2216,532,512,1875,830,811,792,791,772,751,730,1324,1293,675,492,2126,481,97],
  .add 2226 [397,28,55,472,43,27] [2207,832,1334,1330,1927,852,2136,1377,1328,1372,1344,1949,481,694,492,674,513,655,533,635,1732,1082,315,1095,654],
  .add 2227 [11,55,50] [1360,2065],
  .add 2228 [28,55,50,18,43,46,27] [2206,2207,1334,1330,2227,1955,2225,1380,1950,932,769,912,789,2226,810,812,830,791,849,771,770,1499,869,751,1301,908,730,1948,928,1324,211,949,675,994,1981,655,991,635,1365,1858,613,614,633,476,653,1949,673,694],
  .add 2229 [55,50,18,43,46,27] [2206,2207,1334,1330,2227,2228,1955,2225,1380,1950,1297,932,531,770,912,791,1927,812,853,832,1036,834,852,814,295,313,2033,793,1963,772,1324,751,730],
  .add 2230 [413,40,15,470,43,27] [1301,1297,1492,2141,850,1328,1344,1377,1351,481,1949,492,694,513,674,533,655,2032,635,592,615,1732,596,258,315,576,534,654,555,633,297,612],
  .add 2231 [11,54,50,411,43,46] [2004,2065,1308,1295,994,848,991,1499,970,908,949,928],
  .add 2232 [50,18,43,46,27] [2206,1955,1952,2229,2225,932,808,1956,912,828,951,1927,2231,930,1950,910,769,891,1492,789,2107,810,832,830,812,850,2141,791,1377,1351,1328,1372,1344,771,770,1949,481,751,2230,694,492,730,390,403,513,1324,533,673,2032,652,592,632,612],
  .add 2233 [39,20,547,28,55,51,43,27] [1328,1372,1330,318,481,994,1095,991,1651,1335],
  .add 2234 [434,415,14,55,51,18,22,27] [2206,853,852,834,464,324,814,730,793,751,772],
  .add 2235 [435,55,51,43,46,27] [2207,1927,873,1334,1330,1954,912,914,932,894,952,1328,1372,1344,318,971,481,994,492,991,513,1335,533,1651,1992,633,613,594,593,575,258,2233,534,339,555],
  .add 2236 [39,276,29,180,20,44,7,11,27] [1372,1344,694,1324,1317,673,481,652,492,1464,1641,1642],
  .add 2237 [336,55,18,43,46,27] [2206,2207,750,1950,2227,1330,2225,730,1342,2025,1360,1548,1742,324,1324,1317,789,675,481,810,654,830,1640,850,1606,871,109,1949,2236,892,912,932,952,1932,2059,994],
  .add 2238 [14,337,434,55,51,18,22,27] [770,2234,791,832,812],
  .add 2239 [20,142,32,28,258,40,16] [1151,1380,553,532],
  .add 2240 [55,18,43,46,27] [2206,1334,2237,2232,1330,2225,2177,1548,2235,676,2238,657,1297,1332,1348,103,637,616,730,595,574,2239,1360,1308,305,751,994,551,771,1202,791,635,812,655,2226,2092,912,952,932],
  .add 2241 [337,14,18,43,46,27] [2206,2207,770,2232,2240,2225,791,1956,812,952,832,932,851,912,1492,871,1927,2136,1738,910,1450,1372,324,1377,930,994,730,1949,950,1076,1879,970,991],
  .add 2242 [336,54,413,51,18,22,46,27] [2206,2207,750,1950,1956,730,2004,324,1622,850,910,871,930,1450,950,994,970,991],
  .add 2243 [18,43,46,27] [2206,2207,2232,2240,1742,2225,1956,789,952,810,932,830,912,2242,2241,1738,1301,195,103,1377,2136,730,1949,832,694,812,674,791,771,751,1729,1295,1874],
  .add 2244 [14,55,50,43,46,27] [2206,2207,1330,1955,2227,2243,2225,932,1950,248,240,912,770,994,1927,790,852,810,832,830,812,850,792,1492,871,772,910,892,751,930,1372,1344,1328,730,951,1948,481,1324,971,492,675,991,513,655,533,2070,1992],
  .add 2245 [413,15,527,451,566,30,50,19,46] [2207,850,1981,1955,871,991,932,205,912,892],
  .add 2246 [55,50,43,46,27] [2206,2207,1334,1330,2244,2227,2243,1297,2225,1301,1380,1950,240,248,1368,1298,1948,531,769,994,676,550,788,657,570,808,637,591,828,616,612,848,595,633,1499,869,574,653,908,2239,928,949,2245,830,810,790,771,751,730,1324,272,673,1949,694],
  .add 2247 [14,54,50,19,22,43,46] [2206,1951,1956,1955,788,951,932,808,930,912,828,910,1927,2231,891,1492,1950,2107,770,832,790,812,810,792,830,772,850,751,93,730],
  .add 2248 [431,15,54,50,19,43,46] [2207,1499,869,1956,908,951,928,930,949,910,970,890,411,205,994,991],
  .add 2249 [372] [2206,788,1751,769,1950],
  .add 2250 [390] [2249,807],
  .add 2251 [55,23,47,43,27] [1334,1330,1376,1357,1563,1379,1380,532,654,2216,633,592,613,611,612,593,631,317,280,652,1949,673,694],
  .add 2252 [30,547,14,472,23,18,43,27] [2206,2207,1927,2021,1376,1357,2243,852,1950,1563,1362,1379,832,770,654,813,791,793,811,772,830,751,850,730,871,105,892,994,1328,1372,1344,991,481,492,1323,512,633,532,613,1653,2216,109,1464,1949,652,694,673],
  .add 2253 [14,23,50,18,43,27] [2206,2207,2021,2243,1950,2251,770,1956,791,951,811,931,830,912,1558,910,929,949,970,2252,283,279,730,2136,751,832,772,813,793],
  .add 2254 [17,179,52,44,47,27] [217,1379,612,1705],
  .add 2255 [23,50,18,43,27] [1376,1357,2253,2243,1381,1297,1301,1362,1379,1563,551,572,1730,592,2254,1380,1858,613,614,1004,317,673,1949,694],
  .add 2256 [28,182,105,59,24,47] [596,533,576,553,555,574,534,595,368],
  .add 2257 [30,55,14,50,18,43,27] [2206,2207,1334,1330,2246,1955,2227,2255,1379,1380,1362,933,1950,914,770,2180,791,854,812,834,832,814,852,793,1927,873,772,912,894,751,931,1328,406,1372,1344,730,1838,481,994,1948,991,492,675,513,1730,533,615,1992,2256,592,109,1963,611,1949,315,631,694,652,673],
  .add 2258 [55,14,50,18,43,27] [2206,2207,2246,2257,1955,2227,2255,349,448,933,730,914,751,894,772,873,793,853,814,834],
  .add 2259 [14,50,18,43,27] [2207,2258,2255,2243,1379,1956,1856,1362,951,1950,931,770,912,791,1927,812,853,832,1036,852,2136,1377,1351,1328,1344,1949,481,694,492,673,513,1004,533,613,553,2032,594,593,574,313],
  .add 2260 [181,52,47,43,27] [613,1948,1379,1004,675,673,1730,694,614,1949,317],
  .add 2261 [15,47,43,27] [1297,1301,1362,2260,594,1858,574,512,1380,553,224,1853,492,572,481,551,117,1381],
  .add 2262 [18,43,27] [2206,2207,2243,1856,2261,2259,427,404,450,1956,730,952,751,933,772,914,793,894,813,873,832,853,852,834,1351,814,1380,1357,1563,1311,1361,532,1730,614,593,2032],
  .add 2263 [181,413,472,47,43,27] [2207,2260,2262,1379,1372,1370,892,614,871,1730,850,675,1377,695,1949],
  .add 2264 [413,50,47,43,27] [1362,2262,322,1322,1355,1956,951,931,912,2263,593,572,551,531,1381,512,1380,1308,224,1755,994,492,991,481,131],
  .add 2265 [23,47,43,27] [1357,1563,1362,2262,1381,1730,1322,1355,1370,551,614,572,593],
  .add 2266 [47,43,27] [2206,2207,1856,1362,2261,2265,2262,1950,770,322,1322,1355,1370,790,1956,810,952,830,933,2264,914,404,1743,450,894,551,730,873,572,751,593,772,614,792,1730,812,1728,832,1949,852,1326],
  .add 2267 [50,43,27] [2206,2249,2262,2266,2246,2225,2247,808,2248,828,849,848,2231,830,93,810,730,790,751,771],
  .add 2268 [28,338,55,43,27] [2206,1334,1330,2262,2267,1298,1368,2124,1548,481,676,657,637,616,595,574,2239,1360,305,751,553,730,533,1293,513,492],
  .add 2269 [21,29,338,32,36,55,51,27] [2206,1360,225,305,1334,2177,1548,751,1380,551,730,571,1324,591,675,612,1963,1110],
  .add 2270 [161,338,258,55,19,27] [2206,2070,676,655,1571,675,751,1324,730],
  .add 2271 [55,14,43,27] [1334,2262,2266,2267,2235,2225,1330,240,1298,1368,1548,852,1380,832,812,792,772,2270,2268,573,2269,532,552,553,571,1309,1363,591,675,612,654,633],
  .add 2272 [33,21,30,14,43,27] [2207,2249,258,1357,1308,2271,2266,2267,808,994,1956,828,952,848,932,869,912,890,892,910,871,930,850,950,830,970,1494,991,99],
  .add 2273 [181,276,48,32,21,24,28] [613,695,675,1628,673,694,1333,614,2117],
  .add 2274 [7,32,21,24,28,14,43,27] [2207,1324,272,2271,2262,2266,2267,2225,1949,1956,1293,2273,952,593,932,572,912,551,531,512,1875,492,830,481,810,1317,790,1950,770],
  .add 2275 [21,30,24,28,14,43,27] [2206,2272,2271,2266,2267,2225,1308,2274,1956,994,730,1494,952,830,932,850,912,1492,1927,910,852,930,832,950,812,970,792,991,772,2004,751],
  .add 2276 [413,48,33,20,30,24,28,472,43,27] [2207,850,2267,871,1875,892,532,1372,1651,553,634,574,594,613,614,633,390],
  .add 2277 [7,33,30,24,28,14,43,27] [2207,2249,1324,2272,2271,2262,2266,2267,2225,1956,1293,244,808,952,828,932,848,912,869,2276,830,810,790,770,1950,2004,1317,481,492,512,532,553,574,594,1640,1957,654,1372,675,890,1887,910,950,930],
  .add 2278 [33,30,24,28,14,43,27] [2205,2206,2207,2272,2277,2271,2266,2225,730,1956,750,952,770,932,790,912,810,830,850,2276,1492,871,1196,910,1450,930,994,950,991,970]
]

private def lrat_Z32_B_c16 : List LRATStep := [
  .add 2279 [413,48,32,20,30,24,28,472,43,27] [2207,850,2267,871,1875,892,532,1372,553,1651,574,634,595,615],
  .add 2280 [7,30,24,28,14,43,27] [1324,2275,2278,2271,2262,2266,2225,1947,1956,1293,952,932,912,2279,830,810,790,770,1950,1317,481,492,512,532,553,574,595,615,1817,655,656,675,104,695,1949],
  .add 2281 [30,24,28,14,43,27] [2205,2206,2207,2275,2278,2280,2271,2266,2225,730,1956,750,952,770,932,790,912,810,830,850,2279,1492,871,1196,910,1450,930,994,950,991,970],
  .add 2282 [21,319,31,24,28,472,14,51,22,43] [2207,1377,1351,260,1295,1927,1949,1380,751,853,531,772,551,792,572,812,1036,1082,694,593,674,2273,655,348,635,614],
  .add 2283 [397,48,33,217,276,472,51] [2207,832,1927,2136,853,363,1036,652,694,673],
  .add 2284 [48,33,181,319,276,31,472,14,51,22] [613,632,2283,812,792,772,751,351,1957,694,634,633,673,614,362,652],
  .add 2285 [397,201,49,33,472,51] [2207,832,1927,2136,853,363,1036,1972],
  .add 2286 [33,24,28,14,43,27] [2205,2206,2207,2281,2262,2267,1377,1351,2271,2266,93,236,1949,1380,1956,730,952,750,932,770,912,790,2282,810,532,830,553,849,574,869,594,2284,348,1196,614,2285,812,792,772,751,351,694,1972,674,363,655,890,636,635,910,616,1345,930,596,2037,576,991,555,994,534,123,513,481,492],
  .add 2287 [48,201,32,20,276,16,24,28] [634,695,1380,653,675,532,673,655,654,2091,694,636,635,1305,617,1346,481,597,492,576,513,555,534],
  .add 2288 [24,28,14,43,27] [2206,2286,2281,2262,2267,1377,1351,2271,2266,93,236,1949,1380,1956,730,695,952,676,932,657,912,2282,532,553,1732,574,2287,595,348,1238,616,637],
  .add 2289 [413,216,20,30,28,472,51,43] [2207,1874,632,850,572,871,592,892,611,612,631,390],
  .add 2290 [216,12,7,20,30,28,472,14,51,22,43] [2289,830,810,790,770,1950,1626,1317,592,481,572,492,552,512,532],
  .add 2291 [37,85,39,218,7,20,28,43,27] [390,92,633,513,613,534,594,554,574],
  .add 2292 [413,566,218,7,48,20,30,25,28,54,43,27] [2207,850,634,1309,1362,434,1956,2267,2262,871,952,1293,932,912,1493,1874,892,481,572,492,592,2291,612,1705,633,1970],
  .add 2293 [7,48,33,30,28,14,43,27] [2272,2271,2288,2267,2262,2266,1956,1309,434,1361,1293,952,1957,932,912,2290,652,673,694,1949,1336,994,2292,830,810,790,770,1950,1317,1640,481,594,492,574,512,554,532,534,552,513,572,92,1705,592,612],
  .add 2294 [6,20,338,30,54,51,22,46] [2206,2207,730,1956,751,1994,2004,2046,810,830,850,1492,871,910,1450,930,994,950,991,970],
  .add 2295 [33,30,28,14,43,27] [2272,2271,2267,2266,1956,1361,952,932,912,1927,852,832,812,792,772,2294,2293,1324],
  .add 2296 [20,48,30,28,14,43,27] [1381,2295,2288,2271,2267,2262,2266,550,1309,1956,2225,570,952,591,932,912,1927,852,832,812,792,772,2294,1293,434,1948,1969,675,994,654,2292,830,810,790,770,1950,1317,1640,481,593,492,572,512,552,532],
  .add 2297 [413,198,7,566,32,30,28,54,43,27] [2207,850,613,1956,2267,2262,2266,593,952,1293,572,932,552,912,1493,533,1875,481,531,492,550,513,570,92,591,612],
  .add 2298 [7,48,30,28,14,43,27] [2295,2271,2288,2296,2262,1309,434,1308,1357,272,1293,994,1949,694,673,1628,652,2297,830,810,790,770,1950,1317,1626,481,591,492,570,512,550,531],
  .add 2299 [48,30,28,14,43,27] [2206,2298,2271,2296,2267,2266,730,1494,1956,1308,1357,830,952,994,850,932,1492,912,910,1927,930,852,950,832,970,812,991,792,2004,772,751],
  .add 2300 [30,28,14,43,27] [2205,2206,2207,2299,2271,2266,1324,1956,2225,730,952,750,932,770,912,790,810,830,1196,850,1492,871,910,1450,930,994,950,991,970],
  .add 2301 [20,124,48,31,25,43,27] [534,1377,1351,2267,2262,1949,1380,513,168,532,492,2032,481,592,462,1878,694,673],
  .add 2302 [48,28,14,43,27] [2206,2207,1383,2300,2271,2288,2267,324,2262,2266,1377,1956,1309,297,730,236,1949,952,695,932,675,912,654,634,614,594,574,554,2301,1295,260,751,1488,772,812,792],
  .add 2303 [28,14,43,27] [2206,2207,2300,2302,2271,2288,2267,324,2262,2266,1377,1351,348,1373,1300,1956,1309,730,236,168,1949,481,952,695,492,932,676,513,912,656,533,635,1732,614,594,574,554,534,1295,1082,751,812,772,792],
  .add 2304 [25,44,33,85,7,20,48,29,43] [512,434,532,1965,109,296,552,1949,571,694,590,673,610,652,1464,631,573,1321,554,513,534],
  .add 2305 [33,7,20,48,29,43,27] [109,2262,2267,1949,1293,244,97,695,481,675,492,1462,512,2304,594,532,553,575,573,555,592,1464,534,652,513,673,92,1481,612],
  .add 2306 [25,32,85,7,20,48,29,43] [1309,434,512,109,1965,532,1949,593,552,694,573,571,673,554,591,652,534,611,631,513,1321],
  .add 2307 [20,48,30,14,43,27] [2303,2262,2266,2267,2271,2225,1956,952,932,912,1927,852,832,812,792,772,2294,2305,109,1293,97,1949,481,695,492,675,512,2306,532,553,573,593,613,1481,1110,673,1639,653,595,634,615],
  .add 2308 [25,65,7,32,21,48,30,29,472,14,22,43] [2207,1309,434,109,214,1949,1567,694,552,673,571,652,1628,591,1626,612,611,1950,631,770,390,790,892,810,871,830,850],
  .add 2309 [7,48,30,14,43,27] [2307,2272,2303,2266,2267,2271,1357,272,1319,1358,97,1956,1949,481,952,695,492,932,675,512,912,654,1462,531,2308,593,551,573,571,553,591,1567,92,1321,612,633],
  .add 2310 [48,30,14,43,27] [2206,2307,2309,2266,2267,2271,1308,1357,730,1494,1956,994,830,952,850,932,1492,912,910,1927,930,852,950,832,970,812,991,792,2004,772,751],
  .add 2311 [30,14,43,27] [2206,2207,2310,2303,2262,2266,2271,1324,239,2225,1956,730,952,750,932,770,912,790,892,810,871,830,850],
  .add 2312 [48,14,43,27] [2206,2303,2311,2262,2266,2267,2271,1377,1351,295,313,335,236,93,1956,1949,1380,481,730,952,695,531,1567,750,932,675,2033,2032,770,912,593,790,613,1462,810,1481,1110,1358,1968,403,830,673,2136,2141,653,832,910,634,812,930,615,792,950,595,772,970,1639,751,492,2004,425,991,994],
  .add 2313 [14,43,27] [2205,2206,2303,2311,2312,2262,2266,2271,236,1324,1449,239,1956,730,994,952,750,932,770,912,790,810,830,1196,2141,991,910,970,930,950],
  .add 2314 [25,179,48,527,52,15,51,19] [1309,1969,1948,1348,1365,994,675,612,991,654,970,633,1356],
  .add 2315 [121,48,527,52,15,51,19] [550,1948,1348,1332,1366,570,675,591,2314,2117,551,1661],
  .add 2316 [120,15,19] [531,1381,1380,190],
  .add 2317 [470,38,6,51,22] [2206,2207,2249,890,2141,730,808,869,830,828,848,810,790,771,751,1295,2046],
  .add 2318 [43,27] [2313,1297,2262,2266,2267,191,195,2316,1332,1348,1301,103,2317,550,1948,910,930,950,2315,246,1349,1972,1661,614,551,593,1373,2178,1865,1949,1336,994,991,970,1330,305,1151],
  .add 2319 [22,46,30,28,51,121,48,14,27] [2207,1954,550,2313,2045,913,1950,1927,1738,770,852,790,832,810,812,830,792,850,772,1492,871,911,892,932,1372,952,1948,1956,675,1334,1368,1298,2270,2178],
  .add 2320 [23,28,51,121,48,27] [2224,1557,675],
  .add 2321 [30,28,51,121,48,14,27] [2206,2320,2313,2319,1953,2045,450,2180,730,854,751,834,772,814,792,793,812,322,832,1956,852,952,1927,933,913],
  .add 2322 [46,491,453,22,159,51,48,14,27] [1954,932,2313,913,952,2045,1927,892,1956,1950,1372,1651,1334,2238,633,1368,1298,591,612],
  .add 2323 [435,47,31,42] [2207,1927,873,1953,913,894,933,349,952,1956],
  .add 2324 [28,51,121,48,14,27] [2206,2207,2320,2321,324,550,2313,730,570,2045,751,772,792,812,832,851,1492,871,911,2322,2323,1362,853,551,834,572,814,793,1322,1370,1326,593,1949,614,1728,2146],
  .add 2325 [22,30,46,51,20,48,14,27] [2206,2207,1954,1381,2313,913,2324,2045,1927,1950,852,770,1738,832,790,2129,812,810,481,792,830,772,850,751,1492,871,730,911,1293,2322,492,571,512,552,532],
  .add 2326 [23,29,51,121,48,27] [2224,1375,1361,1311,276,675,551,571,591,612,633,1110,1962,1963,1380],
  .add 2327 [46,51,20,48,14,27] [2206,1954,1381,2313,913,2324,2045,1927,2326,2325,324,295,730,551,751,571,772,792,812,832,851,2107,1492,2322,911],
  .add 2328 [51,20,48,14,27] [2206,2327,1381,2313,1856,450,2324,1953,730,2326,1355,2180,751,772,793,814,834,853,854,2323],
  .add 2329 [30,46,50,14,42] [2206,2207,1955,2045,932,1950,911,770,1492,790,850,809,830,828,811,810,848,792,1499,869,772,909,890,751,930,730,951,108,1956],
  .add 2330 [22,46,50,14,27] [2206,1954,1955,2313,913,932,2045,2329,1927,911,1950,891,770,2107,790,832,810,812,830,792,791,849,772,1499,751,909,730,930,360,951,971,1956,991,248,994],
  .add 2331 [46,50,14,27] [2206,1954,2330,1955,2313,913,2021,932,2329,1927,1950,911,236,770,891,791,2107,811,832,830,813,849,2141,793,1499,772,909,751,930,730,951,108,1956],
  .add 2332 [22,30,47,50,357,27] [2266,1955,790,933,810,913,830,1927,850,852,1492,832,911,812,931,791,951,322,1956],
  .add 2333 [19,566,7,527,47,27] [322,253,970,991],
  .add 2334 [7,30,47,50,357,27] [2207,2332,2266,1955,790,105,933,809,994,913,828,848,1499,909,929,949,2333,791,811,830,850,1558,871,911,892,931,108,951,1956],
  .add 2335 [30,20,48,14,27] [2206,1381,2328,2065,2313,2329,1955,1950,1362,933,770,551,913,790,2332,2334,1927,809,1563,730,852,828,751,832,848,772,813,1499,793,909,1355,322,1322,1370,572,1956,2117,2067,951],
  .add 2336 [470,22,141,47,434,48,357,27] [891,1362,790,2107,810,832,830,812,2141,791,1372,1355,1322,1370,1948,572,675,593,2117,614],
  .add 2337 [22,31,141,47,50,48,357,27] [2266,1955,2323,2336,911,931,951,1956,1670,322,851,791,832,812],
  .add 2338 [20,48,14,27] [2206,1381,2328,2065,2335,2313,1955,2331,1950,933,1362,770,913,551,2337,283,236,279,730,2136,751,832,772,813,793],
  .add 2339 [433,22,46,51,48,14,27] [2207,1492,871,2338,2313,911,2322,932,571,952,1956,2177,305,551],
  .add 2340 [22,46,51,48,14,27] [2206,2339,2313,851,2045,832,1950,812,770,792,790,772,810,751,830,730,850,324],
  .add 2341 [121,23,51,48,14,27] [2324,2326],
  .add 2342 [46,51,48,14,27] [2340,2225,2338,2021,2341,1950,531,2177,770,1380,213,1975,791,932,811,911,830,1492,2141,849,850,318,1499,354,994,909,991,930,970,950],
  .add 2343 [51,48,14,27] [2206,2342,2338,2313,1856,450,1743,1953,1950,730,2324,2341,2180,751,1355,772,1076,793,2323,814,854,834],
  .add 2344 [19,36,413,31,47,50,21,48,27] [322,1326,1355,1322,2266,1362,1956,1949,1382,951,570,931,591,911,612,2141,1628,1372,673,694],
  .add 2345 [22,48,14,27] [2206,2338,2343,2313,1955,2331,2045,933,1362,1950,913,770,1927,790,2332,810,2337,830,551,1788,531,512,1380,217,2344,1076,1487,730,994,991,1347,131,492,481],
  .add 2346 [30,48,14,27] [2206,2207,2343,2345,2313,1955,2331,2021,933,1950,913,770,1927,2334,852,730,832,751,813,772,792,793,811,322,830,1956,1558,951,911,931],
  .add 2347 [48,14,27] [2206,2343,2345,2346,2313,1955,2331,2021,236,279,283,933,730,913,751,2136,772,832,793,813],
  .add 2348 [415,14,27] [2205,2207,851,2313,2347,1492,871,2045,1379,911,1954,2331,932,913,952,892,1191,971,318,991,994],
  .add 2349 [14,27] [2205,2206,2207,2313,2347,2348,2045,1324,1379,832,730,1954,2331,813,751,913,772,1191,792,793,811,812,830,236,850,1492,871,911,892,932,318,952,994,971,991],
  .add 2350 [19,48,527,51,27] [2349,2316,1301,2315],
  .add 2351 [18,22,472,51,27] [2206,2207,2318,2349,2045,195,1950,2136,1738,832,324,812,730,791,751,771],
  .add 2352 [22,46,51,27] [2206,2207,2249,808,1954,2318,2349,828,913,2045,195,847,2351,867,888,909,930,950,2350,1324,1349,730,2317,751,911,771,932,790,952,1407,971,994,991],
  .add 2353 [48,46,51,27] [2352,2349,2224,1375,1361,1311,1366,1301,675,2320,2126,531,1309,1380,1382,1962,570,633,591,612],
  .add 2354 [46,51,27] [2206,2352,2353,2318,2349,2021,204,1324,1366,1301,195,191,730,751,771,791,811,830,2141,911,932,952,971,1956,991,2177,994,1557,1336,674,1949,694],
  .add 2355 [51,27] [2354,2349,1362,1379,1743,1332,1366,1348,1301,551,1948,1202,675,2146],
  .add 2356 [30,22,46,27] [2207,2249,808,2318,2349,2355,828,2045,1955,848,1950,932,1499,869,769,911,909,1492,890,930,850,951,830,971,1956,810,473,789,994,205,991],
  .add 2357 [25,20,177,236,19,31,27] [1309,237,610,652,632,631,612,1350,592,1380,2032,532],
  .add 2358 [37,104,24,28,12,7,236,27] [92,2349,1380,513,1858,492,613,481,632,1305,652]
]

private def lrat_Z32_B_c17 : List LRATStep := [
  .add 2359 [20,28,7,236,19,31,27] [1381,1293,653,550,634,570,615,590,596,2357,576,551,555,572,534,592,2358,612,614,632,593,652,244],
  .add 2360 [28,7,236,19,31,27] [2359,1293,2349,117,192,190,1628,481,613,492,593,513,2032,533],
  .add 2361 [7,19,22,48,46,27] [2207,2249,1293,808,2356,2318,2349,2355,828,1326,1301,98,2316,847,1949,1956,867,694,951,887,673,930,907,653,2360,909,928,634,295,2033,313,888,2072,615,119,994,595,481,492,512,1639,1963,242],
  .add 2362 [413,31,46,27] [849,2318,2349,2355,1499,1955,909,932,930,911,951,2141,1956,352],
  .add 2363 [22,48,46,27] [2206,2356,2318,2362,2045,830,1950,810,769,790,789,771,2361,751,730],
  .add 2364 [23,46,27] [2206,2207,2021,2225,2349,2355,1950,191,1955,769,789,932,809,911,828,2220,1509,830,909,811,930,791,951,771,1956,751,1590,730],
  .add 2365 [46,27] [2206,2364,2318,2356,2363,2045,2362,1324,830,730,810,751,790,771],
  .add 2366 [19,27] [2349,2365,1301,2316,1362,1379,1355,1370,1322,1948,551,675,2117,572,614,593],
  .add 2367 [20,28,40,59,39,27] [1335,1372,2349,1948,1365,675,1653,655,633,635,1957,1962,615,2239,595,574],
  .add 2368 [28,40,59,39,27] [2367,1335,1344,1372,2349,2365,117,192,1948,1365,481,675,492,655,512,635,2183,614,2273,317,1949],
  .add 2369 [44,20,29,55,12,27] [1334,2349,2365,1301,1362,1379,1965,1511,594,1339,217,575,481,555,492,534,513],
  .add 2370 [20,29,55,59,12,7,27] [1381,2369,1334,339,1324,1338,441,443,551,481,571,492,591,512,1963],
  .add 2371 [30,22,27] [2206,2207,2318,2349,2355,2365,2366,2045,1301,1955,1362,1379,2332,1950,1948,933,771,769,675,913,751,789,655,730,810,830,850,1788,1492,871,1721,911,892,994,931,1344,991,951,1956,1334,2368,635,2370,615,117,192,1358,595,481,654,1624,492,1625],
  .add 2372 [33,199,7,28,59,27] [441,632,1324,1338,2349,2365,652,1705,1957,1365,673,1380,634,2183,694,614,1949,317],
  .add 2373 [20,7,28,22,27] [1381,1324,2371,2318,2349,2355,2365,2366,358,98,2045,1301,1362,994,1956,1950,1948,551,951,769,675,572,931,789,655,911,810,636,830,617,1788,2141,991,1344,1653,2372,597,593,1656,673,694,1949,476,614,2117],
  .add 2374 [7,28,22,27] [1324,2373,2371,2318,2349,2355,2365,2366,117,192,1295,358,98,1301,1362,481,1950,994,1956,1948,1382,769,951,675,570,789,931,591,810,911,830,1788,2141,991,1344,2368,492,1374,654,2254,634,513,615,2256],
  .add 2375 [357,22,27] [2371,2318,2349,2355,2365,2366,1955,1362,1379,2337,791,933,551,812,913,531,1381,832,512,117,2136,481,1344,492],
  .add 2376 [37,20,22,27] [2206,2371,2375,2318,2349,2355,2365,2366,358,771,2045,1301,1362,1379,317,994,751,1950,1949,730,769,694,2374,789,673,313,1339,810,653,481,830,634,1788,615,991,595,1347,1639,492],
  .add 2377 [20,22,27] [2206,1381,2376,2371,2375,2318,2349,2355,2365,2366,358,771,2045,1301,1362,1379,994,751,1950,1948,730,769,675,2374,789,655,313,2033,810,636,830,616,1788,595,991,1639,1347,492,481,135,2254,1965,1380,593,532,2032],
  .add 2378 [22,27] [2206,2371,2375,2377,2318,2349,2355,2365,2366,358,771,117,192,1295,1301,1362,1379,994,751,481,1950,1948,730,769,675,2374,98,789,1319,1358,1956,810,492,654,1965,951,830,594,931,1788,1624,911,991,1625,2141],
  .add 2379 [39,7,28,27] [2318,2349,2355,2365,2366,2378,2045,408,108,1950,994,769,789,809,828,1509,909,929,949,970,991,2368,1323],
  .add 2380 [7,33,451,179,28,27] [2379,2318,2349,2355,2365,2378,890,1301,1362,294,911,994,931,951,971,991,441,2372,2254,613,1380,2183],
  .add 2381 [413,30,28,27] [2207,850,2318,2355,2365,2378,871,1721,1955,1788,994,933,991,913,1323,892,2368],
  .add 2382 [30,28,20,27] [2206,2207,2381,1381,2318,2349,2355,2365,2366,2378,830,2045,1301,1362,1379,2224,1563,811,1950,551,655,791,769,572,771,789,592,751,809,730,828,2379,848,869,2380,890,593,911,613,931,951,1956,1334,635,633,615,1962,595,2239,574],
  .add 2383 [198,179,28,27] [613,612,2349,2365,217,1362,1380,1858],
  .add 2384 [28,20,27] [2206,1381,2382,2318,2349,2355,2365,2366,2378,358,91,2045,1301,1362,1379,2224,1563,994,730,551,655,751,572,771,592,791,2383,811,830,1788,991,1323,635,633,615,1957,1962,595,2239,574],
  .add 2385 [39,7,33,20,27] [1344,1372,315,1324,2379,2305,2349,2355,2365,2378,1513,2369,1965,1362,408,809,1956,594,994,828,951,575,1509,931,555,909,911,534,929,2220,949,1517,970,481,991,492,1323,513,1511,217],
  .add 2386 [7,33,451,20,27] [2385,2384,2318,2355,2365,2378,890,105,911,994,931,951,971,1956,991,2370,1347],
  .add 2387 [33,30,20,27] [2206,2207,2384,2318,2355,2365,2366,2378,1513,2045,1955,809,933,828,913,848,869,2386,730,751,771,791,811,830,850,1558,871,911,892,931,1344,315,951,2369,1956],
  .add 2388 [39,7,179,32,29,27] [1344,1372,1324,2318,2349,2355,2365,2378,1362,408,1513,108,994,809,1956,828,951,1509,931,909,911,929,2220,949,1517,970,481,991,492,1323,512,1963],
  .add 2389 [7,30,20,27] [2207,2387,1381,2384,2318,2355,2365,2378,1362,105,1513,551,994,809,571,828,591,848,2388,869,890,911,931,951,971,1956,991,2370,1347],
  .add 2390 [30,20,27] [2206,2207,2387,2389,1381,2384,2318,2349,2355,2365,2366,2378,730,2045,1301,1955,1362,1379,751,933,551,771,913,571,791,591,811,830,850,1788,1558,871,1721,911,892,994,931,1344,991,951,1323,1956,1963,2369,512,443,492,481],
  .add 2391 [20,27] [2206,1381,2384,2390,2318,2349,2355,2365,2366,2378,358,313,295,2033,2045,1301,1379,283,994,730,751,771,791,811,830,1788,991,1323,1963,1380,219,2254],
  .add 2392 [28,27] [2349,2365,2378,2391,1301,1362,1379,1563,192,1382,570,591,2383,1628,673,694,1949,317,2117,614,1858,1380,2254,1352],
  .add 2393 [15,27] [1301,2365,2378,2391,2392,1362,1379,1563,117,192,1319,1358,481,492,1462,512,593,531,2216,551,1567,571,2254,591],
  .add 2394 [27] [2349,2393],
  .add 2395 [410] [2250,2394,827],
  .add 2396 [11] [2394,1994],
  .add 2397 [336] [2396,1950],
  .add 2398 [354] [2397,769],
  .add 2399 [30,357,33,22,46] [2394,790,810,1954,831,914,852,2180,1927,854,912,833,932,812,952,791,1956,1368],
  .add 2400 [43,7,31,51,20,33,48,22,28,474] [2207,2394,2397,103,93,1377,1351,770,791,1949,812,695,833,675,853,873,894,1328,363,1306,481,654,492,634,513,615,534,596,554,576,574,555,594,297,614],
  .add 2401 [42,357,33,22,46] [2394,790,1954,810,913,831,1927,851,853,1492,833,911,812,932,791,952,1368,1956],
  .add 2402 [51,20,33,48,22,28,46] [2206,2394,2396,2397,1332,1954,770,914,2399,2401,2180,2400,855,730,835,751,814,772,792,793,812,1368,833,1956,853,952,1927,932,912],
  .add 2403 [30,50,33,22,46] [2249,2394,2398,1955,808,829,932,850,912,1492,1927,910,852,930,831,951,810,1956,789,1368],
  .add 2404 [14,43,31,50,22,46] [2394,2397,770,1955,932,912,1927,853,833,812,791,240,2247],
  .add 2405 [7,15,43,31,50,46] [2394,2398,93,98,789,1956,2076,951,910,930],
  .add 2406 [43,31,50,22,46] [2206,2249,2394,2396,2404,1955,808,2405,932,829,730,912,849,751,1927,771,853,833,812,791,240,2248],
  .add 2407 [50,33,22,46] [2249,2394,2397,1955,2403,808,932,2406,829,2401,911,849,770,2141,1499,352,909,1956,930,951],
  .add 2408 [54,21,33,22,46] [2206,2207,2396,2397,1956,2407,952,1332,932,770,912,2399,2401,1082,812,792,791,772,93,751,730],
  .add 2409 [33,48,22,28,46] [2206,2207,2394,2396,2397,2407,1954,1332,2402,914,770,2408,2180,1368,1123,855,791,994,835,812,814,1082,793,912,772,932,751,952,730,971,99,991],
  .add 2410 [14,30,51,20,48,22,28,46] [2206,2207,2394,2396,2397,770,1381,2409,1954,790,550,914,810,570,2180,831,591,854,852,833,1927,873,812,912,913,894,1959,792,791,932,994,772,952,751,971,1956,730,991,1298,1356,1338,612,1651,633],
  .add 2411 [43,15,30,51,22,46] [2206,2207,2394,2396,103,1954,730,914,751,2180,771,854,790,833,810,812,831,791,852,1435,1927,873,994,912,894,932,205,952,991,971],
  .add 2412 [30,51,20,48,22,28,46] [2207,2249,2394,2398,2410,808,1954,2411,829,913,850,1927,1492,871,852,911,892,831,932,810,952,789,971,1956,205,473,991,994],
  .add 2413 [43,31,20,32,48,28] [1377,1351,1949,1380,695,532,675,1732,634,2287,654,1309],
  .add 2414 [357,42,31,121,48,22,28,46] [2394,790,2401,550,1954,810,913,831,1927,851,853,1492,833,911,812,932,791,952,1955,1956,1548,1298,1356,675,2178,655,2070],
  .add 2415 [51,20,48,22,28,46] [2206,2249,2394,2396,2397,2398,2412,1381,2409,808,2413,829,2414,849,771,770,1499,751,1348,909,730,930,98,950,1956,952,932,911,2141,2076,2093,1306,789,2315,462,1108,481,1309,492,654,512,634,532,1661,552],
  .add 2416 [30,50,22,46] [2207,2249,2394,2395,2397,2398,848,1955,808,1499,869,932,829,908,912,850,928,1927,1492,871,949,852,911,892,831,810,790,789,770,2245,411,994],
  .add 2417 [20,48,22,28,46] [2249,2394,2397,1381,2415,2409,808,1955,2416,829,932,2413,849,2414,911,1499,770,2141,909,352,930,1956,951],
  .add 2418 [43,30,51,48,22,28,46] [2206,2207,2394,2396,2397,2411,2409,2417,1954,770,1308,914,790,994,2180,810,854,831,833,852,812,1927,873,792,912,894,772,932,1328,1306,751,952,1975,481,492,730,971,1956,513,272,991,305,533,1949,1992,2273,593],
  .add 2419 [30,51,48,22,28,46] [2207,2249,2394,2397,2398,2418,808,1954,913,829,1927,850,852,1492,871,831,911,892,810,932,790,789,952,770,971,1956,205,473,991,994],
  .add 2420 [54,433,84,566,51,46] [2207,1956,871,952,932,912,1493,892,481,1306,492],
  .add 2421 [24,121,276,21,32,48,28] [551,2273,572,593],
  .add 2422 [43,40,31,21,32,48,28] [1377,1351,1949,1380,695,531,675,550,2421,570,1309,297,591,654,612,633],
  .add 2423 [357,51,48,22,28,46] [2394,790,2419,2409,2417,810,260,831,2422,851,2414,1492,531,911,1380,932,1975],
  .add 2424 [51,48,22,28,46] [2206,2249,2394,2396,2397,2398,2419,2423,2409,2417,808,260,771,770,2422,751,1348,730,98,1956,952,932,911,2076,2093,789,655,2316,635,550,2178,614,593],
  .add 2425 [50,22,46] [2249,2394,2397,1955,2416,808,1954,2406,932,829,913,911,849,1927,891,2141,1499,2107,909,831,930,810,951,790,1956,770,352],
  .add 2426 [43,30,49,22,46] [2207,2394,2397,2425,1954,2411,914,770,2180,790,854,810,833,831,812,852,791,1927,873,1435,912,894,994,932,1335,952,991,971],
  .add 2427 [30,49,22,46] [2205,2207,2249,2394,2396,2397,2426,808,1954,913,829,1927,1191,850,852,1492,871,831,911,892,810,932,790,952,770,971,1956,991,473,994],
  .add 2428 [376,14,43,31] [2206,2396,2397,792,770,772,791,751,93,730],
  .add 2429 [435,20,43,22,28,46] [2207,1927,873,2417,2425,1954,912,2427,348,914,932,1377,1351,894,952,1949,1306,1328,1956,481,453,492,694,513,674,534,655,554,636,574,616,594,595,614,363,1972],
  .add 2430 [20,43,22,28,46] [2206,2394,2396,2417,2429,2425,2427,348,853,1377,1351,833,1949,1380,812,532,2428,552,1332,103,1661,730,634,751,2091,771,1865,791],
  .add 2431 [435,566,49,46] [2207,1927,873,1954,912,914,932,894,952,1335,971,991],
  .add 2432 [43,22,28,46] [2206,2394,2396,2425,2430,2424,1308,2427,994,1377,1351,348,260,2431,1949,1380,853,531,833,550,812,570,2428,1332,103,591,730,612,751,633,771,791,246,1865,654],
  .add 2433 [357,121,22,28,46] [2394,790,550,2425,2432,1954,810,2424,913,2401,831,2427,1927,851,853,1492,833,911,812,932,791,952,1326,1956,1949,1298,453,1356,694,674,655,2178,2070],
  .add 2434 [121,22,28,46] [2206,2249,2394,2396,2397,2398,550,2433,808,2425,2432,570,771,770,2424,751,1332,1348,2427,730,591,612,98,1956,952,932,911,2093,2076,789,203,246,1972,654,1202,633,551,1373],
  .add 2435 [22,28,46] [2394,2397,2398,2432,2434,1954,913,531,1381,1927,1380,1975,932,911,891,2107,831,810,790,789,770,2316],
  .add 2436 [48,51,43,28,46] [2207,2394,2397,1947,2435,1361,1311,285,1376,1357,1375,770,656,1381,790,635,1557,809,614,675,829,593,1548,572,1956,1874,952,912,932],
  .add 2437 [472,30,49,51,43,23,28] [2207,2394,2397,1927,1361,1311,285,1376,1357,852,770,831,790,811,809,791,829,286,1874,1972,572,614,593],
  .add 2438 [55,142,32,40,51,20,43,28] [1548,1330,2239]
]

private def lrat_Z32_B_c18 : List LRATStep := [
  .add 2439 [51,43,28,46] [2207,2394,2397,2436,2435,1361,285,1376,1357,1375,770,1946,790,1409,809,574,829,2438,1956,952,932,912,2437,1875,2210,532],
  .add 2440 [14,30,50,23,46] [2206,2207,2394,2396,2397,770,1955,790,932,809,912,829,1927,850,852,871,831,1973,811,730,792,751,772],
  .add 2441 [357,15,30,50,43,46] [2207,2394,2395,790,1297,848,1955,2425,1954,809,2076,869,932,914,829,910,912,2180,929,930,854,949,951,2214,1956,2208,1140],
  .add 2442 [30,48,43,28,46] [2206,2207,2394,2395,2396,2398,848,2439,2435,1499,2440,1376,1357,908,2441,1381,928,771,550,949,751,730,1973,294,871,994,850,829,809,789,1564,2156,2248,675,2217,1368,1298,2178],
  .add 2443 [48,43,28,46] [2442,2435,1377,1351,1376,1357,1949,1380,2413,532,280,552,694,572,673,592,652,1878,632,553,613,574,594],
  .add 2444 [30,58,50,43,23,46] [2206,2207,2395,2396,848,2440,1499,2441,908,771,928,751,949,730,294,994,991,971,970,951,1590,930,910],
  .add 2445 [43,28,46] [2205,2396,2439,2435,2443,1955,1376,1357,932,912,1191,2444,1377,1351,348,1949,1380,695,532,676,2210,1329,1373,1238,1235,1426,595,614,280,1972],
  .add 2446 [120,30,42,46] [2394,2398,531,1381,1380,1975,1491,932,829,911,850,1492],
  .add 2447 [357,30,51,28,46] [2394,790,2435,2445,1954,809,2446,913,829,1557,1927,850,852,1492,831,911,811,932,791,952,1905,1956,1949,2176,1336,994],
  .add 2448 [30,51,28,46] [2206,2207,2395,2396,2397,848,2447,2435,2445,1499,771,770,2446,909,751,204,1557,930,730,950,294,994,991,2092,970,952,1590,932,911],
  .add 2449 [259,527,58,51] [695,1548,1949,970,1336,991,994],
  .add 2450 [357,48,51,28,46] [2394,790,2435,2445,2448,809,354,829,849,1499,909,930,950,2449,675,1557,531,1381,2177,1380,970,1975,213,991,791,994,1398],
  .add 2451 [356,31,23] [2206,2396,2397,771,770,751,91,730],
  .add 2452 [54,239,527,357,58,51,42,23] [2394,1956,970,952,991,994,1336,1398,1949,791,1905],
  .add 2453 [239,527,49,31,51,42,23] [2394,674,2451,354,2452,453,694,1949,1336,1326,994,791,991,811,971,831,952,851,1670],
  .add 2454 [51,28,46] [2394,2435,2445,2448,2451,354,790,2450,809,829,849,1499,909,930,950,2453,1557,531,1381,2177,1380,970,1975,213,991,791,994,1398],
  .add 2455 [30,28,46] [2207,2394,2395,2398,848,2435,2445,2454,1499,869,1955,2329,909,932,930,911,951,890,2076,971,199,789,994,205,991],
  .add 2456 [28,46] [2206,2207,2394,2396,2435,2445,2454,2455,1954,1955,2451,913,932,790,1927,911,809,891,2076,829,2107,849,831,1499,811,909,792,930,772,951,751,1956,730,1392],
  .add 2457 [30,43,22,46] [2206,2207,2394,2396,2397,2425,2435,2427,1954,2411,914,770,2180,790,2399,854,810,833,831,812,1475,852,792,791,994,1927,873,772,912,894,751,932,1328,1306,730,952,481,971,1956,492,991,1356,1330,512,339,1338,1963,1567,592,1992],
  .add 2458 [59,20,7,39,31,43,51] [1338,1377,1879,1949],
  .add 2459 [33,63,161,48,39,276,43,51,29] [363,365,1470,1965,1464],
  .add 2460 [20,7,547,39,31,43,51,29] [2458,455,991,1328,1306,1377,1351,994,481,1949,1380,492,695,513,675,534,554,573,592,2459,593,1462,403,1968],
  .add 2461 [43,22,46] [2206,2207,2394,2396,2457,2425,2435,1954,1377,1351,335,1297,914,1949,481,2428,2180,1567,812,855,833,835,853,814,1927,873,912,894,932,952,971,1956,240,793,772,751,730,2460,260,1308,1358,305,1284,994,553,991,573,99,593],
  .add 2462 [123,142,238,40,36,32] [552,553,571,1309,591,654,612,633],
  .add 2463 [22,46] [2394,2397,2425,2435,2461,1954,1366,913,770,1927,790,2401,853,810,833,831,812,2129,851,2136,852,791,481,1492,1306,1326,239,911,492,1949,932,512,695,952,675,1956,655,1356,1298,2070,573,2462,532,1567,1975],
  .add 2464 [85,142,48,20,32,40,36,29] [512,554,532,534,2462,513,675,1367,695,1949],
  .add 2465 [48,30,43,51,46] [2394,2397,1947,1954,2456,2463,914,1297,1376,1357,1361,1311,1375,2180,770,656,854,790,635,833,809,614,1475,829,593,994,850,573,2464,2420,1548,1330,675,1380,2462,532],
  .add 2466 [30,43,51,46] [2206,2394,2396,2465,2456,1449,455,1297,994,730,2431,751,852,772,831,792,811],
  .add 2467 [43,51,46] [2466,2456,2463,335,1351,1377,1376,1357,1361,1311,1375,481,1567,1949,1430,552,695,571,675,591,654,612,633],
  .add 2468 [30,51,46] [2206,2207,2394,2396,2397,2467,1954,2456,2463,913,1366,1927,770,852,790,831,809,811,829,792,850,772,1492,871,751,911,892,730,932,108,952,1956],
  .add 2469 [20,17,142,48,65,32,40,36,29] [1381,1367,2464,1484,1949,492,569,1325,589,694,1962,610,673,633,631,652,612,1309,591,551,571],
  .add 2470 [48,51,46] [2394,2467,2468,2456,2463,335,354,2451,1361,1311,1375,481,790,809,829,849,1499,909,930,950,2449,675,655,635,614,593,573,2462,1567,2469,1975,225,213,970,791,991,1398,994],
  .add 2471 [51,46] [2206,2394,2396,2467,2470,1954,2456,913,455,1366,1927,730,853,751,833,772,813,792,793,811,239,831,2136],
  .add 2472 [43,46] [2206,2394,2396,2456,2463,2471,1297,1955,2440,2428,932,811,912,831,1927,851,2107,853,1492,1973,833,910,730,813,930,751,951,772,1956,793,240],
  .add 2473 [30,46] [2206,2207,2394,2395,2396,848,2463,2471,2472,1499,869,1955,2440,909,932,930,911,951,2076,890,1956,790,108,771,730,751],
  .add 2474 [46] [2206,2394,2396,1954,2463,2471,2472,2473,1955,913,2451,932,1927,790,911,809,891,2076,829,2107,849,2141,831,1499,811,909,792,930,772,951,751,1956,730,108],
  .add 2475 [356,43,51] [2206,2396,2397,771,770,103,751,730],
  .add 2476 [22,43,51] [2207,2394,2474,2475,404,427,1743,790,1956,810,952,831,933,2136,914,912,894,931,873,1838,853,852,833,1377,812,1949,791,2428,1865,1322,197,1730,994,1202,991,551,1365],
  .add 2477 [57,43,51] [2206,2207,2394,2396,2474,1336,1377,2475,2476,404,427,994,790,285,1956,809,952,829,933,850,914,871,894,892,873,912,852,931,831,1838,811,991,792,791,253,772,730,751],
  .add 2478 [43,51] [2207,2394,2474,2475,2476,2477,404,427,1743,1357,1361,1311,1375,1949,1956,1728,952,1730,1557,933,614,1355,914,593,791,894,573,811,873,2462,831,532,852,1380,1351],
  .add 2479 [435,51] [2207,2474,1927,873,2478,1953,913,894,933,952,1956,1545,406,994],
  .add 2480 [55,238,374,121] [2398,2474,655,789,1513,550,1322,1370,1356,2070,2178],
  .add 2481 [20,85,53,238,374] [2398,2474,512,789,1513,532,1322,1370,552,2091,572,634,593,614],
  .add 2482 [48,527,374,51] [2206,2396,2397,2398,2474,790,789,1513,1743,771,770,1322,1370,550,751,2315,730,1315,1293,2449,675,655,2480,970,991,994,254,481,492,2481,242,635,2178,614,593],
  .add 2483 [30,22,51] [2206,2249,2394,2396,2397,2398,2474,808,2478,2479,1743,829,852,850,831,1492,810,911,790,789,931,771,770,1322,1370,950,751,2482,730,436,203,1972,1293,614,1202,593,552,1181,533,481,492,512,513,532,190],
  .add 2484 [16,20,48,63,142,12,179,19,51] [1380,554,532,534,553,513,1969,492,254,481],
  .add 2485 [24,48,238,32,36,28,121] [551,2117,572,614,593],
  .add 2486 [48,63,12,19,28,31,51] [2474,1336,1322,1370,1743,1949,550,1728,570,655,2485,591,636,1309,612,2101,654,574,633,242,1350,2484],
  .add 2487 [14,28,22,51] [2206,2394,2396,2397,2474,770,2483,2478,2479,1743,790,853,550,810,833,570,831,812,851,792,791,1492,772,1322,1370,1326,911,751,591,1949,931,730,612,1728,950,1293,253,448,970,991,994,2486,436,445,1972,654,614,633,593,1373,572,551],
  .add 2488 [238,48,15,28,31,51] [2474,1332,1348,1743,2485,550,1309,570,654,591,634,612,1661,633,552,260,1350,532,1380],
  .add 2489 [48,28,22,51] [2249,2394,2398,2474,2487,808,2483,2478,2488,675,2093,1948,911,1315,931,2449,950],
  .add 2490 [28,22,51] [2206,2249,2394,2396,2398,2474,2487,2489,808,2483,2478,2479,1743,1332,1348,436,1349,445,1972,197,853,550,614,1661,994,833,593,551,991,812,1373,2178,2093,1728,911,1949,931,1326,950,791,970,771,98,751,730],
  .add 2491 [22,51] [2394,2397,2474,2490,2479,1366,1355,853,770,833,791,812],
  .add 2492 [259,51] [2207,2394,2398,2474,1948,2478,2491,1315,1564,2449,789,950,809,931,829,911,1558],
  .add 2493 [102,65,51] [2474,512,1380,492,179],
  .add 2494 [28,51] [2474,2491,2492,1743,1361,1311,1559,1557,481,675,1728,2493,436,445,1972,1949,614,593,572,552,533,532,267,180,513,492],
  .add 2495 [51] [2206,2394,2396,2397,2474,2479,2491,2494,853,1366,1355,833,770,813,791,793,811,772,831,751,852,730,283],
  .add 2496 [511] [2495,1955],
  .add 2497 [493] [2496,933],
  .add 2498 [475] [2497,914],
  .add 2499 [437] [2498,2180],
  .add 2500 [419] [2499,855],
  .add 2501 [399] [2394,2500,835],
  .add 2502 [30,43,14,19,22] [2206,2207,2394,2396,2397,2474,2498,2499,770,854,790,833,810,812,831,792,852,772,1927,873,751,912,894,730,931,411,253,1838,994,991],
  .add 2503 [43,14,22,19] [2394,2495,2502,240,2428,1956,812,951,833,931,853,912,1927],
  .add 2504 [14,19,22] [2394,2397,2495,2496,2497,770,2503,790,913,810,1927,831,852,2107,851,1670,891,1956,911,951,931],
  .add 2505 [238,527,43,15,19,48,28] [2474,1730,2316,1322,1370,614,550,2485,593,1365,572,2178,552,1350,1356,1380,970,532,991,242,994],
  .add 2506 [566,53,239,30,43,19,222,22,28] [2206,2249,2394,2396,2398,2474,2495,1315,2504,808,991,1865,829,2093,1838,1755,1949,910,931,1380,929,912,949,1927,970,852,1356,831,637,810,2101,790,574,771,751,730,434,272,553,532],
  .add 2507 [30,43,19,48,22,28] [2206,2207,2249,2394,2396,2495,2498,2504,1947,808,657,829,850,1492,871,910,929,949,2505,675,1948,2506,994,411,894,892,873,912,852,931,831,951,1049,1956,771,211,751,730],
  .add 2508 [43,19,48,22,28] [2206,2394,2396,2495,2507,2504,1326,93,1949,730,1865,751,2505,771,949,790,929,2076,910],
  .add 2509 [433,547,42,15,19] [2207,2474,2495,2497,871,913,1721,892,994,205,991],
  .add 2510 [19,48,22,28] [2249,2394,2474,2495,1322,1370,2504,2508,808,2316,829,1788,2509,850,1326,197,1949,994,1865,991,2485,1365],
  .add 2511 [14,18,22] [2206,2394,2396,2397,2474,2495,2499,2501,770,791,814,812,793,833,772,853,854,751,1927,730,912,448,931,1956,951],
  .add 2512 [30,43,18,22,28] [2206,2207,2394,2396,2398,2474,2495,2498,2499,854,789,2511,833,810,812,831,791,852,771,1927,873,751,912,894,730,931,1328,951,1838,481,1956,473,1330,994,991,2092,1365,1347,1730,492,615,513,2256],
  .add 2513 [59,276,103,43,15,48,28] [2474,1315,1365,694,2183,673,613,1004],
  .add 2514 [43,48,22,28] [2207,2394,2398,2474,2495,2510,789,2511,2512,810,2076,1351,1377,197,831,910,1380,1949,994,851,929,2513,871,949,991,1838,970,931,349,912,892],
  .add 2515 [48,22,28] [2394,2398,2495,2496,2497,2514,2510,913,789,2511,1927,810,2076,831,911,851,852,931,1670,951,1956],
  .add 2516 [16,57,104,65,25,258,32,49,28] [513,1373,492,1151,180],
  .add 2517 [19,22,28] [2474,1322,1370,2504,2316,2515,203,550,246,1948,1972,614,593,572,1181,552,551,481,533,1373,2178,1865,1949,2516,190,166,532,492,512],
  .add 2518 [43,22,28] [2207,2394,2398,2474,2495,2514,2517,789,2511,2512,810,2076,1349,197,831,910,994,851,929,991,871,949,1838,970,931,349,912,892]
]

private def lrat_Z32_B_c19 : List LRATStep := [
  .add 2519 [22,28] [2249,2394,2398,2474,2495,2497,808,2515,2517,2518,829,789,2511,913,1788,810,1349,1927,991,831,852,994,197],
  .add 2520 [43,238,527,19,28] [2474,1730,1322,1370,2519,614,249,1357,593,994,1381,2156,550,2178],
  .add 2521 [238,471,19,28] [2474,2495,655,910,1322,1370,2519,929,949,2520,911,931,951,1570,1956,2070,572,1566,1380,213,1381,550,2178],
  .add 2522 [43,239,19,28] [2474,1322,1370,2519,1564,1376,1357,1905,676,675,1949,656,286,1340,1314,636,1839,481,2101,614,574,593,2239,572,224,1566,492,512],
  .add 2523 [413,19,28] [2205,2207,2396,2474,2495,2497,2519,1564,1558,2521,2522,1905,675,913,1788,1949,1191,1326,991,850,994,1721],
  .add 2524 [48,19,28] [2394,2397,2474,1322,1370,2523,2519,829,1564,809,675,790,770,2316,550,2485,570,1309,591,654,612,634,633,614,1350,593,1380,572,1566],
  .add 2525 [19,28] [2206,2394,2396,2397,2474,1322,1370,2523,2524,2519,829,286,809,790,771,770,751,2316,246,730,1972,1293,614,593,572,1181,1566,481,512,492],
  .add 2526 [30,14,28] [2206,2207,2394,2396,2397,2495,2498,2499,854,770,2519,2525,833,791,813,811,793,831,772,852,751,1927,873,730,912,894,931,108,951,1956],
  .add 2527 [14,28] [2206,2207,2394,2396,2474,2498,2526,2519,2525,279,283,894,730,873,751,853,772,833,793,813],
  .add 2528 [59,218,121,28] [2474,2519,2527,1323,1365,633,551,613,572,2183,592,1380,612,198],
  .add 2529 [546,30,43,28] [2206,2207,2394,2396,2398,2474,2495,1838,2519,2525,2527,931,789,2076,912,809,910,1927,829,929,852,850,949,831,871,970,811,892,791,108,771,730,751],
  .add 2530 [63,30,43,23] [2206,2207,2394,2396,2474,2498,408,105,894,730,873,751,852,771,831,1049],
  .add 2531 [59,43,48,28] [2474,1315,2519,1948,1376,1357,675,1381,654,2528],
  .add 2532 [30,58,43,28] [2529,2519,991,2530,994],
  .add 2533 [43,48,28] [2394,2474,2531,2519,2525,2527,2532,279,2451,197,791,994,811,991,831,1838,2136,931,912],
  .add 2534 [30,42,28] [2206,2207,2394,2396,2398,2495,2497,913,2519,2525,2527,1927,789,2076,852,809,911,831,829,931,811,850,951,791,871,1956,771,892,751,108,730],
  .add 2535 [42,28] [2394,2474,2497,913,2534,2519,2525,279,2451,2136,791,831,811],
  .add 2536 [28] [2394,2474,2519,2525,2527,2535,2533,1349,2532,279,2451,197,791,994,811,991,831,1838,2136,931,912],
  .add 2537 [374] [2474,2536,1513],
  .add 2538 [19] [2474,2536,1355],
  .add 2539 [392] [2537,809],
  .add 2540 [412] [2394,2539,829],
  .add 2541 [22] [2394,2474,2495,2497,2536,2537,2538,810,2511,831,1297,2076,913,911,1927,2136,931,852,951,349,1956],
  .add 2542 [470] [2207,2474,2540,2541,1558],
  .add 2543 [30,14] [2206,2207,2394,2396,2397,2495,2498,2499,2538,2541,854,770,833,791,813,811,793,831,772,852,751,1927,873,730,912,894,931,108,951,1956],
  .add 2544 [14] [2206,2207,2394,2396,2474,2498,2538,2541,2543,279,283,894,730,873,751,853,772,833,793,813],
  .add 2545 [43] [2536,2544,1297],
  .add 2546 [473] [2497,2545,913],
  .add 2547 [490] [2542,2545,911],
  .add 2548 [435] [2546,1927],
  .add 2549 [508] [2547,931],
  .add 2550 [528] [2495,2549,951],
  .add 2551 [54] [2550,1956],
  .add 2552 [30] [2206,2207,2394,2396,2538,2540,2541,2546,2548,2551,850,852,871,831,892,811,108,791,730,771,751],
  .add 2553 [356] [2541,2552,2451],
  .add 2554 [433] [2496,2545,2551,2552,1670],
  .add 2555 [415] [2554,851],
  .add 2556 [376] [2538,2553,791],
  .add 2557 [395] [2394,2555,831],
  .add 2558 [] [2556,2557,811]
]

private def lrat_Z32_B : List LRATStep := lrat_Z32_B_c0 ++ lrat_Z32_B_c1 ++ lrat_Z32_B_c2 ++ lrat_Z32_B_c3 ++ lrat_Z32_B_c4 ++ lrat_Z32_B_c5 ++ lrat_Z32_B_c6 ++ lrat_Z32_B_c7 ++ lrat_Z32_B_c8 ++ lrat_Z32_B_c9 ++ lrat_Z32_B_c10 ++ lrat_Z32_B_c11 ++ lrat_Z32_B_c12 ++ lrat_Z32_B_c13 ++ lrat_Z32_B_c14 ++ lrat_Z32_B_c15 ++ lrat_Z32_B_c16 ++ lrat_Z32_B_c17 ++ lrat_Z32_B_c18 ++ lrat_Z32_B_c19


private theorem check_Z4xZ8_A :
    checkLRAT 242 (groupTwoCounterCNF Z4xZ8 ey48No0 9 oy48No1 6 z4x8SymClauses) lrat_Z4xZ8_A = true := by
  decide

private theorem check_Z4xZ8_B :
    checkLRAT 242 (groupTwoCounterCNF Z4xZ8 ey48No0 8 oy48No1 7 z4x8SymClauses) lrat_Z4xZ8_B = true := by
  decide

private theorem check_Z32_A :
    checkLRAT 284 (groupTwoCounterCNF Z32 e32Mod4No0 7 o32Mod4No1 5 z32SymA) lrat_Z32_A = true := by
  decide

private theorem check_Z32_B :
    checkLRAT 284 (groupTwoCounterCNF Z32 e32No02 5 o32All 7 z32SymB) lrat_Z32_B = true := by
  decide

/-! ## 6. Headline Order-32 and Order-64 Exact Theorems -/

/-- Kernel-checked LRAT upper bound `alpha4(Z_4 × Z_8) ≤ 16`. -/
theorem upper_Z4xZ8_16 : Z4xZ8.UpperBound 16 :=
  z4x8_upper_of_cases check_Z4xZ8_A check_Z4xZ8_B

/-- Exact two-sided kernel-checked equality `alpha4(Z_4 × Z_8) = 16`. -/
theorem exact_Z4xZ8 : Z4xZ8.ExactMax 16 :=
  ⟨lowerBound_of_mask Z4xZ8 0xecec44a9 (by decide) (by decide), upper_Z4xZ8_16⟩

/-- Exact two-sided kernel-checked equality `alpha4(Z_2 × Z_4 × Z_8) = 32`. -/
theorem exact_Z2xZ4xZ8 : Z2xZ4xZ8.ExactMax 32 :=
  exact_Z2xZ4xZ8_of_Z4xZ8 upper_Z4xZ8_16

/-- Kernel-checked LRAT upper bound `alpha4(Z_32) ≤ 13`. -/
theorem upper_Z32_13 : Z32.UpperBound 13 :=
  z32_upper_of_cases check_Z32_A check_Z32_B

/-- Exact two-sided kernel-checked equality `alpha4(Z_32) = 13`. -/
theorem exact_Z32 : Z32.ExactMax 13 :=
  ⟨lowerBound_of_mask Z32 0xdb80d901 (by decide) (by decide), upper_Z32_13⟩

/-- Exact two-sided kernel-checked equality `alpha4(Z_2 × Z_32) = 26`. -/
theorem exact_Z2xZ32 : Z2xZ32.ExactMax 26 :=
  exact_Z2xZ32_of_Z32 upper_Z32_13

/-- Kernel-checked upper bound `alpha4(Z_64) ≤ 26` (tightening `Z_64` to `[24, 26]`). -/
theorem upper_Z64_26 : Z64.UpperBound 26 :=
  upper_Z64_26_of_Z32 upper_Z32_13

end Order64LRAT
