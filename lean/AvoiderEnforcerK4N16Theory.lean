-- SPDX-License-Identifier: Apache-2.0
import AvoiderEnforcerTheory

/-!
# Sharded Strictly-Acyclic Kernel Verifier for Strict Avoider–Enforcer `k = 4, N = 16`

Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly constructive
(axioms within `[propext, Quot.sound]` — ZERO `Classical.choice`!) Lean 4.35.0
verification engine for discharging the single open base case
`h16 : EnforcerWins 16 4 true 0 0` of `AvoiderEnforcerOscillation.ae_k4_complete_of_N16`.

Architecture:
1. Prebuilt balanced binary search tree `AETree16` stores all canonical state codes
   `(id, packState av enf avTurn)` for `0 ≤ id < 50357` (depth ≤ 16).
2. Each `EnfStep` at index `id` is verified against `AETree16` with an explicit strict
   acyclicity guard `cid < id` on every child reference (`checkEnfChildRef16`), enabling
   parallel verification across 8 independent shard modules (`AvoiderEnforcerK4N16Shard0..7`).
3. `ae16_sharded_sound` closes the global proof via strong induction on `id : Nat`,
   yielding `EnforcerWins 16 4 true 0 0` with zero `native_decide` and zero `Classical.choice`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace AvoiderEnforcer

/-- Balanced binary search tree mapping canonical node `id ↦ packState av enf avTurn`. -/
inductive AETree16 where
  | leaf
  | node (id code : Nat) (l r : AETree16)

/-- O(log M) lookup in `AETree16`. -/
def AETree16.lookup (t : AETree16) (k : Nat) : Option Nat :=
  match t with
  | .leaf => none
  | .node id code l r =>
    if Nat.beq k id then some code
    else if Nat.blt k id then l.lookup k
    else r.lookup k

/-- O(M) accumulator inorder traversal of `AETree16` (zero list appends). -/
def toListAcc16 : AETree16 → List (Nat × Nat) → List (Nat × Nat)
  | .leaf, acc => acc
  | .node id code l r, acc => toListAcc16 l ((id, code) :: toListAcc16 r acc)

private theorem lookup_mem_toListAcc16 (k code : Nat) (t : AETree16) (acc : List (Nat × Nat))
    (h : t.lookup k = some code) : (k, code) ∈ toListAcc16 t acc := by
  induction t generalizing acc with
  | leaf => cases h
  | node id c0 l r ihl ihr =>
    unfold AETree16.lookup at h
    unfold toListAcc16
    have hmem_acc : ∀ (u : AETree16) (x : Nat × Nat) (a : List (Nat × Nat)),
        x ∈ a → x ∈ toListAcc16 u a := by
      intro u; induction u with
      | leaf => intro x a hx; exact hx
      | node _ _ ul ur ihul ihur =>
        intro x a hx; exact ihul _ _ (List.Mem.tail _ (ihur _ _ hx))
    cases hbeq : Nat.beq k id with
    | true =>
      rw [hbeq] at h; simp only [↓reduceIte] at h
      have hkid : k = id := Nat.beq_eq.mp hbeq
      injection h with hc
      subst hkid; subst hc
      exact hmem_acc l _ _ (List.Mem.head _)
    | false =>
      rw [hbeq] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hlt : Nat.blt k id with
      | true =>
        rw [hlt] at h; simp only [↓reduceIte] at h
        exact ihl _ h
      | false =>
        rw [hlt] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact hmem_acc l _ _ (List.Mem.tail _ (ihr _ h))

/-- Explicit precomputed 4-AP bitmasks on `[0..15]`. -/
def aps16_4 : List Nat := allAPMasks 16 4

private theorem land_bit_zero_iff16 (m x : Nat) :
    Nat.beq (Nat.land m (Nat.shiftLeft 1 x)) 0 = !m.testBit x := by
  cases hm : m.testBit x with
  | false =>
    simp only [Bool.not_false]
    apply Nat.beq_eq.mpr
    apply Nat.eq_of_testBit_eq; intro i
    change (m &&& (1 <<< x)).testBit i = (0 : Nat).testBit i
    rw [Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow, Nat.zero_testBit]
    if hxi : x = i then subst hxi; simp [hm] else simp [hxi]
  | true =>
    simp only [Bool.not_true]
    cases hq : Nat.beq (Nat.land m (Nat.shiftLeft 1 x)) 0
    · rfl
    · exfalso
      have heq : m &&& (1 <<< x) = 0 := Nat.beq_eq.mp hq
      have hbit := congrArg (fun z => z.testBit x) heq
      rw [Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow, Nat.zero_testBit, hm] at hbit
      simp at hbit

private theorem occ_zero_iff16 (av enf x : Nat) :
    Nat.beq (Nat.land (Nat.lor av enf) (Nat.shiftLeft 1 x)) 0 = true ↔
      av.testBit x = false ∧ enf.testBit x = false := by
  rw [land_bit_zero_iff16]
  change !(av ||| enf).testBit x = true ↔ _
  rw [Nat.testBit_or]
  cases av.testBit x <;> cases enf.testBit x <;> simp

private theorem fastRevMask_eq16 (N m : Nat) : fastRevMask N m = revMask N m := by
  unfold fastRevMask revMask
  have haux : ∀ i : Nat, fastRevAux N m i = revMaskAux N m i := by
    intro i; induction i with
    | zero => rfl
    | succ j ih =>
      unfold fastRevAux revMaskAux
      rw [ih]
      have hfb : fastBit m j = m.testBit j := by
        unfold fastBit Nat.testBit
        change Nat.beq (1 &&& (m >>> j)) 1 = ((1 &&& (m >>> j)) != 0)
        have hle : (1 &&& (m >>> j)) ≤ 1 := Nat.and_le_left
        match h : (1 &&& (m >>> j)) with
        | 0 => rfl
        | 1 => rfl
        | k + 2 => omega
      rw [hfb]
      cases m.testBit j
      · simp only [Bool.false_eq_true, ↓reduceIte]
        apply Nat.eq_of_testBit_eq; intro k; simp
      · simp only [↓reduceIte]; rfl
  exact haux N

private theorem revMaskAux_testBit16 (N m : Nat) : ∀ i j, i ≤ N →
    (revMaskAux N m i).testBit j =
      if N - i ≤ j ∧ j < N then m.testBit (N - 1 - j) else false
  | 0, j, _ => by
      simp only [revMaskAux, Nat.zero_testBit, Nat.sub_zero]
      have h : ¬ (N ≤ j ∧ j < N) := by omega
      simp [h]
  | i + 1, j, hi => by
      unfold revMaskAux
      have ih := revMaskAux_testBit16 N m i j (by omega)
      have hbit : (if m.testBit i = true then 1 <<< (N - 1 - i) else 0).testBit j =
                  if j = N - 1 - i then m.testBit i else false := by
        cases hm : m.testBit i
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit]; split <;> rfl
        · simp only [↓reduceIte, Nat.one_shiftLeft, Nat.testBit_two_pow]
          if hj : j = N - 1 - i then simp [hj] else simp [hj, Ne.symm hj]
      rw [Nat.testBit_or, ih, hbit]
      if hj : j = N - 1 - i then
        subst hj
        have h2 : N - (i + 1) ≤ N - 1 - i ∧ N - 1 - i < N := by omega
        have h3 : N - 1 - (N - 1 - i) = i := by omega
        simp [h2, h3]
      else
        have hiff : (N - i ≤ j ∧ j < N) ↔ (N - (i + 1) ≤ j ∧ j < N) := by omega
        simp only [hj, ↓reduceIte, Bool.or_false]
        if hA : N - i ≤ j ∧ j < N then
          have hB : N - (i + 1) ≤ j ∧ j < N := hiff.mp hA
          simp only [hA, hB]
        else
          have hB : ¬ (N - (i + 1) ≤ j ∧ j < N) := fun h => hA (hiff.mpr h)
          simp only [hA, hB, ↓reduceIte]

private theorem revMask_or_bit16 {N m x : Nat} (hx : x < N) :
    revMask N (m ||| (1 <<< x)) = revMask N m ||| (1 <<< (N - 1 - x)) := by
  apply Nat.eq_of_testBit_eq; intro j
  if hj : j < N then
    rw [revMask_testBit hj, Nat.testBit_or, Nat.testBit_or, revMask_testBit hj,
        Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.testBit_two_pow, Nat.testBit_two_pow]
    have hiff : decide (x = N - 1 - j) = decide (N - 1 - x = j) := by
      if hc : x = N - 1 - j then rw [decide_eq_true hc, decide_eq_true (by omega)]
      else rw [decide_eq_false hc, decide_eq_false (by omega)]
    rw [hiff]
  else
    rw [Nat.testBit_or, Nat.one_shiftLeft (N - 1 - x), Nat.testBit_two_pow]
    unfold revMask
    rw [revMaskAux_testBit16 N _ N j (Nat.le_refl N), revMaskAux_testBit16 N _ N j (Nat.le_refl N)]
    have h2 : ¬ (N - 1 - x = j) := by omega
    simp [hj, h2]

private theorem packState_inj16 {a1 e1 a2 e2 : Nat} {t1 t2 : Bool}
    (ha1 : a1 < 65536) (he1 : e1 < 65536) (ha2 : a2 < 65536) (he2 : e2 < 65536)
    (heq : packState a1 e1 t1 = packState a2 e2 t2) :
    a1 = a2 ∧ e1 = e2 ∧ t1 = t2 := by
  unfold packState at heq
  change a1 + 65536 * e1 + (if t1 = true then 4294967296 else 0) =
         a2 + 65536 * e2 + (if t2 = true then 4294967296 else 0) at heq
  cases t1 <;> cases t2 <;> simp at heq ⊢
  · exact ⟨by omega, by omega⟩
  · omega
  · omega
  · exact ⟨by omega, by omega⟩

/-- Semantic invariant attached to every packed state code in `AETree16`. -/
def EnfCodeValid16 (c : Nat) : Prop :=
  ∃ av enf t, av < 65536 ∧ enf < 65536 ∧ packState av enf t = c ∧ EnforcerWins 16 4 t av enf

private theorem enfCodeValid16_elim {av enf : Nat} {t : Bool}
    (ha : av < 65536) (he : enf < 65536) (h : EnfCodeValid16 (packState av enf t)) :
    EnforcerWins 16 4 t av enf := by
  obtain ⟨a0, e0, t0, ha0, he0, heq, hW⟩ := h
  obtain ⟨rfl, rfl, rfl⟩ := packState_inj16 ha0 he0 ha he heq
  exact hW

/-- Child-reference verifier with explicit strict acyclicity guard `cid < curId`. -/
def checkEnfChildRef16 (aps : List Nat) (t : AETree16) (curId av enf : Nat) (avTurn : Bool)
    (code : Nat) : Bool :=
  if Nat.beq code 0 then fastHasKAPAps aps av
  else
    let c1 := Nat.sub code 1
    let cid := Nat.div c1 2
    Nat.blt cid curId &&
    match t.lookup cid with
    | none => false
    | some stored =>
      if Nat.beq (Nat.mod c1 2) 1 then
        let ra := fastRevMask 16 av
        let re := fastRevMask 16 enf
        Nat.blt ra 65536 && Nat.blt re 65536 && Nat.beq stored (packState ra re avTurn)
      else
        Nat.blt av 65536 && Nat.blt enf 65536 && Nat.beq stored (packState av enf avTurn)

private theorem checkEnfChildRef16_sound {aps : List Nat} (haps : aps = allAPMasks 16 4)
    {t : AETree16} {curId : Nat}
    (hIH : ∀ cid c, cid < curId → t.lookup cid = some c → EnfCodeValid16 c)
    {av enf : Nat} {avTurn : Bool} {code : Nat}
    (h : checkEnfChildRef16 aps t curId av enf avTurn code = true) :
    EnforcerWins 16 4 avTurn av enf := by
  unfold checkEnfChildRef16 at h
  cases h0 : Nat.beq code 0 with
  | true =>
    rw [h0] at h; simp only [↓reduceIte] at h
    subst haps; exact .done (hasKAP_of_hasKAPBool h)
  | false =>
    rw [h0] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    obtain ⟨hltB, hlook⟩ := h
    have hlt : Nat.div (Nat.sub code 1) 2 < curId := Nat.blt_eq.mp hltB
    cases hg : t.lookup (Nat.div (Nat.sub code 1) 2) with
    | none => rw [hg] at hlook; cases hlook
    | some stored =>
      rw [hg] at hlook
      have hV := hIH _ _ hlt hg
      cases hpar : Nat.beq (Nat.mod (Nat.sub code 1) 2) 1 with
      | true =>
        rw [hpar] at hlook; simp only [↓reduceIte, Bool.and_eq_true] at hlook
        have hra : fastRevMask 16 av < 65536 := Nat.blt_eq.mp hlook.1.1
        have hre : fastRevMask 16 enf < 65536 := Nat.blt_eq.mp hlook.1.2
        have heq : stored = packState (fastRevMask 16 av) (fastRevMask 16 enf) avTurn :=
          Nat.beq_eq.mp hlook.2
        rw [heq] at hV
        have hE := enfCodeValid16_elim hra hre hV
        rw [fastRevMask_eq16, fastRevMask_eq16] at hE
        exact enforcer_of_rev hE
      | false =>
        rw [hpar] at hlook; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hlook
        have ha : av < 65536 := Nat.blt_eq.mp hlook.1.1
        have he : enf < 65536 := Nat.blt_eq.mp hlook.1.2
        have heq : stored = packState av enf avTurn := Nat.beq_eq.mp hlook.2
        rw [heq] at hV
        exact enfCodeValid16_elim ha he hV

/-- Single-step verifier for node `id` against immutable table `t`. -/
def checkEnfNode16 (aps : List Nat) (t : AETree16) (id : Nat) : EnfStep → Bool
  | .pigeon av enf avTurn poisons pack =>
      Nat.blt av 65536 && Nat.blt enf 65536 && checkEnfPigeonLeaf 16 4 avTurn av enf poisons pack
  | .enfMove av enf mv childCode =>
      Nat.blt av 65536 && Nat.blt enf 65536 &&
      Nat.blt mv 16 &&
      Nat.beq (Nat.land (Nat.lor av enf) (Nat.shiftLeft 1 mv)) 0 &&
      checkEnfChildRef16 aps t id av (Nat.lor enf (Nat.shiftLeft 1 mv)) true childCode
  | .avBranch av enf sym branches =>
      let hasEmp := (List.range 16).any (fun x => Nat.beq (Nat.land (Nat.lor av enf) (Nat.shiftLeft 1 x)) 0)
      let symOk := !sym || (Nat.beq (fastRevMask 16 av) av && Nat.beq (fastRevMask 16 enf) enf)
      let lim := if sym then 8 else 16
      Nat.blt av 65536 && Nat.blt enf 65536 && hasEmp && symOk &&
      (List.range lim).all (fun x =>
        if Nat.beq (Nat.land (Nat.lor av enf) (Nat.shiftLeft 1 x)) 0 then
          match lookupBranch x branches with
          | none => false
          | some code => checkEnfChildRef16 aps t id (Nat.lor av (Nat.shiftLeft 1 x)) enf false code
        else true)

private theorem checkEnfNode16_sound {aps : List Nat} (haps : aps = allAPMasks 16 4)
    {t : AETree16} {id : Nat}
    (hIH : ∀ cid c, cid < id → t.lookup cid = some c → EnfCodeValid16 c)
    {st : EnfStep} (h : checkEnfNode16 aps t id st = true) :
    let s := st.state
    EnfCodeValid16 (packState s.1 s.2.1 s.2.2) := by
  cases st with
  | pigeon av enf avTurn poisons pack =>
    unfold checkEnfNode16 at h
    simp only [Bool.and_eq_true] at h
    exact ⟨av, enf, avTurn, Nat.blt_eq.mp h.1.1, Nat.blt_eq.mp h.1.2, rfl,
      checkEnfPigeonLeaf_sound h.2⟩
  | enfMove av enf mv code =>
    unfold checkEnfNode16 at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨ha, he⟩, hmvN⟩, hemp⟩, href⟩ := h
    have ⟨hmav, hmenf⟩ := (occ_zero_iff16 av enf mv).mp hemp
    refine ⟨av, enf, false, Nat.blt_eq.mp ha, Nat.blt_eq.mp he, rfl, ?_⟩
    exact EnforcerWins.enfMove mv ⟨Nat.blt_eq.mp hmvN, hmav, hmenf⟩
      (checkEnfChildRef16_sound haps hIH href)
  | avBranch av enf sym branches =>
    unfold checkEnfNode16 at h
    dsimp only at h
    simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨ha, he⟩, ⟨x0, hx0r, hx0e⟩⟩, hsymOk⟩, hall⟩ := h
    have ⟨hx0a, hx0f⟩ := (occ_zero_iff16 av enf x0).mp hx0e
    have hex : ∃ x, isEmptySq 16 av enf x := ⟨x0, List.mem_range.mp hx0r, hx0a, hx0f⟩
    refine ⟨av, enf, true, Nat.blt_eq.mp ha, Nat.blt_eq.mp he, rfl, ?_⟩
    apply EnforcerWins.avMove hex
    intro x ⟨hxN, havx, henfx⟩
    have hocc : Nat.beq (Nat.land (Nat.lor av enf) (Nat.shiftLeft 1 x)) 0 = true :=
      (occ_zero_iff16 av enf x).mpr ⟨havx, henfx⟩
    cases sym with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hall
      have hx := hall x (List.mem_range.mpr hxN)
      rw [hocc] at hx; simp only [↓reduceIte] at hx
      cases hl : lookupBranch x branches with
      | none => rw [hl] at hx; cases hx
      | some code => rw [hl] at hx; exact checkEnfChildRef16_sound haps hIH hx
    | true =>
      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hsymOk
      have hrav : revMask 16 av = av := by rw [← fastRevMask_eq16]; exact Nat.beq_eq.mp hsymOk.1
      have hrenf : revMask 16 enf = enf := by rw [← fastRevMask_eq16]; exact Nat.beq_eq.mp hsymOk.2
      simp only [↓reduceIte] at hall
      if hxhalf : x < 8 then
        have hx := hall x (List.mem_range.mpr hxhalf)
        rw [hocc] at hx; simp only [↓reduceIte] at hx
        cases hl : lookupBranch x branches with
        | none => rw [hl] at hx; cases hx
        | some code => rw [hl] at hx; exact checkEnfChildRef16_sound haps hIH hx
      else
        let y := 15 - x
        have hyhalf : y < 8 := by omega
        have hyav : av.testBit y = false := by
          have hrv := revMask_testBit (N := 16) (m := av) (j := y) (by omega)
          rw [hrav] at hrv; rw [hrv]
          have heq : 16 - 1 - y = x := by omega
          rw [heq]; exact havx
        have hyenf : enf.testBit y = false := by
          have hrv := revMask_testBit (N := 16) (m := enf) (j := y) (by omega)
          rw [hrenf] at hrv; rw [hrv]
          have heq : 16 - 1 - y = x := by omega
          rw [heq]; exact henfx
        have hyocc : Nat.beq (Nat.land (Nat.lor av enf) (Nat.shiftLeft 1 y)) 0 = true :=
          (occ_zero_iff16 av enf y).mpr ⟨hyav, hyenf⟩
        have hy := hall y (List.mem_range.mpr hyhalf)
        rw [hyocc] at hy; simp only [↓reduceIte] at hy
        cases hl : lookupBranch y branches with
        | none => rw [hl] at hy; cases hy
        | some code =>
          rw [hl] at hy
          have hEy := checkEnfChildRef16_sound haps hIH hy
          have hrev := enforcer_rev hEy
          change EnforcerWins 16 4 false (revMask 16 (av ||| (1 <<< y))) (revMask 16 enf) at hrev
          rw [revMask_or_bit16 (by omega), hrav, hrenf] at hrev
          have heq : 16 - 1 - y = x := by omega
          rwa [heq] at hrev

/-- Check a contiguous chunk of `EnfStep`s starting at index `startId`. -/
def checkEnfChunk16 (aps : List Nat) (t : AETree16) : Nat → List EnfStep → Bool
  | _, [] => true
  | id, st :: rest => checkEnfNode16 aps t id st && checkEnfChunk16 aps t (Nat.add id 1) rest

private theorem checkEnfChunk16_mem {aps : List Nat} {t : AETree16} :
    ∀ (startId : Nat) (steps : List EnfStep),
      checkEnfChunk16 aps t startId steps = true →
      ∀ (off : Nat) (st : EnfStep),
        steps[off]? = some st → checkEnfNode16 aps t (startId + off) st = true
  | _, [], _, _, _, hget => by simp at hget
  | startId, st :: rest, hchk, 0, st0, hget => by
    simp only [List.getElem?_cons_zero] at hget
    injection hget with heq; subst heq
    unfold checkEnfChunk16 at hchk
    exact (Bool.and_eq_true_iff.mp hchk).1
  | startId, st :: rest, hchk, off + 1, st0, hget => by
    simp only [List.getElem?_cons_succ] at hget
    unfold checkEnfChunk16 at hchk
    have hrec := checkEnfChunk16_mem (Nat.add startId 1) rest (Bool.and_eq_true_iff.mp hchk).2 off st0 hget
    have heq : Nat.add startId 1 + off = startId + (off + 1) := by change startId + 1 + off = _; omega
    rwa [heq] at hrec

/-- Match a chunk `(startId, steps)` against a prefix of `toListAcc16` without concatenating shards. -/
def consumeChunk16 : List (Nat × Nat) → Nat → List EnfStep → Option (List (Nat × Nat))
  | ts, _, [] => some ts
  | (id, code) :: ts, curId, st :: rest =>
    let s := st.state
    if Nat.beq id curId && Nat.beq code (packState s.1 s.2.1 s.2.2) then
      consumeChunk16 ts (Nat.add curId 1) rest
    else none
  | [], _, _ :: _ => none

private theorem consumeChunk16_sound :
    ∀ (steps : List EnfStep) (startId : Nat) (ts rem : List (Nat × Nat)),
      consumeChunk16 ts startId steps = some rem →
      ∀ id code, (id, code) ∈ ts →
        (∃ (off : Nat) (st : EnfStep),
          steps[off]? = some st ∧ id = startId + off ∧
          code = packState st.state.1 st.state.2.1 st.state.2.2) ∨
        (id, code) ∈ rem := by
  intro steps; induction steps with
  | nil =>
    intro startId ts rem hc id code hm
    unfold consumeChunk16 at hc
    injection hc with heq; subst heq
    exact Or.inr hm
  | cons st rest ih =>
    intro startId ts rem hc id code hm
    cases ts with
    | nil => cases hc
    | cons p ts' =>
      rcases p with ⟨id0, c0⟩
      unfold consumeChunk16 at hc
      dsimp only at hc
      cases hcond : (Nat.beq id0 startId && Nat.beq c0 (packState st.state.1 st.state.2.1 st.state.2.2)) with
      | false => rw [hcond] at hc; cases hc
      | true =>
        rw [hcond] at hc; simp only [↓reduceIte] at hc
        obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hcond
        have hid0 : id0 = startId := Nat.beq_eq.mp h1
        have hc0 : c0 = packState st.state.1 st.state.2.1 st.state.2.2 := Nat.beq_eq.mp h2
        cases hm with
        | head =>
          exact Or.inl ⟨0, st, rfl, by omega, hc0⟩
        | tail _ hm' =>
          rcases ih (Nat.add startId 1) ts' rem hc id code hm' with ⟨off, st', hget, hid, hcode⟩ | hrem
          · exact Or.inl ⟨off + 1, st', hget, by change id = startId + 1 + off at hid; omega, hcode⟩
          · exact Or.inr hrem

/-- Match all chunks sequentially against `ts`, requiring exact exhaustion. -/
def matchChunks16 : List (Nat × Nat) → List (Nat × List EnfStep) → Bool
  | ts, [] => ts.isEmpty
  | ts, (startId, steps) :: chs =>
    match consumeChunk16 ts startId steps with
    | none => false
    | some rem => matchChunks16 rem chs

private theorem matchChunks16_sound {aps : List Nat} {t : AETree16} :
    ∀ (chunks : List (Nat × List EnfStep)) (ts : List (Nat × Nat)),
      matchChunks16 ts chunks = true →
      (∀ p ∈ chunks, checkEnfChunk16 aps t p.1 p.2 = true) →
      ∀ id code, (id, code) ∈ ts →
        ∃ st, checkEnfNode16 aps t id st = true ∧ code = packState st.state.1 st.state.2.1 st.state.2.2 := by
  intro chunks; induction chunks with
  | nil =>
    intro ts hm _ id code hmem
    unfold matchChunks16 at hm
    cases ts with
    | nil => cases hmem
    | cons _ _ => cases hm
  | cons ch chs ih =>
    intro ts hm hvalid id code hmem
    rcases ch with ⟨startId, steps⟩
    unfold matchChunks16 at hm
    cases hc : consumeChunk16 ts startId steps with
    | none => rw [hc] at hm; cases hm
    | some rem =>
      rw [hc] at hm
      rcases consumeChunk16_sound steps startId ts rem hc id code hmem with ⟨off, st, hget, hid, hcode⟩ | hrem
      · have hchk := hvalid (startId, steps) (List.mem_cons_self ..)
        have hnode := checkEnfChunk16_mem startId steps hchk off st hget
        rw [← hid] at hnode
        exact ⟨st, hnode, hcode⟩
      · exact ih rem hm (fun p hp => hvalid p (List.mem_cons_of_mem _ hp)) id code hrem

/-- **MASTER SOUNDNESS THEOREM (`ae16_sharded_sound`)**:
    Given an immutable balanced table `t : AETree16` matching a list of kernel-verified
    strictly-acyclic chunks `chunks` whose root entry `rootId` equals `packState 0 0 true`,
    Enforcer unconditionally wins strict Avoider–Enforcer `k = 4` on `N = 16` (Avoider-first)! -/
theorem ae16_sharded_sound (t : AETree16) (chunks : List (Nat × List EnfStep)) (rootId : Nat)
    (hroot : t.lookup rootId = some (packState 0 0 true))
    (hmatch : matchChunks16 (toListAcc16 t []) chunks = true)
    (hvalid : ∀ p ∈ chunks, checkEnfChunk16 aps16_4 t p.1 p.2 = true) :
    EnforcerWins 16 4 true 0 0 := by
  have hall_node : ∀ id code, t.lookup id = some code →
      ∃ st, checkEnfNode16 aps16_4 t id st = true ∧ code = packState st.state.1 st.state.2.1 st.state.2.2 :=
    fun id code hlook =>
      matchChunks16_sound chunks (toListAcc16 t []) hmatch hvalid id code
        (lookup_mem_toListAcc16 id code t [] hlook)
  -- Strong induction on `id` using strict DAG acyclicity `cid < id`!
  have hstrong : ∀ bound id code, id < bound → t.lookup id = some code → EnfCodeValid16 code := by
    intro bound; induction bound with
    | zero => intro id _ hlt; omega
    | succ b ih =>
      intro id code hlt hlook
      obtain ⟨st, hchk, hcode⟩ := hall_node id code hlook
      have hV := checkEnfNode16_sound (aps := aps16_4) rfl
        (fun cid c hcid hcl => ih cid c (by omega) hcl) hchk
      rw [hcode]
      exact hV
  have hrootV := hstrong (rootId + 1) rootId (packState 0 0 true) (Nat.lt_succ_self _) hroot
  exact enfCodeValid16_elim (by decide) (by decide) hrootV

end AvoiderEnforcer
