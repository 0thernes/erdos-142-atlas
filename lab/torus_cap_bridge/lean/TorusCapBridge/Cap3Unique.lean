/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

TorusCapBridge.Cap3Unique — Pure-kernel Lean 4.35.0 proof of:
  1. `cap3_le_9`: Every cap set in `F_3^3` has cardinality at most `9` (`M(3,3) = 9`).
  2. `cap3_unique_Q9`: Every `9`-cap in `F_3^3` is `AGL(3,3)`-equivalent to the
     canonical elliptic quadric `Q_9 = {0, 10, 11, 12, 15, 22, 23, 25, 26}`.
-/
module
public import TorusCapBridge.Core

@[expose] public section
namespace TorusCapBridge

set_option maxRecDepth 20000
set_option maxHeartbeats 0

/-! ## Section 1: Pure-Kernel 3D Cap Exhaustion & `Q_9` Isomorphism Certificates -/

def Q9List : List Nat := [0, 10, 11, 12, 15, 22, 23, 25, 26]
def Q9Mask : Nat := 113286145
def Q9Bool (u : Fin 27) : Bool := getBit27 Q9Mask u.val == 1

def rem17 : List Nat := [4, 5, 7, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 25, 26]
def cap9Masks : List Nat :=
  [8537627, 2173467, 33755675, 582171, 44565019, 4236843, 8526379, 602667, 67289643,
   80216619, 2123403, 33719947, 4209291, 67308171, 106955403, 46142987, 77613579, 101286411]

def cap9Data : Nat → Nat × Nat × Nat × Nat × Nat × Nat × Nat
  | 0 => (8537627, 10, 12, 15, 13, 15, 24)
  | 1 => (2173467, 10, 12, 25, 12, 17, 25)
  | 2 => (33755675, 10, 12, 11, 11, 13, 20)
  | 3 => (582171, 10, 12, 23, 17, 10, 23)
  | 4 => (44565019, 10, 12, 26, 24, 20, 13)
  | 5 => (4236843, 10, 22, 15, 12, 16, 25)
  | 6 => (8526379, 10, 22, 25, 14, 15, 26)
  | 7 => (602667, 10, 22, 23, 15, 10, 22)
  | 8 => (67289643, 10, 22, 11, 11, 12, 20)
  | 9 => (80216619, 10, 22, 26, 25, 20, 12)
  | 10 => (2123403, 10, 23, 12, 23, 4, 17)
  | 11 => (33719947, 10, 23, 15, 24, 4, 13)
  | 12 => (4209291, 10, 23, 22, 21, 4, 16)
  | 13 => (67308171, 10, 23, 25, 25, 4, 12)
  | 14 => (106955403, 10, 23, 11, 11, 4, 20)
  | 15 => (46142987, 10, 11, 12, 5, 13, 8)
  | 16 => (77613579, 10, 11, 22, 5, 12, 8)
  | 17 => (101286411, 10, 11, 23, 5, 10, 8)
  | _ => (0, 0, 0, 0, 0, 0, 0)

def blockWith (chosen : List Nat) (u : Nat) (blocked : Nat) : Nat :=
  chosen.foldl (fun b v => setBit27 b (third3N u v)) blocked

def countUnblocked (rem : List Nat) (blocked : Nat) : Nat :=
  rem.countP (fun u => getBit27 blocked u == 0)

def dfs3Check (rem : List Nat) (chosen : List Nat) (mask blocked : Nat) : Bool :=
  if chosen.length == 10 then false
  else
    let ok9 := if chosen.length == 9 then cap9Masks.contains mask else true
    if !ok9 then false
    else if chosen.length + countUnblocked rem blocked < 9 then true
    else match rem with
      | [] => true
      | u :: rest =>
        let okTake :=
          if getBit27 blocked u == 0 then
            dfs3Check rest (u :: chosen) (setBit27 mask u) (blockWith chosen u blocked)
          else true
        okTake && dfs3Check rest chosen mask blocked

theorem dfs3Check_ok : dfs3Check rem17 [0, 1, 3, 9] 523 18088260 = true := by decide +kernel

def checkCap9Iso : Bool :=
  (List.range 18).all fun i =>
    let (m, a0, a1, a2, b0, b1, b2) := cap9Data i
    cap9Masks[i]? == some m &&
    (List.range 27).all (fun u =>
      lin3N b0 b1 b2 (lin3N a0 a1 a2 u) == u &&
      lin3N a0 a1 a2 (lin3N b0 b1 b2 u) == u &&
      (getBit27 m u == getBit27 Q9Mask (lin3N a0 a1 a2 u)))

theorem checkCap9Iso_ok : checkCap9Iso = true := by decide +kernel

theorem Q9_isCap3 : IsCap3 Q9Bool := by
  intro a b hne ha hb
  have hchk : (List.finRange 27).all (fun x => (List.finRange 27).all (fun y =>
      if x == y then true else !(Q9Bool x && Q9Bool y && Q9Bool (third3 x y)))) = true := by decide
  have h1 := List.all_eq_true.mp hchk a (List.mem_finRange a)
  have h2 := List.all_eq_true.mp h1 b (List.mem_finRange b)
  have hneB : (a == b) = false := beq_false_of_ne hne
  simp only [hneB, Bool.false_eq_true, ↓reduceIte, ha, hb, Bool.true_and, Bool.not_eq_true'] at h2
  exact h2

theorem Q9_card : cardFin Q9Bool = 9 := by decide

/-! ## Section 2: Bit-Vector Operations on 27-Bit Masks -/

theorem pow2_27_eq : ∀ u < 27, pow2_27 u = 2 ^ u := by decide

theorem getBit27_setBit27 (m u v : Nat) (hu : u < 27) (hv : v < 27) :
    getBit27 (setBit27 m u) v = if v = u then 1 else getBit27 m v := by
  unfold setBit27 getBit27
  rw [pow2_27_eq u hu, pow2_27_eq v hv]
  by_cases h0 : (m / 2 ^ u) % 2 == 0
  · simp only [h0, ↓reduceIte]
    have hm0 : (m / 2 ^ u) % 2 = 0 := beq_iff_eq.mp h0
    have h2u : 0 < 2 ^ u := Nat.pow_pos (by decide)
    have h2v : 0 < 2 ^ v := Nat.pow_pos (by decide)
    by_cases hvu : v = u
    · subst hvu
      simp only [↓reduceIte]
      have hdiv : (m + 2 ^ v) / 2 ^ v = m / 2 ^ v + 1 := by
        simpa [Nat.one_mul] using Nat.add_mul_div_right m 1 h2v
      rw [hdiv]; omega
    · simp only [hvu, ↓reduceIte]
      by_cases hlt : v < u
      · have hk : u = (v + 1) + (u - (v + 1)) := by omega
        have hpow : 2 ^ u = (2 * 2 ^ (u - (v + 1))) * 2 ^ v := by
          conv => lhs; rw [hk, Nat.pow_add, Nat.pow_succ]
          ac_rfl
        rw [hpow, Nat.add_mul_div_right _ _ h2v]
        have hev : 2 * 2 ^ (u - (v + 1)) = 2 ^ (u - (v + 1)) * 2 := Nat.mul_comm _ _
        rw [hev, Nat.add_mul_mod_self_right]
      · have hgt : u < v := by omega
        have hk : v = (u + 1) + (v - (u + 1)) := by omega
        have hstep : (m + 2 ^ u) / 2 ^ (u + 1) = m / 2 ^ (u + 1) := by
          rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
          have hdiv : (m + 2 ^ u) / 2 ^ u = m / 2 ^ u + 1 := by
            simpa [Nat.one_mul] using Nat.add_mul_div_right m 1 h2u
          rw [hdiv]; omega
        rw [hk, Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hstep]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hm1 : (m / 2 ^ u) % 2 = 1 := by
      have : (m / 2 ^ u) % 2 ≠ 0 := fun h => h0 (beq_iff_eq.mpr h)
      omega
    by_cases hvu : v = u
    · subst hvu; simp [hm1]
    · simp [hvu]

theorem getBit27_blockWith (K : Fin 27 → Bool) (hCap : IsCap3 K) (u : Nat) (hu : u < 27)
    (hKu : K ⟨u, hu⟩ = true) :
    ∀ (chosen : List Nat) (blocked : Nat),
      (∀ w ∈ chosen, ∃ hw : w < 27, w ≠ u ∧ K ⟨w, hw⟩ = true) →
      (∀ x : Fin 27, K x = true → getBit27 blocked x.val = 0) →
      ∀ x : Fin 27, K x = true → getBit27 (blockWith chosen u blocked) x.val = 0
  | [], blocked, _, hblk, x, hKx => hblk x hKx
  | w :: ws, blocked, hch, hblk, x, hKx => by
    unfold blockWith
    simp only [List.foldl_cons]
    have ⟨hw, hwu, hKw⟩ := hch w List.mem_cons_self
    have hblk' : ∀ y : Fin 27, K y = true → getBit27 (setBit27 blocked (third3N u w)) y.val = 0 := by
      intro y hKy
      have ht_lt : third3N u w < 27 := by unfold third3N neg3N add3N; omega
      rw [getBit27_setBit27 blocked (third3N u w) y.val ht_lt y.isLt]
      by_cases hy : y.val = third3N u w
      · exfalso
        have hne : (⟨u, hu⟩ : Fin 27) ≠ ⟨w, hw⟩ := fun h => hwu (congrArg Fin.val h).symm
        have hfalse := hCap ⟨u, hu⟩ ⟨w, hw⟩ hne hKu hKw
        have hyeq : y = third3 ⟨u, hu⟩ ⟨w, hw⟩ := Fin.ext hy
        rw [← hyeq, hKy] at hfalse
        exact Bool.noConfusion hfalse
      · simp only [hy, ↓reduceIte]
        exact hblk y hKy
    exact getBit27_blockWith K hCap u hu hKu ws (setBit27 blocked (third3N u w))
      (fun z hz => hch z (List.mem_cons_of_mem _ hz)) hblk' x hKx

/-! ## Section 3: Soundness of `dfs3Check` by Structural Induction on `rem` -/

def maskMatches (K : Fin 27 → Bool) (mask : Nat) : Prop :=
  ∀ u : Fin 27, getBit27 mask u.val = b2n (K u)

theorem countP_in_list_add (K : Fin 27 → Bool) :
    ∀ (chosen rem : List Nat),
      chosen.Nodup → rem.Nodup →
      (∀ u ∈ chosen, u < 27) → (∀ u ∈ rem, u < 27) →
      (∀ u ∈ chosen, u ∉ rem) →
      (∀ u ∈ chosen, ∀ hu : u < 27, K ⟨u, hu⟩ = true) →
      (∀ x : Fin 27, K x = true → x.val ∈ chosen ∨ x.val ∈ rem) →
      cardFin K = chosen.length + rem.countP (fun u => if h : u < 27 then K ⟨u, h⟩ else false) := by
  intro chosen rem hndC hndR hltC hltR hdisj hCinK hcov
  -- Count elements of `Fin 27` with `K x = true` via `List.map Fin.val (List.finRange 27) = List.range 27`
  have hcount_split : ∀ (l : List Nat), l.Nodup → (∀ u ∈ l, u < 27) →
      l.countP (fun u => if h : u < 27 then K ⟨u, h⟩ else false) =
      (List.finRange 27).countP (fun x => K x && l.contains x.val) := by
    intro l hnd hlt
    induction l with
    | nil =>
      simp only [List.countP_nil, List.contains_nil, Bool.and_false]
      have : (List.finRange 27).countP (fun _ => false) = 0 := by decide
      exact this.symm
    | cons a as ih =>
      rw [List.nodup_cons] at hnd
      have ha : a < 27 := hlt a List.mem_cons_self
      have has_lt : ∀ u ∈ as, u < 27 := fun u hu => hlt u (List.mem_cons_of_mem _ hu)
      have ih' := ih hnd.2 has_lt
      simp only [List.countP_cons, ha, ↓reduceDIte]
      rw [ih']
      have hfin : (List.finRange 27).countP (fun x => K x && (a :: as).contains x.val) =
          (List.finRange 27).countP (fun x => K x && as.contains x.val) + b2n (K ⟨a, ha⟩) := by
        have haux : ∀ (xs : List (Fin 27)), xs.Nodup → (⟨a, ha⟩ : Fin 27) ∈ xs →
            xs.countP (fun x => K x && (a :: as).contains x.val) =
            xs.countP (fun x => K x && as.contains x.val) + b2n (K ⟨a, ha⟩) := by
          intro xs
          induction xs with
          | nil => intro _ h; exact False.elim (List.not_mem_nil h)
          | cons y ys ihy =>
            intro hndX hmemX
            rw [List.nodup_cons] at hndX
            rcases List.mem_cons.mp hmemX with rfl | hmem'
            · have hnot : as.contains a = false := by
                cases hc : as.contains a
                · rfl
                · exfalso; exact hnd.1 (List.contains_iff_mem.mp hc)
              have hsame : ys.countP (fun x => K x && (a :: as).contains x.val) =
                  ys.countP (fun x => K x && as.contains x.val) := by
                apply List.countP_congr; intro z hz
                have hne : (z.val == a) = false := beq_false_of_ne fun heq =>
                  hndX.1 ((Fin.ext (show z.val = (⟨a, ha⟩ : Fin 27).val from heq)) ▸ hz)
                simp only [List.contains_cons, hne, Bool.false_or]
              rw [List.countP_cons, List.countP_cons, hsame]
              simp only [List.contains_cons, beq_self_eq_true, Bool.true_or,
                Bool.and_true, hnot, Bool.and_false, b2n]
              cases K ⟨a, ha⟩ <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] <;> omega
            · have hne : (y.val == a) = false := beq_false_of_ne fun heq =>
                hndX.1 ((Fin.ext (show y.val = (⟨a, ha⟩ : Fin 27).val from heq)) ▸ hmem')
              have ihy' := ihy hndX.2 hmem'
              rw [List.countP_cons, List.countP_cons, ihy']
              simp only [List.contains_cons, hne, Bool.false_or]
              cases (K y && as.contains y.val) <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] <;> omega
        exact haux (List.finRange 27) (List.nodup_finRange 27) (List.mem_finRange ⟨a, ha⟩)
      rw [hfin]
      cases K ⟨a, ha⟩ <;> simp [b2n] <;> omega
  have hC_len : chosen.length = chosen.countP (fun u => if h : u < 27 then K ⟨u, h⟩ else false) := by
    have : ∀ l : List Nat, (∀ u ∈ l, ∃ hu : u < 27, K ⟨u, hu⟩ = true) →
        l.length = l.countP (fun u => if h : u < 27 then K ⟨u, h⟩ else false) := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons a as ih =>
        intro hall
        have ⟨ha, hKa⟩ := hall a List.mem_cons_self
        simp only [List.length_cons, List.countP_cons, ha, ↓reduceDIte, hKa, ↓reduceIte]
        rw [ih (fun u hu => hall u (List.mem_cons_of_mem _ hu))]
    exact this chosen (fun u hu => ⟨hltC u hu, hCinK u hu (hltC u hu)⟩)
  rw [hC_len, hcount_split chosen hndC hltC, hcount_split rem hndR hltR]
  unfold cardFin
  have hsum : ∀ xs : List (Fin 27),
      (∀ x ∈ xs, K x = true → x.val ∈ chosen ∨ x.val ∈ rem) →
      xs.countP K = xs.countP (fun x => K x && chosen.contains x.val) +
                    xs.countP (fun x => K x && rem.contains x.val) := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro hc
      have ih' := ih (fun y hy => hc y (List.mem_cons_of_mem _ hy))
      simp only [List.countP_cons, ih']
      cases hKx : K x
      · simp
      · have hor := hc x List.mem_cons_self hKx
        rcases hor with hInC | hInR
        · have hcT : chosen.contains x.val = true := List.contains_iff_mem.mpr hInC
          have hrF : rem.contains x.val = false := by
            cases hr : rem.contains x.val
            · rfl
            · exfalso; exact hdisj x.val hInC (List.contains_iff_mem.mp hr)
          simp only [hcT, hrF, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          omega
        · have hrT : rem.contains x.val = true := List.contains_iff_mem.mpr hInR
          have hcF : chosen.contains x.val = false := by
            cases hcc : chosen.contains x.val
            · rfl
            · exfalso; exact hdisj x.val (List.contains_iff_mem.mp hcc) hInR
          simp only [hcF, hrT, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          omega
  exact hsum (List.finRange 27) (fun x _ => hcov x)

theorem rem_count_le_unblocked (K : Fin 27 → Bool) (blocked : Nat)
    (hblk : ∀ x : Fin 27, K x = true → getBit27 blocked x.val = 0) :
    ∀ rem : List Nat,
      rem.countP (fun u => if h : u < 27 then K ⟨u, h⟩ else false) ≤ countUnblocked rem blocked
  | [] => Nat.le_refl 0
  | u :: rest => by
    have ih := rem_count_le_unblocked K blocked hblk rest
    unfold countUnblocked at ih ⊢
    simp only [List.countP_cons]
    by_cases hu : u < 27
    · simp only [hu, ↓reduceDIte]
      cases hKu : K ⟨u, hu⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        cases (getBit27 blocked u == 0) <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] <;> omega
      · have h0 : (getBit27 blocked u == 0) = true := beq_iff_eq.mpr (hblk ⟨u, hu⟩ hKu)
        simp only [↓reduceIte, h0]
        exact Nat.add_le_add_right ih 1
    · simp only [hu, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      cases (getBit27 blocked u == 0) <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] <;> omega

theorem dfs3Check_sound (K : Fin 27 → Bool) (hCap : IsCap3 K) :
    ∀ (rem chosen : List Nat) (mask blocked : Nat),
      chosen.length ≤ 9 →
      chosen.Nodup → rem.Nodup →
      (∀ u ∈ chosen, u < 27) → (∀ u ∈ rem, u < 27) →
      (∀ u ∈ chosen, u ∉ rem) →
      (∀ u ∈ chosen, ∀ hu : u < 27, K ⟨u, hu⟩ = true) →
      (∀ x : Fin 27, K x = true → x.val ∈ chosen ∨ x.val ∈ rem) →
      (∀ u : Fin 27, getBit27 mask u.val = if chosen.contains u.val then 1 else 0) →
      (∀ x : Fin 27, K x = true → getBit27 blocked x.val = 0) →
      dfs3Check rem chosen mask blocked = true →
      cardFin K ≤ 9 ∧ (cardFin K = 9 → ∃ m ∈ cap9Masks, maskMatches K m) := by
  intro rem
  induction rem with
  | nil =>
    intro chosen mask blocked hlen hndC hndR hltC hltR hdisj hCinK hcov hmask hblk hchk
    have hcard := countP_in_list_add K chosen [] hndC hndR hltC hltR hdisj hCinK hcov
    simp only [List.countP_nil, Nat.add_zero] at hcard
    refine ⟨by omega, ?_⟩
    intro h9
    have hlen9 : chosen.length = 9 := by omega
    unfold dfs3Check at hchk
    have hne10 : (chosen.length == 10) = false := by rw [hlen9]; decide
    have heq9 : (chosen.length == 9) = true := by rw [hlen9]; decide
    simp only [hne10, Bool.false_eq_true, ↓reduceIte, heq9] at hchk
    cases hmem : cap9Masks.contains mask
    · simp only [hmem, Bool.not_false, ↓reduceIte] at hchk
      exact Bool.noConfusion hchk
    · refine ⟨mask, List.contains_iff_mem.mp hmem, ?_⟩
      intro u
      rw [hmask u]
      cases hKu : K u
      · have hnot : chosen.contains u.val = false := by
          cases hc : chosen.contains u.val
          · rfl
          · exfalso
            have h1 := hCinK u.val (List.contains_iff_mem.mp hc) u.isLt
            rw [hKu] at h1; exact Bool.noConfusion h1
        simp only [hnot, Bool.false_eq_true, ↓reduceIte, b2n]
      · have hin : u.val ∈ chosen := by
          rcases hcov u hKu with h1 | h2
          · exact h1
          · exact False.elim (List.not_mem_nil h2)
        simp only [List.contains_iff_mem.mpr hin, ↓reduceIte, b2n]
  | cons u rest ih =>
    intro chosen mask blocked hlen hndC hndR hltC hltR hdisj hCinK hcov hmask hblk hchk
    have hu : u < 27 := hltR u List.mem_cons_self
    have hndR' := List.nodup_cons.mp hndR
    have hltR' : ∀ w ∈ rest, w < 27 := fun w hw => hltR w (List.mem_cons_of_mem _ hw)
    have hdisj' : ∀ w ∈ chosen, w ∉ rest := fun w hw hmr => hdisj w hw (List.mem_cons_of_mem _ hmr)
    have hu_notC : u ∉ chosen := fun hmc => hdisj u hmc List.mem_cons_self
    have hcard := countP_in_list_add K chosen (u :: rest) hndC hndR hltC hltR hdisj hCinK hcov
    have hne10 : (chosen.length == 10) = false := by
      cases hc : (chosen.length == 10)
      · rfl
      · exfalso; have := beq_iff_eq.mp hc; omega
    unfold dfs3Check at hchk
    simp only [hne10, Bool.false_eq_true, ↓reduceIte] at hchk
    by_cases hprune : chosen.length + countUnblocked (u :: rest) blocked < 9
    · have hrem_le := rem_count_le_unblocked K blocked hblk (u :: rest)
      have hlt9 : cardFin K < 9 := by omega
      exact ⟨by omega, fun h9 => absurd h9 (by omega)⟩
    · -- Not pruned: extract `okTake = true` and `dfs3Check rest chosen mask blocked = true`
      have hok9_t : (if chosen.length == 9 then cap9Masks.contains mask else true) = true := by
        cases h9c : (if chosen.length == 9 then cap9Masks.contains mask else true)
        · simp only [h9c, Bool.not_false, ↓reduceIte] at hchk
          exact Bool.noConfusion hchk
        · rfl
      simp only [hok9_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hprune, Bool.and_eq_true] at hchk
      rcases hchk with ⟨hokTake, hskip⟩
      cases hKu : K ⟨u, hu⟩
      · -- Case `K u = false`: apply IH directly to `rest`, `chosen`, `mask`, `blocked`
        have hcov' : ∀ x : Fin 27, K x = true → x.val ∈ chosen ∨ x.val ∈ rest := by
          intro x hKx
          rcases hcov x hKx with h1 | h2
          · exact Or.inl h1
          · rcases List.mem_cons.mp h2 with heq | h3
            · exfalso
              have hxe : x = ⟨u, hu⟩ := Fin.ext heq
              rw [hxe, hKu] at hKx; exact Bool.noConfusion hKx
            · exact Or.inr h3
        exact ih chosen mask blocked hlen hndC hndR'.2 hltC hltR' hdisj' hCinK hcov' hmask hblk hskip
      · -- Case `K u = true`: `getBit27 blocked u = 0`, so `okTake` recurses with `u :: chosen`!
        have hu_unblk : (getBit27 blocked u == 0) = true := beq_iff_eq.mpr (hblk ⟨u, hu⟩ hKu)
        simp only [hu_unblk, ↓reduceIte] at hokTake
        by_cases hlen9 : chosen.length = 9
        · -- Then `(u :: chosen).length = 10`, so `dfs3Check rest (u :: chosen) ... = false`, contradiction!
          unfold dfs3Check at hokTake
          have h10 : ((u :: chosen).length == 10) = true := by simp [hlen9]
          simp only [h10, ↓reduceIte] at hokTake
          exact Bool.noConfusion hokTake
        · have hlen' : (u :: chosen).length ≤ 9 := by simp; omega
          have hndC' : (u :: chosen).Nodup := List.nodup_cons.mpr ⟨hu_notC, hndC⟩
          have hltC' : ∀ w ∈ u :: chosen, w < 27 := by
            intro w hw; rcases List.mem_cons.mp hw with rfl | hw'; exact hu; exact hltC w hw'
          have hdisj'' : ∀ w ∈ u :: chosen, w ∉ rest := by
            intro w hw; rcases List.mem_cons.mp hw with rfl | hw'; exact hndR'.1; exact hdisj' w hw'
          have hCinK' : ∀ w ∈ u :: chosen, ∀ hw : w < 27, K ⟨w, hw⟩ = true := by
            intro w hw hwl
            rcases List.mem_cons.mp hw with rfl | hw'
            · exact hKu
            · exact hCinK w hw' hwl
          have hcov' : ∀ x : Fin 27, K x = true → x.val ∈ u :: chosen ∨ x.val ∈ rest := by
            intro x hKx
            rcases hcov x hKx with h1 | h2
            · exact Or.inl (List.mem_cons_of_mem _ h1)
            · rcases List.mem_cons.mp h2 with heq | h3
              · exact Or.inl (heq ▸ List.mem_cons_self)
              · exact Or.inr h3
          have hmask' : ∀ x : Fin 27, getBit27 (setBit27 mask u) x.val = if (u :: chosen).contains x.val then 1 else 0 := by
            intro x
            rw [getBit27_setBit27 mask u x.val hu x.isLt]
            by_cases hxu : x.val = u
            · simp only [hxu, ↓reduceIte, List.contains_cons, beq_self_eq_true, Bool.true_or]
            · have hne : (x.val == u) = false := beq_false_of_ne hxu
              simp only [hxu, ↓reduceIte, List.contains_cons, hne, Bool.false_or, hmask x]
          have hblk' : ∀ x : Fin 27, K x = true → getBit27 (blockWith chosen u blocked) x.val = 0 :=
            getBit27_blockWith K hCap u hu hKu chosen blocked
              (fun w hw => ⟨hltC w hw, fun hwu => hu_notC (hwu ▸ hw), hCinK w hw (hltC w hw)⟩) hblk
          exact ih (u :: chosen) (setBit27 mask u) (blockWith chosen u blocked)
            hlen' hndC' hndR'.2 hltC' hltR' hdisj'' hCinK' hcov' hmask' hblk' hokTake

/-! ## Section 4: Affine Frame Normalization -> `cap3_le_9` and `cap3_unique_Q9` -/

theorem lin3_add_third (p0 d1 d2 d3 : Fin 27) (a b : Fin 27) :
    add3 p0 (lin3 d1 d2 d3 (third3 a b)) =
      third3 (add3 p0 (lin3 d1 d2 d3 a)) (add3 p0 (lin3 d1 d2 d3 b)) := by
  apply decode3_ext; intro k
  apply Fin.ext
  have hlin : ∀ c0 c1 c2 u : Fin 27, ∀ j : Fin 3,
      (decode3 (lin3 c0 c1 c2 u) j).val =
      ((u.val % 3) * (decode3 c0 j).val + ((u.val / 3) % 3) * (decode3 c1 j).val +
       ((u.val / 9) % 3) * (decode3 c2 j).val) % 3 := by
    intro c0 c1 c2 u j
    have : decode3 (lin3 c0 c1 c2 u) j =
        decode3 (add3 (smul3 ⟨u.val % 3, Nat.mod_lt _ (by decide)⟩ c0)
                  (add3 (smul3 ⟨(u.val / 3) % 3, Nat.mod_lt _ (by decide)⟩ c1)
                        (smul3 ⟨(u.val / 9) % 3, Nat.mod_lt _ (by decide)⟩ c2))) j := rfl
    rw [this]
    simp only [decode3_add3, decode3_smul3]
    omega
  simp only [decode3_add3, decode3_third3, hlin]
  have ha0 : (third3 a b).val % 3 = (3 - (a.val % 3 + b.val % 3) % 3) % 3 := by
    simpa [decode3] using decode3_third3 a b ⟨0, by decide⟩
  have ha1 : ((third3 a b).val / 3) % 3 = (3 - ((a.val / 3) % 3 + (b.val / 3) % 3) % 3) % 3 := by
    simpa [decode3] using decode3_third3 a b ⟨1, by decide⟩
  have ha2 : ((third3 a b).val / 9) % 3 = (3 - ((a.val / 9) % 3 + (b.val / 9) % 3) % 3) % 3 := by
    simpa [decode3] using decode3_third3 a b ⟨2, by decide⟩
  rw [ha0, ha1, ha2]
  have hscalar : ∀ c u v : Fin 3,
      (((3 - (u.val + v.val) % 3) % 3) * c.val) % 3 = (3 - (u.val * c.val + v.val * c.val) % 3) % 3 := by decide
  have h1 := hscalar (decode3 d1 k) ⟨a.val % 3, Nat.mod_lt _ (by decide)⟩ ⟨b.val % 3, Nat.mod_lt _ (by decide)⟩
  have h2 := hscalar (decode3 d2 k) ⟨(a.val / 3) % 3, Nat.mod_lt _ (by decide)⟩ ⟨(b.val / 3) % 3, Nat.mod_lt _ (by decide)⟩
  have h3 := hscalar (decode3 d3 k) ⟨(a.val / 9) % 3, Nat.mod_lt _ (by decide)⟩ ⟨(b.val / 9) % 3, Nat.mod_lt _ (by decide)⟩
  have hmod3 : ∀ r x1 x2 x3 : Nat,
      (r + (x1 + x2 + x3) % 3) % 3 = (r + x1 % 3 + x2 % 3 + x3 % 3) % 3 := by omega
  rw [hmod3, h1, h2, h3]
  have hfin : ∀ r a1 b1 a2 b2 a3 b3 : Nat,
      (r + (3 - (a1 + b1) % 3) % 3 + (3 - (a2 + b2) % 3) % 3 + (3 - (a3 + b3) % 3) % 3) % 3 =
      (3 - ((r + (a1 + a2 + a3) % 3) % 3 + (r + (b1 + b2 + b3) % 3) % 3) % 3) % 3 := by
    intro r a1 b1 a2 b2 a3 b3
    have h2 : ∀ x : Nat, (3 - x % 3) % 3 = (2 * x) % 3 := by omega
    rw [h2, h2, h2, h2]
    have ha : ∀ w x y z : Nat, (w + x % 3 + y % 3 + z % 3) % 3 = (w + x + y + z) % 3 := by omega
    have hb : ∀ x y : Nat, (2 * (x % 3 + y % 3)) % 3 = (2 * (x + y)) % 3 := by omega
    have hc : ∀ w x y z : Nat, (2 * (w + x % 3 + (y + z % 3))) % 3 = (2 * (w + x + (y + z))) % 3 := by omega
    rw [ha, hb, hc]
    omega
  exact hfin (decode3 p0 k).val
    ((a.val % 3) * (decode3 d1 k).val) ((b.val % 3) * (decode3 d1 k).val)
    (((a.val / 3) % 3) * (decode3 d2 k).val) (((b.val / 3) % 3) * (decode3 d2 k).val)
    (((a.val / 9) % 3) * (decode3 d3 k).val) (((b.val / 9) % 3) * (decode3 d3 k).val)

theorem lin3_comp (a0 a1 a2 c0 c1 c2 u : Fin 27) :
    lin3 c0 c1 c2 (lin3 a0 a1 a2 u) =
      lin3 (lin3 c0 c1 c2 a0) (lin3 c0 c1 c2 a1) (lin3 c0 c1 c2 a2) u := by
  apply decode3_ext; intro k
  apply Fin.ext
  have hlin : ∀ x0 x1 x2 v : Fin 27, ∀ j : Fin 3,
      (decode3 (lin3 x0 x1 x2 v) j).val =
      ((v.val % 3) * (decode3 x0 j).val + ((v.val / 3) % 3) * (decode3 x1 j).val +
       ((v.val / 9) % 3) * (decode3 x2 j).val) % 3 := by
    intro x0 x1 x2 v j
    have : decode3 (lin3 x0 x1 x2 v) j =
        decode3 (add3 (smul3 ⟨v.val % 3, Nat.mod_lt _ (by decide)⟩ x0)
                  (add3 (smul3 ⟨(v.val / 3) % 3, Nat.mod_lt _ (by decide)⟩ x1)
                        (smul3 ⟨(v.val / 9) % 3, Nat.mod_lt _ (by decide)⟩ x2))) j := rfl
    rw [this]; simp only [decode3_add3, decode3_smul3]; omega
  rw [hlin, hlin, hlin, hlin, hlin]
  have hd0 : (lin3 a0 a1 a2 u).val % 3 = (decode3 (lin3 a0 a1 a2 u) ⟨0, by decide⟩).val := rfl
  have hd1 : ((lin3 a0 a1 a2 u).val / 3) % 3 = (decode3 (lin3 a0 a1 a2 u) ⟨1, by decide⟩).val := rfl
  have hd2 : ((lin3 a0 a1 a2 u).val / 9) % 3 = (decode3 (lin3 a0 a1 a2 u) ⟨2, by decide⟩).val := rfl
  rw [hd0, hd1, hd2, hlin, hlin, hlin]
  have ha0 : ∀ v : Fin 27, (decode3 v ⟨0, by decide⟩).val = v.val % 3 := fun _ => rfl
  have ha1 : ∀ v : Fin 27, (decode3 v ⟨1, by decide⟩).val = (v.val / 3) % 3 := fun _ => rfl
  have ha2 : ∀ v : Fin 27, (decode3 v ⟨2, by decide⟩).val = (v.val / 9) % 3 := fun _ => rfl
  simp only [ha0, ha1, ha2]
  -- Now both sides are pure polynomial identities mod 3!
  have hpoly : ∀ u0 u1 u2 a00 a01 a02 a10 a11 a12 a20 a21 a22 y0 y1 y2 : Nat,
      (((u0 * a00 + u1 * a10 + u2 * a20) % 3) * y0 +
       ((u0 * a01 + u1 * a11 + u2 * a21) % 3) * y1 +
       ((u0 * a02 + u1 * a12 + u2 * a22) % 3) * y2) % 3 =
      (u0 * ((a00 * y0 + a01 * y1 + a02 * y2) % 3) +
       u1 * ((a10 * y0 + a11 * y1 + a12 * y2) % 3) +
       u2 * ((a20 * y0 + a21 * y1 + a22 * y2) % 3)) % 3 := by
    intro u0 u1 u2 a00 a01 a02 a10 a11 a12 a20 a21 a22 y0 y1 y2
    have hmulm : ∀ p q : Nat, (p % 3 * q) % 3 = (p * q) % 3 := fun p q => by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hmulm2 : ∀ p q : Nat, (p * (q % 3)) % 3 = (p * q) % 3 := fun p q => by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hadd3m : ∀ x y z : Nat, (x + y + z) % 3 = (x % 3 + y % 3 + z % 3) % 3 := by omega
    rw [hadd3m, hmulm, hmulm, hmulm, ← hadd3m]
    symm
    rw [hadd3m, hmulm2, hmulm2, hmulm2, ← hadd3m]
    congr 1
    have h1 : ∀ a b c y : Nat, (a + b + c) * y = a * y + b * y + c * y := fun a b c y => by
      rw [Nat.add_mul, Nat.add_mul]
    have h2 : ∀ u a b c : Nat, u * (a + b + c) = u * a + u * b + u * c := fun u a b c => by
      rw [Nat.mul_add, Nat.mul_add]
    rw [h1, h1, h1, h2, h2, h2]
    simp only [Nat.mul_assoc]
    omega
  exact hpoly (u.val % 3) ((u.val / 3) % 3) ((u.val / 9) % 3)
    (a0.val % 3) ((a0.val / 3) % 3) ((a0.val / 9) % 3)
    (a1.val % 3) ((a1.val / 3) % 3) ((a1.val / 9) % 3)
    (a2.val % 3) ((a2.val / 3) % 3) ((a2.val / 9) % 3)
    (decode3 c0 k).val (decode3 c1 k).val (decode3 c2 k).val

/-- Constructive surjectivity / inverse of an injective function `f : Fin 27 → Fin 27` (zero `Classical.choice`!). -/
def fin27Inv (f : Fin 27 → Fin 27) (y : Fin 27) : Fin 27 :=
  match (List.finRange 27).find? (fun x => f x == y) with
  | some x => x
  | none => 0

theorem fin27_bij_of_inj (f : Fin 27 → Fin 27) (hinj : ∀ x y, f x = f y → x = y) :
    (∀ y, f (fin27Inv f y) = y) ∧ (∀ x, fin27Inv f (f x) = x) := by
  have hnd : ((List.finRange 27).map f).Nodup := nodup_map_inj hinj _ (List.nodup_finRange 27)
  have hlen : ((List.finRange 27).map f).length = (List.finRange 27).length := List.length_map _
  have hsurj : ∀ y : Fin 27, ∃ x : Fin 27, f x = y := by
    intro y
    cases hfind_any : (List.finRange 27).any (fun x => f x == y)
    · exfalso
      have hnotmem : y ∉ (List.finRange 27).map f := by
        intro hm; rcases List.mem_map.mp hm with ⟨x, _, hfx⟩
        have ht : (List.finRange 27).any (fun x => f x == y) = true :=
          List.any_eq_true.mpr ⟨x, List.mem_finRange x, beq_iff_eq.mpr hfx⟩
        rw [hfind_any] at ht; exact Bool.noConfusion ht
      have hc : cardFin (fun z => ((List.finRange 27).map f).contains z) ≤
                cardFin (fun z => if z == y then false else true) := by
        apply cardFin_mono; intro z hz
        have hzm := List.contains_iff_mem.mp hz
        have hne : (z == y) = false := beq_false_of_ne (fun heq => hnotmem (heq ▸ hzm))
        simp [hne]
      have h1 : cardFin (fun z => ((List.finRange 27).map f).contains z) = 27 := by
        have haux : ∀ l : List (Fin 27), l.Nodup → cardFin (fun z => l.contains z) = l.length := by
          intro l
          induction l with
          | nil =>
            intro _; unfold cardFin
            have : (List.finRange 27).countP (fun _ => false) = 0 := by decide
            exact this
          | cons a as ih =>
            intro hndl
            rw [List.nodup_cons] at hndl
            have hstep : cardFin (fun z => (a :: as).contains z) = cardFin (fun z => as.contains z) + 1 := by
              have hrem := cardFin_remove_one (fun z => (a :: as).contains z) a
                (by simp only [List.contains_cons, beq_self_eq_true, Bool.true_or])
              have heq : (fun z => if z == a then false else (a :: as).contains z) = (fun z => as.contains z) := by
                funext z
                by_cases hza : z = a
                · subst hza
                  have hnf : as.contains z = false := by
                    cases hc : as.contains z; rfl; exact False.elim (hndl.1 (List.contains_iff_mem.mp hc))
                  simp only [beq_self_eq_true, ↓reduceIte, hnf]
                · have hneb : (z == a) = false := beq_false_of_ne hza
                  simp only [hneb, Bool.false_eq_true, ↓reduceIte, List.contains_cons, Bool.false_or]
              rw [heq] at hrem; exact hrem.symm
            rw [hstep, ih hndl.2, List.length_cons]
        rw [haux _ hnd, List.length_map, List.length_finRange]
      have h2 : cardFin (fun z => if z == y then false else true) + 1 = 27 := by
        have := cardFin_remove_one (fun _ : Fin 27 => true) y rfl
        have h27 : cardFin (fun _ : Fin 27 => true) = 27 := by decide
        omega
      omega
    · rcases List.any_eq_true.mp hfind_any with ⟨x, _, hfx⟩
      exact ⟨x, beq_iff_eq.mp hfx⟩
  have hright : ∀ y, f (fin27Inv f y) = y := by
    intro y
    unfold fin27Inv
    cases hfind : (List.finRange 27).find? (fun x => f x == y) with
    | some x =>
      simp only
      have hfx : (f x == y) = true := List.find?_some (p := fun z => f z == y) hfind
      exact beq_iff_eq.mp hfx
    | none =>
      exfalso
      obtain ⟨x, hx⟩ := hsurj y
      have hff := List.find?_eq_none.mp hfind x (List.mem_finRange x)
      exact hff (beq_iff_eq.mpr hx)
  refine ⟨hright, fun x => hinj _ _ (hright (f x))⟩

/-- Every cap `K ⊆ F_3^3` with `|K| ≥ 5` contains an affine frame `(p0, p1, p2, p3)`! -/
theorem cap3_exists_frame (K : Fin 27 → Bool) (hCap : IsCap3 K) (h5 : 5 ≤ cardFin K) :
    ∃ p0 d1 d2 d3 : Fin 27,
      (∀ a b : Fin 27, add3 p0 (lin3 d1 d2 d3 a) = add3 p0 (lin3 d1 d2 d3 b) → a = b) ∧
      K p0 = true ∧ K (add3 p0 d1) = true ∧ K (add3 p0 d2) = true ∧ K (add3 p0 d3) = true := by
  obtain ⟨p0, hp0⟩ := cardFin_exists_of_pos (by omega : 0 < cardFin K)
  have h1 : cardFin (fun x => x == p0) = 1 := by
    have hrem := cardFin_remove_one (fun x : Fin 27 => x == p0) p0 (beq_self_eq_true p0)
    have h0 : cardFin (fun x : Fin 27 => if x == p0 then false else x == p0) = 0 := by
      have : (fun x : Fin 27 => if x == p0 then false else x == p0) = (fun _ => false) := by
        funext x; cases (x == p0) <;> rfl
      rw [this]; decide
    omega
  obtain ⟨p1, hp1, hne10⟩ := cardFin_exists_not_in (by omega : cardFin (fun x => x == p0) < cardFin K)
  have h01 : p0 ≠ p1 := fun heq => by subst heq; simp at hne10
  let d1 := sub3 p1 p0
  -- Line `L = {p0, p1, third3 p0 p1}` has at most 3 points, so `cardFin (in L) ≤ 3 < 5 ≤ cardFin K`!
  let inLine (x : Fin 27) : Bool := (x == p0) || (x == p1) || (x == third3 p0 p1)
  have hline_le : cardFin inLine ≤ 3 := by
    have hle : cardFin inLine ≤ cardFin (fun x => x == p0) + cardFin (fun x => x == p1) + cardFin (fun x => x == third3 p0 p1) := by
      unfold cardFin inLine
      generalize List.finRange 27 = l
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.countP_cons]
        cases (x == p0) <;> cases (x == p1) <;> cases (x == third3 p0 p1) <;> simp <;> omega
    have h1a : ∀ q : Fin 27, cardFin (fun x => x == q) = 1 := by
      intro q
      have hrem := cardFin_remove_one (fun x : Fin 27 => x == q) q (beq_self_eq_true q)
      have h0 : cardFin (fun x : Fin 27 => if x == q then false else x == q) = 0 := by
        have : (fun x : Fin 27 => if x == q then false else x == q) = (fun _ => false) := by
          funext x; cases (x == q) <;> rfl
        rw [this]; decide
      omega
    rw [h1a p0, h1a p1, h1a (third3 p0 p1)] at hle; omega
  obtain ⟨p2, hp2, h2notL⟩ := cardFin_exists_not_in (by omega : cardFin inLine < cardFin K)
  have h2out : ∀ t : Fin 3, p2 ≠ add3 p0 (smul3 t d1) := by
    intro t ht
    have hcases : t = 0 ∨ t = 1 ∨ t = 2 := by
      rcases t with ⟨tv, htv⟩
      have : tv = 0 ∨ tv = 1 ∨ tv = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have hmemL : inLine p2 = true := by
      rcases hcases with rfl | rfl | rfl
      · have heq : add3 p0 (smul3 0 d1) = p0 := by
          apply decode3_ext; intro k; apply Fin.ext
          simp only [decode3_add3, decode3_smul3]; have := (decode3 p0 k).isLt; omega
        rw [heq] at ht; simp [inLine, ht]
      · have heq : add3 p0 (smul3 1 d1) = p1 := by
          apply decode3_ext; intro k; apply Fin.ext
          simp only [d1, decode3_add3, decode3_smul3, decode3_sub3]
          have := (decode3 p0 k).isLt; have := (decode3 p1 k).isLt; omega
        rw [heq] at ht; simp [inLine, ht]
      · have heq : add3 p0 (smul3 2 d1) = third3 p0 p1 := by
          apply decode3_ext; intro k; apply Fin.ext
          simp only [d1, decode3_add3, decode3_smul3, decode3_sub3, decode3_third3]
          have := (decode3 p0 k).isLt; have := (decode3 p1 k).isLt; omega
        rw [heq] at ht; simp [inLine, ht]
    rw [hmemL] at h2notL; exact Bool.noConfusion h2notL
  let d2 := sub3 p2 p0
  -- Plane `emb : Fin 9 → Fin 27` contains `≤ 4` points of `K` by `cap3_plane_le_4`!
  let emb (ij : Fin 9) : Fin 27 :=
    add3 p0 (add3 (smul3 ⟨ij.val % 3, Nat.mod_lt _ (by decide)⟩ d1)
                  (smul3 ⟨ij.val / 3, by have := ij.isLt; omega⟩ d2))
  let inPlaneK (x : Fin 27) : Bool := K x && (List.finRange 9).any (fun ij => emb ij == x)
  have hplane_le4 : cardFin inPlaneK ≤ 4 := by
    have hcap4 := cap3_plane_le_4 K hCap p0 p1 p2 h01 h2out
    -- `cardFin inPlaneK ≤ cardFin (fun ij : Fin 9 => K (emb ij))`
    have hle_emb : cardFin inPlaneK ≤ cardFin (fun ij : Fin 9 => K (emb ij)) := by
      have haux : ∀ (ls : List (Fin 9)),
          cardFin (fun x => K x && ls.any (fun ij => emb ij == x)) ≤ ls.countP (fun ij => K (emb ij)) := by
        intro ls
        induction ls with
        | nil =>
          simp only [List.any_nil, Bool.and_false, List.countP_nil]
          have : cardFin (fun _ : Fin 27 => false) = 0 := by decide
          omega
        | cons ij rest ih =>
          simp only [List.countP_cons]
          cases hKij : K (emb ij)
          · have hsame : (fun x => K x && (ij :: rest).any (fun j => emb j == x)) =
                         (fun x => K x && rest.any (fun j => emb j == x)) := by
              funext x
              by_cases hx : emb ij = x
              · subst hx; simp [hKij]
              · have hne : (emb ij == x) = false := beq_false_of_ne hx
                simp [List.any_cons, hne]
            rw [hsame]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact ih
          · have hdiff : cardFin (fun x => K x && (ij :: rest).any (fun j => emb j == x)) ≤
                         cardFin (fun x => K x && rest.any (fun j => emb j == x)) + 1 := by
              have hle1 : cardFin (fun x => K x && (ij :: rest).any (fun j => emb j == x)) ≤
                          cardFin (fun x => if x == emb ij then false else K x && (ij :: rest).any (fun j => emb j == x)) + 1 := by
                cases hc : (K (emb ij) && (ij :: rest).any (fun j => emb j == emb ij))
                · have hsame : (fun x => if x == emb ij then false else K x && (ij :: rest).any (fun j => emb j == x)) =
                               (fun x => K x && (ij :: rest).any (fun j => emb j == x)) := by
                    funext x
                    by_cases hx : x = emb ij
                    · subst hx; simp only [beq_self_eq_true, ↓reduceIte, hc]
                    · simp only [beq_false_of_ne hx, Bool.false_eq_true, ↓reduceIte]
                  rw [hsame]; omega
                · have hrem := cardFin_remove_one (fun x => K x && (ij :: rest).any (fun j => emb j == x)) (emb ij) hc
                  omega
              have hmono : cardFin (fun x => if x == emb ij then false else K x && (ij :: rest).any (fun j => emb j == x)) ≤
                           cardFin (fun x => K x && rest.any (fun j => emb j == x)) := by
                apply cardFin_mono; intro x hx
                by_cases hxe : x = emb ij
                · subst hxe; simp at hx
                · have hne1 : (x == emb ij) = false := beq_false_of_ne hxe
                  have hne2 : (emb ij == x) = false := beq_false_of_ne (fun h => hxe h.symm)
                  simp only [hne1, Bool.false_eq_true, ↓reduceIte, List.any_cons, hne2, Bool.false_or] at hx
                  exact hx
              omega
            simp only [↓reduceIte]; omega
      exact haux (List.finRange 9)
    exact Nat.le_trans hle_emb hcap4
  obtain ⟨p3, hp3, h3notP⟩ := cardFin_exists_not_in (by omega : cardFin inPlaneK < cardFin K)
  have h3out : ∀ s t : Fin 3, p3 ≠ add3 p0 (add3 (smul3 s d1) (smul3 t d2)) := by
    intro s t hst
    let ij : Fin 9 := ⟨s.val + 3 * t.val, by have := s.isLt; have := t.isLt; omega⟩
    have hij : emb ij = p3 := by
      have hs : ij.val % 3 = s.val := by have := s.isLt; simp [ij]
      have ht : ij.val / 3 = t.val := by have := s.isLt; simp [ij]; omega
      have hse : (⟨ij.val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = s := Fin.ext hs
      have hte : (⟨ij.val / 3, by have := ij.isLt; omega⟩ : Fin 3) = t := Fin.ext ht
      simp only [emb, hse, hte]; exact hst.symm
    have hmem : inPlaneK p3 = true := by
      simp only [inPlaneK, hp3, Bool.true_and]
      exact List.any_eq_true.mpr ⟨ij, List.mem_finRange ij, beq_iff_eq.mpr hij⟩
    rw [hmem] at h3notP; exact Bool.noConfusion h3notP
  let d3 := sub3 p3 p0
  refine ⟨p0, d1, d2, d3, ?_, hp0, ?_, ?_, ?_⟩
  · -- Prove injectivity of `a ↦ p0 + lin3 d1 d2 d3 a`
    intro a b hab
    have hlin_eq : lin3 d1 d2 d3 a = lin3 d1 d2 d3 b := by
      apply decode3_ext; intro k; apply Fin.ext
      have hk := congrArg (fun z => (decode3 z k).val) hab
      simp only [decode3_add3] at hk
      have := (decode3 p0 k).isLt
      have := (decode3 (lin3 d1 d2 d3 a) k).isLt
      have := (decode3 (lin3 d1 d2 d3 b) k).isLt
      omega
    have hdiff0 : lin3 d1 d2 d3 (sub3 a b) = 0 := by
      apply decode3_ext; intro k; apply Fin.ext
      have hk := congrArg (fun z => (decode3 z k).val) hlin_eq
      have hlinC : ∀ v : Fin 27, (decode3 (lin3 d1 d2 d3 v) k).val =
          ((v.val % 3) * (decode3 d1 k).val + ((v.val / 3) % 3) * (decode3 d2 k).val +
           ((v.val / 9) % 3) * (decode3 d3 k).val) % 3 := by
        intro v
        have : decode3 (lin3 d1 d2 d3 v) k =
            decode3 (add3 (smul3 ⟨v.val % 3, Nat.mod_lt _ (by decide)⟩ d1)
                      (add3 (smul3 ⟨(v.val / 3) % 3, Nat.mod_lt _ (by decide)⟩ d2)
                            (smul3 ⟨(v.val / 9) % 3, Nat.mod_lt _ (by decide)⟩ d3))) k := rfl
        rw [this]; simp only [decode3_add3, decode3_smul3]; omega
      rw [hlinC, hlinC] at hk
      rw [hlinC, decode3_zero]
      have hs0 : (sub3 a b).val % 3 = (a.val % 3 + (3 - b.val % 3) % 3) % 3 := by
        simpa [decode3] using decode3_sub3 a b ⟨0, by decide⟩
      have hs1 : ((sub3 a b).val / 3) % 3 = ((a.val / 3) % 3 + (3 - (b.val / 3) % 3) % 3) % 3 := by
        simpa [decode3] using decode3_sub3 a b ⟨1, by decide⟩
      have hs2 : ((sub3 a b).val / 9) % 3 = ((a.val / 9) % 3 + (3 - (b.val / 9) % 3) % 3) % 3 := by
        simpa [decode3] using decode3_sub3 a b ⟨2, by decide⟩
      rw [hs0, hs1, hs2]
      have hmod_sub : ∀ x0 y0 x1 y1 x2 y2 c0 c1 c2 : Nat,
          (x0 * c0 + x1 * c1 + x2 * c2) % 3 = (y0 * c0 + y1 * c1 + y2 * c2) % 3 →
          (((x0 + (3 - y0 % 3) % 3) % 3) * c0 + ((x1 + (3 - y1 % 3) % 3) % 3) * c1 +
           ((x2 + (3 - y2 % 3) % 3) % 3) * c2) % 3 = 0 := by
        intro x0 y0 x1 y1 x2 y2 c0 c1 c2 heq
        have h1 : ∀ x y c : Nat, (((x + (3 - y % 3) % 3) % 3) * c) % 3 = (x * c + 2 * (y * c)) % 3 := by
          intro x y c
          have hxr : (x + (3 - y % 3) % 3) % 3 = (x + 2 * y) % 3 := by omega
          rw [hxr, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.add_mul, Nat.mul_assoc]
        have ha : ∀ p q r : Nat, (p + q + r) % 3 = (p % 3 + q % 3 + r % 3) % 3 := by omega
        rw [ha, h1, h1, h1]; omega
      simpa [Nat.mod_mod] using hmod_sub (a.val % 3) (b.val % 3) ((a.val / 3) % 3) ((b.val / 3) % 3)
        ((a.val / 9) % 3) ((b.val / 9) % 3) (decode3 d1 k).val (decode3 d2 k).val (decode3 d3 k).val hk
    let u := sub3 a b
    let u0 : Fin 3 := ⟨u.val % 3, Nat.mod_lt _ (by decide)⟩
    let u1 : Fin 3 := ⟨(u.val / 3) % 3, Nat.mod_lt _ (by decide)⟩
    let u2 : Fin 3 := ⟨(u.val / 9) % 3, Nat.mod_lt _ (by decide)⟩
    -- Prove `u2 = 0`, then `u1 = 0`, then `u0 = 0`, hence `u = 0`, hence `a = b`!
    have hneg_mul : ∀ s x : Fin 3, ((3 - s.val) % 3 * x.val) % 3 = (2 * (s.val * x.val)) % 3 := by decide
    have hsolve_1 : ∀ p0 p3 a b : Nat, p0 < 3 → p3 < 3 →
        (a + (b + (1 * ((p3 + (3 - p0) % 3) % 3)) % 3) % 3) % 3 = 0 →
        p3 = (p0 + ((2 * a) % 3 + (2 * b) % 3) % 3) % 3 := by omega
    have hsolve_2 : ∀ p0 p3 a b : Nat, p0 < 3 → p3 < 3 →
        (a + (b + (2 * ((p3 + (3 - p0) % 3) % 3)) % 3) % 3) % 3 = 0 →
        p3 = (p0 + (a % 3 + b % 3) % 3) % 3 := by omega
    have hu2 : u2 = 0 := by
      by_cases hne : u2 = 0
      · exact hne
      · exfalso
        have h12 : u2.val = 1 ∨ u2.val = 2 := by have := u2.isLt; have : u2.val ≠ 0 := fun h => hne (Fin.ext h); omega
        rcases h12 with h21 | h22
        · apply h3out ⟨(3 - u0.val) % 3, Nat.mod_lt _ (by decide)⟩ ⟨(3 - u1.val) % 3, Nat.mod_lt _ (by decide)⟩
          apply decode3_ext; intro k; apply Fin.ext
          have hk := congrArg (fun z => (decode3 z k).val) hdiff0
          have : decode3 (lin3 d1 d2 d3 u) k =
              decode3 (add3 (smul3 u0 d1) (add3 (smul3 u1 d2) (smul3 u2 d3))) k := rfl
          rw [this] at hk
          simp only [decode3_add3, decode3_smul3, decode3_zero, h21, d3, decode3_sub3] at hk ⊢
          rw [hneg_mul u0 (decode3 d1 k), hneg_mul u1 (decode3 d2 k)]
          have hhk : ((u0.val * (decode3 d1 k).val) +
              ((u1.val * (decode3 d2 k).val) + (1 * (((decode3 p3 k).val + (3 - (decode3 p0 k).val) % 3) % 3)) % 3) % 3) % 3 = 0 := by
            have := hk; omega
          exact hsolve_1 (decode3 p0 k).val (decode3 p3 k).val (u0.val * (decode3 d1 k).val) (u1.val * (decode3 d2 k).val)
            (decode3 p0 k).isLt (decode3 p3 k).isLt hhk
        · apply h3out u0 u1
          apply decode3_ext; intro k; apply Fin.ext
          have hk := congrArg (fun z => (decode3 z k).val) hdiff0
          have : decode3 (lin3 d1 d2 d3 u) k =
              decode3 (add3 (smul3 u0 d1) (add3 (smul3 u1 d2) (smul3 u2 d3))) k := rfl
          rw [this] at hk
          simp only [decode3_add3, decode3_smul3, decode3_zero, h22, d3, decode3_sub3] at hk ⊢
          have hhk : ((u0.val * (decode3 d1 k).val) +
              ((u1.val * (decode3 d2 k).val) + (2 * (((decode3 p3 k).val + (3 - (decode3 p0 k).val) % 3) % 3)) % 3) % 3) % 3 = 0 := by
            have := hk; omega
          exact hsolve_2 (decode3 p0 k).val (decode3 p3 k).val (u0.val * (decode3 d1 k).val) (u1.val * (decode3 d2 k).val)
            (decode3 p0 k).isLt (decode3 p3 k).isLt hhk
    have hu1 : u1 = 0 := by
      by_cases hne : u1 = 0
      · exact hne
      · exfalso
        have h12 : u1.val = 1 ∨ u1.val = 2 := by have := u1.isLt; have : u1.val ≠ 0 := fun h => hne (Fin.ext h); omega
        rcases h12 with h11 | h12'
        · apply h2out ⟨(3 - u0.val) % 3, Nat.mod_lt _ (by decide)⟩
          apply decode3_ext; intro k; apply Fin.ext
          have hk := congrArg (fun z => (decode3 z k).val) hdiff0
          have : decode3 (lin3 d1 d2 d3 u) k =
              decode3 (add3 (smul3 u0 d1) (add3 (smul3 u1 d2) (smul3 u2 d3))) k := rfl
          rw [this, hu2] at hk
          simp only [decode3_add3, decode3_smul3, decode3_zero, h11, d2, decode3_sub3] at hk ⊢
          rw [hneg_mul u0 (decode3 d1 k)]
          have h1 : ∀ p0 p2 a : Nat, p0 < 3 → p2 < 3 →
              (a % 3 + ((1 * ((p2 + (3 - p0) % 3) % 3)) % 3 + 0) % 3) % 3 = 0 →
              p2 = (p0 + (2 * a) % 3) % 3 := by omega
          exact h1 (decode3 p0 k).val (decode3 p2 k).val (u0.val * (decode3 d1 k).val)
            (decode3 p0 k).isLt (decode3 p2 k).isLt (by simpa using hk)
        · apply h2out u0
          apply decode3_ext; intro k; apply Fin.ext
          have hk := congrArg (fun z => (decode3 z k).val) hdiff0
          have : decode3 (lin3 d1 d2 d3 u) k =
              decode3 (add3 (smul3 u0 d1) (add3 (smul3 u1 d2) (smul3 u2 d3))) k := rfl
          rw [this, hu2] at hk
          simp only [decode3_add3, decode3_smul3, decode3_zero, h12', d2, decode3_sub3] at hk ⊢
          have h2 : ∀ p0 p2 a : Nat, p0 < 3 → p2 < 3 →
              (a % 3 + ((2 * ((p2 + (3 - p0) % 3) % 3)) % 3 + 0) % 3) % 3 = 0 →
              p2 = (p0 + a % 3) % 3 := by omega
          exact h2 (decode3 p0 k).val (decode3 p2 k).val (u0.val * (decode3 d1 k).val)
            (decode3 p0 k).isLt (decode3 p2 k).isLt (by simpa using hk)
    have hu0 : u0 = 0 := by
      by_cases hne : u0 = 0
      · exact hne
      · exfalso
        have h12 : u0.val = 1 ∨ u0.val = 2 := by have := u0.isLt; have : u0.val ≠ 0 := fun h => hne (Fin.ext h); omega
        apply h01
        apply decode3_ext; intro k; apply Fin.ext
        have hk := congrArg (fun z => (decode3 z k).val) hdiff0
        have : decode3 (lin3 d1 d2 d3 u) k =
            decode3 (add3 (smul3 u0 d1) (add3 (smul3 u1 d2) (smul3 u2 d3))) k := rfl
        rw [this, hu1, hu2] at hk
        simp only [decode3_add3, decode3_smul3, decode3_zero, d1, decode3_sub3] at hk ⊢
        have := (decode3 p0 k).isLt; have := (decode3 p1 k).isLt
        rcases h12 with h01' | h02'
        · rw [h01'] at hk; simp at hk; omega
        · rw [h02'] at hk; simp at hk; omega
    have hu0v : u.val % 3 = 0 := congrArg Fin.val hu0
    have hu1v : (u.val / 3) % 3 = 0 := congrArg Fin.val hu1
    have hu2v : (u.val / 9) % 3 = 0 := congrArg Fin.val hu2
    have hu_zero : u = 0 := Fin.ext (by have := u.isLt; omega)
    apply decode3_ext; intro k; apply Fin.ext
    have hk := congrArg (fun z => (decode3 z k).val) hu_zero
    simp only [u, decode3_sub3, decode3_zero] at hk
    have := (decode3 a k).isLt; have := (decode3 b k).isLt; omega
  · have h1 : add3 p0 d1 = p1 := by
      apply decode3_ext; intro k; apply Fin.ext
      simp only [d1, decode3_add3, decode3_sub3]
      have := (decode3 p0 k).isLt; have := (decode3 p1 k).isLt; omega
    rwa [h1]
  · have h2 : add3 p0 d2 = p2 := by
      apply decode3_ext; intro k; apply Fin.ext
      simp only [d2, decode3_add3, decode3_sub3]
      have := (decode3 p0 k).isLt; have := (decode3 p2 k).isLt; omega
    rwa [h2]
  · have h3 : add3 p0 d3 = p3 := by
      apply decode3_ext; intro k; apply Fin.ext
      simp only [d3, decode3_add3, decode3_sub3]
      have := (decode3 p0 k).isLt; have := (decode3 p3 k).isLt; omega
    rwa [h3]

/-- **Theorem 2a (`M(3, 3) = 9`):** Every cap set in `F_3^3` has cardinality at most `9`,
    and if `|K| = 9`, then `K` is `AGL(3, 3)`-equivalent to the canonical elliptic quadric `Q_9`! -/
theorem cap3_le_9_and_unique (K : Fin 27 → Bool) (hCap : IsCap3 K) :
    cardFin K ≤ 9 ∧
    (cardFin K = 9 → ∃ p0 c0 c1 c2 : Fin 27,
      (∀ x y : Fin 27, add3 p0 (lin3 c0 c1 c2 x) = add3 p0 (lin3 c0 c1 c2 y) → x = y) ∧
      (∀ u : Fin 27, K (add3 p0 (lin3 c0 c1 c2 u)) = Q9Bool u)) := by
  by_cases h5 : 5 ≤ cardFin K
  · obtain ⟨p0, d1, d2, d3, hinj, hK0, hK1, hK2, hK3⟩ := cap3_exists_frame K hCap h5
    let φ (u : Fin 27) : Fin 27 := add3 p0 (lin3 d1 d2 d3 u)
    have hbij := fin27_bij_of_inj φ hinj
    let K' (u : Fin 27) : Bool := K (φ u)
    have hcard' : cardFin K' = cardFin K := countP_bij φ (fin27Inv φ) hbij.1 hbij.2 K
    have hCap' : IsCap3 K' := by
      intro a b hne ha hb
      have hne' : φ a ≠ φ b := fun h => hne (hinj a b h)
      have h3 : φ (third3 a b) = third3 (φ a) (φ b) := lin3_add_third p0 d1 d2 d3 a b
      simp only [K', h3]
      exact hCap (φ a) (φ b) hne' ha hb
    have hφ0 : φ 0 = p0 := by
      have hlin0 : lin3 d1 d2 d3 0 = 0 := by
        apply decode3_ext; intro j; apply Fin.ext
        have : decode3 (lin3 d1 d2 d3 0) j = decode3 (add3 (smul3 0 d1) (add3 (smul3 0 d2) (smul3 0 d3))) j := rfl
        rw [this]; simp only [decode3_add3, decode3_smul3, decode3_zero, Fin.val_zero]; omega
      apply decode3_ext; intro k; apply Fin.ext
      simp only [φ, hlin0, decode3_add3, decode3_zero]
      have := (decode3 p0 k).isLt; omega
    have hφ1 : φ 1 = add3 p0 d1 := by
      apply decode3_ext; intro k; apply Fin.ext
      have hlin : lin3 d1 d2 d3 1 = d1 := by
        apply decode3_ext; intro j; apply Fin.ext
        have : decode3 (lin3 d1 d2 d3 1) j = decode3 (add3 (smul3 1 d1) (add3 (smul3 0 d2) (smul3 0 d3))) j := rfl
        rw [this]; simp only [decode3_add3, decode3_smul3]; have := (decode3 d1 j).isLt; omega
      simp [φ, hlin]
    have hφ3 : φ 3 = add3 p0 d2 := by
      apply decode3_ext; intro k; apply Fin.ext
      have hlin : lin3 d1 d2 d3 3 = d2 := by
        apply decode3_ext; intro j; apply Fin.ext
        have : decode3 (lin3 d1 d2 d3 3) j = decode3 (add3 (smul3 0 d1) (add3 (smul3 1 d2) (smul3 0 d3))) j := rfl
        rw [this]; simp only [decode3_add3, decode3_smul3]; have := (decode3 d2 j).isLt; omega
      simp [φ, hlin]
    have hφ9 : φ 9 = add3 p0 d3 := by
      apply decode3_ext; intro k; apply Fin.ext
      have hlin : lin3 d1 d2 d3 9 = d3 := by
        apply decode3_ext; intro j; apply Fin.ext
        have : decode3 (lin3 d1 d2 d3 9) j = decode3 (add3 (smul3 0 d1) (add3 (smul3 0 d2) (smul3 1 d3))) j := rfl
        rw [this]; simp only [decode3_add3, decode3_smul3]; have := (decode3 d3 j).isLt; omega
      simp [φ, hlin]
    have hK'0 : K' 0 = true := by simp [K', hφ0, hK0]
    have hK'1 : K' 1 = true := by simp [K', hφ1, hK1]
    have hK'3 : K' 3 = true := by simp [K', hφ3, hK2]
    have hK'9 : K' 9 = true := by simp [K', hφ9, hK3]
    have hK'2 : K' 2 = false := hCap' 0 1 (by decide) hK'0 hK'1
    have hK'6 : K' 6 = false := hCap' 0 3 (by decide) hK'0 hK'3
    have hK'8 : K' 8 = false := hCap' 1 3 (by decide) hK'1 hK'3
    have hK'18 : K' 18 = false := hCap' 0 9 (by decide) hK'0 hK'9
    have hK'20 : K' 20 = false := hCap' 1 9 (by decide) hK'1 hK'9
    have hK'24 : K' 24 = false := hCap' 3 9 (by decide) hK'3 hK'9
    have hcov : ∀ x : Fin 27, K' x = true → x.val ∈ [0, 1, 3, 9] ∨ x.val ∈ rem17 := by
      intro x hKx
      have hchk : ∀ y : Fin 27, y.val ∈ [0, 1, 3, 9] ∨ y.val ∈ rem17 ∨
          y = 2 ∨ y = 6 ∨ y = 8 ∨ y = 18 ∨ y = 20 ∨ y = 24 := by decide
      rcases hchk x with h1 | h2 | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl h1
      · exact Or.inr h2
      · rw [hK'2] at hKx; exact Bool.noConfusion hKx
      · rw [hK'6] at hKx; exact Bool.noConfusion hKx
      · rw [hK'8] at hKx; exact Bool.noConfusion hKx
      · rw [hK'18] at hKx; exact Bool.noConfusion hKx
      · rw [hK'20] at hKx; exact Bool.noConfusion hKx
      · rw [hK'24] at hKx; exact Bool.noConfusion hKx
    have hblk0 : ∀ x : Fin 27, K' x = true → getBit27 18088260 x.val = 0 := by
      intro x hKx
      have hchk : ∀ y : Fin 27, getBit27 18088260 y.val = 0 ∨
          y = 2 ∨ y = 6 ∨ y = 8 ∨ y = 18 ∨ y = 20 ∨ y = 24 := by decide
      rcases hchk x with h0 | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0
      · rw [hK'2] at hKx; exact Bool.noConfusion hKx
      · rw [hK'6] at hKx; exact Bool.noConfusion hKx
      · rw [hK'8] at hKx; exact Bool.noConfusion hKx
      · rw [hK'18] at hKx; exact Bool.noConfusion hKx
      · rw [hK'20] at hKx; exact Bool.noConfusion hKx
      · rw [hK'24] at hKx; exact Bool.noConfusion hKx
    have hCinK0 : ∀ w ∈ ([0, 1, 3, 9] : List Nat), ∀ hw : w < 27, K' ⟨w, hw⟩ = true := by
      intro w hw hwl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact hK'0
      · exact hK'1
      · exact hK'3
      · exact hK'9
    have hres := dfs3Check_sound K' hCap' rem17 [0, 1, 3, 9] 523 18088260
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hCinK0 hcov (by decide) hblk0 dfs3Check_ok
    rw [hcard'] at hres
    refine ⟨hres.1, ?_⟩
    intro h9
    obtain ⟨m, hm_mem, hm_match⟩ := hres.2 h9
    -- Find index `i < 18` with `cap9Masks[i]? = some m`
    have hex_i : ∃ i < 18, (cap9Data i).1 = m := by
      have hall : ∀ x ∈ cap9Masks, ∃ i < 18, (cap9Data i).1 = x := by decide
      exact hall m hm_mem
    obtain ⟨i, hi18, hi_m⟩ := hex_i
    have hci := List.all_eq_true.mp checkCap9Iso_ok i (List.mem_range.mpr hi18)
    dsimp only at hci
    let d := cap9Data i
    have hdm : d.1 = m := hi_m
    have ha0 : d.2.1 < 27 := by
      have : ∀ j < 18, (cap9Data j).2.1 < 27 := by decide
      exact this i hi18
    have ha1 : d.2.2.1 < 27 := by
      have : ∀ j < 18, (cap9Data j).2.2.1 < 27 := by decide
      exact this i hi18
    have ha2 : d.2.2.2.1 < 27 := by
      have : ∀ j < 18, (cap9Data j).2.2.2.1 < 27 := by decide
      exact this i hi18
    have hb0 : d.2.2.2.2.1 < 27 := by
      have : ∀ j < 18, (cap9Data j).2.2.2.2.1 < 27 := by decide
      exact this i hi18
    have hb1 : d.2.2.2.2.2.1 < 27 := by
      have : ∀ j < 18, (cap9Data j).2.2.2.2.2.1 < 27 := by decide
      exact this i hi18
    have hb2 : d.2.2.2.2.2.2 < 27 := by
      have : ∀ j < 18, (cap9Data j).2.2.2.2.2.2 < 27 := by decide
      exact this i hi18
    let b0F : Fin 27 := ⟨d.2.2.2.2.1, hb0⟩
    let b1F : Fin 27 := ⟨d.2.2.2.2.2.1, hb1⟩
    let b2F : Fin 27 := ⟨d.2.2.2.2.2.2, hb2⟩
    let a0F : Fin 27 := ⟨d.2.1, ha0⟩
    let a1F : Fin 27 := ⟨d.2.2.1, ha1⟩
    let a2F : Fin 27 := ⟨d.2.2.2.1, ha2⟩
    have hci_all := (Bool.and_eq_true _ _).mp hci |>.2
    have hinv_ab : ∀ u : Fin 27, lin3 b0F b1F b2F (lin3 a0F a1F a2F u) = u ∧
        lin3 a0F a1F a2F (lin3 b0F b1F b2F u) = u ∧
        getBit27 m u.val = getBit27 Q9Mask (lin3 a0F a1F a2F u).val := by
      intro u
      have hu_chk := List.all_eq_true.mp hci_all u.val (List.mem_range.mpr u.isLt)
      simp only [Bool.and_eq_true, beq_iff_eq] at hu_chk
      rcases hu_chk with ⟨⟨h1, h2⟩, h3⟩
      refine ⟨Fin.ext h1, Fin.ext h2, ?_⟩
      rw [← hdm]; exact h3
    -- Set `c_k := lin3 d1 d2 d3 b_k`, so `φ (lin3 b0F b1F b2F u) = add3 p0 (lin3 c0 c1 c2 u)`!
    let c0 := lin3 d1 d2 d3 b0F
    let c1 := lin3 d1 d2 d3 b1F
    let c2 := lin3 d1 d2 d3 b2F
    refine ⟨p0, c0, c1, c2, ?_, ?_⟩
    · intro x y hxy
      rw [← lin3_comp b0F b1F b2F d1 d2 d3 x, ← lin3_comp b0F b1F b2F d1 d2 d3 y] at hxy
      have h1 := hinj _ _ hxy
      have h2 := congrArg (lin3 a0F a1F a2F) h1
      rwa [(hinv_ab x).2.1, (hinv_ab y).2.1] at h2
    · intro u
      rw [← lin3_comp b0F b1F b2F d1 d2 d3 u]
      let v := lin3 b0F b1F b2F u
      have hv_match := hm_match v
      have hv_iso := (hinv_ab v).2.2
      have hav : lin3 a0F a1F a2F v = u := (hinv_ab u).2.1
      rw [hav] at hv_iso
      have hbits : b2n (K (φ v)) = getBit27 Q9Mask u.val := by
        simpa [K', hv_match] using hv_iso
      unfold Q9Bool
      cases hk : K (φ v)
      · rw [hk] at hbits; simp [b2n] at hbits; rw [← hbits]; rfl
      · rw [hk] at hbits; simp [b2n] at hbits; rw [← hbits]; rfl
  · exact ⟨by omega, fun h9 => absurd h9 (by omega)⟩

theorem cap3_le_9 (K : Fin 27 → Bool) (hCap : IsCap3 K) : cardFin K ≤ 9 :=
  (cap3_le_9_and_unique K hCap).1

theorem cap3_unique_Q9 (K : Fin 27 → Bool) (hCap : IsCap3 K) (h9 : cardFin K = 9) :
    ∃ p0 c0 c1 c2 : Fin 27,
      (∀ x y : Fin 27, add3 p0 (lin3 c0 c1 c2 x) = add3 p0 (lin3 c0 c1 c2 y) → x = y) ∧
      (∀ u : Fin 27, K (add3 p0 (lin3 c0 c1 c2 u)) = Q9Bool u) :=
  (cap3_le_9_and_unique K hCap).2 h9

end TorusCapBridge
