-- SPDX-License-Identifier: Apache-2.0
-- Alexander Stephen Donahue, Independent Researcher, Spokane, Washington
-- ORCID 0009-0006-8168-9648
-- Endpoint lifting with a free leading block. Lean 4.35.0, no library imports.
-- Adapted from 0thernes/erdos-142-atlas (Apache-2.0), lean/Erdos142Core.lean,
-- IntervalMaximum.lean, PrimeBaseSaturation.lean. The generator test is retained.
-- Changes include the variable top, greedy extension, all lengths and radix 45.

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

namespace Endpoint142

def APFreeList (k : Nat) (S : List Nat) : Prop :=
  ∀ a d : Nat, 0 < d → (∀ i < k, a + i * d ∈ S) → False

def IntervalAdmissible (k N : Nat) (S : List Nat) : Prop :=
  S.Nodup ∧ (∀ x ∈ S, x < N) ∧ APFreeList k S

def IsMaximalAPFree (k N : Nat) (A : List Nat) : Prop :=
  IntervalAdmissible k N A ∧
  ∀ x : Nat, x < N → x ∉ A →
    ∃ a d : Nat, 0 < d ∧ ∀ i : Nat, i < k → a + i * d ∈ x :: A

theorem nodup_map_of_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ (l : List α), l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, nodup_map_of_inj hinj xs hxs⟩
    obtain ⟨y, hy, heq⟩ := List.mem_map.mp hm
    exact hx (hinj y x heq ▸ hy)

def CyclicAPFree (k b : Nat) (G : List Nat) : Prop :=
  ∀ a r : Nat, 0 < r → r < b → ¬ (∀ i : Nat, i < k → (a + i * r) % b ∈ G)

def SignedSlotSaturated (k b s : Nat) (G : List Nat) (δ : Nat → Int) : Prop :=
  ∀ r : Nat, r < b → r ∉ G →
    δ r ≠ 0 ∧
    ∀ i : Nat, i < k → i ≠ s →
      0 ≤ (r : Int) + ((i : Int) - (s : Int)) * δ r ∧
      (r : Int) + ((i : Int) - (s : Int)) * δ r < (b : Int) ∧
      ((r : Int) + ((i : Int) - (s : Int)) * δ r).toNat ∈ G

def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && allBelow n f

def anyBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, f => f n || anyBelow n f

theorem allBelow_true_iff (n : Nat) (f : Nat → Bool) :
    allBelow n f = true ↔ ∀ i, i < n → f i = true := by
  induction n with
  | zero => simp only [allBelow, true_iff]; intro i hi; omega
  | succ m ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    constructor
    · intro ⟨hm, hall⟩ i hi
      if h : i = m then subst h; exact hm else exact hall i (by omega)
    · intro hall
      exact ⟨hall m (Nat.lt_succ_self m), fun i hi => hall i (Nat.lt_succ_of_lt hi)⟩

theorem anyBelow_true_iff (n : Nat) (f : Nat → Bool) :
    anyBelow n f = true ↔ ∃ i, i < n ∧ f i = true := by
  induction n with
  | zero => simp only [anyBelow, Bool.false_eq_true, false_iff]; rintro ⟨i, hi, _⟩; omega
  | succ m ih =>
    simp only [anyBelow, Bool.or_eq_true, ih]
    constructor
    · intro h
      rcases h with hm | ⟨i, hi, fi⟩
      · exact ⟨m, Nat.lt_succ_self m, hm⟩
      · exact ⟨i, Nat.lt_succ_of_lt hi, fi⟩
    · rintro ⟨i, hi, fi⟩
      if h : i = m then subst h; exact Or.inl fi else exact Or.inr ⟨i, by omega, fi⟩

def isNodupBool : List Nat → Bool
  | [] => true
  | x :: xs => !xs.elem x && isNodupBool xs

theorem isNodupBool_sound : ∀ l : List Nat, isNodupBool l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [isNodupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, isNodupBool_sound xs h.2⟩
    have := List.elem_eq_true_of_mem hm; rw [this] at h; cases h.1

/-- Check whether nonzero signed step `δ : Int` saturates digit `r` in slot `s` of a `k`-AP in `[0, b)`. -/
def stepWorks (k b s : Nat) (G : List Nat) (r : Nat) (δ : Int) : Bool :=
  (δ != 0) &&
  allBelow k (fun i =>
    if i == s then true
    else
      let v : Int := (r : Int) + ((i : Int) - (s : Int)) * δ
      decide (0 ≤ v) && decide (v < (b : Int)) && G.elem v.toNat)

/-- Search signed steps `±1, ±2, ..., ±(b - 1)` for a slot-`s` carry-free saturation witness of `r`. -/
def findStepGo (k b s : Nat) (G : List Nat) (r : Nat) : Nat → Option Int
  | 0 => none
  | d + 1 =>
    let dp : Int := (d + 1 : Nat)
    if stepWorks k b s G r dp then some dp
    else if stepWorks k b s G r (-dp) then some (-dp)
    else findStepGo k b s G r d

def findStep (k b s : Nat) (G : List Nat) (r : Nat) : Int :=
  match findStepGo k b s G r b with
  | some δ => δ
  | none => 0

theorem findStepGo_sound (k b s : Nat) (G : List Nat) (r : Nat) :
    ∀ n δ, findStepGo k b s G r n = some δ → stepWorks k b s G r δ = true := by
  intro n
  induction n with
  | zero => intro _ h; cases h
  | succ d ih =>
    intro δ h
    unfold findStepGo at h
    cases h1 : stepWorks k b s G r ((d + 1 : Nat) : Int) with
    | true =>
      simp only [h1, ↓reduceIte, Option.some.injEq] at h
      subst h; exact h1
    | false =>
      simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      cases h2 : stepWorks k b s G r (-((d + 1 : Nat) : Int)) with
      | true =>
        simp only [h2, ↓reduceIte, Option.some.injEq] at h
        subst h; exact h2
      | false =>
        simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
        exact ih δ h

/-- Pure boolean certificate checker for `(k, b, s, G)` saturation generators. -/
def checkGenerator (k b s : Nat) (G : List Nat) : Bool :=
  decide (3 ≤ k) && decide (2 ≤ b) && decide (s < k) &&
  isNodupBool G &&
  G.all (fun r => decide (r < b)) &&
  allBelow b (fun a => allBelow b (fun r =>
    if r == 0 then true else anyBelow k (fun i => !G.elem ((a + i * r) % b)))) &&
  allBelow b (fun r => G.elem r || (findStepGo k b s G r b).isSome)

theorem checked {k b : Nat} {G : List Nat}
    (hchk : checkGenerator k b 0 G = true) :
    3 ≤ k ∧ 2 ≤ b ∧ G.Nodup ∧ (∀ r, r ∈ G → r < b) ∧
    CyclicAPFree k b G ∧ SignedSlotSaturated k b 0 G (findStep k b 0 G) := by
  unfold checkGenerator at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hk, hb⟩, hs⟩, hnodB⟩, hltB⟩, hcycB⟩, hsatB⟩ := hchk
  have hnod : G.Nodup := isNodupBool_sound G hnodB
  have hlt : ∀ r, r ∈ G → r < b := fun r hr => by
    have := List.all_eq_true.mp hltB r hr; simpa using this
  have hcyc : CyclicAPFree k b G := by
    intro a r hr0 hrb hall
    have ha := (allBelow_true_iff b _).mp hcycB (a % b) (Nat.mod_lt a (by omega))
    have hr := (allBelow_true_iff b _).mp ha r hrb
    have hrne : (r == 0) = false := by cases h : (r == 0) with | false => rfl | true => simp at h; omega
    simp only [hrne, Bool.false_eq_true, ↓reduceIte] at hr
    obtain ⟨i, hik, hnotG⟩ := (anyBelow_true_iff k _).mp hr
    have hmod : (a % b + i * r) % b = (a + i * r) % b := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hmod] at hnotG
    have hel := List.elem_eq_true_of_mem (hall i hik)
    rw [hel] at hnotG
    cases hnotG
  have hsat : SignedSlotSaturated k b 0 G (findStep k b 0 G) := by
    intro r hrb hrG
    have hr := (allBelow_true_iff b _).mp hsatB r hrb
    have hrel : G.elem r = false := by
      cases h : G.elem r with
      | false => rfl
      | true => exact False.elim (hrG (List.mem_of_elem_eq_true h))
    simp only [hrel, Bool.false_or] at hr
    unfold findStep
    cases hopt : findStepGo k b 0 G r b with
    | none => rw [hopt] at hr; cases hr
    | some δ =>
      have hsw := findStepGo_sound k b 0 G r b δ hopt
      unfold stepWorks at hsw
      simp only [Bool.and_eq_true] at hsw
      refine ⟨(by intro h0; subst h0; cases hsw.1), fun i hik his => ?_⟩
      have hi := (allBelow_true_iff k _).mp hsw.2 i hik
      have hneB : (i == 0) = false := by cases h : (i == 0) with | false => rfl | true => simp at h; exact False.elim (his h)
      simp only [hneB, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hi
      exact ⟨hi.1.1, hi.1.2, List.mem_of_elem_eq_true hi.2⟩
  exact ⟨hk, hb, hnod, hlt, hcyc, hsat⟩

/-- Put one new low digit below a pre-existing block. -/
def addDigit (b : Nat) (G S : List Nat) : List Nat :=
  S.flatMap (fun q => G.map (fun r => b*q + r))

theorem extendLength (b : Nat) (G S : List Nat) :
    (addDigit b G S).length = S.length * G.length := by
  unfold addDigit
  induction S with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons, ih, Nat.add_mul, Nat.one_mul]
    omega

theorem extendGood {k b m : Nat} {G S : List Nat} (hb : 2 ≤ b)
    (hGnod : G.Nodup) (hGlt : ∀ r, r ∈ G → r < b) (hcyc : CyclicAPFree k b G)
    (hS : IntervalAdmissible k m S) :
    IntervalAdmissible k (b*m) (addDigit b G S) := by
  have hbpos : 0 < b := by omega
  have hmem_iff (x : Nat) : x ∈ addDigit b G S ↔ x / b ∈ S ∧ x % b ∈ G := by
    simp only [addDigit, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨q, hq, r, hr, rfl⟩
      have hrb := hGlt r hr
      have hdiv : (b * q + r) / b = q := by
        rw [Nat.mul_add_div hbpos, Nat.div_eq_of_lt hrb, Nat.add_zero]
      have hmod : (b * q + r) % b = r := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrb]
      rw [hdiv, hmod]; exact ⟨hq, hr⟩
    · rintro ⟨hq, hr⟩
      exact ⟨x / b, hq, x % b, hr, Nat.div_add_mod x b⟩

  refine ⟨?_, ?_, ?_⟩
  · unfold addDigit
    have hflat : ∀ (qs : List Nat), qs.Nodup →
        (qs.flatMap (fun q => G.map (fun r => b * q + r))).Nodup := by
      intro qs hqs
      induction qs with
      | nil => exact List.nodup_nil
      | cons q qtl ihq =>
        obtain ⟨hq, hqtl⟩ := List.nodup_cons.mp hqs
        simp only [List.flatMap_cons]
        rw [List.nodup_append]
        refine ⟨nodup_map_of_inj (fun r1 r2 heq => by omega) G hGnod, ihq hqtl, ?_⟩
        · intro u hu v hv heq; subst heq
          obtain ⟨r1, hr1, h1⟩ := List.mem_map.mp hu
          obtain ⟨q2, hq2, hm2⟩ := List.mem_flatMap.mp hv
          obtain ⟨r2, hr2, h2⟩ := List.mem_map.mp hm2
          have hr1b := hGlt r1 hr1
          have hr2b := hGlt r2 hr2
          have hbpos : 0 < b := by omega
          have heq12 : b * q + r1 = b * q2 + r2 := h1.trans h2.symm
          have hqeq : q = q2 := by
            have hd1 : (b * q + r1) / b = q := by
              rw [Nat.mul_add_div hbpos, Nat.div_eq_of_lt hr1b, Nat.add_zero]
            have hd2 : (b * q2 + r2) / b = q2 := by
              rw [Nat.mul_add_div hbpos, Nat.div_eq_of_lt hr2b, Nat.add_zero]
            rw [← hd1, ← hd2, heq12]
          subst hqeq; exact hq hq2
    exact hflat S hS.1
  · intro x hx
    obtain ⟨q,hq,hm⟩ := List.mem_flatMap.mp hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
    have hq' := hS.2.1 q hq
    have hr' := hGlt r hr
    have he := Nat.mul_le_mul_left b (show q+1 ≤ m from hq')
    rw [Nat.mul_add, Nat.mul_one] at he
    omega
  · have ih := hS.2.2
    intro a d hd hterms
    if hdiv : d % b = 0 then
      -- d = b * (d / b) with 0 < d / b: project to S by dividing by b.
      have hd' : 0 < d / b := by
        have hdm := Nat.div_add_mod d b
        rw [hdiv, Nat.add_zero] at hdm
        cases hq : d / b with
        | zero => rw [hq, Nat.mul_zero] at hdm; omega
        | succ _ => exact Nat.succ_pos _
      apply ih (a / b) (d / b) hd'
      intro i hik
      have hmem := (hmem_iff (a + i * d)).mp (hterms i hik)
      have hdiv_eq : (a + i * d) / b = a / b + i * (d / b) := by
        have hd_eq : d = b * (d / b) := by
          have hdm := Nat.div_add_mod d b; rw [hdiv, Nat.add_zero] at hdm; exact hdm.symm
        have ha_eq : a = b * (a / b) + a % b := (Nat.div_add_mod a b).symm
        have hrew : a + i * d = b * (a / b + i * (d / b)) + a % b := by
          calc a + i * d
              = (b * (a / b) + a % b) + i * (b * (d / b)) := by rw [← ha_eq, ← hd_eq]
            _ = b * (a / b) + b * (i * (d / b)) + a % b := by
                have : i * (b * (d / b)) = b * (i * (d / b)) := by ac_rfl
                omega
            _ = b * (a / b + i * (d / b)) + a % b := by rw [Nat.mul_add]
        rw [hrew, Nat.mul_add_div hbpos, Nat.div_eq_of_lt (Nat.mod_lt a hbpos), Nat.add_zero]
      rw [← hdiv_eq]; exact hmem.1
    else
      -- 0 < d % b < b: digit 0 gives a cyclic k-AP mod b inside G!
      have hr_pos : 0 < d % b := by omega
      have hr_lt : d % b < b := Nat.mod_lt d hbpos
      apply hcyc a (d % b) hr_pos hr_lt
      intro i hik
      have hmem := (hmem_iff (a + i * d)).mp (hterms i hik)
      have hmod_eq : (a + i * (d % b)) % b = (a + i * d) % b := by
        rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      rw [hmod_eq]; exact hmem.2

/-- Coverage uses a signed step. At a selected point the zero step is allowed. -/
def Covers (k u : Nat) (S : List Nat) : Prop :=
  ∀ x : Nat, x < u → ∃ d : Int, ∀ i : Nat, 0 < i → i < k →
    ∃ y : Nat, y ∈ S ∧ (y : Int) = (x : Int) + (i : Int) * d

theorem digitCover {k b : Nat} {G : List Nat} {δ : Nat → Int}
    (h : SignedSlotSaturated k b 0 G δ) : Covers k b G := by
  intro x hx
  by_cases hxG : x ∈ G
  · exact ⟨0, fun _ _ _ => ⟨x, hxG, by simp⟩⟩
  · refine ⟨δ x, fun i hi hik => ?_⟩
    have hv := (h x hx hxG).2 i hik (by omega)
    simp only [Int.natCast_zero, Int.sub_zero] at hv
    exact ⟨_, hv.2.2, Int.toNat_of_nonneg hv.1⟩

theorem coverProduct {k b u : Nat} {G S : List Nat} (hb : 0 < b)
    (g : Covers k b G) (s : Covers k u S) : Covers k (b*u) (addDigit b G S) := by
  intro x hx
  obtain ⟨D,hd⟩ := s (x / b) (Nat.div_lt_of_lt_mul hx)
  obtain ⟨d,hr⟩ := g (x % b) (Nat.mod_lt x hb)
  refine ⟨(b : Int)*D + d, fun i hi hik => ?_⟩
  obtain ⟨q,hq,eq⟩ := hd i hi hik
  obtain ⟨r,hr',er⟩ := hr i hi hik
  refine ⟨b*q+r, List.mem_flatMap.mpr ⟨q,hq,List.mem_map.mpr ⟨r,hr',rfl⟩⟩, ?_⟩
  have ex : (x : Int) = (b : Int)*((x/b : Nat) : Int) + ((x%b : Nat) : Int) := by
    rw [← Int.natCast_mul, ← Int.natCast_add, Nat.div_add_mod]
  rw [Int.natCast_add, Int.natCast_mul, eq, er, Int.mul_add,
      Int.mul_add (i : Int) ((b : Int)*D) d]
  have ec : (b : Int)*((i : Int)*D) = (i : Int)*((b : Int)*D) := by ac_rfl
  omega

theorem maximal {k n u : Nat} {S : List Nat} (hk : 2 ≤ k)
    (ha : IntervalAdmissible k n S) (hu : n ≤ u) (hc : Covers k u S) :
    IsMaximalAPFree k n S := by
  refine ⟨ha, fun x hx hn => ?_⟩
  obtain ⟨D,h⟩ := hc x (by omega)
  have nz : D ≠ 0 := by
    intro h0
    obtain ⟨y,hy,ey⟩ := h 1 (by decide) (by omega)
    rw [h0, Int.mul_zero] at ey
    exact hn ((show y = x by omega) ▸ hy)
  by_cases hp : 0 < D
  · let d := D.toNat
    have hd : (d : Int) = D := Int.toNat_of_nonneg (by omega)
    refine ⟨x,d,by omega,fun i hi => ?_⟩
    by_cases hz : i = 0
    · subst i
      simp
    obtain ⟨y,hy,ey⟩ := h i (by omega) hi
    have e : ((x+i*d : Nat) : Int) = (y : Int) := by
      rw [Int.natCast_add, Int.natCast_mul, hd, ey]
    rw [show x+i*d = y by omega]
    exact List.mem_cons_of_mem _ hy
  · let d := (-D).toNat
    have hd : (d : Int) = -D := Int.toNat_of_nonneg (by omega)
    obtain ⟨a,ha',ea⟩ := h (k-1) (by omega) (by omega)
    refine ⟨a,d,by omega,fun i hi => ?_⟩
    let j := k-1-i
    have ej : (j : Int) = ((k-1 : Nat) : Int) - (i : Int) := by dsimp [j]; omega
    have e : ((a+i*d : Nat) : Int) = (x : Int) + (j : Int)*D := by
      rw [Int.natCast_add, Int.natCast_mul, hd, ea, ej, Int.sub_mul, Int.mul_neg]
      omega
    by_cases hz : j = 0
    · rw [hz, Int.natCast_zero, Int.zero_mul] at e
      rw [show a+i*d = x by omega]
      exact List.mem_cons_self ..
    obtain ⟨y,hy,ey⟩ := h j (by omega) (by dsimp [j]; omega)
    rw [show a+i*d = y by omega]
    exact List.mem_cons_of_mem _ hy

/-- Greedy construction of the top block, from the right endpoint downwards. -/
theorem top {k : Nat} (hk : 3 ≤ k) (m : Nat) (hm : k-1 ≤ m) :
    ∃ S, IntervalAdmissible k m S ∧ Covers k (m+1) S ∧ S.length ≤ m := by
  induction m with
  | zero => omega
  | succ n ih =>
    by_cases hs : k-1 ≤ n
    · obtain ⟨S,ha,hc,hl⟩ := ih hs
      let U := S.map (fun a => a+1)
      have mem (x : Nat) (h : x ∈ S) : x+1 ∈ U :=
        List.mem_map.mpr ⟨x,h,rfl⟩
      have nz : 0 ∉ U := by
        intro h
        obtain ⟨a,_,e⟩ := List.mem_map.mp h
        omega
      have hu : IntervalAdmissible k (n+1) U := by
        refine ⟨nodup_map_of_inj (fun x y he => by omega) S ha.1, ?_, ?_⟩
        · intro x hx
          obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
          have := ha.2.1 y hy
          omega
        · intro a d hd hall
          apply ha.2.2 (a-1) d hd
          intro i hi
          obtain ⟨y,hy,ey⟩ := List.mem_map.mp (hall i hi)
          have h0 := hall 0 (by omega)
          simp only [Nat.zero_mul,Nat.add_zero] at h0
          have : a ≠ 0 := fun e => nz (e ▸ h0)
          rw [show a-1+i*d = y by omega]
          exact hy
      have positive (x : Nat) (hx : x < n+1) :
          ∃ d : Int, ∀ i : Nat, 0 < i → i < k →
            ∃ y : Nat, y ∈ U ∧ (y : Int) = ((x+1 : Nat) : Int) + (i : Int)*d := by
        obtain ⟨d,h⟩ := hc x hx
        refine ⟨d, fun i hi hik => ?_⟩
        obtain ⟨y,hy,ey⟩ := h i hi hik
        exact ⟨y+1,mem y hy,by omega⟩
      have len : U.length = S.length := by simp [U]
      by_cases h : APFreeList k (0 :: U)
      · refine ⟨0 :: U, ⟨List.nodup_cons.mpr ⟨nz,hu.1⟩, ?_, h⟩, ?_, by simp only [List.length_cons]; omega⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | h'
          · omega
          · exact hu.2.1 _ h'
        · intro x hx
          cases x with
          | zero => exact ⟨0,fun _ _ _ => ⟨0,List.mem_cons_self ..,by simp⟩⟩
          | succ x =>
            obtain ⟨d,hd⟩ := positive x (by omega)
            refine ⟨d,fun i hi hik => ?_⟩
            obtain ⟨y,hy,ey⟩ := hd i hi hik
            exact ⟨y,List.mem_cons_of_mem 0 hy,ey⟩
      · refine ⟨U,hu,?_,by omega⟩
        intro x hx
        cases x with
        | succ x => exact positive x (by omega)
        | zero =>
          apply Classical.byContradiction
          intro bad
          apply h
          intro a d hd hall
          by_cases a0 : a = 0
          · subst a
            apply bad
            refine ⟨(d : Int),fun i hi hik => ?_⟩
            have hp := Nat.mul_pos hi hd
            have hm' := hall i hik
            simp only [Nat.zero_add, List.mem_cons] at hm'
            exact ⟨i*d,hm'.resolve_left (by omega),by simp⟩
          · apply hu.2.2 a d hd
            intro i hi
            exact (List.mem_cons.mp (hall i hi)).resolve_left (by omega)
    · refine ⟨List.range (n+1),⟨List.nodup_range,fun _ h => List.mem_range.mp h,?_⟩,?_,by simp⟩
      · intro a d hd hall
        have h := List.mem_range.mp (hall (k-1) (by omega))
        have e := Nat.mul_le_mul_left (k-1) (show 1 ≤ d from hd)
        rw [Nat.mul_one] at e
        omega
      · intro x hx
        by_cases h : x < n+1
        · exact ⟨0, fun _ _ _ => ⟨x,List.mem_range.mpr h,by simp⟩⟩
        · refine ⟨-1,fun i hi hik => ⟨x-i,List.mem_range.mpr (by omega),?_⟩⟩
          omega

/-- A single witness works throughout a complete band of interval lengths. -/
theorem band {b k m u : Nat} {S G : List Nat}
    (h : checkGenerator k b 0 G = true)
    (ha : IntervalAdmissible k m S) (hc : Covers k u S) (t : Nat) :
    ∃ A : List Nat, A.length = S.length * G.length^t ∧
      ∀ n, m*b^t ≤ n → n ≤ u*b^t → IsMaximalAPFree k n A := by
  obtain ⟨hk,hb,hn,hl,hf,hs⟩ := checked h
  have hprod : ∃ A, IntervalAdmissible k (m*b^t) A ∧ Covers k (u*b^t) A ∧
      A.length = S.length*G.length^t := by
    induction t with
    | zero => simpa only [Nat.pow_zero,Nat.mul_one] using
        (show ∃ A, IntervalAdmissible k m A ∧ Covers k u A ∧ A.length = S.length from ⟨S,ha,hc,rfl⟩)
    | succ t ih =>
      obtain ⟨A,ha',hc',he⟩ := ih
      refine ⟨addDigit b G A,?_,?_,?_⟩
      · rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (m*b^t) b]
        exact extendGood hb hn hl hf ha'
      · rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (u*b^t) b]
        exact coverProduct (by omega) (digitCover hs) hc'
      · rw [extendLength, he, Nat.pow_succ, Nat.mul_assoc]
  obtain ⟨A,ha',hc',he⟩ := hprod
  refine ⟨A,he,fun n hlo hhi => maximal (by omega) ?_ hhi hc'⟩
  exact ⟨ha'.1, fun x hx => Nat.lt_of_lt_of_le (ha'.2.1 x hx) hlo, ha'.2.2⟩

theorem powers {b k : Nat} {G : List Nat} (h : checkGenerator k b 0 G = true) (t : Nat) :
    ∃ A, IsMaximalAPFree k (b^t) A ∧ A.length = G.length^t := by
  have hk := (checked h).1
  have ha : IntervalAdmissible k 1 [0] := by
    refine ⟨by decide,by simp,?_⟩
    intro a d hd hall
    have hx := hall 1 (by omega)
    simp only [Nat.one_mul, List.mem_cons, List.not_mem_nil, or_false] at hx
    omega
  have hc : Covers k 1 [0] := by
    intro x hx
    have : x = 0 := by omega
    exact ⟨0,fun i _ _ => ⟨0,by simp,by simp [this]⟩⟩
  obtain ⟨A,he,hh⟩ := band h ha hc t
  exact ⟨A,hh (b^t) (by simp) (by simp),by simpa using he⟩

theorem scale {a b : Nat} (ha : 0 < a) (hb : 2 ≤ b) (n : Nat) (hn : a ≤ n) :
    ∃ m t : Nat, a ≤ m ∧ m < b*a ∧ m*b^t ≤ n ∧ n < (m+1)*b^t := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < b*a
    · exact ⟨n,0,hn,h,by simp,by simp⟩
    have hl : a ≤ n/b := by
      apply Classical.byContradiction
      intro hh
      have hd := Nat.div_add_mod n b
      have hr := Nat.mod_lt n (show 0 < b by omega)
      have ht := Nat.mul_le_mul_left b (show n/b+1 ≤ a by omega)
      rw [Nat.mul_add,Nat.mul_one] at ht
      omega
    obtain ⟨m,t,hm,hm',lo,hi⟩ := ih (n/b) (Nat.div_lt_self (by omega) hb) hl
    have hd := Nat.div_add_mod n b
    have hr := Nat.mod_lt n (show 0 < b by omega)
    have he (j : Nat) : j*b^(t+1) = b*(j*b^t) := by rw [Nat.pow_succ]; ac_rfl
    refine ⟨m,t+1,hm,hm',?_,?_⟩
    · rw [he]
      have := Nat.mul_le_mul_left b lo
      omega
    · rw [he]
      have ht := Nat.mul_le_mul_left b (show n/b+1 ≤ (m+1)*b^t from hi)
      rw [Nat.mul_add,Nat.mul_one] at ht
      omega

def AllLengths (k b c : Nat) : Prop :=
  ∀ n : Nat, k-1 ≤ n →
    ∃ m t : Nat, k-1 ≤ m ∧ m < b*(k-1) ∧ m*b^t ≤ n ∧ n < (m+1)*b^t ∧
      ∃ A, IsMaximalAPFree k n A ∧ A.length ≤ m*c^t

theorem uniform {k b : Nat} {G : List Nat} (h : checkGenerator k b 0 G = true) :
    AllLengths k b G.length := by
  intro n hn
  obtain ⟨hk,hb,_⟩ := checked h
  obtain ⟨m,t,hm,hb',lo,hi⟩ := scale (a:=k-1) (by omega) hb n hn
  obtain ⟨S,ha,hc,hl⟩ := top hk m hm
  obtain ⟨A,he,hh⟩ := band h ha hc t
  refine ⟨m,t,hm,hb',lo,hi,A,hh n lo (Nat.le_of_lt hi),?_⟩
  rw [he]
  exact Nat.mul_le_mul_right _ hl

def G4 : List Nat := [1,2,3]
def G5 : List Nat := [6,8,9,10,12,16,17,18,19,21,22,24,25,26,27,31,33,34,35,37]

theorem test4 : checkGenerator 4 5 0 G4 = true := by decide
theorem test5 : checkGenerator 5 45 0 G5 = true := by decide
theorem four : AllLengths 4 5 3 := uniform test4
theorem five : AllLengths 5 45 20 := uniform test5
theorem fivePowers (t : Nat) :
    ∃ A, IsMaximalAPFree 5 (45^t) A ∧ A.length = 20^t := powers test5 t
theorem fourPowers (t : Nat) :
    ∃ A, IsMaximalAPFree 4 (5^t) A ∧ A.length = 3^t := powers test4 t
theorem comparisons :
    (20 : Nat)^19 < 45^15 ∧ (20 : Nat)^14 > 45^11 ∧ (3 : Nat)^22 > 5^15 := by decide

#print axioms four
#print axioms five
#print axioms fourPowers
#print axioms fivePowers
#print axioms comparisons
end Endpoint142

namespace Endpoint142

/-- Finite leading block. D stores signed endpoint steps, indexed by the hole. -/
def checkTop (k l r p q : Nat) (s : List Nat) (D : List Int) : Bool :=
  isNodupBool s && s.all (fun x => decide (x < l)) &&
  s.all (fun x => s.all (fun y =>
    if x < y then anyBelow k (fun i => !s.elem (x + i * (y-x))) else true)) &&
  allBelow (r+1) (fun x => s.elem x || stepWorks k l 0 s x (D[x]?.getD 0)) &&
  decide ((2*s.length)^q < 3^q * l^p)

def TopRow (k l r p q : Nat) : Prop :=
  ∃ s : List Nat, IntervalAdmissible k l s ∧ Covers k (r+1) s ∧
    (2*s.length)^q < 3^q * l^p

theorem certifyTop {k l r p q : Nat} (s : List Nat) (D : List Int)
    (hk : 2 ≤ k) (h : checkTop k l r p q s D = true) : TopRow k l r p q := by
  unfold checkTop at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hn,hl⟩,hf⟩,hc⟩,he⟩ := h
  refine ⟨s, ⟨isNodupBool_sound _ hn, ?_, ?_⟩, ?_, he⟩
  · intro x hx
    simpa using List.all_eq_true.mp hl x hx
  · intro a d hd hall
    have ha := hall 0 (by omega)
    have hy := hall 1 (by omega)
    simp only [Nat.zero_mul,Nat.add_zero] at ha
    simp only [Nat.one_mul] at hy
    have f := List.all_eq_true.mp (List.all_eq_true.mp hf a ha) (a+d) hy
    rw [ite_eq_left (show a < a+d by omega), show a+d-a=d by omega] at f
    obtain ⟨i,hi,hm⟩ := (anyBelow_true_iff k _).mp f
    rw [List.elem_eq_true_of_mem (hall i hi)] at hm
    cases hm
  · intro x hx
    have hx' := (allBelow_true_iff (r+1) _).mp hc x hx
    simp only [Bool.or_eq_true] at hx'
    rcases hx' with hmem | hstep
    · exact ⟨0,fun _ _ _ => ⟨x,List.mem_of_elem_eq_true hmem,by simp⟩⟩
    · unfold stepWorks at hstep
      simp only [Bool.and_eq_true] at hstep
      have hh := hstep.2
      refine ⟨D[x]?.getD 0, fun i hi hik => ?_⟩
      have hv := (allBelow_true_iff k _).mp hh i hik
      have hi0 : (i == 0) = false := by
        cases h : (i == 0) with
        | false => rfl
        | true => simp at h; omega
      simp only [hi0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        decide_eq_true_eq, Int.natCast_zero, Int.sub_zero] at hv
      exact ⟨_, List.mem_of_elem_eq_true hv.2, Int.toNat_of_nonneg hv.1.1⟩
theorem row0 : TopRow 4 3 3 15 22 :=
  certifyTop [0,1,2] [0,0,0,-1] (by decide) (by decide)

theorem row1 : TopRow 4 4 4 15 22 :=
  certifyTop [1,2,3] [1,0,0,0,-1] (by decide) (by decide)

theorem row2 : TopRow 4 5 6 15 22 :=
  certifyTop [0,2,3,4] [0,1,0,0,0,-1,-2] (by decide) (by decide)

theorem row3 : TopRow 4 7 8 15 22 :=
  certifyTop [1,2,4,5,6] [2,0,0,1,0,0,0,-1,-2] (by decide) (by decide)

theorem row4 : TopRow 4 9 9 15 22 :=
  certifyTop [1,2,3,6,7,8] [1,0,0,0,-1,1,0,0,0,-1] (by decide) (by decide)

theorem row5 : TopRow 4 10 10 15 22 :=
  certifyTop [0,1,3,4,6,7,8] [0,0,2,0,0,1,0,0,0,-3,-3] (by decide) (by decide)

theorem row6 : TopRow 4 11 12 15 22 :=
  certifyTop [0,2,3,4,8,9,10] [0,1,0,0,0,-1,-2,1,0,0,0,-1,-4] (by decide) (by decide)

theorem row7 : TopRow 4 13 16 15 22 :=
  certifyTop [3,4,5,7,8,10,11,12] [4,2,1,0,0,0,-1,0,0,-2,0,0,0,-3,-3,-4,-4] (by decide) (by decide)

theorem row8 : TopRow 5 4 4 11 14 :=
  certifyTop [0,1,2,3] [0,0,0,0,-1] (by decide) (by decide)

theorem row9 : TopRow 5 5 5 11 14 :=
  certifyTop [1,2,3,4] [1,0,0,0,0,-1] (by decide) (by decide)

theorem row10 : TopRow 5 6 6 11 14 :=
  certifyTop [0,2,3,4,5] [0,1,0,0,0,0,-1] (by decide) (by decide)

theorem row11 : TopRow 5 7 7 11 14 :=
  certifyTop [0,1,3,4,5,6] [0,0,1,0,0,0,0,-1] (by decide) (by decide)

theorem row12 : TopRow 5 8 8 11 14 :=
  certifyTop [0,1,2,4,5,6,7] [0,0,0,1,0,0,0,0,-2] (by decide) (by decide)

theorem row13 : TopRow 5 9 9 11 14 :=
  certifyTop [0,1,2,3,5,6,7,8] [0,0,0,0,-1,0,0,0,0,-2] (by decide) (by decide)

theorem row14 : TopRow 5 10 10 11 14 :=
  certifyTop [1,2,3,4,6,7,8,9] [1,0,0,0,0,-1,0,0,0,0,-2] (by decide) (by decide)

theorem row15 : TopRow 5 11 11 11 14 :=
  certifyTop [0,2,3,4,5,7,8,9,10] [0,1,0,0,0,0,-1,0,0,0,0,-2] (by decide) (by decide)

theorem row16 : TopRow 5 12 12 11 14 :=
  certifyTop [0,1,3,4,5,6,8,9,10,11] [0,0,1,0,0,0,0,-1,0,0,0,0,-3] (by decide) (by decide)

theorem row17 : TopRow 5 13 13 11 14 :=
  certifyTop [0,1,2,4,5,6,7,9,10,11,12] [0,0,0,1,0,0,0,0,-2,0,0,0,0,-3] (by decide) (by decide)

theorem row18 : TopRow 5 14 14 11 14 :=
  certifyTop [0,1,2,3,5,6,8,9,10,11,13] [0,0,0,0,-1,0,0,1,0,0,0,0,-3,0,-3] (by decide) (by decide)

theorem row19 : TopRow 5 15 15 11 14 :=
  certifyTop [1,2,3,4,6,7,9,10,11,12,14] [1,0,0,0,0,-1,0,0,1,0,0,0,0,-3,0,-3] (by decide) (by decide)

theorem row20 : TopRow 5 16 16 11 14 :=
  certifyTop [0,2,3,4,5,7,8,9,10,12,13,14,15] [0,1,0,0,0,0,-1,0,0,0,0,-2,0,0,0,0,-4] (by decide) (by decide)

theorem row21 : TopRow 5 17 17 11 14 :=
  certifyTop [0,1,2,3,5,6,8,9,10,11,13,15,16] [0,0,0,0,-1,0,0,1,0,0,0,0,-3,0,-3,0,0,-4] (by decide) (by decide)

theorem row22 : TopRow 5 18 22 11 14 :=
  certifyTop [0,1,2,3,5,6,7,10,11,12,14,15,16,17] [0,0,0,0,-1,0,0,0,2,-2,0,0,0,1,0,0,0,0,-4,-4,-5,-5,-5] (by decide) (by decide)

theorem row23 : TopRow 5 23 27 11 14 :=
  certifyTop [5,6,7,8,10,11,12,15,16,17,19,20,21,22] [5,5,5,4,1,0,0,0,0,-1,0,0,0,2,-2,0,0,0,1,0,0,0,0,-4,-4,-5,-5,-5] (by decide) (by decide)

theorem row24 : TopRow 5 28 35 11 14 :=
  certifyTop [2,3,4,5,8,10,11,12,13,16,17,18,19,21,24,25,26,27] [4,1,0,0,0,0,-1,3,0,1,0,0,0,0,-3,1,0,0,0,0,-4,0,-3,-5,0,0,0,0,-1,-4,-3,-7,-7,-7,-8,-8] (by decide) (by decide)

theorem row25 : TopRow 5 36 42 11 14 :=
  certifyTop [4,6,7,8,10,14,15,16,17,19,20,22,23,24,25,29,31,32,33,35] [8,7,2,7,0,5,0,0,0,5,0,3,-2,1,0,0,0,0,-1,0,0,1,0,0,0,0,-3,2,-6,0,-5,0,0,0,-5,0,-7,-2,-7,-8,-8,-6,-9] (by decide) (by decide)

theorem row26 : TopRow 5 43 45 11 14 :=
  certifyTop [7,9,10,11,13,17,18,19,20,22,23,25,26,27,28,32,34,35,36,38] [9,6,8,8,7,2,7,0,5,0,0,0,5,0,3,-2,1,0,0,0,0,-1,0,0,1,0,0,0,0,-3,2,-6,0,-5,0,0,0,-5,0,-7,-2,-7,-8,-8,-6,-9] (by decide) (by decide)

theorem row27 : TopRow 5 46 47 11 14 :=
  certifyTop [0,1,3,4,5,6,8,9,10,11,13,14,15,16,23,24,25,26,28,29,30,31,33,34,35,36,38,39,40,41] [0,0,1,0,0,0,0,-1,0,0,0,0,-3,0,0,0,0,-4,5,5,-5,-5,1,0,0,0,0,-1,0,0,0,0,-8,0,0,0,0,-7,0,0,0,0,-9,-10,-10,-10,-10,-11] (by decide) (by decide)

theorem row28 : TopRow 5 48 48 11 14 :=
  certifyTop [0,1,2,4,5,6,7,9,10,11,12,14,15,16,17,24,25,26,27,29,30,31,32,34,35,36,37,39,40,41,42] [0,0,0,1,0,0,0,0,-2,0,0,0,0,-3,0,0,0,0,-4,5,-5,-5,-5,1,0,0,0,0,-1,0,0,0,0,-8,0,0,0,0,-7,0,0,0,0,-9,-10,-10,-10,-10,-12] (by decide) (by decide)

theorem row29 : TopRow 5 49 49 11 14 :=
  certifyTop [0,2,3,4,6,10,11,12,13,15,16,18,19,20,21,25,27,28,29,31,40,41,42,43,45,46,47,48] [0,5,0,0,0,5,0,3,-2,1,0,0,0,0,-1,0,0,1,0,0,0,0,-3,2,-6,0,-5,0,0,0,-5,0,-7,-2,-7,-8,-8,-6,-9,1,0,0,0,0,-1,0,0,0,0,-2] (by decide) (by decide)

theorem row30 : TopRow 5 50 50 11 14 :=
  certifyTop [1,3,4,5,7,11,12,13,14,16,17,19,20,21,22,26,28,29,30,32,41,42,43,44,46,47,48,49] [7,0,5,0,0,0,5,0,3,-2,1,0,0,0,0,-1,0,0,1,0,0,0,0,-3,2,-6,0,-5,0,0,0,-5,0,-7,-2,-7,-8,-8,-6,-9,1,0,0,0,0,-1,0,0,0,0,-2] (by decide) (by decide)

theorem row31 : TopRow 5 51 51 11 14 :=
  certifyTop [2,4,5,6,8,12,13,14,15,17,18,20,21,22,23,27,29,30,31,33,42,43,44,45,47,48,49,50] [2,7,0,5,0,0,0,5,0,3,-2,1,0,0,0,0,-1,0,0,1,0,0,0,0,-3,2,-6,0,-5,0,0,0,-5,0,-7,-2,-7,-8,-8,-6,-9,1,0,0,0,0,-1,0,0,0,0,-2] (by decide) (by decide)

theorem row32 : TopRow 5 52 52 11 14 :=
  certifyTop [3,5,6,7,9,13,14,15,16,18,19,21,22,23,24,28,30,31,32,34,43,44,45,46,48,49,50,51] [7,2,7,0,5,0,0,0,5,0,3,-2,1,0,0,0,0,-1,0,0,1,0,0,0,0,-3,2,-6,0,-5,0,0,0,-5,0,-7,-2,-7,-8,-8,-6,-9,1,0,0,0,0,-1,0,0,0,0,-2] (by decide) (by decide)

theorem row33 : TopRow 5 53 53 11 14 :=
  certifyTop [4,6,7,8,10,14,15,16,17,19,20,22,23,24,25,29,31,32,33,35,44,45,46,47,49,50,51,52] [8,7,2,7,0,5,0,0,0,5,0,3,-2,1,0,0,0,0,-1,0,0,1,0,0,0,0,-3,2,-6,0,-5,0,0,0,-5,0,-7,-2,-7,-8,-8,-6,-9,1,0,0,0,0,-1,0,0,0,0,-2] (by decide) (by decide)

theorem row34 : TopRow 5 54 54 11 14 :=
  certifyTop [5,7,8,9,11,15,16,17,18,20,21,23,24,25,26,30,32,33,34,36,45,46,47,48,50,51,52,53] [8,8,7,2,7,0,5,0,0,0,5,0,3,-2,1,0,0,0,0,-1,0,0,1,0,0,0,0,-3,2,-6,0,-5,0,0,0,-5,0,-7,-2,-7,-8,-8,-6,-9,1,0,0,0,0,-1,0,0,0,0,-2] (by decide) (by decide)

theorem row35 : TopRow 5 55 55 11 14 :=
  certifyTop [6,8,9,10,12,16,17,18,19,21,22,24,25,26,27,31,33,34,35,37,46,47,48,49,51,52,53,54] [6,8,8,7,2,7,0,5,0,0,0,5,0,3,-2,1,0,0,0,0,-1,0,0,1,0,0,0,0,-3,2,-6,0,-5,0,0,0,-5,0,-7,-2,-7,-8,-8,-6,-9,1,0,0,0,0,-1,0,0,0,0,-2] (by decide) (by decide)

theorem row36 : TopRow 5 56 56 11 14 :=
  certifyTop [7,9,10,11,13,17,18,19,20,22,23,25,26,27,28,32,34,35,36,38,47,48,49,50,52,53,54,55] [9,6,8,8,7,2,7,0,5,0,0,0,5,0,3,-2,1,0,0,0,0,-1,0,0,1,0,0,0,0,-3,2,-6,0,-5,0,0,0,-5,0,-7,-2,-7,-8,-8,-6,-9,1,0,0,0,0,-1,0,0,0,0,-2] (by decide) (by decide)

theorem row37 : TopRow 5 57 61 11 14 :=
  certifyTop [0,3,4,6,8,9,10,11,14,15,16,17,19,21,22,25,31,34,35,37,39,40,41,42,45,46,47,48,50,52,53,56] [0,5,2,0,0,3,0,1,0,0,0,0,-3,1,0,0,0,0,-1,0,-3,0,0,-2,-5,0,-5,-6,-6,6,5,0,5,2,0,0,3,0,1,0,0,0,0,-6,1,0,0,0,0,-1,0,-10,0,0,-2,-10,0,-5,-12,-14,-13,-13] (by decide) (by decide)

theorem row38 : TopRow 5 62 66 11 14 :=
  certifyTop [5,8,9,11,13,14,15,16,19,20,21,22,24,26,27,30,36,39,40,42,44,45,46,47,50,51,52,53,55,57,58,61] [13,13,3,6,5,0,5,2,0,0,3,0,1,0,0,0,0,-3,1,0,0,0,0,-1,0,-3,0,0,-2,-5,0,-5,-6,-6,6,5,0,5,2,0,0,3,0,1,0,0,0,0,-6,1,0,0,0,0,-1,0,-10,0,0,-2,-10,0,-5,-12,-14,-13,-13] (by decide) (by decide)

theorem row39 : TopRow 5 67 74 11 14 :=
  certifyTop [4,5,6,7,10,12,13,14,15,18,19,20,21,23,26,27,28,29,41,42,43,44,47,49,50,51,52,55,56,57,58,60,63,64,65,66] [5,3,4,1,0,0,0,0,-1,3,0,1,0,0,0,0,-3,1,0,0,0,0,-4,0,-3,-5,0,0,0,0,-1,-4,-3,-7,-7,-7,-8,-8,3,4,1,0,0,0,0,-1,3,0,1,0,0,0,0,-3,1,0,0,0,0,-4,0,-3,-5,0,0,0,0,-1,-4,-14,-14,-14,-15,-15,-16] (by decide) (by decide)

theorem row40 : TopRow 5 75 78 11 14 :=
  certifyTop [8,9,10,11,14,16,17,18,19,22,23,24,25,27,30,31,32,33,45,46,47,48,51,53,54,55,56,59,60,61,62,64,67,68,69,70] [8,8,7,7,5,3,4,1,0,0,0,0,-1,3,0,1,0,0,0,0,-3,1,0,0,0,0,-4,0,-3,-5,0,0,0,0,-1,-4,-3,-7,-7,-7,-8,-8,3,4,1,0,0,0,0,-1,3,0,1,0,0,0,0,-3,1,0,0,0,0,-4,0,-3,-5,0,0,0,0,-1,-4,-14,-14,-14,-15,-15,-16] (by decide) (by decide)

theorem row41 : TopRow 5 79 85 11 14 :=
  certifyTop [2,4,5,6,8,12,13,14,15,17,18,20,21,22,23,27,29,30,31,33,47,49,50,51,53,57,58,59,60,62,63,65,66,67,68,72,74,75,76,78] [2,7,0,5,0,0,0,5,0,3,-2,1,0,0,0,0,-1,0,0,1,0,0,0,0,-3,2,-6,0,-5,0,0,0,-5,0,-7,-2,-7,-8,-8,-6,-9,6,8,8,7,2,7,0,5,0,0,0,5,0,3,-2,1,0,0,0,0,-1,0,0,1,0,0,0,0,-3,2,-6,0,-5,0,0,0,-5,0,-16,-2,-16,-8,-8,-6,-18] (by decide) (by decide)

theorem row42 : TopRow 5 86 90 11 14 :=
  certifyTop [7,9,10,11,13,17,18,19,20,22,23,25,26,27,28,32,34,35,36,38,52,54,55,56,58,62,63,64,65,67,68,70,71,72,73,77,79,80,81,83] [9,6,8,8,7,2,7,0,5,0,0,0,5,0,3,-2,1,0,0,0,0,-1,0,0,1,0,0,0,0,-3,2,-6,0,-5,0,0,0,-5,0,-7,-2,-7,-8,-8,-6,-9,6,8,8,7,2,7,0,5,0,0,0,5,0,3,-2,1,0,0,0,0,-1,0,0,1,0,0,0,0,-3,2,-6,0,-5,0,0,0,-5,0,-16,-2,-16,-8,-8,-6,-18] (by decide) (by decide)

theorem row43 : TopRow 5 91 95 11 14 :=
  certifyTop [3,6,7,9,11,12,13,14,17,18,19,20,22,24,25,28,34,37,38,40,42,43,44,45,48,49,50,51,53,55,56,59,65,68,69,71,73,74,75,76,79,80,81,82,84,86,87,90] [3,6,5,0,5,2,0,0,3,0,1,0,0,0,0,-3,1,0,0,0,0,-1,0,-3,0,0,-2,-5,0,-5,-6,-6,6,5,0,5,2,0,0,3,0,1,0,0,0,0,-6,1,0,0,0,0,-1,0,-10,0,0,-2,-10,0,-5,-12,-14,-13,-13,0,5,2,0,0,-14,0,1,0,0,0,0,-6,1,0,0,0,0,-1,0,-17,0,0,-2,-10,0,-18,-18,-17,-19,-13] (by decide) (by decide)

theorem row44 : TopRow 5 96 118 11 14 :=
  certifyTop [7,9,10,11,13,14,16,17,18,20,21,24,26,30,32,33,34,36,37,39,40,41,43,44,47,49,53,55,56,57,59,60,62,63,64,66,67,70,72,76,78,79,80,82,83,85,86,87,89,90,93,95] [10,23,8,23,3,2,5,0,3,0,0,0,2,0,0,-2,0,0,0,-3,0,0,-2,-3,0,-4,0,3,2,5,0,-5,0,0,0,2,0,0,-6,0,0,0,-8,0,0,-2,-3,0,-8,0,-10,2,5,0,-11,0,0,0,2,0,0,-6,0,0,0,-8,0,0,-12,-13,0,-15,0,-13,2,5,0,-17,0,0,0,-17,0,0,-6,0,0,0,-16,0,0,-12,-13,0,-15,0,-20,-21,-18,-23,-20,-23,-23,-23,-21,-23,-23,-25,-23,-23,-23,-26,-23,-23,-25,-26,-23,-27,-23] (by decide) (by decide)

theorem row45 : TopRow 5 119 152 11 14 :=
  certifyTop [0,3,4,6,8,9,10,11,14,15,16,17,19,21,22,25,31,34,35,37,39,40,41,42,45,46,47,48,50,52,53,56,62,65,66,68,70,71,72,73,76,77,78,79,81,83,84,87,93,96,97,99,101,102,103,104,107,108,109,110,112,114,115,118] [0,5,2,0,0,3,0,1,0,0,0,0,-3,1,0,0,0,0,-1,0,-3,0,0,-2,-5,0,-5,-6,-6,6,5,0,5,2,0,0,3,0,1,0,0,0,0,-6,1,0,0,0,0,-1,0,-10,0,0,-2,-10,0,-5,-12,-14,-13,-13,0,5,2,0,0,-14,0,1,0,0,0,0,-6,1,0,0,0,0,-1,0,-17,0,0,-2,-10,0,-18,-18,-17,-19,-13,0,-21,2,0,0,-21,0,1,0,0,0,0,-6,-25,0,0,0,0,-1,0,-17,0,0,-2,-10,0,-18,-18,-28,-25,-26,-31,-26,-29,-31,-31,-28,-31,-30,-31,-31,-31,-31,-34,-30,-31,-31,-31,-31,-32,-31,-34,-31,-31,-33,-36,-31,-36,-37,-37] (by decide) (by decide)

theorem row46 : TopRow 5 153 186 11 14 :=
  certifyTop [34,37,38,40,42,43,44,45,48,49,50,51,53,55,56,59,65,68,69,71,73,74,75,76,79,80,81,82,84,86,87,90,96,99,100,102,104,105,106,107,110,111,112,113,115,117,118,121,127,130,131,133,135,136,137,138,141,142,143,144,146,148,149,152] [34,37,36,31,36,33,31,31,34,31,32,31,31,31,31,25,32,31,31,31,31,30,31,14,31,31,29,21,31,13,13,3,6,5,0,5,2,0,0,3,0,1,0,0,0,0,-3,1,0,0,0,0,-1,0,-3,0,0,-2,-5,0,-5,-6,-6,6,5,0,5,2,0,0,3,0,1,0,0,0,0,-6,1,0,0,0,0,-1,0,-10,0,0,-2,-10,0,-5,-12,-14,-13,-13,0,5,2,0,0,-14,0,1,0,0,0,0,-6,1,0,0,0,0,-1,0,-17,0,0,-2,-10,0,-18,-18,-17,-19,-13,0,-21,2,0,0,-21,0,1,0,0,0,0,-6,-25,0,0,0,0,-1,0,-17,0,0,-2,-10,0,-18,-18,-28,-25,-26,-31,-26,-29,-31,-31,-28,-31,-30,-31,-31,-31,-31,-34,-30,-31,-31,-31,-31,-32,-31,-34,-31,-31,-33,-36,-31,-36,-37,-37] (by decide) (by decide)

end Endpoint142

namespace Endpoint142

/-- A purely integral form of the common 3/2 prefactor.
For alpha = log_b c >= p/q, each witness satisfies
 |A| = w c^t < (3/2) l^(p/q) c^t <= (3/2) n^alpha. -/
def Prefactor (k b c p q : Nat) : Prop :=
  ∀ n : Nat, 0 < n → ∃ l t w : Nat, 0 < l ∧ l*b^t ≤ n ∧
    (2*w)^q < 3^q * l^p ∧ ∃ A, IsMaximalAPFree k n A ∧ A.length = w*c^t

def Table (k b p q : Nat) : Prop :=
  ∀ m : Nat, k-1 ≤ m → m < b*(k-1) →
    ∃ l r, 0 < l ∧ l ≤ m ∧ m ≤ r ∧ TopRow k l r p q

theorem fromTable {k b p q : Nat} {G : List Nat}
    (h : checkGenerator k b 0 G = true) (tab : Table k b p q)
    (small : ∀ x : Nat, 0 < x → x < k-1 → (2*x)^q < 3^q*x^p) :
    Prefactor k b G.length p q := by
  intro n hn
  obtain ⟨hk,hb,_⟩ := checked h
  by_cases hn' : k-1 ≤ n
  · obtain ⟨m,t,hm,hm',lo,hi⟩ := scale (a:=k-1) (by omega) hb n hn'
    obtain ⟨l,r,hl,hlm,hmr,S,ha,hc,hw⟩ := tab m hm hm'
    obtain ⟨A,he,hh⟩ := band h ha hc t
    have hlo : l*b^t ≤ n := Nat.le_trans (Nat.mul_le_mul_right _ hlm) lo
    have hhi : n ≤ (r+1)*b^t := Nat.le_trans (Nat.le_of_lt hi)
        (Nat.mul_le_mul_right _ (show m+1 ≤ r+1 by omega))
    exact ⟨l,t,S.length,hl,hlo,hw,A,hh n hlo hhi,he⟩
  · refine ⟨n,0,n,hn,by simp,small n hn (by omega),List.range n,?_,by simp⟩
    refine ⟨⟨List.nodup_range,fun _ hx => List.mem_range.mp hx,?_⟩,?_⟩
    · intro a d hd hall
      have hh := List.mem_range.mp (hall (k-1) (by omega))
      have hle := Nat.mul_le_mul_left (k-1) (show 1 ≤ d from hd)
      rw [Nat.mul_one] at hle
      omega
    · intro x hx hnot
      exact False.elim (hnot (List.mem_range.mpr hx))

theorem table4 : Table 4 5 15 22 := by
  intro m hm hb
  by_cases h0 : m ≤ 3
  · exact ⟨3,3,by decide,by omega,h0,row0⟩
  by_cases h1 : m ≤ 4
  · exact ⟨4,4,by decide,by omega,h1,row1⟩
  by_cases h2 : m ≤ 6
  · exact ⟨5,6,by decide,by omega,h2,row2⟩
  by_cases h3 : m ≤ 8
  · exact ⟨7,8,by decide,by omega,h3,row3⟩
  by_cases h4 : m ≤ 9
  · exact ⟨9,9,by decide,by omega,h4,row4⟩
  by_cases h5 : m ≤ 10
  · exact ⟨10,10,by decide,by omega,h5,row5⟩
  by_cases h6 : m ≤ 12
  · exact ⟨11,12,by decide,by omega,h6,row6⟩
  by_cases h7 : m ≤ 16
  · exact ⟨13,16,by decide,by omega,h7,row7⟩
  omega

theorem table5 : Table 5 45 11 14 := by
  intro m hm hb
  by_cases h8 : m ≤ 4
  · exact ⟨4,4,by decide,by omega,h8,row8⟩
  by_cases h9 : m ≤ 5
  · exact ⟨5,5,by decide,by omega,h9,row9⟩
  by_cases h10 : m ≤ 6
  · exact ⟨6,6,by decide,by omega,h10,row10⟩
  by_cases h11 : m ≤ 7
  · exact ⟨7,7,by decide,by omega,h11,row11⟩
  by_cases h12 : m ≤ 8
  · exact ⟨8,8,by decide,by omega,h12,row12⟩
  by_cases h13 : m ≤ 9
  · exact ⟨9,9,by decide,by omega,h13,row13⟩
  by_cases h14 : m ≤ 10
  · exact ⟨10,10,by decide,by omega,h14,row14⟩
  by_cases h15 : m ≤ 11
  · exact ⟨11,11,by decide,by omega,h15,row15⟩
  by_cases h16 : m ≤ 12
  · exact ⟨12,12,by decide,by omega,h16,row16⟩
  by_cases h17 : m ≤ 13
  · exact ⟨13,13,by decide,by omega,h17,row17⟩
  by_cases h18 : m ≤ 14
  · exact ⟨14,14,by decide,by omega,h18,row18⟩
  by_cases h19 : m ≤ 15
  · exact ⟨15,15,by decide,by omega,h19,row19⟩
  by_cases h20 : m ≤ 16
  · exact ⟨16,16,by decide,by omega,h20,row20⟩
  by_cases h21 : m ≤ 17
  · exact ⟨17,17,by decide,by omega,h21,row21⟩
  by_cases h22 : m ≤ 22
  · exact ⟨18,22,by decide,by omega,h22,row22⟩
  by_cases h23 : m ≤ 27
  · exact ⟨23,27,by decide,by omega,h23,row23⟩
  by_cases h24 : m ≤ 35
  · exact ⟨28,35,by decide,by omega,h24,row24⟩
  by_cases h25 : m ≤ 42
  · exact ⟨36,42,by decide,by omega,h25,row25⟩
  by_cases h26 : m ≤ 45
  · exact ⟨43,45,by decide,by omega,h26,row26⟩
  by_cases h27 : m ≤ 47
  · exact ⟨46,47,by decide,by omega,h27,row27⟩
  by_cases h28 : m ≤ 48
  · exact ⟨48,48,by decide,by omega,h28,row28⟩
  by_cases h29 : m ≤ 49
  · exact ⟨49,49,by decide,by omega,h29,row29⟩
  by_cases h30 : m ≤ 50
  · exact ⟨50,50,by decide,by omega,h30,row30⟩
  by_cases h31 : m ≤ 51
  · exact ⟨51,51,by decide,by omega,h31,row31⟩
  by_cases h32 : m ≤ 52
  · exact ⟨52,52,by decide,by omega,h32,row32⟩
  by_cases h33 : m ≤ 53
  · exact ⟨53,53,by decide,by omega,h33,row33⟩
  by_cases h34 : m ≤ 54
  · exact ⟨54,54,by decide,by omega,h34,row34⟩
  by_cases h35 : m ≤ 55
  · exact ⟨55,55,by decide,by omega,h35,row35⟩
  by_cases h36 : m ≤ 56
  · exact ⟨56,56,by decide,by omega,h36,row36⟩
  by_cases h37 : m ≤ 61
  · exact ⟨57,61,by decide,by omega,h37,row37⟩
  by_cases h38 : m ≤ 66
  · exact ⟨62,66,by decide,by omega,h38,row38⟩
  by_cases h39 : m ≤ 74
  · exact ⟨67,74,by decide,by omega,h39,row39⟩
  by_cases h40 : m ≤ 78
  · exact ⟨75,78,by decide,by omega,h40,row40⟩
  by_cases h41 : m ≤ 85
  · exact ⟨79,85,by decide,by omega,h41,row41⟩
  by_cases h42 : m ≤ 90
  · exact ⟨86,90,by decide,by omega,h42,row42⟩
  by_cases h43 : m ≤ 95
  · exact ⟨91,95,by decide,by omega,h43,row43⟩
  by_cases h44 : m ≤ 118
  · exact ⟨96,118,by decide,by omega,h44,row44⟩
  by_cases h45 : m ≤ 152
  · exact ⟨119,152,by decide,by omega,h45,row45⟩
  by_cases h46 : m ≤ 186
  · exact ⟨153,186,by decide,by omega,h46,row46⟩
  omega

theorem fourPrefactor : Prefactor 4 5 3 15 22 := by
  apply fromTable test4 table4
  intro x hx h
  have : x = 1 ∨ x = 2 := by omega
  rcases this with rfl | rfl <;> decide

theorem fivePrefactor : Prefactor 5 45 20 11 14 := by
  apply fromTable test5 table5
  intro x hx h
  have : x = 1 ∨ x = 2 ∨ x = 3 := by omega
  rcases this with rfl | rfl | rfl <;> decide

#print axioms fourPrefactor
#print axioms fivePrefactor
end Endpoint142
