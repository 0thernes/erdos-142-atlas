/-!
# Strict Avoider–Enforcer k-AP Game Theory & Verified DAG Engine

Zero-Mathlib, zero-`native_decide` Lean 4.35.0 formalization of strict Avoider–Enforcer
games on `[0..N-1]` avoiding `k`-term arithmetic progressions (`HasKAP N k av`).

Proves:
- **Exact Game Trees & Mutual Exclusion:** `EnforcerWins`, `AvoiderWins`, `not_both_win`, `game_determinacy`.
- **Theorem B.1 (`enforcer_step2_monotonicity`):** For EVERY `N, k, avTurn`,
  `EnforcerWins N k avTurn 0 0 → EnforcerWins (N + 2) k avTurn 0 0` (exact pairing-reduction proof!).
- **Theorem B.2 (`enforcer_shift1_af_to_ef`):** For EVERY `N, k`,
  `EnforcerWins N k true 0 0 → EnforcerWins (N + 1) k false 0 0`.
- **Corollary B.3 (`avoider_step2_down`, `avoider_shift1_ef_to_af`):** Exact dual contrapositives for Avoider.
- **Reflection Symmetry Invariance:** `enforcer_rev`, `avoider_rev`.
- **Dangling-Mate Pairing Leaf (`checkPairingLeaf_sound`):** O(1) Avoider-win leaf for even and odd boards.
- **Poison-Pigeonhole + Disjoint-Packing Leaf (`checkEnfPigeonLeaf_sound`):** O(1) Enforcer-win leaf.
- **O(log M) Bottom-Up Binary-Trie DAG Verifiers (`checkEnfDAG_sound`, `checkAvDAG_sound`).**
-/

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 1000000

namespace AvoiderEnforcer

/-! ## 1. Literal Game Rules & Exact Winning Predicates -/

def isEmptySq (N av enf x : Nat) : Prop :=
  x < N ∧ av.testBit x = false ∧ enf.testBit x = false

def HasKAP (N k av : Nat) : Prop :=
  ∃ a d : Nat, 0 < d ∧ a + (k - 1) * d < N ∧ ∀ t < k, av.testBit (a + t * d) = true

inductive EnforcerWins (N k : Nat) : Bool → Nat → Nat → Prop where
  | done {t av enf} : HasKAP N k av → EnforcerWins N k t av enf
  | avMove {av enf} :
      (∃ x, isEmptySq N av enf x) →
      (∀ x, isEmptySq N av enf x → EnforcerWins N k false (av ||| (1 <<< x)) enf) →
      EnforcerWins N k true av enf
  | enfMove {av enf} (x : Nat) :
      isEmptySq N av enf x →
      EnforcerWins N k true av (enf ||| (1 <<< x)) →
      EnforcerWins N k false av enf

inductive AvoiderWins (N k : Nat) : Bool → Nat → Nat → Prop where
  | full {t av enf} :
      ¬ HasKAP N k av →
      (∀ x, ¬ isEmptySq N av enf x) →
      AvoiderWins N k t av enf
  | avMove {av enf} (x : Nat) :
      ¬ HasKAP N k av →
      isEmptySq N av enf x →
      AvoiderWins N k false (av ||| (1 <<< x)) enf →
      AvoiderWins N k true av enf
  | enfMove {av enf} :
      ¬ HasKAP N k av →
      (∀ x, isEmptySq N av enf x → AvoiderWins N k true av (enf ||| (1 <<< x))) →
      AvoiderWins N k false av enf

theorem not_both_win {N k t av enf}
    (hE : EnforcerWins N k t av enf) (hA : AvoiderWins N k t av enf) : False := by
  induction hE with
  | done hAP =>
    cases hA with
    | full hno _ => exact hno hAP
    | avMove _ hno _ _ => exact hno hAP
    | enfMove hno _ => exact hno hAP
  | avMove hex _ ih =>
    cases hA with
    | full _ hnone => obtain ⟨x, hx⟩ := hex; exact hnone x hx
    | avMove x _ hx hA' => exact ih x hx hA'
  | enfMove x hx _ ih =>
    cases hA with
    | full _ hnone => exact hnone x hx
    | enfMove _ hall => exact ih (hall x hx)

def popcountN (N m : Nat) : Nat :=
  ((List.range N).filter (fun i => m.testBit i)).length

def emptyCount (N av enf : Nat) : Nat :=
  ((List.range N).filter (fun i => !av.testBit i && !enf.testBit i)).length

private theorem testBit_or_one_shift (m x i : Nat) :
    (m ||| (1 <<< x)).testBit i = (m.testBit i || decide (x = i)) := by
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]

private theorem emptyCount_pos_iff (N av enf : Nat) :
    0 < emptyCount N av enf ↔ ∃ x, isEmptySq N av enf x := by
  unfold emptyCount isEmptySq
  constructor
  · intro hpos
    have hne : ((List.range N).filter (fun i => !av.testBit i && !enf.testBit i)) ≠ [] := by
      intro h; rw [h] at hpos; simp at hpos
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
    rw [List.mem_filter, List.mem_range] at hx
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hx
    exact ⟨x, hx.1, hx.2.1, hx.2.2⟩
  · rintro ⟨x, hxN, hav, henf⟩
    have hmem : x ∈ (List.range N).filter (fun i => !av.testBit i && !enf.testBit i) := by
      rw [List.mem_filter, List.mem_range]
      exact ⟨hxN, by simp [hav, henf]⟩
    cases hlen : ((List.range N).filter (fun i => !av.testBit i && !enf.testBit i)).length with
    | zero =>
      have hnil := List.eq_nil_of_length_eq_zero hlen
      rw [hnil] at hmem; cases hmem
    | succ _ => omega

private theorem filter_dec_one (L : List Nat) (p q : Nat → Bool) (x : Nat)
    (hnd : L.Nodup) (hx : x ∈ L)
    (hpx : p x = true) (hqx : q x = false)
    (hother : ∀ y ∈ L, y ≠ x → q y = p y) :
    (L.filter p).length = (L.filter q).length + 1 := by
  induction L with
  | nil => cases hx
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.filter_cons]
    by_cases hax : a = x
    · subst hax
      have heq : as.filter q = as.filter p := by
        apply List.filter_congr
        intro y hy
        exact hother y (List.mem_cons_of_mem a hy) (fun h => hnd.1 (h ▸ hy))
      simp [hpx, hqx, heq]
    · have hxa : x ∈ as := by
        rcases List.mem_cons.mp hx with rfl | hm
        · exact absurd rfl hax
        · exact hm
      have hqa : q a = p a := hother a List.mem_cons_self hax
      have hrec := ih hnd.2 hxa (fun y hy hne => hother y (List.mem_cons_of_mem a hy) hne)
      rw [hqa]
      cases p a <;> simp <;> omega

private theorem emptyCount_claim_av {N av enf x : Nat} (hx : isEmptySq N av enf x) :
    emptyCount N (av ||| (1 <<< x)) enf + 1 = emptyCount N av enf := by
  unfold emptyCount
  symm
  apply filter_dec_one (List.range N) _ _ x List.nodup_range (List.mem_range.mpr hx.1)
  · simp [hx.2.1, hx.2.2]
  · rw [testBit_or_one_shift]; simp
  · intro y _ hne
    have hne' : x ≠ y := Ne.symm hne
    rw [testBit_or_one_shift]; simp [hne']

private theorem emptyCount_claim_enf {N av enf x : Nat} (hx : isEmptySq N av enf x) :
    emptyCount N av (enf ||| (1 <<< x)) + 1 = emptyCount N av enf := by
  unfold emptyCount
  symm
  apply filter_dec_one (List.range N) _ _ x List.nodup_range (List.mem_range.mpr hx.1)
  · simp [hx.2.1, hx.2.2]
  · rw [testBit_or_one_shift]; simp
  · intro y _ hne
    have hne' : x ≠ y := Ne.symm hne
    rw [testBit_or_one_shift]; simp [hne']

theorem game_determinacy (N k : Nat) :
    ∀ (m : Nat) (t : Bool) (av enf : Nat), emptyCount N av enf = m →
      EnforcerWins N k t av enf ∨ AvoiderWins N k t av enf
  | 0, t, av, enf, hm => by
    by_cases hAP : HasKAP N k av
    · exact Or.inl (.done hAP)
    · right
      apply AvoiderWins.full hAP
      intro x hx
      have hpos := (emptyCount_pos_iff N av enf).mpr ⟨x, hx⟩
      omega
  | m + 1, t, av, enf, hm => by
    by_cases hAP : HasKAP N k av
    · exact Or.inl (.done hAP)
    · have hex : ∃ x, isEmptySq N av enf x := (emptyCount_pos_iff N av enf).mp (by omega)
      cases t with
      | true =>
        by_cases hA : ∃ x, isEmptySq N av enf x ∧ AvoiderWins N k false (av ||| (1 <<< x)) enf
        · obtain ⟨x, hx, hAw⟩ := hA
          exact Or.inr (.avMove x hAP hx hAw)
        · left
          apply EnforcerWins.avMove hex
          intro x hx
          have hdec := emptyCount_claim_av hx
          rcases game_determinacy N k m false (av ||| (1 <<< x)) enf (by omega) with hE | hAw
          · exact hE
          · exact absurd ⟨x, hx, hAw⟩ hA
      | false =>
        by_cases hE : ∃ x, isEmptySq N av enf x ∧ EnforcerWins N k true av (enf ||| (1 <<< x))
        · obtain ⟨x, hx, hEw⟩ := hE
          exact Or.inl (.enfMove x hx hEw)
        · right
          apply AvoiderWins.enfMove hAP
          intro x hx
          have hdec := emptyCount_claim_enf hx
          rcases game_determinacy N k m true av (enf ||| (1 <<< x)) (by omega) with hEw | hAw
          · exact absurd ⟨x, hx, hEw⟩ hE
          · exact hAw

theorem avoiderWins_iff_not_enforcerWins (N k : Nat) (t : Bool) (av enf : Nat) :
    AvoiderWins N k t av enf ↔ ¬ EnforcerWins N k t av enf := by
  constructor
  · intro hA hE; exact not_both_win hE hA
  · intro hno
    rcases game_determinacy N k (emptyCount N av enf) t av enf rfl with hE | hA
    · exact absurd hE hno
    · exact hA

/-! ## 2. Universal Structural Theorems (B.1, B.2, B.3) -/

private theorem hasKAP_mono_N {N M k av : Nat} (hNM : N ≤ M) (h : HasKAP N k av) : HasKAP M k av := by
  obtain ⟨a, d, hd, hlt, hall⟩ := h
  exact ⟨a, d, hd, by omega, hall⟩

private theorem hasKAP_mono_set {N k av av' : Nat}
    (hsub : ∀ i < N, av.testBit i = true → av'.testBit i = true)
    (h : HasKAP N k av) : HasKAP N k av' := by
  obtain ⟨a, d, hd, hlt, hall⟩ := h
  refine ⟨a, d, hd, hlt, fun t ht => hsub _ ?_ (hall t ht)⟩
  have h1 : t * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
  omega

private theorem enforcer_embed_occupied_top {N k : Nat} {t : Bool} {av enf : Nat}
    (hhi : ∀ i ≥ N, av.testBit i = false ∧ enf.testBit i = false)
    (hE : EnforcerWins N k t av enf) :
    EnforcerWins (N + 1) k t av (enf ||| (1 <<< N)) := by
  induction hE with
  | done hAP => exact .done (hasKAP_mono_N (by omega) hAP)
  | @avMove av enf hex _ ih =>
    have hex' : ∃ x, isEmptySq (N + 1) av (enf ||| (1 <<< N)) x := by
      obtain ⟨x, hxN, hav, henf⟩ := hex
      exact ⟨x, by omega, hav, by rw [testBit_or_one_shift, henf]; simp [show N ≠ x by omega]⟩
    apply EnforcerWins.avMove hex'
    intro x ⟨hxN1, hav, henf⟩
    have hxne : x ≠ N := by
      intro h; subst h; rw [testBit_or_one_shift] at henf; simp at henf
    have hxN : x < N := by omega
    have henf0 : enf.testBit x = false := by
      rw [testBit_or_one_shift] at henf
      have hne : N ≠ x := Ne.symm hxne
      simpa [hne] using henf
    have hhi' : ∀ i ≥ N, (av ||| (1 <<< x)).testBit i = false ∧ enf.testBit i = false := by
      intro i hi
      refine ⟨?_, (hhi i hi).2⟩
      rw [testBit_or_one_shift, (hhi i hi).1]
      have hne : x ≠ i := by omega
      simp [hne]
    exact ih x ⟨hxN, hav, henf0⟩ hhi'
  | @enfMove av enf x hx _ ih =>
    have hxN := hx.1
    have hx' : isEmptySq (N + 1) av (enf ||| (1 <<< N)) x :=
      ⟨by omega, hx.2.1, by rw [testBit_or_one_shift, hx.2.2]; simp [show N ≠ x by omega]⟩
    have hhi' : ∀ i ≥ N, av.testBit i = false ∧ (enf ||| (1 <<< x)).testBit i = false := by
      intro i hi
      refine ⟨(hhi i hi).1, ?_⟩
      rw [testBit_or_one_shift, (hhi i hi).2]
      have hne : x ≠ i := by omega
      simp [hne]
    have hcomm : (enf ||| (1 <<< N)) ||| (1 <<< x) = (enf ||| (1 <<< x)) ||| (1 <<< N) := by
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_or]
      cases enf.testBit i <;> cases (1 <<< N).testBit i <;> cases (1 <<< x).testBit i <;> rfl
    apply EnforcerWins.enfMove x hx'
    rw [hcomm]
    exact ih hhi'

/-- **Theorem B.2 (`enforcer_shift1_af_to_ef`):**
    If Enforcer wins on `[0..N-1]` with Avoider moving first, then Enforcer wins on `[0..N]`
    with Enforcer moving first (by claiming square `N` on move 1). -/
theorem enforcer_shift1_af_to_ef (N k : Nat) (h : EnforcerWins N k true 0 0) :
    EnforcerWins (N + 1) k false 0 0 := by
  have hxN : isEmptySq (N + 1) 0 0 N := ⟨by omega, by simp, by simp⟩
  have hhi : ∀ i ≥ N, (0 : Nat).testBit i = false ∧ (0 : Nat).testBit i = false := fun _ _ => ⟨by simp, by simp⟩
  exact EnforcerWins.enfMove N hxN (enforcer_embed_occupied_top hhi h)

private theorem enforcer_embed_top2_occupied {N k : Nat} {t : Bool} {av enf : Nat}
    (hhi : ∀ i ≥ N, av.testBit i = false ∧ enf.testBit i = false)
    (hE : EnforcerWins N k t av enf) :
    ∀ (avE enfE : Nat),
      (∀ i < N, avE.testBit i = false ∧ enfE.testBit i = false) →
      (avE ||| enfE).testBit N = true →
      (avE ||| enfE).testBit (N + 1) = true →
      EnforcerWins (N + 2) k t (av ||| avE) (enf ||| enfE) := by
  induction hE with
  | @done t av enf hAP =>
    intro avE enfE _ _ _
    apply EnforcerWins.done
    apply hasKAP_mono_set (av := av)
    · intro i _ hi; rw [Nat.testBit_or, hi]; rfl
    · exact hasKAP_mono_N (by omega) hAP
  | @avMove av enf hex _ ih =>
    intro avE enfE hlow hN hN1
    have hex' : ∃ x, isEmptySq (N + 2) (av ||| avE) (enf ||| enfE) x := by
      obtain ⟨x, hxN, hav, henf⟩ := hex
      exact ⟨x, by omega, by rw [Nat.testBit_or, hav, (hlow x hxN).1]; rfl,
             by rw [Nat.testBit_or, henf, (hlow x hxN).2]; rfl⟩
    apply EnforcerWins.avMove hex'
    intro x ⟨hxN2, hav, henf⟩
    have hxN : x < N := by
      by_cases hlt : x < N
      · exact hlt
      · exfalso
        have hcas : x = N ∨ x = N + 1 := by omega
        rw [Nat.testBit_or, Bool.or_eq_false_iff] at hav henf
        rcases hcas with rfl | rfl
        · rw [Nat.testBit_or, hav.2, henf.2] at hN; exact Bool.noConfusion hN
        · rw [Nat.testBit_or, hav.2, henf.2] at hN1; exact Bool.noConfusion hN1
    rw [Nat.testBit_or, Bool.or_eq_false_iff] at hav henf
    have hhi' : ∀ i ≥ N, (av ||| (1 <<< x)).testBit i = false ∧ enf.testBit i = false := by
      intro i hi
      refine ⟨?_, (hhi i hi).2⟩
      rw [testBit_or_one_shift, (hhi i hi).1]
      have hne : x ≠ i := by omega
      simp [hne]
    have hcomm : (av ||| avE) ||| (1 <<< x) = (av ||| (1 <<< x)) ||| avE := by
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_or]
      cases av.testBit i <;> cases avE.testBit i <;> cases (1 <<< x).testBit i <;> rfl
    rw [hcomm]
    exact ih x ⟨hxN, hav.1, henf.1⟩ hhi' avE enfE hlow hN hN1
  | @enfMove av enf x hx _ ih =>
    intro avE enfE hlow hN hN1
    have hxN := hx.1
    have hx' : isEmptySq (N + 2) (av ||| avE) (enf ||| enfE) x :=
      ⟨by omega, by rw [Nat.testBit_or, hx.2.1, (hlow x hxN).1]; rfl,
       by rw [Nat.testBit_or, hx.2.2, (hlow x hxN).2]; rfl⟩
    have hhi' : ∀ i ≥ N, av.testBit i = false ∧ (enf ||| (1 <<< x)).testBit i = false := by
      intro i hi
      refine ⟨(hhi i hi).1, ?_⟩
      rw [testBit_or_one_shift, (hhi i hi).2]
      have hne : x ≠ i := by omega
      simp [hne]
    have hcomm : (enf ||| enfE) ||| (1 <<< x) = (enf ||| (1 <<< x)) ||| enfE := by
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_or]
      cases enf.testBit i <;> cases enfE.testBit i <;> cases (1 <<< x).testBit i <;> rfl
    apply EnforcerWins.enfMove x hx'
    rw [hcomm]
    exact ih hhi' avE enfE hlow hN hN1

private theorem enforcer_embed_top2_empty {N k : Nat} {t : Bool} {av enf : Nat}
    (hhi : ∀ i ≥ N, av.testBit i = false ∧ enf.testBit i = false)
    (hE : EnforcerWins N k t av enf) :
    EnforcerWins (N + 2) k t av enf := by
  induction hE with
  | done hAP => exact .done (hasKAP_mono_N (by omega) hAP)
  | @avMove av enf hex hall ih =>
    have hex' : ∃ x, isEmptySq (N + 2) av enf x := by
      obtain ⟨x, hxN, hav, henf⟩ := hex; exact ⟨x, by omega, hav, henf⟩
    apply EnforcerWins.avMove hex'
    intro x ⟨hxN2, hav, henf⟩
    by_cases hxN : x < N
    · have hhi' : ∀ i ≥ N, (av ||| (1 <<< x)).testBit i = false ∧ enf.testBit i = false := by
        intro i hi
        refine ⟨?_, (hhi i hi).2⟩
        rw [testBit_or_one_shift, (hhi i hi).1]
        simp [show x ≠ i by omega]
      exact ih x ⟨hxN, hav, henf⟩ hhi'
    · have hcas : x = N ∨ x = N + 1 := by omega
      rcases hcas with hxEq | hxEq
      · rw [hxEq]
        have hm : isEmptySq (N + 2) (av ||| (1 <<< N)) enf (N + 1) := by
          refine ⟨by omega, ?_, (hhi (N + 1) (by omega)).2⟩
          rw [testBit_or_one_shift, (hhi (N + 1) (by omega)).1]
          simp
        apply EnforcerWins.enfMove (N + 1) hm
        apply enforcer_embed_top2_occupied hhi (.avMove hex hall) (1 <<< N) (1 <<< (N + 1))
        · intro i hi
          rw [Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.testBit_two_pow, Nat.testBit_two_pow]
          exact ⟨decide_eq_false (by omega), decide_eq_false (by omega)⟩
        · rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]; simp
        · rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.testBit_two_pow, Nat.testBit_two_pow]; simp
      · rw [hxEq]
        have hm : isEmptySq (N + 2) (av ||| (1 <<< (N + 1))) enf N := by
          refine ⟨by omega, ?_, (hhi N (by omega)).2⟩
          rw [testBit_or_one_shift, (hhi N (by omega)).1]
          simp
        apply EnforcerWins.enfMove N hm
        apply enforcer_embed_top2_occupied hhi (.avMove hex hall) (1 <<< (N + 1)) (1 <<< N)
        · intro i hi
          rw [Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.testBit_two_pow, Nat.testBit_two_pow]
          exact ⟨decide_eq_false (by omega), decide_eq_false (by omega)⟩
        · rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.testBit_two_pow, Nat.testBit_two_pow]; simp
        · rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]; simp
  | @enfMove av enf x hx _ ih =>
    have hxN := hx.1
    have hx' : isEmptySq (N + 2) av enf x := ⟨by omega, hx.2.1, hx.2.2⟩
    have hhi' : ∀ i ≥ N, av.testBit i = false ∧ (enf ||| (1 <<< x)).testBit i = false := by
      intro i hi
      refine ⟨(hhi i hi).1, ?_⟩
      rw [testBit_or_one_shift, (hhi i hi).2]
      have hne : x ≠ i := by omega
      simp [hne]
    exact EnforcerWins.enfMove x hx' (ih hhi')

/-- **THEOREM B.1 (Universal Parity-Preserving Step-2 Monotonicity for ALL `N, k, t`):**
    Strict Avoider–Enforcer splits into two independent monotone parity chains! -/
theorem enforcer_step2_monotonicity (N k : Nat) (t : Bool) (h : EnforcerWins N k t 0 0) :
    EnforcerWins (N + 2) k t 0 0 :=
  enforcer_embed_top2_empty (fun _ _ => ⟨Nat.zero_testBit _, Nat.zero_testBit _⟩) h

theorem enforcer_step2_iter (N k : Nat) (t : Bool) (h : EnforcerWins N k t 0 0) :
    ∀ m : Nat, EnforcerWins (N + 2 * m) k t 0 0
  | 0 => h
  | m + 1 => by
    have hrec := enforcer_step2_iter N k t h m
    have h2 := enforcer_step2_monotonicity (N + 2 * m) k t hrec
    have heq : N + 2 * m + 2 = N + 2 * (m + 1) := by omega
    rwa [heq] at h2

theorem avoider_step2_down (N k : Nat) (t : Bool) (h : AvoiderWins (N + 2) k t 0 0) :
    AvoiderWins N k t 0 0 := by
  rw [avoiderWins_iff_not_enforcerWins] at h ⊢
  intro hE
  exact h (enforcer_step2_monotonicity N k t hE)

theorem avoider_shift1_ef_to_af (N k : Nat) (h : AvoiderWins (N + 1) k false 0 0) :
    AvoiderWins N k true 0 0 := by
  rw [avoiderWins_iff_not_enforcerWins] at h ⊢
  intro hE
  exact h (enforcer_shift1_af_to_ef N k hE)

/-! ## 3. Reflection Symmetry Invariance (`x ↦ N - 1 - x`) -/

def revMaskAux (N m : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => revMaskAux N m i ||| (if m.testBit i then (1 <<< (N - 1 - i)) else 0)

def revMask (N m : Nat) : Nat := revMaskAux N m N

private theorem revMaskAux_testBit (N m : Nat) :
    ∀ (r j : Nat), r ≤ N →
      (revMaskAux N m r).testBit j =
        (decide (N - r ≤ j ∧ j < N) && m.testBit (N - 1 - j))
  | 0, j, _ => by
    unfold revMaskAux
    have hfls : decide (N - 0 ≤ j ∧ j < N) = false := decide_eq_false (by omega)
    rw [hfls]; simp
  | r + 1, j, hr => by
    unfold revMaskAux
    rw [Nat.testBit_or, revMaskAux_testBit N m r j (by omega)]
    by_cases h1 : j = N - 1 - r
    · subst h1
      have hfls : decide (N - r ≤ N - 1 - r ∧ N - 1 - r < N) = false := decide_eq_false (by omega)
      have htru : decide (N - (r + 1) ≤ N - 1 - r ∧ N - 1 - r < N) = true := decide_eq_true (by omega)
      have hidx : N - 1 - (N - 1 - r) = r := by omega
      rw [hfls, htru, hidx]
      cases hmr : m.testBit r <;> simp [Nat.one_shiftLeft]
    · have hne : N - 1 - r ≠ j := fun h => h1 h.symm
      have hiff : decide (N - (r + 1) ≤ j ∧ j < N) = decide (N - r ≤ j ∧ j < N) := by
        by_cases hc : N - r ≤ j ∧ j < N
        · rw [decide_eq_true (by omega), decide_eq_true hc]
        · rw [decide_eq_false (by omega), decide_eq_false hc]
      rw [hiff]
      cases hmr : m.testBit r <;> simp [Nat.one_shiftLeft, hne]

theorem revMask_testBit {N m j : Nat} (hj : j < N) :
    (revMask N m).testBit j = m.testBit (N - 1 - j) := by
  unfold revMask
  rw [revMaskAux_testBit N m N j (Nat.le_refl N)]
  have htru : decide (N - N ≤ j ∧ j < N) = true := decide_eq_true (by omega)
  rw [htru, Bool.true_and]

private theorem hasKAP_rev {N k av : Nat} (h : HasKAP N k av) : HasKAP N k (revMask N av) := by
  obtain ⟨a, d, hd, hlt, hall⟩ := h
  refine ⟨N - 1 - (a + (k - 1) * d), d, hd, ?_, ?_⟩
  · omega
  · intro t ht
    have hlt2 : N - 1 - (a + (k - 1) * d) + t * d < N := by
      have : t * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
      omega
    rw [revMask_testBit hlt2]
    have hidx : N - 1 - (N - 1 - (a + (k - 1) * d) + t * d) = a + (k - 1 - t) * d := by
      have h1 : (k - 1 - t) * d + t * d = (k - 1) * d := by
        rw [← Nat.add_mul]; congr 1; omega
      omega
    rw [hidx]
    exact hall (k - 1 - t) (by omega)

private theorem isEmptySq_rev {N av enf x : Nat} (hx : isEmptySq N av enf x) :
    isEmptySq N (revMask N av) (revMask N enf) (N - 1 - x) := by
  have hxN := hx.1
  refine ⟨by omega, ?_, ?_⟩
  · rw [revMask_testBit (by omega)]
    have heq : N - 1 - (N - 1 - x) = x := by omega
    rw [heq]; exact hx.2.1
  · rw [revMask_testBit (by omega)]
    have heq : N - 1 - (N - 1 - x) = x := by omega
    rw [heq]; exact hx.2.2

private theorem revMask_or_bit {N m x : Nat} (hx : x < N) :
    revMask N (m ||| (1 <<< x)) = revMask N m ||| (1 <<< (N - 1 - x)) := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < N
  · rw [revMask_testBit hj, testBit_or_one_shift, testBit_or_one_shift, revMask_testBit hj]
    have hiff : decide (x = N - 1 - j) = decide (N - 1 - x = j) := by
      by_cases hc : x = N - 1 - j
      · rw [decide_eq_true hc, decide_eq_true (by omega)]
      · rw [decide_eq_false hc, decide_eq_false (by omega)]
    rw [hiff]
  · unfold revMask
    rw [testBit_or_one_shift, revMaskAux_testBit N _ N j (Nat.le_refl N), revMaskAux_testBit N _ N j (Nat.le_refl N)]
    have hf : decide (N - N ≤ j ∧ j < N) = false := decide_eq_false (by omega)
    have hne : decide (N - 1 - x = j) = false := decide_eq_false (by omega)
    rw [hf, hne]; rfl

private theorem enforcer_congr {N k : Nat} {t : Bool} {a1 e1 a2 e2 : Nat}
    (ha : ∀ i < N, a1.testBit i = a2.testBit i)
    (he : ∀ i < N, e1.testBit i = e2.testBit i)
    (hE : EnforcerWins N k t a1 e1) : EnforcerWins N k t a2 e2 := by
  induction hE generalizing a2 e2 with
  | done hAP =>
    exact .done (hasKAP_mono_set (fun i hi hbit => by rw [← ha i hi]; exact hbit) hAP)
  | avMove hex _ ih =>
    have hex2 : ∃ x, isEmptySq N a2 e2 x := by
      obtain ⟨x, hxN, h1, h2⟩ := hex
      exact ⟨x, hxN, by rw [← ha x hxN]; exact h1, by rw [← he x hxN]; exact h2⟩
    apply EnforcerWins.avMove hex2
    intro x ⟨hxN, h1, h2⟩
    apply ih x ⟨hxN, by rw [ha x hxN]; exact h1, by rw [he x hxN]; exact h2⟩
    · intro i hi; rw [testBit_or_one_shift, testBit_or_one_shift, ha i hi]
    · exact he
  | enfMove x hx _ ih =>
    have hx2 : isEmptySq N a2 e2 x :=
      ⟨hx.1, by rw [← ha x hx.1]; exact hx.2.1, by rw [← he x hx.1]; exact hx.2.2⟩
    apply EnforcerWins.enfMove x hx2
    apply ih ha
    intro i hi; rw [testBit_or_one_shift, testBit_or_one_shift, he i hi]

theorem enforcer_rev {N k : Nat} {t : Bool} {av enf : Nat} (h : EnforcerWins N k t av enf) :
    EnforcerWins N k t (revMask N av) (revMask N enf) := by
  induction h with
  | done hAP => exact .done (hasKAP_rev hAP)
  | @avMove av enf hex _ ih =>
    have hex' : ∃ y, isEmptySq N (revMask N av) (revMask N enf) y := by
      obtain ⟨x, hx⟩ := hex; exact ⟨N - 1 - x, isEmptySq_rev hx⟩
    apply EnforcerWins.avMove hex'
    intro y hy
    have hyN := hy.1
    have hx : isEmptySq N av enf (N - 1 - y) := by
      refine ⟨by omega, ?_, ?_⟩
      · have h1 := hy.2.1; rwa [revMask_testBit hyN] at h1
      · have h2 := hy.2.2; rwa [revMask_testBit hyN] at h2
    have hrec := ih (N - 1 - y) hx
    have hrew : revMask N (av ||| (1 <<< (N - 1 - y))) = revMask N av ||| (1 <<< y) := by
      rw [revMask_or_bit (by omega)]
      have heq : N - 1 - (N - 1 - y) = y := by omega
      rw [heq]
    rwa [hrew] at hrec
  | @enfMove av enf x hx _ ih =>
    have hy := isEmptySq_rev hx
    apply EnforcerWins.enfMove (N - 1 - x) hy
    rwa [← revMask_or_bit hx.1]

theorem enforcer_of_rev {N k : Nat} {t : Bool} {av enf : Nat} (h : EnforcerWins N k t (revMask N av) (revMask N enf)) :
    EnforcerWins N k t av enf := by
  have h2 := enforcer_rev h
  have hagree : ∀ (m : Nat), ∀ i < N, (revMask N (revMask N m)).testBit i = m.testBit i := by
    intro m i hi
    rw [revMask_testBit hi, revMask_testBit (by omega)]
    have : N - 1 - (N - 1 - i) = i := by omega
    rw [this]
  exact enforcer_congr (hagree av) (hagree enf) h2

theorem avoider_rev {N k : Nat} {t : Bool} {av enf : Nat} (h : AvoiderWins N k t av enf) :
    AvoiderWins N k t (revMask N av) (revMask N enf) := by
  rw [avoiderWins_iff_not_enforcerWins] at h ⊢
  intro hE
  exact h (enforcer_of_rev hE)

theorem avoider_of_rev {N k : Nat} {t : Bool} {av enf : Nat} (h : AvoiderWins N k t (revMask N av) (revMask N enf)) :
    AvoiderWins N k t av enf := by
  rw [avoiderWins_iff_not_enforcerWins] at h ⊢
  intro hE
  exact h (enforcer_rev hE)

/-! ## 4. Fast `k`-AP Bitmask Helpers & Dangling-Mate Pairing Leaf -/

def apMask (a d k : Nat) : Nat :=
  match k with
  | 0 => 0
  | t + 1 => apMask a d t ||| (1 <<< (a + t * d))

private theorem apMask_testBit (a d : Nat) :
    ∀ (k i : Nat), (apMask a d k).testBit i = true ↔ ∃ t < k, a + t * d = i
  | 0, i => by simp [apMask]
  | k + 1, i => by
    unfold apMask
    rw [testBit_or_one_shift, Bool.or_eq_true, decide_eq_true_eq, apMask_testBit a d k i]
    constructor
    · rintro (⟨t, ht, heq⟩ | heq)
      · exact ⟨t, by omega, heq⟩
      · exact ⟨k, by omega, heq⟩
    · rintro ⟨t, ht, heq⟩
      by_cases htk : t < k
      · exact Or.inl ⟨t, htk, heq⟩
      · have : t = k := by omega
        subst this; exact Or.inr heq

def allAPMasks (N k : Nat) : List Nat :=
  (List.range N).flatMap fun a =>
    (List.range N).flatMap fun d =>
      if 0 < d && a + (k - 1) * d < N then [apMask a d k] else []

private theorem mem_allAPMasks_of_params {N k a d : Nat} (hk : 2 ≤ k) (hd : 0 < d) (hlt : a + (k - 1) * d < N) :
    apMask a d k ∈ allAPMasks N k := by
  unfold allAPMasks
  rw [List.mem_flatMap]
  refine ⟨a, List.mem_range.mpr (by omega), ?_⟩
  rw [List.mem_flatMap]
  have hdN : d < N := by
    have : 1 * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  refine ⟨d, List.mem_range.mpr hdN, ?_⟩
  have hcond : (decide (0 < d) && decide (a + (k - 1) * d < N)) = true := by
    rw [decide_eq_true hd, decide_eq_true hlt]; rfl
  simp [hcond]

def hasKAPAps (aps : List Nat) (av : Nat) : Bool :=
  aps.any (fun m => (av &&& m) == m)

def hasKAPBool (N k av : Nat) : Bool :=
  hasKAPAps (allAPMasks N k) av

theorem hasKAP_of_hasKAPBool {N k av : Nat} (h : hasKAPBool N k av = true) : HasKAP N k av := by
  unfold hasKAPBool hasKAPAps allAPMasks at h
  rw [List.any_eq_true] at h
  obtain ⟨m, hm, hhit⟩ := h
  rw [List.mem_flatMap] at hm
  obtain ⟨a, ha, hm⟩ := hm
  rw [List.mem_flatMap] at hm
  obtain ⟨d, hd, hm⟩ := hm
  split at hm
  · rename_i hcond
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    have heq : (av &&& apMask a d k) = apMask a d k := beq_iff_eq.mp hhit
    refine ⟨a, d, hcond.1, hcond.2, ?_⟩
    intro t ht
    have hbit := congrArg (fun x => x.testBit (a + t * d)) heq
    have hm1 : (apMask a d k).testBit (a + t * d) = true := (apMask_testBit a d k _).mpr ⟨t, ht, rfl⟩
    rw [Nat.testBit_and, hm1, Bool.and_true] at hbit
    exact hbit
  · simp at hm

theorem not_hasKAP_of_hasKAPBool_false {N k av : Nat} (hk : 2 ≤ k) (h : hasKAPBool N k av = false) :
    ¬ HasKAP N k av := by
  intro ⟨a, d, hd, hlt, hall⟩
  have hmem := mem_allAPMasks_of_params hk hd hlt
  have hhit : ((av &&& apMask a d k) == apMask a d k) = true := by
    apply beq_iff_eq.mpr
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases hm : (apMask a d k).testBit i with
    | false => simp
    | true =>
      obtain ⟨t, ht, heq⟩ := (apMask_testBit a d k i).mp hm
      subst heq
      rw [hall t ht]; rfl
  have hany : hasKAPBool N k av = true := by
    unfold hasKAPBool hasKAPAps; rw [List.any_eq_true]; exact ⟨apMask a d k, hmem, hhit⟩
  rw [hany] at h; exact Bool.noConfusion h

/-- If `av &&& enf = 0` and every `k`-AP hits `enf`, Avoider wins unconditionally on ANY turn! -/
def noAliveAPAps (aps : List Nat) (av enf : Nat) : Bool :=
  ((av &&& enf) == 0) && aps.all (fun m => (m &&& enf) != 0)

def noAliveAPBool (N k av enf : Nat) : Bool :=
  noAliveAPAps (allAPMasks N k) av enf

private theorem avoider_of_all_killed {N k : Nat} :
    ∀ (m : Nat) (t : Bool) (av enf : Nat),
      emptyCount N av enf = m →
      (∀ i < N, !(av.testBit i && enf.testBit i) = true) →
      (∀ a d, 0 < d → a + (k - 1) * d < N → ∃ t0 < k, enf.testBit (a + t0 * d) = true) →
      AvoiderWins N k t av enf
  | 0, t, av, enf, hm, hdisj, hkill => by
    have hno : ¬ HasKAP N k av := by
      intro ⟨a, d, hd, hlt, hall⟩
      obtain ⟨t0, ht0, he⟩ := hkill a d hd hlt
      have ha := hall t0 ht0
      have hidx : a + t0 * d < N := by
        have : t0 * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
        omega
      have hd0 := hdisj (a + t0 * d) hidx
      rw [ha, he] at hd0; exact Bool.noConfusion hd0
    apply AvoiderWins.full hno
    intro x hx; have := (emptyCount_pos_iff N av enf).mpr ⟨x, hx⟩; omega
  | m + 1, t, av, enf, hm, hdisj, hkill => by
    have hno : ¬ HasKAP N k av := by
      intro ⟨a, d, hd, hlt, hall⟩
      obtain ⟨t0, ht0, he⟩ := hkill a d hd hlt
      have ha := hall t0 ht0
      have hidx : a + t0 * d < N := by
        have : t0 * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
        omega
      have hd0 := hdisj (a + t0 * d) hidx
      rw [ha, he] at hd0; exact Bool.noConfusion hd0
    cases t with
    | true =>
      obtain ⟨x, hx⟩ := (emptyCount_pos_iff N av enf).mp (by omega)
      have hdec := emptyCount_claim_av hx
      apply AvoiderWins.avMove x hno hx
      apply avoider_of_all_killed m false (av ||| (1 <<< x)) enf (by omega) _ hkill
      intro i hi
      rw [testBit_or_one_shift]
      by_cases hxi : x = i
      · subst hxi; simp [hx.2.2]
      · simp only [decide_eq_false hxi, Bool.or_false]; exact hdisj i hi
    | false =>
      apply AvoiderWins.enfMove hno
      intro x hx
      have hdec := emptyCount_claim_enf hx
      apply avoider_of_all_killed m true av (enf ||| (1 <<< x)) (by omega)
      · intro i hi
        rw [testBit_or_one_shift]
        by_cases hxi : x = i
        · subst hxi; simp [hx.2.1]
        · simp only [decide_eq_false hxi, Bool.or_false]; exact hdisj i hi
      · intro a d hd hlt
        obtain ⟨t0, ht0, he⟩ := hkill a d hd hlt
        exact ⟨t0, ht0, by rw [testBit_or_one_shift, he]; rfl⟩

private theorem exists_bit_of_and_ne_zero {a b : Nat} (h : (a &&& b) ≠ 0) :
    ∃ i : Nat, a.testBit i = true ∧ b.testBit i = true := by
  have hne : ∃ i, (a &&& b).testBit i = true := Classical.byContradiction fun hall => by
    apply h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit]
    cases hb : (a &&& b).testBit i with
    | false => rfl
    | true => exact absurd ⟨i, hb⟩ hall
  obtain ⟨i, hi⟩ := hne
  rw [Nat.testBit_and, Bool.and_eq_true] at hi
  exact ⟨i, hi.1, hi.2⟩

theorem noAliveAPBool_sound {N k : Nat} (hk : 2 ≤ k) {t : Bool} {av enf : Nat}
    (h : noAliveAPBool N k av enf = true) : AvoiderWins N k t av enf := by
  unfold noAliveAPBool noAliveAPAps at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne] at h
  obtain ⟨hdisj0, hall⟩ := h
  apply avoider_of_all_killed (emptyCount N av enf) t av enf rfl
  · intro i _
    have hbit := congrArg (fun x => x.testBit i) hdisj0
    rw [Nat.testBit_and, Nat.zero_testBit] at hbit
    simp [hbit]
  · intro a d hd hlt
    have hne := hall (apMask a d k) (mem_allAPMasks_of_params hk hd hlt)
    obtain ⟨i, hmi, hei⟩ := exists_bit_of_and_ne_zero hne
    obtain ⟨t0, ht0, heq⟩ := (apMask_testBit a d k i).mp hmi
    subst heq
    exact ⟨t0, ht0, hei⟩

/-! ### Dangling-Mate Pairing Leaf (Avoider Win on Even & Odd Boards!) -/

def pairsMask : List (Nat × Nat) → Nat
  | [] => 0
  | (u, v) :: ps => (1 <<< u) ||| (1 <<< v) ||| pairsMask ps

def checkPairsDisjoint (N av enf : Nat) : List (Nat × Nat) → Nat → Bool
  | [], _ => true
  | (u, v) :: ps, used =>
      decide (u < N) && decide (v < N) && (u != v) &&
      !av.testBit u && !enf.testBit u &&
      !av.testBit v && !enf.testBit v &&
      !used.testBit u && !used.testBit v &&
      checkPairsDisjoint N av enf ps (used ||| (1 <<< u) ||| (1 <<< v))

def pairListCovers (P : List (Nat × Nat)) (m : Nat) : Bool :=
  P.any fun (u, v) => m.testBit u && m.testBit v

def checkPairingLeafAps (N : Nat) (aps : List Nat) (avTurn : Bool) (av enf : Nat) (P : List (Nat × Nat)) : Bool :=
  let pm := pairsMask P
  let remList := (List.range N).filter (fun i => !av.testBit i && !enf.testBit i && !pm.testBit i)
  let okRem := if avTurn then remList.isEmpty else (remList.length ≤ 1)
  ((av &&& enf) == 0) &&
  okRem &&
  checkPairsDisjoint N av enf P 0 &&
  aps.all (fun m => ((m &&& enf) != 0) || pairListCovers P m)

def checkPairingLeaf (N k : Nat) (avTurn : Bool) (av enf : Nat) (P : List (Nat × Nat)) : Bool :=
  checkPairingLeafAps N (allAPMasks N k) avTurn av enf P

private structure PairingInv (N k av enf : Nat) (P : List (Nat × Nat)) (d : Option Nat) : Prop where
  disj : ∀ i < N, !(av.testBit i && enf.testBit i) = true
  pEmpty : ∀ p ∈ P, isEmptySq N av enf p.1 ∧ isEmptySq N av enf p.2 ∧ p.1 ≠ p.2
  pDisj : P.Pairwise (fun p q => p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2)
  dEmpty : ∀ v, d = some v → isEmptySq N av enf v ∧ ∀ p ∈ P, p.1 ≠ v ∧ p.2 ≠ v
  coverEmpty : ∀ x, isEmptySq N av enf x → (∃ p ∈ P, p.1 = x ∨ p.2 = x) ∨ d = some x
  coverAP : ∀ a dstep, 0 < dstep → a + (k - 1) * dstep < N →
      (∃ t < k, enf.testBit (a + t * dstep) = true) ∨
      (∃ p ∈ P, (apMask a dstep k).testBit p.1 = true ∧ (apMask a dstep k).testBit p.2 = true) ∨
      (∃ v, d = some v ∧ (apMask a dstep k).testBit v = true)

private theorem no_kap_of_pairingInv {N k av enf P d} (hI : PairingInv N k av enf P d) :
    ¬ HasKAP N k av := by
  intro ⟨a, ds, hd, hlt, hall⟩
  rcases hI.coverAP a ds hd hlt with ⟨t, ht, henf⟩ | ⟨p, hp, h1, _⟩ | ⟨v, hv, h1⟩
  · have h1a := hall t ht
    have hidx : a + t * ds < N := by
      have : t * ds ≤ (k - 1) * ds := Nat.mul_le_mul_right ds (by omega)
      omega
    have hd0 := hI.disj (a + t * ds) hidx
    rw [h1a, henf] at hd0; exact Bool.noConfusion hd0
  · obtain ⟨t, ht, heq⟩ := (apMask_testBit a ds k p.1).mp h1
    have h1a := hall t ht; rw [heq] at h1a
    have he := (hI.pEmpty p hp).1.2.1; rw [he] at h1a; exact Bool.noConfusion h1a
  · obtain ⟨t, ht, heq⟩ := (apMask_testBit a ds k v).mp h1
    have h1a := hall t ht; rw [heq] at h1a
    have he := (hI.dEmpty v hv).1.2.1; rw [he] at h1a; exact Bool.noConfusion h1a

private theorem remove_pair_split {P : List (Nat × Nat)} {p : Nat × Nat} (hp : p ∈ P)
    (hdisj : P.Pairwise (fun a b => a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2)) :
    ∃ P' : List (Nat × Nat),
      (∀ q ∈ P', q ∈ P ∧ q.1 ≠ p.1 ∧ q.1 ≠ p.2 ∧ q.2 ≠ p.1 ∧ q.2 ≠ p.2) ∧
      (∀ q ∈ P, q = p ∨ q ∈ P') ∧
      P'.Pairwise (fun a b => a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2) := by
  induction P with
  | nil => cases hp
  | cons a as ih =>
    rw [List.pairwise_cons] at hdisj
    rcases List.mem_cons.mp hp with rfl | hmem
    · refine ⟨as, ?_, ?_, hdisj.2⟩
      · intro q hq
        have hrel := hdisj.1 q hq
        exact ⟨List.mem_cons_of_mem _ hq, hrel.1.symm, hrel.2.2.1.symm, hrel.2.1.symm, hrel.2.2.2.symm⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hqs
        · exact Or.inl rfl
        · exact Or.inr hqs
    · obtain ⟨as', has1, has2, has3⟩ := ih hmem hdisj.2
      have hap := hdisj.1 p hmem
      refine ⟨a :: as', ?_, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hqs
        · exact ⟨List.mem_cons_self .., hap.1, hap.2.1, hap.2.2.1, hap.2.2.2⟩
        · have h1 := has1 q hqs
          exact ⟨List.mem_cons_of_mem _ h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hqs
        · exact Or.inr (List.mem_cons_self ..)
        · rcases has2 q hqs with rfl | hq'
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem _ hq')
      · rw [List.pairwise_cons]
        exact ⟨fun q hq => hdisj.1 q (has1 q hq).1, has3⟩

private theorem pairingInv_avoiderWins {N k : Nat} :
    ∀ (m : Nat) (t : Bool) (av enf : Nat) (P : List (Nat × Nat)) (d : Option Nat),
      emptyCount N av enf = m →
      (t = true → d = none) →
      PairingInv N k av enf P d →
      AvoiderWins N k t av enf
  | 0, t, av, enf, P, d, hm, _, hI => by
    apply AvoiderWins.full (no_kap_of_pairingInv hI)
    intro x hx; have := (emptyCount_pos_iff N av enf).mpr ⟨x, hx⟩; omega
  | m + 1, true, av, enf, P, d, hm, ht, hI => by
    have hd : d = none := ht rfl
    subst hd
    have hno := no_kap_of_pairingInv hI
    cases P with
    | nil =>
      exfalso
      obtain ⟨x, hx⟩ := (emptyCount_pos_iff N av enf).mp (by omega)
      rcases hI.coverEmpty x hx with ⟨_, hm', _⟩ | hnone
      · cases hm'
      · cases hnone
    | cons p ps =>
      rcases p with ⟨u, v⟩
      have hpu := hI.pEmpty (u, v) List.mem_cons_self
      have hpd := List.pairwise_cons.mp hI.pDisj
      have hdec := emptyCount_claim_av hpu.1
      dsimp only at hdec
      apply AvoiderWins.avMove u hno hpu.1
      apply pairingInv_avoiderWins m false (av ||| (1 <<< u)) enf ps (some v) (by omega) (fun h => Bool.noConfusion h)
      refine ⟨?_, ?_, hpd.2, ?_, ?_, ?_⟩
      · intro i hi
        rw [testBit_or_one_shift]
        by_cases hui : u = i
        · subst hui; simp [hpu.1.2.2]
        · simp only [decide_eq_false hui, Bool.or_false]; exact hI.disj i hi
      · intro q hq
        have hqp := hI.pEmpty q (List.mem_cons_of_mem _ hq)
        have hrel := hpd.1 q hq
        refine ⟨⟨hqp.1.1, ?_, hqp.1.2.2⟩, ⟨hqp.2.1.1, ?_, hqp.2.1.2.2⟩, hqp.2.2⟩
        · rw [testBit_or_one_shift, hqp.1.2.1]; simp [hrel.1]
        · rw [testBit_or_one_shift, hqp.2.1.2.1]; simp [hrel.2.1]
      · intro w hw
        injection hw with hw; subst hw
        refine ⟨⟨hpu.2.1.1, ?_, hpu.2.1.2.2⟩, ?_⟩
        · rw [testBit_or_one_shift, hpu.2.1.2.1]; simp [hpu.2.2]
        · intro q hq; have hrel := hpd.1 q hq; exact ⟨hrel.2.2.1.symm, hrel.2.2.2.symm⟩
      · intro x ⟨hxN, havx, henfx⟩
        have hxne : x ≠ u := by
          intro h; subst h; rw [testBit_or_one_shift] at havx; simp at havx
        have hav0 : av.testBit x = false := by
          rw [testBit_or_one_shift] at havx; simpa [Ne.symm hxne] using havx
        rcases hI.coverEmpty x ⟨hxN, hav0, henfx⟩ with ⟨q, hq, hqm⟩ | hnone
        · rcases List.mem_cons.mp hq with rfl | hqs
          · rcases hqm with rfl | rfl
            · exact absurd rfl hxne
            · exact Or.inr rfl
          · exact Or.inl ⟨q, hqs, hqm⟩
        · cases hnone
      · intro a ds hd hlt
        rcases hI.coverAP a ds hd hlt with hkill | ⟨q, hq, h1, h2⟩ | ⟨_, hnone, _⟩
        · exact Or.inl hkill
        · rcases List.mem_cons.mp hq with rfl | hqs
          · exact Or.inr (Or.inr ⟨v, rfl, h2⟩)
          · exact Or.inr (Or.inl ⟨q, hqs, h1, h2⟩)
        · cases hnone
  | m + 1, false, av, enf, P, d, hm, _, hI => by
    have hno := no_kap_of_pairingInv hI
    apply AvoiderWins.enfMove hno
    intro x hx
    have hdec := emptyCount_claim_enf hx
    rcases hI.coverEmpty x hx with ⟨p, hp, hpx⟩ | hdx
    · -- Enforcer played one half of pair `p ∈ P`; Avoider immediately takes its mate!
      obtain ⟨P', hP1, hP2, hP3⟩ := remove_pair_split hp hI.pDisj
      have hpE := hI.pEmpty p hp
      let mate := if p.1 = x then p.2 else p.1
      have hmate_ne : mate ≠ x := by
        dsimp only [mate]; rcases hpx with rfl | rfl
        · simp [hpE.2.2.symm]
        · have : ¬ (p.1 = p.2) := hpE.2.2; simp [this]
      have hmate_empty : isEmptySq N av (enf ||| (1 <<< x)) mate := by
        have hme : isEmptySq N av enf mate := by
          dsimp only [mate]; split
          · exact hpE.2.1
          · exact hpE.1
        refine ⟨hme.1, hme.2.1, ?_⟩
        rw [testBit_or_one_shift, hme.2.2]; simp [hmate_ne.symm]
      have hno1 : ¬ HasKAP N k av := hno
      have hdec2 := emptyCount_claim_av hmate_empty
      cases m with
      | zero =>
        exfalso
        have hpos := (emptyCount_pos_iff N av (enf ||| (1 <<< x))).mpr ⟨mate, hmate_empty⟩
        omega
      | succ m' =>
        apply AvoiderWins.avMove mate hno1 hmate_empty
        apply pairingInv_avoiderWins m' false (av ||| (1 <<< mate)) (enf ||| (1 <<< x)) P' d (by omega) (fun h => Bool.noConfusion h)
        have hmate_eq : mate = p.1 ∨ mate = p.2 := by dsimp only [mate]; split <;> simp
        refine ⟨?_, ?_, hP3, ?_, ?_, ?_⟩
        · intro i hi
          rw [testBit_or_one_shift, testBit_or_one_shift]
          by_cases hmi : mate = i
          · subst hmi
            have h1 := hmate_empty.2.2
            rw [testBit_or_one_shift] at h1
            simp only [decide_eq_false hmate_ne.symm, Bool.or_false] at h1
            simp [hmate_ne.symm, h1]
          · by_cases hxi : x = i
            · subst hxi; simp [hmi, hx.2.1]
            · simp only [decide_eq_false hmi, decide_eq_false hxi, Bool.or_false]; exact hI.disj i hi
        · intro q hq
          have hqinfo := hP1 q hq
          have hqE := hI.pEmpty q hqinfo.1
          have hq1_ne_m : mate ≠ q.1 := hmate_eq.elim (fun h => h ▸ hqinfo.2.1.symm) (fun h => h ▸ hqinfo.2.2.1.symm)
          have hq2_ne_m : mate ≠ q.2 := hmate_eq.elim (fun h => h ▸ hqinfo.2.2.2.1.symm) (fun h => h ▸ hqinfo.2.2.2.2.symm)
          have hq1_ne_x : x ≠ q.1 := hpx.elim (fun h => h ▸ hqinfo.2.1.symm) (fun h => h ▸ hqinfo.2.2.1.symm)
          have hq2_ne_x : x ≠ q.2 := hpx.elim (fun h => h ▸ hqinfo.2.2.2.1.symm) (fun h => h ▸ hqinfo.2.2.2.2.symm)
          refine ⟨⟨hqE.1.1, ?_, ?_⟩, ⟨hqE.2.1.1, ?_, ?_⟩, hqE.2.2⟩
          · rw [testBit_or_one_shift, hqE.1.2.1]; simp [hq1_ne_m]
          · rw [testBit_or_one_shift, hqE.1.2.2]; simp [hq1_ne_x]
          · rw [testBit_or_one_shift, hqE.2.1.2.1]; simp [hq2_ne_m]
          · rw [testBit_or_one_shift, hqE.2.1.2.2]; simp [hq2_ne_x]
        · intro v hv
          have hdE := hI.dEmpty v hv
          have hpv := hdE.2 p hp
          have hmv : mate ≠ v := hmate_eq.elim (fun h => h ▸ hpv.1) (fun h => h ▸ hpv.2)
          have hxv : x ≠ v := hpx.elim (fun h => h ▸ hpv.1) (fun h => h ▸ hpv.2)
          refine ⟨⟨hdE.1.1, ?_, ?_⟩, fun q hq => hdE.2 q (hP1 q hq).1⟩
          · rw [testBit_or_one_shift, hdE.1.2.1]; simp [hmv]
          · rw [testBit_or_one_shift, hdE.1.2.2]; simp [hxv]
        · intro y ⟨hyN, havy, henfy⟩
          have hyne_m : mate ≠ y := by intro h; subst h; rw [testBit_or_one_shift] at havy; simp at havy
          have hyne_x : x ≠ y := by intro h; subst h; rw [testBit_or_one_shift] at henfy; simp at henfy
          have hav0 : av.testBit y = false := by rw [testBit_or_one_shift] at havy; simpa [hyne_m] using havy
          have henf0 : enf.testBit y = false := by rw [testBit_or_one_shift] at henfy; simpa [hyne_x] using henfy
          rcases hI.coverEmpty y ⟨hyN, hav0, henf0⟩ with ⟨q, hq, hqy⟩ | hdy
          · rcases hP2 q hq with rfl | hq'
            · exfalso
              rcases hpx with hx1 | hx2
              · have hmv : mate = q.2 := by dsimp only [mate]; simp [hx1]
                rcases hqy with hy1 | hy2
                · exact hyne_x (hx1.symm.trans hy1)
                · exact hyne_m (hmv.trans hy2)
              · have hmv : mate = q.1 := by
                  dsimp only [mate]; rw [← hx2]; simp [hpE.2.2]
                rcases hqy with hy1 | hy2
                · exact hyne_m (hmv.trans hy1)
                · exact hyne_x (hx2.symm.trans hy2)
            · exact Or.inl ⟨q, hq', hqy⟩
          · exact Or.inr hdy
        · intro a ds hd hlt
          rcases hI.coverAP a ds hd hlt with ⟨t0, ht0, he⟩ | ⟨q, hq, h1, h2⟩ | ⟨v, hv, h1⟩
          · exact Or.inl ⟨t0, ht0, by rw [testBit_or_one_shift, he]; rfl⟩
          · rcases hP2 q hq with rfl | hq'
            · left
              have hbitx : (apMask a ds k).testBit x = true := by rcases hpx with rfl | rfl <;> assumption
              obtain ⟨t0, ht0, heq⟩ := (apMask_testBit a ds k x).mp hbitx
              exact ⟨t0, ht0, by rw [heq, testBit_or_one_shift]; simp⟩
            · exact Or.inr (Or.inl ⟨q, hq', h1, h2⟩)
          · exact Or.inr (Or.inr ⟨v, hv, h1⟩)
    · -- Enforcer played the dangling square `x` (`d = some x`)! All `x`-APs are immediately killed!
      apply pairingInv_avoiderWins m true av (enf ||| (1 <<< x)) P none (by omega) (fun _ => rfl)
      have hdE := hI.dEmpty x hdx
      refine ⟨?_, ?_, hI.pDisj, (fun _ h => nomatch h), ?_, ?_⟩
      · intro i hi
        rw [testBit_or_one_shift]
        by_cases hxi : x = i
        · subst hxi; simp [hx.2.1]
        · simp only [decide_eq_false hxi, Bool.or_false]; exact hI.disj i hi
      · intro q hq
        have hqE := hI.pEmpty q hq
        have hqx := hdE.2 q hq
        refine ⟨⟨hqE.1.1, hqE.1.2.1, ?_⟩, ⟨hqE.2.1.1, hqE.2.1.2.1, ?_⟩, hqE.2.2⟩
        · rw [testBit_or_one_shift, hqE.1.2.2]; simp [hqx.1.symm]
        · rw [testBit_or_one_shift, hqE.2.1.2.2]; simp [hqx.2.symm]
      · intro y ⟨hyN, havy, henfy⟩
        have hyne : x ≠ y := by intro h; subst h; rw [testBit_or_one_shift] at henfy; simp at henfy
        have henf0 : enf.testBit y = false := by rw [testBit_or_one_shift] at henfy; simpa [hyne] using henfy
        rcases hI.coverEmpty y ⟨hyN, havy, henf0⟩ with hmem | hdy
        · exact Or.inl hmem
        · exfalso; rw [hdx] at hdy; injection hdy with hxy; exact hyne hxy
      · intro a ds hd hlt
        rcases hI.coverAP a ds hd hlt with ⟨t0, ht0, he⟩ | hpair | ⟨v, hv, h1⟩
        · exact Or.inl ⟨t0, ht0, by rw [testBit_or_one_shift, he]; rfl⟩
        · exact Or.inr (Or.inl hpair)
        · left
          rw [hdx] at hv; injection hv with hv; subst hv
          obtain ⟨t0, ht0, heq⟩ := (apMask_testBit a ds k x).mp h1
          exact ⟨t0, ht0, by rw [heq, testBit_or_one_shift]; simp⟩

private theorem checkPairsDisjoint_sound (N av enf : Nat) :
    ∀ (P : List (Nat × Nat)) (used : Nat),
      checkPairsDisjoint N av enf P used = true →
      (∀ p ∈ P, isEmptySq N av enf p.1 ∧ isEmptySq N av enf p.2 ∧ p.1 ≠ p.2 ∧
        used.testBit p.1 = false ∧ used.testBit p.2 = false) ∧
      P.Pairwise (fun p q => p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2)
  | [], _, _ => ⟨(fun _ h => nomatch h), List.Pairwise.nil⟩
  | (u, v) :: ps, used, h => by
    unfold checkPairsDisjoint at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨huN, hvN⟩, huv⟩, huav⟩, huenf⟩, hvav⟩, hvenf⟩, huu⟩, hvu⟩, hrest⟩ := h
    have ⟨hrec1, hrec2⟩ := checkPairsDisjoint_sound N av enf ps (used ||| (1 <<< u) ||| (1 <<< v)) hrest
    refine ⟨?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hps
      · exact ⟨⟨huN, huav, huenf⟩, ⟨hvN, hvav, hvenf⟩, huv, huu, hvu⟩
      · have hq := hrec1 p hps
        have hq1 := hq.2.2.2.1; have hq2 := hq.2.2.2.2
        rw [testBit_or_one_shift, testBit_or_one_shift, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at hq1 hq2
        exact ⟨hq.1, hq.2.1, hq.2.2.1, hq1.1.1, hq2.1.1⟩
    · rw [List.pairwise_cons]
      refine ⟨?_, hrec2⟩
      intro q hq
      have hq' := hrec1 q hq
      have hq1 := hq'.2.2.2.1; have hq2 := hq'.2.2.2.2
      rw [testBit_or_one_shift, testBit_or_one_shift, Bool.or_eq_false_iff, Bool.or_eq_false_iff,
          decide_eq_false_iff_not, decide_eq_false_iff_not] at hq1 hq2
      exact ⟨hq1.1.2, hq2.1.2, hq1.2, hq2.2⟩

private theorem pairsMask_testBit (P : List (Nat × Nat)) (i : Nat) :
    (pairsMask P).testBit i = true ↔ ∃ p ∈ P, p.1 = i ∨ p.2 = i := by
  induction P with
  | nil => simp [pairsMask]
  | cons p ps ih =>
    rcases p with ⟨u, v⟩
    unfold pairsMask
    rw [Nat.testBit_or, Nat.testBit_or, Nat.one_shiftLeft, Nat.one_shiftLeft,
        Nat.testBit_two_pow, Nat.testBit_two_pow, Bool.or_eq_true, Bool.or_eq_true,
        decide_eq_true_eq, decide_eq_true_eq, ih]
    constructor
    · rintro ((rfl | rfl) | ⟨q, hq, hqm⟩)
      · exact ⟨(u, v), List.mem_cons_self .., Or.inl rfl⟩
      · exact ⟨(u, v), List.mem_cons_self .., Or.inr rfl⟩
      · exact ⟨q, List.mem_cons_of_mem _ hq, hqm⟩
    · rintro ⟨q, hq, hqm⟩
      rcases List.mem_cons.mp hq with rfl | hqs
      · exact Or.inl hqm
      · exact Or.inr ⟨q, hqs, hqm⟩

theorem checkPairingLeaf_sound {N k : Nat} (hk : 2 ≤ k) {avTurn : Bool} {av enf : Nat}
    {P : List (Nat × Nat)} (h : checkPairingLeaf N k avTurn av enf P = true) :
    AvoiderWins N k avTurn av enf := by
  unfold checkPairingLeaf checkPairingLeafAps at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hdisj0, hrem⟩, hpd⟩, hap⟩ := h
  have ⟨hp1, hp2⟩ := checkPairsDisjoint_sound N av enf P 0 hpd
  let remList := (List.range N).filter (fun i => !av.testBit i && !enf.testBit i && !(pairsMask P).testBit i)
  have hdisj : ∀ i < N, !(av.testBit i && enf.testBit i) = true := by
    intro i _
    have hbit := congrArg (fun x => x.testBit i) hdisj0
    rw [Nat.testBit_and, Nat.zero_testBit] at hbit; simp [hbit]
  have hcovAP : ∀ a ds, 0 < ds → a + (k - 1) * ds < N →
      (∃ t < k, enf.testBit (a + t * ds) = true) ∨
      (∃ p ∈ P, (apMask a ds k).testBit p.1 = true ∧ (apMask a ds k).testBit p.2 = true) := by
    intro a ds hd hlt
    have hc := hap (apMask a ds k) (mem_allAPMasks_of_params hk hd hlt)
    rw [Bool.or_eq_true] at hc
    rcases hc with hkill | hcov
    · left
      obtain ⟨i, hmi, hei⟩ := exists_bit_of_and_ne_zero (bne_iff_ne.mp hkill)
      obtain ⟨t0, ht0, heq⟩ := (apMask_testBit a ds k i).mp hmi
      subst heq; exact ⟨t0, ht0, hei⟩
    · right
      unfold pairListCovers at hcov
      rw [List.any_eq_true] at hcov
      obtain ⟨p, hp, h12⟩ := hcov
      rw [Bool.and_eq_true] at h12
      exact ⟨p, hp, h12.1, h12.2⟩
  cases hrl : remList with
  | nil =>
    apply pairingInv_avoiderWins (emptyCount N av enf) avTurn av enf P none rfl (fun _ => rfl)
    refine ⟨hdisj, fun p hp => ⟨(hp1 p hp).1, (hp1 p hp).2.1, (hp1 p hp).2.2.1⟩, hp2,
            (fun _ h => nomatch h), ?_, ?_⟩
    · intro x ⟨hxN, havx, henfx⟩
      left
      cases hpm : (pairsMask P).testBit x with
      | true => exact (pairsMask_testBit P x).mp hpm
      | false =>
        exfalso
        have hmem : x ∈ remList := by
          rw [List.mem_filter, List.mem_range]
          exact ⟨hxN, by simp [havx, henfx, hpm]⟩
        rw [hrl] at hmem; cases hmem
    · intro a ds hd hlt
      rcases hcovAP a ds hd hlt with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
  | cons w ws =>
    have hws : ws = [] := by
      cases avTurn with
      | true =>
        simp only [↓reduceIte] at hrem
        change remList.isEmpty = true at hrem
        rw [hrl] at hrem; simp at hrem
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hrem
        change remList.length ≤ 1 at hrem
        rw [hrl] at hrem
        cases ws with
        | nil => rfl
        | cons _ _ => simp at hrem
    subst hws
    have htfalse : avTurn = false := by
      cases avTurn with
      | false => rfl
      | true =>
        simp only [↓reduceIte] at hrem
        change remList.isEmpty = true at hrem
        rw [hrl] at hrem; simp at hrem
    subst htfalse
    have hwmem : w ∈ remList := by rw [hrl]; exact List.mem_cons_self ..
    rw [List.mem_filter, List.mem_range] at hwmem
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hwmem
    apply pairingInv_avoiderWins (emptyCount N av enf) false av enf P (some w) rfl (fun h => Bool.noConfusion h)
    refine ⟨hdisj, fun p hp => ⟨(hp1 p hp).1, (hp1 p hp).2.1, (hp1 p hp).2.2.1⟩, hp2, ?_, ?_, ?_⟩
    · intro v hv
      injection hv with hv; subst hv
      refine ⟨⟨hwmem.1, hwmem.2.1.1, hwmem.2.1.2⟩, ?_⟩
      intro p hp
      constructor
      · intro h1; subst h1
        have := (pairsMask_testBit P p.1).mpr ⟨p, hp, Or.inl rfl⟩
        rw [hwmem.2.2] at this; exact Bool.noConfusion this
      · intro h2; subst h2
        have := (pairsMask_testBit P p.2).mpr ⟨p, hp, Or.inr rfl⟩
        rw [hwmem.2.2] at this; exact Bool.noConfusion this
    · intro x ⟨hxN, havx, henfx⟩
      cases hpm : (pairsMask P).testBit x with
      | true => exact Or.inl ((pairsMask_testBit P x).mp hpm)
      | false =>
        right
        have hmem : x ∈ remList := by
          rw [List.mem_filter, List.mem_range]
          exact ⟨hxN, by simp [havx, henfx, hpm]⟩
        rw [hrl] at hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        subst hmem; rfl
    · intro a ds hd hlt
      rcases hcovAP a ds hd hlt with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)

/-! ## 5. Poison-Pigeonhole + Disjoint-Packing Leaf (Enforcer Win!) -/

def avoiderMovesLeft (em : Nat) (avTurn : Bool) : Nat :=
  if avTurn then (em + 1) / 2 else em / 2

private theorem avoider_final_set_exists {N k : Nat} :
    ∀ (m : Nat) (t : Bool) (av enf : Nat),
      emptyCount N av enf = m →
      AvoiderWins N k t av enf →
      ∃ avF : Nat,
        ¬ HasKAP N k avF ∧
        (∀ i < N, av.testBit i = true → avF.testBit i = true) ∧
        ((List.range N).filter (fun i => !av.testBit i && !enf.testBit i && avF.testBit i)).length =
          avoiderMovesLeft m t
  | 0, t, av, enf, hm, hA => by
    have hno : ¬ HasKAP N k av := by
      cases hA with
      | full h _ => exact h
      | avMove _ h _ _ => exact h
      | enfMove h _ => exact h
    refine ⟨av, hno, fun _ _ h => h, ?_⟩
    have hzero : ((List.range N).filter (fun i => !av.testBit i && !enf.testBit i && av.testBit i)).length = 0 := by
      have hnil : ((List.range N).filter (fun i => !av.testBit i && !enf.testBit i && av.testBit i)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro i _; cases av.testBit i <;> simp
      rw [hnil]; rfl
    rw [hzero]; cases t <;> rfl
  | m + 1, true, av, enf, hm, hA => by
    cases hA with
    | full _ hnone =>
      exfalso
      obtain ⟨x, hx⟩ := (emptyCount_pos_iff N av enf).mp (by omega)
      exact hnone x hx
    | avMove x hno hx hA' =>
      have hdec := emptyCount_claim_av hx
      obtain ⟨avF, hnoF, hsubF, hlenF⟩ := avoider_final_set_exists m false (av ||| (1 <<< x)) enf (by omega) hA'
      refine ⟨avF, hnoF, ?_, ?_⟩
      · intro i hi hbi
        exact hsubF i hi (by rw [testBit_or_one_shift, hbi]; rfl)
      · have hxF : avF.testBit x = true := hsubF x hx.1 (by rw [testBit_or_one_shift]; simp)
        have hstep : ((List.range N).filter (fun i => !av.testBit i && !enf.testBit i && avF.testBit i)).length =
            ((List.range N).filter (fun i => !(av ||| (1 <<< x)).testBit i && !enf.testBit i && avF.testBit i)).length + 1 := by
          apply filter_dec_one (List.range N) _ _ x List.nodup_range (List.mem_range.mpr hx.1)
          · simp [hx.2.1, hx.2.2, hxF]
          · simp
          · intro y _ hne
            have hne' : x ≠ y := Ne.symm hne
            rw [testBit_or_one_shift]; simp [hne']
        rw [hstep, hlenF]
        unfold avoiderMovesLeft; simp; try omega
  | m + 1, false, av, enf, hm, hA => by
    cases hA with
    | full _ hnone =>
      exfalso
      obtain ⟨x, hx⟩ := (emptyCount_pos_iff N av enf).mp (by omega)
      exact hnone x hx
    | enfMove hno hall =>
      obtain ⟨x, hx⟩ := (emptyCount_pos_iff N av enf).mp (by omega)
      have hA' := hall x hx
      have hdec := emptyCount_claim_enf hx
      obtain ⟨avF, hnoF, hsubF, hlenF⟩ := avoider_final_set_exists m true av (enf ||| (1 <<< x)) (by omega) hA'
      -- Zero out bit `x` in `avF`? No! `avF` might or might not set bit `x` — wait:
      -- we can simply clear bit `x` from `avF` (`avF' = avF &&& (~~~ (1 <<< x))` or conditional on `x`):
      -- Wait: if we define `avF'` by clearing bit `x`: `avF' = if avF.testBit x then avF ^^^ (1 <<< x) else avF`,
      -- then `avF'` is a subset of `avF`, so `¬ HasKAP N k avF'` STILL holds, `av ⊆ avF'` STILL holds (since `av.testBit x = false`!),
      -- AND `avF'.testBit x = false`, so the filter lengths are IDENTICAL!
      let avF' := if avF.testBit x then avF ^^^ (1 <<< x) else avF
      have havF'_bit : ∀ i, avF'.testBit i = (if i = x then false else avF.testBit i) := by
        intro i
        dsimp only [avF']
        cases hfx : avF.testBit x with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hix : i = x
          · subst hix; simp [hfx]
          · simp [hix]
        | true =>
          simp only [↓reduceIte]
          rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
          by_cases hix : i = x
          · subst hix; simp [hfx]
          · have hne : x ≠ i := fun h => hix h.symm
            simp [hix, hne]
      refine ⟨avF', ?_, ?_, ?_⟩
      · intro hAP
        apply hnoF
        apply hasKAP_mono_set (av := avF') _ hAP
        intro i _ hi
        rw [havF'_bit i] at hi
        by_cases hix : i = x
        · simp [hix] at hi
        · simpa [hix] using hi
      · intro i hi hbi
        rw [havF'_bit i]
        by_cases hix : i = x
        · subst hix; rw [hx.2.1] at hbi; exact Bool.noConfusion hbi
        · simp [hix]; exact hsubF i hi hbi
      · have hcongr : (List.range N).filter (fun i => !av.testBit i && !enf.testBit i && avF'.testBit i) =
            (List.range N).filter (fun i => !av.testBit i && !(enf ||| (1 <<< x)).testBit i && avF.testBit i) := by
          apply List.filter_congr
          intro i _
          rw [havF'_bit i, testBit_or_one_shift]
          by_cases hix : i = x
          · subst hix; simp
          · have hne : x ≠ i := fun h => hix h.symm
            simp [hix, hne]
        rw [hcongr, hlenF]
        unfold avoiderMovesLeft; simp; try omega

def buildPoisonMask (N k av : Nat) : List (Nat × Nat × Nat) → Nat → Option Nat
  | [], acc => some acc
  | (x, a, d) :: ps, acc =>
      if 0 < d && a + (k - 1) * d < N then
        let m := apMask a d k
        if (m &&& (av ||| (1 <<< x))) == m then
          buildPoisonMask N k av ps (acc ||| (1 <<< x))
        else none
      else none

def checkEnfPackList (N k av safeMask : Nat) : List (Nat × Nat) → Nat → Bool
  | [], _ => true
  | (a, d) :: ps, used =>
      if 0 < d && a + (k - 1) * d < N then
        let m := apMask a d k
        let rem := m &&& safeMask
        ((m &&& (av ||| safeMask)) == m) &&
        ((rem &&& used) == 0) &&
        checkEnfPackList N k av safeMask ps (used ||| rem)
      else false

def makeSafeMaskAux (av enf pmask : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
      makeSafeMaskAux av enf pmask n |||
        (if !av.testBit n && !enf.testBit n && !pmask.testBit n then (1 <<< n) else 0)

def checkEnfPigeonLeaf (N k : Nat) (avTurn : Bool) (av enf : Nat)
    (poisons : List (Nat × Nat × Nat)) (pack : List (Nat × Nat)) : Bool :=
  match buildPoisonMask N k av poisons 0 with
  | none => false
  | some pmask =>
      let safeMask := makeSafeMaskAux av enf pmask N
      let safePop := popcountN N safeMask
      let em := emptyCount N av enf
      let need := avoiderMovesLeft em avTurn
      decide (pack.length ≤ safePop) &&
      decide (safePop - pack.length < need) &&
      checkEnfPackList N k av safeMask pack 0

private theorem makeSafeMaskAux_testBit (av enf pmask : Nat) :
    ∀ (n i : Nat), (makeSafeMaskAux av enf pmask n).testBit i =
      (decide (i < n) && !av.testBit i && !enf.testBit i && !pmask.testBit i)
  | 0, i => by simp [makeSafeMaskAux]
  | n + 1, i => by
    unfold makeSafeMaskAux
    rw [Nat.testBit_or, makeSafeMaskAux_testBit av enf pmask n i]
    by_cases hin : i < n
    · have hne : n ≠ i := by omega
      have h1 : decide (i < n) = true := decide_eq_true hin
      have h2 : decide (i < n + 1) = true := decide_eq_true (by omega)
      cases hcond : (!av.testBit n && !enf.testBit n && !pmask.testBit n) <;>
        simp [h1, h2, Nat.one_shiftLeft, hne]
    · by_cases heq : i = n
      · subst heq
        have h1 : decide (i < i) = false := decide_eq_false (Nat.lt_irrefl i)
        have h2 : decide (i < i + 1) = true := decide_eq_true (Nat.lt_succ_self i)
        cases hcond : (!av.testBit i && !enf.testBit i && !pmask.testBit i) <;>
          simp [hcond, Nat.one_shiftLeft]
      · have h1 : decide (i < n) = false := decide_eq_false hin
        have h2 : decide (i < n + 1) = false := decide_eq_false (by omega)
        have hne : n ≠ i := fun h => heq h.symm
        cases hcond : (!av.testBit n && !enf.testBit n && !pmask.testBit n) <;>
          simp [h1, h2, Nat.one_shiftLeft, hne]

private theorem buildPoisonMask_sound {N k av avF : Nat}
    (hnoF : ¬ HasKAP N k avF)
    (hsub : ∀ i < N, av.testBit i = true → avF.testBit i = true) :
    ∀ (ps : List (Nat × Nat × Nat)) (acc res : Nat),
      (∀ i < N, acc.testBit i = true → avF.testBit i = false) →
      buildPoisonMask N k av ps acc = some res →
      ∀ i < N, res.testBit i = true → avF.testBit i = false
  | [], acc, res, hacc, h => by
    unfold buildPoisonMask at h; injection h with h; subst h; exact hacc
  | (x, a, d) :: ps, acc, res, hacc, h => by
    unfold buildPoisonMask at h
    split at h
    · rename_i hcond
      dsimp only at h
      split at h
      · rename_i hhit
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        have heq : (apMask a d k &&& (av ||| (1 <<< x))) = apMask a d k := beq_iff_eq.mp hhit
        have hxF : avF.testBit x = false := by
          cases hfx : avF.testBit x with
          | false => rfl
          | true =>
            exfalso
            apply hnoF
            refine ⟨a, d, hcond.1, hcond.2, ?_⟩
            intro t ht
            have hm : (apMask a d k).testBit (a + t * d) = true := (apMask_testBit a d k _).mpr ⟨t, ht, rfl⟩
            have hbit := congrArg (fun z => z.testBit (a + t * d)) heq
            rw [Nat.testBit_and, hm, Bool.true_and, testBit_or_one_shift, Bool.or_eq_true, decide_eq_true_eq] at hbit
            have hidx : a + t * d < N := by
              have : t * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega); omega
            rcases hbit with havb | hxeq
            · exact hsub _ hidx havb
            · rw [← hxeq]; exact hfx
        apply buildPoisonMask_sound hnoF hsub ps (acc ||| (1 <<< x)) res _ h
        intro i hi hbi
        rw [testBit_or_one_shift, Bool.or_eq_true, decide_eq_true_eq] at hbi
        rcases hbi with h1 | rfl
        · exact hacc i hi h1
        · exact hxF
      · cases h
    · cases h

private theorem filter_partition_N (L : List Nat) (p q : Nat → Bool) :
    (L.filter (fun i => p i && q i)).length + (L.filter (fun i => p i && !q i)).length =
      (L.filter p).length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases p x <;> cases q x <;> simp <;> omega

private theorem filter_mono_N (L : List Nat) (p q : Nat → Bool)
    (h : ∀ i ∈ L, p i = true → q i = true) :
    (L.filter p).length ≤ (L.filter q).length := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    have hxs := ih (fun i hi => h i (List.mem_cons_of_mem x hi))
    simp only [List.filter_cons]
    cases hp : p x with
    | false => cases q x <;> simp <;> omega
    | true => simp [h x List.mem_cons_self hp]; omega

private theorem filter_disj_or_N (L : List Nat) (p q : Nat → Bool)
    (hd : ∀ i ∈ L, !(p i && q i) = true) :
    (L.filter (fun i => p i || q i)).length = (L.filter p).length + (L.filter q).length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    have hxs := ih (fun i hi => hd i (List.mem_cons_of_mem x hi))
    have hx := hd x List.mem_cons_self
    simp only [List.filter_cons]
    cases hp : p x <;> cases hq : q x <;> simp [hp, hq] at hx ⊢ <;> omega

private def missN (N S m : Nat) : Nat :=
  ((List.range N).filter (fun i => m.testBit i && !S.testBit i)).length

private theorem checkEnfPackList_sound {N k av safeMask avF : Nat}
    (hnoF : ¬ HasKAP N k avF)
    (hsub : ∀ i < N, av.testBit i = true → avF.testBit i = true) :
    ∀ (ps : List (Nat × Nat)) (used : Nat),
      (∀ i < N, used.testBit i = true → safeMask.testBit i = true) →
      checkEnfPackList N k av safeMask ps used = true →
      missN N avF used + ps.length ≤ missN N avF safeMask
  | [], used, hsubU, _ => by
    simp only [List.length_nil, Nat.add_zero]
    unfold missN
    apply filter_mono_N
    intro i hi hbi
    rw [Bool.and_eq_true] at hbi ⊢
    exact ⟨hsubU i (List.mem_range.mp hi) hbi.1, hbi.2⟩
  | (a, d) :: ps, used, hsubU, hchk => by
    unfold checkEnfPackList at hchk
    split at hchk
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond hchk
      obtain ⟨⟨hcov, hdisj⟩, hrest⟩ := hchk
      let m := apMask a d k
      let rem := m &&& safeMask
      have hpos : 1 ≤ missN N avF rem := by
        unfold missN
        cases hlen : ((List.range N).filter (fun i => rem.testBit i && !avF.testBit i)).length with
        | succ _ => omega
        | zero =>
          exfalso
          have hnil := List.eq_nil_of_length_eq_zero hlen
          apply hnoF
          refine ⟨a, d, hcond.1, hcond.2, ?_⟩
          intro t ht
          have hmi : m.testBit (a + t * d) = true := (apMask_testBit a d k _).mpr ⟨t, ht, rfl⟩
          have hidx : a + t * d < N := by
            have : t * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega); omega
          have hbit := congrArg (fun z => z.testBit (a + t * d)) hcov
          rw [Nat.testBit_and, hmi, Bool.true_and, Nat.testBit_or, Bool.or_eq_true] at hbit
          rcases hbit with havb | hsfb
          · exact hsub _ hidx havb
          · cases hfb : avF.testBit (a + t * d) with
            | true => rfl
            | false =>
              have hmem : (a + t * d) ∈ (List.range N).filter (fun i => rem.testBit i && !avF.testBit i) := by
                rw [List.mem_filter, List.mem_range]
                exact ⟨hidx, by simp [rem, Nat.testBit_and, hmi, hsfb, hfb]⟩
              rw [hnil] at hmem; cases hmem
      have hsubU' : ∀ i < N, (used ||| rem).testBit i = true → safeMask.testBit i = true := by
        intro i hi hbi
        rw [Nat.testBit_or, Bool.or_eq_true] at hbi
        rcases hbi with h1 | h2
        · exact hsubU i hi h1
        · rw [Nat.testBit_and, Bool.and_eq_true] at h2; exact h2.2
      have hrec := checkEnfPackList_sound hnoF hsub ps (used ||| rem) hsubU' hrest
      have hadd : missN N avF (used ||| rem) = missN N avF used + missN N avF rem := by
        unfold missN
        have heq : (List.range N).filter (fun i => (used ||| rem).testBit i && !avF.testBit i) =
            (List.range N).filter (fun i => (used.testBit i && !avF.testBit i) || (rem.testBit i && !avF.testBit i)) := by
          congr 1; funext i; rw [Nat.testBit_or]
          cases used.testBit i <;> cases rem.testBit i <;> cases avF.testBit i <;> rfl
        rw [heq]
        apply filter_disj_or_N
        intro i _
        have hb := congrArg (fun z => z.testBit i) hdisj
        rw [Nat.testBit_and, Nat.zero_testBit] at hb
        cases hu : used.testBit i <;> cases hr : rem.testBit i
        · simp
        · simp
        · simp
        · dsimp only [rem, m] at hr
          rw [Nat.testBit_and, Bool.and_eq_true] at hr
          simp [hu, hr] at hb
      rw [hadd] at hrec
      simp only [List.length_cons]
      omega
    · cases hchk

theorem checkEnfPigeonLeaf_sound {N k : Nat} {avTurn : Bool} {av enf : Nat}
    {poisons : List (Nat × Nat × Nat)} {pack : List (Nat × Nat)}
    (h : checkEnfPigeonLeaf N k avTurn av enf poisons pack = true) :
    EnforcerWins N k avTurn av enf := by
  rw [← Classical.not_not (a := EnforcerWins N k avTurn av enf)]
  intro hnoE
  have hA : AvoiderWins N k avTurn av enf := (avoiderWins_iff_not_enforcerWins N k avTurn av enf).mpr hnoE
  obtain ⟨avF, hnoF, hsubF, hlenF⟩ := avoider_final_set_exists (emptyCount N av enf) avTurn av enf rfl hA
  unfold checkEnfPigeonLeaf at h
  cases hp : buildPoisonMask N k av poisons 0 with
  | none => rw [hp] at h; exact Bool.noConfusion h
  | some pmask =>
    rw [hp] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hle, hlt⟩, hpk⟩ := h
    have hpois := buildPoisonMask_sound hnoF hsubF poisons 0 pmask (fun _ _ hb => by simp at hb) hp
    let safeMask := makeSafeMaskAux av enf pmask N
    change pack.length ≤ popcountN N safeMask at hle
    change popcountN N safeMask - pack.length < avoiderMovesLeft (emptyCount N av enf) avTurn at hlt
    have hmiss : missN N avF 0 + pack.length ≤ missN N avF safeMask :=
      checkEnfPackList_sound hnoF hsubF pack 0 (fun _ _ hb => by simp at hb) hpk
    have h0 : missN N avF 0 = 0 := by unfold missN; simp
    rw [h0, Nat.zero_add] at hmiss
    -- Every empty square in avF MUST lie in safeMask (since poisons cannot be in avF!)
    have hcnt_eq : ((List.range N).filter (fun i => !av.testBit i && !enf.testBit i && avF.testBit i)).length =
        ((List.range N).filter (fun i => safeMask.testBit i && avF.testBit i)).length := by
      congr 1; apply List.filter_congr
      intro i hi
      have hiN : i < N := List.mem_range.mp hi
      rw [makeSafeMaskAux_testBit, decide_eq_true hiN, Bool.true_and]
      cases hfa : avF.testBit i with
      | false => simp
      | true =>
        cases hpm : pmask.testBit i with
        | false => simp
        | true =>
          have hbot := hpois i hiN hpm
          rw [hfa] at hbot; exact Bool.noConfusion hbot
    have hpart := filter_partition_N (List.range N) (fun i => safeMask.testBit i) (fun i => avF.testBit i)
    change ((List.range N).filter (fun i => safeMask.testBit i && avF.testBit i)).length +
           missN N avF safeMask = popcountN N safeMask at hpart
    rw [← hcnt_eq, hlenF] at hpart
    omega

/-! ## 6. Fast 8-Way Positional Trie (`STrie8`) & Packed-State Strategy DAG Verifiers -/

/-- Native-GMP `testBit`: `Nat.beq (Nat.land (Nat.shiftRight m i) 1) 1`. -/
def fastBit (m i : Nat) : Bool := Nat.beq (Nat.land 1 (Nat.shiftRight m i)) 1

private theorem fastBit_eq_testBit (m i : Nat) : fastBit m i = m.testBit i := by
  unfold fastBit Nat.testBit
  have hlt : Nat.land 1 (Nat.shiftRight m i) < 2 := by
    change 1 &&& (m >>> i) < 2
    rw [Nat.and_comm]
    have hmod : (m >>> i) &&& 1 = (m >>> i) % 2 := by
      exact Nat.and_two_pow_sub_one_eq_mod (m >>> i) 1
    rw [hmod]; exact Nat.mod_lt _ (by decide)
  have hcas : Nat.land 1 (Nat.shiftRight m i) = 0 ∨ Nat.land 1 (Nat.shiftRight m i) = 1 := by omega
  change Nat.beq (Nat.land 1 (Nat.shiftRight m i)) 1 = (Nat.land 1 (Nat.shiftRight m i) != 0)
  rcases hcas with h0 | h1
  · rw [h0]; rfl
  · rw [h1]; rfl

/-- Native-GMP fast `revMask` using direct `Nat.lor`/`Nat.shiftLeft`/`Nat.sub`. -/
def fastRevAux (N m : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 =>
    let prev := fastRevAux N m i
    if fastBit m i then Nat.lor prev (Nat.shiftLeft 1 (Nat.sub (Nat.sub N 1) i)) else prev

def fastRevMask (N m : Nat) : Nat := fastRevAux N m N

private theorem fastRevAux_eq (N m : Nat) : ∀ i, fastRevAux N m i = revMaskAux N m i
  | 0 => rfl
  | i + 1 => by
    unfold fastRevAux revMaskAux
    rw [fastRevAux_eq N m i, fastBit_eq_testBit]
    cases m.testBit i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      apply Nat.eq_of_testBit_eq; intro j; simp
    · simp only [↓reduceIte]; rfl

private theorem fastRevMask_eq (N m : Nat) : fastRevMask N m = revMask N m :=
  fastRevAux_eq N m N

/-- Fast O(1) bitmask pairing leaf using Kernighan power-of-two check `(rem &&& (rem - 1)) == 0`. -/
def fastPairsMask : List (Nat × Nat) → Nat
  | [] => 0
  | (u, v) :: ps => Nat.lor (Nat.lor (Nat.shiftLeft 1 u) (Nat.shiftLeft 1 v)) (fastPairsMask ps)

private theorem fastPairsMask_eq : ∀ P, fastPairsMask P = pairsMask P
  | [] => rfl
  | (u, v) :: ps => by
    unfold fastPairsMask pairsMask
    rw [fastPairsMask_eq ps]
    apply Nat.eq_of_testBit_eq; intro i
    change ((1 <<< u ||| 1 <<< v) ||| pairsMask ps).testBit i = ((1 <<< u ||| 1 <<< v) ||| pairsMask ps).testBit i
    rfl

def fastCheckPairsDisjoint (N av enf : Nat) : List (Nat × Nat) → Nat → Bool
  | [], _ => true
  | (u, v) :: ps, used =>
      let occ := Nat.lor (Nat.lor av enf) used
      Nat.blt u N && Nat.blt v N && !Nat.beq u v &&
      Nat.beq (Nat.land occ (Nat.shiftLeft 1 u)) 0 &&
      Nat.beq (Nat.land occ (Nat.shiftLeft 1 v)) 0 &&
      fastCheckPairsDisjoint N av enf ps (Nat.lor used (Nat.lor (Nat.shiftLeft 1 u) (Nat.shiftLeft 1 v)))

private theorem land_bit_eq_zero_iff (m x : Nat) :
    Nat.beq (Nat.land m (Nat.shiftLeft 1 x)) 0 = !m.testBit x := by
  cases hm : m.testBit x with
  | false =>
    simp only [Bool.not_false]
    apply Nat.beq_eq.mpr
    apply Nat.eq_of_testBit_eq; intro i
    change (m &&& (1 <<< x)).testBit i = (0 : Nat).testBit i
    rw [Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hxi : x = i
    · subst hxi; simp [hm]
    · simp [hxi]
  | true =>
    simp only [Bool.not_true]
    cases hb : Nat.beq (Nat.land m (Nat.shiftLeft 1 x)) 0 with
    | false => rfl
    | true =>
      exfalso
      have heq : (m &&& (1 <<< x)) = 0 := Nat.beq_eq.mp hb
      have hbit := congrArg (fun z => z.testBit x) heq
      rw [Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow, hm, Nat.zero_testBit] at hbit
      simp at hbit

private theorem fastCheckPairsDisjoint_eq (N av enf : Nat) :
    ∀ P used, fastCheckPairsDisjoint N av enf P used = checkPairsDisjoint N av enf P used
  | [], _ => rfl
  | (u, v) :: ps, used => by
    unfold fastCheckPairsDisjoint checkPairsDisjoint
    have hu : Nat.beq (Nat.land (Nat.lor (Nat.lor av enf) used) (Nat.shiftLeft 1 u)) 0 =
        (!av.testBit u && !enf.testBit u && !used.testBit u) := by
      rw [land_bit_eq_zero_iff]
      change (!((av ||| enf) ||| used).testBit u) = (!av.testBit u && !enf.testBit u && !used.testBit u)
      rw [Nat.testBit_or, Nat.testBit_or]
      cases av.testBit u <;> cases enf.testBit u <;> cases used.testBit u <;> rfl
    have hv : Nat.beq (Nat.land (Nat.lor (Nat.lor av enf) used) (Nat.shiftLeft 1 v)) 0 =
        (!av.testBit v && !enf.testBit v && !used.testBit v) := by
      rw [land_bit_eq_zero_iff]
      change (!((av ||| enf) ||| used).testBit v) = (!av.testBit v && !enf.testBit v && !used.testBit v)
      rw [Nat.testBit_or, Nat.testBit_or]
      cases av.testBit v <;> cases enf.testBit v <;> cases used.testBit v <;> rfl
    have hused : Nat.lor used (Nat.lor (Nat.shiftLeft 1 u) (Nat.shiftLeft 1 v)) =
        used ||| (1 <<< u) ||| (1 <<< v) := by
      apply Nat.eq_of_testBit_eq; intro i
      change (used ||| (1 <<< u ||| 1 <<< v)).testBit i = ((used ||| 1 <<< u) ||| 1 <<< v).testBit i
      simp only [Nat.testBit_or]
      cases used.testBit i <;> cases (1 <<< u).testBit i <;> cases (1 <<< v).testBit i <;> rfl
    have hbu : Nat.blt u N = decide (u < N) := by
      cases h : decide (u < N) with
      | true => exact Nat.blt_eq.mpr (of_decide_eq_true h)
      | false =>
        cases hb : Nat.blt u N with
        | false => rfl
        | true => exact absurd (decide_eq_true (Nat.blt_eq.mp hb)) (by rw [h]; decide)
    have hbv : Nat.blt v N = decide (v < N) := by
      cases h : decide (v < N) with
      | true => exact Nat.blt_eq.mpr (of_decide_eq_true h)
      | false =>
        cases hb : Nat.blt v N with
        | false => rfl
        | true => exact absurd (decide_eq_true (Nat.blt_eq.mp hb)) (by rw [h]; decide)
    have hne : (!Nat.beq u v) = (u != v) := rfl
    dsimp only
    rw [hu, hv, hused, hbu, hbv, hne, fastCheckPairsDisjoint_eq N av enf ps]
    cases decide (u < N) <;> cases decide (v < N) <;> cases (u != v) <;>
    cases av.testBit u <;> cases enf.testBit u <;> cases used.testBit u <;>
    cases av.testBit v <;> cases enf.testBit v <;> cases used.testBit v <;> rfl

def fastPairCovers (P : List (Nat × Nat)) (m : Nat) : Bool :=
  P.any fun (u, v) =>
    let pm := Nat.lor (Nat.shiftLeft 1 u) (Nat.shiftLeft 1 v)
    Nat.beq (Nat.land m pm) pm

private theorem fastPairCovers_eq (P : List (Nat × Nat)) (m : Nat) :
    fastPairCovers P m = pairListCovers P m := by
  unfold fastPairCovers pairListCovers
  induction P with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨u, v⟩
    simp only [List.any_cons, ih]
    congr 1
    cases h1 : m.testBit u <;> cases h2 : m.testBit v
    · cases hb : Nat.beq (Nat.land m (Nat.lor (Nat.shiftLeft 1 u) (Nat.shiftLeft 1 v)))
          (Nat.lor (Nat.shiftLeft 1 u) (Nat.shiftLeft 1 v)) with
      | false => rfl
      | true =>
        exfalso
        have heq : (m &&& ((1 <<< u) ||| (1 <<< v))) = ((1 <<< u) ||| (1 <<< v)) := Nat.beq_eq.mp hb
        have hbit := congrArg (fun z => z.testBit u) heq
        rw [Nat.testBit_and, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, h1] at hbit
        simp at hbit
    · cases hb : Nat.beq (Nat.land m (Nat.lor (Nat.shiftLeft 1 u) (Nat.shiftLeft 1 v)))
          (Nat.lor (Nat.shiftLeft 1 u) (Nat.shiftLeft 1 v)) with
      | false => rfl
      | true =>
        exfalso
        have heq : (m &&& ((1 <<< u) ||| (1 <<< v))) = ((1 <<< u) ||| (1 <<< v)) := Nat.beq_eq.mp hb
        have hbit := congrArg (fun z => z.testBit u) heq
        rw [Nat.testBit_and, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, h1] at hbit
        simp at hbit
    · cases hb : Nat.beq (Nat.land m (Nat.lor (Nat.shiftLeft 1 u) (Nat.shiftLeft 1 v)))
          (Nat.lor (Nat.shiftLeft 1 u) (Nat.shiftLeft 1 v)) with
      | false => rfl
      | true =>
        exfalso
        have heq : (m &&& ((1 <<< u) ||| (1 <<< v))) = ((1 <<< u) ||| (1 <<< v)) := Nat.beq_eq.mp hb
        have hbit := congrArg (fun z => z.testBit v) heq
        rw [Nat.testBit_and, Nat.testBit_or, Nat.one_shiftLeft, Nat.one_shiftLeft,
            Nat.testBit_two_pow, Nat.testBit_two_pow, h2] at hbit
        simp at hbit
    · simp only [Bool.and_self]
      apply Nat.beq_eq.mpr
      apply Nat.eq_of_testBit_eq; intro i
      change (m &&& ((1 <<< u) ||| (1 <<< v))).testBit i = ((1 <<< u) ||| (1 <<< v)).testBit i
      rw [Nat.testBit_and, Nat.testBit_or, Nat.one_shiftLeft, Nat.one_shiftLeft,
          Nat.testBit_two_pow, Nat.testBit_two_pow]
      by_cases hui : u = i
      · subst hui; simp [h1]
      · by_cases hvi : v = i
        · subst hvi; simp [h2]
        · simp [hui, hvi]

private theorem two_pow_of_kernighan {r : Nat} (hpos : 0 < r) (hk : (r &&& (r - 1)) = 0) :
    ∃ w : Nat, r = 2 ^ w := by
  let w := Nat.log2 r
  have hle : 2 ^ w ≤ r := Nat.log2_self_le (by omega)
  have hlt : r < 2 ^ (w + 1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self w)
  by_cases heq : r = 2 ^ w
  · exact ⟨w, heq⟩
  · exfalso
    have hgt : 2 ^ w ≤ r - 1 := by omega
    have hlt1 : r - 1 < 2 ^ (w + 1) := by omega
    have hbw : ∀ x, 2 ^ w ≤ x → x < 2 ^ (w + 1) → x.testBit w = true := by
      intro x hx1 hx2
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hdiv : x / 2 ^ w = 1 := by
        have h1 : 1 ≤ x / 2 ^ w := (Nat.le_div_iff_mul_le (Nat.two_pow_pos w)).mpr (by omega)
        have h2 : x / 2 ^ w < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w)).mpr (by
          have : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [Nat.pow_succ, Nat.mul_comm]
          omega)
        omega
      rw [hdiv]; rfl
    have hb1 := hbw r hle hlt
    have hb2 := hbw (r - 1) hgt hlt1
    have hbit := congrArg (fun z => z.testBit w) hk
    rw [Nat.testBit_and, hb1, hb2, Nat.zero_testBit] at hbit
    exact Bool.noConfusion hbit

def fastCheckPairingLeaf (N : Nat) (aps : List Nat) (avTurn : Bool) (av enf : Nat) (P : List (Nat × Nat)) : Bool :=
  let all := Nat.sub (Nat.shiftLeft 1 N) 1
  let pm := fastPairsMask P
  let rem := Nat.land all (Nat.xor all (Nat.lor (Nat.lor av enf) pm))
  let okRem := if avTurn then Nat.beq rem 0 else Nat.beq (Nat.land rem (Nat.sub rem 1)) 0
  Nat.beq (Nat.land av enf) 0 &&
  okRem &&
  fastCheckPairsDisjoint N av enf P 0 &&
  aps.all (fun m => !Nat.beq (Nat.land m enf) 0 || fastPairCovers P m)

private theorem fastCheckPairingLeaf_sound {N k : Nat} (hk : 2 ≤ k) {aps : List Nat}
    (haps : aps = allAPMasks N k) {avTurn : Bool} {av enf : Nat} {P : List (Nat × Nat)}
    (h : fastCheckPairingLeaf N aps avTurn av enf P = true) :
    AvoiderWins N k avTurn av enf := by
  apply checkPairingLeaf_sound hk
  unfold checkPairingLeaf checkPairingLeafAps
  unfold fastCheckPairingLeaf at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨hdisj, hrem⟩, hpd⟩, hap⟩ := h
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · exact hdisj
  · let all := (1 <<< N) - 1
    let pm := pairsMask P
    let rem := all &&& (all ^^^ ((av ||| enf) ||| pm))
    have hrem_bit : ∀ i < N, rem.testBit i = (!av.testBit i && !enf.testBit i && !pm.testBit i) := by
      intro i hi
      have hall : all.testBit i = true := by
        dsimp only [all]; rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
      dsimp only [rem]
      rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_or, hall]
      cases av.testBit i <;> cases enf.testBit i <;> cases pm.testBit i <;> rfl
    have hrem_eq : rem = Nat.land (Nat.sub (Nat.shiftLeft 1 N) 1)
        (Nat.xor (Nat.sub (Nat.shiftLeft 1 N) 1) (Nat.lor (Nat.lor av enf) (fastPairsMask P))) := by
      rw [fastPairsMask_eq]; rfl
    cases avTurn with
    | true =>
      simp only [↓reduceIte] at hrem ⊢
      have hr0 : rem = 0 := by rw [hrem_eq]; exact Nat.beq_eq.mp hrem
      have hnil : (List.range N).filter (fun i => !av.testBit i && !enf.testBit i && !pm.testBit i) = [] := by
        rw [List.filter_eq_nil_iff]
        intro i hi
        have hiN := List.mem_range.mp hi
        rw [← hrem_bit i hiN, hr0, Nat.zero_testBit]; decide
      change ((List.range N).filter (fun i => !av.testBit i && !enf.testBit i && !pm.testBit i)).isEmpty = true
      rw [hnil]; rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hrem ⊢
      have hkr : (rem &&& (rem - 1)) = 0 := by rw [hrem_eq]; exact Nat.beq_eq.mp hrem
      let L := (List.range N).filter (fun i => !av.testBit i && !enf.testBit i && !pm.testBit i)
      change L.length ≤ 1
      cases hL : L with
      | nil => simp
      | cons a bs =>
        cases bs with
        | nil => simp
        | cons b cs =>
          exfalso
          have hnd : L.Nodup := List.nodup_range.sublist List.filter_sublist
          rw [hL, List.nodup_cons] at hnd
          have hab : a ≠ b := fun heq => hnd.1 (heq ▸ List.mem_cons_self ..)
          have ha_mem : a ∈ L := by rw [hL]; exact List.mem_cons_self ..
          have hb_mem : b ∈ L := by rw [hL]; exact List.mem_cons_of_mem _ List.mem_cons_self
          rw [List.mem_filter, List.mem_range] at ha_mem hb_mem
          have hra : rem.testBit a = true := by rw [hrem_bit a ha_mem.1]; exact ha_mem.2
          have hrb : rem.testBit b = true := by rw [hrem_bit b hb_mem.1]; exact hb_mem.2
          have hpos : 0 < rem := by
            cases hr0 : rem with
            | zero => rw [hr0, Nat.zero_testBit] at hra; exact Bool.noConfusion hra
            | succ _ => omega
          obtain ⟨w, hw⟩ := two_pow_of_kernighan hpos hkr
          rw [hw, Nat.testBit_two_pow, decide_eq_true_eq] at hra hrb
          exact hab (hra.symm.trans hrb)
  · rw [← fastCheckPairsDisjoint_eq]; exact hpd
  · rw [← haps]
    rw [List.all_eq_true] at hap ⊢
    intro m hm
    have := hap m hm
    rw [fastPairCovers_eq] at this
    exact this

/-- Positional 8-way trie storing packed state keys (`packState av enf t`). -/
inductive STrie8 where
  | empty : STrie8
  | node (v : Option Nat) (c0 c1 c2 c3 c4 c5 c6 c7 : STrie8) : STrie8

def STrie8.get : STrie8 → Nat → Option Nat
  | .empty, _ => none
  | .node v c0 c1 c2 c3 c4 c5 c6 c7, k =>
    if Nat.beq k 0 then v
    else
      let r := Nat.mod k 8
      let q := Nat.div k 8
      if Nat.ble r 3 then
        if Nat.ble r 1 then (if Nat.beq r 0 then c0.get q else c1.get q)
        else (if Nat.beq r 2 then c2.get q else c3.get q)
      else
        if Nat.ble r 5 then (if Nat.beq r 4 then c4.get q else c5.get q)
        else (if Nat.beq r 6 then c6.get q else c7.get q)

def STrie8.setAux : Nat → STrie8 → Nat → Nat → STrie8
  | 0, .empty, _, val => .node (some val) .empty .empty .empty .empty .empty .empty .empty .empty
  | 0, .node _ c0 c1 c2 c3 c4 c5 c6 c7, _, val => .node (some val) c0 c1 c2 c3 c4 c5 c6 c7
  | fuel + 1, .empty, k, val =>
    if Nat.beq k 0 then .node (some val) .empty .empty .empty .empty .empty .empty .empty .empty
    else
      let r := Nat.mod k 8
      let q := Nat.div k 8
      if Nat.ble r 3 then
        if Nat.ble r 1 then
          if Nat.beq r 0 then .node none (STrie8.setAux fuel .empty q val) .empty .empty .empty .empty .empty .empty .empty
          else .node none .empty (STrie8.setAux fuel .empty q val) .empty .empty .empty .empty .empty .empty
        else
          if Nat.beq r 2 then .node none .empty .empty (STrie8.setAux fuel .empty q val) .empty .empty .empty .empty .empty
          else .node none .empty .empty .empty (STrie8.setAux fuel .empty q val) .empty .empty .empty .empty
      else
        if Nat.ble r 5 then
          if Nat.beq r 4 then .node none .empty .empty .empty .empty (STrie8.setAux fuel .empty q val) .empty .empty .empty
          else .node none .empty .empty .empty .empty .empty (STrie8.setAux fuel .empty q val) .empty .empty
        else
          if Nat.beq r 6 then .node none .empty .empty .empty .empty .empty .empty (STrie8.setAux fuel .empty q val) .empty
          else .node none .empty .empty .empty .empty .empty .empty .empty (STrie8.setAux fuel .empty q val)
  | fuel + 1, .node v c0 c1 c2 c3 c4 c5 c6 c7, k, val =>
    if Nat.beq k 0 then .node (some val) c0 c1 c2 c3 c4 c5 c6 c7
    else
      let r := Nat.mod k 8
      let q := Nat.div k 8
      if Nat.ble r 3 then
        if Nat.ble r 1 then
          if Nat.beq r 0 then .node v (STrie8.setAux fuel c0 q val) c1 c2 c3 c4 c5 c6 c7
          else .node v c0 (STrie8.setAux fuel c1 q val) c2 c3 c4 c5 c6 c7
        else
          if Nat.beq r 2 then .node v c0 c1 (STrie8.setAux fuel c2 q val) c3 c4 c5 c6 c7
          else .node v c0 c1 c2 (STrie8.setAux fuel c3 q val) c4 c5 c6 c7
      else
        if Nat.ble r 5 then
          if Nat.beq r 4 then .node v c0 c1 c2 c3 (STrie8.setAux fuel c4 q val) c5 c6 c7
          else .node v c0 c1 c2 c3 c4 (STrie8.setAux fuel c5 q val) c6 c7
        else
          if Nat.beq r 6 then .node v c0 c1 c2 c3 c4 c5 (STrie8.setAux fuel c6 q val) c7
          else .node v c0 c1 c2 c3 c4 c5 c6 (STrie8.setAux fuel c7 q val)

def STrie8.set (t : STrie8) (k val : Nat) : STrie8 := STrie8.setAux 7 t k val

private def AllVals8 (P : Nat → Prop) : STrie8 → Prop
  | .empty => True
  | .node v c0 c1 c2 c3 c4 c5 c6 c7 =>
    (∀ x, v = some x → P x) ∧
    AllVals8 P c0 ∧ AllVals8 P c1 ∧ AllVals8 P c2 ∧ AllVals8 P c3 ∧
    AllVals8 P c4 ∧ AllVals8 P c5 ∧ AllVals8 P c6 ∧ AllVals8 P c7

private theorem allVals8_get {P : Nat → Prop} :
    ∀ {t : STrie8}, AllVals8 P t → ∀ {k x : Nat}, t.get k = some x → P x
  | .empty, _, _, _, h => by simp [STrie8.get] at h
  | .node _ c0 c1 c2 c3 c4 c5 c6 c7, hA, _, _, h => by
    rcases hA with ⟨hv, h0, h1, h2, h3, h4, h5, h6, h7⟩
    unfold STrie8.get at h
    split at h
    · exact hv _ h
    · dsimp only at h
      split at h
      · split at h
        · split at h
          · exact allVals8_get h0 h
          · exact allVals8_get h1 h
        · split at h
          · exact allVals8_get h2 h
          · exact allVals8_get h3 h
      · split at h
        · split at h
          · exact allVals8_get h4 h
          · exact allVals8_get h5 h
        · split at h
          · exact allVals8_get h6 h
          · exact allVals8_get h7 h

private theorem allVals8_setAux {P : Nat → Prop}
    (fuel : Nat) (t : STrie8) (k val : Nat) (ht : AllVals8 P t) (hval : P val) :
    AllVals8 P (STrie8.setAux fuel t k val) := by
  induction fuel generalizing t k with
  | zero =>
    cases t with
    | empty => exact ⟨fun _ h => by injection h with h; subst h; exact hval, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    | node _ c0 c1 c2 c3 c4 c5 c6 c7 =>
      rcases ht with ⟨_, h0, h1, h2, h3, h4, h5, h6, h7⟩
      exact ⟨fun _ h => by injection h with h; subst h; exact hval, h0, h1, h2, h3, h4, h5, h6, h7⟩
  | succ fuel ih =>
    cases t with
    | empty =>
      unfold STrie8.setAux
      have hnone : ∀ x, (none : Option Nat) = some x → P x := fun _ h => nomatch h
      have hsome : ∀ x, (some val : Option Nat) = some x → P x := fun _ h => by injection h with h; subst h; exact hval
      split
      · exact ⟨hsome, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
      · dsimp only
        split
        · split
          · split
            · exact ⟨hnone, ih .empty _ trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
            · exact ⟨hnone, trivial, ih .empty _ trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
          · split
            · exact ⟨hnone, trivial, trivial, ih .empty _ trivial, trivial, trivial, trivial, trivial, trivial⟩
            · exact ⟨hnone, trivial, trivial, trivial, ih .empty _ trivial, trivial, trivial, trivial, trivial⟩
        · split
          · split
            · exact ⟨hnone, trivial, trivial, trivial, trivial, ih .empty _ trivial, trivial, trivial, trivial⟩
            · exact ⟨hnone, trivial, trivial, trivial, trivial, trivial, ih .empty _ trivial, trivial, trivial⟩
          · split
            · exact ⟨hnone, trivial, trivial, trivial, trivial, trivial, trivial, ih .empty _ trivial, trivial⟩
            · exact ⟨hnone, trivial, trivial, trivial, trivial, trivial, trivial, trivial, ih .empty _ trivial⟩
    | node v c0 c1 c2 c3 c4 c5 c6 c7 =>
      rcases ht with ⟨hv, h0, h1, h2, h3, h4, h5, h6, h7⟩
      unfold STrie8.setAux
      have hsome : ∀ x, (some val : Option Nat) = some x → P x := fun _ h => by injection h with h; subst h; exact hval
      split
      · exact ⟨hsome, h0, h1, h2, h3, h4, h5, h6, h7⟩
      · dsimp only
        split
        · split
          · split
            · exact ⟨hv, ih c0 _ h0, h1, h2, h3, h4, h5, h6, h7⟩
            · exact ⟨hv, h0, ih c1 _ h1, h2, h3, h4, h5, h6, h7⟩
          · split
            · exact ⟨hv, h0, h1, ih c2 _ h2, h3, h4, h5, h6, h7⟩
            · exact ⟨hv, h0, h1, h2, ih c3 _ h3, h4, h5, h6, h7⟩
        · split
          · split
            · exact ⟨hv, h0, h1, h2, h3, ih c4 _ h4, h5, h6, h7⟩
            · exact ⟨hv, h0, h1, h2, h3, h4, ih c5 _ h5, h6, h7⟩
          · split
            · exact ⟨hv, h0, h1, h2, h3, h4, h5, ih c6 _ h6, h7⟩
            · exact ⟨hv, h0, h1, h2, h3, h4, h5, h6, ih c7 _ h7⟩

/-- Pack `(av, enf, avTurn)` into a single `Nat` (injective for `av, enf < 65536`, i.e., all `N ≤ 16`). -/
def packState (av enf : Nat) (t : Bool) : Nat :=
  Nat.add (Nat.add av (Nat.mul 65536 enf)) (if t then 4294967296 else 0)

private theorem packState_inj {a1 e1 a2 e2 : Nat} {t1 t2 : Bool}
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

private def EnfCodeValid (N k c : Nat) : Prop :=
  ∃ av enf t, av < 65536 ∧ enf < 65536 ∧ packState av enf t = c ∧ EnforcerWins N k t av enf

private def AvCodeValid (N k c : Nat) : Prop :=
  ∃ av enf t, av < 65536 ∧ enf < 65536 ∧ packState av enf t = c ∧ AvoiderWins N k t av enf

private theorem enfCodeValid_elim {N k av enf : Nat} {t : Bool}
    (ha : av < 65536) (he : enf < 65536) (h : EnfCodeValid N k (packState av enf t)) :
    EnforcerWins N k t av enf := by
  obtain ⟨a0, e0, t0, ha0, he0, heq, hW⟩ := h
  obtain ⟨rfl, rfl, rfl⟩ := packState_inj ha0 he0 ha he heq
  exact hW

private theorem avCodeValid_elim {N k av enf : Nat} {t : Bool}
    (ha : av < 65536) (he : enf < 65536) (h : AvCodeValid N k (packState av enf t)) :
    AvoiderWins N k t av enf := by
  obtain ⟨a0, e0, t0, ha0, he0, heq, hW⟩ := h
  obtain ⟨rfl, rfl, rfl⟩ := packState_inj ha0 he0 ha he heq
  exact hW

/-! ### Bottom-Up Enforcer-Win DAG Verifier (`STrie8`) -/

def fastHasKAPAps (aps : List Nat) (av : Nat) : Bool :=
  aps.any (fun m => Nat.beq (Nat.land av m) m)

def fastNoAliveAPAps (aps : List Nat) (av enf : Nat) : Bool :=
  Nat.beq (Nat.land av enf) 0 && aps.all (fun m => !Nat.beq (Nat.land m enf) 0)

def checkEnfChildRef (N : Nat) (aps : List Nat) (tr : STrie8) (av enf : Nat) (avTurn : Bool) (code : Nat) : Bool :=
  if Nat.beq code 0 then fastHasKAPAps aps av
  else
    let c1 := Nat.sub code 1
    match tr.get (Nat.div c1 2) with
    | none => false
    | some stored =>
        if Nat.beq (Nat.mod c1 2) 1 then
          let ra := fastRevMask N av
          let re := fastRevMask N enf
          Nat.blt ra 65536 && Nat.blt re 65536 && Nat.beq stored (packState ra re avTurn)
        else
          Nat.blt av 65536 && Nat.blt enf 65536 && Nat.beq stored (packState av enf avTurn)

private theorem checkEnfChildRef_sound {N k : Nat} {aps : List Nat} (haps : aps = allAPMasks N k)
    {tr : STrie8} (hValid : AllVals8 (EnfCodeValid N k) tr)
    {av enf : Nat} {avTurn : Bool} {code : Nat}
    (h : checkEnfChildRef N aps tr av enf avTurn code = true) :
    EnforcerWins N k avTurn av enf := by
  unfold checkEnfChildRef at h
  split at h
  · subst haps; exact .done (hasKAP_of_hasKAPBool h)
  · dsimp only at h
    cases hg : tr.get (Nat.div (Nat.sub code 1) 2) with
    | none => rw [hg] at h; exact Bool.noConfusion h
    | some stored =>
      rw [hg] at h; dsimp only at h
      have hV := allVals8_get hValid hg
      split at h
      · simp only [Bool.and_eq_true] at h
        have hra : fastRevMask N av < 65536 := Nat.blt_eq.mp h.1.1
        have hre : fastRevMask N enf < 65536 := Nat.blt_eq.mp h.1.2
        have heq : stored = packState (fastRevMask N av) (fastRevMask N enf) avTurn := Nat.beq_eq.mp h.2
        rw [heq] at hV
        have hE := enfCodeValid_elim hra hre hV
        rw [fastRevMask_eq, fastRevMask_eq] at hE
        exact enforcer_of_rev hE
      · simp only [Bool.and_eq_true] at h
        have ha : av < 65536 := Nat.blt_eq.mp h.1.1
        have he : enf < 65536 := Nat.blt_eq.mp h.1.2
        have heq : stored = packState av enf avTurn := Nat.beq_eq.mp h.2
        rw [heq] at hV
        exact enfCodeValid_elim ha he hV

inductive EnfStep where
  | pigeon (av enf : Nat) (avTurn : Bool) (poisons : List (Nat × Nat × Nat)) (pack : List (Nat × Nat))
  | enfMove (av enf mv childCode : Nat)
  | avBranch (av enf : Nat) (sym : Bool) (branches : List (Nat × Nat))

def EnfStep.state : EnfStep → (Nat × Nat × Bool)
  | .pigeon av enf t _ _ => (av, enf, t)
  | .enfMove av enf _ _ => (av, enf, false)
  | .avBranch av enf _ _ => (av, enf, true)

def lookupBranch (x : Nat) : List (Nat × Nat) → Option Nat
  | [] => none
  | (m, c) :: rest => if Nat.beq m x then some c else lookupBranch x rest

def checkEnfStep (N k : Nat) (aps : List Nat) (tr : STrie8) : EnfStep → Bool
  | .pigeon av enf t poisons pack =>
      Nat.blt av 65536 && Nat.blt enf 65536 && checkEnfPigeonLeaf N k t av enf poisons pack
  | .enfMove av enf mv childCode =>
      Nat.blt av 65536 && Nat.blt enf 65536 &&
      Nat.blt mv N &&
      Nat.beq (Nat.land (Nat.lor av enf) (Nat.shiftLeft 1 mv)) 0 &&
      checkEnfChildRef N aps tr av (Nat.lor enf (Nat.shiftLeft 1 mv)) true childCode
  | .avBranch av enf sym branches =>
      let hasEmp := (List.range N).any (fun x => Nat.beq (Nat.land (Nat.lor av enf) (Nat.shiftLeft 1 x)) 0)
      let symOk := !sym || (Nat.beq (fastRevMask N av) av && Nat.beq (fastRevMask N enf) enf)
      let lim := if sym then Nat.div (Nat.add N 1) 2 else N
      Nat.blt av 65536 && Nat.blt enf 65536 && hasEmp && symOk &&
      (List.range lim).all (fun x =>
        if Nat.beq (Nat.land (Nat.lor av enf) (Nat.shiftLeft 1 x)) 0 then
          match lookupBranch x branches with
          | none => false
          | some code => checkEnfChildRef N aps tr (Nat.lor av (Nat.shiftLeft 1 x)) enf false code
        else true)

private theorem occ_zero_iff (av enf x : Nat) :
    Nat.beq (Nat.land (Nat.lor av enf) (Nat.shiftLeft 1 x)) 0 = true ↔
      av.testBit x = false ∧ enf.testBit x = false := by
  rw [land_bit_eq_zero_iff]
  change !(av ||| enf).testBit x = true ↔ _
  rw [Nat.testBit_or]
  cases av.testBit x <;> cases enf.testBit x <;> simp

private theorem checkEnfStep_sound {N k : Nat} {aps : List Nat} (haps : aps = allAPMasks N k)
    {tr : STrie8} (hValid : AllVals8 (EnfCodeValid N k) tr)
    {st : EnfStep} (h : checkEnfStep N k aps tr st = true) :
    let s := st.state
    EnfCodeValid N k (packState s.1 s.2.1 s.2.2) := by
  cases st with
  | pigeon av enf t poisons pack =>
    unfold checkEnfStep at h
    simp only [Bool.and_eq_true] at h
    exact ⟨av, enf, t, Nat.blt_eq.mp h.1.1, Nat.blt_eq.mp h.1.2, rfl, checkEnfPigeonLeaf_sound h.2⟩
  | enfMove av enf mv code =>
    unfold checkEnfStep at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨ha, he⟩, hmvN⟩, hemp⟩, href⟩ := h
    have ⟨hmav, hmenf⟩ := (occ_zero_iff av enf mv).mp hemp
    refine ⟨av, enf, false, Nat.blt_eq.mp ha, Nat.blt_eq.mp he, rfl, ?_⟩
    exact EnforcerWins.enfMove mv ⟨Nat.blt_eq.mp hmvN, hmav, hmenf⟩
      (checkEnfChildRef_sound haps hValid href)
  | avBranch av enf sym branches =>
    unfold checkEnfStep at h
    dsimp only at h
    simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨ha, he⟩, ⟨x0, hx0r, hx0e⟩⟩, hsymOk⟩, hall⟩ := h
    have ⟨hx0a, hx0f⟩ := (occ_zero_iff av enf x0).mp hx0e
    have hex : ∃ x, isEmptySq N av enf x := ⟨x0, List.mem_range.mp hx0r, hx0a, hx0f⟩
    refine ⟨av, enf, true, Nat.blt_eq.mp ha, Nat.blt_eq.mp he, rfl, ?_⟩
    apply EnforcerWins.avMove hex
    intro x ⟨hxN, havx, henfx⟩
    have hocc : Nat.beq (Nat.land (Nat.lor av enf) (Nat.shiftLeft 1 x)) 0 = true :=
      (occ_zero_iff av enf x).mpr ⟨havx, henfx⟩
    cases sym with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hall
      have hx := hall x (List.mem_range.mpr hxN)
      rw [hocc] at hx; simp only [↓reduceIte] at hx
      cases hl : lookupBranch x branches with
      | none => rw [hl] at hx; exact Bool.noConfusion hx
      | some code => rw [hl] at hx; exact checkEnfChildRef_sound haps hValid hx
    | true =>
      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hsymOk
      have hrav : revMask N av = av := by rw [← fastRevMask_eq]; exact Nat.beq_eq.mp hsymOk.1
      have hrenf : revMask N enf = enf := by rw [← fastRevMask_eq]; exact Nat.beq_eq.mp hsymOk.2
      simp only [↓reduceIte] at hall
      by_cases hxhalf : x < (N + 1) / 2
      · have hx := hall x (List.mem_range.mpr hxhalf)
        rw [hocc] at hx; simp only [↓reduceIte] at hx
        cases hl : lookupBranch x branches with
        | none => rw [hl] at hx; exact Bool.noConfusion hx
        | some code => rw [hl] at hx; exact checkEnfChildRef_sound haps hValid hx
      · let y := N - 1 - x
        have hyhalf : y < (N + 1) / 2 := by omega
        have hyav : av.testBit y = false := by
          have hrv := revMask_testBit (N := N) (m := av) (j := y) (by omega)
          rw [hrav] at hrv; rw [hrv]
          have heq : N - 1 - y = x := by omega
          rw [heq]; exact havx
        have hyenf : enf.testBit y = false := by
          have hrv := revMask_testBit (N := N) (m := enf) (j := y) (by omega)
          rw [hrenf] at hrv; rw [hrv]
          have heq : N - 1 - y = x := by omega
          rw [heq]; exact henfx
        have hyocc : Nat.beq (Nat.land (Nat.lor av enf) (Nat.shiftLeft 1 y)) 0 = true :=
          (occ_zero_iff av enf y).mpr ⟨hyav, hyenf⟩
        have hy := hall y (List.mem_range.mpr hyhalf)
        rw [hyocc] at hy; simp only [↓reduceIte] at hy
        cases hl : lookupBranch y branches with
        | none => rw [hl] at hy; exact Bool.noConfusion hy
        | some code =>
          rw [hl] at hy
          have hEy := checkEnfChildRef_sound haps hValid hy
          have hrev := enforcer_rev hEy
          change EnforcerWins N k false (revMask N (av ||| (1 <<< y))) (revMask N enf) at hrev
          rw [revMask_or_bit (by omega), hrav, hrenf] at hrev
          have heq : N - 1 - y = x := by omega
          rwa [heq] at hrev

def checkEnfDAGAux (N k : Nat) (aps : List Nat) : List EnfStep → Nat → STrie8 → Option (Nat × STrie8)
  | [], idx, tr => some (idx, tr)
  | st :: rest, idx, tr =>
      if checkEnfStep N k aps tr st then
        let s := st.state
        checkEnfDAGAux N k aps rest (Nat.add idx 1) (tr.set idx (packState s.1 s.2.1 s.2.2))
      else none

def checkEnfDAG (N k : Nat) (aps : List Nat) (avFirst : Bool) (steps : List EnfStep) : Bool :=
  (aps == allAPMasks N k) &&
  match checkEnfDAGAux N k aps steps 0 .empty with
  | none => false
  | some (n, tr) =>
      if Nat.beq n 0 then false
      else match tr.get (Nat.sub n 1) with
           | some c => Nat.beq c (packState 0 0 avFirst)
           | none => false

private theorem checkEnfDAGAux_sound {N k : Nat} {aps : List Nat} (haps : aps = allAPMasks N k) :
    ∀ (steps : List EnfStep) (idx : Nat) (tr : STrie8) (n : Nat) (tr' : STrie8),
      AllVals8 (EnfCodeValid N k) tr →
      checkEnfDAGAux N k aps steps idx tr = some (n, tr') →
      AllVals8 (EnfCodeValid N k) tr'
  | [], _, _, _, _, hV, h => by
    unfold checkEnfDAGAux at h; injection h with h; injection h with _ h2; subst h2; exact hV
  | st :: rest, idx, tr, n, tr', hV, h => by
    unfold checkEnfDAGAux at h
    split at h
    · rename_i hst
      have hE := checkEnfStep_sound haps hV hst
      exact checkEnfDAGAux_sound haps rest (Nat.add idx 1)
        (tr.set idx (packState st.state.1 st.state.2.1 st.state.2.2)) n tr'
        (allVals8_setAux 7 tr idx _ hV hE) h
    · cases h

theorem checkEnfDAG_sound {N k : Nat} {aps : List Nat} {avFirst : Bool} {steps : List EnfStep}
    (h : checkEnfDAG N k aps avFirst steps = true) :
    EnforcerWins N k avFirst 0 0 := by
  unfold checkEnfDAG at h
  rw [Bool.and_eq_true] at h
  have haps : aps = allAPMasks N k := beq_iff_eq.mp h.1
  have h := h.2
  cases haux : checkEnfDAGAux N k aps steps 0 .empty with
  | none => rw [haux] at h; exact Bool.noConfusion h
  | some res =>
    rcases res with ⟨n, tr⟩
    rw [haux] at h; dsimp only at h
    split at h
    · exact Bool.noConfusion h
    · cases hg : tr.get (Nat.sub n 1) with
      | none => rw [hg] at h; exact Bool.noConfusion h
      | some c =>
        rw [hg] at h
        have heq : c = packState 0 0 avFirst := Nat.beq_eq.mp h
        have hV := checkEnfDAGAux_sound haps steps 0 .empty n tr trivial haux
        have hVc := allVals8_get hV hg
        rw [heq] at hVc
        exact enfCodeValid_elim (by decide) (by decide) hVc

/-- General-root bottom-up Enforcer-win DAG verifier starting at arbitrary `(rootAv, rootEnf, rootTurn)`. -/
def checkEnfDAGFrom (N k : Nat) (aps : List Nat) (rootAv rootEnf : Nat) (rootTurn : Bool)
    (steps : List EnfStep) : Bool :=
  Nat.blt rootAv 65536 && Nat.blt rootEnf 65536 &&
  (aps == allAPMasks N k) &&
  match checkEnfDAGAux N k aps steps 0 .empty with
  | none => false
  | some (n, tr) =>
      if Nat.beq n 0 then false
      else match tr.get (Nat.sub n 1) with
           | some c => Nat.beq c (packState rootAv rootEnf rootTurn)
           | none => false

theorem checkEnfDAGFrom_sound {N k rootAv rootEnf : Nat} {aps : List Nat} {rootTurn : Bool}
    {steps : List EnfStep}
    (h : checkEnfDAGFrom N k aps rootAv rootEnf rootTurn steps = true) :
    EnforcerWins N k rootTurn rootAv rootEnf := by
  unfold checkEnfDAGFrom at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hav, henf⟩, hapsB⟩, h⟩ := h
  have haps : aps = allAPMasks N k := beq_iff_eq.mp hapsB
  cases haux : checkEnfDAGAux N k aps steps 0 .empty with
  | none => rw [haux] at h; exact Bool.noConfusion h
  | some res =>
    rcases res with ⟨n, tr⟩
    rw [haux] at h; dsimp only at h
    split at h
    · exact Bool.noConfusion h
    · cases hg : tr.get (Nat.sub n 1) with
      | none => rw [hg] at h; exact Bool.noConfusion h
      | some c =>
        rw [hg] at h
        have heq : c = packState rootAv rootEnf rootTurn := Nat.beq_eq.mp h
        have hV := checkEnfDAGAux_sound haps steps 0 .empty n tr trivial haux
        have hVc := allVals8_get hV hg
        rw [heq] at hVc
        exact enfCodeValid_elim (Nat.blt_eq.mp hav) (Nat.blt_eq.mp henf) hVc

/-! ### Bottom-Up Avoider-Win DAG Verifier (`STrie8`) -/

def checkAvChildRef (N : Nat) (aps : List Nat) (tr : STrie8) (av enf : Nat) (avTurn : Bool) (code : Nat) : Bool :=
  if Nat.beq code 0 then fastNoAliveAPAps aps av enf
  else
    let c1 := Nat.sub code 1
    match tr.get (Nat.div c1 2) with
    | none => false
    | some stored =>
        if Nat.beq (Nat.mod c1 2) 1 then
          let ra := fastRevMask N av
          let re := fastRevMask N enf
          Nat.blt ra 65536 && Nat.blt re 65536 && Nat.beq stored (packState ra re avTurn)
        else
          Nat.blt av 65536 && Nat.blt enf 65536 && Nat.beq stored (packState av enf avTurn)

private theorem checkAvChildRef_sound {N k : Nat} (hk : 2 ≤ k) {aps : List Nat} (haps : aps = allAPMasks N k)
    {tr : STrie8} (hValid : AllVals8 (AvCodeValid N k) tr)
    {av enf : Nat} {avTurn : Bool} {code : Nat}
    (h : checkAvChildRef N aps tr av enf avTurn code = true) :
    AvoiderWins N k avTurn av enf := by
  unfold checkAvChildRef at h
  split at h
  · subst haps; exact noAliveAPBool_sound hk h
  · dsimp only at h
    cases hg : tr.get (Nat.div (Nat.sub code 1) 2) with
    | none => rw [hg] at h; exact Bool.noConfusion h
    | some stored =>
      rw [hg] at h; dsimp only at h
      have hV := allVals8_get hValid hg
      split at h
      · simp only [Bool.and_eq_true] at h
        have hra : fastRevMask N av < 65536 := Nat.blt_eq.mp h.1.1
        have hre : fastRevMask N enf < 65536 := Nat.blt_eq.mp h.1.2
        have heq : stored = packState (fastRevMask N av) (fastRevMask N enf) avTurn := Nat.beq_eq.mp h.2
        rw [heq] at hV
        have hA := avCodeValid_elim hra hre hV
        rw [fastRevMask_eq, fastRevMask_eq] at hA
        exact avoider_of_rev hA
      · simp only [Bool.and_eq_true] at h
        have ha : av < 65536 := Nat.blt_eq.mp h.1.1
        have he : enf < 65536 := Nat.blt_eq.mp h.1.2
        have heq : stored = packState av enf avTurn := Nat.beq_eq.mp h.2
        rw [heq] at hV
        exact avCodeValid_elim ha he hV

inductive AvStep where
  | pair (av enf : Nat) (avTurn : Bool) (pairs : List (Nat × Nat))
  | avMove (av enf mv childCode : Nat)
  | enfBranch (av enf : Nat) (sym : Bool) (branches : List (Nat × Nat))

def AvStep.state : AvStep → (Nat × Nat × Bool)
  | .pair av enf t _ => (av, enf, t)
  | .avMove av enf _ _ => (av, enf, true)
  | .enfBranch av enf _ _ => (av, enf, false)

def checkAvStep (N : Nat) (aps : List Nat) (tr : STrie8) : AvStep → Bool
  | .pair av enf t pairs =>
      Nat.blt av 65536 && Nat.blt enf 65536 && fastCheckPairingLeaf N aps t av enf pairs
  | .avMove av enf mv childCode =>
      Nat.blt av 65536 && Nat.blt enf 65536 &&
      Nat.blt mv N &&
      Nat.beq (Nat.land (Nat.lor av enf) (Nat.shiftLeft 1 mv)) 0 &&
      checkAvChildRef N aps tr (Nat.lor av (Nat.shiftLeft 1 mv)) enf false childCode
  | .enfBranch av enf sym branches =>
      let symOk := !sym || (Nat.beq (fastRevMask N av) av && Nat.beq (fastRevMask N enf) enf)
      let lim := if sym then Nat.div (Nat.add N 1) 2 else N
      Nat.blt av 65536 && Nat.blt enf 65536 && !fastHasKAPAps aps av && symOk &&
      (List.range lim).all (fun x =>
        if Nat.beq (Nat.land (Nat.lor av enf) (Nat.shiftLeft 1 x)) 0 then
          match lookupBranch x branches with
          | none => false
          | some code => checkAvChildRef N aps tr av (Nat.lor enf (Nat.shiftLeft 1 x)) true code
        else true)

private theorem no_kap_of_avoiderWins {N k : Nat} {t : Bool} {av enf : Nat}
    (h : AvoiderWins N k t av enf) : ¬ HasKAP N k av := by
  cases h with
  | full hno _ => exact hno
  | avMove _ hno _ _ => exact hno
  | enfMove hno _ => exact hno

private theorem checkAvStep_sound {N k : Nat} (hk : 2 ≤ k) {aps : List Nat} (haps : aps = allAPMasks N k)
    {tr : STrie8} (hValid : AllVals8 (AvCodeValid N k) tr)
    {st : AvStep} (h : checkAvStep N aps tr st = true) :
    let s := st.state
    AvCodeValid N k (packState s.1 s.2.1 s.2.2) := by
  cases st with
  | pair av enf t pairs =>
    unfold checkAvStep at h
    simp only [Bool.and_eq_true] at h
    exact ⟨av, enf, t, Nat.blt_eq.mp h.1.1, Nat.blt_eq.mp h.1.2, rfl, fastCheckPairingLeaf_sound hk haps h.2⟩
  | avMove av enf mv code =>
    unfold checkAvStep at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨ha, he⟩, hmvN⟩, hemp⟩, href⟩ := h
    have ⟨hmav, hmenf⟩ := (occ_zero_iff av enf mv).mp hemp
    have hchild := checkAvChildRef_sound hk haps hValid href
    have hnoAP : ¬ HasKAP N k av := fun hAP =>
      no_kap_of_avoiderWins hchild (hasKAP_mono_set (fun i _ hi => by
        change (av ||| (1 <<< mv)).testBit i = true
        rw [testBit_or_one_shift, hi]; rfl) hAP)
    refine ⟨av, enf, true, Nat.blt_eq.mp ha, Nat.blt_eq.mp he, rfl, ?_⟩
    exact AvoiderWins.avMove mv hnoAP ⟨Nat.blt_eq.mp hmvN, hmav, hmenf⟩ hchild
  | enfBranch av enf sym branches =>
    unfold checkAvStep at h
    dsimp only at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨ha, he⟩, hnoAPb⟩, hsymOk⟩, hall⟩ := h
    have hnoAP : hasKAPBool N k av = false := by
      unfold hasKAPBool hasKAPAps
      rw [← haps]
      change (!aps.any (fun m => (av &&& m) == m)) = true at hnoAPb
      cases h0 : aps.any (fun m => (av &&& m) == m) <;> simp [h0] at hnoAPb ⊢
    refine ⟨av, enf, false, Nat.blt_eq.mp ha, Nat.blt_eq.mp he, rfl, ?_⟩
    apply AvoiderWins.enfMove (not_hasKAP_of_hasKAPBool_false hk hnoAP)
    intro x ⟨hxN, havx, henfx⟩
    have hocc : Nat.beq (Nat.land (Nat.lor av enf) (Nat.shiftLeft 1 x)) 0 = true :=
      (occ_zero_iff av enf x).mpr ⟨havx, henfx⟩
    cases sym with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hall
      have hx := hall x (List.mem_range.mpr hxN)
      rw [hocc] at hx; simp only [↓reduceIte] at hx
      cases hl : lookupBranch x branches with
      | none => rw [hl] at hx; exact Bool.noConfusion hx
      | some code => rw [hl] at hx; exact checkAvChildRef_sound hk haps hValid hx
    | true =>
      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hsymOk
      have hrav : revMask N av = av := by rw [← fastRevMask_eq]; exact Nat.beq_eq.mp hsymOk.1
      have hrenf : revMask N enf = enf := by rw [← fastRevMask_eq]; exact Nat.beq_eq.mp hsymOk.2
      simp only [↓reduceIte] at hall
      by_cases hxhalf : x < (N + 1) / 2
      · have hx := hall x (List.mem_range.mpr hxhalf)
        rw [hocc] at hx; simp only [↓reduceIte] at hx
        cases hl : lookupBranch x branches with
        | none => rw [hl] at hx; exact Bool.noConfusion hx
        | some code => rw [hl] at hx; exact checkAvChildRef_sound hk haps hValid hx
      · let y := N - 1 - x
        have hyhalf : y < (N + 1) / 2 := by omega
        have hyav : av.testBit y = false := by
          have hrv := revMask_testBit (N := N) (m := av) (j := y) (by omega)
          rw [hrav] at hrv; rw [hrv]
          have heq : N - 1 - y = x := by omega
          rw [heq]; exact havx
        have hyenf : enf.testBit y = false := by
          have hrv := revMask_testBit (N := N) (m := enf) (j := y) (by omega)
          rw [hrenf] at hrv; rw [hrv]
          have heq : N - 1 - y = x := by omega
          rw [heq]; exact henfx
        have hyocc : Nat.beq (Nat.land (Nat.lor av enf) (Nat.shiftLeft 1 y)) 0 = true :=
          (occ_zero_iff av enf y).mpr ⟨hyav, hyenf⟩
        have hy := hall y (List.mem_range.mpr hyhalf)
        rw [hyocc] at hy; simp only [↓reduceIte] at hy
        cases hl : lookupBranch y branches with
        | none => rw [hl] at hy; exact Bool.noConfusion hy
        | some code =>
          rw [hl] at hy
          have hAy := checkAvChildRef_sound hk haps hValid hy
          have hrev := avoider_rev hAy
          change AvoiderWins N k true (revMask N av) (revMask N (enf ||| (1 <<< y))) at hrev
          rw [revMask_or_bit (by omega), hrav, hrenf] at hrev
          have heq : N - 1 - y = x := by omega
          rwa [heq] at hrev

def checkAvDAGAux (N : Nat) (aps : List Nat) : List AvStep → Nat → STrie8 → Option (Nat × STrie8)
  | [], idx, tr => some (idx, tr)
  | st :: rest, idx, tr =>
      if checkAvStep N aps tr st then
        let s := st.state
        checkAvDAGAux N aps rest (Nat.add idx 1) (tr.set idx (packState s.1 s.2.1 s.2.2))
      else none

def checkAvDAG (N k : Nat) (aps : List Nat) (avFirst : Bool) (steps : List AvStep) : Bool :=
  (aps == allAPMasks N k) &&
  match checkAvDAGAux N aps steps 0 .empty with
  | none => false
  | some (n, tr) =>
      if Nat.beq n 0 then false
      else match tr.get (Nat.sub n 1) with
           | some c => Nat.beq c (packState 0 0 avFirst)
           | none => false

private theorem checkAvDAGAux_sound {N k : Nat} (hk : 2 ≤ k) {aps : List Nat} (haps : aps = allAPMasks N k) :
    ∀ (steps : List AvStep) (idx : Nat) (tr : STrie8) (n : Nat) (tr' : STrie8),
      AllVals8 (AvCodeValid N k) tr →
      checkAvDAGAux N aps steps idx tr = some (n, tr') →
      AllVals8 (AvCodeValid N k) tr'
  | [], _, _, _, _, hV, h => by
    unfold checkAvDAGAux at h; injection h with h; injection h with _ h2; subst h2; exact hV
  | st :: rest, idx, tr, n, tr', hV, h => by
    unfold checkAvDAGAux at h
    split at h
    · rename_i hst
      have hA := checkAvStep_sound hk haps hV hst
      exact checkAvDAGAux_sound hk haps rest (Nat.add idx 1)
        (tr.set idx (packState st.state.1 st.state.2.1 st.state.2.2)) n tr'
        (allVals8_setAux 7 tr idx _ hV hA) h
    · cases h

theorem checkAvDAG_sound {N k : Nat} (hk : 2 ≤ k) {aps : List Nat} {avFirst : Bool} {steps : List AvStep}
    (h : checkAvDAG N k aps avFirst steps = true) :
    AvoiderWins N k avFirst 0 0 := by
  unfold checkAvDAG at h
  rw [Bool.and_eq_true] at h
  have haps : aps = allAPMasks N k := beq_iff_eq.mp h.1
  have h := h.2
  cases haux : checkAvDAGAux N aps steps 0 .empty with
  | none => rw [haux] at h; exact Bool.noConfusion h
  | some res =>
    rcases res with ⟨n, tr⟩
    rw [haux] at h; dsimp only at h
    split at h
    · exact Bool.noConfusion h
    · cases hg : tr.get (Nat.sub n 1) with
      | none => rw [hg] at h; exact Bool.noConfusion h
      | some c =>
        rw [hg] at h
        have heq : c = packState 0 0 avFirst := Nat.beq_eq.mp h
        have hV := checkAvDAGAux_sound hk haps steps 0 .empty n tr trivial haux
        have hVc := allVals8_get hV hg
        rw [heq] at hVc
        exact avCodeValid_elim (by decide) (by decide) hVc

end AvoiderEnforcer
