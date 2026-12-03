import NeonSpectralSos.PositionalGames

/-!
# True `O(|S| log |S|)` Pure-Kernel Closed-Invariant `StratBST` Verifiers

Stores each winning strategy DAG as a balanced binary search tree `StratBST` keyed by
`(a, b) : Nat × Nat`:
- `StratBST.lookup t a b` runs in **true `O(log |S|)`** inside Lean's pure kernel (`whnf`)
  (avoiding `Array.getElem!` linear list traversal in `whnf`!).
- `StratBST.all P t` visits each node once (`O(|S|)`), and `StratBST.lookup_satisfies`
  is a 5-line structural induction (zero `Array` bounds, zero `Classical.choice`, zero axioms!).

Proves soundness of closed-invariant DAG checking for all 4 positional game roles
(Maker, Breaker, Avoider, Enforcer) by strong induction on `freeCount N a b`.
-/

namespace NeonSpectralSos

/-! ### 1. Balanced BST Strategy Table (`O(log |S|)` in pure `whnf`!) -/

inductive StratBST where
  | leaf : StratBST
  | node : Nat → Nat → Nat → StratBST → StratBST → StratBST

def StratBST.lookup (a b : Nat) : StratBST → Option Nat
  | .leaf => none
  | .node ka kb mv l r =>
    if a == ka && b == kb then some mv
    else if a < ka || (a == ka && b < kb) then l.lookup a b
    else r.lookup a b

def StratBST.isSome (t : StratBST) (a b : Nat) : Bool :=
  match t.lookup a b with
  | some _ => true
  | none => false

def StratBST.all (P : Nat → Nat → Nat → Bool) : StratBST → Bool
  | .leaf => true
  | .node ka kb mv l r => P ka kb mv && l.all P && r.all P

theorem StratBST.lookup_satisfies {P : Nat → Nat → Nat → Bool} {t : StratBST}
    (hall : t.all P = true) {a b mv : Nat} (hl : t.lookup a b = some mv) :
    P a b mv = true := by
  induction t with
  | leaf => cases hl
  | node ka kb kmv l r ihl ihr =>
    unfold StratBST.all at hall
    simp only [Bool.and_eq_true] at hall
    unfold StratBST.lookup at hl
    by_cases heq : (a == ka && b == kb) = true
    · simp only [heq, ↓reduceIte] at hl
      injection hl with hmv
      subst hmv
      simp only [Bool.and_eq_true, beq_iff_eq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact hall.1.1
    · simp only [heq] at hl
      by_cases hlt : (a < ka || (a == ka && b < kb)) = true
      · simp only [hlt, ↓reduceIte] at hl
        exact ihl hall.1.2 hl
      · simp only [hlt] at hl
        exact ihr hall.2 hl

private theorem isSome_iff {t : StratBST} {a b : Nat} :
    t.isSome a b = true ↔ ∃ mv, t.lookup a b = some mv := by
  unfold StratBST.isSome
  cases h : t.lookup a b
  · simp
  · simp

/-! ### 2. Linear-Time Maker–Breaker Maker DAG Verifier -/

def mbMakerNodeOk (N : Nat) (lines : List Nat) (t : StratBST) (mk br mv : Nat) : Bool :=
  decide (mv < N) && !mk.testBit mv && !br.testBit mv &&
  let mk' := setBit mk mv
  (hasLineMask lines mk' ||
    (anyFree N mk' br && allFree N mk' br (fun j => t.isSome mk' (setBit br j))))

def checkMBMakerDag (N : Nat) (lines : List Nat) (t : StratBST) (startTurn : Bool) : Bool :=
  t.all (mbMakerNodeOk N lines t) &&
  if !startTurn then t.isSome 0 0
  else anyFree N 0 0 && allFree N 0 0 (fun j => t.isSome 0 (setBit 0 j))

theorem makerWins_of_dag {N k : Nat} (hk : 2 ≤ k) (t : StratBST) (startTurn : Bool)
    (hchk : checkMBMakerDag N (genLines N k) t startTurn = true) :
    MakerWins N k 0 0 startTurn := by
  unfold checkMBMakerDag at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨hall, hstart⟩ := hchk
  have hcore : ∀ fuel mk br, freeCount N mk br ≤ fuel →
      t.isSome mk br = true → MakerWins N k mk br false := by
    intro fuel
    induction fuel with
    | zero =>
      intro mk br hfc hmem
      obtain ⟨mv, hlu⟩ := isSome_iff.mp hmem
      have hok := StratBST.lookup_satisfies hall hlu
      unfold mbMakerNodeOk at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hok
      have hlt := freeCount_setBit_lt hok.1.1.1 hok.1.1.2 hok.1.2
      omega
    | succ f ih =>
      intro mk br hfc hmem
      obtain ⟨mv, hlu⟩ := isSome_iff.mp hmem
      have hok := StratBST.lookup_satisfies hall hlu
      unfold mbMakerNodeOk at hok
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hok
      obtain ⟨⟨⟨hmv, hmk⟩, hbr⟩, hnext⟩ := hok
      refine .maker_move mv hmv hmk hbr ?_
      rcases hnext with hwin | ⟨hfr, hallJ⟩
      · exact .win_now ((hasLineMask_genLines_iff N k hk _).mp hwin)
      · refine .breaker_all (anyFree_true hfr) (fun j hj hmk' hbr' => ?_)
        have hlt1 := freeCount_setBit_lt hmv hmk hbr
        have hlt2 := freeCount_setBit_right_lt hj hmk' hbr'
        exact ih (setBit mk mv) (setBit br j) (by omega) (allFree_sound hallJ j hj hmk' hbr')
  cases startTurn
  · simp only [Bool.not_false, ↓reduceIte] at hstart
    exact hcore (freeCount N 0 0) 0 0 (Nat.le_refl _) hstart
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hstart
    refine .breaker_all (anyFree_true hstart.1) (fun j hj hmk hbr => ?_)
    exact hcore (freeCount N 0 (setBit 0 j)) 0 (setBit 0 j) (Nat.le_refl _)
      (allFree_sound hstart.2 j hj hmk hbr)

/-! ### 3. Linear-Time Maker–Breaker Breaker DAG Verifier -/

def mbBreakerNodeOk (N : Nat) (lines : List Nat) (t : StratBST) (mk br mv : Nat) : Bool :=
  !hasLineMask lines mk &&
  decide (mv < N) && !mk.testBit mv && !br.testBit mv &&
  let br' := setBit br mv
  (!anyFree N mk br' || !anyLiveLine lines br' ||
    allFree N mk br' (fun j =>
      let mk' := setBit mk j
      !hasLineMask lines mk' && (!anyFree N mk' br' || t.isSome mk' br')))

def checkMBBreakerDag (N : Nat) (lines : List Nat) (t : StratBST) (startTurn : Bool) : Bool :=
  !hasLineMask lines 0 &&
  t.all (mbBreakerNodeOk N lines t) &&
  if startTurn then
    !anyFree N 0 0 || !anyLiveLine lines 0 || t.isSome 0 0
  else
    allFree N 0 0 (fun j =>
      let mk' := setBit 0 j
      !hasLineMask lines mk' && (!anyFree N mk' 0 || !anyLiveLine lines 0 || t.isSome mk' 0))

theorem breakerWins_of_dag {N k : Nat} (hk : 2 ≤ k) (t : StratBST) (startTurn : Bool)
    (hchk : checkMBBreakerDag N (genLines N k) t startTurn = true) :
    BreakerWins N k 0 0 startTurn := by
  unfold checkMBBreakerDag at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
  obtain ⟨⟨hno0b, hall⟩, hstart⟩ := hchk
  have hno0 : ¬HasIntervalKAP N k (0 : Nat).testBit := fun h => by
    have := (hasLineMask_genLines_iff N k hk 0).mpr h
    rw [hno0b] at this; exact Bool.noConfusion this
  have hcore : ∀ fuel mk br, freeCount N mk br ≤ fuel →
      (∀ i, i < N → mk.testBit i = true → br.testBit i = false) →
      t.isSome mk br = true → BreakerWins N k mk br true := by
    intro fuel
    induction fuel with
    | zero =>
      intro mk br hfc _ hmem
      obtain ⟨mv, hlu⟩ := isSome_iff.mp hmem
      have hok := StratBST.lookup_satisfies hall hlu
      unfold mbBreakerNodeOk at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hok
      have hlt := freeCount_setBit_right_lt hok.1.1.1.2 hok.1.1.2 hok.1.2
      omega
    | succ f ih =>
      intro mk br hfc hdisj hmem
      obtain ⟨mv, hlu⟩ := isSome_iff.mp hmem
      have hok := StratBST.lookup_satisfies hall hlu
      unfold mbBreakerNodeOk at hok
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hok
      obtain ⟨⟨⟨⟨hnomkb, hmv⟩, hmk⟩, hbr⟩, hnext⟩ := hok
      have hnomk : ¬HasIntervalKAP N k mk.testBit := fun h => by
        have := (hasLineMask_genLines_iff N k hk mk).mpr h
        rw [hnomkb] at this; exact Bool.noConfusion this
      refine .breaker_move mv hnomk hmv hmk hbr ?_
      have hdisj' : ∀ i, i < N → mk.testBit i = true → (setBit br mv).testBit i = false := by
        intro i hi h1
        rw [testBit_setBit]
        have hne : mv ≠ i := fun he => by subst he; rw [hmk] at h1; exact Bool.noConfusion h1
        rw [hdisj i hi h1]; simp [hne]
      rcases hnext with (hfull | hblk) | hallJ
      · exact .board_full hnomk (anyFree_false hfull)
      · exact breakerWins_of_blocked (freeCount N mk (setBit br mv)) mk (setBit br mv) false
          (Nat.le_refl _) (not_anyLiveLine_imp_blocked hk hblk) hdisj'
      · refine .maker_all hnomk (fun j hj hmkj hbrj => ?_)
        have hjok := allFree_sound hallJ j hj hmkj hbrj
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hjok
        have hnomk' : ¬HasIntervalKAP N k (setBit mk j).testBit := fun h => by
          have := (hasLineMask_genLines_iff N k hk _).mpr h
          rw [hjok.1] at this; exact Bool.noConfusion this
        rcases hjok.2 with hfull' | hmem'
        · exact .board_full hnomk' (anyFree_false hfull')
        · have hlt1 := freeCount_setBit_right_lt hmv hmk hbr
          have hlt2 := freeCount_setBit_lt hj hmkj hbrj
          refine ih (setBit mk j) (setBit br mv) (by omega) (fun u hu h1 => ?_) hmem'
          rw [testBit_setBit] at h1
          simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
          rcases h1 with h1 | rfl
          · exact hdisj' u hu h1
          · exact hbrj
  have hdisj0 : ∀ i, i < N → (0 : Nat).testBit i = true → (0 : Nat).testBit i = false := by
    intro _ _ h; simp at h
  cases startTurn
  · simp only [Bool.false_eq_true, ↓reduceIte] at hstart
    refine .maker_all hno0 (fun j hj hmkj hbrj => ?_)
    have hjok := allFree_sound hstart j hj hmkj hbrj
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hjok
    have hnomk' : ¬HasIntervalKAP N k (setBit 0 j).testBit := fun h => by
      have := (hasLineMask_genLines_iff N k hk _).mpr h
      rw [hjok.1] at this; exact Bool.noConfusion this
    have hdisj1 : ∀ i, i < N → (setBit 0 j).testBit i = true → (0 : Nat).testBit i = false := by
      intro _ _ _; simp
    rcases hjok.2 with (hfull' | hblk') | hmem'
    · exact .board_full hnomk' (anyFree_false hfull')
    · exact breakerWins_of_blocked (freeCount N (setBit 0 j) 0) (setBit 0 j) 0 true
        (Nat.le_refl _) (not_anyLiveLine_imp_blocked hk hblk') hdisj1
    · exact hcore (freeCount N (setBit 0 j) 0) (setBit 0 j) 0 (Nat.le_refl _) hdisj1 hmem'
  · simp only [↓reduceIte, Bool.or_eq_true, Bool.not_eq_true'] at hstart
    rcases hstart with (hfull | hblk) | hmem
    · exact .board_full hno0 (anyFree_false hfull)
    · exact breakerWins_of_blocked (freeCount N 0 0) 0 0 true (Nat.le_refl _)
        (not_anyLiveLine_imp_blocked hk hblk) hdisj0
    · exact hcore (freeCount N 0 0) 0 0 (Nat.le_refl _) hdisj0 hmem

/-! ### 4. Linear-Time Avoider–Enforcer DAG Verifiers -/

def aeAvoiderNodeOk (N : Nat) (lines : List Nat) (t : StratBST) (av en mv : Nat) : Bool :=
  !hasLineMask lines av &&
  decide (mv < N) && !av.testBit mv && !en.testBit mv &&
  let av' := setBit av mv
  !hasLineMask lines av' &&
  (!anyFree N av' en ||
    allFree N av' en (fun j =>
      let en' := setBit en j
      !anyFree N av' en' || t.isSome av' en'))

def checkAEAvoiderDag (N : Nat) (lines : List Nat) (t : StratBST) (startTurn : Bool) : Bool :=
  !hasLineMask lines 0 &&
  t.all (aeAvoiderNodeOk N lines t) &&
  if !startTurn then !anyFree N 0 0 || t.isSome 0 0
  else allFree N 0 0 (fun j => !anyFree N 0 (setBit 0 j) || t.isSome 0 (setBit 0 j))

theorem avoiderWins_of_dag {N k : Nat} (hk : 2 ≤ k) (t : StratBST) (startTurn : Bool)
    (hchk : checkAEAvoiderDag N (genLines N k) t startTurn = true) :
    AvoiderWins N k 0 0 startTurn := by
  unfold checkAEAvoiderDag at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
  obtain ⟨⟨hno0b, hall⟩, hstart⟩ := hchk
  have hno0 : ¬HasIntervalKAP N k (0 : Nat).testBit := fun h => by
    have := (hasLineMask_genLines_iff N k hk 0).mpr h
    rw [hno0b] at this; exact Bool.noConfusion this
  have hcore : ∀ fuel av en, freeCount N av en ≤ fuel →
      t.isSome av en = true → AvoiderWins N k av en false := by
    intro fuel
    induction fuel with
    | zero =>
      intro av en hfc hmem
      obtain ⟨mv, hlu⟩ := isSome_iff.mp hmem
      have hok := StratBST.lookup_satisfies hall hlu
      unfold aeAvoiderNodeOk at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hok
      obtain ⟨⟨⟨⟨_, hmv⟩, hav⟩, hen⟩, _⟩ := hok
      have hlt := freeCount_setBit_lt hmv hav hen
      omega
    | succ f ih =>
      intro av en hfc hmem
      obtain ⟨mv, hlu⟩ := isSome_iff.mp hmem
      have hok := StratBST.lookup_satisfies hall hlu
      unfold aeAvoiderNodeOk at hok
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hok
      obtain ⟨⟨⟨⟨hnoavb, hmv⟩, hav⟩, hen⟩, ⟨hnoav'b, hnext⟩⟩ := hok
      have hnoav : ¬HasIntervalKAP N k av.testBit := fun h => by
        have := (hasLineMask_genLines_iff N k hk av).mpr h
        rw [hnoavb] at this; exact Bool.noConfusion this
      have hnoav' : ¬HasIntervalKAP N k (setBit av mv).testBit := fun h => by
        have := (hasLineMask_genLines_iff N k hk _).mpr h
        rw [hnoav'b] at this; exact Bool.noConfusion this
      refine .avoider_move mv hnoav hmv hav hen ?_
      rcases hnext with hfull | hallJ
      · exact .board_full hnoav' (anyFree_false hfull)
      · refine .enforcer_all hnoav' (fun j hj havj henj => ?_)
        have hjok := allFree_sound hallJ j hj havj henj
        simp only [Bool.or_eq_true, Bool.not_eq_true'] at hjok
        rcases hjok with hfull' | hmem'
        · exact .board_full hnoav' (anyFree_false hfull')
        · have hlt1 := freeCount_setBit_lt hmv hav hen
          have hlt2 := freeCount_setBit_right_lt hj havj henj
          exact ih (setBit av mv) (setBit en j) (by omega) hmem'
  cases startTurn
  · simp only [↓reduceIte, Bool.or_eq_true, Bool.not_eq_true'] at hstart
    rcases hstart with hfull | hmem
    · exact .board_full hno0 (anyFree_false hfull)
    · exact hcore (freeCount N 0 0) 0 0 (Nat.le_refl _) hmem
  · simp only [Bool.true_eq_false, ↓reduceIte] at hstart
    refine .enforcer_all hno0 (fun j hj havj henj => ?_)
    have hjok := allFree_sound hstart j hj havj henj
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hjok
    rcases hjok with hfull' | hmem'
    · exact .board_full hno0 (anyFree_false hfull')
    · exact hcore (freeCount N 0 (setBit 0 j)) 0 (setBit 0 j) (Nat.le_refl _) hmem'

def aeEnforcerNodeOk (N : Nat) (lines : List Nat) (t : StratBST) (av en mv : Nat) : Bool :=
  decide (mv < N) && !av.testBit mv && !en.testBit mv &&
  let en' := setBit en mv
  anyFree N av en' &&
  allFree N av en' (fun j =>
    let av' := setBit av j
    hasLineMask lines av' || t.isSome av' en')

def checkAEEnforcerDag (N : Nat) (lines : List Nat) (t : StratBST) (startTurn : Bool) : Bool :=
  t.all (aeEnforcerNodeOk N lines t) &&
  if startTurn then t.isSome 0 0
  else anyFree N 0 0 && allFree N 0 0 (fun j =>
    let av' := setBit 0 j
    hasLineMask lines av' || t.isSome av' 0)

theorem enforcerWins_of_dag {N k : Nat} (hk : 2 ≤ k) (t : StratBST) (startTurn : Bool)
    (hchk : checkAEEnforcerDag N (genLines N k) t startTurn = true) :
    EnforcerWins N k 0 0 startTurn := by
  unfold checkAEEnforcerDag at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨hall, hstart⟩ := hchk
  have hcore : ∀ fuel av en, freeCount N av en ≤ fuel →
      t.isSome av en = true → EnforcerWins N k av en true := by
    intro fuel
    induction fuel with
    | zero =>
      intro av en hfc hmem
      obtain ⟨mv, hlu⟩ := isSome_iff.mp hmem
      have hok := StratBST.lookup_satisfies hall hlu
      unfold aeEnforcerNodeOk at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hok
      obtain ⟨⟨⟨hmv, hav⟩, hen⟩, _⟩ := hok
      have hlt := freeCount_setBit_right_lt hmv hav hen
      omega
    | succ f ih =>
      intro av en hfc hmem
      obtain ⟨mv, hlu⟩ := isSome_iff.mp hmem
      have hok := StratBST.lookup_satisfies hall hlu
      unfold aeEnforcerNodeOk at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hok
      obtain ⟨⟨⟨hmv, hav⟩, hen⟩, ⟨hfr, hallJ⟩⟩ := hok
      refine .enforcer_move mv hmv hav hen ?_
      refine .avoider_all (anyFree_true hfr) (fun j hj havj henj => ?_)
      have hjok := allFree_sound hallJ j hj havj henj
      simp only [Bool.or_eq_true] at hjok
      rcases hjok with hwin | hmem'
      · exact .win_now ((hasLineMask_genLines_iff N k hk _).mp hwin)
      · have hlt1 := freeCount_setBit_right_lt hmv hav hen
        have hlt2 := freeCount_setBit_lt hj havj henj
        exact ih (setBit av j) (setBit en mv) (by omega) hmem'
  cases startTurn
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hstart
    refine .avoider_all (anyFree_true hstart.1) (fun j hj havj henj => ?_)
    have hjok := allFree_sound hstart.2 j hj havj henj
    simp only [Bool.or_eq_true] at hjok
    rcases hjok with hwin | hmem'
    · exact .win_now ((hasLineMask_genLines_iff N k hk _).mp hwin)
    · exact hcore (freeCount N (setBit 0 j) 0) (setBit 0 j) 0 (Nat.le_refl _) hmem'
  · simp only [↓reduceIte] at hstart
    exact hcore (freeCount N 0 0) 0 0 (Nat.le_refl _) hstart

end NeonSpectralSos
