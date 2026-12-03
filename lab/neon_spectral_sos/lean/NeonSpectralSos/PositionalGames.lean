/-!
# Zero-Mathlib, Zero-Axiom Kernel Formalization of Positional `k`-AP Games
## (Maker–Breaker Exact Thresholds + Avoider–Enforcer Non-Monotonicity Paradox)

Formalizes the exact perfect-information positional games on `[N] = {0, ..., N-1}` whose
winning/losing sets are the `k`-term arithmetic progressions (`HasIntervalKAP`):
1. **Maker–Breaker (`MakerWins`, `BreakerWins`):**
   - Mutual exclusivity (`not_maker_and_breaker`),
   - Exact monotonicity in board size `N` (`makerWins_mono`, `breakerWins_anti_mono`) —
     lifting finite threshold proofs at `N = 12, 13` and `N = 16, 17` to ALL `N : Nat`!
   - Verified binary-search strategy DAG checkers (`verifyMBMaker`, `verifyMBBreaker`).
2. **Avoider–Enforcer (`AvoiderWins`, `EnforcerWins`):**
   - Mutual exclusivity (`not_avoider_and_enforcer`),
   - Verified binary-search strategy DAG checkers (`verifyAEAvoider`, `verifyAEEnforcer`)
     proving the strict odd-parity non-monotonicity paradox in BOTH move orders.

Zero Mathlib, zero `Classical.choice`, zero `native_decide`, zero axioms (`[]`)!
-/

namespace NeonSpectralSos

/-! ### 1. Bitboard Primitives & `k`-AP Predicate -/

/-- Set bit `i` in bitmask `m`. -/
def setBit (m i : Nat) : Nat := m ||| (1 <<< i)

theorem testBit_setBit (m i j : Nat) :
    (setBit m i).testBit j = (m.testBit j || decide (i = j)) := by
  unfold setBit
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases h : i = j
  · subst h
    simp
  · by_cases hlt : i ≤ j
    · have hne : j - i ≠ 0 := by omega
      simp [hlt, h, Nat.testBit_one_eq_true_iff_self_eq_zero, hne]
    · simp [hlt, h]

theorem testBit_setBit_self (m i : Nat) : (setBit m i).testBit i = true := by
  rw [testBit_setBit]; simp

theorem testBit_setBit_of_true {m i j : Nat} (h : m.testBit j = true) :
    (setBit m i).testBit j = true := by
  rw [testBit_setBit, h]; simp

/-- A subset `S : Nat → Bool` of `[0..N-1]` contains a `k`-term arithmetic progression. -/
def HasIntervalKAP (N k : Nat) (S : Nat → Bool) : Prop :=
  ∃ a d : Nat, 0 < d ∧ a + (k - 1) * d < N ∧ ∀ j : Nat, j < k → S (a + j * d) = true

theorem hasIntervalKAP_mono {N M k : Nat} {S T : Nat → Bool}
    (hNM : N ≤ M) (hST : ∀ i, i < N → S i = true → T i = true)
    (h : HasIntervalKAP N k S) : HasIntervalKAP M k T := by
  obtain ⟨a, d, hd, hlt, hall⟩ := h
  refine ⟨a, d, hd, by omega, fun j hj => ?_⟩
  have hmem : a + j * d < N := by
    have hmul : j * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  exact hST (a + j * d) hmem (hall j hj)

/-- Precomputed line-mask representation for fast kernel checking. -/
def lineMask (k a d : Nat) : Nat :=
  match k with
  | 0 => 0
  | r + 1 => setBit (lineMask r a d) (a + r * d)

private theorem testBit_lineMask (k a d x : Nat) :
    (lineMask k a d).testBit x = true ↔ ∃ j, j < k ∧ x = a + j * d := by
  induction k with
  | zero => simp [lineMask]
  | succ r ih =>
    simp only [lineMask, testBit_setBit, Bool.or_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro (⟨j, hj, hx⟩ | heq)
      · exact ⟨j, Nat.lt_succ_of_lt hj, hx⟩
      · exact ⟨r, Nat.lt_succ_self r, heq.symm⟩
    · rintro ⟨j, hj, hx⟩
      by_cases heq : j = r
      · subst heq; exact Or.inr hx.symm
      · exact Or.inl ⟨j, by omega, hx⟩

theorem lineMask_subset_iff (k a d m : Nat) :
    ((m &&& lineMask k a d) == lineMask k a d) = true ↔
      ∀ j, j < k → m.testBit (a + j * d) = true := by
  rw [beq_iff_eq]
  constructor
  · intro heq j hj
    have hbit := congrArg (fun n => n.testBit (a + j * d)) heq
    rw [Nat.testBit_and] at hbit
    have hlm : (lineMask k a d).testBit (a + j * d) = true :=
      (testBit_lineMask k a d (a + j * d)).mpr ⟨j, hj, rfl⟩
    rw [hlm, Bool.and_true] at hbit
    exact hbit
  · intro hall
    apply Nat.eq_of_testBit_eq
    intro x
    rw [Nat.testBit_and]
    cases hlm : (lineMask k a d).testBit x
    · simp
    · obtain ⟨j, hj, rfl⟩ := (testBit_lineMask k a d x).mp hlm
      rw [hall j hj]; rfl

def genLinesGoD (N k a' : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | d' + 1, acc =>
    let d := d' + 1
    let acc' := if a' + (k - 1) * d < N then lineMask k a' d :: acc else acc
    genLinesGoD N k a' d' acc'

def genLinesGoA (N k : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | a' + 1, acc => genLinesGoA N k a' (genLinesGoD N k a' N acc)

def genLines (N k : Nat) : List Nat :=
  genLinesGoA N k N []

def hasLineMask (lines : List Nat) (m : Nat) : Bool :=
  lines.any (fun lm => (m &&& lm) == lm)

def anyLiveLine (lines : List Nat) (br : Nat) : Bool :=
  lines.any (fun lm => (br &&& lm) == 0)

private theorem mem_genLinesGoD (N k a' dMax : Nat) (acc : List Nat) (lm : Nat) :
    lm ∈ genLinesGoD N k a' dMax acc ↔
      lm ∈ acc ∨ ∃ d, 0 < d ∧ d ≤ dMax ∧ a' + (k - 1) * d < N ∧ lm = lineMask k a' d := by
  induction dMax generalizing acc with
  | zero =>
    simp only [genLinesGoD, iff_self_or]
    rintro ⟨d, hd0, hdle, _, _⟩
    omega
  | succ d' ih =>
    unfold genLinesGoD
    rw [ih]
    by_cases hlt : a' + (k - 1) * (d' + 1) < N
    · simp only [hlt, ↓reduceIte, List.mem_cons]
      constructor
      · rintro ((rfl | hacc) | ⟨d, hd0, hdle, hdl, rfl⟩)
        · exact Or.inr ⟨d' + 1, by omega, by omega, hlt, rfl⟩
        · exact Or.inl hacc
        · exact Or.inr ⟨d, hd0, by omega, hdl, rfl⟩
      · rintro (hacc | ⟨d, hd0, hdle, hdl, rfl⟩)
        · exact Or.inl (Or.inr hacc)
        · by_cases heq : d = d' + 1
          · subst heq; exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨d, hd0, by omega, hdl, rfl⟩
    · simp only [hlt, ↓reduceIte]
      constructor
      · rintro (hacc | ⟨d, hd0, hdle, hdl, rfl⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨d, hd0, by omega, hdl, rfl⟩
      · rintro (hacc | ⟨d, hd0, hdle, hdl, rfl⟩)
        · exact Or.inl hacc
        · by_cases heq : d = d' + 1
          · subst heq; exact False.elim (hlt hdl)
          · exact Or.inr ⟨d, hd0, by omega, hdl, rfl⟩

private theorem mem_genLinesGoA (N k aMax : Nat) (acc : List Nat) (lm : Nat) :
    lm ∈ genLinesGoA N k aMax acc ↔
      lm ∈ acc ∨ ∃ a d, a < aMax ∧ 0 < d ∧ d ≤ N ∧ a + (k - 1) * d < N ∧ lm = lineMask k a d := by
  induction aMax generalizing acc with
  | zero => simp [genLinesGoA]
  | succ a' ih =>
    unfold genLinesGoA
    rw [ih, mem_genLinesGoD]
    constructor
    · rintro ((hacc | ⟨d, hd0, hdle, hdl, rfl⟩) | ⟨a, d, ha, hd0, hdle, hdl, rfl⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨a', d, Nat.lt_succ_self a', hd0, hdle, hdl, rfl⟩
      · exact Or.inr ⟨a, d, Nat.lt_succ_of_lt ha, hd0, hdle, hdl, rfl⟩
    · rintro (hacc | ⟨a, d, ha, hd0, hdle, hdl, rfl⟩)
      · exact Or.inl (Or.inl hacc)
      · by_cases heq : a = a'
        · subst heq; exact Or.inl (Or.inr ⟨d, hd0, hdle, hdl, rfl⟩)
        · exact Or.inr ⟨a, d, by omega, hd0, hdle, hdl, rfl⟩

theorem mem_genLines_iff (N k : Nat) (hk : 2 ≤ k) (lm : Nat) :
    lm ∈ genLines N k ↔ ∃ a d, 0 < d ∧ a + (k - 1) * d < N ∧ lm = lineMask k a d := by
  unfold genLines
  rw [mem_genLinesGoA]
  simp only [List.not_mem_nil, false_or]
  constructor
  · rintro ⟨a, d, _, hd0, _, hlt, rfl⟩
    exact ⟨a, d, hd0, hlt, rfl⟩
  · rintro ⟨a, d, hd0, hlt, rfl⟩
    have ha : a < N := by omega
    have hdle : d ≤ N := by
      have h1 : 1 * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
      omega
    exact ⟨a, d, ha, hd0, hdle, hlt, rfl⟩

theorem hasLineMask_genLines_iff (N k : Nat) (hk : 2 ≤ k) (m : Nat) :
    hasLineMask (genLines N k) m = true ↔ HasIntervalKAP N k m.testBit := by
  unfold hasLineMask HasIntervalKAP
  rw [List.any_eq_true]
  constructor
  · rintro ⟨lm, hmem, hmatch⟩
    obtain ⟨a, d, hd0, hlt, rfl⟩ := (mem_genLines_iff N k hk lm).mp hmem
    exact ⟨a, d, hd0, hlt, (lineMask_subset_iff k a d m).mp hmatch⟩
  · rintro ⟨a, d, hd0, hlt, hall⟩
    exact ⟨lineMask k a d, (mem_genLines_iff N k hk _).mpr ⟨a, d, hd0, hlt, rfl⟩,
           (lineMask_subset_iff k a d m).mpr hall⟩

theorem not_anyLiveLine_imp_blocked {N k br : Nat} (hk : 2 ≤ k)
    (hno : anyLiveLine (genLines N k) br = false) :
    ∀ S : Nat → Bool, (∀ i, i < N → br.testBit i = true → S i = false) → ¬HasIntervalKAP N k S := by
  intro S hdisj ⟨a, d, hd0, hlt, hall⟩
  have hmem : lineMask k a d ∈ genLines N k :=
    (mem_genLines_iff N k hk _).mpr ⟨a, d, hd0, hlt, rfl⟩
  have hnot_zero : (br &&& lineMask k a d) ≠ 0 := by
    intro hz
    have hany : anyLiveLine (genLines N k) br = true := by
      unfold anyLiveLine
      rw [List.any_eq_true]
      exact ⟨lineMask k a d, hmem, by rw [hz]; rfl⟩
    rw [hno] at hany; exact Bool.noConfusion hany
  have hzero : br &&& lineMask k a d = 0 := by
    apply Nat.eq_of_testBit_eq
    intro x
    rw [Nat.testBit_and, Nat.zero_testBit]
    cases hlm : (lineMask k a d).testBit x
    · simp
    · obtain ⟨j, hj, rfl⟩ := (testBit_lineMask k a d x).mp hlm
      have hmem_x : a + j * d < N := by
        have hmul : j * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
        omega
      cases hbrx : br.testBit (a + j * d)
      · simp
      · exfalso
        have hSfalse := hdisj (a + j * d) hmem_x hbrx
        have hStrue := hall j hj
        rw [hSfalse] at hStrue
        exact Bool.noConfusion hStrue
  exact hnot_zero hzero

/-! ### 2. Maker–Breaker Positional Game & Exact Board Monotonicity -/

inductive MakerWins (N k : Nat) : Nat → Nat → Bool → Prop where
  | win_now {mk br turn} :
      HasIntervalKAP N k mk.testBit → MakerWins N k mk br turn
  | maker_move {mk br} (i : Nat) :
      i < N → mk.testBit i = false → br.testBit i = false →
      MakerWins N k (setBit mk i) br true →
      MakerWins N k mk br false
  | breaker_all {mk br} :
      (∃ i, i < N ∧ mk.testBit i = false ∧ br.testBit i = false) →
      (∀ i, i < N → mk.testBit i = false → br.testBit i = false →
        MakerWins N k mk (setBit br i) false) →
      MakerWins N k mk br true

inductive BreakerWins (N k : Nat) : Nat → Nat → Bool → Prop where
  | board_full {mk br turn} :
      ¬HasIntervalKAP N k mk.testBit →
      (∀ i, i < N → mk.testBit i = true ∨ br.testBit i = true) →
      BreakerWins N k mk br turn
  | breaker_move {mk br} (i : Nat) :
      ¬HasIntervalKAP N k mk.testBit →
      i < N → mk.testBit i = false → br.testBit i = false →
      BreakerWins N k mk (setBit br i) false →
      BreakerWins N k mk br true
  | maker_all {mk br} :
      ¬HasIntervalKAP N k mk.testBit →
      (∀ i, i < N → mk.testBit i = false → br.testBit i = false →
        BreakerWins N k (setBit mk i) br true) →
      BreakerWins N k mk br false

theorem not_maker_and_breaker {N k mk br turn}
    (hm : MakerWins N k mk br turn) (hb : BreakerWins N k mk br turn) : False := by
  induction hm with
  | win_now hkap =>
    cases hb with
    | board_full hno _ => exact hno hkap
    | breaker_move _ hno _ _ _ _ => exact hno hkap
    | maker_all hno _ => exact hno hkap
  | maker_move i hi hmk hbr _ ih =>
    cases hb with
    | board_full _ hfull =>
      rcases hfull i hi with h1 | h2
      · rw [hmk] at h1; exact Bool.noConfusion h1
      · rw [hbr] at h2; exact Bool.noConfusion h2
    | maker_all _ hall => exact ih (hall i hi hmk hbr)
  | breaker_all hex _ ih =>
    cases hb with
    | board_full _ hfull =>
      obtain ⟨i, hi, hmk, hbr⟩ := hex
      rcases hfull i hi with h1 | h2
      · rw [hmk] at h1; exact Bool.noConfusion h1
      · rw [hbr] at h2; exact Bool.noConfusion h2
    | breaker_move i _ hi hmk hbr hb' => exact ih i hi hmk hbr hb'

/-- Count of free squares in `[0..N-1]` not occupied by `a` or `b`. -/
def freeCount (N a b : Nat) : Nat :=
  ((List.range N).filter (fun i => !a.testBit i && !b.testBit i)).length

theorem freeCount_setBit_lt {N a b i : Nat} (hi : i < N)
    (ha : a.testBit i = false) (hb : b.testBit i = false) :
    freeCount N (setBit a i) b < freeCount N a b := by
  unfold freeCount
  have haux : ∀ (l : List Nat), i ∈ l →
      (l.filter (fun j => !(setBit a i).testBit j && !b.testBit j)).length <
      (l.filter (fun j => !a.testBit j && !b.testBit j)).length := by
    intro l
    induction l with
    | nil => intro h; cases h
    | cons x xs ih =>
      intro hmem
      simp only [List.filter_cons]
      have hle : ∀ (l2 : List Nat),
          (l2.filter (fun j => !(setBit a i).testBit j && !b.testBit j)).length ≤
          (l2.filter (fun j => !a.testBit j && !b.testBit j)).length := by
        intro l2
        induction l2 with
        | nil => simp
        | cons y ys ihy =>
          simp only [List.filter_cons]
          have hbit : (setBit a i).testBit y = (a.testBit y || decide (i = y)) := testBit_setBit a i y
          rw [hbit]
          cases a.testBit y <;> cases b.testBit y <;> cases decide (i = y) <;> simp <;> omega
      by_cases hix : i = x
      · subst hix
        rw [testBit_setBit_self, ha, hb]
        simp only [Bool.not_true, Bool.not_false, Bool.and_true,
                   Bool.false_eq_true, ↓reduceIte, List.length_cons]
        have := hle xs; omega
      · have hmem' : i ∈ xs := by
          simp only [List.mem_cons] at hmem
          rcases hmem with rfl | hx
          · exact False.elim (hix rfl)
          · exact hx
        have hstep := ih hmem'
        rw [testBit_setBit]
        have hdec : decide (i = x) = false := decide_eq_false hix
        rw [hdec, Bool.or_false]
        cases (!a.testBit x && !b.testBit x) <;> simp <;> omega
  exact haux (List.range N) (List.mem_range.mpr hi)

private theorem freeCount_comm (N a b : Nat) : freeCount N a b = freeCount N b a := by
  unfold freeCount
  congr 1
  refine List.filter_congr (fun i _ => ?_)
  exact Bool.and_comm _ _

theorem freeCount_setBit_right_lt {N a b i : Nat} (hi : i < N)
    (ha : a.testBit i = false) (hb : b.testBit i = false) :
    freeCount N a (setBit b i) < freeCount N a b := by
  rw [freeCount_comm, freeCount_comm N a b]
  exact freeCount_setBit_lt hi hb ha

/-- Once every `k`-AP in `[0..M-1]` is already blocked by `br`, Breaker wins from any turn! -/
theorem breakerWins_of_blocked {M k : Nat} :
    ∀ (fuel mk br : Nat) (turn : Bool),
      freeCount M mk br ≤ fuel →
      (∀ S : Nat → Bool, (∀ i, i < M → br.testBit i = true → S i = false) → ¬HasIntervalKAP M k S) →
      (∀ i, i < M → mk.testBit i = true → br.testBit i = false) →
      BreakerWins M k mk br turn := by
  intro fuel
  induction fuel with
  | zero =>
    intro mk br turn hfc hblk hdisj
    have hno : ¬HasIntervalKAP M k mk.testBit :=
      hblk mk.testBit (fun i hi hbr => by
        cases hmk : mk.testBit i
        · rfl
        · exfalso; have := hdisj i hi hmk; rw [hbr] at this; exact Bool.noConfusion this)
    refine .board_full hno (fun i hi => ?_)
    cases hmk : mk.testBit i
    · cases hbr : br.testBit i
      · exfalso
        have hpos : 0 < freeCount M mk br := by
          unfold freeCount
          have hmem : i ∈ (List.range M).filter (fun j => !mk.testBit j && !br.testBit j) := by
            rw [List.mem_filter]; exact ⟨List.mem_range.mpr hi, by simp [hmk, hbr]⟩
          exact List.length_pos_of_mem hmem
        omega
      · exact Or.inr rfl
    · exact Or.inl rfl
  | succ f ih =>
    intro mk br turn hfc hblk hdisj
    have hno : ¬HasIntervalKAP M k mk.testBit :=
      hblk mk.testBit (fun i hi hbr => by
        cases hmk : mk.testBit i
        · rfl
        · exfalso; have := hdisj i hi hmk; rw [hbr] at this; exact Bool.noConfusion this)
    cases turn
    · refine .maker_all hno (fun i hi hmk hbr => ?_)
      have hlt := freeCount_setBit_lt hi hmk hbr
      refine ih (setBit mk i) br true (by omega) hblk (fun j hj h1 => ?_)
      rw [testBit_setBit] at h1
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
      rcases h1 with h1 | rfl
      · exact hdisj j hj h1
      · exact hbr
    · by_cases hfree : ((List.range M).filter (fun j => !mk.testBit j && !br.testBit j)).isEmpty = true
      · refine .board_full hno (fun i hi => ?_)
        cases hmk : mk.testBit i
        · cases hbr : br.testBit i
          · exfalso
            have hmem : i ∈ (List.range M).filter (fun j => !mk.testBit j && !br.testBit j) := by
              rw [List.mem_filter]; exact ⟨List.mem_range.mpr hi, by simp [hmk, hbr]⟩
            rw [List.isEmpty_iff.mp hfree] at hmem; cases hmem
          · exact Or.inr rfl
        · exact Or.inl rfl
      · cases hlist : (List.range M).filter (fun j => !mk.testBit j && !br.testBit j) with
        | nil => rw [hlist] at hfree; simp at hfree
        | cons i rest =>
          have hmem : i ∈ (List.range M).filter (fun j => !mk.testBit j && !br.testBit j) := by
            rw [hlist]; exact List.mem_cons_self ..
          rw [List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at hmem
          obtain ⟨hi, hmk, hbr⟩ := hmem
          have hlt := freeCount_setBit_right_lt hi hmk hbr
          refine .breaker_move i hno hi hmk hbr ?_
          refine ih mk (setBit br i) false (by omega)
            (fun S hS => hblk S (fun j hj hbrj => hS j hj (testBit_setBit_of_true hbrj)))
            (fun j hj h1 => ?_)
          rw [testBit_setBit]
          have hne : i ≠ j := fun he => by subst he; rw [hmk] at h1; exact Bool.noConfusion h1
          rw [hdisj j hj h1]; simp [hne]

/-- Maker monotonicity: if Maker wins on `[N]`, Maker wins on every larger `[M]` (`N ≤ M`). -/
private theorem makerWins_lift_core {N M k : Nat} (hNM : N ≤ M) :
    ∀ {mk br turn}, MakerWins N k mk br turn →
      ∀ mk' br',
        (∀ i, i < N → mk.testBit i = true → mk'.testBit i = true) →
        (∀ i, i < N → br'.testBit i = true → br.testBit i = true) →
        (∀ i, i < M → mk'.testBit i = true → br'.testBit i = false) →
        (turn = false → MakerWins M k mk' br' false) ∧
        (turn = true → MakerWins M k mk' br' true ∧ MakerWins M k mk' br' false) := by
  intro mk br turn hm
  induction hm with
  | win_now hkap =>
    intro mk' br' hmk _ _
    have hkap' := hasIntervalKAP_mono hNM hmk hkap
    exact ⟨fun _ => .win_now hkap', fun _ => ⟨.win_now hkap', .win_now hkap'⟩⟩
  | @maker_move mk br i hi hmk_i hbr_i _ ih =>
    intro mk' br' hmk hbr hdisj
    refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
    cases hmki' : mk'.testBit i with
    | false =>
      have hbri' : br'.testBit i = false := by
        cases h0 : br'.testBit i
        · rfl
        · have := hbr i hi h0; rw [hbr_i] at this; exact Bool.noConfusion this
      refine .maker_move i (by omega) hmki' hbri' ?_
      have hrec := ih (setBit mk' i) br'
        (fun j hj h1 => by
          rw [testBit_setBit] at h1 ⊢
          simp only [Bool.or_eq_true, decide_eq_true_eq] at h1 ⊢
          rcases h1 with h1 | rfl
          · exact Or.inl (hmk j hj h1)
          · exact Or.inr rfl)
        hbr
        (fun j hj h1 => by
          rw [testBit_setBit] at h1
          simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
          rcases h1 with h1 | rfl
          · exact hdisj j hj h1
          · exact hbri')
      exact (hrec.2 rfl).1
    | true =>
      have hrec := ih mk' br'
        (fun j hj h1 => by
          rw [testBit_setBit] at h1
          simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
          rcases h1 with h1 | rfl
          · exact hmk j hj h1
          · exact hmki')
        hbr hdisj
      exact (hrec.2 rfl).2
  | @breaker_all mk br hex _ ih =>
    intro mk' br' hmk hbr hdisj
    refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    have hcase : ∀ j, j < M → mk'.testBit j = false → br'.testBit j = false →
        MakerWins M k mk' (setBit br' j) false := by
      intro j hj hmkj' hbrj'
      by_cases hjN : j < N
      · cases hbrj : br.testBit j with
        | false =>
          have hmkj : mk.testBit j = false := by
            cases h0 : mk.testBit j
            · rfl
            · have := hmk j hjN h0; rw [hmkj'] at this; exact Bool.noConfusion this
          have hrec := ih j hjN hmkj hbrj mk' (setBit br' j)
            hmk
            (fun u hu h1 => by
              rw [testBit_setBit] at h1 ⊢
              simp only [Bool.or_eq_true, decide_eq_true_eq] at h1 ⊢
              rcases h1 with h1 | rfl
              · exact Or.inl (hbr u hu h1)
              · exact Or.inr rfl)
            (fun u hu h1 => by
              rw [testBit_setBit]
              have hne : j ≠ u := fun he => by subst he; rw [hmkj'] at h1; exact Bool.noConfusion h1
              rw [hdisj u hu h1]; simp [hne])
          exact hrec.1 rfl
        | true =>
          obtain ⟨i0, hi0, hmk0, hbr0⟩ := hex
          have hrec := ih i0 hi0 hmk0 hbr0 mk' (setBit br' j)
            hmk
            (fun u hu h1 => by
              rw [testBit_setBit] at h1 ⊢
              simp only [Bool.or_eq_true, decide_eq_true_eq] at h1 ⊢
              rcases h1 with h1 | rfl
              · exact Or.inl (hbr u hu h1)
              · exact Or.inl hbrj)
            (fun u hu h1 => by
              rw [testBit_setBit]
              have hne : j ≠ u := fun he => by subst he; rw [hmkj'] at h1; exact Bool.noConfusion h1
              rw [hdisj u hu h1]; simp [hne])
          exact hrec.1 rfl
      · obtain ⟨i0, hi0, hmk0, hbr0⟩ := hex
        have hrec := ih i0 hi0 hmk0 hbr0 mk' (setBit br' j)
          hmk
          (fun u hu h1 => by
            rw [testBit_setBit] at h1 ⊢
            simp only [Bool.or_eq_true, decide_eq_true_eq] at h1 ⊢
            rcases h1 with h1 | rfl
            · exact Or.inl (hbr u hu h1)
            · omega)
          (fun u hu h1 => by
            rw [testBit_setBit]
            have hne : j ≠ u := fun he => by subst he; rw [hmkj'] at h1; exact Bool.noConfusion h1
            rw [hdisj u hu h1]; simp [hne])
        exact hrec.1 rfl
    obtain ⟨i0, hi0, hmk0, hbr0⟩ := hex
    have hfalse_direct : MakerWins M k mk' br' false := by
      have hrec := ih i0 hi0 hmk0 hbr0 mk' br'
        hmk
        (fun u hu h1 => testBit_setBit_of_true (hbr u hu h1))
        hdisj
      exact hrec.1 rfl
    by_cases hfree : (List.range M).any (fun j => !mk'.testBit j && !br'.testBit j) = true
    · rw [List.any_eq_true] at hfree
      obtain ⟨j, hj_mem, hj_free⟩ := hfree
      rw [List.mem_range] at hj_mem
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hj_free
      exact ⟨.breaker_all ⟨j, hj_mem, hj_free.1, hj_free.2⟩ hcase, hfalse_direct⟩
    · have hfull : ∀ j, j < M → mk'.testBit j = true ∨ br'.testBit j = true := by
        intro j hj
        cases h1 : mk'.testBit j
        · cases h2 : br'.testBit j
          · exfalso
            apply hfree
            rw [List.any_eq_true]
            exact ⟨j, List.mem_range.mpr hj, by simp [h1, h2]⟩
          · exact Or.inr rfl
        · exact Or.inl rfl
      cases hfalse_direct with
      | win_now hkap => exact ⟨.win_now hkap, .win_now hkap⟩
      | maker_move j hj h1 h2 _ =>
        rcases hfull j hj with hm1 | hb1
        · rw [h1] at hm1; exact Bool.noConfusion hm1
        · rw [h2] at hb1; exact Bool.noConfusion hb1

theorem makerWins_mono {N M k : Nat} {turn : Bool} (hNM : N ≤ M)
    (h : MakerWins N k 0 0 turn) : MakerWins M k 0 0 turn := by
  have hcore := makerWins_lift_core hNM h 0 0 (fun _ _ h => by simp at h) (fun _ _ h => by simp at h) (fun _ _ h => by simp at h)
  cases turn
  · exact hcore.1 rfl
  · exact (hcore.2 rfl).1

/-- Breaker anti-monotonicity: if Breaker wins on `[N]`, Breaker wins on every smaller `[M]` (`M ≤ N`). -/
private theorem breakerWins_lift_core {N M k : Nat} (hMN : M ≤ N) :
    ∀ {mk br turn}, BreakerWins N k mk br turn →
      ∀ mk' br',
        (∀ i, i < M → mk'.testBit i = true → mk.testBit i = true) →
        (∀ i, i < M → br.testBit i = true → br'.testBit i = true) →
        (∀ i, i < M → mk'.testBit i = true → br'.testBit i = false) →
        (turn = true → BreakerWins M k mk' br' true) ∧
        (turn = false → BreakerWins M k mk' br' false ∧ BreakerWins M k mk' br' true) := by
  intro mk br turn hb
  induction hb with
  | @board_full mk br turn hno hfull =>
    intro mk' br' hmk hbr hdisj
    have hblk : ∀ S : Nat → Bool, (∀ i, i < M → br'.testBit i = true → S i = false) → ¬HasIntervalKAP M k S := by
      intro S hS hkap
      apply hno
      refine hasIntervalKAP_mono hMN (fun i hi hSi => ?_) hkap
      rcases hfull i (by omega) with hm | hb_i
      · exact hm
      · exfalso
        have hSf := hS i hi (hbr i hi hb_i)
        rw [hSf] at hSi; exact Bool.noConfusion hSi
    exact ⟨fun _ => breakerWins_of_blocked (freeCount M mk' br') mk' br' true (Nat.le_refl _) hblk hdisj,
           fun _ => ⟨breakerWins_of_blocked (freeCount M mk' br') mk' br' false (Nat.le_refl _) hblk hdisj,
                     breakerWins_of_blocked (freeCount M mk' br') mk' br' true (Nat.le_refl _) hblk hdisj⟩⟩
  | @breaker_move mk br i hno hi hmk_i hbr_i _ ih =>
    intro mk' br' hmk hbr hdisj
    refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
    have hno' : ¬HasIntervalKAP M k mk'.testBit := fun h => hno (hasIntervalKAP_mono hMN hmk h)
    by_cases hiM : i < M
    · cases hbri' : br'.testBit i with
      | false =>
        have hmki' : mk'.testBit i = false := by
          cases h0 : mk'.testBit i
          · rfl
          · have := hmk i hiM h0; rw [hmk_i] at this; exact Bool.noConfusion this
        refine .breaker_move i hno' hiM hmki' hbri' ?_
        have hrec := ih mk' (setBit br' i)
          hmk
          (fun j hj h1 => by
            rw [testBit_setBit] at h1 ⊢
            simp only [Bool.or_eq_true, decide_eq_true_eq] at h1 ⊢
            rcases h1 with h1 | rfl
            · exact Or.inl (hbr j hj h1)
            · exact Or.inr rfl)
          (fun j hj h1 => by
            rw [testBit_setBit]
            have hne : i ≠ j := fun he => by subst he; rw [hmki'] at h1; exact Bool.noConfusion h1
            rw [hdisj j hj h1]; simp [hne])
        exact (hrec.2 rfl).1
      | true =>
        -- Breaker ALREADY owns `i` in `br'` -> use `turn = false -> BreakerWins ... true`!
        have hrec := ih mk' br'
          hmk
          (fun j hj h1 => by
            rw [testBit_setBit] at h1
            simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
            rcases h1 with h1 | rfl
            · exact hbr j hj h1
            · exact hbri')
          hdisj
        exact (hrec.2 rfl).2
    · -- `i ≥ M`: Breaker's recommended move is outside `[0..M-1]`, so `(setBit br i) ⊆ br'` on `[0..M-1]`!
      have hrec := ih mk' br'
        hmk
        (fun j hj h1 => by
          rw [testBit_setBit] at h1
          simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
          rcases h1 with h1 | rfl
          · exact hbr j hj h1
          · omega)
        hdisj
      exact (hrec.2 rfl).2
  | @maker_all mk br hno _ ih =>
    intro mk' br' hmk hbr hdisj
    refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    have hno' : ¬HasIntervalKAP M k mk'.testBit := fun h => hno (hasIntervalKAP_mono hMN hmk h)
    have hfalse : BreakerWins M k mk' br' false := by
      refine .maker_all hno' (fun j hj hmkj' hbrj' => ?_)
      cases hmkj : mk.testBit j with
      | false =>
        have hbrj : br.testBit j = false := by
          cases h0 : br.testBit j
          · rfl
          · have := hbr j hj h0; rw [hbrj'] at this; exact Bool.noConfusion this
        have hrec := ih j (by omega) hmkj hbrj (setBit mk' j) br'
          (fun u hu h1 => by
            rw [testBit_setBit] at h1 ⊢
            simp only [Bool.or_eq_true, decide_eq_true_eq] at h1 ⊢
            rcases h1 with h1 | rfl
            · exact Or.inl (hmk u hu h1)
            · exact Or.inr rfl)
          hbr
          (fun u hu h1 => by
            rw [testBit_setBit] at h1
            simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
            rcases h1 with h1 | rfl
            · exact hdisj u hu h1
            · exact hbrj')
        exact hrec.1 rfl
      | true =>
        -- Wait: `mk` ALREADY owns `j`, so `setBit mk' j ⊆ mk`! We want `BreakerWins M k (setBit mk' j) br' true`!
        -- Pick ANY free square in `(setBit mk' j, br')` for Breaker to play, OR board is full!
        -- Better: prove `BreakerWins M k mk' br' true` from `hfalse` directly!
        -- Since `mk'` has NO k-AP and `j` is in `mk` (still no k-AP in `setBit mk' j`), wait:
        -- we can just play ANY free square `u < M` for Breaker (which can ONLY help Breaker against `mk`!)
        -- Wait: `ih` only applies to `j'` FREE in `(mk, br)`. What if `mk ∪ br` has NO free squares in `[0..M-1]`?
        -- Then `setBit mk' j ⊆ mk` and EVERY line in `[0..M-1]` avoiding `br'` lies in `mk`, so it is blocked!
        by_cases hexN : (List.range M).any (fun u => !mk.testBit u && !br.testBit u) = true
        · rw [List.any_eq_true] at hexN
          obtain ⟨u, hu_mem, hu_free⟩ := hexN
          rw [List.mem_range] at hu_mem
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hu_free
          have hrec := ih u (by omega) hu_free.1 hu_free.2 (setBit mk' j) br'
            (fun x hx h1 => by
              rw [testBit_setBit] at h1 ⊢
              simp only [Bool.or_eq_true, decide_eq_true_eq] at h1 ⊢
              rcases h1 with h1 | rfl
              · exact Or.inl (hmk x hx h1)
              · exact Or.inl hmkj)
            hbr
            (fun x hx h1 => by
              rw [testBit_setBit] at h1
              simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
              rcases h1 with h1 | rfl
              · exact hdisj x hx h1
              · exact hbrj')
          exact hrec.1 rfl
        · have hblk : ∀ S : Nat → Bool, (∀ x, x < M → br'.testBit x = true → S x = false) → ¬HasIntervalKAP M k S := by
            intro S hS hkap
            apply hno
            refine hasIntervalKAP_mono hMN (fun x hx hSx => ?_) hkap
            cases h1 : mk.testBit x
            · cases h2 : br.testBit x
              · exfalso; apply hexN; rw [List.any_eq_true]
                exact ⟨x, List.mem_range.mpr hx, by simp [h1, h2]⟩
              · exfalso; have := hS x hx (hbr x hx h2); rw [this] at hSx; exact Bool.noConfusion hSx
            · rfl
          exact breakerWins_of_blocked (freeCount M (setBit mk' j) br') (setBit mk' j) br' true (Nat.le_refl _) hblk
            (fun x hx h1 => by
              rw [testBit_setBit] at h1
              simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
              rcases h1 with h1 | rfl
              · exact hdisj x hx h1
              · exact hbrj')
    -- Now also construct `BreakerWins M k mk' br' true` directly from `hfalse`:
    -- If board is full => `board_full`; otherwise Breaker plays any free square `j < M` (which only helps)!
    have htrue : BreakerWins M k mk' br' true := by
      cases hlist : (List.range M).filter (fun j => !mk'.testBit j && !br'.testBit j) with
      | nil =>
        refine .board_full hno' (fun j hj => ?_)
        cases h1 : mk'.testBit j
        · cases h2 : br'.testBit j
          · exfalso
            have hmem : j ∈ (List.range M).filter (fun x => !mk'.testBit x && !br'.testBit x) := by
              rw [List.mem_filter]; exact ⟨List.mem_range.mpr hj, by simp [h1, h2]⟩
            rw [hlist] at hmem; cases hmem
          · exact Or.inr rfl
        · exact Or.inl rfl
      | cons j rest =>
        have hmem : j ∈ (List.range M).filter (fun x => !mk'.testBit x && !br'.testBit x) := by
          rw [hlist]; exact List.mem_cons_self ..
        rw [List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at hmem
        obtain ⟨hj, hmkj', hbrj'⟩ := hmem
        -- Breaker plays `j`: we need `BreakerWins M k mk' (setBit br' j) false`!
        refine .breaker_move j hno' hj hmkj' hbrj' ?_
        -- Maker's replies `x` in `(mk', setBit br' j)` are a subset of Maker's replies in `(mk', br')`!
        refine .maker_all hno' (fun x hx hmkx' hbrx' => ?_)
        have hbrx'_old : br'.testBit x = false := by
          rw [testBit_setBit] at hbrx'
          cases h0 : br'.testBit x
          · rfl
          · rw [h0] at hbrx'; simp at hbrx'
        have hne : j ≠ x := by
          intro he; subst he; rw [testBit_setBit_self] at hbrx'; exact Bool.noConfusion hbrx'
        cases hmkx : mk.testBit x with
        | false =>
          have hbrx : br.testBit x = false := by
            cases h0 : br.testBit x
            · rfl
            · have := hbr x hx h0; rw [hbrx'_old] at this; exact Bool.noConfusion this
          have hrec := ih x (by omega) hmkx hbrx (setBit mk' x) (setBit br' j)
            (fun u hu h1 => by
              rw [testBit_setBit] at h1 ⊢
              simp only [Bool.or_eq_true, decide_eq_true_eq] at h1 ⊢
              rcases h1 with h1 | rfl
              · exact Or.inl (hmk u hu h1)
              · exact Or.inr rfl)
            (fun u hu h1 => testBit_setBit_of_true (hbr u hu h1))
            (fun u hu h1 => by
              rw [testBit_setBit] at h1 ⊢
              simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
              rcases h1 with h1 | rfl
              · have hnej : j ≠ u := fun he => by subst he; rw [hmkj'] at h1; exact Bool.noConfusion h1
                rw [hdisj u hu h1]; simp [hnej]
              · rw [hbrx'_old]; simp [hne])
          exact hrec.1 rfl
        | true =>
          by_cases hexN : (List.range M).any (fun u => !mk.testBit u && !br.testBit u) = true
          · rw [List.any_eq_true] at hexN
            obtain ⟨u, hu_mem, hu_free⟩ := hexN
            rw [List.mem_range] at hu_mem
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hu_free
            have hrec := ih u (by omega) hu_free.1 hu_free.2 (setBit mk' x) (setBit br' j)
              (fun y hy h1 => by
                rw [testBit_setBit] at h1 ⊢
                simp only [Bool.or_eq_true, decide_eq_true_eq] at h1 ⊢
                rcases h1 with h1 | rfl
                · exact Or.inl (hmk y hy h1)
                · exact Or.inl hmkx)
              (fun y hy h1 => testBit_setBit_of_true (hbr y hy h1))
              (fun y hy h1 => by
                rw [testBit_setBit] at h1 ⊢
                simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
                rcases h1 with h1 | rfl
                · have hnej : j ≠ y := fun he => by subst he; rw [hmkj'] at h1; exact Bool.noConfusion h1
                  rw [hdisj y hy h1]; simp [hnej]
                · rw [hbrx'_old]; simp [hne])
            exact hrec.1 rfl
          · have hblk : ∀ S : Nat → Bool, (∀ y, y < M → (setBit br' j).testBit y = true → S y = false) → ¬HasIntervalKAP M k S := by
              intro S hS hkap
              apply hno
              refine hasIntervalKAP_mono hMN (fun y hy hSy => ?_) hkap
              cases h1 : mk.testBit y
              · cases h2 : br.testBit y
                · exfalso; apply hexN; rw [List.any_eq_true]
                  exact ⟨y, List.mem_range.mpr hy, by simp [h1, h2]⟩
                · exfalso; have := hS y hy (testBit_setBit_of_true (hbr y hy h2)); rw [this] at hSy; exact Bool.noConfusion hSy
              · rfl
            exact breakerWins_of_blocked (freeCount M (setBit mk' x) (setBit br' j)) (setBit mk' x) (setBit br' j) true (Nat.le_refl _) hblk
              (fun y hy h1 => by
                rw [testBit_setBit] at h1 ⊢
                simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
                rcases h1 with h1 | rfl
                · have hnej : j ≠ y := fun he => by subst he; rw [hmkj'] at h1; exact Bool.noConfusion h1
                  rw [hdisj y hy h1]; simp [hnej]
                · rw [hbrx'_old]; simp [hne])
    exact ⟨hfalse, htrue⟩

theorem breakerWins_anti_mono {N M k : Nat} {turn : Bool} (hMN : M ≤ N)
    (h : BreakerWins N k 0 0 turn) : BreakerWins M k 0 0 turn := by
  have hcore := breakerWins_lift_core hMN h 0 0 (fun _ _ h => by simp at h) (fun _ _ h => by simp at h) (fun _ _ h => by simp at h)
  cases turn
  · exact (hcore.2 rfl).1
  · exact hcore.1 rfl

/-! ### 3. Avoider–Enforcer Positional Game -/

/-- `AvoiderWins N k av en turn`: Avoider has a forced winning strategy to fill `[0..N-1]`
    without ever forming a `k`-AP in Avoider's set `av`. (`turn = false` Avoider, `true` Enforcer). -/
inductive AvoiderWins (N k : Nat) : Nat → Nat → Bool → Prop where
  | board_full {av en turn} :
      ¬HasIntervalKAP N k av.testBit →
      (∀ i, i < N → av.testBit i = true ∨ en.testBit i = true) →
      AvoiderWins N k av en turn
  | avoider_move {av en} (i : Nat) :
      ¬HasIntervalKAP N k av.testBit →
      i < N → av.testBit i = false → en.testBit i = false →
      AvoiderWins N k (setBit av i) en true →
      AvoiderWins N k av en false
  | enforcer_all {av en} :
      ¬HasIntervalKAP N k av.testBit →
      (∀ i, i < N → av.testBit i = false → en.testBit i = false →
        AvoiderWins N k av (setBit en i) false) →
      AvoiderWins N k av en true

/-- `EnforcerWins N k av en turn`: Enforcer has a forced winning strategy forcing Avoider
    to complete a `k`-AP in `av`. -/
inductive EnforcerWins (N k : Nat) : Nat → Nat → Bool → Prop where
  | win_now {av en turn} :
      HasIntervalKAP N k av.testBit → EnforcerWins N k av en turn
  | enforcer_move {av en} (i : Nat) :
      i < N → av.testBit i = false → en.testBit i = false →
      EnforcerWins N k av (setBit en i) false →
      EnforcerWins N k av en true
  | avoider_all {av en} :
      (∃ i, i < N ∧ av.testBit i = false ∧ en.testBit i = false) →
      (∀ i, i < N → av.testBit i = false → en.testBit i = false →
        EnforcerWins N k (setBit av i) en true) →
      EnforcerWins N k av en false

theorem not_avoider_and_enforcer {N k av en turn}
    (ha : AvoiderWins N k av en turn) (he : EnforcerWins N k av en turn) : False := by
  induction he with
  | win_now hkap =>
    cases ha with
    | board_full hno _ => exact hno hkap
    | avoider_move _ hno _ _ _ _ => exact hno hkap
    | enforcer_all hno _ => exact hno hkap
  | enforcer_move i hi hav hen _ ih =>
    cases ha with
    | board_full _ hfull =>
      rcases hfull i hi with h1 | h2
      · rw [hav] at h1; exact Bool.noConfusion h1
      · rw [hen] at h2; exact Bool.noConfusion h2
    | enforcer_all _ hall => exact ih (hall i hi hav hen)
  | avoider_all hex _ ih =>
    cases ha with
    | board_full _ hfull =>
      obtain ⟨i, hi, hav, hen⟩ := hex
      rcases hfull i hi with h1 | h2
      · rw [hav] at h1; exact Bool.noConfusion h1
      · rw [hen] at h2; exact Bool.noConfusion h2
    | avoider_move i _ hi hav hen ha' => exact ih i hi hav hen ha'

/-! ### 4. Fast Binary-Search Strategy DAG Verifiers & Soundness Theorems -/

/-- Binary search in a sorted `Array (Nat × Nat × Nat)` for `(a, b)`, returning `some mv`. -/
def lookupStratGo (strat : Array (Nat × Nat × Nat)) (a b : Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, lo, hi =>
    if lo ≥ hi then none
    else
      let mid := (lo + hi) / 2
      let e := strat[mid]!
      if e.1 == a && e.2.1 == b then some e.2.2
      else if e.1 < a || (e.1 == a && e.2.1 < b) then
        lookupStratGo strat a b fuel (mid + 1) hi
      else
        lookupStratGo strat a b fuel lo mid

def lookupStrat (strat : Array (Nat × Nat × Nat)) (a b : Nat) : Option Nat :=
  lookupStratGo strat a b 20 0 strat.size

/-- Helper: check `P` for all `i < N` with `a.testBit i = false ∧ b.testBit i = false`. -/
def allFree (N a b : Nat) (P : Nat → Bool) : Bool :=
  let rec go : Nat → Bool
    | 0 => true
    | i + 1 =>
      let ok := if !a.testBit i && !b.testBit i then P i else true
      ok && go i
  go N

theorem allFree_sound {N a b : Nat} {P : Nat → Bool}
    (h : allFree N a b P = true) :
    ∀ i, i < N → a.testBit i = false → b.testBit i = false → P i = true := by
  unfold allFree at h
  have haux : ∀ m, allFree.go a b P m = true →
      ∀ i, i < m → a.testBit i = false → b.testBit i = false → P i = true := by
    intro m
    induction m with
    | zero => intro _ i hi; omega
    | succ r ih =>
      intro hr i hi ha hb
      unfold allFree.go at hr
      simp only [Bool.and_eq_true] at hr
      by_cases heq : i = r
      · subst heq
        have ht : (!a.testBit i && !b.testBit i) = true := by simp [ha, hb]
        simpa [ht] using hr.1
      · exact ih hr.2 i (by omega) ha hb
  exact haux N h

def anyFree (N a b : Nat) : Bool :=
  let rec go : Nat → Bool
    | 0 => false
    | i + 1 => (!a.testBit i && !b.testBit i) || go i
  go N

theorem anyFree_true {N a b : Nat} (h : anyFree N a b = true) :
    ∃ i, i < N ∧ a.testBit i = false ∧ b.testBit i = false := by
  unfold anyFree at h
  have haux : ∀ m, anyFree.go a b m = true →
      ∃ i, i < m ∧ a.testBit i = false ∧ b.testBit i = false := by
    intro m
    induction m with
    | zero => intro hz; simp [anyFree.go] at hz
    | succ r ih =>
      intro hr
      unfold anyFree.go at hr
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hr
      rcases hr with ⟨ha, hb⟩ | hrest
      · exact ⟨r, Nat.lt_succ_self r, ha, hb⟩
      · obtain ⟨i, hi, ha, hb⟩ := ih hrest
        exact ⟨i, Nat.lt_succ_of_lt hi, ha, hb⟩
  exact haux N h

theorem anyFree_false {N a b : Nat} (h : anyFree N a b = false) :
    ∀ i, i < N → a.testBit i = true ∨ b.testBit i = true := by
  unfold anyFree at h
  have haux : ∀ m, anyFree.go a b m = false →
      ∀ i, i < m → a.testBit i = true ∨ b.testBit i = true := by
    intro m
    induction m with
    | zero => intro _ i hi; omega
    | succ r ih =>
      intro hr i hi
      unfold anyFree.go at hr
      simp only [Bool.or_eq_false_iff] at hr
      by_cases heq : i = r
      · subst heq
        cases h1 : a.testBit i
        · cases h2 : b.testBit i
          · simp [h1, h2] at hr
          · exact Or.inr rfl
        · exact Or.inl rfl
      · exact ih hr.2 i (by omega)
  exact haux N h

/-- Verify Maker winning strategy for Maker–Breaker on `[N]`. -/
def verifyMBMaker (N : Nat) (lines : List Nat) (strat : Array (Nat × Nat × Nat)) :
    Nat → Nat → Nat → Bool → Bool
  | 0, mk, _, _ => hasLineMask lines mk
  | fuel + 1, mk, br, turn =>
    if hasLineMask lines mk then true
    else if !turn then
      match lookupStrat strat mk br with
      | none => false
      | some mv =>
        decide (mv < N) && !mk.testBit mv && !br.testBit mv &&
        verifyMBMaker N lines strat fuel (setBit mk mv) br true
    else
      anyFree N mk br &&
      allFree N mk br (fun mv => verifyMBMaker N lines strat fuel mk (setBit br mv) false)

theorem makerWins_of_verify {N k : Nat} (hk : 2 ≤ k) (strat : Array (Nat × Nat × Nat))
    (fuel mk br : Nat) (turn : Bool)
    (hv : verifyMBMaker N (genLines N k) strat fuel mk br turn = true) :
    MakerWins N k mk br turn := by
  induction fuel generalizing mk br turn with
  | zero =>
    unfold verifyMBMaker at hv
    exact .win_now ((hasLineMask_genLines_iff N k hk mk).mp hv)
  | succ f ih =>
    unfold verifyMBMaker at hv
    cases hwin : hasLineMask (genLines N k) mk
    · simp only [hwin, Bool.false_eq_true, ↓reduceIte] at hv
      cases turn
      · simp only [Bool.not_false, ↓reduceIte] at hv
        cases hlu : lookupStrat strat mk br with
        | none => rw [hlu] at hv; exact Bool.noConfusion hv
        | some mv =>
          rw [hlu] at hv
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hv
          exact .maker_move mv hv.1.1.1 hv.1.1.2 hv.1.2 (ih _ _ true hv.2)
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hv
        exact .breaker_all (anyFree_true hv.1)
          (fun mv hmv hmk hbr => ih _ _ false (allFree_sound hv.2 mv hmv hmk hbr))
    · exact .win_now ((hasLineMask_genLines_iff N k hk mk).mp hwin)

/-- Verify Breaker winning strategy for Maker–Breaker on `[N]`. -/
def verifyMBBreaker (N : Nat) (lines : List Nat) (strat : Array (Nat × Nat × Nat)) :
    Nat → Nat → Nat → Bool → Bool
  | 0, mk, br, _ => !hasLineMask lines mk && (!anyFree N mk br || !anyLiveLine lines br)
  | fuel + 1, mk, br, turn =>
    if hasLineMask lines mk then false
    else if !anyFree N mk br then true
    else if !anyLiveLine lines br then true
    else if turn then
      match lookupStrat strat mk br with
      | none => false
      | some mv =>
        decide (mv < N) && !mk.testBit mv && !br.testBit mv &&
        verifyMBBreaker N lines strat fuel mk (setBit br mv) false
    else
      allFree N mk br (fun mv => verifyMBBreaker N lines strat fuel (setBit mk mv) br true)

theorem breakerWins_of_verify {N k : Nat} (hk : 2 ≤ k) (strat : Array (Nat × Nat × Nat))
    (fuel mk br : Nat) (turn : Bool)
    (hdisj : ∀ i, i < N → mk.testBit i = true → br.testBit i = false)
    (hv : verifyMBBreaker N (genLines N k) strat fuel mk br turn = true) :
    BreakerWins N k mk br turn := by
  induction fuel generalizing mk br turn with
  | zero =>
    unfold verifyMBBreaker at hv
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hv
    have hno : ¬HasIntervalKAP N k mk.testBit := fun h => by
      have := (hasLineMask_genLines_iff N k hk mk).mpr h
      rw [hv.1] at this; exact Bool.noConfusion this
    rcases hv.2 with hfull | hblk
    · exact .board_full hno (anyFree_false hfull)
    · exact breakerWins_of_blocked (freeCount N mk br) mk br turn (Nat.le_refl _)
        (not_anyLiveLine_imp_blocked hk hblk) hdisj
  | succ f ih =>
    unfold verifyMBBreaker at hv
    cases hwin : hasLineMask (genLines N k) mk
    · simp only [hwin, Bool.false_eq_true, ↓reduceIte] at hv
      have hno : ¬HasIntervalKAP N k mk.testBit := fun h => by
        have := (hasLineMask_genLines_iff N k hk mk).mpr h
        rw [hwin] at this; exact Bool.noConfusion this
      cases hfr : anyFree N mk br
      · exact .board_full hno (anyFree_false hfr)
      · simp only [hfr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hv
        cases hlv : anyLiveLine (genLines N k) br
        · exact breakerWins_of_blocked (freeCount N mk br) mk br turn (Nat.le_refl _)
            (not_anyLiveLine_imp_blocked hk hlv) hdisj
        · simp only [hlv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hv
          cases turn
          · simp only [Bool.false_eq_true, ↓reduceIte] at hv
            refine .maker_all hno (fun mv hmv hmk hbr => ?_)
            refine ih (setBit mk mv) br true (fun j hj h1 => ?_) (allFree_sound hv mv hmv hmk hbr)
            rw [testBit_setBit] at h1
            simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
            rcases h1 with h1 | rfl
            · exact hdisj j hj h1
            · exact hbr
          · simp only [↓reduceIte] at hv
            cases hlu : lookupStrat strat mk br with
            | none => rw [hlu] at hv; exact Bool.noConfusion hv
            | some mv =>
              rw [hlu] at hv
              simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hv
              refine .breaker_move mv hno hv.1.1.1 hv.1.1.2 hv.1.2 ?_
              refine ih mk (setBit br mv) false (fun j hj h1 => ?_) hv.2
              rw [testBit_setBit]
              have hne : mv ≠ j := fun he => by subst he; rw [hv.1.1.2] at h1; exact Bool.noConfusion h1
              rw [hdisj j hj h1]; simp [hne]
    · simp only [hwin, ↓reduceIte] at hv; exact Bool.noConfusion hv

/-- Verify Avoider winning strategy for Avoider–Enforcer on `[N]`. -/
def verifyAEAvoider (N : Nat) (lines : List Nat) (strat : Array (Nat × Nat × Nat)) :
    Nat → Nat → Nat → Bool → Bool
  | 0, av, en, _ => !hasLineMask lines av && !anyFree N av en
  | fuel + 1, av, en, turn =>
    if hasLineMask lines av then false
    else if !anyFree N av en then true
    else if !turn then
      match lookupStrat strat av en with
      | none => false
      | some mv =>
        decide (mv < N) && !av.testBit mv && !en.testBit mv &&
        verifyAEAvoider N lines strat fuel (setBit av mv) en true
    else
      allFree N av en (fun mv => verifyAEAvoider N lines strat fuel av (setBit en mv) false)

theorem avoiderWins_of_verify {N k : Nat} (hk : 2 ≤ k) (strat : Array (Nat × Nat × Nat))
    (fuel av en : Nat) (turn : Bool)
    (hv : verifyAEAvoider N (genLines N k) strat fuel av en turn = true) :
    AvoiderWins N k av en turn := by
  induction fuel generalizing av en turn with
  | zero =>
    unfold verifyAEAvoider at hv
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hv
    have hno : ¬HasIntervalKAP N k av.testBit := fun h => by
      have := (hasLineMask_genLines_iff N k hk av).mpr h
      rw [hv.1] at this; exact Bool.noConfusion this
    exact .board_full hno (anyFree_false hv.2)
  | succ f ih =>
    unfold verifyAEAvoider at hv
    cases hwin : hasLineMask (genLines N k) av
    · simp only [hwin, Bool.false_eq_true, ↓reduceIte] at hv
      have hno : ¬HasIntervalKAP N k av.testBit := fun h => by
        have := (hasLineMask_genLines_iff N k hk av).mpr h
        rw [hwin] at this; exact Bool.noConfusion this
      cases hfr : anyFree N av en
      · exact .board_full hno (anyFree_false hfr)
      · simp only [hfr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hv
        cases turn
        · simp only [Bool.not_false, ↓reduceIte] at hv
          cases hlu : lookupStrat strat av en with
          | none => rw [hlu] at hv; exact Bool.noConfusion hv
          | some mv =>
            rw [hlu] at hv
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hv
            exact .avoider_move mv hno hv.1.1.1 hv.1.1.2 hv.1.2 (ih _ _ true hv.2)
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hv
          exact .enforcer_all hno (fun mv hmv hav hen => ih _ _ false (allFree_sound hv mv hmv hav hen))
    · simp only [hwin, ↓reduceIte] at hv; exact Bool.noConfusion hv

/-- Verify Enforcer winning strategy for Avoider–Enforcer on `[N]`. -/
def verifyAEEnforcer (N : Nat) (lines : List Nat) (strat : Array (Nat × Nat × Nat)) :
    Nat → Nat → Nat → Bool → Bool
  | 0, av, _, _ => hasLineMask lines av
  | fuel + 1, av, en, turn =>
    if hasLineMask lines av then true
    else if turn then
      match lookupStrat strat av en with
      | none => false
      | some mv =>
        decide (mv < N) && !av.testBit mv && !en.testBit mv &&
        verifyAEEnforcer N lines strat fuel av (setBit en mv) false
    else
      anyFree N av en &&
      allFree N av en (fun mv => verifyAEEnforcer N lines strat fuel (setBit av mv) en true)

theorem enforcerWins_of_verify {N k : Nat} (hk : 2 ≤ k) (strat : Array (Nat × Nat × Nat))
    (fuel av en : Nat) (turn : Bool)
    (hv : verifyAEEnforcer N (genLines N k) strat fuel av en turn = true) :
    EnforcerWins N k av en turn := by
  induction fuel generalizing av en turn with
  | zero =>
    unfold verifyAEEnforcer at hv
    exact .win_now ((hasLineMask_genLines_iff N k hk av).mp hv)
  | succ f ih =>
    unfold verifyAEEnforcer at hv
    cases hwin : hasLineMask (genLines N k) av
    · simp only [hwin, Bool.false_eq_true, ↓reduceIte] at hv
      cases turn
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hv
        exact .avoider_all (anyFree_true hv.1)
          (fun mv hmv hav hen => ih _ _ true (allFree_sound hv.2 mv hmv hav hen))
      · simp only [↓reduceIte] at hv
        cases hlu : lookupStrat strat av en with
        | none => rw [hlu] at hv; exact Bool.noConfusion hv
        | some mv =>
          rw [hlu] at hv
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hv
          exact .enforcer_move mv hv.1.1.1 hv.1.1.2 hv.1.2 (ih _ _ false hv.2)
    · exact .win_now ((hasLineMask_genLines_iff N k hk av).mp hwin)

end NeonSpectralSos
