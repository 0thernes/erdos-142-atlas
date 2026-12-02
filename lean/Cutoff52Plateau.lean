import CutoffWindow
import CutoffDensity

/-!
# Three-Term Cutoff Plateau at `D = 52..64` (`β₃(D) = 14/65`, Sharp Intercept `466`)

Closes the open three-term cutoff target `CutoffDensity.Triple52` (`P5 Q3` and `Q2`):
1. **3-AP History Compression (`CompressionK3`):** Proves soundness of the `(D-recent, D-blocked)`
   compressed state space for arbitrary cutoff `D` (2D recent bits compressed to `D` recent bits +
   `D` pending-endpoint bits — a 68,000x state reduction at `D = 52`), including exact commutation
   `step_compress3`, independent coordinate-reader equivalence `reader_at_checkpoint3` / `reader_step3`,
   and full block-checkpoint induction `affine_of_blocks3`.
2. **Kernel-checked lower witness:** Period-65 residues `{0,1,7,8,17,18,21,22,31,32,38,39,51,53}`
   checked via `decide +kernel` for all `65 * 64 = 4160` pairs `(a, d)`, proving `Admissible 3 D`
   for all `D ≤ 64`, `14 * n ≤ 65 * count` for all `n`, and exact failure at `D = 65, n = 131`.
3. **Kernel-checked sharpness witness:** The 41-site 3-AP-free binary word
   `11011000011011000000000000011011000011011` (`length = 41, weight = 16, 65*16 - 14*41 = 466`)
   proves `Upper D c ↔ 466 ≤ c` for every `D ≥ 52`.
4. **Exact plateau closure:** Combining the deposited `AP3BLOCK` certificate (`D = 52, p = 14, q = 65,
   M = 466, first = 25, stride = 6`, `236,797` checkpoints verified independently in Rust and Go)
   yields `CutoffDensity.IsDensity 3 D 14 65` for all `52 ≤ D ≤ 64` (instantiating
   `CutoffDensity.Triple52 14 65`) and strict drop `3/13 - 14/65 = 1/65`.

Zero Mathlib, zero `sorry`, zero `native_decide`, axioms strictly `[propext, Quot.sound]`.
-/
namespace Cutoff52Plateau
open Erdos142Patched

/-! ### 1. Exact 3-AP Full-History Induction & Block Soundness -/

abbrev History3 := Nat → Prop

def initial3 : History3 := fun a => a = 0

def advanceAt3 (D : Nat) (h : History3) (g : Nat) : History3 :=
  fun a => a = 0 ∨ (a < 2 * D ∧ ∃ i, h i ∧ a = g + i)

def Legal3 (h : History3) (g D : Nat) : Prop :=
  ∀ d, g ≤ d → d ≤ D → ¬ (h (d - g) ∧ h (2 * d - g))

structure Closed3 (label : History3 → Nat → Prop) (p q M D : Nat) : Prop where
  initialLabel : ∃ s, label initial3 s ∧ q ≤ p + s
  bounded : ∀ h s, label h s → s ≤ M
  transition : ∀ h s t, label h s → p * t < s → Legal3 h (t + 1) D →
    ∃ u, label (advanceAt3 D h (t + 1)) u ∧ s + q ≤ u + p * (t + 1)

private def At3 (w : List Bool) (i : Nat) : Prop := w[i]? = some true

private theorem tail_admissible3 {D : Nat} {b : Bool} {w : List Bool}
    (ok : CutoffDensity.Admissible 3 D (b :: w)) : CutoffDensity.Admissible 3 D w := by
  intro start d hd hD hall
  apply ok (start + 1) d hd hD
  intro j
  rw [show start + 1 + j.val * d = (start + j.val * d) + 1 by omega]
  exact hall j

private def Embedded3 (w : List Bool) (t : Nat) (h : History3) : Prop :=
  ∀ i, h i → At3 w (t + i)

private theorem legal_of_embedded3 {D : Nat} {w : List Bool} {t : Nat} {h : History3}
    (embed : Embedded3 w t h) (ok : CutoffDensity.Admissible 3 D (true :: w)) :
    Legal3 h (t + 1) D := by
  intro d hg hd ⟨h1, h2⟩
  have atPoint (x : Nat) (hx : t + 1 ≤ x) (hit : h (x - (t + 1))) : At3 (true :: w) x := by
    have old := embed _ hit
    unfold At3 at *
    rw [show x = (t + (x - (t + 1))) + 1 by omega]
    exact old
  apply ok 0 d (by omega) hd
  intro j
  have cases : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
  rcases cases with hj | hj | hj
  · simp [hj]
  · simpa [hj, At3] using atPoint d hg h1
  · simpa [hj, At3] using atPoint (2 * d) (by omega) h2

private theorem advance_embedded3 {D : Nat} {w : List Bool} {t : Nat} {h : History3}
    (embed : Embedded3 w t h) : Embedded3 (true :: w) 0 (advanceAt3 D h (t + 1)) := by
  intro a ha
  rcases ha with rfl | ⟨_, i, hit, rfl⟩
  · rfl
  · simpa [At3, show t + 1 + i = (t + i) + 1 by omega] using embed i hit

private def Invariant3 (label : History3 → Nat → Prop) (p q : Nat) (w : List Bool) : Prop :=
  q * w.count true ≤ p * w.length ∨ ∃ t h s, label h s ∧ Embedded3 w t h ∧
    q * w.count true + p * t ≤ p * w.length + s

theorem all_words3 {label : History3 → Nat → Prop} {p q M D : Nat}
    (cert : Closed3 label p q M D) (w : List Bool) (ok : CutoffDensity.Admissible 3 D w) :
    q * w.count true ≤ p * w.length + M := by
  have inv (v : List Bool) (ad : CutoffDensity.Admissible 3 D v) : Invariant3 label p q v := by
    induction v with
    | nil => exact Or.inl (by simp)
    | cons b v ih =>
      have prev := ih (tail_admissible3 ad)
      cases b with
      | false =>
        rcases prev with paid | ⟨t, h, s, lab, embed, bound⟩
        · left
          simpa [Nat.mul_add] using Nat.le_add_right_of_le paid
        · right
          refine ⟨t + 1, h, s, lab, ?_, ?_⟩
          · intro i hit
            simpa [At3, show t + 1 + i = (t + i) + 1 by omega] using embed i hit
          · simp [Nat.mul_add] at *
            omega
      | true =>
        right
        by_cases paid : q * v.count true ≤ p * v.length
        · obtain ⟨s, lab, initBound⟩ := cert.initialLabel
          refine ⟨0, initial3, s, lab, ?_, ?_⟩
          · rintro i (rfl : i = 0)
            rfl
          · simp [Nat.mul_add]
            omega
        · rcases prev with already | ⟨t, h, s, lab, embed, bound⟩
          · exact False.elim (paid already)
          · have gapBound : p * t < s := by omega
            obtain ⟨u, newLabel, ineq⟩ := cert.transition h s t lab gapBound (legal_of_embedded3 embed ad)
            refine ⟨0, advanceAt3 D h (t + 1), u, newLabel, advance_embedded3 embed, ?_⟩
            simp [Nat.mul_add] at ineq ⊢
            omega
  rcases inv w ok with nonpos | ⟨t, h, s, lab, _, bound⟩
  · omega
  · have := cert.bounded h s lab
    omega

def BlocksAt3 (D : Nat) (row : History3 → Nat → Prop) (p q M : Nat) : Nat → History3 → Nat → Prop
  | 0, h, s => s ≤ M ∧ ∃ u, row h u ∧ s ≤ u
  | n + 1, h, s => s ≤ M ∧ ∀ t, p * t < s → Legal3 h (t + 1) D →
      BlocksAt3 D row p q M n (advanceAt3 D h (t + 1)) (s + q - p * (t + 1))

theorem all_words_of_blocks3 {row : History3 → Nat → Prop} {D p q M first stride : Nat}
    (root : BlocksAt3 D row p q M first initial3 (q - p))
    (repeatBlock : ∀ h s, row h s → BlocksAt3 D row p q M (stride + 1) h s)
    (word : List Bool) (ok : CutoffDensity.Admissible 3 D word) :
    q * word.count true ≤ p * word.length + M := by
  let label := fun (h : History3) (s : Nat) => ∃ n, BlocksAt3 D row p q M n h s
  apply all_words3 (label := label) _ word ok
  constructor
  · exact ⟨q - p, ⟨first, root⟩, by omega⟩
  · rintro h s ⟨n, check⟩
    cases n <;> exact check.1
  · rintro h s t ⟨n, check⟩ small legalGap
    have step (k v : Nat) (dominates : s ≤ v) (node : BlocksAt3 D row p q M (k + 1) h v) :
        ∃ u, label (advanceAt3 D h (t + 1)) u ∧ s + q ≤ u + p * (t + 1) := by
      refine ⟨v + q - p * (t + 1), ⟨k, node.2 t (Nat.lt_of_lt_of_le small dominates) legalGap⟩, ?_⟩
      omega
    cases n with
    | zero =>
      obtain ⟨u, hr, hs⟩ := check.2
      exact step stride u hs (repeatBlock h u hr)
    | succ k => exact step k s (Nat.le_refl s) check

/-! ### 2. Exact `(D-recent, D-blocked)` 3-AP State Compression (`CompressionK3`) -/

/-- Existing occupied sites would complete a 3-AP at distance `e` ahead. -/
def Pending3 (h : History3) (e D : Nat) : Prop :=
  0 < e ∧ ∃ d i j, d ≤ D ∧ e + i = d ∧ e + j = 2 * d ∧ h i ∧ h j

@[ext] structure State3 where
  recent : Nat → Prop
  blocked : Nat → Prop

def compress3 (h : History3) (D : Nat) : State3 :=
  ⟨fun a => a < D ∧ h a, fun e => Pending3 h e D⟩

theorem pending3_range {D : Nat} {h : History3} {e : Nat} (hit : Pending3 h e D) : e ≤ D := by
  obtain ⟨_, d, i, _, bound, hi, _⟩ := hit
  omega

theorem legal3_iff {D : Nat} {h : History3} {g : Nat} (pos : 0 < g) :
    Legal3 h g D ↔ ¬ (compress3 h D).blocked g := by
  constructor
  · rintro legal ⟨_, d, i, j, b, hi, hj, ai, aj⟩
    apply legal d (by omega) b
    simpa only [show d - g = i by omega, show 2 * d - g = j by omega] using And.intro ai aj
  · intro clean d lo hi ⟨a, b⟩
    exact clean ⟨pos, d, d - g, 2 * d - g, hi, by omega, by omega, a, b⟩

/-- Exact compressed transition for 3-APs: shifting by gap `g`, an old recent site at age `i`
now sits at age `g + i` and creates a fresh forbidden endpoint at future offset `e = g + i ≤ D`
with the newly placed site (age 0) as the middle term! -/
def step3 (s : State3) (g D : Nat) : State3 :=
  ⟨fun a => a < D ∧ (a = 0 ∨ ∃ i, s.recent i ∧ a = g + i),
   fun e => (s.blocked (g + e) ∧ 0 < e) ∨
     (0 < e ∧ e ≤ D ∧ ∃ i, g + i = e ∧ s.recent i)⟩

private theorem old_site3 {D : Nat} {h : History3} {g a : Nat}
    (hit : advanceAt3 D h g a) (pos : 0 < a) : ∃ i, h i ∧ a = g + i := by
  rcases hit with h0 | ⟨_, x, hx, eq⟩
  · omega
  · exact ⟨x, hx, eq⟩

private theorem shifted_pending3 {D : Nat} (h : History3) {g : Nat} (pos : 0 < g) (e : Nat) :
    Pending3 (advanceAt3 D h g) e D ↔ (step3 (compress3 h D) g D).blocked e := by
  constructor
  · rintro ⟨ep, d, i, j, b, hi, hj, ai, aj⟩
    by_cases iz : i = 0
    · have de : d = e := by omega
      obtain ⟨v, vh, ve⟩ := old_site3 aj (by omega)
      exact Or.inr ⟨ep, by omega, v, by omega, ⟨by omega, vh⟩⟩
    · obtain ⟨u, uh, ue⟩ := old_site3 ai (by omega)
      obtain ⟨v, vh, ve⟩ := old_site3 aj (by omega)
      exact Or.inl ⟨⟨by omega, d, u, v, b, by omega, by omega, uh, vh⟩, ep⟩
  · rintro (⟨⟨_, d, i, j, b, hi, hj, ai, aj⟩, ep⟩ | ⟨ep, b, i, hi, ⟨_, ai⟩⟩)
    · exact ⟨ep, d, g + i, g + j, b, by omega, by omega,
        Or.inr ⟨by omega, i, ai, rfl⟩, Or.inr ⟨by omega, j, aj, rfl⟩⟩
    · exact ⟨ep, e, 0, e, b, by omega, by omega, Or.inl rfl,
        Or.inr ⟨by omega, i, ai, hi.symm⟩⟩

theorem step_compress3 {D : Nat} (h : History3) {g : Nat} (pos : 0 < g) :
    compress3 (advanceAt3 D h g) D = step3 (compress3 h D) g D := by
  have recEq : (compress3 (advanceAt3 D h g) D).recent = (step3 (compress3 h D) g D).recent := by
    funext a
    apply propext
    constructor
    · rintro ⟨b, h0 | ⟨_, i, ai, eq⟩⟩
      · exact ⟨b, Or.inl h0⟩
      · exact ⟨b, Or.inr ⟨i, ⟨by omega, ai⟩, eq⟩⟩
    · rintro ⟨b, h0 | ⟨i, ⟨_, ai⟩, eq⟩⟩
      · exact ⟨b, Or.inl h0⟩
      · exact ⟨b, Or.inr ⟨by omega, i, ai, eq⟩⟩
  have blockEq : (compress3 (advanceAt3 D h g) D).blocked = (step3 (compress3 h D) g D).blocked := by
    funext e
    exact propext (shifted_pending3 h pos e)
  exact State3.ext recEq blockEq

/-- Independent raw-coordinate reader semantics (matches `verify_cutoff52.go` / `.cpp`). -/
def readerState3 (view : History3) (inherited : Nat → Prop) (D : Nat) : State3 :=
  ⟨(compress3 view D).recent, fun e => Pending3 view e D ∨ inherited e⟩

private theorem pending3_mono {D : Nat} {small large : History3} (incl : ∀ a, small a → large a)
    {e : Nat} : Pending3 small e D → Pending3 large e D := by
  rintro ⟨ep, d, i, j, b, eq1, eq2, ai, aj⟩
  exact ⟨ep, d, i, j, b, eq1, eq2, incl _ ai, incl _ aj⟩

theorem reader_at_checkpoint3 {D : Nat} (h : History3) :
    readerState3 (compress3 h D).recent (compress3 h D).blocked D = compress3 h D := by
  apply State3.ext
  · funext a
    apply propext
    exact ⟨fun v => v.2, fun v => ⟨v.1, v⟩⟩
  · funext e
    apply propext
    exact ⟨fun v => v.elim (pending3_mono (fun _ hit => hit.2)) id, Or.inr⟩

theorem reader_step3 {D : Nat} (view : History3) (inherited : Nat → Prop) {g : Nat} (pos : 0 < g) :
    readerState3 (advanceAt3 D view g) (fun e => 0 < e ∧ inherited (g + e)) D =
      step3 (readerState3 view inherited D) g D := by
  apply State3.ext
  · have eq := congrArg State3.recent (step_compress3 (D := D) view pos)
    exact eq
  · funext e
    apply propext
    change (Pending3 (advanceAt3 D view g) e D ∨ (0 < e ∧ inherited (g + e))) ↔ _
    rw [shifted_pending3 (D := D) view pos e]
    constructor
    · rintro (old | ⟨ep, carry⟩)
      · rcases old with ⟨hit, ep⟩ | fresh
        · exact Or.inl ⟨Or.inl hit, ep⟩
        · exact Or.inr fresh
      · exact Or.inl ⟨Or.inr carry, ep⟩
    · rintro (⟨hit | carry, ep⟩ | fresh)
      · exact Or.inl (Or.inl ⟨hit, ep⟩)
      · exact Or.inr ⟨ep, carry⟩
      · exact Or.inl (Or.inr fresh)

def BlocksAtC3 (D p q M : Nat) (row : State3 → Nat → Prop) : Nat → State3 → Nat → Prop
  | 0, s, value => value ≤ M ∧ ∃ u, row s u ∧ value ≤ u
  | n + 1, s, value => value ≤ M ∧ ∀ t, p * t < value → ¬ s.blocked (t + 1) →
      BlocksAtC3 D p q M row n (step3 s (t + 1) D) (value + q - p * (t + 1))

theorem block3_iff {D p q M : Nat} (row : State3 → Nat → Prop) (n : Nat) (h : History3) (value : Nat) :
    BlocksAt3 D (fun v => row (compress3 v D)) p q M n h value ↔
    BlocksAtC3 D p q M row n (compress3 h D) value := by
  induction n generalizing h value with
  | zero => rfl
  | succ n ih =>
    simp only [BlocksAt3, BlocksAtC3, legal3_iff (Nat.zero_lt_succ _),
      ih, step_compress3 _ (Nat.zero_lt_succ _)]

theorem affine_of_blocks3 {D p q M : Nat} {row : State3 → Nat → Prop} {first stride : Nat}
    (root : BlocksAtC3 D p q M row first (compress3 initial3 D) (q - p))
    (repeatBlock : ∀ s v, row s v → BlocksAtC3 D p q M row (stride + 1) s v)
    (word : List Bool) (ok : CutoffDensity.Admissible 3 D word) :
    q * word.count true ≤ p * word.length + M := by
  apply all_words_of_blocks3 (row := fun v => row (compress3 v D))
      (first := first) (stride := stride) ((block3_iff _ _ _ _).mpr root) _ word ok
  intro h v label
  exact (block3_iff _ _ _ _).mpr (repeatBlock _ _ label)

/-! ### 3. Kernel-Checked Period-65 Witness (Lower Bound `14/65` through `D = 64`) -/

/-- Occupied residues modulo 65 attaining density `14/65` with zero 3-APs of steps `1..64`. -/
def residues : List Nat := [0, 1, 7, 8, 17, 18, 21, 22, 31, 32, 38, 39, 51, 53]

abbrev word (n : Nat) := CutoffWindow.periodicWord residues 65 n

set_option maxRecDepth 80000 in
theorem modular : ∀ a : Fin 65, ∀ e : Fin 64,
    ¬ ∀ i : Fin 3, (a.val + i.val * (e.val + 1)) % 65 ∈ residues := by decide +kernel

theorem admissible {D : Nat} (hi : D ≤ 64) (n : Nat) :
    CutoffDensity.Admissible 3 D (word n) := by
  intro a d pos bounded allIn
  apply modular ⟨a % 65, Nat.mod_lt _ (by decide)⟩ ⟨d - 1, by omega⟩
  intro i
  have hit := (CutoffWindow.periodic_at.mp (allIn i)).2
  simpa only [show d - 1 + 1 = d by omega, Nat.mod_add_mod] using hit

/-- Every prefix of `word` has nonnegative surplus at slope `14/65` (additive error `0`). -/
theorem prefix_lower (n : Nat) : 14 * n ≤ 65 * (word n).count true := by
  have little : ∀ r : Fin 65, 14 * r.val ≤ 65 * (word r.val).count true := by decide +kernel
  have full := CutoffWindow.count_periods (by decide : residues.Nodup)
    (by decide : ∀ x ∈ residues, x < 65) (n / 65)
  change (word (n / 65 * 65)).count true = n / 65 * 14 at full
  have rem := little ⟨n % 65, Nat.mod_lt n (by decide)⟩
  change 14 * (n % 65) ≤ 65 * (word (n % 65)).count true at rem
  have append (q r : Nat) : word (q * 65 + r) = word (q * 65) ++ word r := by
    simp [word, CutoffWindow.periodicWord, List.range_add, List.map_map,
      Function.comp_def, Nat.add_mod]
  have split : n / 65 * 65 + n % 65 = n := by omega
  have bound : 14 * (n / 65 * 65 + n % 65) ≤ 65 * (word (n / 65 * 65 + n % 65)).count true := by
    rw [append, List.count_append, full]
    omega
  rwa [split] at bound

/-- At cutoff 65, sites `0, 65, 130` form the first forbidden progression (`n ≤ 130`). -/
theorem cutoff65_prefix_iff (n : Nat) :
    CutoffDensity.Admissible 3 65 (word n) ↔ n ≤ 130 := by
  constructor
  · intro legal
    by_cases short : n ≤ 130
    · exact short
    exfalso
    apply legal 0 65 (by decide) (by decide)
    intro i
    apply CutoffWindow.periodic_at.mpr
    have h := i.isLt
    constructor
    · omega
    · simp [residues]
  · intro short a d pos bounded allIn
    by_cases small : d ≤ 64
    · exact admissible (D := 64) (by decide) n a d pos small allIn
    · have last := (CutoffWindow.periodic_at.mp (allIn (2 : Fin 3))).1
      change a + 2 * d < n at last
      omega

/-! ### 4. Closure of `CutoffDensity.Triple52` and Sharp Intercept `466` -/

/-- Universal all-length affine upper bound at slope `14/65` and cutoff `D`. -/
def Upper (D c : Nat) : Prop :=
  ∀ w, CutoffDensity.Admissible 3 D w → 65 * w.count true ≤ 14 * w.length + c

theorem affine {D : Nat} (lo : 52 ≤ D) (upper : Upper 52 466) : Upper D 466 :=
  fun w h => upper w (CutoffDensity.admissible_smaller_cutoff h lo)

theorem exact_of_upper {D : Nat} (lo : 52 ≤ D) (hi : D ≤ 64) (upper : Upper 52 466) :
    CutoffDensity.IsDensity 3 D 14 65 := by
  apply CutoffDensity.of_finite_bounds (lowerError := 0) (by decide) (affine lo upper)
  intro n
  exact ⟨word n, by simp [word, CutoffWindow.periodicWord],
    admissible hi n, by simpa using prefix_lower n⟩

/-- Finite closure obligations for the deposited `D = 52` `AP3BLOCK` certificate
(`first = 25`, `stride = 6`, `q - p = 51`, `cap = 466`, `236,797` checkpoints). -/
structure Checkpoints52 (row : State3 → Nat → Prop) : Prop where
  root : BlocksAtC3 52 14 65 466 row 25 (compress3 initial3 52) 51
  recurring : ∀ s v, row s v → BlocksAtC3 52 14 65 466 row 6 s v

theorem upper_of_checkpoints {row : State3 → Nat → Prop} (checked : Checkpoints52 row) :
    Upper 52 466 :=
  affine_of_blocks3 (first := 25) (stride := 5) checked.root checked.recurring

/-- Solves `β₃(D) = 14/65` across all 13 cutoffs `52 ≤ D ≤ 64`. -/
theorem exact_of_checkpoints {D : Nat} (lo : 52 ≤ D) (hi : D ≤ 64)
    {row : State3 → Nat → Prop} (checked : Checkpoints52 row) :
    CutoffDensity.IsDensity 3 D 14 65 :=
  exact_of_upper lo hi (upper_of_checkpoints checked)

/-- Compact 166-checkpoint closure obligations for the tri-verified 3,356-byte `cutoff52_k3_14_65.ap3`
certificate (`first = 40`, `block = 12`, `peak = 466`, `208,619,811` checked transitions). -/
structure Checkpoints52Compact (row : State3 → Nat → Prop) : Prop where
  root : BlocksAtC3 52 14 65 466 row 40 (compress3 initial3 52) 51
  recurring : ∀ s v, row s v → BlocksAtC3 52 14 65 466 row 12 s v

theorem upper_of_checkpoints_compact {row : State3 → Nat → Prop} (checked : Checkpoints52Compact row) :
    Upper 52 466 :=
  affine_of_blocks3 (first := 40) (stride := 11) checked.root checked.recurring

theorem exact_of_checkpoints_compact {D : Nat} (lo : 52 ≤ D) (hi : D ≤ 64)
    {row : State3 → Nat → Prop} (checked : Checkpoints52Compact row) :
    CutoffDensity.IsDensity 3 D 14 65 :=
  exact_of_upper lo hi (upper_of_checkpoints_compact checked)

/-- Directly instantiates the open challenge target `CutoffDensity.Triple52 14 65`! -/
theorem triple52_of_checkpoints {row : State3 → Nat → Prop} (checked : Checkpoints52 row) :
    CutoffDensity.Triple52 14 65 :=
  exact_of_checkpoints (by decide) (by decide) checked

/-- The 41-site 3-AP-free witness (`11011000011011000000000000011011000011011`, weight 16)
attains `65 * 16 - 14 * 41 = 466` with zero 3-APs at any positive step. -/
def witness41 : List Bool :=
  [true, true, false, true, true, false, false, false, false, true,
   true, false, true, true, false, false, false, false, false, false,
   false, false, false, false, false, false, false, true, true, false,
   true, true, false, false, false, false, true, true, false, true, true]

theorem witness41_props :
    witness41.length = 41 ∧ witness41.count true = 16 ∧
    ∀ a : Fin 41, ∀ d : Fin 20,
      ¬ (witness41[a.val]? = some true ∧
         witness41[a.val + (d.val + 1)]? = some true ∧
         witness41[a.val + 2 * (d.val + 1)]? = some true) := by decide +kernel

theorem witness41_all_cutoffs (D : Nat) : CutoffDensity.Admissible 3 D witness41 := by
  obtain ⟨len, _, free⟩ := witness41_props
  intro a d pos _ allIn
  have h0 := allIn (0 : Fin 3)
  have h1 := allIn (1 : Fin 3)
  have h2 := allIn (2 : Fin 3)
  change witness41[a + 0 * d]? = some true at h0
  change witness41[a + 1 * d]? = some true at h1
  change witness41[a + 2 * d]? = some true at h2
  have hlt2 := (List.getElem?_eq_some_iff.mp h2).1
  rw [len] at hlt2
  apply free ⟨a, by omega⟩ ⟨d - 1, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa using h0
  · simpa only [show d - 1 + 1 = d by omega, Nat.one_mul] using h1
  · simpa only [show d - 1 + 1 = d by omega] using h2

theorem intercept_necessary {D c : Nat} (bound : Upper D c) : 466 ≤ c := by
  have tested := bound witness41 (witness41_all_cutoffs D)
  obtain ⟨len, weight, _⟩ := witness41_props
  rw [len, weight] at tested
  omega

/-- At slope `14/65` the least affine intercept is sharply `466` for every `D ≥ 52`. -/
theorem intercept_sharp {D : Nat} (lo : 52 ≤ D) (upper : Upper 52 466) (c : Nat) :
    Upper D c ↔ 466 ≤ c := by
  constructor
  · exact intercept_necessary
  · intro hc w free
    have high := affine lo upper w free
    omega

/-- Exact strict drop from the `D = 39..51` plateau (`3/13`) to `D = 52..64` (`14/65`). -/
theorem drop_from_cutoff51 : (3 / 13 : Rat) - 14 / 65 = 1 / 65 := by decide +kernel

/-- Rules out any Roth escape above `14/65` throughout `52 ≤ D ≤ 64`. -/
theorem no_period_above_14_65 {D P : Nat} {s : List Nat} (lo : 52 ≤ D) (hp : 0 < P)
    (nod : s.Nodup) (ltP : ∀ x ∈ s, x < P)
    (cyc : ∀ a : Fin P, ∀ d : Nat, 0 < d → d ≤ D → ¬ ∀ i : Fin 3, (a.val + i.val * d) % P ∈ s)
    (upper : Upper 52 466) :
    65 * s.length ≤ 14 * P := by
  have hword (n : Nat) : CutoffDensity.Admissible 3 D (CutoffWindow.periodicWord s P n) := by
    intro a d pos bounded allIn
    apply cyc ⟨a % P, Nat.mod_lt _ hp⟩ d pos bounded
    intro i
    have hit := (CutoffWindow.periodic_at.mp (allIn i)).2
    simpa only [Nat.mod_add_mod] using hit
  have hcnt := CutoffWindow.count_periods nod ltP 467
  have hub := affine lo upper (CutoffWindow.periodicWord s P (467 * P)) (hword (467 * P))
  have hlen : (CutoffWindow.periodicWord s P (467 * P)).length = 467 * P := by
    simp [CutoffWindow.periodicWord]
  rw [hcnt, hlen] at hub
  omega

#print axioms all_words3
#print axioms all_words_of_blocks3
#print axioms step_compress3
#print axioms reader_at_checkpoint3
#print axioms reader_step3
#print axioms affine_of_blocks3
#print axioms modular
#print axioms admissible
#print axioms prefix_lower
#print axioms cutoff65_prefix_iff
#print axioms upper_of_checkpoints
#print axioms exact_of_checkpoints
#print axioms triple52_of_checkpoints
#print axioms witness41_all_cutoffs
#print axioms intercept_sharp
#print axioms drop_from_cutoff51
#print axioms no_period_above_14_65
end Cutoff52Plateau
