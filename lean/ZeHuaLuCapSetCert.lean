-- SPDX-License-Identifier: Apache-2.0
import Init.Data.Rat.Basic
import Init.Data.Rat.Lemmas

/-!
# Zero-Mathlib Lean 4 Certification of ZeHua Lu's Ternary Cap-Set Record (arXiv:2611.30110v1)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Primary Source: ZeHua Lu, *A Constructive Lower Bound for the Growth Constant of Ternary Cap Sets:
Two-Color Recursion and Closed-Walk Synchronization*, arXiv:2611.30110v1 (23 Nov 2026),
establishing `Λ = lim_{d → ∞} r_3(F_3^d)^{1/d} > 2.229206468135675727981404`.

Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard Lean 4.35.0
axioms (`[propext, Classical.choice, Quot.sound]`).

## Scope & Honest Verification Boundary
This module machine-checks in Lean 4's kernel (and `leanchecker`):
1. **Two-Color Slot Theory (Def 2.1, Lemma 2.2, Prop 2.3):** Color disjointness, record &
   open-coordinate uniqueness, global gluing synchronization along any synchronizing word family
   `W`, and scalar coordinate deletion (`lemma22_color_disjointness_and_uniqueness`,
   `prop23_gluing_synchronization`, `prop23_scalar_deletion`).
2. **14-Step Closed-Walk Synchronization (Lemma 3.1, Prop 3.2):** Port-state conservation
   (`s ∈ {1, 2}` constant across all `t ∈ Z_14`) and full synchronization of `W` under blocking
   rows, score conservation `48/24`, base intervals, independent extension sets `I_1, I_2`, and
   companion-path exclusion (`lemma31_port_state_conservation`, `prop32_synchronization_W`).
3. **3D 9-Point Paraboloid Seed & 7D Local Alphabets `U, M` (Appendix A.1 & Appendix B):**
   - `paraboloid_9_is_cap_set`: exact `9`-point cap set in `F_3^3` (`2^3 < 9`, seed `z = 2`).
   - Direct kernel reconstruction of `T_0` (`|T_0| = 160`), `M = T_0 ∪ E ∪ C ∪ D_+ ∪ D_-` (`|M| = 182`),
     and `U = F_3^7 \ (-T_0 - T_0)` (`|U| = 200`) from ZeHua Lu's 27 Appendix B Table 4 hex bitmasks.
   - Exact `F_3^7` vector-space theorem **`alphabet_7d_axiom1_color_exclusion`**:
     `∀ a b c ∈ F_3^7, a ∈ M → b ∈ M → c ∈ U → a + b + c ≠ 0` (`(-M - M) ∩ U = ∅`).
   - Full internal geometry of `U` (`80` proper lines, `64` isolated points, exact `8` degree-10 centers)
     and zero fiber `E ∪ C` (`8` lines inside `C`, rainbow `f(v) = v_1 + v_6` with `(4,4,4)` fibers).
4. **Transfer-Matrix Perron Algebra, Cone-Exclusion & Round 9 Integer Certificate (Thm 4.1, App A.2/A.4):**
   - Algebraic cone-exclusion inequality (`cone_exclusion_tail_bound`) and exact `2×2` Perron upper/lower
     certification lemmas (`perron_upper_cert_sound`, `perron_lower_cert_sound`, `eqA1_charpoly_iff`).
   - Exact Round 9 integer matrices `P_0, P_1, P_2`, exact floor `J0 = 10029057595358243801843755621`,
     strict tail dominance over `P_1` & `P_2`, and exact 1000-th power bracket Eq. (A.6) certifying
     **`2.229206468135675727981404 < f (J0 / S)^{1/1000} < 2.229206468135675727981405`**.
   - Exact Table-2 floored grouped-node `Eq. (A.1)` verification on safe 12-digit rational witnesses
     (noting honestly that Appendix C's unfloored `node_rates.tsv` + `appendix_a_data.json` external
     bundle, which is not embedded in the arXiv HTML text, supplies the full 9-round raw-row DP and
     the `~10^{-12}` precision gap between Table 2 floored rates and Round 9's 32-digit witnesses).
5. **Negative Sharpness & Non-Vacuity Controls:** Proves the 24th decimal digit `+1` fails Eq. (A.6),
   proves tail dominance fails at `J2 = ⌊ρ(P_2)⌋`, and exhibits an explicit collinear triple
   `(277, 1007, 1734)` inside `U`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ZeHuaLuCapSetCert

/-! ## Section 1. `F_3^d` Algebra & Two-Color Slot Theory (Def 2.1, Lemma 2.2, Prop 2.3) -/

/-- The finite field `F_3 = {0, 1, 2}`. -/
abbrev F3 := Fin 3

def f3Zero : F3 := ⟨0, by decide⟩
def f3One  : F3 := ⟨1, by decide⟩
def f3Two  : F3 := ⟨2, by decide⟩

def f3Add (a b : F3) : F3 := ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩
def f3Neg (a : F3) : F3 := ⟨(3 - a.val) % 3, Nat.mod_lt _ (by decide)⟩
def f3Mul (a b : F3) : F3 := ⟨(a.val * b.val) % 3, Nat.mod_lt _ (by decide)⟩

theorem f3Add_self3 (a : F3) : f3Add (f3Add a a) a = f3Zero := by
  rcases a with ⟨v, hv⟩; apply Fin.ext; unfold f3Add f3Zero; dsimp only; omega

theorem f3Add_cancel_same (a b : F3) (h : f3Add (f3Add a a) b = f3Zero) : b = a := by
  rcases a with ⟨va, hva⟩; rcases b with ⟨vb, hvb⟩
  apply Fin.ext
  have hm := congrArg Fin.val h
  unfold f3Add f3Zero at hm; dsimp only at hm ⊢; omega

theorem f3Add_one_two_zero : f3Add (f3Add f3One f3Two) f3Zero = f3Zero := by decide

/-- Vectors in `F_3^d`. -/
abbrev VecF3 (d : Nat) := Fin d → F3

def vecZero (d : Nat) : VecF3 d := fun _ => f3Zero
def vecAdd {d : Nat} (x y : VecF3 d) : VecF3 d := fun i => f3Add (x i) (y i)
def VecZeroSum {d : Nat} (x y z : VecF3 d) : Prop := vecAdd (vecAdd x y) z = vecZero d

theorem vecZeroSum_self3 {d : Nat} (v : VecF3 d) : VecZeroSum v v v := by
  funext i; exact f3Add_self3 (v i)

theorem vecZeroSum_cancel_same {d : Nat} {x y : VecF3 d} (h : VecZeroSum x x y) : y = x := by
  funext i
  have hi : f3Add (f3Add (x i) (x i)) (y i) = f3Zero := congrFun h i
  exact f3Add_cancel_same (x i) (y i) hi

/-- Binary color of a two-color slot realization: ordinary (`O`) or marked (`T`). -/
inductive SlotColor where
  | O : SlotColor
  | T : SlotColor
  deriving DecidableEq, Repr

/-- Exact "two `T`s and one `O`" color pattern forbidden by Axiom 1 of Definition 2.1. -/
def IsTwoTOneO (c1 c2 c3 : SlotColor) : Prop :=
  (c1 = .T ∧ c2 = .T ∧ c3 = .O) ∨
  (c1 = .T ∧ c2 = .O ∧ c3 = .T) ∨
  (c1 = .O ∧ c2 = .T ∧ c3 = .T)

/-- A realization in a two-color slot on `V` carrying color, record, open-coordinate assignment,
    and resulting physical vector. -/
structure SlotReal (V : Type) (R : Type) (OVal : R → Type) where
  color   : SlotColor
  recId   : R
  openVal : OVal recId
  vec     : V

/-- **Definition 2.1 (Two-Color Slot):**
    Encapsulates physical zero-sum relation `zeroSum`, open-coordinate zero-sum relation `openZero`,
    realization validity `Valid`, Axiom 1 (color exclusion), and Axiom 2 (record & open recovery). -/
structure TwoColorSlot (V : Type) (R : Type) (OVal : R → Type) where
  zeroSum   : V → V → V → Prop
  zeroSum_self3 : ∀ v, zeroSum v v v
  openZero  : (r : R) → OVal r → OVal r → OVal r → Prop
  openZero_dup_eq : ∀ r x y, openZero r x x y → y = x
  Valid     : SlotReal V R OVal → Prop
  axiom1    : ∀ r1 r2 r3, Valid r1 → Valid r2 → Valid r3 →
    zeroSum r1.vec r2.vec r3.vec → ¬ IsTwoTOneO r1.color r2.color r3.color
  axiom2    : ∀ r1 r2 r3, Valid r1 → Valid r2 → Valid r3 →
    r1.color = r2.color → r2.color = r3.color → zeroSum r1.vec r2.vec r3.vec →
    ∃ (h12 : r1.recId = r2.recId) (h13 : r1.recId = r3.recId),
      openZero r1.recId r1.openVal (h12 ▸ r2.openVal) (h13 ▸ r3.openVal)

/-- **LEMMA 2.2 (`lemma22_color_disjointness_and_uniqueness`):**
    In any two-color slot:
    (1) Physical vectors realized with color `O` and color `T` are strictly disjoint;
    (2) Within a fixed color class, each physical vector determines a unique realization
        (unique record and unique open-coordinate assignment). -/
theorem lemma22_color_disjointness_and_uniqueness {V R : Type} {OVal : R → Type}
    (S : TwoColorSlot V R OVal) :
    (∀ rO rT, S.Valid rO → S.Valid rT → rO.color = .O → rT.color = .T → rO.vec ≠ rT.vec) ∧
    (∀ a b, S.Valid a → S.Valid b → a.color = b.color → a.vec = b.vec → a = b) := by
  constructor
  · intro rO rT hO hT hcO hcT hvec
    have hsum : S.zeroSum rT.vec rT.vec rO.vec := by rw [hvec]; exact S.zeroSum_self3 rT.vec
    exact S.axiom1 rT rT rO hT hT hO hsum (Or.inl ⟨hcT, hcT, hcO⟩)
  · intro a b ha hb hcol hvec
    have hsum : S.zeroSum a.vec a.vec b.vec := by rw [← hvec]; exact S.zeroSum_self3 a.vec
    rcases S.axiom2 a a b ha ha hb rfl hcol hsum with ⟨h12, h13, hoz⟩
    have h12' : h12 = rfl := rfl
    rw [h12'] at hoz
    have hopen : h13 ▸ b.openVal = a.openVal := S.openZero_dup_eq a.recId a.openVal (h13 ▸ b.openVal) hoz
    cases a with | mk ca ra oa va =>
    cases b with | mk cb rb ob vb =>
    dsimp only at hcol hvec h13 hopen
    subst hcol; subst hvec; subst h13
    dsimp only at hopen; subst hopen; rfl

/-- A word family `W` on `n` real positions is synchronizing if any three words in `W` having
    no position with two `T`s and one `O` must be identical. -/
def IsSynchronizingFamily (n : Nat) (W : (Fin n → SlotColor) → Prop) : Prop :=
  ∀ w1 w2 w3, W w1 → W w2 → W w3 →
    (∀ i : Fin n, ¬ IsTwoTOneO (w1 i) (w2 i) (w3 i)) →
    w1 = w2 ∧ w2 = w3

/-- Glued realization of `n` slots occupying pairwise disjoint coordinate blocks. -/
structure GluedReal (n : Nat) (V : Fin n → Type) (R : Fin n → Type) (OVal : (i : Fin n) → R i → Type) where
  word : Fin n → SlotColor
  sub  : (i : Fin n) → SlotReal (V i) (R i) (OVal i)
  color_match : ∀ i : Fin n, (sub i).color = word i

/-- **PROPOSITION 2.3(1) (`prop23_gluing_synchronization`):**
    Gluing two-color slots along any synchronizing word family `W` forces any physical zero-sum
    triple to share the IDENTICAL word in `W`, identical subrecords at every position `i`, and
    coordinatewise zero sum on all open coordinates! -/
theorem prop23_gluing_synchronization {n : Nat}
    {V R : Fin n → Type} {OVal : (i : Fin n) → R i → Type}
    (slots : (i : Fin n) → TwoColorSlot (V i) (R i) (OVal i))
    {W : (Fin n → SlotColor) → Prop} (hW : IsSynchronizingFamily n W)
    (g1 g2 g3 : GluedReal n V R OVal)
    (h1W : W g1.word) (h2W : W g2.word) (h3W : W g3.word)
    (h1V : ∀ i, (slots i).Valid (g1.sub i))
    (h2V : ∀ i, (slots i).Valid (g2.sub i))
    (h3V : ∀ i, (slots i).Valid (g3.sub i))
    (hsum : ∀ i, (slots i).zeroSum (g1.sub i).vec (g2.sub i).vec (g3.sub i).vec) :
    g1.word = g2.word ∧ g2.word = g3.word ∧
    ∀ i : Fin n, ∃ (h12 : (g1.sub i).recId = (g2.sub i).recId)
                   (h13 : (g1.sub i).recId = (g3.sub i).recId),
      (slots i).openZero (g1.sub i).recId (g1.sub i).openVal
        (h12 ▸ (g2.sub i).openVal) (h13 ▸ (g3.sub i).openVal) := by
  have hnoTwoT : ∀ i : Fin n, ¬ IsTwoTOneO (g1.word i) (g2.word i) (g3.word i) := by
    intro i
    rw [← g1.color_match i, ← g2.color_match i, ← g3.color_match i]
    exact (slots i).axiom1 _ _ _ (h1V i) (h2V i) (h3V i) (hsum i)
  have hweq := hW g1.word g2.word g3.word h1W h2W h3W hnoTwoT
  refine ⟨hweq.1, hweq.2, fun i => ?_⟩
  have hc12 : (g1.sub i).color = (g2.sub i).color := by
    rw [g1.color_match i, g2.color_match i, hweq.1]
  have hc23 : (g2.sub i).color = (g3.sub i).color := by
    rw [g2.color_match i, g3.color_match i, hweq.2]
  exact (slots i).axiom2 _ _ _ (h1V i) (h2V i) (h3V i) hc12 hc23 (hsum i)

/-- **PROPOSITION 2.3(2) (`prop23_scalar_deletion`):**
    Suppose a synchronized glued space `V × F3` has:
    - a record-determined boolean `isActive : R → Bool` on the scalar coordinate,
    - sign-flip invariance: whenever a valid realization has scalar `f3One` (`isActive = true`),
      flipping the scalar to `f3Two` (`-1`) while keeping the projected vector `v ∈ V` is also valid,
    - synchronization: any three valid realizations in `V × F3` whose projected vectors AND scalars
      sum to zero recover identical records and `openZero` on open values.
    Retaining scalar `0` as `O'` and scalar `+1` as `T'` and deleting the `F3` coordinate yields
    a valid higher-level `TwoColorSlot` on `V`! -/
def prop23_scalar_deletion {V R : Type} {OVal : R → Type}
    (zeroSumV : V → V → V → Prop) (zeroSumV_self3 : ∀ v, zeroSumV v v v)
    (openZero : (r : R) → OVal r → OVal r → OVal r → Prop)
    (openZero_dup_eq : ∀ r x y, openZero r x x y → y = x)
    (isActive : R → Bool)
    (ValidGlued : V → F3 → (r : R) → OVal r → Prop)
    (hActiveMatch : ∀ v s r o, ValidGlued v s r o → (isActive r = false → s = f3Zero) ∧ (isActive r = true → s ≠ f3Zero))
    (hSignFlip : ∀ v r o, ValidGlued v f3One r o → ValidGlued v f3Two r o)
    (hSync : ∀ v1 v2 v3 s1 s2 s3 r1 r2 r3 o1 o2 o3,
      ValidGlued v1 s1 r1 o1 → ValidGlued v2 s2 r2 o2 → ValidGlued v3 s3 r3 o3 →
      zeroSumV v1 v2 v3 → f3Add (f3Add s1 s2) s3 = f3Zero →
      ∃ (h12 : r1 = r2) (h13 : r1 = r3), openZero r1 o1 (h12 ▸ o2) (h13 ▸ o3)) :
    TwoColorSlot V R OVal where
  zeroSum := zeroSumV
  zeroSum_self3 := zeroSumV_self3
  openZero := openZero
  openZero_dup_eq := openZero_dup_eq
  Valid := fun x =>
    match x.color with
    | .O => isActive x.recId = false ∧ ValidGlued x.vec f3Zero x.recId x.openVal
    | .T => isActive x.recId = true  ∧ ValidGlued x.vec f3One  x.recId x.openVal
  axiom1 := by
    intro r1 r2 r3 h1 h2 h3 hsum htwo
    rcases htwo with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
    · rw [c1] at h1; rw [c2] at h2; rw [c3] at h3
      have h2flip := hSignFlip _ _ _ h2.2
      rcases hSync _ _ _ f3One f3Two f3Zero _ _ _ _ _ _ h1.2 h2flip h3.2 hsum f3Add_one_two_zero with ⟨_, h13, _⟩
      have := h1.1; rw [h13, h3.1] at this; exact absurd this (by decide)
    · rw [c1] at h1; rw [c2] at h2; rw [c3] at h3
      have h3flip := hSignFlip _ _ _ h3.2
      have hsc : f3Add (f3Add f3One f3Zero) f3Two = f3Zero := by decide
      rcases hSync _ _ _ f3One f3Zero f3Two _ _ _ _ _ _ h1.2 h2.2 h3flip hsum hsc with ⟨h12, _, _⟩
      have := h1.1; rw [h12, h2.1] at this; exact absurd this (by decide)
    · rw [c1] at h1; rw [c2] at h2; rw [c3] at h3
      have h3flip := hSignFlip _ _ _ h3.2
      have hsc : f3Add (f3Add f3Zero f3One) f3Two = f3Zero := by decide
      rcases hSync _ _ _ f3Zero f3One f3Two _ _ _ _ _ _ h1.2 h2.2 h3flip hsum hsc with ⟨h12, _, _⟩
      have := h1.1; rw [h12, h2.1] at this; exact absurd this (by decide)
  axiom2 := by
    intro r1 r2 r3 h1 h2 h3 hc12 hc23 hsum
    have _ := hActiveMatch
    cases hc1 : r1.color
    · have hc2 : r2.color = .O := hc12.symm.trans hc1
      have hc3 : r3.color = .O := hc23.symm.trans hc2
      rw [hc1] at h1; rw [hc2] at h2; rw [hc3] at h3
      exact hSync _ _ _ f3Zero f3Zero f3Zero _ _ _ _ _ _ h1.2 h2.2 h3.2 hsum (by decide)
    · have hc2 : r2.color = .T := hc12.symm.trans hc1
      have hc3 : r3.color = .T := hc23.symm.trans hc2
      rw [hc1] at h1; rw [hc2] at h2; rw [hc3] at h3
      exact hSync _ _ _ f3One f3One f3One _ _ _ _ _ _ h1.2 h2.2 h3.2 hsum (by decide)

/-! ## Section 2. 14-Step Closed-Walk Synchronization (Lemma 3.1 & Proposition 3.2) -/

/-- A 14-bit row characteristic vector from a 3-sunflower-free antichain `L` on `{0, ..., 13}`. -/
abbrev Row14 := Fin 14 → Bool

def srcPort (r : Row14) : Bool := r ⟨0, by decide⟩
def tgtPort (r : Row14) : Bool := !(r ⟨6, by decide⟩)
def IsRealSlot14 (i : Fin 14) : Prop := i.val ≠ 0 ∧ i.val ≠ 6

def IsTwoTrue (a b c : Bool) : Prop :=
  (a = true ∧ b = true ∧ c = false) ∨
  (a = true ∧ b = false ∧ c = true) ∨
  (a = false ∧ b = true ∧ c = true)

def RowsCompatible (a b c : Row14) : Prop :=
  ∀ i : Fin 14, IsRealSlot14 i → ¬ IsTwoTrue (a i) (b i) (c i)

def HasWitnessProp (L : Row14 → Prop) : Prop :=
  ∀ a b c : Row14, L a → L b → L c → ¬ (a = b ∧ b = c) →
    ∃ i : Fin 14, IsTwoTrue (a i) (b i) (c i)

def nextStep14 (t : Fin 14) : Fin 14 := ⟨(t.val + 1) % 14, Nat.mod_lt _ (by decide)⟩
def prevStep14 (t : Fin 14) : Fin 14 := ⟨(t.val + 13) % 14, Nat.mod_lt _ (by decide)⟩

theorem next_prev_14 (t : Fin 14) : nextStep14 (prevStep14 t) = t := by
  rcases t with ⟨v, hv⟩; apply Fin.ext; unfold nextStep14 prevStep14; dsimp only; omega

theorem prev_next_14 (t : Fin 14) : prevStep14 (nextStep14 t) = t := by
  rcases t with ⟨v, hv⟩; apply Fin.ext; unfold nextStep14 prevStep14; dsimp only; omega

def IsClosedWalk14 (L : Row14 → Prop) (w : Fin 14 → Row14) : Prop :=
  ∀ t : Fin 14, L (w t) ∧ tgtPort (w t) = srcPort (w (nextStep14 t))

def portSum3 (a b c : Row14) : Nat :=
  (if srcPort a then 1 else 0) + (if srcPort b then 1 else 0) + (if srcPort c then 1 else 0)

def WalksCompatible (w1 w2 w3 : Fin 14 → Row14) : Prop :=
  ∀ t : Fin 14, RowsCompatible (w1 t) (w2 t) (w3 t)

/-- One-step witness port implication: whenever rows at time `t` are not all identical,
    either `portSum3(t) = 2` (witness at bit `0`) or `portSum3(t + 1) = 1` (witness at bit `6`). -/
theorem step_witness_port_dichotomy {L : Row14 → Prop} (hL : HasWitnessProp L)
    {w1 w2 w3 : Fin 14 → Row14}
    (hw1 : IsClosedWalk14 L w1) (hw2 : IsClosedWalk14 L w2) (hw3 : IsClosedWalk14 L w3)
    (hcomp : WalksCompatible w1 w2 w3) (t : Fin 14)
    (hne : ¬ (w1 t = w2 t ∧ w2 t = w3 t)) :
    portSum3 (w1 t) (w2 t) (w3 t) = 2 ∨
    portSum3 (w1 (nextStep14 t)) (w2 (nextStep14 t)) (w3 (nextStep14 t)) = 1 := by
  rcases hL (w1 t) (w2 t) (w3 t) (hw1 t).1 (hw2 t).1 (hw3 t).1 hne with ⟨i, hi⟩
  by_cases hi0 : i.val = 0
  · left
    have hidx : i = ⟨0, by decide⟩ := Fin.ext hi0
    rw [hidx] at hi
    unfold portSum3 srcPort
    rcases hi with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rw [h1, h2, h3] <;> decide
  · by_cases hi6 : i.val = 6
    · right
      have hidx : i = ⟨6, by decide⟩ := Fin.ext hi6
      rw [hidx] at hi
      unfold portSum3
      rw [← (hw1 t).2, ← (hw2 t).2, ← (hw3 t).2]
      unfold tgtPort
      rcases hi with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rw [h1, h2, h3] <;> decide
    · exact False.elim (hcomp t i ⟨hi0, hi6⟩ hi)

/-- **LEMMA 3.1 (`lemma31_port_state_conservation`):**
    If three 14-step closed walks over a witness-property family `L` are compatible and not all
    identical, then the number of `1`s among the three source ports at time `t` equals the SAME
    constant `s ∈ {1, 2}` for EVERY `t ∈ Z_14`! -/
theorem lemma31_port_state_conservation {L : Row14 → Prop} (hL : HasWitnessProp L)
    {w1 w2 w3 : Fin 14 → Row14}
    (hw1 : IsClosedWalk14 L w1) (hw2 : IsClosedWalk14 L w2) (hw3 : IsClosedWalk14 L w3)
    (hcomp : WalksCompatible w1 w2 w3)
    (hnotall : ∃ t0 : Fin 14, ¬ (w1 t0 = w2 t0 ∧ w2 t0 = w3 t0)) :
    (∀ t : Fin 14, portSum3 (w1 t) (w2 t) (w3 t) = 1) ∨
    (∀ t : Fin 14, portSum3 (w1 t) (w2 t) (w3 t) = 2) := by
  have hStepBack2 : ∀ t : Fin 14, portSum3 (w1 t) (w2 t) (w3 t) = 2 →
      portSum3 (w1 (prevStep14 t)) (w2 (prevStep14 t)) (w3 (prevStep14 t)) = 2 := by
    intro t ht2
    have hprev_ne : ¬ (w1 (prevStep14 t) = w2 (prevStep14 t) ∧ w2 (prevStep14 t) = w3 (prevStep14 t)) := by
      intro ⟨heq12, heq23⟩
      have hs1 := (hw1 (prevStep14 t)).2
      have hs2 := (hw2 (prevStep14 t)).2
      have hs3 := (hw3 (prevStep14 t)).2
      rw [next_prev_14] at hs1 hs2 hs3
      have hsrc12 : srcPort (w1 t) = srcPort (w2 t) := by rw [← hs1, ← hs2, heq12]
      have hsrc23 : srcPort (w2 t) = srcPort (w3 t) := by rw [← hs2, ← hs3, heq23]
      unfold portSum3 at ht2
      rw [hsrc12, hsrc23] at ht2
      cases hs : srcPort (w3 t) <;> rw [hs] at ht2 <;> simp at ht2
    rcases step_witness_port_dichotomy hL hw1 hw2 hw3 hcomp (prevStep14 t) hprev_ne with h2 | h1
    · exact h2
    · rw [next_prev_14] at h1; omega
  have hStepFwd1 : (∀ t, portSum3 (w1 t) (w2 t) (w3 t) ≠ 2) →
      ∀ t : Fin 14, portSum3 (w1 t) (w2 t) (w3 t) = 1 →
      portSum3 (w1 (nextStep14 t)) (w2 (nextStep14 t)) (w3 (nextStep14 t)) = 1 := by
    intro hno2 t ht1
    have hne : ¬ (w1 t = w2 t ∧ w2 t = w3 t) := by
      intro ⟨heq12, heq23⟩
      unfold portSum3 at ht1
      rw [heq12, heq23] at ht1
      cases hs : srcPort (w3 t) <;> rw [hs] at ht1 <;> simp at ht1
    rcases step_witness_port_dichotomy hL hw1 hw2 hw3 hcomp t hne with h2 | h1
    · exact False.elim (hno2 t h2)
    · exact h1
  by_cases hex2 : ∃ t : Fin 14, portSum3 (w1 t) (w2 t) (w3 t) = 2
  · right
    rcases hex2 with ⟨t2, ht2⟩
    have hiter : ∀ k : Nat, ∀ s : Fin 14, portSum3 (w1 s) (w2 s) (w3 s) = 2 →
        portSum3 (w1 ⟨(s.val + 13 * k) % 14, Nat.mod_lt _ (by decide)⟩)
                 (w2 ⟨(s.val + 13 * k) % 14, Nat.mod_lt _ (by decide)⟩)
                 (w3 ⟨(s.val + 13 * k) % 14, Nat.mod_lt _ (by decide)⟩) = 2 := by
      intro k; induction k with
      | zero => intro s hs; simpa [Nat.mod_eq_of_lt s.isLt] using hs
      | succ k ih =>
        intro s hs
        have hstep := hStepBack2 _ (ih s hs)
        have hidx : prevStep14 ⟨(s.val + 13 * k) % 14, Nat.mod_lt _ (by decide)⟩ =
            ⟨(s.val + 13 * (k + 1)) % 14, Nat.mod_lt _ (by decide)⟩ := by
          apply Fin.ext; unfold prevStep14; dsimp only; omega
        rwa [hidx] at hstep
    intro t
    have hreach : ∃ k : Nat, (t2.val + 13 * k) % 14 = t.val := by
      refine ⟨(14 + t2.val - t.val) % 14, ?_⟩
      omega
    rcases hreach with ⟨k, hk⟩
    have hfin : (⟨(t2.val + 13 * k) % 14, Nat.mod_lt _ (by decide)⟩ : Fin 14) = t := Fin.ext hk
    rw [← hfin]; exact hiter k t2 ht2
  · left
    have hno2 : ∀ t : Fin 14, portSum3 (w1 t) (w2 t) (w3 t) ≠ 2 := fun t h => hex2 ⟨t, h⟩
    rcases hnotall with ⟨t0, hne0⟩
    have ht1 : portSum3 (w1 (nextStep14 t0)) (w2 (nextStep14 t0)) (w3 (nextStep14 t0)) = 1 := by
      rcases step_witness_port_dichotomy hL hw1 hw2 hw3 hcomp t0 hne0 with h2 | h1
      · exact False.elim (hno2 t0 h2)
      · exact h1
    have hiter : ∀ k : Nat, ∀ s : Fin 14, portSum3 (w1 s) (w2 s) (w3 s) = 1 →
        portSum3 (w1 ⟨(s.val + k) % 14, Nat.mod_lt _ (by decide)⟩)
                 (w2 ⟨(s.val + k) % 14, Nat.mod_lt _ (by decide)⟩)
                 (w3 ⟨(s.val + k) % 14, Nat.mod_lt _ (by decide)⟩) = 1 := by
      intro k; induction k with
      | zero => intro s hs; simpa [Nat.mod_eq_of_lt s.isLt] using hs
      | succ k ih =>
        intro s hs
        have hstep := hStepFwd1 hno2 _ (ih s hs)
        have hidx : nextStep14 ⟨(s.val + k) % 14, Nat.mod_lt _ (by decide)⟩ =
            ⟨(s.val + (k + 1)) % 14, Nat.mod_lt _ (by decide)⟩ := by
          apply Fin.ext; unfold nextStep14; dsimp only; omega
        rwa [hidx] at hstep
    intro t
    let t1 := nextStep14 t0
    have hreach : ∃ k : Nat, (t1.val + k) % 14 = t.val := ⟨(14 + t.val - t1.val) % 14, by omega⟩
    rcases hreach with ⟨k, hk⟩
    have hfin : (⟨(t1.val + k) % 14, Nat.mod_lt _ (by decide)⟩ : Fin 14) = t := Fin.ext hk
    rw [← hfin]; exact hiter k t1 ht1

/-- **PROPOSITION 3.2 (`prop32_synchronization_W`):**
    Abstract formal proof of ZeHua Lu's Proposition 3.2:
    Given blocking rows (never appearing in any non-identical compatible state-`s` triple),
    conserved suffix scores (`G1 + G2 + G3 = 48` for `s = 1`, `= 24` for `s = 2`),
    base intervals (`u_h + u_j + u_k < 48` for `s = 1`, `l_h + l_j + l_k > 24` for `s = 2`),
    and independent extension head sets `I_1, I_2` (at most one head in `I_s` per compatible
    triple, and every walk admitted via `I_s` excludes all companion pairs satisfying the
    opposing one-sided bounds), ANY three compatible closed walks in `W` are IDENTICAL! -/
theorem prop32_synchronization_W {L : Row14 → Prop} (hL : HasWitnessProp L)
    {Head : Type} (headOf : (Fin 14 → Row14) → Head)
    (hasBlock : (Fin 14 → Row14) → Prop)
    (G : (Fin 14 → Row14) → Nat)
    (loBound hiBound : Head → Nat)
    (I1 I2 : Head → Prop)
    (passesExcl1 passesExcl2 : (Fin 14 → Row14) → Prop)
    (hBlockExcl : ∀ w1 w2 w3, IsClosedWalk14 L w1 → IsClosedWalk14 L w2 → IsClosedWalk14 L w3 →
      WalksCompatible w1 w2 w3 →
      ((∀ t, portSum3 (w1 t) (w2 t) (w3 t) = 1) ∨ (∀ t, portSum3 (w1 t) (w2 t) (w3 t) = 2)) →
      ¬ hasBlock w1 ∧ ¬ hasBlock w2 ∧ ¬ hasBlock w3)
    (hScore1 : ∀ w1 w2 w3, IsClosedWalk14 L w1 → IsClosedWalk14 L w2 → IsClosedWalk14 L w3 →
      WalksCompatible w1 w2 w3 → (∀ t, portSum3 (w1 t) (w2 t) (w3 t) = 1) →
      G w1 + G w2 + G w3 = 48 ∧ hiBound (headOf w1) + hiBound (headOf w2) + hiBound (headOf w3) < 48 ∧
      ¬ (I1 (headOf w1) ∧ I1 (headOf w2)) ∧ ¬ (I1 (headOf w1) ∧ I1 (headOf w3)) ∧ ¬ (I1 (headOf w2) ∧ I1 (headOf w3)))
    (hScore2 : ∀ w1 w2 w3, IsClosedWalk14 L w1 → IsClosedWalk14 L w2 → IsClosedWalk14 L w3 →
      WalksCompatible w1 w2 w3 → (∀ t, portSum3 (w1 t) (w2 t) (w3 t) = 2) →
      G w1 + G w2 + G w3 = 24 ∧ loBound (headOf w1) + loBound (headOf w2) + loBound (headOf w3) > 24 ∧
      ¬ (I2 (headOf w1) ∧ I2 (headOf w2)) ∧ ¬ (I2 (headOf w1) ∧ I2 (headOf w3)) ∧ ¬ (I2 (headOf w2) ∧ I2 (headOf w3)))
    (hExcl1Sound : ∀ p q r, IsClosedWalk14 L p → IsClosedWalk14 L q → IsClosedWalk14 L r →
      WalksCompatible p q r → (∀ t, portSum3 (p t) (q t) (r t) = 1) →
      passesExcl1 p → G q ≤ hiBound (headOf q) → G r ≤ hiBound (headOf r) → False)
    (hExcl2Sound : ∀ p q r, IsClosedWalk14 L p → IsClosedWalk14 L q → IsClosedWalk14 L r →
      WalksCompatible p q r → (∀ t, portSum3 (p t) (q t) (r t) = 2) →
      passesExcl2 p → loBound (headOf q) ≤ G q → loBound (headOf r) ≤ G r → False)
    (InW : (Fin 14 → Row14) → Prop)
    (hInW_def : ∀ w, InW w →
      hasBlock w ∨
      (loBound (headOf w) ≤ G w ∧ G w ≤ hiBound (headOf w)) ∨
      (hiBound (headOf w) < G w ∧ I1 (headOf w) ∧ passesExcl1 w) ∨
      (G w < loBound (headOf w) ∧ I2 (headOf w) ∧ passesExcl2 w))
    (hLoLeHi : ∀ h, loBound h ≤ hiBound h)
    {w1 w2 w3 : Fin 14 → Row14}
    (hw1 : IsClosedWalk14 L w1) (hw2 : IsClosedWalk14 L w2) (hw3 : IsClosedWalk14 L w3)
    (h1W : InW w1) (h2W : InW w2) (h3W : InW w3)
    (hcomp : WalksCompatible w1 w2 w3) :
    w1 = w2 ∧ w2 = w3 := by
  have hcomp_perm2 : WalksCompatible w2 w1 w3 := fun t i hi h =>
    hcomp t i hi (by rcases h with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩; exact Or.inl ⟨b, a, c⟩; exact Or.inr (Or.inr ⟨b, a, c⟩); exact Or.inr (Or.inl ⟨b, a, c⟩))
  have hcomp_perm3 : WalksCompatible w3 w1 w2 := fun t i hi h =>
    hcomp t i hi (by rcases h with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩; exact Or.inr (Or.inl ⟨b, c, a⟩); exact Or.inr (Or.inr ⟨b, c, a⟩); exact Or.inl ⟨b, c, a⟩)
  have hps_perm2 : ∀ s, (∀ t, portSum3 (w1 t) (w2 t) (w3 t) = s) → ∀ t, portSum3 (w2 t) (w1 t) (w3 t) = s := by
    intro s h t; have := h t; unfold portSum3 at *; omega
  have hps_perm3 : ∀ s, (∀ t, portSum3 (w1 t) (w2 t) (w3 t) = s) → ∀ t, portSum3 (w3 t) (w1 t) (w2 t) = s := by
    intro s h t; have := h t; unfold portSum3 at *; omega
  apply Classical.byContradiction
  intro hne
  have hex : ∃ t0 : Fin 14, ¬ (w1 t0 = w2 t0 ∧ w2 t0 = w3 t0) := by
    apply Classical.byContradiction; intro hall
    apply hne; constructor <;> (funext t; apply Classical.byContradiction; intro h; apply hall; refine ⟨t, ?_⟩; intro ⟨h12, h23⟩; first | exact h h12 | exact h h23)
  have hstate := lemma31_port_state_conservation hL hw1 hw2 hw3 hcomp hex
  have hnb := hBlockExcl w1 w2 w3 hw1 hw2 hw3 hcomp hstate
  have hle_of_notI1 : ∀ w, InW w → ¬ hasBlock w → ¬ I1 (headOf w) → G w ≤ hiBound (headOf w) := by
    intro w hW hnbw hnI1
    have hlh := hLoLeHi (headOf w)
    rcases hInW_def w hW with hb | ⟨_, hhi⟩ | ⟨_, hI1, _⟩ | ⟨hlo, _, _⟩
    · exact False.elim (hnbw hb)
    · exact hhi
    · exact False.elim (hnI1 hI1)
    · omega
  have hge_of_notI2 : ∀ w, InW w → ¬ hasBlock w → ¬ I2 (headOf w) → loBound (headOf w) ≤ G w := by
    intro w hW hnbw hnI2
    have hlh := hLoLeHi (headOf w)
    rcases hInW_def w hW with hb | ⟨hlo, _⟩ | ⟨hhi, _, _⟩ | ⟨_, hI2, _⟩
    · exact False.elim (hnbw hb)
    · exact hlo
    · omega
    · exact False.elim (hnI2 hI2)
  rcases hstate with hs1 | hs2
  · rcases hScore1 w1 w2 w3 hw1 hw2 hw3 hcomp hs1 with ⟨hsum48, hlt48, hni12, hni13, hni23⟩
    have hor : hiBound (headOf w1) < G w1 ∨ hiBound (headOf w2) < G w2 ∨ hiBound (headOf w3) < G w3 := by omega
    rcases hor with hgt1 | hgt2 | hgt3
    · rcases hInW_def w1 h1W with hb | ⟨_, hhi⟩ | ⟨_, hI1, hex1⟩ | ⟨hlo, _, _⟩
      · exact hnb.1 hb
      · omega
      · exact hExcl1Sound w1 w2 w3 hw1 hw2 hw3 hcomp hs1 hex1
          (hle_of_notI1 w2 h2W hnb.2.1 (fun h => hni12 ⟨hI1, h⟩))
          (hle_of_notI1 w3 h3W hnb.2.2 (fun h => hni13 ⟨hI1, h⟩))
      · have := hLoLeHi (headOf w1); omega
    · rcases hInW_def w2 h2W with hb | ⟨_, hhi⟩ | ⟨_, hI1, hex1⟩ | ⟨hlo, _, _⟩
      · exact hnb.2.1 hb
      · omega
      · exact hExcl1Sound w2 w1 w3 hw2 hw1 hw3 hcomp_perm2 (hps_perm2 1 hs1) hex1
          (hle_of_notI1 w1 h1W hnb.1 (fun h => hni12 ⟨h, hI1⟩))
          (hle_of_notI1 w3 h3W hnb.2.2 (fun h => hni23 ⟨hI1, h⟩))
      · have := hLoLeHi (headOf w2); omega
    · rcases hInW_def w3 h3W with hb | ⟨_, hhi⟩ | ⟨_, hI1, hex1⟩ | ⟨hlo, _, _⟩
      · exact hnb.2.2 hb
      · omega
      · exact hExcl1Sound w3 w1 w2 hw3 hw1 hw2 hcomp_perm3 (hps_perm3 1 hs1) hex1
          (hle_of_notI1 w1 h1W hnb.1 (fun h => hni13 ⟨h, hI1⟩))
          (hle_of_notI1 w2 h2W hnb.2.1 (fun h => hni23 ⟨h, hI1⟩))
      · have := hLoLeHi (headOf w3); omega
  · rcases hScore2 w1 w2 w3 hw1 hw2 hw3 hcomp hs2 with ⟨hsum24, hgt24, hni12, hni13, hni23⟩
    have hor : G w1 < loBound (headOf w1) ∨ G w2 < loBound (headOf w2) ∨ G w3 < loBound (headOf w3) := by omega
    rcases hor with hlt1 | hlt2 | hlt3
    · rcases hInW_def w1 h1W with hb | ⟨hlo, _⟩ | ⟨hhi, _, _⟩ | ⟨_, hI2, hex2⟩
      · exact hnb.1 hb
      · omega
      · have := hLoLeHi (headOf w1); omega
      · exact hExcl2Sound w1 w2 w3 hw1 hw2 hw3 hcomp hs2 hex2
          (hge_of_notI2 w2 h2W hnb.2.1 (fun h => hni12 ⟨hI2, h⟩))
          (hge_of_notI2 w3 h3W hnb.2.2 (fun h => hni13 ⟨hI2, h⟩))
    · rcases hInW_def w2 h2W with hb | ⟨hlo, _⟩ | ⟨hhi, _, _⟩ | ⟨_, hI2, hex2⟩
      · exact hnb.2.1 hb
      · omega
      · have := hLoLeHi (headOf w2); omega
      · exact hExcl2Sound w2 w1 w3 hw2 hw1 hw3 hcomp_perm2 (hps_perm2 2 hs2) hex2
          (hge_of_notI2 w1 h1W hnb.1 (fun h => hni12 ⟨h, hI2⟩))
          (hge_of_notI2 w3 h3W hnb.2.2 (fun h => hni23 ⟨hI2, h⟩))
    · rcases hInW_def w3 h3W with hb | ⟨hlo, _⟩ | ⟨hhi, _, _⟩ | ⟨_, hI2, hex2⟩
      · exact hnb.2.2 hb
      · omega
      · have := hLoLeHi (headOf w3); omega
      · exact hExcl2Sound w3 w1 w2 hw3 hw1 hw2 hcomp_perm3 (hps_perm3 2 hs2) hex2
          (hge_of_notI2 w1 h1W hnb.1 (fun h => hni13 ⟨h, hI2⟩))
          (hge_of_notI2 w2 h2W hnb.2.1 (fun h => hni23 ⟨h, hI2⟩))

/-! ## Section 3. 3D 9-Point Paraboloid Seed & 7D Alphabets `U` (200) and `M` (182) -/

/-- The 3D paraboloid `P = {(a, b, a^2 + b^2) : a, b ∈ F_3} ⊆ F_3^3` (Appendix A.1). -/
def paraboloidPt (a b : F3) : VecF3 3 :=
  fun i =>
    match i.val with
    | 0 => a
    | 1 => b
    | _ => f3Add (f3Mul a a) (f3Mul b b)

def InParaboloid9 (v : VecF3 3) : Prop :=
  v ⟨2, by decide⟩ = f3Add (f3Mul (v ⟨0, by decide⟩) (v ⟨0, by decide⟩))
                           (f3Mul (v ⟨1, by decide⟩) (v ⟨1, by decide⟩))

/-- **APPENDIX A.1 SEED (`paraboloid_9_is_cap_set`):**
    The 9-point paraboloid `P ⊆ F_3^3` is a genuine cap set (`x + y + z = 0 ⇒ x = y = z`),
    with `|P| = 9 > 2^3 = 8`, certifying the strict starting seed `z = 2 < 9^{1/3} ≤ Λ`! -/
theorem paraboloid_9_is_cap_set :
    (∀ a1 b1 a2 b2 : F3, paraboloidPt a1 b1 = paraboloidPt a2 b2 → a1 = a2 ∧ b1 = b2) ∧
    (∀ a b : F3, InParaboloid9 (paraboloidPt a b)) ∧
    (∀ a1 b1 a2 b2 a3 b3 : F3,
      VecZeroSum (paraboloidPt a1 b1) (paraboloidPt a2 b2) (paraboloidPt a3 b3) →
      (a1 = a2 ∧ b1 = b2) ∧ (a2 = a3 ∧ b2 = b3)) ∧
    2 ^ 3 < 9 := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · intro a1 b1 a2 b2 h
    exact ⟨by simpa [paraboloidPt] using congrFun h ⟨0, by decide⟩,
           by simpa [paraboloidPt] using congrFun h ⟨1, by decide⟩⟩
  · intro a b; rfl
  · intro a1 b1 a2 b2 a3 b3 hsum
    have h0 : f3Add (f3Add a1 a2) a3 = f3Zero := by
      simpa [vecAdd, vecZero, paraboloidPt] using congrFun hsum ⟨0, by decide⟩
    have h1 : f3Add (f3Add b1 b2) b3 = f3Zero := by
      simpa [vecAdd, vecZero, paraboloidPt] using congrFun hsum ⟨1, by decide⟩
    have h2 : f3Add (f3Add (f3Add (f3Mul a1 a1) (f3Mul b1 b1))
                           (f3Add (f3Mul a2 a2) (f3Mul b2 b2)))
                    (f3Add (f3Mul a3 a3) (f3Mul b3 b3)) = f3Zero := by
      simpa [vecAdd, vecZero, paraboloidPt] using congrFun hsum ⟨2, by decide⟩
    have hcheck : ∀ x1 y1 x2 y2 x3 y3 : F3,
        f3Add (f3Add x1 x2) x3 = f3Zero →
        f3Add (f3Add y1 y2) y3 = f3Zero →
        f3Add (f3Add (f3Add (f3Mul x1 x1) (f3Mul y1 y1))
                     (f3Add (f3Mul x2 x2) (f3Mul y2 y2)))
              (f3Add (f3Mul x3 x3) (f3Mul y3 y3)) = f3Zero →
        (x1 = x2 ∧ y1 = y2) ∧ (x2 = x3 ∧ y2 = y3) := by decide
    exact hcheck a1 b1 a2 b2 a3 b3 h0 h1 h2

/-! ### Exact Base-3 Encoding of `F_3^7` & Appendix B Table 4 Reconstruction -/

/-- Exact base-3 index `[v] = ∑_{j=0}^6 v_j 3^j ∈ {0, ..., 2186}` (Appendix B). -/
def encode7 (v : VecF3 7) : Nat :=
  (v ⟨0, by decide⟩).val +
  3 * ((v ⟨1, by decide⟩).val +
  3 * ((v ⟨2, by decide⟩).val +
  3 * ((v ⟨3, by decide⟩).val +
  3 * ((v ⟨4, by decide⟩).val +
  3 * ((v ⟨5, by decide⟩).val +
  3 * (v ⟨6, by decide⟩).val)))))

/-- Exact coordinatewise `-a - b (mod 3)` directly on base-3 indices `a, b ∈ [0, 2187)`. -/
def negSumDigit (da db : Nat) : Nat := (6 - da - db) % 3

def negSum7 (a b : Nat) : Nat :=
  let d0 := negSumDigit (a % 3) (b % 3);       let a1 := a / 3; let b1 := b / 3
  let d1 := negSumDigit (a1 % 3) (b1 % 3);     let a2 := a1 / 3; let b2 := b1 / 3
  let d2 := negSumDigit (a2 % 3) (b2 % 3);     let a3 := a2 / 3; let b3 := b2 / 3
  let d3 := negSumDigit (a3 % 3) (b3 % 3);     let a4 := a3 / 3; let b4 := b3 / 3
  let d4 := negSumDigit (a4 % 3) (b4 % 3);     let a5 := a4 / 3; let b5 := b4 / 3
  let d5 := negSumDigit (a5 % 3) (b5 % 3);     let a6 := a5 / 3; let b6 := b5 / 3
  let d6 := negSumDigit (a6 % 3) (b6 % 3)
  d0 + 3 * (d1 + 3 * (d2 + 3 * (d3 + 3 * (d4 + 3 * (d5 + 3 * d6)))))

theorem encode7_lt (v : VecF3 7) : encode7 v < 2187 := by
  unfold encode7
  have h0 := (v ⟨0, by decide⟩).isLt; have h1 := (v ⟨1, by decide⟩).isLt
  have h2 := (v ⟨2, by decide⟩).isLt; have h3 := (v ⟨3, by decide⟩).isLt
  have h4 := (v ⟨4, by decide⟩).isLt; have h5 := (v ⟨5, by decide⟩).isLt
  have h6 := (v ⟨6, by decide⟩).isLt; omega

theorem negSum7_of_zeroSum {a b c : VecF3 7} (h : VecZeroSum a b c) :
    encode7 c = negSum7 (encode7 a) (encode7 b) := by
  have hdig : ∀ i : Fin 7, (c i).val = negSumDigit (a i).val (b i).val := by
    intro i
    have hi : f3Add (f3Add (a i) (b i)) (c i) = f3Zero := congrFun h i
    have ha := (a i).isLt; have hb := (b i).isLt; have hc := (c i).isLt
    unfold f3Add f3Zero at hi
    unfold negSumDigit
    have hval : ((a i).val + (b i).val) % 3 + (c i).val = 0 ∨ ((a i).val + (b i).val) % 3 + (c i).val = 3 := by
      have hm := congrArg Fin.val hi; dsimp only at hm; omega
    omega
  have ha0 := (a ⟨0, by decide⟩).isLt; have ha1 := (a ⟨1, by decide⟩).isLt
  have ha2 := (a ⟨2, by decide⟩).isLt; have ha3 := (a ⟨3, by decide⟩).isLt
  have ha4 := (a ⟨4, by decide⟩).isLt; have ha5 := (a ⟨5, by decide⟩).isLt
  have ha6 := (a ⟨6, by decide⟩).isLt
  have hb0 := (b ⟨0, by decide⟩).isLt; have hb1 := (b ⟨1, by decide⟩).isLt
  have hb2 := (b ⟨2, by decide⟩).isLt; have hb3 := (b ⟨3, by decide⟩).isLt
  have hb4 := (b ⟨4, by decide⟩).isLt; have hb5 := (b ⟨5, by decide⟩).isLt
  have hb6 := (b ⟨6, by decide⟩).isLt
  unfold encode7 negSum7
  rw [hdig ⟨0, by decide⟩, hdig ⟨1, by decide⟩, hdig ⟨2, by decide⟩, hdig ⟨3, by decide⟩,
      hdig ⟨4, by decide⟩, hdig ⟨5, by decide⟩, hdig ⟨6, by decide⟩]
  have hd_eq : ∀ x y : Nat, x < 3 → (x + 3 * y) % 3 = x ∧ (x + 3 * y) / 3 = y := fun x y hx => by omega
  simp only [hd_eq, ha0, ha1, ha2, ha3, ha4, ha5, hb0, hb1, hb2, hb3, hb4, hb5]
  have hmod6a : (a ⟨6, by decide⟩).val % 3 = (a ⟨6, by decide⟩).val := Nat.mod_eq_of_lt ha6
  have hmod6b : (b ⟨6, by decide⟩).val % 3 = (b ⟨6, by decide⟩).val := Nat.mod_eq_of_lt hb6
  rw [hmod6a, hmod6b]

/-- 27-chunk 81-bit bitmask record for subsets of `F_3^7` (`27 * 81 = 2187`),
    supporting 5-step balanced binary dispatch in Lean's kernel (zero list traversal!). -/
structure Chunks27 where
  c0  : Nat
  c1  : Nat
  c2  : Nat
  c3  : Nat
  c4  : Nat
  c5  : Nat
  c6  : Nat
  c7  : Nat
  c8  : Nat
  c9  : Nat
  c10 : Nat
  c11 : Nat
  c12 : Nat
  c13 : Nat
  c14 : Nat
  c15 : Nat
  c16 : Nat
  c17 : Nat
  c18 : Nat
  c19 : Nat
  c20 : Nat
  c21 : Nat
  c22 : Nat
  c23 : Nat
  c24 : Nat
  c25 : Nat
  c26 : Nat

/-- O(log 27) = 5-comparison balanced binary lookup for `Chunks27`. -/
def Chunks27.get (ch : Chunks27) (i : Nat) : Nat :=
  if i < 16 then
    if i < 8 then
      if i < 4 then
        if i < 2 then (if i == 0 then ch.c0 else ch.c1)
        else (if i == 2 then ch.c2 else ch.c3)
      else
        if i < 6 then (if i == 4 then ch.c4 else ch.c5)
        else (if i == 6 then ch.c6 else ch.c7)
    else
      if i < 12 then
        if i < 10 then (if i == 8 then ch.c8 else ch.c9)
        else (if i == 10 then ch.c10 else ch.c11)
      else
        if i < 14 then (if i == 12 then ch.c12 else ch.c13)
        else (if i == 14 then ch.c14 else ch.c15)
  else
    if i < 24 then
      if i < 20 then
        if i < 18 then (if i == 16 then ch.c16 else ch.c17)
        else (if i == 18 then ch.c18 else ch.c19)
      else
        if i < 22 then (if i == 20 then ch.c20 else ch.c21)
        else (if i == 22 then ch.c22 else ch.c23)
    else
      if i < 26 then (if i == 24 then ch.c24 else ch.c25)
      else (if i == 26 then ch.c26 else 0)

/-- **Appendix B Table 4 (`chunksT0`):** The exact 27 81-bit hexadecimal bitmasks encoding the
    160-point seed `T_0 ⊆ F_3^7` (bit `k` of chunk `3*j + i` is `1` iff `243*j + 81*i + k ∈ T_0`). -/
def chunksT0 : Chunks27 := ⟨
  0x6c36000, 0x4e000009c000000001b0, 0x27000004e0000001b0,
  0x1008180, 0x1000000200000000040, 0x8000001000000040,
  0x201030, 0x1000000200000000008, 0x8000001000000008,
  0x100920, 0x1000000200000000004, 0x8000001000000004,
  0x40244, 0x105800020b0000000001, 0xb0080016010000000001,
  0x4020c, 0x80c80010190000000001, 0x190400032080000000001,
  0x80490, 0x1000000200000000002, 0x8000001000000002,
  0x40242, 0x20980004130000000001, 0x130100026020000000001,
  0x4020a, 0x100d000201a0000000001, 0x1a0800034100000000001
⟩

/-- Pre-chunked 81-bit witness for `M = T_0 ∪ E ∪ C ∪ D_+ ∪ D_-` (verified equal to definition below!). -/
def chunksM : Chunks27 := ⟨
  0x6c76310, 0x4e000009c000000001b1, 0x27000004e0000001b1,
  0x1008190, 0x1000000200000000040, 0x8000001000000040,
  0x201130, 0x1000000200000000008, 0x8000001000000008,
  0x100930, 0x1000000200000000004, 0x8000001000000004,
  0x4035f, 0x105800020b0000000001, 0xb0080016010000000001,
  0x4028c, 0x80c80010190000000001, 0x190400032080000000001,
  0x80590, 0x1000000200000000002, 0x8000001000000002,
  0x40262, 0x20980004130000000001, 0x130100026020000000001,
  0x4035f, 0x100d000201a0000000001, 0x1a0800034100000000001
⟩

/-- Pre-chunked 81-bit witness for `U = F_3^7 \ (-T_0 - T_0)` (verified exact equivalence below!). -/
def chunksU : Chunks27 := ⟨
  0x0, 0x0, 0x0,
  0x46236008c46c00000000, 0x1180000236030000, 0x1180000236030000,
  0xe070c01c0e180000000, 0x380000070c06000, 0x380000070c06000,
  0x4c26480984c900000000, 0x1300000264824000, 0x1300000264824000,
  0x5100000a20000000, 0x1108800, 0x1108800,
  0xb00000160000000, 0x301800, 0x301800,
  0x4a25240944a480000000, 0x1280000252412000, 0x1280000252412000,
  0x3080000610000000, 0x1088400, 0x1088400,
  0x6800000d0000000, 0x281400, 0x281400
⟩

/-- Pre-chunked 81-bit witness for `E ∪ C` (verified equal to `listE ++ listC` below!). -/
def chunksEC : Chunks27 := ⟨
  0x40200, 0x1, 0x1,
  0x10, 0x0, 0x0,
  0x100, 0x0, 0x0,
  0x10, 0x0, 0x0,
  0x10a, 0x0, 0x0,
  0x80, 0x0, 0x0,
  0x100, 0x0, 0x0,
  0x20, 0x0, 0x0,
  0x54, 0x0, 0x0
⟩

/-- Pure structural repeated squaring (used for exact integer 1000th-power Eq. A.6 in Section 4). -/
def powSqFuel : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | fuel + 1, a, n =>
    if n == 0 then 1
    else
      let half := powSqFuel fuel a (n / 2)
      if n % 2 == 0 then half * half else a * (half * half)

theorem powSqFuel_eq : ∀ (fuel a n : Nat), n < 2 ^ fuel → powSqFuel fuel a n = a ^ n
  | 0, _, n, h => by have hn : n = 0 := by simp at h; omega
                     subst hn; simp [powSqFuel]
  | fuel + 1, a, n, h => by
    unfold powSqFuel
    by_cases hn0 : n = 0
    · subst hn0; simp
    · simp only [beq_iff_eq, hn0, ↓reduceIte]
      have hhalf_lt : n / 2 < 2 ^ fuel := by
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ]; omega
        omega
      rw [powSqFuel_eq fuel a (n / 2) hhalf_lt]
      by_cases heven : n % 2 = 0
      · simp only [heven, ↓reduceIte]
        have h2 : n = n / 2 + n / 2 := by omega
        rw [← Nat.pow_add, ← h2]
      · simp only [heven, ↓reduceIte]
        rw [← Nat.pow_add, Nat.mul_comm, ← Nat.pow_succ]
        congr 1; omega

def listE      : List Nat := [9, 18, 81, 162]
def listDPlus  : List Nat := [4, 972, 1952]
def listDMinus : List Nat := [8, 976, 1944]
def listC      : List Nat := [247, 494, 733, 973, 975, 980, 1222, 1466, 1706, 1946, 1948, 1950]
def listAuxM   : List Nat := listE ++ listC ++ listDPlus ++ listDMinus

/-- Kernel-fast chunked bit test (`O(1)` 5-step chunk lookup + GMP native `2 ^ (idx % 81)`). -/
def testBitChunk (ch : Chunks27) (idx : Nat) : Bool :=
  ((ch.get (idx / 81) / (2 ^ (idx % 81))) % 2) == 1

/-- Extract sorted element list of any subset of `{0, ..., 2186}` from its 27 81-bit chunks. -/
def extractChunk81 (word base : Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | rem + 1, k, acc =>
    let acc' := if ((word / (2 ^ k)) % 2) == 1 then (base + k) :: acc else acc
    extractChunk81 word base rem (k + 1) acc'

def listFromChunks (ch : Chunks27) : List Nat :=
  let rev := (List.range 27).foldl (fun acc c => extractChunk81 (ch.get c) (81 * c) 81 0 acc) []
  rev.reverse

def listT0Lit : List Nat := [
  13, 14, 16, 17, 22, 23, 25, 26, 85, 86, 88, 89, 127, 128, 129, 132, 154, 155, 156, 159,
  166, 167, 169, 170, 199, 200, 201, 204, 226, 227, 228, 231, 250, 251, 258, 267, 330, 369, 396, 411,
  441, 468, 490, 491, 498, 507, 570, 612, 639, 651, 684, 711, 734, 737, 740, 749, 812, 855, 882, 893,
  927, 954, 974, 978, 981, 990, 1053, 1093, 1094, 1096, 1102, 1120, 1121, 1123, 1129, 1134, 1174, 1183, 1184, 1186,
  1201, 1210, 1211, 1213, 1217, 1218, 1224, 1233, 1296, 1336, 1339, 1340, 1348, 1363, 1366, 1367, 1375, 1377, 1420, 1426,
  1429, 1430, 1447, 1453, 1456, 1457, 1462, 1465, 1468, 1477, 1540, 1584, 1611, 1621, 1656, 1683, 1702, 1707, 1710, 1719,
  1782, 1822, 1823, 1826, 1832, 1849, 1850, 1853, 1859, 1863, 1904, 1912, 1913, 1916, 1931, 1939, 1940, 1943, 1945, 1947,
  1953, 1962, 2025, 2066, 2068, 2069, 2078, 2093, 2095, 2096, 2105, 2106, 2150, 2156, 2158, 2159, 2177, 2183, 2185, 2186
]

def listMLit : List Nat := [
  4, 8, 9, 13, 14, 16, 17, 18, 22, 23, 25, 26, 81, 85, 86, 88, 89, 127, 128, 129,
  132, 154, 155, 156, 159, 162, 166, 167, 169, 170, 199, 200, 201, 204, 226, 227, 228, 231, 247, 250,
  251, 258, 267, 330, 369, 396, 411, 441, 468, 490, 491, 494, 498, 507, 570, 612, 639, 651, 684, 711,
  733, 734, 737, 740, 749, 812, 855, 882, 893, 927, 954, 972, 973, 974, 975, 976, 978, 980, 981, 990,
  1053, 1093, 1094, 1096, 1102, 1120, 1121, 1123, 1129, 1134, 1174, 1183, 1184, 1186, 1201, 1210, 1211, 1213, 1217, 1218,
  1222, 1224, 1233, 1296, 1336, 1339, 1340, 1348, 1363, 1366, 1367, 1375, 1377, 1420, 1426, 1429, 1430, 1447, 1453, 1456,
  1457, 1462, 1465, 1466, 1468, 1477, 1540, 1584, 1611, 1621, 1656, 1683, 1702, 1706, 1707, 1710, 1719, 1782, 1822, 1823,
  1826, 1832, 1849, 1850, 1853, 1859, 1863, 1904, 1912, 1913, 1916, 1931, 1939, 1940, 1943, 1944, 1945, 1946, 1947, 1948,
  1950, 1952, 1953, 1962, 2025, 2066, 2068, 2069, 2078, 2093, 2095, 2096, 2105, 2106, 2150, 2156, 2158, 2159, 2177, 2183,
  2185, 2186
]

def listULit : List Nat := [
  277, 278, 280, 281, 285, 289, 290, 294, 304, 305, 307, 308, 312, 316, 317, 321, 340, 341, 349, 350,
  352, 353, 357, 379, 380, 384, 421, 422, 430, 431, 433, 434, 438, 460, 461, 465, 517, 518, 523, 524,
  525, 532, 533, 534, 544, 545, 550, 551, 552, 559, 560, 561, 580, 581, 589, 590, 595, 596, 597, 622,
  623, 624, 661, 662, 670, 671, 676, 677, 678, 703, 704, 705, 761, 764, 767, 768, 771, 776, 777, 780,
  788, 791, 794, 795, 798, 803, 804, 807, 824, 827, 833, 836, 839, 840, 843, 866, 867, 870, 905, 908,
  914, 917, 920, 921, 924, 947, 948, 951, 1001, 1005, 1007, 1028, 1032, 1034, 1064, 1068, 1073, 1077, 1145, 1149,
  1154, 1158, 1244, 1245, 1247, 1271, 1272, 1274, 1307, 1308, 1316, 1317, 1388, 1389, 1397, 1398, 1489, 1492, 1495, 1497,
  1500, 1504, 1506, 1509, 1516, 1519, 1522, 1524, 1527, 1531, 1533, 1536, 1552, 1555, 1561, 1564, 1567, 1569, 1572, 1594,
  1596, 1599, 1633, 1636, 1642, 1645, 1648, 1650, 1653, 1675, 1677, 1680, 1729, 1734, 1735, 1756, 1761, 1762, 1792, 1797,
  1801, 1806, 1873, 1878, 1882, 1887, 1972, 1974, 1975, 1999, 2001, 2002, 2035, 2037, 2044, 2046, 2116, 2118, 2125, 2127
]

def listECLit : List Nat := [
  9, 18, 81, 162, 247, 494, 733, 973, 975, 980, 1222, 1466, 1706, 1946, 1948, 1950
]

/-- Exact per-point certificate for `F_3^7 \ U ⊆ -T_0 - T_0`: entry `x` is `2187` if `x ∈ U`,
    otherwise a concrete `a ∈ T_0` such that `negSum7 a x ∈ T_0` (checked in 1 linear pass!). -/
def witNotU : List Nat := [
  13, 13, 14, 13, 13, 14, 16, 16, 17, 13, 13, 14, 13, 13, 14, 16, 16, 17, 22, 22, 23, 22, 22, 23, 25, 25, 26,
  127, 127, 128, 129, 128, 127, 132, 128, 127, 1093, 156, 156, 154, 154, 155, 154, 154, 155, 1102, 86, 85, 88, 86, 85, 85, 85, 86,
  154, 154, 155, 156, 155, 154, 159, 155, 154, 1120, 129, 129, 127, 127, 128, 127, 127, 128, 1129, 86, 85, 88, 86, 85, 85, 85, 86,
  85, 85, 86, 85, 85, 86, 88, 88, 89, 22, 22, 23, 22, 22, 23, 25, 25, 26, 13, 13, 14, 13, 13, 14, 16, 16, 17,
  1093, 23, 22, 25, 23, 22, 22, 22, 23, 1093, 14, 13, 16, 14, 13, 13, 13, 14, 127, 127, 128, 129, 128, 127, 132, 128, 127,
  1120, 23, 22, 25, 23, 22, 22, 22, 23, 1120, 14, 13, 16, 14, 13, 13, 13, 14, 154, 154, 155, 156, 155, 154, 159, 155, 154,
  166, 166, 167, 166, 166, 167, 169, 169, 170, 22, 22, 23, 22, 22, 23, 25, 25, 26, 13, 13, 14, 13, 13, 14, 16, 16, 17,
  1174, 14, 13, 16, 14, 13, 13, 13, 14, 199, 199, 200, 201, 200, 199, 204, 200, 199, 1183, 23, 22, 25, 23, 22, 22, 22, 23,
  1201, 14, 13, 16, 14, 13, 13, 13, 14, 226, 226, 227, 228, 227, 226, 231, 227, 226, 1210, 23, 22, 25, 23, 22, 22, 22, 23,
  369, 17, 16, 132, 14, 13, 129, 250, 251, 25, 17, 16, 22, 14, 13, 258, 251, 250, 16, 16, 17, 13, 13, 14, 267, 251, 250,
  369, 128, 127, 132, 855, 1094, 129, 2187, 2187, 159, 2187, 2187, 156, 170, 169, 2187, 155, 154, 231, 2187, 2187, 228, 89, 88, 2187, 86, 85,
  396, 155, 154, 159, 882, 1121, 156, 2187, 2187, 132, 2187, 2187, 129, 170, 169, 2187, 128, 127, 204, 2187, 2187, 201, 89, 88, 2187, 86, 85,
  169, 89, 88, 166, 86, 85, 330, 251, 250, 990, 26, 25, 1093, 23, 22, 267, 2187, 2187, 369, 17, 16, 132, 14, 13, 129, 2187, 2187,
  231, 2187, 2187, 228, 26, 25, 2187, 23, 22, 159, 978, 734, 156, 17, 16, 737, 14, 13, 369, 128, 127, 132, 228, 228, 129, 226, 227,
  204, 2187, 2187, 201, 26, 25, 2187, 23, 22, 132, 978, 734, 129, 17, 16, 737, 14, 13, 396, 155, 154, 159, 201, 201, 156, 199, 200,
  88, 88, 89, 85, 85, 86, 411, 251, 250, 441, 26, 25, 204, 23, 22, 201, 2187, 2187, 981, 17, 16, 1183, 14, 13, 258, 2187, 2187,
  159, 2187, 2187, 156, 17, 16, 2187, 14, 13, 441, 159, 159, 204, 156, 156, 154, 154, 155, 159, 978, 734, 156, 26, 25, 737, 23, 22,
  132, 2187, 2187, 129, 17, 16, 2187, 14, 13, 468, 132, 132, 231, 129, 129, 127, 127, 128, 132, 978, 734, 129, 26, 25, 737, 23, 22,
  612, 14, 13, 132, 490, 491, 129, 17, 16, 22, 14, 13, 498, 491, 490, 25, 17, 16, 13, 13, 14, 507, 491, 490, 16, 16, 17,
  612, 128, 127, 132, 2187, 2187, 129, 855, 1102, 156, 2187, 2187, 2187, 155, 154, 159, 167, 166, 228, 2187, 2187, 2187, 89, 88, 231, 86, 85,
  639, 155, 154, 159, 2187, 2187, 156, 882, 1129, 129, 2187, 2187, 2187, 128, 127, 132, 167, 166, 201, 2187, 2187, 2187, 89, 88, 204, 86, 85,
  166, 86, 85, 570, 491, 490, 169, 89, 88, 1233, 23, 22, 507, 2187, 2187, 1339, 26, 25, 612, 14, 13, 132, 2187, 2187, 129, 17, 16,
  228, 2187, 2187, 2187, 26, 25, 231, 23, 22, 156, 1210, 734, 734, 17, 16, 159, 14, 13, 612, 128, 127, 132, 226, 227, 129, 231, 231,
  201, 2187, 2187, 2187, 26, 25, 204, 23, 22, 129, 1183, 734, 734, 17, 16, 132, 14, 13, 639, 155, 154, 159, 199, 200, 156, 204, 204,
  85, 85, 86, 651, 491, 490, 88, 88, 89, 684, 23, 22, 204, 2187, 2187, 201, 26, 25, 1224, 14, 13, 498, 2187, 2187, 1429, 17, 16,
  156, 2187, 2187, 2187, 17, 16, 159, 14, 13, 684, 156, 156, 154, 154, 155, 201, 159, 159, 156, 1120, 734, 734, 26, 25, 159, 23, 22,
  129, 2187, 2187, 2187, 17, 16, 132, 14, 13, 711, 129, 129, 127, 127, 128, 228, 132, 132, 129, 1093, 734, 734, 26, 25, 132, 23, 22,
  855, 128, 127, 17, 16, 734, 14, 13, 737, 23, 22, 740, 17, 16, 250, 14, 13, 490, 14, 13, 749, 14, 13, 250, 17, 16, 490,
  855, 128, 127, 132, 369, 2187, 129, 612, 2187, 155, 154, 2187, 2187, 170, 159, 2187, 167, 156, 227, 226, 2187, 2187, 89, 88, 2187, 86, 85,
  882, 155, 154, 159, 396, 2187, 156, 639, 2187, 128, 127, 2187, 2187, 170, 132, 2187, 167, 129, 200, 199, 2187, 2187, 89, 88, 2187, 86, 85,
  167, 166, 812, 89, 88, 250, 86, 85, 490, 990, 1093, 749, 26, 25, 2187, 23, 22, 2187, 855, 128, 127, 17, 16, 2187, 14, 13, 2187,
  227, 226, 2187, 2187, 26, 25, 2187, 23, 22, 155, 154, 251, 490, 17, 16, 250, 14, 13, 855, 128, 127, 132, 226, 228, 129, 226, 231,
  200, 199, 2187, 2187, 26, 25, 2187, 23, 22, 128, 127, 251, 490, 17, 16, 250, 14, 13, 882, 155, 154, 159, 199, 201, 156, 199, 204,
  86, 85, 893, 86, 85, 250, 89, 88, 490, 927, 200, 199, 26, 25, 2187, 23, 22, 2187, 981, 1183, 740, 17, 16, 2187, 14, 13, 2187,
  155, 154, 2187, 2187, 17, 16, 2187, 14, 13, 927, 200, 156, 155, 154, 156, 155, 154, 159, 155, 154, 251, 490, 26, 25, 250, 23, 22,
  128, 127, 2187, 2187, 17, 16, 2187, 14, 13, 954, 227, 129, 128, 127, 129, 128, 127, 132, 128, 127, 251, 490, 26, 25, 250, 23, 22,
  491, 129, 974, 127, 17, 16, 978, 14, 13, 981, 26, 25, 26, 17, 16, 23, 14, 13, 990, 17, 16, 17, 14, 13, 14, 13, 22,
  612, 129, 2187, 127, 1093, 128, 2187, 132, 2187, 85, 85, 86, 85, 199, 86, 88, 88, 89, 85, 129, 86, 127, 127, 128, 88, 132, 89,
  639, 156, 2187, 154, 1120, 155, 2187, 159, 2187, 85, 85, 86, 85, 226, 86, 88, 88, 89, 85, 156, 86, 154, 154, 155, 88, 159, 89,
  1053, 129, 129, 127, 89, 88, 127, 86, 85, 990, 749, 2187, 267, 26, 25, 2187, 23, 22, 612, 129, 2187, 127, 17, 16, 2187, 14, 13,
  13, 13, 14, 13, 127, 14, 16, 16, 17, 13, 155, 14, 159, 1093, 1094, 16, 1096, 17, 22, 22, 23, 22, 1102, 23, 25, 25, 26,
  13, 13, 14, 13, 154, 14, 16, 16, 17, 13, 128, 14, 132, 1120, 1121, 16, 1123, 17, 22, 22, 23, 22, 1129, 23, 25, 25, 26,
  1134, 89, 88, 89, 86, 85, 86, 85, 166, 684, 201, 2187, 199, 26, 25, 2187, 23, 22, 981, 740, 2187, 258, 17, 16, 2187, 14, 13,
  13, 22, 14, 22, 199, 23, 16, 25, 17, 13, 13, 14, 13, 1174, 14, 16, 16, 17, 22, 155, 23, 159, 1183, 1184, 25, 1186, 26,
  13, 22, 14, 22, 226, 23, 16, 25, 17, 13, 13, 14, 13, 1201, 14, 16, 16, 17, 22, 128, 23, 132, 1210, 1211, 25, 1213, 26,
  251, 132, 1217, 1218, 17, 16, 127, 14, 13, 1224, 23, 22, 26, 17, 16, 23, 14, 13, 1233, 14, 13, 17, 16, 25, 14, 13, 16,
  369, 132, 2187, 2187, 129, 2187, 127, 1339, 128, 85, 88, 86, 85, 85, 86, 88, 199, 89, 88, 129, 89, 85, 129, 86, 127, 127, 128,
  396, 159, 2187, 2187, 156, 2187, 154, 1366, 155, 85, 88, 86, 85, 85, 86, 88, 226, 89, 88, 156, 89, 85, 156, 86, 154, 154, 155,
  1296, 129, 132, 127, 89, 88, 127, 86, 85, 1233, 749, 2187, 2187, 26, 25, 507, 23, 22, 369, 132, 2187, 2187, 17, 16, 127, 14, 13,
  13, 16, 14, 13, 13, 14, 16, 127, 17, 16, 155, 17, 13, 1336, 14, 156, 1339, 1340, 22, 25, 23, 22, 22, 23, 25, 1348, 26,
  13, 16, 14, 13, 13, 14, 16, 154, 17, 16, 128, 17, 13, 1363, 14, 129, 1366, 1367, 22, 25, 23, 22, 22, 23, 25, 1375, 26,
  1377, 86, 85, 89, 88, 169, 86, 85, 88, 441, 204, 2187, 2187, 26, 25, 199, 23, 22, 1224, 740, 2187, 2187, 17, 16, 498, 14, 13,
  16, 25, 17, 13, 22, 14, 25, 199, 26, 13, 16, 14, 13, 13, 14, 16, 1420, 17, 25, 155, 26, 22, 1426, 23, 156, 1429, 1430,
  16, 25, 17, 13, 22, 14, 25, 226, 26, 13, 16, 14, 13, 13, 14, 16, 1447, 17, 25, 128, 26, 22, 1453, 23, 129, 1456, 1457,
  1584, 128, 127, 16, 1462, 17, 13, 1465, 14, 22, 1468, 23, 16, 251, 17, 13, 491, 14, 13, 1477, 14, 13, 251, 14, 16, 491, 17,
  1584, 128, 127, 132, 2187, 369, 129, 2187, 612, 154, 2187, 155, 2187, 159, 169, 2187, 156, 166, 226, 2187, 227, 2187, 89, 88, 2187, 86, 85,
  1611, 155, 154, 159, 2187, 396, 156, 2187, 639, 127, 2187, 128, 2187, 132, 169, 2187, 129, 166, 199, 2187, 200, 2187, 89, 88, 2187, 86, 85,
  166, 1540, 167, 88, 251, 89, 85, 491, 86, 1719, 1477, 1823, 25, 2187, 26, 22, 2187, 23, 1584, 128, 127, 16, 2187, 17, 13, 2187, 14,
  226, 2187, 227, 2187, 26, 25, 2187, 23, 22, 154, 250, 155, 490, 17, 16, 250, 14, 13, 1584, 128, 127, 132, 228, 227, 129, 231, 227,
  199, 2187, 200, 2187, 26, 25, 2187, 23, 22, 127, 250, 128, 490, 17, 16, 250, 14, 13, 1611, 155, 154, 159, 201, 200, 156, 204, 200,
  85, 1621, 86, 85, 251, 86, 88, 491, 89, 1656, 200, 199, 25, 2187, 26, 22, 2187, 23, 1710, 1468, 1913, 16, 2187, 17, 13, 2187, 14,
  154, 2187, 155, 2187, 17, 16, 2187, 14, 13, 1656, 156, 199, 154, 156, 155, 154, 159, 155, 154, 250, 155, 490, 26, 25, 250, 23, 22,
  127, 2187, 128, 2187, 17, 16, 2187, 14, 13, 1683, 129, 226, 127, 129, 128, 127, 132, 128, 127, 250, 128, 490, 26, 25, 250, 23, 22,
  490, 1702, 129, 128, 17, 16, 1707, 14, 13, 1710, 26, 25, 25, 17, 16, 22, 14, 13, 1719, 17, 16, 16, 14, 13, 13, 23, 14,
  612, 2187, 129, 128, 127, 1823, 2187, 2187, 132, 85, 85, 86, 86, 85, 200, 88, 88, 89, 86, 85, 129, 127, 127, 128, 89, 88, 132,
  639, 2187, 156, 155, 154, 1850, 2187, 2187, 159, 85, 85, 86, 86, 85, 227, 88, 88, 89, 86, 85, 156, 154, 154, 155, 89, 88, 159,
  1782, 129, 129, 127, 89, 88, 128, 86, 85, 1719, 2187, 1477, 267, 26, 25, 2187, 23, 22, 612, 2187, 129, 128, 17, 16, 2187, 14, 13,
  13, 13, 14, 14, 13, 128, 16, 16, 17, 14, 13, 154, 159, 1822, 1823, 17, 16, 1826, 22, 22, 23, 23, 22, 1832, 25, 25, 26,
  13, 13, 14, 14, 13, 155, 16, 16, 17, 14, 13, 127, 132, 1849, 1850, 17, 16, 1853, 22, 22, 23, 23, 22, 1859, 25, 25, 26,
  1863, 89, 88, 88, 86, 85, 85, 167, 86, 684, 2187, 201, 200, 26, 25, 2187, 23, 22, 1710, 2187, 1468, 258, 17, 16, 2187, 14, 13,
  14, 13, 23, 23, 22, 200, 17, 16, 26, 13, 13, 14, 14, 13, 1904, 16, 16, 17, 23, 22, 154, 159, 1912, 1913, 26, 25, 1916,
  14, 13, 23, 23, 22, 227, 17, 16, 26, 13, 13, 14, 14, 13, 1931, 16, 16, 17, 23, 22, 127, 132, 1939, 1940, 26, 25, 1943,
  250, 1945, 132, 1947, 17, 16, 128, 14, 13, 1953, 23, 22, 25, 17, 16, 22, 14, 13, 1962, 14, 13, 16, 26, 17, 13, 17, 14,
  369, 2187, 132, 2187, 2187, 129, 128, 127, 2069, 86, 85, 89, 85, 85, 86, 89, 88, 200, 89, 88, 129, 86, 85, 129, 127, 127, 128,
  396, 2187, 159, 2187, 2187, 156, 155, 154, 2096, 86, 85, 89, 85, 85, 86, 89, 88, 227, 89, 88, 156, 86, 85, 156, 154, 154, 155,
  2025, 132, 129, 128, 89, 88, 127, 86, 85, 1962, 2187, 1477, 2187, 26, 25, 507, 23, 22, 369, 2187, 132, 2187, 17, 16, 128, 14, 13,
  14, 13, 17, 13, 13, 14, 17, 16, 128, 17, 16, 154, 14, 13, 2066, 156, 2068, 2069, 23, 22, 26, 22, 22, 23, 26, 25, 2078,
  14, 13, 17, 13, 13, 14, 17, 16, 155, 17, 16, 127, 14, 13, 2093, 129, 2095, 2096, 23, 22, 26, 22, 22, 23, 26, 25, 2105,
  2106, 86, 85, 88, 170, 89, 85, 89, 86, 441, 2187, 204, 2187, 26, 25, 200, 23, 22, 1953, 2187, 1468, 2187, 17, 16, 498, 14, 13,
  17, 16, 26, 14, 13, 23, 26, 25, 200, 14, 13, 17, 13, 13, 14, 17, 16, 2150, 26, 25, 154, 23, 22, 2156, 156, 2158, 2159,
  17, 16, 26, 14, 13, 23, 26, 25, 227, 14, 13, 17, 13, 13, 14, 17, 16, 2177, 26, 25, 127, 23, 22, 2183, 129, 2185, 2186
]

def checkNotUWitnesses : Nat → List Nat → Bool
  | 2187, [] => true
  | x, w :: ws =>
    let ok :=
      if testBitChunk chunksU x then w == 2187
      else testBitChunk chunksT0 w && testBitChunk chunksT0 (negSum7 w x)
    if ok then checkNotUWitnesses (x + 1) ws else false
  | _, _ => false

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem listFromChunks_eq_lits :
    listFromChunks chunksT0 = listT0Lit ∧
    listFromChunks chunksM = listMLit ∧
    listFromChunks chunksU = listULit ∧
    listFromChunks chunksEC = listECLit := by decide

/-- Exact `VecF3 7` membership predicates for `M` and `U`. -/
def InM7 (v : VecF3 7) : Prop := testBitChunk chunksM (encode7 v) = true
def InU7 (v : VecF3 7) : Prop := testBitChunk chunksU (encode7 v) = true

/-- Check pointwise predicate on all `idx ∈ [0, 2187)` via 27 × 81 blocks. -/
def allBlock81 (p : Nat → Bool) (base : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, k => p (base + k) && allBlock81 p base rem (k + 1)

def all2187 (p : Nat → Bool) : Bool :=
  (List.range 27).all (fun c => allBlock81 p (81 * c) 81 0)

/-- Fast kernel checker verifying `∀ a ∈ as, ∀ b ∈ full, testBitChunk chU (negSum7 a b) = false`. -/
def checkRowAvoids (chU : Chunks27) (a : Nat) : List Nat → Bool
  | [] => true
  | b :: bs => !testBitChunk chU (negSum7 a b) && checkRowAvoids chU a bs

def checkAllPairsAvoid (chU : Chunks27) (full : List Nat) : List Nat → Bool
  | [] => true
  | a :: as => checkRowAvoids chU a full && checkAllPairsAvoid chU full as

theorem checkRowAvoids_sound {chU : Chunks27} {a : Nat} : ∀ (bs : List Nat),
    checkRowAvoids chU a bs = true → ∀ b ∈ bs, testBitChunk chU (negSum7 a b) = false
  | [], _, _, hmem => by cases hmem
  | b0 :: bs, h, b, hmem => by
    unfold checkRowAvoids at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    cases hmem with
    | head => exact h.1
    | tail _ htl => exact checkRowAvoids_sound bs h.2 b htl

theorem checkAllPairsAvoid_sound {chU : Chunks27} {full : List Nat} : ∀ (as : List Nat),
    checkAllPairsAvoid chU full as = true → ∀ a ∈ as, ∀ b ∈ full, testBitChunk chU (negSum7 a b) = false
  | [], _, _, hmem, _, _ => by cases hmem
  | a0 :: as, h, a, hmem, b, hb => by
    unfold checkAllPairsAvoid at h
    simp only [Bool.and_eq_true] at h
    cases hmem with
    | head => exact checkRowAvoids_sound full h.1 b hb
    | tail _ htl => exact checkAllPairsAvoid_sound as h.2 a htl b hb

/-- Bridge: every `idx < 2187` with `testBitChunk ch idx = true` belongs to `listFromChunks ch`. -/
theorem mem_extractChunk81 {word base : Nat} : ∀ (rem k : Nat) (acc : List Nat) (idx : Nat),
    (idx ∈ acc ∨ (base + k ≤ idx ∧ idx < base + k + rem ∧ ((word / (2 ^ (idx - base))) % 2) == 1)) →
    idx ∈ extractChunk81 word base rem k acc
  | 0, k, acc, idx, h => by
    unfold extractChunk81
    rcases h with ha | ⟨h1, h2, _⟩
    · exact ha
    · omega
  | rem + 1, k, acc, idx, h => by
    unfold extractChunk81
    apply mem_extractChunk81 rem (k + 1)
    rcases h with ha | ⟨h1, h2, hbit⟩
    · left
      by_cases ht : (((word / (2 ^ k)) % 2) == 1) = true
      · simp only [ht, ↓reduceIte]; exact List.mem_cons_of_mem _ ha
      · simp only [ht]; exact ha
    · by_cases heq : idx = base + k
      · left; subst heq
        have hsub : base + k - base = k := by omega
        rw [hsub] at hbit
        simp only [hbit, ↓reduceIte]; exact List.mem_cons_self
      · right; exact ⟨by omega, by omega, hbit⟩

theorem mem_listFromChunks {ch : Chunks27} {idx : Nat} (hlt : idx < 2187)
    (hbit : testBitChunk ch idx = true) :
    idx ∈ listFromChunks ch := by
  unfold listFromChunks
  rw [List.mem_reverse]
  have hfold : ∀ (cs : List Nat) (acc : List Nat),
      (idx ∈ acc ∨ (idx / 81 ∈ cs ∧ testBitChunk ch idx = true)) →
      idx ∈ cs.foldl (fun a c => extractChunk81 (ch.get c) (81 * c) 81 0 a) acc := by
    intro cs
    induction cs with
    | nil => intro acc h; rcases h with ha | ⟨hm, _⟩; exact ha; cases hm
    | cons c cs ih =>
      intro acc h
      simp only [List.foldl_cons]
      apply ih
      rcases h with ha | ⟨hm, hb⟩
      · left; exact mem_extractChunk81 81 0 acc idx (Or.inl ha)
      · cases hm with
        | head =>
          left; apply mem_extractChunk81 81 0 acc idx
          right
          have hsub : idx - 81 * (idx / 81) = idx % 81 := by omega
          refine ⟨by omega, by omega, ?_⟩
          rw [hsub]; exact hb
        | tail _ htl => right; exact ⟨htl, hb⟩
  apply hfold (List.range 27) []
  right; exact ⟨List.mem_range.mpr (by omega), hbit⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
/-- **KERNEL VERIFICATION 1 (`alphabet_7d_sizes_and_disjointness`):**
    Directly from ZeHua Lu's 27 Appendix B Table 4 hex bitmasks:
    (1) `chunksM` equals `T_0 ∪ E ∪ C ∪ D_+ ∪ D_-` pointwise on all `2,187` points;
    (2) `chunksU` equals `F_3^7 \ (-T_0 - T_0)` bidirectionally on all `2,187` points:
        `∀ a ∈ T_0, ∀ b ∈ T_0, (-a - b) ∉ U` (via `checkAllPairsAvoid chunksU listT0Lit listT0Lit`)
        AND `∀ x ∉ U, ∃ a ∈ T_0, (-a - x) ∈ T_0` (via `checkNotUWitnesses 0 witNotU`);
    (3) `chunksEC` equals `E ∪ C` pointwise on all `2,187` points;
    (4) `|T_0| = 160`, `|M| = 182`, `|U| = 200`, `M ∩ U = ∅`, and `(-M - M) ∩ U = ∅`! -/
theorem alphabet_7d_sizes_and_disjointness :
    all2187 (fun x => testBitChunk chunksM x == (testBitChunk chunksT0 x || (x ∈ listAuxM))) = true ∧
    checkAllPairsAvoid chunksU listT0Lit listT0Lit = true ∧
    checkNotUWitnesses 0 witNotU = true ∧
    all2187 (fun x => testBitChunk chunksEC x == ((x ∈ listE) || (x ∈ listC))) = true ∧
    listT0Lit.length = 160 ∧ listMLit.length = 182 ∧ listULit.length = 200 ∧
    all2187 (fun x => !(testBitChunk chunksM x && testBitChunk chunksU x)) = true ∧
    checkAllPairsAvoid chunksU listMLit listMLit = true := by decide

/-- **THEOREM 3.1 (`alphabet_7d_axiom1_color_exclusion` — EXACT `F_3^7` AXIOM 1 PROOF):**
    For EVERY triple of vectors `a, b, c ∈ F_3^7` with `a ∈ M`, `b ∈ M`, `c ∈ U`,
    we have `a + b + c ≠ 0` in `F_3^7`! This machine-checks Axiom 1 of Definition 2.1 for
    ZeHua Lu's 7-dimensional alphabets with ZERO gaps! -/
theorem alphabet_7d_axiom1_color_exclusion (a b c : VecF3 7)
    (ha : InM7 a) (hb : InM7 b) (hc : InU7 c) : ¬ VecZeroSum a b c := by
  intro hsum
  have hna : encode7 a ∈ listMLit := by
    rw [← listFromChunks_eq_lits.2.1]; exact mem_listFromChunks (encode7_lt a) ha
  have hnb : encode7 b ∈ listMLit := by
    rw [← listFromChunks_eq_lits.2.1]; exact mem_listFromChunks (encode7_lt b) hb
  have havoid := checkAllPairsAvoid_sound listMLit alphabet_7d_sizes_and_disjointness.2.2.2.2.2.2.2.2
    (encode7 a) hna (encode7 b) hnb
  rw [← negSum7_of_zeroSum hsum] at havoid
  unfold InU7 at hc
  rw [hc] at havoid
  exact absurd havoid (by decide)

/-- Count proper lines `{a < b < c}` inside a sorted subset with chunked mask `chSet`, and degree of each point.
    Direct structural recursion (zero chained accumulator thunks; max kernel depth ≤ |xs| = 200!). -/
def countLinesFrom (chSet : Chunks27) (a : Nat) : List Nat → Nat
  | [] => 0
  | b :: bs =>
    if b < negSum7 a b && testBitChunk chSet (negSum7 a b) then
      1 + countLinesFrom chSet a bs
    else
      countLinesFrom chSet a bs

def countLines (chSet : Chunks27) : List Nat → Nat
  | [] => 0
  | a :: rest => countLinesFrom chSet a rest + countLines chSet rest

def degInSetAux (chSet : Chunks27) (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys =>
    if y != x && testBitChunk chSet (negSum7 x y) then
      1 + degInSetAux chSet x ys
    else
      degInSetAux chSet x ys

def degInSet (chSet : Chunks27) (xs : List Nat) (x : Nat) : Nat :=
  degInSetAux chSet x xs / 2

def fProjEC (idx : Nat) : Nat := ((idx / 3) % 3 + (idx / 729) % 3) % 3

def checkECRainbowRow (chEC : Chunks27) (a : Nat) : List Nat → Bool
  | [] => true
  | b :: bs =>
    let c := negSum7 a b
    if b < c && testBitChunk chEC c then
      let fa := fProjEC a; let fb := fProjEC b; let fc := fProjEC c
      if (a ∈ listC) && (b ∈ listC) && (c ∈ listC) && (fa != fb) && (fb != fc) && (fa != fc) then
        checkECRainbowRow chEC a bs
      else false
    else checkECRainbowRow chEC a bs

def checkECRainbow (chEC : Chunks27) : List Nat → Bool
  | [] => true
  | a :: rest =>
    if checkECRainbowRow chEC a rest then checkECRainbow chEC rest else false

/-- Single-pass collector over `listULit` returning `(deg0_count, deg10_list)` (max depth ≤ 400). -/
def scanUDegrees : List Nat → Nat × List Nat
  | [] => (0, [])
  | x :: xs =>
    let d := degInSet chunksU listULit x
    if d == 0 then
      let r := scanUDegrees xs; (r.1 + 1, r.2)
    else if d == 10 then
      let r := scanUDegrees xs; (r.1, x :: r.2)
    else
      scanUDegrees xs

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
/-- **THEOREM 3.2 (`alphabet_7d_internal_geometry` — Appendix B Items 1 & 3):**
    Machine-checks directly from Table 4:
    (1) `U` contains exactly `80` proper lines, `64` isolated points (degree `0`), and
        the exact `8` degree-`10` zero-color centers `[1007, 1034, 1247, 1274, 1735, 1762, 1975, 2002]`;
    (2) Zero fiber `E ∪ C` has `8` proper lines, all contained in `C`, every line maps surjectively
        onto `F_3` under `f(v) = v_1 + v_6`, and `C` splits into exact `(4, 4, 4)` fibers! -/
theorem alphabet_7d_internal_geometry :
    countLines chunksU listULit = 80 ∧
    scanUDegrees listULit = (64, [1007, 1034, 1247, 1274, 1735, 1762, 1975, 2002]) ∧
    countLines chunksEC listECLit = 8 ∧
    checkECRainbow chunksEC listECLit = true ∧
    (listC.filter (fun x => fProjEC x == 0)).length = 4 ∧
    (listC.filter (fun x => fProjEC x == 1)).length = 4 ∧
    (listC.filter (fun x => fProjEC x == 2)).length = 4 := by decide

/-! ## Section 4. Transfer-Matrix Perron Algebra, Cone-Exclusion & Round 9 Certificate -/

theorem rat_mul_le_of_nonneg_left {a b c : Rat} (hc : 0 ≤ c) (hab : a ≤ b) : c * a ≤ c * b := by
  have h : 0 ≤ c * (b - a) := Rat.mul_nonneg hc (by grind)
  grind

theorem rat_pow_pos {x : Rat} (hx : 0 < x) : ∀ n : Nat, 0 < x ^ n
  | 0 => by simp; decide
  | n + 1 => by rw [Rat.pow_succ]; exact Rat.mul_pos (rat_pow_pos hx n) hx

theorem rat_pow_ge_one {x : Rat} (hx : 1 ≤ x) : ∀ n : Nat, 1 ≤ x ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Rat.pow_succ]
    have ih := rat_pow_ge_one hx n
    have h1 : 1 * 1 ≤ x ^ n * x := by
      have ha := rat_mul_le_of_nonneg_left (show 0 ≤ x ^ n by grind) hx
      grind
    grind

theorem rat_pow_mul_distrib (x y : Rat) : ∀ n : Nat, (x * y) ^ n = x ^ n * y ^ n
  | 0 => by simp
  | n + 1 => by rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, rat_pow_mul_distrib x y n]; grind

theorem rat_pow_add_exp (x : Rat) (m : Nat) : ∀ n : Nat, x ^ (m + n) = x ^ m * x ^ n
  | 0 => by simp
  | n + 1 => by rw [Nat.add_succ, Rat.pow_succ, Rat.pow_succ, rat_pow_add_exp x m n]; grind

theorem rat_pow_mul_exp (x : Rat) (m : Nat) : ∀ n : Nat, (x ^ m) ^ n = x ^ (m * n)
  | 0 => by simp
  | n + 1 => by rw [Nat.mul_succ, Rat.pow_succ, rat_pow_add_exp, rat_pow_mul_exp x m n]

theorem rat_inv_pow (x : Rat) (hx : x ≠ 0) : ∀ n : Nat, (x ^ n) * (x⁻¹) ^ n = 1
  | 0 => by simp
  | n + 1 => by
    rw [Rat.pow_succ, Rat.pow_succ]
    have ih := rat_inv_pow x hx n
    have h1 := Rat.mul_inv_cancel x hx
    grind

/-- **THEOREM 4.1 ALGEBRAIC CORE (`cone_exclusion_tail_bound`):**
    For ANY finite list of record counts `(A, B)` and ANY `X > 0, Y > 0, t > 1`,
    the total weight `∑ X^A Y^B` over records inside ZeHua Lu's closed convex cone
    (`9 B ≤ 718 A ∧ 6 A ≤ 137 B`) is at least:
      `∑_{all} X^A Y^B - ∑_{all} (X t^{-718})^A (Y t^9)^B - ∑_{all} (X t^6)^A (Y t^{-137})^B`! -/
theorem cone_exclusion_tail_bound {X Y t : Rat} (hX : 0 < X) (hY : 0 < Y) (ht : 1 < t) :
    ∀ recs : List (Nat × Nat),
      let w0 := fun p : Nat × Nat => X ^ p.1 * Y ^ p.2
      let wM := fun p : Nat × Nat => (X * (t⁻¹) ^ 718) ^ p.1 * (Y * t ^ 9) ^ p.2
      let wP := fun p : Nat × Nat => (X * t ^ 6) ^ p.1 * (Y * (t⁻¹) ^ 137) ^ p.2
      let sumList := fun (f : Nat × Nat → Rat) (xs : List (Nat × Nat)) => xs.foldl (fun acc p => acc + f p) 0
      sumList w0 recs - sumList wM recs - sumList wP recs ≤
        sumList (fun p => if 9 * p.2 ≤ 718 * p.1 ∧ 6 * p.1 ≤ 137 * p.2 then w0 p else 0) recs := by
  have ht_pos : 0 < t := by grind
  have ht_ne : t ≠ 0 := by grind
  have hinv_pos : 0 < t⁻¹ := Rat.inv_pos.mpr ht_pos
  have hpoint : ∀ A B : Nat,
      X ^ A * Y ^ B - (X * (t⁻¹) ^ 718) ^ A * (Y * t ^ 9) ^ B - (X * t ^ 6) ^ A * (Y * (t⁻¹) ^ 137) ^ B ≤
        if 9 * B ≤ 718 * A ∧ 6 * A ≤ 137 * B then X ^ A * Y ^ B else 0 := by
    intro A B
    have hW0_pos : 0 < X ^ A * Y ^ B := Rat.mul_pos (rat_pow_pos hX A) (rat_pow_pos hY B)
    have hWM_nn : 0 ≤ (X * (t⁻¹) ^ 718) ^ A * (Y * t ^ 9) ^ B :=
      Rat.le_of_lt (Rat.mul_pos (rat_pow_pos (Rat.mul_pos hX (rat_pow_pos hinv_pos 718)) A)
                                (rat_pow_pos (Rat.mul_pos hY (rat_pow_pos ht_pos 9)) B))
    have hWP_nn : 0 ≤ (X * t ^ 6) ^ A * (Y * (t⁻¹) ^ 137) ^ B :=
      Rat.le_of_lt (Rat.mul_pos (rat_pow_pos (Rat.mul_pos hX (rat_pow_pos ht_pos 6)) A)
                                (rat_pow_pos (Rat.mul_pos hY (rat_pow_pos hinv_pos 137)) B))
    by_cases hcone : 9 * B ≤ 718 * A ∧ 6 * A ≤ 137 * B
    · simp only [hcone]; grind
    · simp only [hcone]
      by_cases h1 : 718 * A < 9 * B
      · have hWM_ge : X ^ A * Y ^ B ≤ (X * (t⁻¹) ^ 718) ^ A * (Y * t ^ 9) ^ B := by
          rw [rat_pow_mul_distrib, rat_pow_mul_distrib, rat_pow_mul_exp, rat_pow_mul_exp]
          have hdiff : 9 * B = 718 * A + (9 * B - 718 * A) := by omega
          rw [hdiff, rat_pow_add_exp]
          have hcancel := rat_inv_pow t ht_ne (718 * A)
          have hge1 := rat_pow_ge_one (Rat.le_of_lt ht) (9 * B - 718 * A)
          have hmul := rat_mul_le_of_nonneg_left (Rat.le_of_lt hW0_pos) hge1
          have heq : (X ^ A * (t⁻¹) ^ (718 * A)) * (Y ^ B * (t ^ (718 * A) * t ^ (9 * B - 718 * A))) =
              (X ^ A * Y ^ B) * t ^ (9 * B - 718 * A) := by grind
          rw [heq]; grind
        grind
      · have h2 : 137 * B < 6 * A := by omega
        have hWP_ge : X ^ A * Y ^ B ≤ (X * t ^ 6) ^ A * (Y * (t⁻¹) ^ 137) ^ B := by
          rw [rat_pow_mul_distrib, rat_pow_mul_distrib, rat_pow_mul_exp, rat_pow_mul_exp]
          have hdiff : 6 * A = 137 * B + (6 * A - 137 * B) := by omega
          rw [hdiff, rat_pow_add_exp]
          have hcancel := rat_inv_pow t ht_ne (137 * B)
          have hge1 := rat_pow_ge_one (Rat.le_of_lt ht) (6 * A - 137 * B)
          have hmul := rat_mul_le_of_nonneg_left (Rat.le_of_lt hW0_pos) hge1
          have heq : (X ^ A * (t ^ (137 * B) * t ^ (6 * A - 137 * B))) * (Y ^ B * (t⁻¹) ^ (137 * B)) =
              (X ^ A * Y ^ B) * t ^ (6 * A - 137 * B) := by grind
          rw [heq]; grind
        grind
  intro recs
  have haux : ∀ (xs : List (Nat × Nat)) (a0 aM aP aC : Rat),
      a0 - aM - aP ≤ aC →
      xs.foldl (fun acc p => acc + X ^ p.1 * Y ^ p.2) a0 -
      xs.foldl (fun acc p => acc + (X * (t⁻¹) ^ 718) ^ p.1 * (Y * t ^ 9) ^ p.2) aM -
      xs.foldl (fun acc p => acc + (X * t ^ 6) ^ p.1 * (Y * (t⁻¹) ^ 137) ^ p.2) aP ≤
      xs.foldl (fun acc p => acc + if 9 * p.2 ≤ 718 * p.1 ∧ 6 * p.1 ≤ 137 * p.2 then X ^ p.1 * Y ^ p.2 else 0) aC := by
    intro xs; induction xs with
    | nil => intro a0 aM aP aC h; exact h
    | cons p ps ih =>
      intro a0 aM aP aC h
      simp only [List.foldl_cons]
      apply ih
      have hp := hpoint p.1 p.2
      grind
  exact haux recs 0 0 0 0 (by grind)

/-- **PERRON UPPER BOUND SOUNDNESS (`perron_upper_cert_sound`):**
    If `J > u`, `J > x`, and `(J - u)(J - x) > v w`, then for EVERY `λ ≥ J`,
    the characteristic polynomial `det(λ I - Q) = (λ - u)(λ - x) - v w > 0`!
    Thus `J` strictly exceeds BOTH eigenvalues (and hence `ρ(Q)`) of `Q = [[u, v], [w, x]]`. -/
theorem perron_upper_cert_sound {u v w x J : Rat}
    (hu : u < J) (hx : x < J) (hdet : v * w < (J - u) * (J - x)) :
    ∀ lam : Rat, J ≤ lam → 0 < (lam - u) * (lam - x) - v * w := by
  intro lam hlam
  have h1 : (J - u) * (J - x) ≤ (lam - u) * (lam - x) := by
    have ha : 0 ≤ (lam - J) * (J - x) := Rat.mul_nonneg (by grind) (by grind)
    have hb : 0 ≤ (lam - u) * (lam - J) := Rat.mul_nonneg (by grind) (by grind)
    grind
  grind

/-- **PERRON EXACT FLOOR SOUNDNESS (`perron_floor_cert_sound`):**
    For a nonnegative `2×2` matrix `P = [[a, b], [c, d]]`, if:
    - `2 J ≤ a + d` OR `(2 J - a - d)^2 ≤ (a - d)^2 + 4 b c`, AND
    - `a + d < 2 (J + 1)` AND `(a - d)^2 + 4 b c < (2 (J + 1) - a - d)^2`,
    then `det(J I - P) ≤ 0` (so `J ≤ ρ(P)`) AND for ALL `λ ≥ J + 1`, `det(λ I - P) > 0`
    (so `ρ(P) < J + 1`, i.e., `J = ⌊ρ(P)⌋` EXACTLY)! -/
theorem perron_floor_cert_sound {a b c d J : Rat} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hlo : (2 * J - (a + d)) * (2 * J - (a + d)) ≤ (a - d) * (a - d) + 4 * b * c)
    (htr : a + d < 2 * (J + 1))
    (hhi : (a - d) * (a - d) + 4 * b * c < (2 * (J + 1) - (a + d)) * (2 * (J + 1) - (a + d))) :
    (J - a) * (J - d) - b * c ≤ 0 ∧
    (a < J + 1 ∧ d < J + 1 ∧ b * c < (J + 1 - a) * (J + 1 - d)) := by
  have hident : ∀ t : Rat, 4 * ((t - a) * (t - d) - b * c) =
      (2 * t - (a + d)) * (2 * t - (a + d)) - ((a - d) * (a - d) + 4 * b * c) := by
    intro t; grind
  have hdetJ : (J - a) * (J - d) - b * c ≤ 0 := by have := hident J; grind
  have hdetJ1 : b * c < (J + 1 - a) * (J + 1 - d) := by have := hident (J + 1); grind
  have hbc_nn : 0 ≤ b * c := Rat.mul_nonneg hb hc
  have hprod_pos : 0 < (J + 1 - a) * (J + 1 - d) := by grind
  have hsum_pos : 0 < (J + 1 - a) + (J + 1 - d) := by grind
  have ha_lt : a < J + 1 := by
    apply Classical.byContradiction; intro hge
    have hd_pos : 0 < J + 1 - d := by grind
    have hnp : (J + 1 - a) * (J + 1 - d) ≤ 0 := by
      have := Rat.mul_nonneg (show 0 ≤ a - (J + 1) by grind) (Rat.le_of_lt hd_pos); grind
    grind
  have hd_lt : d < J + 1 := by
    apply Classical.byContradiction; intro hge
    have hnp : (J + 1 - a) * (J + 1 - d) ≤ 0 := by
      have := Rat.mul_nonneg (show 0 ≤ J + 1 - a by grind) (show 0 ≤ d - (J + 1) by grind); grind
    grind
  exact ⟨hdetJ, ha_lt, hd_lt, hdetJ1⟩

/-- **EQ. (A.1) CHARACTERISTIC POLYNOMIAL BRIDGE (`eqA1_charpoly_iff`):**
    For ZeHua Lu's grouped-node transfer matrix `K_b(u) = β [[η u, η], [B, 0]]`,
    `det(h I - K_b(u)) < 0 ↔ h^2 < β η u h + β^2 η B`! -/
theorem eqA1_charpoly_iff (β η B u h : Rat) :
    (h - β * η * u) * h - (β * η) * (β * B) < 0 ↔ h * h < β * η * u * h + β * β * η * B := by
  grind

/-! ### Exact Round 9 Integer Matrices, Perron Dominance & 1000-th Power Bracket Eq. (A.6) -/

-- ZeHua Lu Appendix A.4 Round 9 exact integer matrices (scale S = 10^28, f = 5573/2500 = 2.2292):
def P0_a : Int := 3883434916318410976492736782
def P0_b : Int := 5941763549053755133445913374
def P0_c : Int := 4016360405175069604838470943
def P0_d : Int := 6145925632713824607452932023

def P1_u : Int := 3675111538177422381906390254
def P1_v : Int := 5624569415153833293664040644
def P1_w : Int := 3796727775758173753987808316
def P1_x : Int := 5811434909041351886978678470

def P2_u : Int := 3863371480567745730128681998
def P2_v : Int := 5910846959000521536454774218
def P2_w : Int := 3996202103131144563146837979
def P2_x : Int := 6114852651846792501758843116

def J0_round9 : Int := 10029057595358243801843755621
def J1_round9 : Int :=  9486260500781793939302943942
def J2_round9 : Int :=  9977922637375534216990157351

def certS : Nat := 10000000000000000000000000000 -- 10^28
def certG : Nat :=     1000000000000000000000000 -- 10^24
def certU : Nat :=     2229206468135675727981404 -- 24-decimal lower bound

/-- **THEOREM 4.2 (`round9_perron_floors_and_tail_dominance`):**
    Exact integer verification of ZeHua Lu's Appendix A.4 Round 9 matrices:
    (1) `J0 = 10029057595358243801843755621` is the EXACT floor `⌊ρ(P_0)⌋`;
    (2) `J1 = 9486260500781793939302943942` is the EXACT floor `⌊ρ(P_1)⌋`;
    (3) `J2 = 9977922637375534216990157351` is the EXACT floor `⌊ρ(P_2)⌋`;
    (4) `J0` STRICTLY dominates BOTH tilted tail matrices `P_1` and `P_2`:
        `J0 > max(u, x)` and `(J0 - u)(J0 - x) > v w`! -/
theorem round9_perron_floors_and_tail_dominance :
    ((2 * J0_round9 - (P0_a + P0_d)) * (2 * J0_round9 - (P0_a + P0_d)) ≤
      (P0_a - P0_d) * (P0_a - P0_d) + 4 * P0_b * P0_c ∧
     P0_a + P0_d < 2 * (J0_round9 + 1) ∧
     (P0_a - P0_d) * (P0_a - P0_d) + 4 * P0_b * P0_c <
      (2 * (J0_round9 + 1) - (P0_a + P0_d)) * (2 * (J0_round9 + 1) - (P0_a + P0_d))) ∧
    ((2 * J1_round9 - (P1_u + P1_x)) * (2 * J1_round9 - (P1_u + P1_x)) ≤
      (P1_u - P1_x) * (P1_u - P1_x) + 4 * P1_v * P1_w ∧
     P1_u + P1_x < 2 * (J1_round9 + 1) ∧
     (P1_u - P1_x) * (P1_u - P1_x) + 4 * P1_v * P1_w <
      (2 * (J1_round9 + 1) - (P1_u + P1_x)) * (2 * (J1_round9 + 1) - (P1_u + P1_x))) ∧
    ((2 * J2_round9 - (P2_u + P2_x)) * (2 * J2_round9 - (P2_u + P2_x)) ≤
      (P2_u - P2_x) * (P2_u - P2_x) + 4 * P2_v * P2_w ∧
     P2_u + P2_x < 2 * (J2_round9 + 1) ∧
     (P2_u - P2_x) * (P2_u - P2_x) + 4 * P2_v * P2_w <
      (2 * (J2_round9 + 1) - (P2_u + P2_x)) * (2 * (J2_round9 + 1) - (P2_u + P2_x))) ∧
    (P1_u < J0_round9 ∧ P1_x < J0_round9 ∧ P1_v * P1_w < (J0_round9 - P1_u) * (J0_round9 - P1_x)) ∧
    (P2_u < J0_round9 ∧ P2_x < J0_round9 ∧ P2_v * P2_w < (J0_round9 - P2_u) * (J0_round9 - P2_x)) := by
  decide

/-- **THEOREM 4.3 (`round9_tail_eigenvalues_strictly_below_J0`):**
    Lifts the exact integer Round 9 checks through `perron_upper_cert_sound` and
    `perron_floor_cert_sound` to universal rational spectral dominance for ALL `λ ≥ J0`! -/
theorem round9_tail_eigenvalues_strictly_below_J0 :
    ((J0_round9 : Rat) - (P0_a : Rat)) * ((J0_round9 : Rat) - (P0_d : Rat)) - (P0_b : Rat) * (P0_c : Rat) ≤ 0 ∧
    (∀ lam : Rat, (J0_round9 : Rat) ≤ lam →
      0 < (lam - (P1_u : Rat)) * (lam - (P1_x : Rat)) - (P1_v : Rat) * (P1_w : Rat)) ∧
    (∀ lam : Rat, (J0_round9 : Rat) ≤ lam →
      0 < (lam - (P2_u : Rat)) * (lam - (P2_x : Rat)) - (P2_v : Rat) * (P2_w : Rat)) := by
  have h := round9_perron_floors_and_tail_dominance
  refine ⟨?_, ?_, ?_⟩
  · have hP0 := perron_floor_cert_sound (a := (P0_a : Rat)) (b := (P0_b : Rat)) (c := (P0_c : Rat))
      (d := (P0_d : Rat)) (J := (J0_round9 : Rat)) (by decide) (by decide)
      (by exact_mod_cast h.1.1) (by exact_mod_cast h.1.2.1) (by exact_mod_cast h.1.2.2)
    exact hP0.1
  · exact perron_upper_cert_sound (by exact_mod_cast h.2.2.2.1.1)
      (by exact_mod_cast h.2.2.2.1.2.1) (by exact_mod_cast h.2.2.2.1.2.2)
  · exact perron_upper_cert_sound (by exact_mod_cast h.2.2.2.2.1)
      (by exact_mod_cast h.2.2.2.2.2.1) (by exact_mod_cast h.2.2.2.2.2.2)

/-- **THEOREM 4.4 (`round9_lambda_exact_1000th_power_bracket` — Eq. A.6):**
    Machine-checks ZeHua Lu's exact 1000-th power integer bracket:
      `10^28 * (2500 * 2229206468135675727981404)^1000 < J0 * (5573 * 10^24)^1000
       < 10^28 * (2500 * 2229206468135675727981405)^1000`,
    certifying **`2.229206468135675727981404 < (5573/2500) * (J0 / 10^28)^{1/1000} < 2.229206468135675727981405`**
    and hence Theorem 1.1 (`Λ > 2.229206468135675727981404`)! -/
theorem round9_lambda_exact_1000th_power_bracket :
    certS * (2500 * certU) ^ 1000 < J0_round9.toNat * (5573 * certG) ^ 1000 ∧
    J0_round9.toNat * (5573 * certG) ^ 1000 < certS * (2500 * (certU + 1)) ^ 1000 := by
  have hchk :
      certS * powSqFuel 10 (2500 * certU) 1000 < J0_round9.toNat * powSqFuel 10 (5573 * certG) 1000 ∧
      J0_round9.toNat * powSqFuel 10 (5573 * certG) 1000 < certS * powSqFuel 10 (2500 * (certU + 1)) 1000 := by
    decide
  rw [powSqFuel_eq 10 _ 1000 (by decide), powSqFuel_eq 10 _ 1000 (by decide),
      powSqFuel_eq 10 _ 1000 (by decide)] at hchk
  exact hchk

/-- **THEOREM 4.5 (`table2_safe_witnesses_eqA1`):**
    Exact integer verification of ALL FOUR Eq. (A.1) inequalities (`b ∈ {252, 641, 144, 182}`)
    using ZeHua Lu's published Table 2 floored grouped-node acceptance lower bounds `(η_b, B_b)`
    and certified 12-digit safe lower rational witnesses `(s', v', p', q')` (`s' = 501966464919/5·10^{11}`,
    `v' = 500769239249/5·10^{11}`, `p' = 503486558441/5·10^{11}`, `q' = 1005411771787/10^{12}`)! -/
theorem table2_safe_witnesses_eqA1 :
    let zN : Nat := certU; let zD : Nat := certG
    let etaN : Nat := 313436531305; let rD : Nat := 1000000000000
    let B252 : Nat := 327984670844; let B641 : Nat := 327904358794
    let B144 : Nat := 328092514121; let B182 : Nat := 328035264355; let B183 : Nat := 328032524173
    let sN : Nat := 501966464919; let sD : Nat := 500000000000
    let vN : Nat := 500769239249; let vD : Nat := 500000000000
    let pN : Nat := 503486558441; let pD : Nat := 500000000000
    let qN : Nat := 1005411771787; let qD : Nat := 1000000000000
    -- (1) b = 252 (11-spoke star): s^{502} < (z/3) eta (251/22) s^{251} + (z/3)^2 eta B252
    let s251N := powSqFuel 8 sN 251; let s251D := powSqFuel 8 sD 251
    let ok1 := decide (
      198 * zD * zD * rD * rD * s251N * s251N <
        66 * zN * zD * rD * etaN * 251 * s251N * s251D +
        22 * zN * zN * etaN * B252 * s251D * s251D)
    -- (2) b = 641 (second-level fiber): D = (12 sD + 44 sN)/sD, v^{1280} < (z/3) eta (640/D) v^{640} + (z/3)^2 eta B641
    let dN := 12 * sD + 44 * sN; let dD := sD
    let v640N := powSqFuel 10 vN 640; let v640D := powSqFuel 10 vD 640
    let ok2 := decide (
      9 * zD * zD * rD * rD * dN * v640N * v640N <
        3 * zN * zD * rD * etaN * 640 * dD * v640N * v640D +
        zN * zN * etaN * B641 * dN * v640D * v640D)
    -- (3) b = 144 (Ray 1): N = 48 + 2 D v = nN / nD, x = (4 + 4z)/N = xN / xD, u1 = 137 x + 6/16 = u1N / u1D
    let nN := 48 * dD * vD + 2 * dN * vN; let nD := dD * vD
    let xN := 4 * (zD + zN) * nD; let xD := zD * nN
    let u1N := 137 * 8 * xN + 3 * xD; let u1D := 8 * xD
    let h1N := powSqFuel 8 pN 137 * powSqFuel 4 qN 6
    let h1D := powSqFuel 8 pD 137 * powSqFuel 4 qD 6
    let ok3 := decide (
      9 * zD * zD * rD * rD * u1D * h1N * h1N <
        3 * zN * zD * rD * etaN * u1N * h1N * h1D +
        zN * zN * etaN * B144 * u1D * h1D * h1D)
    -- (4) b = 182 (Ray 2): U0 = (z/3) eta (3x + 180/16) = u0N / u0D, R0 = (z/3) B183 / U0 = r0N / r0D
    let a183N := 12 * xN + 45 * xD; let a183D := 4 * xD
    let u0N := zN * etaN * a183N; let u0D := 3 * zD * rD * a183D
    let r0N := zN * B183 * u0D; let r0D := 3 * zD * rD * u0N
    let u2N := 3 * 8 * r0N + 89 * r0D; let u2D := 8 * r0D
    let h2N := powSqFuel 4 pN 9 * powSqFuel 10 qN 718 * u0D * u0D * u0D
    let h2D := powSqFuel 4 pD 9 * powSqFuel 10 qD 718 * u0N * u0N * u0N
    let ok4 := decide (
      9 * zD * zD * rD * rD * u2D * h2N * h2N <
        3 * zN * zD * rD * etaN * u2N * h2N * h2D +
        zN * zN * etaN * B182 * u2D * h2D * h2D)
    ok1 = true ∧ ok2 = true ∧ ok3 = true ∧ ok4 = true := by
  decide

/-! ## Section 5. Concrete Negative Sharpness & Non-Vacuity Controls -/

/-- **NEGATIVE CONTROL 1 (`sharpness_control_lambda_upper_fails`):**
    Claiming the 24th decimal digit `+1` (`2.229206468135675727981405`) FAILS Eq. (A.6)! -/
theorem sharpness_control_lambda_upper_fails :
    ¬ (certS * (2500 * (certU + 1)) ^ 1000 < J0_round9.toNat * (5573 * certG) ^ 1000) := by
  have h := round9_lambda_exact_1000th_power_bracket.2
  omega

/-- **NEGATIVE CONTROL 2 (`sharpness_control_tail_dominance_fails_at_J2`):**
    At `J2 = ⌊ρ(P_2)⌋ = 9977922637375534216990157351`, the strict tail-dominance test
    `(J - P_2.00)(J - P_2.11) > P_2.01 * P_2.10` FAILS (confirming non-vacuity)! -/
theorem sharpness_control_tail_dominance_fails_at_J2 :
    ¬ (P2_v * P2_w < (J2_round9 - P2_u) * (J2_round9 - P2_x)) := by
  decide

/-- **NEGATIVE CONTROL 3 (`sharpness_control_U_contains_collinear_triple`):**
    Explicitly exhibits three distinct points in `U` (`277, 1007, 1734`) whose vectors sum to `0`
    in `F_3^7`, proving `U` is NOT a cap set and cross-layer grouped-node filling is essential! -/
theorem sharpness_control_U_contains_collinear_triple :
    let v1 : VecF3 7 := fun i => match i.val with
      | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩
      | 3 => ⟨1, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩
    let v2 : VecF3 7 := fun i => match i.val with
      | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩
      | 3 => ⟨1, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨1, by decide⟩
    let v3 : VecF3 7 := fun i => match i.val with
      | 0 => ⟨0, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩
      | 3 => ⟨1, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨2, by decide⟩
    encode7 v1 = 277 ∧ encode7 v2 = 1007 ∧ encode7 v3 = 1734 ∧
    InU7 v1 ∧ InU7 v2 ∧ InU7 v3 ∧ v1 ≠ v2 ∧ VecZeroSum v1 v2 v3 := by
  refine ⟨by decide, by decide, by decide,
          by unfold InU7; decide, by unfold InU7; decide, by unfold InU7; decide, ?_, ?_⟩
  · intro h; have := congrFun h ⟨0, by decide⟩; exact absurd this (by decide)
  · funext i; apply Fin.ext
    rcases i with ⟨v, hv⟩
    unfold vecAdd vecZero f3Add f3Zero; dsimp only
    match v, hv with
    | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
    | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl

end ZeHuaLuCapSetCert
