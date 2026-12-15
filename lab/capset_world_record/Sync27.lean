module

@[expose] public section

/-!
# Asymmetric 27-Step Closed-Walk Synchronization (`t₁ = 13`, `t₂ = 14`, `dim = 964`)

Zero-Mathlib, strictly constructive (`[propext, Quot.sound]`) Lean 4.36.0 proof that for our
asymmetric 27-step closed-walk architecture (`13` forward steps followed by `14` reversed steps,
with globally optimized boundary score vectors shifted by `+20` into `Nat`), any compatible triple
of accepted closed walks of length `27` must be identical at every step.
-/

namespace CapSetWorldRecord.Sync27

def alphabet : List Nat :=
  [18, 29, 39, 46, 57, 75, 78, 85, 99, 109, 116, 120, 135, 139,
   156, 170, 173, 177, 180, 198, 205, 209, 216, 226, 229, 233, 236]

def src0 (r : Nat) : Nat := r % 2
def dst0 (r : Nat) : Nat := 1 - (r / 2) % 2
def bit (r i : Nat) : Nat := (r >>> i) &&& 1
def marks (r : Nat) : Nat := bit r 2 + bit r 3 + bit r 5 + bit r 6 + bit r 7

def atomClass (r : Nat) : Nat :=
  match 1000 * src0 r + 100 * dst0 r + 10 * marks r + (1 - bit r 4) with
  | 0 => 0
  | 31 => 1
  | 130 => 2
  | 1021 => 3
  | 1120 => 4
  | 1141 => 5
  | _ => 6

def src (half : Bool) (r : Nat) : Nat :=
  if !half then r % 2 else (r / 2) % 2

def dst (half : Bool) (r : Nat) : Nat :=
  if !half then 1 - (r / 2) % 2 else 1 - r % 2

def sc1_0 (r : Nat) : Nat := match atomClass r with | 0 => 12 | 1 => 12 | 2 => 30 | 3 => 18 | 4 => 36 | 5 => 36 | _ => 20
def sc1_1 (r : Nat) : Nat := match atomClass r with | 0 => 20 | 1 => 26 | 2 => 25 | 3 => 21 | 4 => 20 | 5 => 14 | _ => 20
def vc1_0 (r : Nat) : Nat := match atomClass r with | 0 => 10 | 1 => 8 | 2 => 32 | 3 => 19 | 4 => 39 | 5 => 43 | _ => 20
def vc1_L (r : Nat) : Nat := match atomClass r with | 0 => 20 | 1 => 26 | 2 => 25 | 3 => 21 | 4 => 20 | 5 => 14 | _ => 20

def sc2_0 (r : Nat) : Nat := match atomClass r with | 0 => 20 | 1 => 26 | 2 => 22 | 3 => 24 | 4 => 20 | 5 => 14 | _ => 20
def sc2_1 (r : Nat) : Nat := match atomClass r with | 0 => 12 | 1 => 12 | 2 => 22 | 3 => 26 | 4 => 36 | 5 => 36 | _ => 20
def vc2_0 (r : Nat) : Nat := match atomClass r with | 0 => 11 | 1 => 23 | 2 => 29 | 3 => 18 | 4 => 24 | 5 => 12 | _ => 20
def vc2_L (r : Nat) : Nat := match atomClass r with | 0 => 12 | 1 => 12 | 2 => 22 | 3 => 26 | 4 => 35 | 5 => 36 | _ => 20

def stepScore1 (pos : Nat) (r : Nat) : Nat :=
  if pos == 0 then vc1_0 r
  else if pos < 13 then sc1_0 r
  else if pos == 26 then vc1_L r
  else sc1_1 r

def stepScore2 (pos : Nat) (r : Nat) : Nat :=
  if pos == 0 then vc2_0 r
  else if pos < 13 then sc2_0 r
  else if pos == 26 then vc2_L r
  else sc2_1 r

def halfOf (pos : Nat) : Bool := decide (pos >= 13)

structure Triple where
  x : Nat
  y : Nat
  z : Nat

def total (f : Nat → Nat) (t : Triple) : Nat := f t.x + f t.y + f t.z

/-- Mask `252 = 0b11111100` checks bits 2..7 for having no coordinate with exactly two 1s. -/
def conflicts (t : Triple) : Nat :=
  (((t.x ^^^ t.y) &&& t.z) ||| ((t.y ^^^ t.z) &&& t.x)) &&& 252

def good (t : Triple) : Prop :=
  t.x ∈ alphabet ∧ t.y ∈ alphabet ∧ t.z ∈ alphabet ∧ conflicts t = 0

def same (t : Triple) : Prop := t.x = t.y ∧ t.y = t.z
def unblocked (t : Triple) : Prop := t.x ≠ 236 ∧ t.y ≠ 236 ∧ t.z ≠ 236

def lawsHalf (half : Bool) (t : Triple) : Prop :=
  (total (src half) t = 1 → total (dst half) t = 1 ∧ unblocked t ∧
    (if !half then total sc1_0 t ≤ 60 ∧ total vc1_0 t ≤ 59
     else total sc1_1 t ≤ 60 ∧ total vc1_L t ≤ 60)) ∧
  (total (dst half) t = 2 → total (src half) t = 2 ∧ unblocked t ∧
    (if !half then total sc2_0 t ≤ 60 ∧ total vc2_0 t ≤ 59
     else total sc2_1 t ≤ 60 ∧ total vc2_L t ≤ 60)) ∧
  (total (src half) t ≠ 2 → total (dst half) t ≠ 1 → same t)

def testBothB (x y z : Nat) : Bool :=
  if ((((x ^^^ y) &&& z) ||| ((y ^^^ z) &&& x)) &&& 252) != 0 then true
  else
    let s0 := src false x + src false y + src false z
    let d0 := dst false x + dst false y + dst false z
    let s1 := src true x + src true y + src true z
    let d1 := dst true x + dst true y + dst true z
    let unb := x != 236 && y != 236 && z != 236
    let h0_1 := if s0 == 1 then d0 == 1 && unb && sc1_0 x + sc1_0 y + sc1_0 z <= 60 && vc1_0 x + vc1_0 y + vc1_0 z <= 59 else true
    let h0_2 := if d0 == 2 then s0 == 2 && unb && sc2_0 x + sc2_0 y + sc2_0 z <= 60 && vc2_0 x + vc2_0 y + vc2_0 z <= 59 else true
    let h0_3 := if s0 != 2 && d0 != 1 then x == y && y == z else true
    let h1_1 := if s1 == 1 then d1 == 1 && unb && sc1_1 x + sc1_1 y + sc1_1 z <= 60 && vc1_L x + vc1_L y + vc1_L z <= 60 else true
    let h1_2 := if d1 == 2 then s1 == 2 && unb && sc2_1 x + sc2_1 y + sc2_1 z <= 60 && vc2_L x + vc2_L y + vc2_L z <= 60 else true
    let h1_3 := if s1 != 2 && d1 != 1 then x == y && y == z else true
    h0_1 && h0_2 && h0_3 && h1_1 && h1_2 && h1_3

theorem testBothB_sound (half : Bool) (t : Triple) (hc : conflicts t = 0)
    (ht : testBothB t.x t.y t.z = true) : lawsHalf half t := by
  unfold testBothB at ht
  have hcf : (((((t.x ^^^ t.y) &&& t.z) ||| ((t.y ^^^ t.z) &&& t.x)) &&& 252) != 0) = false := by
    unfold conflicts at hc; rw [hc]; rfl
  rw [hcf] at ht
  simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true] at ht
  obtain ⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h11⟩, h12⟩, h13⟩ := ht
  cases half
  · refine ⟨?_, ?_, ?_⟩
    · intro hs
      have hsb : (src false t.x + src false t.y + src false t.z == 1) = true := by
        unfold total at hs; rw [hs]; rfl
      rw [hsb] at h01
      simp only [ite_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at h01
      exact ⟨h01.1.1.1, ⟨h01.1.1.2.1.1, h01.1.1.2.1.2, h01.1.1.2.2⟩, h01.1.2, h01.2⟩
    · intro hd
      have hdb : (dst false t.x + dst false t.y + dst false t.z == 2) = true := by
        unfold total at hd; rw [hd]; rfl
      rw [hdb] at h02
      simp only [ite_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at h02
      exact ⟨h02.1.1.1, ⟨h02.1.1.2.1.1, h02.1.1.2.1.2, h02.1.1.2.2⟩, h02.1.2, h02.2⟩
    · intro hs2 hd1
      have hsb : (src false t.x + src false t.y + src false t.z != 2) = true := by
        unfold total at hs2; exact bne_iff_ne.mpr hs2
      have hdb : (dst false t.x + dst false t.y + dst false t.z != 1) = true := by
        unfold total at hd1; exact bne_iff_ne.mpr hd1
      rw [hsb, hdb] at h03
      simp only [and_self, ite_true, Bool.and_eq_true, beq_iff_eq] at h03
      exact h03
  · refine ⟨?_, ?_, ?_⟩
    · intro hs
      have hsb : (src true t.x + src true t.y + src true t.z == 1) = true := by
        unfold total at hs; rw [hs]; rfl
      rw [hsb] at h11
      simp only [ite_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at h11
      exact ⟨h11.1.1.1, ⟨h11.1.1.2.1.1, h11.1.1.2.1.2, h11.1.1.2.2⟩, h11.1.2, h11.2⟩
    · intro hd
      have hdb : (dst true t.x + dst true t.y + dst true t.z == 2) = true := by
        unfold total at hd; rw [hd]; rfl
      rw [hdb] at h12
      simp only [ite_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at h12
      exact ⟨h12.1.1.1, ⟨h12.1.1.2.1.1, h12.1.1.2.1.2, h12.1.1.2.2⟩, h12.1.2, h12.2⟩
    · intro hs2 hd1
      have hsb : (src true t.x + src true t.y + src true t.z != 2) = true := by
        unfold total at hs2; exact bne_iff_ne.mpr hs2
      have hdb : (dst true t.x + dst true t.y + dst true t.z != 1) = true := by
        unfold total at hd1; exact bne_iff_ne.mpr hd1
      rw [hsb, hdb] at h13
      simp only [and_self, ite_true, Bool.and_eq_true, beq_iff_eq] at h13
      exact h13

set_option maxRecDepth 10000
set_option maxHeartbeats 20000000

theorem rowTable :
    (alphabet.all fun x => alphabet.all fun y => alphabet.all (testBothB x y)) = true := by
  decide +kernel

theorem localLaws (half : Bool) (t : Triple) (h : good t) : lawsHalf half t := by
  obtain ⟨hx, hy, hz, hc⟩ := h
  have ht := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp rowTable t.x hx) t.y hy) t.z hz
  exact testBothB_sound half t hc ht

def chain (b : Nat) : Nat → List Triple → Nat → Prop
  | _, [], a => a = b
  | pos, t :: ts, a =>
      good t ∧ total (src (halfOf pos)) t = a ∧
      chain b (pos + 1) ts (total (dst (halfOf pos)) t)

def sumScore1 (p : Triple → Nat) : Nat → List Triple → Nat
  | _, [] => 0
  | pos, t :: ts => stepScore1 pos (p t) + sumScore1 p (pos + 1) ts

def sumScore2 (p : Triple → Nat) : Nat → List Triple → Nat
  | _, [] => 0
  | pos, t :: ts => stepScore2 pos (p t) + sumScore2 p (pos + 1) ts

def accepted (p : Triple → Nat) (ts : List Triple) : Prop :=
  (∃ t ∈ ts, p t = 236) ∨ (540 ≤ sumScore1 p 0 ts ∧ 540 ≤ sumScore2 p 0 ts)

def free (ts : List Triple) : Prop := ∀ t ∈ ts, unblocked t

theorem consFree {t : Triple} {ts : List Triple} (h : unblocked t) (hs : free ts) :
    free (t :: ts) := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · exact h
  · exact hs u hu

theorem stepScore1_bound (pos : Nat) (t : Triple) (h : good t)
    (hs : total (src (halfOf pos)) t = 1) :
    total (dst (halfOf pos)) t = 1 ∧ unblocked t ∧
    total (stepScore1 pos) t ≤ if pos = 0 then 59 else 60 := by
  have hl := (localLaws (halfOf pos) t h).1 hs
  obtain ⟨hd, hu, hsc⟩ := hl
  refine ⟨hd, hu, ?_⟩
  by_cases h0 : pos = 0
  · subst h0
    have hf : halfOf 0 = false := rfl
    rw [hf] at hsc
    simp only [stepScore1, total, beq_self_eq_true, ite_true] at *
    exact hsc.2
  · by_cases h13 : pos < 13
    · have hf : halfOf pos = false := by unfold halfOf; exact decide_eq_false (by omega)
      rw [hf] at hsc
      have h0b : (pos == 0) = false := beq_false_of_ne h0
      simp only [stepScore1, total, h0b, h13, h0, Bool.false_eq_true, ite_false, ite_true] at *
      exact hsc.1
    · have ht : halfOf pos = true := by unfold halfOf; exact decide_eq_true (by omega)
      rw [ht] at hsc
      have h0b : (pos == 0) = false := beq_false_of_ne h0
      by_cases h26 : pos = 26
      · subst h26
        simp only [stepScore1, total, h0b, h13, h0, beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true] at *
        exact hsc.2
      · have h26b : (pos == 26) = false := beq_false_of_ne h26
        simp only [stepScore1, total, h0b, h13, h0, h26b, Bool.false_eq_true, ite_false] at *
        exact hsc.1

theorem stepScore2_bound (pos : Nat) (t : Triple) (h : good t)
    (hd : total (dst (halfOf pos)) t = 2) :
    total (src (halfOf pos)) t = 2 ∧ unblocked t ∧
    total (stepScore2 pos) t ≤ if pos = 0 then 59 else 60 := by
  have hl := (localLaws (halfOf pos) t h).2.1 hd
  obtain ⟨hs, hu, hsc⟩ := hl
  refine ⟨hs, hu, ?_⟩
  by_cases h0 : pos = 0
  · subst h0
    have hf : halfOf 0 = false := rfl
    rw [hf] at hsc
    simp only [stepScore2, total, beq_self_eq_true, ite_true] at *
    exact hsc.2
  · by_cases h13 : pos < 13
    · have hf : halfOf pos = false := by unfold halfOf; exact decide_eq_false (by omega)
      rw [hf] at hsc
      have h0b : (pos == 0) = false := beq_false_of_ne h0
      simp only [stepScore2, total, h0b, h13, h0, Bool.false_eq_true, ite_false, ite_true] at *
      exact hsc.1
    · have ht : halfOf pos = true := by unfold halfOf; exact decide_eq_true (by omega)
      rw [ht] at hsc
      have h0b : (pos == 0) = false := beq_false_of_ne h0
      by_cases h26 : pos = 26
      · subst h26
        simp only [stepScore2, total, h0b, h13, h0, beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true] at *
        exact hsc.2
      · have h26b : (pos == 26) = false := beq_false_of_ne h26
        simp only [stepScore2, total, h0b, h13, h0, h26b, Bool.false_eq_true, ite_false] at *
        exact hsc.1

theorem ones {pos a b : Nat} {ts : List Triple} (h : chain b pos ts a) (ha : a = 1) :
    b = 1 ∧ free ts ∧
    sumScore1 Triple.x pos ts + sumScore1 Triple.y pos ts + sumScore1 Triple.z pos ts ≤
      60 * ts.length - (if pos = 0 ∧ ts ≠ [] then 1 else 0) := by
  induction ts generalizing pos a with
  | nil =>
    change a = b at h
    refine ⟨h.symm.trans ha, (by intro t ht; cases ht), ?_⟩
    simp [sumScore1]
  | cons t ts ih =>
    obtain ⟨hg, hs, ht⟩ := h
    obtain ⟨hd, hu, hsc⟩ := stepScore1_bound pos t hg (hs.trans ha)
    obtain ⟨hb, hf, hrest⟩ := ih ht hd
    refine ⟨hb, consFree hu hf, ?_⟩
    simp only [sumScore1, total, List.length_cons] at *
    have hp1 : pos + 1 ≠ 0 := by omega
    simp only [hp1, false_and, ite_false, Nat.sub_zero] at hrest
    by_cases h0 : pos = 0
    · simp only [h0, true_and, ne_eq, reduceCtorEq, not_false_eq_true, ite_true] at *
      omega
    · simp only [h0, false_and, ite_false, Nat.sub_zero] at *
      omega

theorem twos {pos a : Nat} {ts : List Triple} (h : chain 2 pos ts a) :
    a = 2 ∧ free ts ∧
    sumScore2 Triple.x pos ts + sumScore2 Triple.y pos ts + sumScore2 Triple.z pos ts ≤
      60 * ts.length - (if pos = 0 ∧ ts ≠ [] then 1 else 0) := by
  induction ts generalizing pos a with
  | nil =>
    change a = 2 at h
    refine ⟨h, (by intro t ht; cases ht), ?_⟩
    simp [sumScore2]
  | cons t ts ih =>
    obtain ⟨hg, hs, ht⟩ := h
    obtain ⟨hd, hf, hrest⟩ := ih ht
    obtain ⟨ha, hu, hsc⟩ := stepScore2_bound pos t hg hd
    refine ⟨hs.symm.trans ha, consFree hu hf, ?_⟩
    simp only [sumScore2, total, List.length_cons] at *
    have hp1 : pos + 1 ≠ 0 := by omega
    simp only [hp1, false_and, ite_false, Nat.sub_zero] at hrest
    by_cases h0 : pos = 0
    · simp only [h0, true_and, ne_eq, reduceCtorEq, not_false_eq_true, ite_true] at *
      omega
    · simp only [h0, false_and, ite_false, Nat.sub_zero] at *
      omega

theorem other {pos a b : Nat} {ts : List Triple} (h : chain b pos ts a)
    (ha : a ≠ 2) (hb : b ≠ 1) : ∀ t ∈ ts, same t := by
  induction ts generalizing pos a with
  | nil => intro t ht; cases ht
  | cons t ts ih =>
    obtain ⟨hg, hs, ht⟩ := h
    have hs2 : total (src (halfOf pos)) t ≠ 2 := fun e => ha (hs.symm.trans e)
    have hd1 : total (dst (halfOf pos)) t ≠ 1 := fun e => hb (ones ht e).1
    have hd2 : total (dst (halfOf pos)) t ≠ 2 := fun e => hs2 ((localLaws (halfOf pos) t hg).2.1 e).1
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact (localLaws (halfOf pos) u hg).2.2 hs2 hd1
    · exact ih ht hd2 u hu

theorem thresholds {ts : List Triple} (hf : free ts)
    (hx : accepted Triple.x ts) (hy : accepted Triple.y ts) (hz : accepted Triple.z ts) :
    1620 ≤ sumScore1 Triple.x 0 ts + sumScore1 Triple.y 0 ts + sumScore1 Triple.z 0 ts ∧
    1620 ≤ sumScore2 Triple.x 0 ts + sumScore2 Triple.y 0 ts + sumScore2 Triple.z 0 ts := by
  rcases hx with ⟨t, ht, eq⟩ | ⟨hx1, hx2⟩
  · exact False.elim ((hf t ht).1 eq)
  rcases hy with ⟨t, ht, eq⟩ | ⟨hy1, hy2⟩
  · exact False.elim ((hf t ht).2.1 eq)
  rcases hz with ⟨t, ht, eq⟩ | ⟨hz1, hz2⟩
  · exact False.elim ((hf t ht).2.2 eq)
  omega

/-- **Main Synchronization Theorem (`t₁ = 13`, `t₂ = 14`, `L = 27`):**
Every compatible triple of accepted closed walks of length `27` is identical at every step. -/
theorem synchronization {ts : List Triple} {a : Nat}
    (len : ts.length = 27) (closed : chain a 0 ts a)
    (hx : accepted Triple.x ts) (hy : accepted Triple.y ts) (hz : accepted Triple.z ts) :
    ∀ t ∈ ts, same t := by
  have hne : ts ≠ [] := by intro h; rw [h] at len; cases len
  by_cases ha : a = 1
  · obtain ⟨_, hf, he⟩ := ones closed ha
    have ht := (thresholds hf hx hy hz).1
    simp only [true_and, hne, ne_eq, not_false_eq_true, ite_true, len] at he
    omega
  by_cases hb : a = 2
  · subst a
    obtain ⟨_, hf, he⟩ := twos closed
    have ht := (thresholds hf hx hy hz).2
    simp only [true_and, hne, ne_eq, not_false_eq_true, ite_true, len] at he
    omega
  exact other closed hb ha

end CapSetWorldRecord.Sync27
