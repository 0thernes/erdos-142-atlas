/-
  Bounded differences, k = 6 and D = 11. Standalone Lean 4.35.0.
  The lower bound and the sharpness example are kernel computations.
  The upper reduction has an explicit finite hypothesis checked externally.
-/
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000

namespace DFlow17
abbrev Word := List Bool

def Good (w : Word) : Prop :=
  ∀ i d : Nat, 1 ≤ d → d ≤ 11 → ¬ ∀ j : Fin 6, w[i + j.val*d]? = some true

def score (w : Word) : Int := 89 * (w.count true : Int) - 58 * (w.length : Int)

theorem addScore (u v : Word) : score (u ++ v) = score u + score v := by
  simp only [score, List.count_append, List.length_append, Int.natCast_add, Int.mul_add]
  omega

theorem goodPrefix {u v : Word} (h : Good (u ++ v)) : Good u := by
  intro i d hd hd' all
  apply h i d hd hd'
  intro j
  have hj := all j
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hj
  rw [List.getElem?_append_left lt]
  exact hj

theorem goodSuffix {u v : Word} (h : Good (u ++ v)) : Good v := by
  intro i d hd hd' all
  apply h (u.length + i) d hd hd'
  intro j
  rw [Nat.add_assoc, List.getElem?_append_right (by omega)]
  simpa using all j

/-- Any forbidden progression crossing the join reaches at most 55 bits back. -/
theorem splice {a u v : Word} (hlen : u.length = 55)
    (left : Good (a ++ u)) (right : Good (u ++ v)) : Good ((a ++ u) ++ v) := by
  intro i d hd hd' all
  by_cases hi : i < a.length
  · apply left i d hd hd'
    intro j
    have hj := all j
    have hmul : j.val * d ≤ 5 * 11 := Nat.mul_le_mul (by omega) hd'
    rw [List.getElem?_append_left (by simp only [List.length_append]; omega)] at hj
    exact hj
  · apply right (i - a.length) d hd hd'
    intro j
    have hj := all j
    rw [List.append_assoc, List.getElem?_append_right (by omega)] at hj
    rwa [show i - a.length + j.val * d = i + j.val * d - a.length by omega]

def Loop (w : Word) : Prop :=
  ∃ a b c u e : Word, w = ((a ++ u) ++ b) ++ c ∧
    (a ++ u) ++ b = e ++ u ∧ u.length = 55 ∧ b.length = 89 ∧ score b = 0

theorem erase {w v : Word} (h : Good (w ++ v)) (loop : Loop w) :
    ∃ z, Good z ∧ z.length < (w ++ v).length ∧ score z = score (w ++ v) := by
  obtain ⟨a,b,c,u,e,rfl,he,hu,hb,hs⟩ := loop
  rw [List.append_assoc ((a ++ u) ++ b)] at h ⊢
  have left : Good (a ++ u) := goodPrefix (goodPrefix h)
  rw [he, List.append_assoc] at h
  refine ⟨(a ++ u) ++ (c ++ v), splice hu left (goodSuffix h), ?_, ?_⟩
  · simp only [List.length_append]; omega
  · simp only [addScore]; omega

/-- This is the only external premise. The depth and all loop witnesses
are bounded, and checking the first 594 bits suffices. -/
def TreeCheck : Prop :=
  ∀ w : Word, w.length ≤ 594 → Good w →
    (∀ a b : Word, w = a ++ b → 0 ≤ score a) →
    Loop w ∨ (w.length < 594 ∧ score w ≤ 464)

theorem upper (check : TreeCheck) (w : Word) (hw : Good w) : score w ≤ 464 := by
  by_cases hn : ∀ a b : Word, w = a ++ b → 0 ≤ score a
  · let t := w.take 594
    let v := w.drop 594
    have eq : w = t ++ v := (List.take_append_drop 594 w).symm
    have ht : t.length = min 594 w.length := List.length_take
    have good : Good (t ++ v) := by rw [←eq]; exact hw
    have hpre : ∀ a b : Word, t = a ++ b → 0 ≤ score a := by
      intro a b he
      apply hn a (b ++ v)
      rw [← List.append_assoc, ← he]
      exact eq
    rcases check t (by omega) (goodPrefix good) hpre with loop | small
    · obtain ⟨z,hz,hlt,hs⟩ := erase good loop
      have decrease : z.length < w.length := by rw [eq]; exact hlt
      rw [eq, ← hs]
      exact upper check z hz
    · have hle : w.length ≤ 594 := by omega
      have teq : t = w := List.take_of_length_le hle
      rw [←teq]
      exact small.2
  · have bad : ∃ a b : Word, w = a ++ b ∧ score a < 0 := by
      apply Classical.byContradiction
      intro h
      apply hn
      intro a b e
      have : ¬ score a < 0 := fun hs => h ⟨a,b,e,hs⟩
      omega
    obtain ⟨a,b,e,neg⟩ := bad
    have pos : 0 < a.length := by
      cases a with
      | nil => simp [score] at neg
      | cons => simp
    have hlt : b.length < w.length := by rw [e,List.length_append]; omega
    have hb : Good (a ++ b) := by rw [←e]; exact hw
    have bound := upper check b (goodSuffix hb)
    rw [e, addScore]
    omega
termination_by w.length
decreasing_by all_goals first | assumption | omega

def period : Word := [false,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,false,false,false,false,false,true,true,true,true,true,false,true,true,true,true,false,true,false,true,true,false,true,true,true,true,false,true,true,true,false,false,false,true,false,true,true,true,true,false,true,false,false,false,true,true,true,false,true,true,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,false,false,false,false]
def extremal : Word := [true,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,false,false,false,false,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,false,false,false,false,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true]

def repeatWord : Nat → Word
  | 0 => []
  | m+1 => repeatWord m ++ period

theorem sizes (m : Nat) : (repeatWord m).length = 89*m ∧
    (repeatWord m).count true = 58*m := by
  have hp : period.length = 89 ∧ period.count true = 58 := by decide
  induction m with
  | zero => decide
  | succ m ih =>
    simp [repeatWord,ih.1,ih.2,hp.1,hp.2,Nat.mul_succ]

theorem residue (m i : Nat) (h : (repeatWord m)[i]? = some true) :
    period[i % 89]? = some true := by
  induction m with
  | zero => simp [repeatWord] at h
  | succ m ih =>
    rw [repeatWord] at h
    by_cases hi : i < (repeatWord m).length
    · rw [List.getElem?_append_left hi] at h
      exact ih h
    · obtain ⟨hb,_⟩ := List.getElem?_eq_some_iff.mp h
      have hp : period.length = 89 := by decide
      rw [List.length_append] at hb
      rw [List.getElem?_append_right (by omega)] at h
      have hm := (sizes m).1
      rwa [show i % 89 = i - (repeatWord m).length by omega]

theorem cyclic : ∀ i : Fin 89, ∀ d : Fin 11, ¬ ∀ j : Fin 6,
    period[(i.val + j.val * (d.val+1)) % 89]? = some true := by decide +kernel

theorem lower (m : Nat) : ∃ w : Word, Good w ∧ w.length = 89*m ∧ w.count true = 58*m := by
  refine ⟨repeatWord m, ?_, sizes m⟩
  intro i d hd hd' all
  apply cyclic ⟨i % 89, by omega⟩ ⟨d-1, by omega⟩
  intro j
  change period[(i%89+j.val*(d-1+1))%89]? = some true
  rw [Nat.sub_add_cancel hd, Nat.mod_add_mod]
  exact residue m _ (all j)

theorem sharpness : Good extremal ∧ extremal.length = 81 ∧ score extremal = 464 := by
  have test : ∀ i : Fin 81, ∀ d : Fin 11, ¬ ∀ j : Fin 6,
      extremal[i.val + j.val * (d.val+1)]? = some true := by decide +kernel
  have size : extremal.length = 81 := by decide
  refine ⟨?_, size, by decide⟩
  intro i d hd hd' all
  obtain ⟨h0,_⟩ := List.getElem?_eq_some_iff.mp (all ⟨0,by decide⟩)
  change i + 0*d < extremal.length at h0
  apply test ⟨i,by omega⟩ ⟨d-1,by omega⟩
  intro j
  change extremal[i+j.val*(d-1+1)]? = some true
  rw [Nat.sub_add_cancel hd]
  exact all j

/-- Taking an initial segment of the tiling supplies a lower bound at every
length. There are at most 89 discarded bits, each worth at most 31. -/
theorem lowerAt (n : Nat) : ∃ w : Word, Good w ∧ w.length = n ∧ -2759 ≤ score w := by
  obtain ⟨u,hu,hlen,hcount⟩ := lower (n / 89 + 1)
  let w := u.take n
  let v := u.drop n
  have eq : w ++ v = u := List.take_append_drop n u
  have hgood : Good (w ++ v) := eq.symm ▸ hu
  have hw : w.length = n := by
    change (u.take n).length = n
    rw [List.length_take]; omega
  have hv : v.length ≤ 89 := by
    change (u.drop n).length ≤ 89
    rw [List.length_drop]; omega
  have hs : score u = 0 := by unfold score; omega
  have hc : v.count true ≤ v.length := List.count_le_length
  have hsum := addScore w v
  rw [eq] at hsum
  have hmax : score v ≤ 2759 := by unfold score; omega
  exact ⟨w,goodPrefix hgood,hw,by omega⟩

/-- Explicit density squeeze for all n ≥ 2759t. For t > 0 the optimum
density differs from 58/89 by at most 1/(89t), subject to TreeCheck. -/
theorem density (check : TreeCheck) (t n : Nat) (hn : 2759*t ≤ n) :
    (∀ w : Word, Good w → w.length = n → (t : Int) * score w ≤ n) ∧
    ∃ w : Word, Good w ∧ w.length = n ∧ -(n : Int) ≤ (t : Int) * score w := by
  constructor
  · intro w hw _
    have h := Int.mul_le_mul_of_nonneg_left (upper check w hw) (Int.natCast_nonneg t)
    omega
  · obtain ⟨w,hw,hl,hs⟩ := lowerAt n
    have h := Int.mul_le_mul_of_nonneg_left hs (Int.natCast_nonneg t)
    exact ⟨w,hw,hl,by omega⟩

#print axioms lowerAt
#print axioms density
#print axioms upper
#print axioms lower
#print axioms sharpness
end DFlow17
