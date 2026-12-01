import CertificateGap

/-! The certificate hypothesis refers only to its initial label, its maximum,
and the legal successor inequalities. The conclusion holds for every word.
History coordinates are ages after the most recent one. -/
namespace Cutoff22Induction

abbrev History := Nat → Prop

def initial : History := fun a => a = 0

def advanceAt (D : Nat) (h : History) (g : Nat) : History :=
  fun a => a = 0 ∨ (a < 3*D ∧ ∃ i, h i ∧ a = g+i)

/-- Age update at the original cutoff. -/
abbrev advance := advanceAt 22

def Legal (h : History) (g : Nat) (D : Nat := 22) : Prop :=
  ∀ d, g ≤ d → d ≤ D → ¬ (h (d-g) ∧ h (2*d-g) ∧ h (3*d-g))

structure Closed (label : History → Nat → Prop) (p q M : Nat) (D : Nat := 22) : Prop where
  initialLabel : ∃ s, label initial s ∧ q ≤ p+s
  bounded : ∀ h s, label h s → s ≤ M
  transition : ∀ h s t, label h s → p*t < s → Legal h (t+1) D →
    ∃ u, label (advanceAt D h (t+1)) u ∧ s+q ≤ u+p*(t+1)

private def At (w : List Bool) (i : Nat) : Prop := w[i]? = some true

private theorem tail_admissible {D : Nat} {b : Bool} {w : List Bool}
    (ok : CutoffDensity.Admissible 4 D (b::w)) : CutoffDensity.Admissible 4 D w := by
  intro start d hd hD hall
  apply ok (start+1) d hd hD
  intro j
  rw [show start+1+j.val*d = (start+j.val*d)+1 by omega]
  exact hall j

/-- Every set bit in the retained history refers to a one of the original
word. This one-sided invariant also holds when a nonpositive prefix is reset. -/
private def Embedded (w : List Bool) (t : Nat) (h : History) : Prop :=
  ∀ i, h i → At w (t+i)

private theorem legal_of_embedded {D : Nat} {w : List Bool} {t : Nat} {h : History}
    (embed : Embedded w t h) (ok : CutoffDensity.Admissible 4 D (true::w)) :
    Legal h (t+1) D := by
  intro d hg hd ⟨h1,h2,h3⟩
  have atPoint (x : Nat) (hx : t+1 ≤ x) (hit : h (x-(t+1))) : At (true::w) x := by
    have old := embed _ hit
    unfold At at *
    rw [show x = (t+(x-(t+1)))+1 by omega]
    exact old
  apply ok 0 d (by omega) hd
  intro j
  have cases : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 := by omega
  rcases cases with hj | hj | hj | hj
  · simp [hj]
  · simpa [hj, At] using atPoint d hg h1
  · simpa [hj, At] using atPoint (2*d) (by omega) h2
  · simpa [hj, At] using atPoint (3*d) (by omega) h3

private theorem advance_embedded {D : Nat} {w : List Bool} {t : Nat} {h : History}
    (embed : Embedded w t h) : Embedded (true::w) 0 (advanceAt D h (t+1)) := by
  intro a ha
  rcases ha with rfl | ⟨_, i, hit, rfl⟩
  · rfl
  · simpa [At, show t+1+i = (t+i)+1 by omega] using embed i hit

private def Invariant (label : History → Nat → Prop) (p q : Nat) (w : List Bool) : Prop :=
  q*w.count true ≤ p*w.length ∨ ∃ t h s, label h s ∧ Embedded w t h ∧
    q*w.count true+p*t ≤ p*w.length+s

/-- Read the word from right to left. If its surplus is nonpositive, the
next one can start a fresh path. Otherwise the certificate pays for the gap
since the previous one. No finite upper bound on the word length is used. -/
theorem all_words {label : History → Nat → Prop} {p q M D : Nat}
    (cert : Closed label p q M D) (w : List Bool) (ok : CutoffDensity.Admissible 4 D w) :
    q*w.count true ≤ p*w.length+M := by
  have inv (v : List Bool) (ad : CutoffDensity.Admissible 4 D v) : Invariant label p q v := by
    induction v with
    | nil => exact Or.inl (by simp)
    | cons b v ih =>
      have prev := ih (tail_admissible ad)
      cases b with
      | false =>
        rcases prev with paid | ⟨t,h,s,lab,embed,bound⟩
        · left
          simpa [Nat.mul_add] using Nat.le_add_right_of_le paid
        · right
          refine ⟨t+1,h,s,lab,?_,?_⟩
          · intro i hit
            simpa [At, show t+1+i = (t+i)+1 by omega] using embed i hit
          · simp [Nat.mul_add] at *
            omega
      | true =>
        right
        by_cases paid : q*v.count true ≤ p*v.length
        · obtain ⟨s,lab,initBound⟩ := cert.initialLabel
          refine ⟨0,initial,s,lab,?_,?_⟩
          · rintro i (rfl : i = 0)
            rfl
          · simp [Nat.mul_add]
            omega
        · rcases prev with already | ⟨t,h,s,lab,embed,bound⟩
          · exact False.elim (paid already)
          · have gapBound : p*t < s := by omega
            obtain ⟨u,newLabel,ineq⟩ := cert.transition h s t lab gapBound (legal_of_embedded embed ad)
            refine ⟨0,advanceAt D h (t+1),u,newLabel,advance_embedded embed,?_⟩
            simp [Nat.mul_add] at ineq ⊢
            omega
  rcases inv w ok with nonpos | ⟨t,h,s,lab,_,bound⟩
  · omega
  · have := cert.bounded h s lab
    omega

#print axioms all_words

/-- Transparent reference checker for lists of explicit ages. The native
binary replay uses an index for successor lookup instead of a list scan. -/
abbrev Row := List Nat × Nat

def ages (row : Row) : History := fun a => a ∈ row.1

def nextAges (r : Row) (g : Nat) : List Nat :=
  0 :: ((r.1.map (g+·)).filter (· < 66))

def gapLegal (r : Row) (g : Nat) : Bool :=
  (List.range 22).all fun i =>
    let d := i+1
    !(g ≤ d && r.1.contains (d-g) && r.1.contains (2*d-g) && r.1.contains (3*d-g))

def checkRows (rows : List Row) (p q M : Nat) : Bool :=
  rows.any (fun r => r.1 == [0] && q ≤ p+r.2) &&
  rows.all fun r => r.2 ≤ M && (List.range r.2).all fun t =>
    !(p*t < r.2 && gapLegal r (t+1)) ||
      rows.any fun u => u.1 == nextAges r (t+1) && r.2+q ≤ u.2+p*(t+1)

private def Listed (rows : List Row) (h : History) (s : Nat) : Prop :=
  ∃ r ∈ rows, h = ages r ∧ s = r.2

theorem closed_of_check {rows : List Row} {p q M : Nat} (hp : 0 < p)
    (checked : checkRows rows p q M = true) : Closed (Listed rows) p q M := by
  simp only [checkRows, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    beq_iff_eq, decide_eq_true_eq] at checked
  obtain ⟨⟨r,hr,hi,hscore⟩,checks⟩ := checked
  constructor
  · refine ⟨r.2, ⟨r,hr,?_,rfl⟩,hscore⟩
    funext a
    simp [initial, ages, hi]
  · rintro h s ⟨v,hv,rfl,rfl⟩
    exact (checks v hv).1
  · rintro h s t ⟨v,hv,rfl,rfl⟩ small legalGap
    have lt : t < v.2 := by
      have := Nat.mul_le_mul_right t hp
      omega
    have admissible : gapLegal v (t+1) = true := by
      simp only [gapLegal,List.all_eq_true,Bool.not_eq_true',Bool.and_eq_false_imp]
      intro b hb condition
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at condition
      have hD := List.mem_range.mp hb
      have missing : 3*(b+1)-(t+1) ∉ v.1 := fun third =>
        legalGap (b+1) condition.1.1 (by omega) ⟨condition.1.2,condition.2,third⟩
      simpa using missing
    have c := (checks v hv).2 t (List.mem_range.mpr lt)
    simp only [small,admissible,decide_true,Bool.true_and,Bool.not_true,
      Bool.false_or,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at c
    obtain ⟨u,hu,hages,hscore⟩ := c
    refine ⟨u.2,⟨u,hu,?_,rfl⟩,hscore⟩
    funext a
    apply propext
    simp only [advance, advanceAt, ages, hages, nextAges, List.mem_cons,
      List.mem_filter, List.mem_map, decide_eq_true_eq]
    grind

/-- A kernel-sized calibration for the same 66-age history convention. -/
def threeRows : List Row := [([0],1),([0,1],2),([0,1,2],3)]

theorem calibrated_upper (w : List Bool) (ok : CutoffDensity.Admissible 4 22 w) :
    4*w.count true ≤ 3*w.length+3 :=
  all_words (closed_of_check (rows := threeRows) (by decide) (by decide +kernel)) w ok

theorem calibrated_reject : checkRows (threeRows.take 2) 3 4 3 = false := by decide +kernel

theorem density_of_closed {a b : Nat} (density : CutoffDensity.IsDensity 4 22 a b)
    {label : History → Nat → Prop} (cert : Closed label 23 55 318) :
    11*b ≤ 27*a ∧ 55*a ≤ 23*b :=
  Erdos142Patched.CertificateGap.four22_density_bracket density (all_words cert)

#print axioms closed_of_check
#print axioms calibrated_upper
#print axioms calibrated_reject
#print axioms density_of_closed
end Cutoff22Induction
