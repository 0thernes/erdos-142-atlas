/-!
# Exact three-term-progression-free interval maxima, 51 through 59

This self-contained proof checks known finite values. It does not use an input
list of extremal numbers, a SAT oracle, or any other project's proof modules.
The interval convention is [1,n]. A candidate of size t is a strictly increasing
sequence of t natural numbers, so every finite subset has such a representation.

The key induction parameter is cardinality. A lower bound g on the diameter
of every s-point set also applies to every consecutive s-point subsequence.
The packed integers below merely propose bounds and witnesses. They are checked
by `reflect`, `Table.extend`, and `exact_interval` using ordinary kernel reduction.

Background on the finite numerical problem and earlier backtracking algorithms:
W. Gasarch, J. Glenn and C. Kruskal, Finding large 3-free sets I: The small n
case, J. Comput. System Sci. (2008).
-/

namespace RothInterval

set_option maxRecDepth 10000
set_option maxHeartbeats 200000000

/-- Strict increase and absence of triples of distinct entries in arithmetic progression. -/
def Good (t : Nat) (f : Nat → Nat) : Prop :=
  (∀ i j, i < j → j < t → f i < f j) ∧
  (∀ i j k, i < j → j < k → k < t → f i + f k ≠ 2 * f j)

/-- A universal lower bound on the distance between the first and last points. -/
def Gap (t g : Nat) : Prop :=
  ∀ f, Good t f → f 0 + g ≤ f (t-1)

theorem segment {s g t i : Nat} {f : Nat → Nat}
    (H : Gap s g) (hg : Good t f) (hs : 0 < s) (hi : i+s ≤ t) :
    f i + g ≤ f (i+s-1) := by
  have hs' : Good s (fun j => f (i+j)) := by
    constructor
    · intro a b ha hb
      exact hg.1 _ _ (by omega) (by omega)
    · intro a b c ha hb hc
      exact hg.2 _ _ _ (by omega) (by omega) (by omega)
  have h := H _ hs'
  simpa only [Nat.add_zero, show i+(s-1)=i+s-1 by omega] using h

theorem Good.mono {t i j : Nat} {f : Nat → Nat}
    (h : Good t f) (hi : i ≤ j) (hj : j < t) : f i ≤ f j := by
  rcases Nat.eq_or_lt_of_le hi with he | he
  · exact Nat.le_of_eq (congrArg f he)
  · exact Nat.le_of_lt (h.1 _ _ he hj)

def rev (t : Nat) (f : Nat → Nat) (i : Nat) := f (t-1) - f (t-1-i)

theorem Good.reverse {t : Nat} {f : Nat → Nat} (h : Good t f) :
    Good t (rev t f) := by
  constructor
  · intro i j hi hj
    have h1 := h.1 (t-1-j) (t-1-i) (by omega) (by omega)
    have h2 := h.mono (i:=t-1-i) (j:=t-1) (by omega) (by omega)
    unfold rev
    omega
  · intro i j k hi hj hk
    have h1 := h.2 (t-1-k) (t-1-j) (t-1-i) (by omega) (by omega) (by omega)
    have h2 := h.mono (i:=t-1-i) (j:=t-1) (by omega) (by omega)
    have h3 := h.mono (i:=t-1-j) (j:=t-1) (by omega) (by omega)
    have h4 := h.mono (i:=t-1-k) (j:=t-1) (by omega) (by omega)
    unfold rev
    omega

/-- Six bits per entry, starting at the least significant end. -/
def slot (w k : Nat) := (w >>> (6*k)) &&& 63

/-- Only cardinalities strictly below the current target are available for pruning. -/
def Table (w t : Nat) := ∀ j, 0 < j → j < t → Gap j (slot w j)

theorem Table.extend {w t : Nat} (h : Table w t)
    (g : Gap t (slot w t)) : Table w (t+1) := by
  intro j hj hj'
  by_cases eq : j=t
  · subst j
    exact g
  · exact h j hj (by omega)

/-- The low bit of p is the preceding position. The low bit of a is
    the current candidate. A true result excludes a completion with k
    further points in the n unscanned positions. The z test ensures enough
    room in the designated prefix, and the w test locates a possible last
    point. When x is selected, every earlier y rules out 2x-y. Its bit
    in the shifted candidate mask has index x-y-1, precisely its index in p. -/
def scan (w z : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, k, _, _ => !(k == 0)
  | n+1, k, p, a =>
    bif k == 0 then false
    else bif Nat.blt n (slot z k) then true
    else bif (a >>> slot w k) == 0 then true
    else scan w z n k (p <<< 1) (a >>> 1) &&
       ((!(a.testBit 0)) ||
         scan w z n (k-1) ((p <<< 1) ||| 1) ((a >>> 1) ^^^ (p &&& (a >>> 1))))

/-- Invariants are one-sided. Extra candidates in a and missing bits
    in p do not compromise soundness. -/
def Prev (f : Nat → Nat) (i x p : Nat) : Prop :=
  ∀ d, p.testBit d = true → ∃ j, j < i ∧ f j + d + 1 = x

def Avail (t : Nat) (f : Nat → Nat) (i x a : Nat) : Prop :=
  ∀ j, i ≤ j → j < t → x ≤ f j ∧ a.testBit (f j - x) = true

theorem Prev.skip {f i x p} (h : Prev f i x p) : Prev f i (x+1) (p <<< 1) := by
  intro d hd
  cases d with
  | zero => simp at hd
  | succ d =>
    have hd' : p.testBit d = true := by simpa [Nat.testBit_shiftLeft] using hd
    obtain ⟨j,hj,hx⟩ := h d hd'
    exact ⟨j,hj,by omega⟩

theorem Prev.take {f i x p} (h : Prev f i x p) (hx : f i = x) :
    Prev f (i+1) (x+1) ((p <<< 1) ||| 1) := by
  intro d hd
  cases d with
  | zero => exact ⟨i,by omega,by omega⟩
  | succ d =>
    have hd' : p.testBit d = true := by
      rw [Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_succ 1] at hd
      simpa using hd
    obtain ⟨j,hj,hx'⟩ := h d hd'
    exact ⟨j,by omega,by omega⟩

theorem shifted {a y x : Nat} (hx : x < y) (h : a.testBit (y-x) = true) :
    (a >>> 1).testBit (y-(x+1)) = true := by
  rw [Nat.testBit_shiftRight]
  rw [show 1+(y-(x+1))=y-x by omega, h]

theorem Avail.skip {t f i x a} (h : Avail t f i x a) (hg : Good t f)
    (hx : x < f i) : Avail t f i (x+1) (a >>> 1) := by
  intro j hj ht
  have h' := hg.mono hj ht
  exact ⟨by omega, shifted (by omega) (h j hj ht).2⟩

theorem Avail.take {t f i x p a} (h : Avail t f i x a) (hg : Good t f)
    (hp : Prev f i x p) (hx : f i = x) :
    Avail t f (i+1) (x+1) ((a >>> 1) ^^^ (p &&& (a >>> 1))) := by
  intro j hj ht
  have h' := hg.1 i j (by omega) ht
  have ha := shifted (x:=x) (y:=f j) (by omega) (h j (by omega) ht).2
  have hn : p.testBit (f j - (x+1)) = false := by
    cases hz : p.testBit (f j - (x+1)) with
    | false => rfl
    | true =>
      obtain ⟨l,hl,he⟩ := hp _ hz
      have bad := hg.2 l i j hl (by omega) ht
      omega
  exact ⟨by omega, by simp [Nat.testBit_xor,Nat.testBit_and,ha,hn]⟩

theorem check {t w z b : Nat} {f : Nat → Nat} (hg : Good t f)
    (hw : Table w t) (hend : f (t-1) < b)
    (hz : ∀ j, 0 < j → j < t → f j + slot z (t-j) < b) :
    ∀ n i k x p a, 0 < i → i+k=t → x+n=b →
      Prev f i x p → Avail t f i x a → scan w z n k p a = false := by
  intro n
  induction n with
  | zero =>
    intro i k x p a hi hk he hp ha
    have h : k = 0 := by
      by_cases h : k=0
      · exact h
      · have hh := (ha (t-1) (by omega) (by omega)).1
        omega
    simp [scan,h]
  | succ n ih =>
    intro i k x p a hi hk he hp ha
    by_cases h : k=0
    · simp [scan,h]
    have hi' : i < t := by omega
    obtain ⟨hl,hl'⟩ := ha i (Nat.le_refl _) hi'
    have hroom := hz i hi hi'
    rw [show t-i=k by omega] at hroom
    have hn : Nat.blt n (slot z k) = false := by
      apply Bool.eq_false_iff.mpr
      intro hbad
      rw [Nat.blt_eq] at hbad
      omega
    have gap := segment (i:=i) (hw k (by omega) (by omega)) hg (by omega) (by omega)
    rw [hk] at gap
    have last := (ha (t-1) (by omega) (by omega)).2
    have hnz : a >>> slot w k ≠ 0 := by
      intro hz'
      have bit : (a >>> slot w k).testBit (f (t-1)-x-slot w k) = true := by
        rw [Nat.testBit_shiftRight]
        rw [show slot w k + (f (t-1)-x-slot w k)=f (t-1)-x by omega,last]
      simp [hz'] at bit
    rw [scan]
    rcases Nat.eq_or_lt_of_le hl with hx|hx
    · rw [← hx, Nat.sub_self] at hl'
      have ih' := ih (i+1) (k-1) (x+1) ((p <<< 1) ||| 1)
        ((a >>> 1) ^^^ (p &&& (a >>> 1))) (by omega) (by omega) (by omega)
        (hp.take hx.symm) (ha.take hg hp hx.symm)
      simp [h,hn,hnz,ih',hl']
    · have ih' := ih i k (x+1) (p <<< 1) (a >>> 1) hi hk (by omega) hp.skip (ha.skip hg hx)
      simp [h,hn,hnz,ih']

/-- The second packed table contains the minimum space still needed
    before the boundary of the designated dense prefix. -/
def Correct (w z t n q l : Nat) : Prop :=
  ∀ k : Fin t, slot z k.val =
    (if t-q < k.val then n-l+slot w (k.val-(t-q)) else 0)

instance (w z t n q l : Nat) : Decidable (Correct w z t n q l) := by
  unfold Correct
  infer_instance

theorem oriented {w z t n q l : Nat} (hw : Table w t)
    (ht : 2 ≤ t) (hn : 1 ≤ n) (hq : 1 ≤ q) (hq' : q ≤ t) (hl : l ≤ n)
    (hz : Correct w z t n q l)
    (hh : scan w z (n-1) (t-1) 1 (2^(n-1)-1) = true)
    {f} (hg : Good t f) (he : f (t-1) < f 0 + n)
    (hd : f (q-1) < f 0 + l) : False := by
  have hz' : ∀ j, 0 < j → j < t → f j + slot z (t-j) < f 0 + n := by
    intro j hj hj'
    have h := hz ⟨t-j,by omega⟩
    change slot z (t-j) = if t-q < t-j then n-l+slot w (t-j-(t-q)) else 0 at h
    rw [h]
    split
    · have g := segment (i:=j) (hw (t-j-(t-q)) (by omega) (by omega)) hg
        (by omega) (by omega)
      rw [show j+(t-j-(t-q))-1=q-1 by omega] at g
      omega
    · have g := hg.mono (i:=j) (j:=t-1) (by omega) (by omega)
      omega
  have hp : Prev f 1 (f 0 + 1) 1 := by
    intro d h
    cases d with
    | zero => exact ⟨0,by omega,by omega⟩
    | succ d => rw [Nat.testBit_succ] at h; simp at h
  have ha : Avail t f 1 (f 0 + 1) (2^(n-1)-1) := by
    intro j hj hj'
    have h := hg.1 0 j (by omega) hj'
    have g := hg.mono (i:=j) (j:=t-1) (by omega) (by omega)
    exact ⟨by omega,by rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)⟩
  have hs := check hg hw he hz' (n-1) 1 (t-1) (f 0+1) 1 (2^(n-1)-1)
      (by omega) (by omega) (by omega) hp ha
  rw [hh] at hs
  contradiction

/-- For odd t, the middle point belongs to a prefix of length ceil(n/2)
    in at least one orientation. For even t the middle two points are
    distinct, so a prefix of length floor(n/2) suffices. We anchor
    each orientation at its own first point. -/
theorem reflect {w z t n q l : Nat} (hw : Table w t)
    (ht : 2 ≤ t) (hn : 1 ≤ n) (hq : 1 ≤ q) (hq' : 2*q ≤ t+1)
    (hl : l ≤ n) (half : n ≤ 2*l + (t+1-2*q))
    (hadj : t ≤ 2*q)
    (hz : Correct w z t n q l)
    (hh : scan w z (n-1) (t-1) 1 (2^(n-1)-1) = true) :
    Gap t n := by
  intro f hg
  apply Nat.le_of_not_gt
  intro he
  have hp := oriented hw ht hn hq (by omega) hl hz hh hg he
  have hleft : f 0 + l ≤ f (q-1) := Nat.le_of_not_gt hp
  have he' : rev t f (t-1) < rev t f 0 + n := by
    simp [rev]
    omega
  have hr := oriented hw ht hn hq (by omega) hl hz hh hg.reverse he'
  have hr := Nat.le_of_not_gt hr
  unfold rev at hr
  rw [show t-1-(q-1)=t-q by omega] at hr
  simp only [Nat.sub_zero, Nat.sub_self, Nat.zero_add] at hr
  have hright := hg.mono (i:=t-q) (j:=t-1) (by omega) (by omega)
  by_cases heq : q-1=t-q
  · rw [← heq] at hr hright
    omega
  · have hinc := hg.1 (q-1) (t-q) (by omega) (by omega)
    omega

/-- Exact size for the ordinary interval [1,n]. The finite sequence
    f(0),...,f(t-1) enumerates a candidate in strictly increasing order. -/
def Fits (n t : Nat) (f : Nat → Nat) : Prop :=
  Good t f ∧ ∀ i, i < t → 1 ≤ f i ∧ f i ≤ n

def Exact (n t : Nat) : Prop :=
  (∃ f, Fits n t f) ∧ ∀ s f, Fits n s f → s ≤ t

def Witness (n t w : Nat) : Prop :=
  (∀ i : Fin t, 1 ≤ slot w i.val ∧ slot w i.val ≤ n) ∧
  (∀ i j : Fin t, i.val < j.val → slot w i.val < slot w j.val) ∧
  (∀ i j k : Fin t, i.val < j.val → j.val < k.val →
    slot w i.val + slot w k.val ≠ 2 * slot w j.val)

instance (n t w : Nat) : Decidable (Witness n t w) := by
  unfold Witness
  infer_instance

theorem exact_interval {n t w g m : Nat}
    (h : Gap (t+1) g) (h' : Witness m t w) (hm : m ≤ n) (hn : n ≤ g) :
    Exact n t := by
  constructor
  · refine ⟨slot w, ⟨?_,?_⟩,?_⟩
    · intro i j hij hj
      exact h'.2.1 ⟨i,by omega⟩ ⟨j,hj⟩ hij
    · intro i j k hij hjk hk
      exact h'.2.2 ⟨i,by omega⟩ ⟨j,by omega⟩ ⟨k,hk⟩ hij hjk
    · intro i hi
      exact ⟨(h'.1 ⟨i,hi⟩).1,Nat.le_trans (h'.1 ⟨i,hi⟩).2 hm⟩
  · intro s f hf
    apply Nat.le_of_not_gt
    intro hgt
    have ha := segment (i:=0) h hf.1 (by omega) (by omega)
    rw [show 0+(t+1)-1=t by omega] at ha
    have h0 := (hf.2 0 (by omega)).1
    have ht := (hf.2 t hgt).2
    omega

/-- Proposed diameter bounds for sizes 0 through 20, packed by slot index.
    [0,0,1,3,4,8,10,12,13,19,23,25,29,31,35,39,40,50,53,57,59].
    The final entry need only be a lower bound. -/
def widths : Nat := 79625751666612588019984507921509388288

theorem table2 : Table widths 2 := by
  intro j h hj
  have : j=1 := by omega
  subst j
  intro f _
  exact Nat.le_refl (f 0)

theorem certificate2 : scan widths 0 0 1 1 0 = true := by decide +kernel

theorem gap2 : Gap 2 1 :=
  reflect (q:=1) (l:=0) (z:=0) table2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) certificate2

theorem table3 : Table widths 3 := table2.extend gap2

theorem certificate3 : scan widths 4096 2 2 1 3 = true := by decide +kernel

theorem gap3 : Gap 3 3 :=
  reflect (q:=2) (l:=2) (z:=4096) table3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) certificate3

theorem table4 : Table widths 4 := table3.extend gap3

theorem certificate4 : scan widths 524288 3 3 1 7 = true := by decide +kernel

theorem gap4 : Gap 4 4 :=
  reflect (q:=2) (l:=2) (z:=524288) table4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) certificate4

theorem table5 : Table widths 5 := table4.extend gap4

theorem certificate5 : scan widths 84934656 7 4 1 127 = true := by decide +kernel

theorem gap5 : Gap 5 8 :=
  reflect (q:=3) (l:=4) (z:=84934656) table5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) certificate5

theorem table6 : Table widths 6 := table5.extend gap5

theorem certificate6 : scan widths 6526337024 9 5 1 511 = true := by decide +kernel

theorem gap6 : Gap 6 10 :=
  reflect (q:=3) (l:=5) (z:=6526337024) table6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) certificate6

theorem table7 : Table widths 7 := table6.extend gap6

theorem certificate7 : scan widths 626092146688 11 6 1 2047 = true := by decide +kernel

theorem gap7 : Gap 7 12 :=
  reflect (q:=4) (l:=6) (z:=626092146688) table7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) certificate7

theorem table8 : Table widths 8 := table7.extend gap7

theorem certificate8 : scan widths 44537737117696 12 7 1 4095 = true := by decide +kernel

theorem gap8 : Gap 8 13 :=
  reflect (q:=4) (l:=6) (z:=44537737117696) table8
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) certificate8

theorem table9 : Table widths 9 := table8.extend gap8

theorem certificate9 : scan widths 3712648113815552 18 8 1 262143 = true := by decide +kernel

theorem gap9 : Gap 9 19 :=
  reflect (q:=5) (l:=10) (z:=3712648113815552) table9
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) certificate9

theorem table10 : Table widths 10 := table9.extend gap9

theorem certificate10 : scan widths 292510500040736768 22 9 1 4194303 = true := by decide +kernel

theorem gap10 : Gap 10 23 :=
  reflect (q:=5) (l:=11) (z:=292510500040736768) table10
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) certificate10

theorem table11 : Table widths 11 := table10.extend gap10

theorem certificate11 : scan widths 23350940592177676288 24 10 1 16777215 = true := by decide +kernel

theorem gap11 : Gap 11 25 :=
  reflect (q:=6) (l:=13) (z:=23350940592177676288) table11
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) certificate11

theorem table12 : Table widths 12 := table11.extend gap11

theorem certificate12 : scan widths 1719334792112304553984 28 11 1 268435455 = true := by decide +kernel

theorem gap12 : Gap 12 29 :=
  reflect (q:=6) (l:=14) (z:=1719334792112304553984) table12
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) certificate12

theorem table13 : Table widths 13 := table12.extend gap12

theorem certificate13 : scan widths 119778496863853434896384 30 12 1 1073741823 = true := by decide +kernel

theorem gap13 : Gap 13 31 :=
  reflect (q:=7) (l:=16) (z:=119778496863853434896384) table13
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) certificate13

theorem table14 : Table widths 14 := table13.extend gap13

theorem certificate14 : scan widths 8586910138027219443777536 34 13 1 17179869183 = true := by decide +kernel

theorem gap14 : Gap 14 35 :=
  reflect (q:=7) (l:=17) (z:=8586910138027219443777536) table14
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) certificate14

theorem table15 : Table widths 15 := table14.extend gap14

theorem certificate15 : scan widths 608521145446463489968177152 38 14 1 274877906943 = true := by decide +kernel

theorem gap15 : Gap 15 39 :=
  reflect (q:=8) (l:=20) (z:=608521145446463489968177152) table15
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) certificate15

theorem table16 : Table widths 16 := table15.extend gap15

theorem certificate16 : scan widths 40202943189752176424551186432 39 15 1 549755813887 = true := by decide +kernel

theorem gap16 : Gap 16 40 :=
  reflect (q:=8) (l:=20) (z:=40202943189752176424551186432) table16
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) certificate16

theorem table17 : Table widths 17 := table16.extend gap16

theorem certificate17 : scan widths 3057161068137689570312160542720 49 16 1 562949953421311 = true := by decide +kernel

theorem gap17 : Gap 17 50 :=
  reflect (q:=9) (l:=25) (z:=3057161068137689570312160542720) table17
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) certificate17

theorem table18 : Table widths 18 := table17.extend gap17

theorem certificate18 : scan widths 205960484667428817384475145011200 52 17 1 4503599627370495 = true := by decide +kernel

theorem gap18 : Gap 18 53 :=
  reflect (q:=9) (l:=26) (z:=205960484667428817384475145011200) table18
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) certificate18

theorem table19 : Table widths 19 := table18.extend gap18

theorem certificate19 : scan widths 15463483594766793318635056547233792 56 18 1 72057594037927935 = true := by decide +kernel

theorem gap19 : Gap 19 57 :=
  reflect (q:=10) (l:=29) (z:=15463483594766793318635056547233792) table19
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) certificate19

theorem table20 : Table widths 20 := table19.extend gap19

theorem certificate20 : scan widths 1031860664216976861253495389354459136 58 19 1 288230376151711743 = true := by decide +kernel

theorem gap20 : Gap 20 59 :=
  reflect (q:=10) (l:=29) (z:=1031860664216976861253495389354459136) table20
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) certificate20

/-- [1,2,5,6,12,14,15,17,21,35,38,39,42,47,48,50,51]. -/
theorem witness17 : Witness 51 17 4103476151361126602048684970113 := by decide +kernel

theorem exact51 : Exact 51 17 :=
  exact_interval gap18 witness17 (by decide) (by decide)
#print axioms exact51

theorem exact52 : Exact 52 17 :=
  exact_interval gap18 witness17 (by decide) (by decide)
#print axioms exact52

theorem exact53 : Exact 53 17 :=
  exact_interval gap18 witness17 (by decide) (by decide)
#print axioms exact53

/-- [1,3,4,6,12,13,16,17,24,34,38,40,41,43,49,50,53,54]. -/
theorem witness18 : Witness 54 18 278074480254925903543480545198273 := by decide +kernel

theorem exact54 : Exact 54 18 :=
  exact_interval gap19 witness18 (by decide) (by decide)
#print axioms exact54

theorem exact55 : Exact 55 18 :=
  exact_interval gap19 witness18 (by decide) (by decide)
#print axioms exact55

theorem exact56 : Exact 56 18 :=
  exact_interval gap19 witness18 (by decide) (by decide)
#print axioms exact56

theorem exact57 : Exact 57 18 :=
  exact_interval gap19 witness18 (by decide) (by decide)
#print axioms exact57

/-- [1,5,7,8,10,16,17,20,21,28,38,42,44,45,47,53,54,57,58]. -/
theorem witness19 : Witness 58 19 19115445303562198176885738087412033 := by decide +kernel

theorem exact58 : Exact 58 19 :=
  exact_interval gap20 witness19 (by decide) (by decide)
#print axioms exact58

theorem exact59 : Exact 59 19 :=
  exact_interval gap20 witness19 (by decide) (by decide)
#print axioms exact59

end RothInterval
