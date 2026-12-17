import Std

/-! Extension tests for bounded-difference progressions.
The progression length is n+2, with n positive. Coordinates are zero-based.
A prefix occupies some subset of {0,...,w}. -/
namespace Probe

def Bad (n D : Nat) (S : Nat → Prop) : Prop :=
  ∃ x d : Nat, 0 < d ∧ d ≤ D ∧ ∀ j : Nat, j ≤ n+1 → S (x+j*d)

def Prefix (n D w : Nat) (S : Nat → Prop) : Prop :=
  (∀ x, S x → x ≤ w) ∧ ¬Bad n D S

def Test (n D i : Nat) (y : Nat) : Prop :=
  ∃ j : Nat, 1 ≤ j ∧ j ≤ n+1 ∧ y = i+j*D

def Append (S F : Nat → Prop) (x : Nat) : Prop := S x ∨ F x

def Reads (n D w : Nat) : Prop :=
  ∀ S, Prefix n D w S → ∀ i, i ≤ w → (Bad n D (Append S (Test n D i)) ↔ S i)

private theorem bounds {n D i y : Nat} (h : Test n D i y) :
    i+D ≤ y ∧ y ≤ i+(n+1)*D := by
  obtain ⟨j,lo,hi,rfl⟩ := h
  have a := Nat.mul_le_mul_right D lo
  have b := Nat.mul_le_mul_right D hi
  rw [Nat.one_mul] at a
  omega

theorem reads_of_le {n D w : Nat} (hn : 0 < n) (hw : w < D)
    (limit : w ≤ n*(D-w)) : Reads n D w := by
  intro S h i hi
  constructor
  · rintro ⟨x,d,hd,hD,all⟩
    have first := all 0 (by omega)
    simp only [Nat.zero_mul, Nat.add_zero] at first
    have last : Test n D i (x+(n+1)*d) := by
      have last := all (n+1) (by omega)
      by_cases e : x+(n+1)*d ≤ w
      · exfalso
        apply h.2
        refine ⟨x,d,hd,hD,?_⟩
        intro j hj
        rcases all j hj with old | later
        · exact old
        · have := (bounds later).1
          have := Nat.mul_le_mul_right d hj
          omega
      · exact last.resolve_left (fun a => e (h.1 _ a))
    obtain ⟨lo,hi'⟩ := bounds last
    rcases all n (by omega) with old | later
    · have endOld := h.1 _ old
      rw [Nat.succ_mul] at lo
      have gap : D-w ≤ d := by omega
      have := Nat.mul_le_mul_left n gap
      have upper : d ≤ D-w := Nat.le_of_mul_le_mul_left (by omega) hn
      have eq : i = x := by omega
      rw [eq]
      exact first.resolve_right (fun a => by have := (bounds a).1; omega)
    · obtain ⟨a,_,_,ha⟩ := later
      obtain ⟨b,_,_,hb⟩ := last
      rw [Nat.succ_mul] at hb
      have ab : a < b := by
        apply Nat.lt_of_not_ge
        intro e
        have := Nat.mul_le_mul_right D e
        omega
      have mul := Nat.mul_le_mul_right D ab
      rw [Nat.succ_mul] at mul
      have ed : d = D := by omega
      subst d
      have hxi : x ≤ i := by omega
      have second := all 1 (by omega)
      rw [Nat.one_mul] at second
      have low := bounds (second.resolve_left (fun a => by have := h.1 _ a; omega))
      have eq : i = x := by omega
      rw [eq]
      exact first.resolve_right (fun a => by have := (bounds a).1; omega)
  · intro hS
    refine ⟨i,D,by omega,by omega,?_⟩
    intro j hj
    by_cases e : j = 0
    · left
      simpa [e] using hS
    · exact Or.inr ⟨j,by omega,hj,rfl⟩

/-- Every failure of the numerical inequality has an explicit sparse witness. -/
theorem obstruction {n D w : Nat} (hw : w < D) (wide : n*(D-w) < w) :
    ∃ S, Prefix n D w S ∧ ¬S 0 ∧ Bad n D (Append S (Test n D 0)) := by
  let d := D-w
  let c := w-n*d
  have hd : 0 < d := by unfold d; omega
  have hc : 0 < c := by unfold c d; omega
  have edge : c+n*d = w := by unfold c d; omega
  let S := fun x => ∃ j : Nat, j ≤ n ∧ x = c+j*d
  have bound : ∀ x, S x → x ≤ w := by
    rintro x ⟨j,hj,rfl⟩
    have := Nat.mul_le_mul_right d hj
    omega
  refine ⟨S,⟨bound,?_⟩,?_,?_⟩
  · rintro ⟨x,e,pos,_,all⟩
    have hlast := bound _ (all (n+1) (by omega))
    obtain ⟨a,_,ha⟩ := all 0 (by omega)
    obtain ⟨b,_,hb⟩ := all 1 (by omega)
    simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at ha hb
    have inc : a < b := by
      apply Nat.lt_of_not_ge
      intro ge
      have := Nat.mul_le_mul_right d ge
      omega
    have step := Nat.mul_le_mul_right d inc
    rw [Nat.succ_mul] at step
    have de : d ≤ e := by omega
    have := Nat.mul_le_mul_left n de
    rw [Nat.succ_mul] at hlast
    omega
  · rintro ⟨j,_,hj⟩
    omega
  · refine ⟨c,d,hd,by unfold d; omega,?_⟩
    intro j hj
    by_cases h : j ≤ n
    · exact Or.inl ⟨j,h,rfl⟩
    · right
      refine ⟨1,by omega,by omega,?_⟩
      have ej : j = n+1 := by omega
      rw [ej,Nat.succ_mul,Nat.one_mul]
      have : w+d = D := by unfold d; omega
      omega

theorem sharp {n D w : Nat} (hn : 0 < n) (hw : w < D) :
    Reads n D w ↔ w ≤ n*(D-w) := by
  refine ⟨fun e => ?_,reads_of_le hn hw⟩
  apply Nat.le_of_not_gt
  intro wide
  obtain ⟨S,h,miss,bad⟩ := obstruction hw wide
  exact miss ((e S h 0 (Nat.zero_le w)).mp bad)

def Equivalent (n D w : Nat) (S T : Nat → Prop) : Prop :=
  ∀ F : Nat → Prop, (∀ y, F y → w < y) →
    (Bad n D (Append S F) ↔ Bad n D (Append T F))

/-- Injection into continuation classes. The separating tests have finite support. -/
theorem distinguish {n D w : Nat} (hn : 0 < n) (hw : w < D)
    (limit : w ≤ n*(D-w)) {S T : Nat → Prop}
    (hs : Prefix n D w S) (ht : Prefix n D w T) (e : Equivalent n D w S T) :
    ∀ i, S i ↔ T i := by
  intro i
  by_cases hi : i ≤ w
  · have reads := reads_of_le hn hw limit
    have same := e (Test n D i) (fun y h => by have := (bounds h).1; omega)
    exact (reads S hs i hi).symm.trans (same.trans (reads T ht i hi))
  · exact iff_of_false (fun a => hi (hs.1 i a)) (fun a => hi (ht.1 i a))

private theorem transport {n D w : Nat} {S T F : Nat → Prop}
    (hs : Prefix n D w S) (past : ∀ i, w < i+(n+1)*D → S i → T i)
    (hf : ∀ y, F y → w < y) (bad : Bad n D (Append S F)) : Bad n D (Append T F) := by
  obtain ⟨x,d,pos,hD,all⟩ := bad
  have last : w < x+(n+1)*d := by
    apply Nat.lt_of_not_ge
    intro h
    apply hs.2
    refine ⟨x,d,pos,hD,?_⟩
    intro j hj
    have := Nat.mul_le_mul_right d hj
    exact (all j hj).resolve_right (fun f => by have := hf _ f; omega)
  refine ⟨x,d,pos,hD,?_⟩
  intro j hj
  have := Nat.mul_le_mul_left (n+1) hD
  exact (all j hj).imp_left (past _ (by omega))

theorem suffix {n D w : Nat} {S T : Nat → Prop}
    (hs : Prefix n D w S) (ht : Prefix n D w T)
    (agree : ∀ i, w < i+(n+1)*D → (S i ↔ T i)) : Equivalent n D w S T := by
  intro F hf
  exact ⟨transport hs (fun i h => (agree i h).mp) hf,
         transport ht (fun i h => (agree i h).mpr) hf⟩

/-- The largest safe zero-based right endpoint. -/
def edge (n D : Nat) : Nat := n*D/(n+1)

theorem edge_spec {n D : Nat} (hn : 0 < n) (hd : 0 < D) :
    edge n D < D ∧ edge n D ≤ n*(D-edge n D) ∧
    (n+1)*D ≤ (n+3)*(edge n D+1) := by
  let w := edge n D
  have l : w*(n+1) ≤ n*D := Nat.div_mul_le_self (n*D) (n+1)
  have u : n*D < (w+1)*(n+1) := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < n+1)).mp
    exact Nat.lt_succ_self w
  rw [Nat.mul_comm w, Nat.succ_mul] at l
  rw [Nat.mul_comm (w+1), Nat.succ_mul] at u
  have small : w < D := by
    apply Nat.lt_of_not_ge
    intro h
    have := Nat.mul_le_mul_left n h
    omega
  have safe : w ≤ n*(D-w) := by rw [Nat.mul_sub]; omega
  have half : D ≤ 2*(w+1) := by
    apply Nat.le_of_not_gt
    intro h
    have cmp : w+1 ≤ n*(w+1) := by
      have := Nat.mul_le_mul_right (w+1) hn
      rw [Nat.one_mul] at this
      omega
    have large := Nat.mul_le_mul_left n (show (w+1)+(w+1) ≤ D by omega)
    rw [Nat.mul_add] at large
    omega
  refine ⟨small,safe,?_⟩
  change (n+1)*D ≤ (n+3)*(w+1)
  simp only [Nat.succ_mul]
  omega

def chunk (w a : Nat) (S : Nat → Prop) (i : Nat) : Prop := i ≤ w ∧ S (a+i)

theorem chunk_prefix {n D w a : Nat} {S : Nat → Prop} (hs : ¬Bad n D S) :
    Prefix n D w (chunk w a S) := by
  refine ⟨fun _ h => h.1,?_⟩
  rintro ⟨x,d,hp,hD,all⟩
  apply hs
  refine ⟨a+x,d,hp,hD,?_⟩
  intro j hj
  rw [Nat.add_assoc]
  exact (all j hj).2

/-- Equality of k+1 continuation classes recovers every bit of the raw window.
Here k=n+2. Chunks beyond the last bit are implicitly padded with zeros. -/
theorem recover {n D : Nat} (hn : 0 < n) (hd : 0 < D)
    {S T : Nat → Prop} (hs : ¬Bad n D S) (ht : ¬Bad n D T)
    (agree : ∀ b : Nat, b < n+3 → Equivalent n D (edge n D)
      (chunk (edge n D) (b*(edge n D+1)) S)
      (chunk (edge n D) (b*(edge n D+1)) T)) :
    ∀ i, i < (n+1)*D → (S i ↔ T i) := by
  intro i hi
  let m := edge n D + 1
  have hm : 0 < m := Nat.succ_pos _
  obtain ⟨small,safe,cover⟩ := edge_spec hn hd
  have bound : i/m < n+3 := (Nat.div_lt_iff_lt_mul hm).mpr (Nat.lt_of_lt_of_le hi cover)
  have eq := distinguish hn small safe (chunk_prefix hs) (chunk_prefix ht) (agree (i/m) bound) (i%m)
  have rem : i%m ≤ edge n D := Nat.le_of_lt_succ (Nat.mod_lt i hm)
  have split : i/m*m + i%m = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod i m
  change (i%m ≤ edge n D ∧ S (i/m*m + i%m)) ↔ (i%m ≤ edge n D ∧ T (i/m*m + i%m)) at eq
  rw [split] at eq
  exact ⟨fun a => (eq.mp ⟨rem,a⟩).2,fun a => (eq.mpr ⟨rem,a⟩).2⟩

/-- A separator always reduces to the future tail of one crossing progression. -/
theorem separate {n D w : Nat} {S T F : Nat → Prop}
    (hs : Prefix n D w S) (hf : ∀ y, F y → w < y)
    (yes : Bad n D (Append S F)) (no : ¬Bad n D (Append T F)) :
    ∃ x d, x ≤ w ∧ 0 < d ∧ d ≤ D ∧ w < x+(n+1)*d ∧
      ∃ G : Nat → Prop, (∀ y, G y ↔ w < y ∧ ∃ j : Nat, 1 ≤ j ∧ j ≤ n+1 ∧ y=x+j*d) ∧
        (∀ y, G y → F y) ∧ Bad n D (Append S G) ∧ ¬Bad n D (Append T G) := by
  obtain ⟨x,d,hp,hD,all⟩ := yes
  have old : x ≤ w := by
    apply Nat.le_of_not_gt
    intro h
    apply no
    refine ⟨x,d,hp,hD,?_⟩
    intro j hj
    exact Or.inr ((all j hj).resolve_left (fun s => by have := hs.1 _ s; omega))
  have last : w < x+(n+1)*d := by
    apply Nat.lt_of_not_ge
    intro h
    apply hs.2
    refine ⟨x,d,hp,hD,?_⟩
    intro j hj
    have := Nat.mul_le_mul_right d hj
    exact (all j hj).resolve_right (fun f => by have := hf _ f; omega)
  let G := fun y => w < y ∧ ∃ j : Nat, 1 ≤ j ∧ j ≤ n+1 ∧ y=x+j*d
  have sub : ∀ y, G y → F y := by
    rintro y ⟨future,j,_,hj,rfl⟩
    exact (all j hj).resolve_left (fun a => by have := hs.1 _ a; omega)
  refine ⟨x,d,old,hp,hD,last,G,fun _ => Iff.rfl,sub,⟨x,d,hp,hD,?_⟩,?_⟩
  · intro j hj
    rcases all j hj with a | b
    · exact Or.inl a
    · have newer := hf _ b
      exact Or.inr ⟨newer,j,by
        apply Nat.le_of_not_gt
        intro e
        have : j = 0 := by omega
        subst j
        simp at newer
        omega,hj,rfl⟩
  · rintro ⟨a,b,pos,bd,valid⟩
    exact no ⟨a,b,pos,bd,fun j h => (valid j h).imp_right (sub _)⟩

end Probe

/-! Exact cardinality bounds for languages of finite continuations.
Positions and word lengths are natural numbers. The progression length is n+2.
The predicate for a language records rejection on a finite future support.
Complementation on those supports preserves equality of languages. -/
namespace Probe.Count
abbrev Bits := Nat → Prop
abbrev Language := Bits → Prop

def Fits (t : Nat) (S : Bits) : Prop := ∀ i, S i → i < t
def Good (n D t : Nat) (S : Bits) : Prop := Fits t S ∧ ¬Bad n D S
def shift (t : Nat) (S : Bits) : Bits := fun i => t ≤ i ∧ S (i-t)
def drop (t : Nat) (S : Bits) : Bits := fun i => S (t+i)
def lang (n D t : Nat) (S : Bits) : Language :=
  fun F => (∃ r, Fits r F) ∧ Bad n D (Append S (shift t F))
def Reach (n D : Nat) (L : Language) : Prop :=
  ∃ t S, Good n D t S ∧ L = lang n D t S

theorem shift_bad {n D t : Nat} {S : Bits} :
    Bad n D (shift t S) ↔ Bad n D S := by
  constructor
  · rintro ⟨x,d,hp,hd,all⟩
    have h := (all 0 (by omega)).1
    simp only [Nat.zero_mul, Nat.add_zero] at h
    refine ⟨x-t,d,hp,hd,?_⟩
    intro j hj
    rw [show x-t+j*d = x+j*d-t by omega]
    exact (all j hj).2
  · rintro ⟨x,d,hp,hd,all⟩
    refine ⟨t+x,d,hp,hd,?_⟩
    intro j hj
    exact ⟨by omega, by rw [show t+x+j*d-t = x+j*d by omega]; exact all j hj⟩

theorem shift_good {n D t : Nat} (r : Nat) {S : Bits} (h : Good n D t S) :
    Good n D (r+t) (shift r S) := by
  refine ⟨?_,fun b => h.2 (shift_bad.mp b)⟩
  rintro i ⟨hi,hs⟩
  have := h.1 _ hs
  omega

theorem drop_good {n D t : Nat} (r : Nat) {S : Bits} (h : Good n D t S) :
    Good n D (t-r) (drop r S) := by
  constructor
  · intro i hi
    have := h.1 (r+i) hi
    omega
  · rintro ⟨x,d,hp,hd,all⟩
    exact h.2 ⟨r+x,d,hp,hd,fun j hj => by rw [Nat.add_assoc]; exact all j hj⟩

theorem lang_shift (n D r t : Nat) (S : Bits) :
    lang n D (r+t) (shift r S) = lang n D t S := by
  funext F
  have e : Append (shift r S) (shift (r+t) F) = shift r (Append S (shift t F)) := by
    funext i
    apply propext
    unfold Append shift
    rw [← Nat.sub_sub]
    constructor
    · rintro (h|h)
      · exact ⟨h.1, Or.inl h.2⟩
      · exact ⟨by omega, Or.inr ⟨by omega,h.2⟩⟩
    · rintro ⟨h,a|b⟩
      · exact Or.inl ⟨h,a⟩
      · exact Or.inr ⟨by omega,b.2⟩
  unfold lang
  rw [e,shift_bad]

/-- Every valid prefix, including the empty prefix, has the language of
a valid word of exactly W positions. -/
theorem normalize {n D : Nat} (hd : 0 < D) {L : Language} (h : Reach n D L) :
    ∃ S, Good n D ((n+1)*D) S ∧ L = lang n D ((n+1)*D) S := by
  obtain ⟨t,S,hs,rfl⟩ := h
  let W := (n+1)*D
  have hw : 0 < W := Nat.mul_pos (by omega) hd
  let A := shift W S
  let B := drop t A
  have ha : Good n D (W+t) A := shift_good _ hs
  have hb : Good n D W B := by
    have := drop_good t ha
    rwa [Nat.add_sub_cancel] at this
  refine ⟨B,hb,?_⟩
  have hc := shift_good t hb
  rw [Nat.add_comm t W] at hc
  have same : Equivalent n D (W+t-1) A (shift t B) := by
    refine suffix ⟨fun i h => by have := ha.1 i h; omega, ha.2⟩
      ⟨fun i h => by have := hc.1 i h; omega, hc.2⟩ ?_
    intro i hi
    have hi' : t ≤ i := by change W+t-1 < i+W at hi; omega
    unfold shift B drop
    rw [Nat.add_sub_of_le hi']
    exact ⟨fun a => ⟨hi',a⟩,fun a => a.2⟩
  rw [← lang_shift n D W t S, ← lang_shift n D t W B, Nat.add_comm t W]
  funext F
  apply propext
  exact and_congr_right fun _ =>
    same (shift (W+t) F) (fun i h => by have := h.1; omega)

/-- The ordinary finite cardinality is the minimum length of a list
covering the predicate. Extraneous or duplicate entries never help. -/
def Covers {α : Type} (P : α → Prop) (xs : List α) : Prop :=
  ∀ x, P x → x ∈ xs

theorem min_exists {P : Nat → Prop} (h : ∃ a, P a) :
    ∃ a, P a ∧ ∀ b, P b → a ≤ b := by
  obtain ⟨a,ha⟩ := h
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases e : ∃ b, b < a ∧ P b
    · obtain ⟨b,hb,hp⟩ := e
      exact ih b hb hp
    · exact ⟨a,ha,fun b hb => Nat.le_of_not_gt fun lt => e ⟨b,lt,hb⟩⟩

def FiniteCover {α : Type} (P : α → Prop) := ∃ xs, Covers P xs

theorem shortest {α : Type} {P : α → Prop} (h : FiniteCover P) :
    ∃ xs, Covers P xs ∧ ∀ ys, Covers P ys → xs.length ≤ ys.length := by
  obtain ⟨xs,hx⟩ := h
  obtain ⟨_,⟨ys,hy,rfl⟩,least⟩ := min_exists
    (P := fun a => ∃ l, Covers P l ∧ a = l.length) ⟨_,xs,hx,rfl⟩
  exact ⟨ys,hy,fun l hl => least _ ⟨l,hl,rfl⟩⟩

noncomputable def best {α : Type} {P : α → Prop} (h : FiniteCover P) :=
  Classical.choose (shortest h)

theorem best_covers {α : Type} {P : α → Prop} (h : FiniteCover P) :
    Covers P (best h) := (Classical.choose_spec (shortest h)).1

theorem least_length {α : Type} {P : α → Prop} (h : FiniteCover P)
    {ys : List α} (hy : Covers P ys) : (best h).length ≤ ys.length :=
  (Classical.choose_spec (shortest h)).2 ys hy

def join (t : Nat) (A B : Bits) : Bits := fun i => if i < t then A i else B (i-t)

def products (t : Nat) (as bs : List Bits) : List Bits :=
  as.flatMap fun a => bs.map (join t a)

theorem products_length (t : Nat) (as bs : List Bits) :
    (products t as bs).length = as.length * bs.length := by
  induction as with
  | nil => simp [products]
  | cons a as ih =>
    unfold products at *
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
      Nat.add_mul, Nat.one_mul, ih, Nat.add_comm]

theorem split_mem {S : Bits} {t : Nat} {as bs : List Bits}
    (left : (fun i => i < t ∧ S i) ∈ as) (right : drop t S ∈ bs) :
    S ∈ products t as bs := by
  refine List.mem_flatMap.mpr ⟨_,left,List.mem_map.mpr ⟨_,right,?_⟩⟩
  funext i
  unfold join drop
  by_cases h : i < t
  · simp [h]
  · simp [h,Nat.add_sub_of_le (Nat.le_of_not_gt h)]

def words : Nat → List Bits
  | 0 => [fun _ => False]
  | r+1 => products 1 [fun _ => False, fun i => i = 0] (words r)

theorem enumerated {S : Bits} {t : Nat} (hs : Fits t S) : S ∈ words t := by
  induction t generalizing S with
  | zero =>
    have e : S = fun _ => False := by
      funext i
      exact propext (iff_false_intro (fun a => by have := hs i a; omega))
    simp [words,e]
  | succ t ih =>
    rw [words]
    apply split_mem
    · by_cases h : S 0
      · have e : (fun i => i < 1 ∧ S i) = fun i => i = 0 := by
          funext i
          exact propext ⟨fun a => by omega,fun a => by subst i; exact ⟨by omega,h⟩⟩
        rw [e]
        simp
      · have e : (fun i => i < 1 ∧ S i) = fun _ => False := by
          funext i
          apply propext
          exact iff_false_intro fun a => h (by rw [← show i = 0 by omega]; exact a.2)
        rw [e]
        simp
    · apply ih
      intro i hi
      have := hs (1+i) hi
      omega

theorem finite_good (n D t : Nat) : FiniteCover (Good n D t) :=
  ⟨words t,fun _ h => enumerated h.1⟩

theorem language_cover {n D : Nat} (hd : 0 < D) {xs : List Bits}
    (h : Covers (Good n D ((n+1)*D)) xs) :
    Covers (Reach n D) (xs.map (lang n D ((n+1)*D))) := by
  intro L hl
  obtain ⟨S,hs,e⟩ := normalize hd hl
  exact List.mem_map.mpr ⟨S,h _ hs,e.symm⟩

theorem finite_reach (n D : Nat) (hd : 0 < D) : FiniteCover (Reach n D) :=
  ⟨_,language_cover hd (best_covers (finite_good n D _))⟩

/-- Each valid short prefix can be reconstructed from its language. -/
def decode (n D w : Nat) (L : Language) : Bits :=
  fun i => i ≤ w ∧ L (drop (w+1) (Test n D i))

theorem decode_lang {n D w : Nat} (hn : 0 < n) (hw : w < D)
    (limit : w ≤ n*(D-w)) {S : Bits} (hs : Good n D (w+1) S) :
    decode n D w (lang n D (w+1) S) = S := by
  funext i
  have old : Prefix n D w S := ⟨fun j a => Nat.le_of_lt_succ (hs.1 _ a), hs.2⟩
  have range : ∀ j, Test n D i j → w+1 ≤ j ∧ j ≤ i+(n+1)*D := by
    rintro j ⟨r,hr,hr',rfl⟩
    have lo := Nat.mul_le_mul_right D hr
    have hi := Nat.mul_le_mul_right D hr'
    rw [Nat.one_mul] at lo
    omega
  have fin : ∃ t, Fits t (drop (w+1) (Test n D i)) :=
    ⟨i+(n+1)*D+1,fun j h => by have := (range (w+1+j) h).2; omega⟩
  have e : shift (w+1) (drop (w+1) (Test n D i)) = Test n D i := by
    funext j
    apply propext
    constructor
    · rintro ⟨hj,h⟩
      unfold drop at h
      rwa [Nat.add_sub_of_le hj] at h
    · intro h
      exact ⟨(range j h).1,by unfold drop; rwa [Nat.add_sub_of_le (range j h).1]⟩
  apply propext
  unfold decode lang
  rw [e]
  have ok := reads_of_le hn hw limit S old i
  exact ⟨fun a => (ok a.1).mp a.2.2,fun a =>
    ⟨old.1 i a,fin,(ok (old.1 i a)).mpr a⟩⟩

noncomputable def I (n D t : Nat) := (best (finite_good n D t)).length
noncomputable def M (n D : Nat) (hd : 0 < D) := (best (finite_reach n D hd)).length

theorem read_bound {n D : Nat} (hn : 0 < n) (hd : 0 < D) :
    I n D (edge n D+1) ≤ M n D hd := by
  obtain ⟨small,safe,_⟩ := edge_spec hn hd
  let xs := best (finite_reach n D hd)
  have h : Covers (Good n D (edge n D+1)) (xs.map (decode n D (edge n D))) :=
    fun S hs => List.mem_map.mpr ⟨lang n D (edge n D+1) S,
      best_covers (finite_reach n D hd) _ ⟨_,_,hs,rfl⟩,decode_lang hn small safe hs⟩
  have := least_length (finite_good _ _ _) h
  rwa [List.length_map] at this

theorem save_bound {n D : Nat} (hd : 0 < D) : M n D hd ≤ I n D ((n+1)*D) := by
  have := least_length (finite_reach n D hd)
    (language_cover hd (best_covers (finite_good n D _)))
  rwa [List.length_map] at this

def tuples (m : Nat) (xs : List Bits) : Nat → List Bits
  | 0 => [fun _ => False]
  | q+1 => products m xs (tuples m xs q)

theorem tuple_length (m : Nat) (xs : List Bits) (q : Nat) :
    (tuples m xs q).length = xs.length ^ q := by
  induction q with
  | zero => simp [tuples]
  | succ q ih => rw [tuples,products_length,ih,Nat.pow_succ,Nat.mul_comm]

theorem tuple_mem {n D t m q : Nat} {S : Bits} {xs : List Bits}
    (cover : Covers (Good n D m) xs) (hs : Good n D t S) (bound : t ≤ q*m) :
    S ∈ tuples m xs q := by
  induction q generalizing t S with
  | zero =>
    rw [Nat.zero_mul] at bound
    have e : S = fun _ => False := by
      funext i
      exact propext (iff_false_intro (fun a => by have := hs.1 i a; omega))
    simp [tuples,e]
  | succ q ih =>
    rw [tuples]
    apply split_mem
    · apply cover
      refine ⟨fun _ h => h.1,?_⟩
      rintro ⟨x,d,hp,hD,all⟩
      exact hs.2 ⟨x,d,hp,hD,fun j hj => (all j hj).2⟩
    · rw [Nat.succ_mul] at bound
      exact ih (drop_good m hs) (by omega)

theorem partition_bound {n D t m q : Nat} (bound : t ≤ q*m) :
    I n D t ≤ (I n D m)^q := by
  let xs := best (finite_good n D m)
  have h : Covers (Good n D t) (tuples m xs q) :=
    fun _ hs => tuple_mem (best_covers (finite_good _ _ _)) hs bound
  have := least_length (finite_good _ _ _) h
  rwa [tuple_length] at this

/-- On the lengths used here, even an unrestricted progression must
already have step at most D. -/
theorem unbounded {n D t : Nat} (ht : t ≤ (n+1)*D) (S : Bits) :
    Good n D t S ↔ Fits t S ∧
    ¬∃ x d : Nat, 0 < d ∧ ∀ j : Nat, j ≤ n+1 → S (x+j*d) := by
  constructor
  · rintro ⟨fits,ok⟩
    refine ⟨fits,?_⟩
    rintro ⟨x,d,hp,all⟩
    have last := fits _ (all (n+1) (by omega))
    have hD : d ≤ D := Nat.le_of_mul_le_mul_left (by omega : (n+1)*d ≤ (n+1)*D) (by omega)
    exact ok ⟨x,d,hp,hD,all⟩
  · rintro ⟨fits,ok⟩
    refine ⟨fits,?_⟩
    rintro ⟨x,d,hp,_,all⟩
    exact ok ⟨x,d,hp,all⟩

def blocks (W m : Nat) := (W+m-1)/m

theorem ceiling {W m : Nat} (hm : 0 < m) (q : Nat) :
    blocks W m ≤ q ↔ W ≤ q*m := by
  unfold blocks
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hm, Nat.succ_mul]
  omega

theorem positive (n D t : Nat) : 0 < I n D t := by
  have empty : Good n D t (fun _ => False) := by
    refine ⟨fun _ h => False.elim h,?_⟩
    rintro ⟨x,d,_,_,all⟩
    exact all 0 (by omega)
  exact List.length_pos_of_mem (best_covers (finite_good _ _ _) _ empty)

/-- Full finite chain of the state-count theorem. The number of terms
is k=n+2. The rejecting sink is excluded. -/
theorem state_count {n D : Nat} (hn : 0 < n) (hd : 0 < D) :
    let m := edge n D+1
    let W := (n+1)*D
    let q := blocks W m
    I n D m ≤ M n D hd ∧ M n D hd ≤ I n D W ∧
      I n D W ≤ I n D m ^ q ∧ I n D m ^ q ≤ M n D hd ^ (n+3) := by
  have hm := Nat.succ_pos (edge n D)
  have h := read_bound hn hd
  have q := (ceiling hm (n+3)).mpr (edge_spec hn hd).2.2
  exact ⟨h,save_bound hd,partition_bound ((ceiling hm _).mp (Nat.le_refl _)),
    Nat.le_trans (Nat.pow_le_pow_left h _)
      (Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (positive _ _ _) h) q)⟩

theorem recognition {n D : Nat} (hn : 0 < n) (hd : 0 < D) :
    M n D hd ≤ I n D ((n+1)*D) ∧ I n D ((n+1)*D) ≤ M n D hd ^ (n+3) :=
  ⟨save_bound hd,Nat.le_trans (partition_bound (edge_spec hn hd).2.2)
    (Nat.pow_le_pow_left (read_bound hn hd) _)⟩

end Probe.Count

namespace Probe.Count

def Sub (A B : Bits) := ∀ i, A i → B i

/-- Future portion of an eligible progression crossing the cut after w. -/
def Tail (n D w : Nat) (S G : Bits) : Prop :=
  ∃ x d : Nat, x ≤ w ∧ 0 < d ∧ d ≤ D ∧ w < x+(n+1)*d ∧
    (∀ j : Nat, j ≤ n+1 → x+j*d ≤ w → S (x+j*d)) ∧
    (∀ y, G y ↔ w < y ∧ ∃ j : Nat, 1 ≤ j ∧ j ≤ n+1 ∧ y = x+j*d)

def Minimal (n D w : Nat) (S G : Bits) : Prop :=
  Tail n D w S G ∧ ∀ H, Tail n D w S H → Sub H G → H = G

theorem tail_range {n D w : Nat} {S G : Bits} (h : Tail n D w S G) :
    ∀ y, G y → w < y ∧ y ≤ w+(n+1)*D := by
  obtain ⟨x,d,hx,_,hd,_,_,eq⟩ := h
  intro y hg
  obtain ⟨hi,j,_,hj,rfl⟩ := (eq _).mp hg
  have := Nat.mul_le_mul hj hd
  exact ⟨hi,by omega⟩

theorem tail_clean {n D w : Nat} {S G : Bits} (h : Tail n D w S G) :
    ¬Bad n D G := by
  obtain ⟨x,d,_,hd,_,_,_,eq⟩ := h
  rintro ⟨z,e,he,_,all⟩
  obtain ⟨_,a,ha,_,ea⟩ := (eq _).mp (all 0 (by omega))
  obtain ⟨_,b,_,_,eb⟩ := (eq _).mp (all 1 (by omega))
  obtain ⟨_,c,_,hc,ec⟩ := (eq _).mp (all (n+1) (by omega))
  simp only [Nat.zero_mul,Nat.add_zero,Nat.one_mul] at ea eb
  have increasing : a < b := by
    apply Nat.lt_of_not_ge
    intro e'
    have := Nat.mul_le_mul_right d e'
    omega
  have step := Nat.mul_le_mul_right d increasing
  rw [Nat.succ_mul] at step
  have diff : d ≤ e := by omega
  have := Nat.mul_le_mul_left (n+1) diff
  have := Nat.mul_le_mul_right d hc
  have := Nat.mul_le_mul_right d ha
  rw [Nat.one_mul] at this
  omega

theorem tail_bad {n D w : Nat} {S G F : Bits} (h : Tail n D w S G) (sub : Sub G F) :
    Bad n D (Append S F) := by
  obtain ⟨x,d,hx,hp,hd,_,old,eq⟩ := h
  refine ⟨x,d,hp,hd,?_⟩
  intro j hj
  by_cases past : x+j*d ≤ w
  · exact Or.inl (old j hj past)
  · have pos : 1 ≤ j := by
      by_cases e : j = 0
      · subst j
        simp at past
        omega
      · omega
    exact Or.inr (sub _ ((eq _).mpr ⟨by omega,j,pos,hj,rfl⟩))

theorem has_tail {n D w : Nat} {S F : Bits} (hs : Prefix n D w S)
    (hf : ∀ y, F y → w < y) (clean : ¬Bad n D F) (h : Bad n D (Append S F)) :
    ∃ G, Tail n D w S G ∧ Sub G F := by
  obtain ⟨x,d,hp,hd,all⟩ := h
  have old : x ≤ w := by
    apply Nat.le_of_not_gt
    intro past
    exact clean ⟨x,d,hp,hd,fun j hj =>
      (all j hj).resolve_left (fun a => by have := hs.1 _ a; omega)⟩
  have later : w < x+(n+1)*d := by
    apply Nat.lt_of_not_ge
    intro early
    apply hs.2
    refine ⟨x,d,hp,hd,?_⟩
    intro j hj
    have := Nat.mul_le_mul_right d hj
    exact (all j hj).resolve_right (fun a => by have := hf _ a; omega)
  refine ⟨fun y => w < y ∧ ∃ j : Nat, 1 ≤ j ∧ j ≤ n+1 ∧ y=x+j*d,
    ⟨x,d,old,hp,hd,later,?_,fun _ => Iff.rfl⟩,?_⟩
  · intro j hj le
    exact (all j hj).resolve_right fun a => by have := hf _ a; omega
  · rintro y ⟨hy,j,_,hj,rfl⟩
    exact (all j hj).resolve_left (fun a => by have := hs.1 _ a; omega)

open Classical in
noncomputable def weight (G : Bits) : Nat → Nat
  | 0 => 0
  | r+1 => weight G r + (if G r then 1 else 0)

theorem compare_weight {G H : Bits} (sub : Sub G H) (r : Nat) :
    weight G r ≤ weight H r ∧
    (weight H r ≤ weight G r → ∀ i, i < r → H i → G i) := by
  classical
  induction r with
  | zero => exact ⟨Nat.le_refl _, fun _ i hi => by omega⟩
  | succ r ih =>
    rw [weight,weight]
    by_cases hg : G r
    · rw [ite_eq_left hg, ite_eq_left (sub _ hg)]
      exact ⟨by omega,fun _ i hi a => by
        by_cases e : i = r
        · rwa [e]
        · exact ih.2 (by omega) _ (by omega) a⟩
    · rw [ite_eq_right hg]
      by_cases hh : H r
      · rw [ite_eq_left hh]
        exact ⟨by omega,fun _ => by omega⟩
      · rw [ite_eq_right hh]
        exact ⟨by omega,fun _ i hi a => by
          have : i ≠ r := fun e => hh (e ▸ a)
          exact ih.2 (by omega) _ (by omega) a⟩

theorem minimize {n D w : Nat} {S F : Bits} (h : ∃ G, Tail n D w S G ∧ Sub G F) :
    ∃ G, Minimal n D w S G ∧ Sub G F := by
  let r := w+(n+1)*D+1
  obtain ⟨A,ha,af⟩ := h
  obtain ⟨_,⟨G,hg,gf,rfl⟩,least⟩ := min_exists
    (P := fun a => ∃ G, Tail n D w S G ∧ Sub G F ∧ a = weight G r)
    ⟨_,A,ha,af,rfl⟩
  refine ⟨G,⟨hg,?_⟩,gf⟩
  intro H hh sub
  have min := least _ ⟨H,hh,fun i a => gf _ (sub i a),rfl⟩
  funext i
  exact propext ⟨sub i,fun a => (compare_weight sub r).2 min i
    (Nat.lt_succ_of_le (tail_range hg i a).2) a⟩

theorem tail_transfer {n D w : Nat} {S T : Bits}
    (ht : Prefix n D w T) (e : lang n D (w+1) S = lang n D (w+1) T)
    {G : Bits} (h : Tail n D w S G) : ∃ H, Tail n D w T H ∧ Sub H G := by
  have range := tail_range h
  have eq : shift (w+1) (drop (w+1) G) = G := by
    funext i
    apply propext
    constructor
    · rintro ⟨le,a⟩
      unfold drop at a
      rwa [Nat.add_sub_of_le le] at a
    · intro a
      have le : w+1 ≤ i := (range i a).1
      exact ⟨le,by unfold drop; rwa [Nat.add_sub_of_le le]⟩
  have bad : lang n D (w+1) S (drop (w+1) G) := by
    refine ⟨⟨w+(n+1)*D+1,fun i a => by have := (range (w+1+i) a).2; omega⟩,?_⟩
    rw [eq]
    exact tail_bad h (fun _ a => a)
  rw [e] at bad
  have transferred := bad.2
  rw [eq] at transferred
  exact has_tail ht (fun i a => (range i a).1) (tail_clean h) transferred

theorem minimal_transfer {n D w : Nat} {S T : Bits}
    (hs : Prefix n D w S) (ht : Prefix n D w T)
    (e : lang n D (w+1) S = lang n D (w+1) T)
    {G : Bits} (h : Minimal n D w S G) : Minimal n D w T G := by
  obtain ⟨H,hh,hg⟩ := tail_transfer ht e h.1
  have eq : ∀ A, Tail n D w T A → Sub A G → A = G := by
    intro A ha sub
    obtain ⟨B,hb,ba⟩ := tail_transfer hs e.symm ha
    have bg := h.2 B hb (fun i a => sub i (ba i a))
    rw [bg] at ba
    funext i
    exact propext ⟨sub i,ba i⟩
  exact ⟨eq _ hh hg ▸ hh,eq⟩

theorem preserves_bad {n D w : Nat} {S T F : Bits} (hs : Prefix n D w S)
    (same : ∀ G, Minimal n D w S G → Minimal n D w T G)
    (future : ∀ i, F i → w < i) (bad : Bad n D (Append S F)) :
    Bad n D (Append T F) := by
  by_cases h : Bad n D F
  · obtain ⟨x,d,hp,hd,all⟩ := h
    exact ⟨x,d,hp,hd,fun j hj => Or.inr (all j hj)⟩
  · obtain ⟨G,hg,sub⟩ := minimize (has_tail hs future h bad)
    exact tail_bad (same _ hg).1 sub

/-- Equality on finite continuations is equivalent to equality of the
families of inclusion-minimal future portions of crossing progressions. -/
theorem antichain {n D w : Nat} {S T : Bits}
    (hs : Prefix n D w S) (ht : Prefix n D w T) :
    lang n D (w+1) S = lang n D (w+1) T ↔
      ∀ G, Minimal n D w S G ↔ Minimal n D w T G := by
  constructor
  · exact fun e _ => ⟨minimal_transfer hs ht e,minimal_transfer ht hs e.symm⟩
  · intro same
    funext F
    have future : ∀ i, shift (w+1) F i → w < i := fun _ a => a.1
    apply propext
    exact and_congr_right fun _ =>
      ⟨preserves_bad hs (fun G => (same G).mp) future,
       preserves_bad ht (fun G => (same G).mpr) future⟩

end Probe.Count

#print axioms Probe.sharp
#print axioms Probe.distinguish
#print axioms Probe.suffix
#print axioms Probe.recover
#print axioms Probe.separate
#print axioms Probe.Count.normalize
#print axioms Probe.Count.decode_lang
#print axioms Probe.Count.unbounded
#print axioms Probe.Count.state_count
#print axioms Probe.Count.recognition
#print axioms Probe.Count.antichain
