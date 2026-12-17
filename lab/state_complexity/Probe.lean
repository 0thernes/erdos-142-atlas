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
#print axioms Probe.sharp
#print axioms Probe.distinguish
#print axioms Probe.suffix
#print axioms Probe.recover
#print axioms Probe.separate
