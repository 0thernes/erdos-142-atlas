import Thin

set_option autoImplicit false
namespace Peak
open Uniform (r)

structure Stage where
  n : Nat
  s : List Nat
  ok : Good s n

def Unbounded (E : Nat → Prop) : Prop := ∀ b, ∃ n, b ≤ n ∧ E n

def Next (D E : Nat → Prop) (m : Nat → Nat) (a : Nat) (p q : Stage) : Prop :=
  ∃ l, D l ∧ E q.n ∧ p.n < l ∧ l < q.n ∧
    (∀ x, x < l → (x ∈ q.s ↔ x ∈ p.s)) ∧
    2*l ∈ q.s ∧ a * p.s.length ≤ r l ∧
    a * m q.n ≤ a * q.s.length + r q.n ∧ a * q.s.length ≤ a * m q.n + r q.n

theorem step (hs : Sparse) {D E : Nat → Prop} (hd : Unbounded D) (he : Unbounded E)
    (m : Nat → Nat) (hm : ∀ n, m n ≤ r n) (a : Nat) (p : Stage) : ∃ q, Next D E m a p q := by
  obtain ⟨l, hl, dl⟩ := hd (p.n + 1 + 3^(a*p.s.length))
  have good : Good p.s l := by
    refine ⟨p.ok.1, ?_, p.ok.2.2⟩
    intro x hx
    exact Nat.lt_trans (p.ok.2.1 x hx) (Nat.lt_of_succ_le (Nat.le_trans (Nat.le_add_right _ _) hl))
  have pl : p.n < l := Nat.lt_of_succ_le (Nat.le_trans (Nat.le_add_right _ _) hl)
  have pos : 0 < l := Nat.lt_of_le_of_lt (Nat.zero_le _) pl
  let seed := Uniform.joinBlock p.s [0] l
  have seedOk : Good seed (3*l) :=
    Uniform.glue good (show Uniform.Good [0] l by simp [Uniform.Good, Uniform.Free, pos])
  obtain ⟨b, ext⟩ := targeted hs seed (3*l) a seedOk
  obtain ⟨n, hn, en⟩ := he (l + 1 + b)
  obtain ⟨T, hT, eq, ap⟩ := ext n (by omega) (m n) (hm n)
  refine ⟨⟨n,T,hT⟩, l, dl, en, pl, show l < n from
    Nat.lt_of_succ_le (Nat.le_trans (Nat.le_add_right _ _) hn), ?_, ?_, grows _ _ (by omega), ap⟩
  · intro x hx
    change x ∈ T ↔ x ∈ p.s
    rw [eq x (by omega)]
    have ne : x ≠ 2*l := by omega
    simp [seed, Uniform.joinBlock, ne]
  · exact (eq (2*l) (by omega)).mpr (by simp [seed, Uniform.joinBlock])

noncomputable def initial (A : Nat → Prop) (n : Nat) : List Nat := by
  classical
  exact (List.range n).filter (fun x => decide (A x))

noncomputable def card (A : Nat → Prop) (n : Nat) := (initial A n).length

def Avoids (A : Nat → Prop) : Prop :=
  ∀ x y z, A x → A y → A z → x < y → y < z → x + z ≠ 2*y

theorem inPrefix (A : Nat → Prop) (n x : Nat) :
    x ∈ initial A n ↔ x < n ∧ A x := by
  classical
  simp [initial]

theorem nd (A : Nat → Prop) (n : Nat) : (initial A n).Nodup := by
  classical
  exact List.nodup_range.sublist (List.filter_sublist ..)

theorem bounded {A : Nat → Prop} (ha : Avoids A) (n : Nat) : card A n ≤ r n := by
  apply Uniform.upper
  refine ⟨nd A n, fun x hx => ((inPrefix A n x).mp hx).1, ?_⟩
  intro x hx y hy z hz
  exact ha x y z ((inPrefix A n x).mp hx).2 ((inPrefix A n y).mp hy).2
    ((inPrefix A n z).mp hz).2

theorem same {A : Nat → Prop} {S : List Nat} {n : Nat} (hS : Good S n)
    (eq : ∀ x, x < n → (A x ↔ x ∈ S)) : card A n = S.length := by
  apply Nat.le_antisymm
  · apply (nd A n).length_le_of_subset
    intro x hx
    obtain ⟨h, e⟩ := (inPrefix A n x).mp hx
    exact (eq x h).mp e
  · apply hS.1.length_le_of_subset
    intro x hx
    have h := hS.2.1 x hx
    exact (inPrefix A n x).mpr ⟨h, (eq x h).mpr hx⟩

theorem schedule (hs : Sparse) (S : List Nat) (M : Nat) (hS : Good S M)
    (D E : Nat → Nat → Prop) (a : Nat → Nat)
    (m : Nat → Nat → Nat) (hm : ∀ i n, m i n ≤ r n)
    (hd : ∀ i, Unbounded (D i)) (he : ∀ i, Unbounded (E i)) :
    ∃ A : Nat → Prop, Avoids A ∧ Unbounded A ∧ (∀ x, x < M → (A x ↔ x ∈ S)) ∧
    ∃ L H : Nat → Nat, M < L 0 ∧ ∀ i, D i (L i) ∧ E i (H i) ∧
      L i < H i ∧ H i < L (i+1) ∧
      a i * card A (L i) ≤ r (L i) ∧
      a i * m i (H i) ≤ a i * card A (H i) + r (H i) ∧
      a i * card A (H i) ≤ a i * m i (H i) + r (H i) := by
  classical
  let f := fun i p => Classical.choose (step hs (hd i) (he i) (m i) (hm i) (a i) p)
  let P : Nat → Stage := Nat.rec ⟨M,S,hS⟩ f
  have nx (i : Nat) : Next (D i) (E i) (m i) (a i) (P i) (P (i+1)) :=
    Classical.choose_spec (step hs (hd i) (he i) (m i) (hm i) (a i) (P i))
  let L := fun i => Classical.choose (nx i)
  have h (i : Nat) : D i (L i) ∧ E i (P (i+1)).n ∧ (P i).n < L i ∧
      L i < (P (i+1)).n ∧ (∀ x, x < L i → (x ∈ (P (i+1)).s ↔ x ∈ (P i).s)) ∧
      2*L i ∈ (P (i+1)).s ∧ a i * (P i).s.length ≤ r (L i) ∧
      a i * m i (P (i+1)).n ≤ a i * (P (i+1)).s.length + r (P (i+1)).n ∧
      a i * (P (i+1)).s.length ≤ a i * m i (P (i+1)).n + r (P (i+1)).n :=
    Classical.choose_spec (nx i)
  have up (i : Nat) : (P i).n < (P (i+1)).n :=
    Nat.lt_trans (h i).2.2.1 (h i).2.2.2.1
  have chain (i j : Nat) (ij : i ≤ j) :
      (P i).n ≤ (P j).n ∧ ∀ x, x < (P i).n → (x ∈ (P j).s ↔ x ∈ (P i).s) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ij
    clear ij
    induction k with
    | zero => exact ⟨Nat.le_refl _, fun _ _ => Iff.rfl⟩
    | succ k ih =>
      let j := i+k
      refine ⟨Nat.le_trans ih.1 (Nat.le_of_lt (up j)), ?_⟩
      intro x hx
      exact ((h j).2.2.2.2.1 x (Nat.lt_trans (Nat.lt_of_lt_of_le hx ih.1)
        (h j).2.2.1)).trans (ih.2 x hx)
  let A := fun x => ∃ i, x ∈ (P i).s
  have agrees (i x : Nat) (hx : x < (P i).n) : A x ↔ x ∈ (P i).s := by
    refine ⟨?_, fun hxi => ⟨i,hxi⟩⟩
    rintro ⟨j, hj⟩
    rcases Nat.le_total i j with ij | ji
    · exact ((chain i j ij).2 x hx).mp hj
    · exact ((chain j i ji).2 x ((P j).ok.2.1 x hj)).mpr hj
  have height (i : Nat) : i ≤ (P i).n := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => have := up i; omega
  have good : Avoids A := by
    intro x y z hx hy hz xy yz
    have := height (z+1)
    exact (P (z+1)).ok.2.2 x ((agrees (z+1) x (by omega)).mp hx)
      y ((agrees (z+1) y (by omega)).mp hy) z ((agrees (z+1) z (by omega)).mp hz) xy yz
  have infinite : Unbounded A := by
    intro b
    have t := height b
    have u := (h b).2.2.1
    exact ⟨2*L b, by omega, b+1, (h b).2.2.2.2.2.1⟩
  refine ⟨A, good, infinite, agrees 0, L, fun i => (P (i+1)).n, (h 0).2.2.1, ?_⟩
  intro i
  obtain ⟨d, e, u, v, w, _, lo, hi⟩ := h i
  have old : Good (P i).s (L i) :=
    ⟨(P i).ok.1, fun x hx => Nat.lt_trans ((P i).ok.2.1 x hx) u, (P i).ok.2.2⟩
  have low : card A (L i) = (P i).s.length :=
    same old (fun x hx => (agrees (i+1) x (Nat.lt_trans hx v)).trans (w x hx))
  have high := same (P (i+1)).ok (agrees (i+1))
  refine ⟨d, e, v, (h (i+1)).2.2.1, ?_, ?_⟩
  · rw [low]
    exact lo
  · rw [high]
    exact hi

end Peak
