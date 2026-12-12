-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Tactic.Ring

/-! Exact induced arithmetic progressions in a digit-encoded triangle. -/

namespace E1.Triangle

def L (k : ℕ) := k * (k-1)
def B (k : ℕ) := 2 * L k + 1

/-- Three sampled sides of 0 ≤ y ≤ x ≤ L. -/
def Point (k x y : ℕ) : Prop :=
  (∃ j ≤ k, x = j * (k-1) ∧ y = 0) ∨
  (∃ j ≤ k, x = L k ∧ y = j * (k-1)) ∨
  (∃ j < k, x = j*k ∧ y = j*k)

def Host (k n : ℕ) : Prop :=
  ∃ x y, Point k x y ∧ n = x + B k * y

private theorem shape {k x y : ℕ} (h : Point k x y) :
    y ≤ x ∧ x ≤ L k ∧ (y = 0 ∨ x = L k ∨ x = y) := by
  rcases h with ⟨j,hj,rfl,rfl⟩ | ⟨j,hj,rfl,rfl⟩ | ⟨j,hj,rfl,rfl⟩
  · exact ⟨Nat.zero_le _, Nat.mul_le_mul_right _ hj, Or.inl rfl⟩
  · exact ⟨Nat.mul_le_mul_right _ hj, le_rfl, Or.inr (Or.inl rfl)⟩
  · refine ⟨le_rfl, ?_, Or.inr (Or.inr rfl)⟩
    rw [L, Nat.mul_comm k (k-1)]
    exact Nat.mul_le_mul_right _ (by omega)

private theorem unpack {b x y z w : ℕ} (hx : x < b) (hz : z < b)
    (h : x + b*y = z + b*w) : x = z ∧ y = w := by
  have eq : y = w := by
    rcases lt_trichotomy y w with h' | h' | h'
    · have le := Nat.mul_le_mul_left b (show y+1 ≤ w from h')
      rw [Nat.mul_add, Nat.mul_one] at le
      omega
    · exact h'
    · have le := Nat.mul_le_mul_left b (show w+1 ≤ y from h')
      rw [Nat.mul_add, Nat.mul_one] at le
      omega
  subst w
  exact ⟨by omega,rfl⟩

/-- Each coordinate has vanishing second differences on a digit-encoded AP. -/
theorem no_carry {k a d : ℕ} {x y : ℕ → ℕ}
    (p : ∀ i < k, Point k (x i) (y i))
    (e : ∀ i < k, a+i*d = x i + B k * y i) (i : ℕ) (hi : i+2 < k) :
    x i + x (i+2) = x (i+1) + x (i+1) ∧
    y i + y (i+2) = y (i+1) + y (i+1) := by
  have u := (shape (p i (by omega))).2.1
  have v := (shape (p (i+1) (by omega))).2.1
  have w := (shape (p (i+2) hi)).2.1
  apply unpack (b := B k) (by unfold B; omega) (by unfold B; omega)
  calc
    _ = (x i + B k * y i) + (x (i+2) + B k * y (i+2)) := by ring
    _ = (x (i+1) + B k * y (i+1)) + (x (i+1) + B k * y (i+1)) := by
      rw [← e i (by omega), ← e (i+2) hi, ← e (i+1) (by omega)]
      ring
    _ = _ := by ring

private theorem spread {k : ℕ} (hk : 3 ≤ k) (f : ℕ → ℕ)
    (start : f 1 = 0)
    (step : ∀ i, i + 2 < k → f i + f (i+2) = f (i+1) + f (i+1)) :
    ∀ i < k, f i = 0 := by
  intro i
  induction i using Nat.twoStepInduction with
  | zero =>
    have h := step 0 (by omega)
    simp only [start] at h
    omega
  | one => exact fun _ => start
  | more i _ ih =>
    intro hi
    have h := step i hi
    rw [ih (by omega)] at h
    omega

/-- The second term is on a supporting line. Its nonnegative affine
    distance from that line vanishes throughout the progression. -/
theorem one_side {k a d : ℕ} (hk : 3 ≤ k) {x y : ℕ → ℕ}
    (p : ∀ i < k, Point k (x i) (y i))
    (e : ∀ i < k, a+i*d = x i + B k * y i) :
    (∀ i < k, y i = 0) ∨ (∀ i < k, x i = L k) ∨ (∀ i < k, x i = y i) := by
  have co := no_carry p e
  rcases (shape (p 1 (by omega))).2.2 with h | h | h
  · exact Or.inl (spread hk y h (fun i hi => (co i hi).2))
  · right; left
    have hv := spread hk (fun i => L k - x i) (by omega) (by
      intro i hi
      have u := (shape (p i (by omega))).2.1
      have v := (shape (p (i+1) (by omega))).2.1
      have w := (shape (p (i+2) hi)).2.1
      have t := (co i hi).1
      omega)
    intro i hi
    have := hv i hi
    have := (shape (p i hi)).2.1
    omega
  · right; right
    have hv := spread hk (fun i => x i - y i) (by omega) (by
      intro i hi
      have u := (shape (p i (by omega))).1
      have v := (shape (p (i+1) (by omega))).1
      have w := (shape (p (i+2) hi)).1
      obtain ⟨t, t'⟩ := co i hi
      omega)
    intro i hi
    have := hv i hi
    have := (shape (p i hi)).1
    omega

private theorem window {k a d c s n : ℕ} (hk : 3 ≤ k) (hd : 0 < d)
    (hn : n ≤ k) (hs : 0 < s)
    (h : ∀ i < k, ∃ j ≤ n, a + i*d = c + j*s) :
    d = s ∧ (a = c ∨ (n = k ∧ a = c+s)) := by
  obtain ⟨j,_,e⟩ := h 0 (by omega)
  obtain ⟨j',_,e'⟩ := h 1 (by omega)
  obtain ⟨l,hl,el⟩ := h (k-1) (by omega)
  rw [Nat.zero_mul,Nat.add_zero] at e
  rw [Nat.one_mul] at e'
  have hlt : j < j' := Nat.lt_of_mul_lt_mul_right (by omega : j*s < j'*s)
  have hnext : j' = j+1 := by
    by_contra hne
    have first := Nat.mul_le_mul_right s (show j+2 ≤ j' by omega)
    rw [Nat.add_mul,Nat.two_mul] at first
    have last := Nat.mul_le_mul_left (k-1) (show 2*s ≤ d by omega)
    rw [← Nat.mul_assoc] at last
    have up := Nat.mul_le_mul_right s (show l ≤ k by omega)
    have gap := Nat.mul_lt_mul_of_pos_right (show k < (k-1)*2 by omega) hs
    omega
  rw [hnext,Nat.add_mul,Nat.one_mul] at e'
  have de : d = s := by omega
  refine ⟨de,?_⟩
  rw [de,e, Nat.add_assoc, ← Nat.add_mul] at el
  have jl : j+(k-1) = l := Nat.eq_of_mul_eq_mul_right hs (Nat.add_left_cancel el)
  rcases (show j = 0 ∨ (n = k ∧ j = 1) by omega) with hz | ⟨hkn,hj⟩
  · left; simpa [hz] using e
  · right; exact ⟨hkn,by simpa [hj] using e⟩

private theorem hor {k x y : ℕ} (p : Point k x y) (h : y = 0) :
    ∃ j ≤ k, x = j * (k-1) := by
  rcases p with ⟨j,hj,hx,_⟩ | ⟨_,_,hx,_⟩ | ⟨_,_,hx,hy⟩
  · exact ⟨j,hj,hx⟩
  · exact ⟨k,le_rfl,hx⟩
  · exact ⟨0,Nat.zero_le _,by omega⟩

private theorem vert {k x y : ℕ} (p : Point k x y) (h : x = L k) :
    ∃ j ≤ k, y = j * (k-1) := by
  rcases p with ⟨_,_,_,hy⟩ | ⟨j,hj,_,hy⟩ | ⟨_,_,hx,hy⟩
  · exact ⟨0,Nat.zero_le _,by omega⟩
  · exact ⟨j,hj,hy⟩
  · exact ⟨k,le_rfl,by change y = L k; omega⟩

private theorem diag {k x y : ℕ} (p : Point k x y) (h : x = y) :
    ∃ j ≤ k-1, x = j * k := by
  rcases p with ⟨_,_,_,hy⟩ | ⟨_,_,hx,_⟩ | ⟨j,hj,hx,_⟩
  · exact ⟨0,Nat.zero_le _,by omega⟩
  · exact ⟨k-1,le_rfl,hx.trans (Nat.mul_comm k (k-1))⟩
  · exact ⟨j,by omega,hx⟩

/-- First term and positive difference for each of the five windows. -/
def Windows (k a d : ℕ) : Prop :=
  (d = k-1 ∧ (a = 0 ∨ a = k-1)) ∨
  (d = B k * (k-1) ∧ (a = L k ∨ a = L k + B k * (k-1))) ∨
  (d = k + B k * k ∧ a = 0)

theorem classify {k a d : ℕ} (hk : 3 ≤ k) (hd : 0 < d)
    (h : ∀ i < k, Host k (a+i*d)) : Windows k a d := by
  have ex : ∀ i, ∃ x y, i < k → Point k x y ∧ a+i*d = x + B k*y := by
    intro i
    by_cases hi : i < k
    · obtain ⟨x,y,hxy⟩ := h i hi
      exact ⟨x,y, fun _ => hxy⟩
    · exact ⟨0,0,fun h' => False.elim (hi h')⟩
  let x := fun i => Classical.choose (ex i)
  let y := fun i => Classical.choose (Classical.choose_spec (ex i))
  have xy : ∀ i < k, Point k (x i) (y i) ∧ a+i*d = x i + B k*y i :=
    fun i => Classical.choose_spec (Classical.choose_spec (ex i))
  have p := fun i hi => (xy i hi).1
  have e := fun i hi => (xy i hi).2
  have hB : 0 < B k := by unfold B; omega
  rcases one_side hk p e with side | side | side
  · have w := window (c := 0) (s := k-1) hk hd le_rfl (by omega) (by
      intro i hi
      obtain ⟨j,hj,hx⟩ := hor (p i hi) (side i hi)
      exact ⟨j,hj,by rw [e i hi,side i hi,hx]; simp⟩)
    exact Or.inl ⟨w.1,by omega⟩
  · have w := window (c := L k) (s := B k*(k-1)) hk hd le_rfl
        (Nat.mul_pos hB (by omega)) (by
      intro i hi
      obtain ⟨j,hj,hy⟩ := vert (p i hi) (side i hi)
      exact ⟨j,hj,by rw [e i hi,side i hi,hy]; ring⟩)
    exact Or.inr (Or.inl ⟨w.1,by omega⟩)
  · have w := window (c := 0) (s := k+B k*k) (n := k-1) hk hd (by omega)
        (by omega) (by
      intro i hi
      obtain ⟨j,hj,hx⟩ := diag (p i hi) (side i hi)
      exact ⟨j,hj,by rw [e i hi,← side i hi,hx]; ring⟩)
    exact Or.inr (Or.inr ⟨w.1,by omega⟩)

theorem induced {k a d : ℕ} (hk : 3 ≤ k) :
    (0 < d ∧ ∀ i < k, Host k (a+i*d)) ↔ Windows k a d := by
  refine ⟨fun h => classify hk h.1 h.2, ?_⟩
  have hB : 0 < B k := by unfold B; omega
  rintro (⟨rfl,rfl | rfl⟩ | ⟨rfl,rfl | rfl⟩ | ⟨rfl,rfl⟩)
  · refine ⟨by omega, fun i hi => ⟨i*(k-1),0, Or.inl ⟨i,hi.le,rfl,rfl⟩,?_⟩⟩
    ring
  · refine ⟨by omega, fun i hi =>
      ⟨(i+1)*(k-1),0, Or.inl ⟨i+1,hi,rfl,rfl⟩,?_⟩⟩
    ring
  · refine ⟨Nat.mul_pos hB (by omega), fun i hi =>
      ⟨L k,i*(k-1), Or.inr (Or.inl ⟨i,hi.le,rfl,rfl⟩),?_⟩⟩
    ring
  · refine ⟨Nat.mul_pos hB (by omega), fun i hi =>
      ⟨L k,(i+1)*(k-1), Or.inr (Or.inl ⟨i+1,hi,rfl,rfl⟩),?_⟩⟩
    ring
  · refine ⟨by omega, fun i hi => ⟨i*k,i*k,Or.inr (Or.inr ⟨i,hi,rfl,rfl⟩),?_⟩⟩
    ring

#print axioms no_carry
#print axioms one_side
#print axioms induced

end E1.Triangle
