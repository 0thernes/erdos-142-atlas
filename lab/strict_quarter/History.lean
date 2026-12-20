import Std

set_option autoImplicit false

namespace Strict

private def Single (m R g : Nat → Nat) (i : Nat) : Prop :=
  m (i+1) = 3*m i ∧ R (i+1) ≤ 3*R i ∧ g (i+1)+2*R (i+1) = g i+6*R i

/-- A block with multiplier a. Its total error is paid at the right endpoint. -/
private structure Block (m R g : Nat → Nat) (j i a : Nat) : Prop where
  mass : m i = a * m j
  upper : R i ≤ a * R j
  lower : 2 * (a * R j) ≤ 2 * R i + a * g i
  mono : g j ≤ g i

private theorem emptyBlock (m R g : Nat → Nat) (i : Nat) : Block m R g i i 1 := by
  constructor <;> simp

private theorem prependSingle {m R g : Nat → Nat} {j i a : Nat}
    (hs : Single m R g j) (b : Block m R g (j+1) i a) :
    Block m R g j i (a*3) := by
  obtain ⟨hm, hr, he⟩ := hs
  obtain ⟨mass, upper, lower, mono⟩ := b
  constructor
  · rw [mass, hm, Nat.mul_assoc]
  · rw [Nat.mul_assoc]
    exact Nat.le_trans upper (Nat.mul_le_mul_left a hr)
  · have h := Nat.mul_le_mul_left a (show 2 * (3 * R j) ≤ 2 * R (j+1) + g i by omega)
    rw [Nat.mul_add, Nat.mul_left_comm a 2, Nat.mul_left_comm a 2] at h
    rw [Nat.mul_assoc a, Nat.mul_comm a 3, Nat.mul_assoc 3]
    omega
  · omega

section
variable {m R g : Nat → Nat}
    (ini : R 0 ≤ 10*g 0)
    (weak : ∀ i, Single m R g i ∨ R (i+1) ≤ 10*g (i+1))

include ini weak in
/-- Every step in the final L places must be single. -/
private theorem traceBack (L i : Nat) (h : 1000000*3^L*g i < R i) :
    ∃ k, i = k + L ∧ 1000000*g k < R k ∧
      ∀ t, k ≤ t → t ≤ i → 10*g t < R t := by
  induction L generalizing i with
  | zero =>
    rw [Nat.pow_zero, Nat.mul_one] at h
    refine ⟨i, rfl, h, fun t ht hu => ?_⟩
    rw [show t = i by omega]
    omega
  | succ L ih =>
    have far : 10*g i < R i := by
      have lb := Nat.mul_le_mul_right (g i) (show 1000000 ≤ 1000000 * 3^(L+1) from
        Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
      omega
    cases i with
    | zero => omega
    | succ i =>
      obtain ⟨_, hr, he⟩ := (weak i).resolve_right (Nat.not_le.mpr far)
      have mono : g i ≤ g (i+1) := by omega
      have small : 1000000*3^L*g i < R i := by
        have hmono := Nat.mul_le_mul_left (1000000 * 3^L) mono
        rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 3, Nat.mul_assoc 3] at h
        omega
      obtain ⟨k, hk, hb, ht⟩ := ih i small
      refine ⟨k, by omega, hb, fun t hlo hhi => ?_⟩
      by_cases hti : t = i+1
      · exact hti.symm ▸ far
      · exact ht t hlo (by omega)

include weak in
private theorem blockOfFar (k L : Nat)
    (ht : ∀ t, k ≤ t → t ≤ k + L → 10*g t < R t) :
    Block m R g k (k+L) (3^L) := by
  induction L generalizing k with
  | zero => exact emptyBlock m R g k
  | succ L ih =>
    have hs := (weak k).resolve_right (Nat.not_le.mpr (ht (k+1) (by omega) (by omega)))
    rw [Nat.pow_succ, show k+(L+1) = k+1+L by omega]
    exact prependSingle hs (ih (k+1) (fun t h1 h2 => ht t (by omega) (by omega)))

include weak in
private theorem linearGrowth
    (growth : ∀ i, 10*g (i+1) < R (i+1) → 10*g (i+2) < R (i+2) →
      301*g i ≤ 300*g (i+2))
    (k L : Nat) (ht : ∀ t, k ≤ t → t ≤ k + L → 10*g t < R t) :
    (599 + L) * g k ≤ 600 * g (k+L) := by
  induction L using Nat.strongRecOn with
  | ind L ih =>
    cases L with
    | zero => simp only [Nat.add_zero]; omega
    | succ L =>
      cases L with
      | zero =>
        have h := (blockOfFar weak k 1 ht).mono
        exact Nat.mul_le_mul_left 600 h
      | succ L =>
        have lo := ih L (by omega) (fun t h1 h2 => ht t h1 (by omega))
        have mono := (blockOfFar weak k L (fun t h1 h2 => ht t h1 (by omega))).mono
        have pair := growth (k+L) (ht _ (by omega) (by omega)) (ht _ (by omega) (by omega))
        change 301*g (k+L) ≤ 300*g (k+(L+1+1)) at pair
        rw [show 599 + L.succ.succ = 599 + L + 2 by omega, Nat.add_mul]
        omega

include ini weak in
/-- Extend a block to the left until the radius first falls below G/10000.
Before crossing, the rate bound keeps each predecessor well above 10*g k. -/
private theorem crossing (rate : ∀ i, R (i+1) ≤ 11*R i)
    (G k : Nat) (hg : 1000000000000*g k < G)
    (t a : Nat) (ht : 1000000*g k < R t) (b : Block m R g t k a) :
    ∃ j a, 10000*R j ≤ G ∧ 1000000*g k < R j ∧ Block m R g j k a := by
  induction t generalizing a with
  | zero =>
    have := b.mono
    omega
  | succ t ih =>
    by_cases done : 10000*R (t+1) ≤ G
    · exact ⟨t+1, a, done, ht, b⟩
    · have mono := b.mono
      have hs : Single m R g t := (weak t).resolve_right (by omega)
      have hb := rate t
      exact ih (a*3) (by omega) (prependSingle hs b)

end

/-- Two relative errors, each bounded on its own block, suffice. -/
private theorem combineBlocks {m R g : Nat → Nat} {j k i a b : Nat}
    (pm : 0 < m j) (pr : 0 < R i)
    (x : Block m R g j k a) (y : Block m R g k i b)
    (start : 1000000*g k < R j) (small : 1000000*b*g i < R i) :
    m j*R i ≤ m i*R j ∧ 100000*(m i*R j) ≤ 100001*(m j*R i) := by
  have eq : m i * R j = m j * (b * (a * R j)) := by
    rw [y.mass, x.mass]
    ac_rfl
  rw [eq]
  constructor
  · exact Nat.mul_le_mul_left _ (Nat.le_trans y.upper (Nat.mul_le_mul_left _ x.upper))
  · have h₁ := Nat.mul_le_mul_left b x.lower
    rw [Nat.mul_add, Nat.mul_left_comm b 2, Nat.mul_left_comm b 2] at h₁
    have h₂ := y.lower
    have h₃ := Nat.mul_le_mul_left b (Nat.mul_le_mul_left a (Nat.le_of_lt start))
    rw [Nat.mul_left_comm a 1000000, Nat.mul_left_comm b 1000000] at h₃
    rw [Nat.mul_assoc 1000000] at small
    have estimate : 200000 * (b * (a * R j)) ≤ 200001 * R i := by omega
    have slack := Nat.mul_lt_mul_of_pos_right (show 200001 < 200002 by decide) pr
    have s : 100000 * (b * (a * R j)) < 100001 * R i := by
      have := Nat.lt_of_le_of_lt estimate slack
      omega
    have strict := Nat.mul_lt_mul_of_pos_left s pm
    rw [Nat.mul_left_comm (m j) 100000, Nat.mul_left_comm (m j) 100001] at strict
    exact Nat.le_of_lt strict

/-- A sufficiently small relative gap gives an earlier scale with nearly
the same ratio of mass to radius. -/
theorem past (m R g : Nat → Nat) (pm : ∀ i, 0 < m i) (pr : ∀ i, 0 < R i)
    (pg : ∀ i, 0 < g i) (ini : R 0 ≤ 10*g 0) (rate : ∀ i, R (i+1) ≤ 11*R i)
    (weak : ∀ i, (m (i+1)=3*m i ∧ R (i+1) ≤ 3*R i ∧
      g (i+1)+2*R (i+1)=g i+6*R i) ∨ R (i+1) ≤ 10*g (i+1))
    (growth : ∀ i, 10*g (i+1) < R (i+1) → 10*g (i+2) < R (i+2) →
      301*g i ≤ 300*g (i+2))
    (L i : Nat) (hl : 600000000000000 ≤ L) (hsmall : 1000000*3^L*g i < R i) :
    ∃ j, 10000*R j ≤ g i ∧ m j*R i ≤ m i*R j ∧
      100000*(m i*R j) ≤ 100001*(m j*R i) := by
  obtain ⟨k, hk, hb, ht⟩ := traceBack (m := m) ini weak L i hsmall
  subst i
  have hy := blockOfFar (m := m) weak k L ht
  have hg : 1000000000000 * g k < g (k+L) := by
    have h := linearGrowth (m := m) weak growth k L ht
    have he := Nat.mul_lt_mul_of_pos_right (show 600000000000000 < 599+L by omega) (pg k)
    omega
  obtain ⟨j, a, hj, hstart, hx⟩ :=
    crossing (m := m) ini weak rate (g (k+L)) k hg k 1 hb (emptyBlock m R g k)
  exact ⟨j, hj, combineBlocks (pm j) (pr _) hx hy hstart hsmall⟩

#print axioms past

end Strict
