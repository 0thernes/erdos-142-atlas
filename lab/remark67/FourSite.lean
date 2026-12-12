import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace FourSite
abbrev Region := ℝ → ℝ → Prop
abbrev Height := ℝ → ℝ → ℝ

def Law (U : Region) (f : Height) : Prop :=
  ∀ x s y t z v : ℝ, U x s → U y t → U z v → ∀ i j : ℤ,
    x + z = 2*y + (i : ℝ) → s + v = 2*t + (j : ℝ) →
    2 * f y t + ((x-z)^2 + (s-v)^2) ≤ f x s + f z v

structure Frame (U : Region) (a b c d h : ℝ) (i j : ℤ) : Prop where
  ca : c + d = 2*a
  db : a + b = 2*d
  ab : (a+1/2) + a = 2*b + (i : ℝ)
  bc : (a+1/2) + b = 2*c + (j : ℝ)
  cdCost : (c-d)^2 = 1/16
  abCost : (a-b)^2 = 1/16
  crossCost : (1:ℝ)/16 ≤ (a+1/2-b)^2
  A : U a h
  B : U b h
  C : U c h
  D : U d h
  rays : ∀ r : ℝ, 0 < r → r ≤ 1/64 →
    U a (h-r) ∧ U (a+1/2) (h-r) ∧ U a (h+r) ∧ U b (h+r)

def gap (f : Height) (a b h r : ℝ) : ℝ :=
  2*f a (h-r) + f a (h+r) + f b (h+r) - 3*f a h - f b h

variable {U : Region} {f : Height} {a b c d h r : ℝ} {i j : ℤ}

theorem jump (p : Frame U a b c d h i j) (L : Law U f)
    (hr : 0 < r) (hs : r ≤ 1/64) : 1/2 + 8*r^2 ≤ gap f a b h r := by
  obtain ⟨lo, sh, hi, top⟩ := p.rays r hr hs
  have u := L c h a h d h p.C p.A p.D 0 0 (by push_cast; linarith [p.ca]) (by push_cast; ring)
  have v := L a h d h b h p.A p.D p.B 0 0 (by push_cast; linarith [p.db]) (by push_cast; ring)
  have w := L a (h-r) (a+1/2) (h-r) a (h-r) lo sh lo (-1) 0 (by push_cast; ring) (by push_cast; ring)
  have x := L (a+1/2) (h-r) b h a (h+r) sh p.B hi i 0 p.ab (by push_cast; ring)
  have y := L (a+1/2) (h-r) c h b (h+r) sh p.C top j 0 p.bc (by push_cast; ring)
  unfold gap
  linarith only [u, v, w, x, y, p.cdCost, p.abCost, p.crossCost]

theorem doubleGap (p : Frame U a b c d h i j) (L : Law U f)
    (hr : 0 < r) (hs : r ≤ 1/64) : 2 * gap f a b h (r/2) ≤ gap f a b h r := by
  obtain ⟨lo, _, hi, top⟩ := p.rays r hr hs
  obtain ⟨lo', _, hi', top'⟩ := p.rays (r/2) (by linarith) (by linarith)
  have u := L a h a (h-r/2) a (h-r) p.A lo' lo 0 0 (by push_cast; ring) (by push_cast; ring)
  have v := L a h a (h+r/2) a (h+r) p.A hi' hi 0 0 (by push_cast; ring) (by push_cast; ring)
  have w := L b h b (h+r/2) b (h+r) p.B top' top 0 0 (by push_cast; ring) (by push_cast; ring)
  unfold gap
  linarith only [u, v, w, sq_nonneg r]

theorem impossible (p : Frame U a b c d h i j) : ¬ Law U f := by
  intro L
  have H : ∀ n : ℕ, ∀ t : ℝ, 0 < t → t ≤ 1/64 → (n : ℝ) / 2 ≤ gap f a b h t := by
    intro n
    induction n with
    | zero =>
      intro t ht hu
      push_cast
      linarith [jump p L ht hu, sq_nonneg t]
    | succ n ih =>
      intro t ht hu
      have hl : 0 < t/2 := by linarith
      have hs : t/2 ≤ 1/64 := by linarith
      push_cast
      linarith [ih (t/2) hl hs, jump p L hl hs, sq_nonneg (t/2), doubleGap p L ht hu]
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * gap f a b h (1/64))
  linarith [H n (1/64) (by norm_num) le_rfl]

def low (x s : ℝ) : Prop := 0 ≤ s ∧ s < 1/4 ∧ 0 ≤ x ∧ x < 1/2

def E (g : ℝ) : Region := fun x s =>
  (low x s ∧ x < 1/4 ∧ x < s+1/2-g) ∨
  (low (x-1/2) s ∧ x-1/2 < 1/4 ∧ x-1/2 < s+1/2-g) ∨
  (1/4 ≤ s ∧ s < 3/4 ∧ 0 ≤ x ∧ s-g ≤ x ∧ x < 1/2)

def base (k x s : ℝ) : Prop := low x s ∧ s-1/4+k ≤ x ∧ x < s+k

def zones (k : ℝ) : Region := fun x s =>
  base k x s ∨ base k (x-1/2) s ∨
  (1/4 ≤ s ∧ s < 3/4 ∧ 0 ≤ x ∧ s-1/2+k ≤ x ∧ x < 1/2)

theorem frameE {g : ℝ} (l : 1/4 ≤ g) (u : g ≤ 1/2) :
    Frame (E g) (5/32) (13/32) (1/32) (9/32) (1/4) 0 1 := by
  constructor
  all_goals norm_num
  all_goals try (unfold E; right; right; exact ⟨by norm_num, by norm_num, by norm_num, by linarith, by norm_num⟩)
  intro t ht hu
  unfold E low
  refine ⟨Or.inl ?_, Or.inr (Or.inl ?_), Or.inr (Or.inr ?_), Or.inr (Or.inr ?_)⟩
  all_goals repeat' apply And.intro
  all_goals linarith

theorem frameLeft {k : ℝ} (l : 0 ≤ k) (u : k ≤ 1/8) :
    Frame (zones k) (5/32) (13/32) (1/32) (9/32) (1/4) 0 1 := by
  constructor
  all_goals norm_num
  all_goals try (unfold zones; right; right; exact ⟨by norm_num, by norm_num, by norm_num, by linarith, by norm_num⟩)
  intro t ht hu
  unfold zones base low
  refine ⟨Or.inl ?_, Or.inr (Or.inl ?_), Or.inr (Or.inr ?_), Or.inr (Or.inr ?_)⟩
  all_goals repeat' apply And.intro
  all_goals linarith

theorem frameRight {k : ℝ} (l : 1/8 ≤ k) (u : k ≤ 1/4) :
    Frame (zones k) (11/32) (3/32) (15/32) (7/32) (1/4) 1 0 := by
  constructor
  all_goals norm_num
  all_goals try (unfold zones; right; right; exact ⟨by norm_num, by norm_num, by norm_num, by linarith, by norm_num⟩)
  intro t ht hu
  unfold zones base low
  refine ⟨Or.inl ?_, Or.inr (Or.inl ?_), Or.inr (Or.inr ?_), Or.inr (Or.inr ?_)⟩
  all_goals repeat' apply And.intro
  all_goals linarith

theorem noE {g : ℝ} (l : 1/4 ≤ g) (u : g ≤ 1/2) : ¬ Law (E g) f :=
  impossible (frameE l u)

theorem noR {k : ℝ} (l : 0 ≤ k) (u : k ≤ 1/4)
    (inc : ∀ x s, zones k x s → U x s) : ¬ Law U f := by
  intro L
  have m : Law (zones k) f := fun x s y t z v X Y Z =>
    L x s y t z v (inc x s X) (inc y t Y) (inc z v Z)
  rcases le_total k (1/8) with h | h
  · exact impossible (frameLeft l h) m
  · exact impossible (frameRight h u) m

abbrev Region3 := ℝ → ℝ → ℝ → Prop
abbrev Height3 := ℝ → ℝ → ℝ → ℝ

def Law3 (V : Region3) (F : Height3) : Prop :=
  ∀ x s a y t b z v c : ℝ, V x s a → V y t b → V z v c → ∀ i j k : ℤ,
    x+z = 2*y + (i : ℝ) → s+v = 2*t + (j : ℝ) → a+c = 2*b + (k : ℝ) →
    2*F y t b + ((x-z)^2 + (s-v)^2 + (a-c)^2) ≤ F x s a + F z v c

def high (k g : ℝ) : Region3 := fun x s t =>
  1/4 ≤ t ∧ t < 3/4 ∧ E g x s ∧ t-1/2+k ≤ s

theorem noTower {k g : ℝ} {V : Region3} {F : Height3}
    (uk : k ≤ 1/4) (l : 1/4 ≤ g) (u : g ≤ 1/2)
    (inc : ∀ x s t, high k g x s t → V x s t) : ¬ Law3 V F := by
  intro L
  have slice : ∀ x s, E g x s → V x s (1/4) := by
    intro x s X
    apply inc
    refine ⟨le_rfl, by norm_num, X, ?_⟩
    unfold E low at X
    rcases X with ⟨⟨h, _⟩, _⟩ | ⟨⟨h, _⟩, _⟩ | ⟨h, _⟩ <;> linarith
  apply noE (f := fun x s => F x s (1/4)) l u
  intro x s y t z v X Y Z i j e e'
  simpa using L x s (1/4) y t (1/4) z v (1/4) (slice x s X) (slice y t Y)
    (slice z v Z) i j 0 e e' (by norm_num)

#print axioms noE
#print axioms noR
#print axioms noTower
end FourSite
