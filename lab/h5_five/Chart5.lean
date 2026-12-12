/-
Coordinate transfer for five-term right progressions, with no external
dependencies. The chart is the odd-modulus change of variables used by
the Atlas in HeisenbergH5.lean. This file treats all five terms.
-/
import Std

namespace FivePointChart

abbrev F := Fin 5
abbrev P := F × F × F
def O : P := (0, 0, 0)
def red (n : Nat) : F := ⟨n % 5, Nat.mod_lt _ (by decide)⟩
def add (a b : P) : P :=
  (red (a.1.val + b.1.val), red (a.2.1.val + b.2.1.val), red (a.2.2.val + b.2.2.val))

/-- Multiplication of upper unitriangular matrices with entries x,y,z in
    positions (1,2), (2,3), (1,3), respectively. -/
def mul (p d : P) : P :=
  (red (p.1.val + d.1.val), red (p.2.1.val + d.2.1.val),
   red (p.2.2.val + d.2.2.val + p.1.val * d.2.1.val))

def right (p d : P) : Nat → P
  | 0 => p
  | n+1 => mul (right p d n) d

def coord (a d : F) (n : Nat) : F := red (a.val + n * d.val)
def line (p d : P) (n : Nat) : P :=
  (coord p.1 d.1 n, coord p.2.1 d.2.1 n, coord p.2.2 d.2.2 n)

/-- z − xy/2 = z + 2xy in F₅. -/
def chart (p : P) : P := (p.1, p.2.1, red (p.2.2.val + 2*p.1.val*p.2.1.val))
def unchart (p : P) : P := (p.1, p.2.1, red (p.2.2.val + 3*p.1.val*p.2.1.val))

def direction (p d : P) : P :=
  (d.1, d.2.1, red (d.2.2.val + 3*p.1.val*d.2.1.val +
    2*d.1.val*p.2.1.val + 2*d.1.val*d.2.1.val))
def undirection (p d : P) : P :=
  (d.1, d.2.1, red (d.2.2.val + 2*p.1.val*d.2.1.val +
    3*d.1.val*p.2.1.val + 3*d.1.val*d.2.1.val))

set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

theorem inverse (p : P) : unchart (chart p) = p ∧ chart (unchart p) = p := by
  have h : ∀ x y z : F, unchart (chart (x,y,z)) = (x,y,z) ∧
      chart (unchart (x,y,z)) = (x,y,z) := by decide +kernel
  exact h p.1 p.2.1 p.2.2

theorem inverse_dir (p d : P) : undirection p (direction p d) = d ∧
    direction p (undirection p d) = d := by
  have h : ∀ x y u v w : F, undirection (x,y,0) (direction (x,y,0) (u,v,w)) = (u,v,w) ∧
      direction (x,y,0) (undirection (x,y,0) (u,v,w)) = (u,v,w) := by decide +kernel
  exact h p.1 p.2.1 d.1 d.2.1 d.2.2

theorem step (p d : P) : chart (mul p d) = add (chart p) (direction p d) ∧
    direction (mul p d) d = direction p d := by
  have h : ∀ x y z u v w : F,
      chart (mul (x,y,z) (u,v,w)) = add (chart (x,y,z)) (direction (x,y,z) (u,v,w)) ∧
      direction (mul (x,y,z) (u,v,w)) (u,v,w) = direction (x,y,z) (u,v,w) := by
    decide +kernel
  exact h p.1 p.2.1 p.2.2 d.1 d.2.1 d.2.2

private theorem coord_step (a d : F) (n : Nat) :
    red ((coord a d n).val + d.val) = coord a d (n + 1) := by
  apply Fin.ext
  change ((a.val + n * d.val) % 5 + d.val) % 5 = (a.val + (n+1) * d.val) % 5
  rw [Nat.succ_mul, ← Nat.add_assoc]
  omega

theorem transfer (p d : P) (n : Nat) :
    chart (right p d n) = line (chart p) (direction p d) n ∧
    direction (right p d n) d = direction p d := by
  induction n with
  | zero =>
    have h (a b : F) : coord a b 0 = a := by
      apply Fin.ext
      simp [coord, red, Nat.mod_eq_of_lt a.isLt]
    simp [right, line, h]
  | succ n ih =>
    rw [right, (step _ _).1, (step _ _).2, ih.1, ih.2]
    simp only [line, add, coord_step, and_self]

def LineFree (S : P → Bool) : Prop :=
  ∀ p d : P, d ≠ O → ∃ t : F, S (line p d t.val) = false

def RightFree (S : P → Bool) : Prop :=
  ∀ p d : P, d ≠ O → ∃ t : F, S (right p d t.val) = false

theorem right_iff_line (S : P → Bool) :
    RightFree (fun p => S (chart p)) ↔ LineFree S := by
  have h0 (p : P) : direction p O = O ∧ undirection p O = O := by
    have h : ∀ x y : F, direction (x,y,0) O = O ∧ undirection (x,y,0) O = O := by
      decide +kernel
    exact h p.1 p.2.1
  constructor
  · intro hf p d hd
    have hn : undirection (unchart p) d ≠ O := by
      intro hz
      apply hd
      exact (inverse_dir (unchart p) d).2.symm.trans
        ((congrArg (direction (unchart p)) hz).trans (h0 _).1)
    obtain ⟨t, ht⟩ := hf (unchart p) (undirection (unchart p) d) hn
    exact ⟨t, by simpa only [(transfer (unchart p) (undirection (unchart p) d) t.val).1, (inverse p).2, (inverse_dir (unchart p) d).2] using ht⟩
  · intro hf p d hd
    have hn : direction p d ≠ O := by
      intro hz
      apply hd
      exact (inverse_dir p d).1.symm.trans
        ((congrArg (undirection p) hz).trans (h0 _).2)
    obtain ⟨t, ht⟩ := hf (chart p) _ hn
    exact ⟨t, by simpa only [(transfer _ _ _).1] using ht⟩

#print axioms right_iff_line

end FivePointChart
