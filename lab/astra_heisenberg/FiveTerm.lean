import Std

/-! Exact maxima for five distinct right progression terms on H₄ and (ℤ/4)³.
Lean 4.35.0, standard library only. Sites encode (x,y,z) as 16*x+4*y+z. -/
namespace HeisenbergFive

abbrev Site := Fin 64

def x (a : Site) := a.val / 16
def y (a : Site) := a.val / 4 % 4
def z (a : Site) := a.val % 4

def site (u v w : Nat) : Site := Fin.ofNat 64 (16*(u%4) + 4*(v%4) + w%4)

def mul (c : Nat) (a g : Site) : Site :=
  site (x a + x g) (y a + y g) (z a + z g + c*x a*y g)

def iter (c : Nat) (a g : Site) : Nat → Site
  | 0 => a
  | n+1 => mul c (iter c a g n) g

def word (c : Nat) (a g : Site) : List Site :=
  [a, iter c a g 1, iter c a g 2, iter c a g 3, iter c a g 4]

/-- 1 chooses the Heisenberg product; 0 chooses ordinary addition. -/
def Free (c : Nat) (A : Site → Bool) :=
  ∀ a g : Site, (word c a g).Nodup → (word c a g).all A = false

def size (A : Site → Bool) := (List.finRange 64).countP A

/-- The eight cycles use increment (1,1,0) and start at (0,y,z), z=0,1. -/
def inc := site 1 1 0
def point (r t : Fin 8) := iter 1 (site 0 (r.val / 2) (r.val % 2)) inc t.val
def block (r : Fin 8) := (List.finRange 8).map (point r)

def window (t : Fin 8) : List (Fin 8) := [t,t+1,t+2,t+3,t+4]

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem decode_encode : ∀ a : Site, site (x a) (y a) (z a) = a := by decide

private theorem partition : ((List.finRange 8).map block).flatten.Perm (List.finRange 64) := by
  decide

private theorem windows_are_progressions : ∀ r t : Fin 8,
    (window t).map (point r) = word 1 (point r t) inc ∧
    (word 1 (point r t) inc).Nodup := by decide

private def bits (a b c d e f g h : Bool) (i : Fin 8) : Bool :=
  match i.val with
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | 6 => g | _ => h

private theorem cycle_six (B : Fin 8 → Bool)
    (H : ∀ t : Fin 8, (window t).all B = false) : (List.finRange 8).countP B ≤ 6 := by
  have finite : ∀ a b c d e f g h : Bool,
      (∀ t : Fin 8, (window t).all (bits a b c d e f g h) = false) →
      (List.finRange 8).countP (bits a b c d e f g h) ≤ 6 := by decide
  have eta : bits (B 0) (B 1) (B 2) (B 3) (B 4) (B 5) (B 6) (B 7) = B := by
    funext i
    obtain ⟨n, hn⟩ := i
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    | n+8 => omega
  specialize finite (B 0) (B 1) (B 2) (B 3) (B 4) (B 5) (B 6) (B 7)
  rw [eta] at finite
  exact finite H

private theorem block_six (A : Site → Bool) (h : Free 1 A) (r : Fin 8) :
    (block r).countP A ≤ 6 := by
  rw [block, List.countP_map]
  apply cycle_six
  intro t
  obtain ⟨hw, hd⟩ := windows_are_progressions r t
  have hf := h (point r t) inc hd
  rw [← hw] at hf
  simpa using hf

private theorem sum_blocks (A : Site → Bool) (h : Free 1 A) (rs : List (Fin 8)) :
    (rs.map block).flatten.countP A ≤ rs.length * 6 := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.flatten_cons, List.countP_append, List.length_cons,
      Nat.succ_mul]
    have hb := block_six A h r
    omega

theorem heisenberg_upper (A : Site → Bool) (h : Free 1 A) : size A ≤ 48 := by
  rw [size, ← partition.countP_eq A]
  simpa using sum_blocks A h (List.finRange 8)

def witness (a : Site) : Bool := decide (x a ≠ 0)

theorem heisenberg_witness_free : Free 1 witness := by
  unfold Free
  decide

theorem heisenberg_witness_size : size witness = 48 := by decide

theorem heisenberg_maximum :
    (∀ A, Free 1 A → size A ≤ 48) ∧ (∃ A, Free 1 A ∧ size A = 48) :=
  ⟨heisenberg_upper, witness, heisenberg_witness_free, heisenberg_witness_size⟩

theorem abelian_repeats : ∀ a g : Site, iter 0 a g 4 = a := by decide

theorem abelian_maximum :
    (∀ A, Free 0 A → size A ≤ 64) ∧ (∃ A, Free 0 A ∧ size A = 64) := by
  constructor
  · intro A _
    simpa [size] using (List.countP_le_length (p := A) (l := List.finRange 64))
  · refine ⟨fun _ => true, ?_, by decide⟩
    intro a g hd
    simp [word, abelian_repeats] at hd

#print axioms decode_encode
#print axioms heisenberg_upper
#print axioms heisenberg_witness_free
#print axioms heisenberg_maximum
#print axioms abelian_maximum

end HeisenbergFive
