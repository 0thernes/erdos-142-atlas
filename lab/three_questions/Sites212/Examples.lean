import Std

/-! Two zero-based witnesses from summary.json. The definitions of Free,
Within, count and size agree with Residues.lean on the same word. -/
namespace Examples212

abbrev Word := Nat → Bool
def Free (f : Word) : Prop :=
  ∀ x y z : Nat, f x = true → f y = true → f z = true → x + z = 2*y → x = z

def Within (f : Word) (n : Nat) := ∀ i, f i = true → i < n

def count (f : Word) : Nat → Nat
  | 0 => 0
  | i+1 => count f i + (f i).toNat

def row (f : Word) (r i : Nat) := f (3*i+r)
def width (r : Nat) := if r = 2 then 70 else 71
def size (f : Word) (r : Nat) := count (row f r) (width r)

def word (s : List Nat) : Word := fun i => s.contains i

/-- Test each pair of distinct endpoints with integral midpoint. -/
def check (s : List Nat) : Bool :=
  s.all fun x => decide (x < 212) && s.all fun z =>
    x == z || (x + z) % 2 == 1 || !(word s ((x + z) / 2))

theorem sound (s : List Nat) (h : check s = true) :
    Within (word s) 212 ∧ Free (word s) := by
  simp only [check, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  constructor
  · intro x hx
    exact (h x (by simpa [word] using hx)).1
  · intro x y z hx hy hz he
    have a := (h x (by simpa [word] using hx)).2 z (by simpa [word] using hz)
    have hm : (x + z) / 2 = y := by omega
    have hp : (x + z) % 2 = 0 := by omega
    simpa [hm, hp, hy] using a

def fullRow : List Nat :=
  [0,1,3,8,11,12,17,18,20,27,44,48,50,57,59,62,63,75,86,90,119,
   120,135,137,140,141,144,156,157,159,166,167,182,186,187,189,
   200,201,203,204,209,210]

def ergezer : List Nat :=
  [2,3,8,10,11,15,21,23,24,26,30,47,51,53,54,56,62,66,67,69,
   74,75,90,141,144,149,151,155,160,163,164,167,180,181,186,
   188,189,194,201,203,204,206,210]

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem fullRow42 :
    Within (word fullRow) 212 ∧ Free (word fullRow) ∧ count (word fullRow) 212 = 42 ∧
    size (word fullRow) 0 = 21 ∧ size (word fullRow) 1 = 4 ∧ size (word fullRow) 2 = 17 := by
  have h := sound fullRow (by decide +kernel)
  exact ⟨h.1, h.2, by decide +kernel⟩

theorem ergezer43 :
    Within (word ergezer) 212 ∧ Free (word ergezer) ∧ count (word ergezer) 212 = 43 ∧
    size (word ergezer) 0 = 19 ∧ size (word ergezer) 1 = 6 ∧ size (word ergezer) 2 = 18 := by
  have h := sound ergezer (by decide +kernel)
  exact ⟨h.1, h.2, by decide +kernel⟩

#print axioms fullRow42
#print axioms ergezer43

end Examples212
