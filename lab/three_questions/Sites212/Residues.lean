import Std

/-!
  Three residue classes on [0,212). A function used as a set is padded by
  false on the right. The kernel checks the reduction. The enumeration
  statements are arguments to the final theorems, never imported as axioms.
-/
namespace Residue212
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

theorem count_step (f : Word) (i : Nat) : count f (i+1) = count f i + (f i).toNat := rfl

theorem split (f : Word) (n : Nat) :
    count f (3*n) = count (row f 0) n + count (row f 1) n + count (row f 2) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 3*(n+1)=3*n+2+1 by omega, count, count, count, ih]
    rw [count_step (row f 0) n,count_step (row f 1) n,count_step (row f 2) n]
    simp only [row, Nat.zero_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem total (f : Word) : count f 212 = size f 0 + size f 1 + size f 2 := by
  change count f (3*70+1+1) =
    count (row f 0) (70+1) + count (row f 1) (70+1) + count (row f 2) 70
  rw [count_step f (3*70+1), count_step f (3*70), split, count_step (row f 0) 70, count_step (row f 1) 70]
  simp only [row, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem row_width (f : Word) (h : Within f 212) (r : Nat) (hr : r < 3) :
    Within (row f r) (width r) := by
  intro i hi
  have := h (3*i+r) hi
  unfold width
  split <;> omega

theorem row_free (f : Word) (h : Free f) (r : Nat) : Free (row f r) := by
  intro x y z hx hy hz heq
  have := h (3*x+r) (3*y+r) (3*z+r) hx hy hz (by omega)
  omega

/-- With one member in each class no nontrivial midpoint is allowed. -/
def Cross (f : Word) : Prop :=
  ∀ a b c i j k : Nat, a < 3 → b < 3 → c < 3 → a ≠ b → b ≠ c → a ≠ c →
    row f a i = true → row f b j = true → row f c k = true →
      (3*i+a)+(3*k+c) ≠ 2*(3*j+b)

theorem free_iff (f : Word) :
    Free f ↔ (∀ r, r < 3 → Free (row f r)) ∧ Cross f := by
  constructor
  · intro hf
    refine ⟨fun r _ => row_free f hf r, ?_⟩
    intro a b c i j k ha hb hc _ _ hac hi hj hk he
    have := hf (3*i+a) (3*j+b) (3*k+c) hi hj hk he
    omega
  · rintro ⟨hrow,hcross⟩ x y z hx hy hz he
    have lift (j : Nat) (hj : f j = true) : row f (j%3) (j/3) = true := by
      unfold row
      rwa [show 3*(j/3)+j%3=j by omega]
    by_cases h : x%3=y%3
    · have h' : z%3=y%3 := by omega
      have ex := lift x hx
      have ez := lift z hz
      rw [h] at ex
      rw [h'] at ez
      have := hrow (y%3) (by omega) (x/3) (y/3) (z/3) ex (lift y hy) ez (by omega)
      omega
    · exact False.elim (hcross (x%3) (y%3) (z%3) (x/3) (y/3) (z/3)
         (by omega) (by omega) (by omega) h (by omega) (by omega)
         (lift x hx) (lift y hy) (lift z hz) (by omega))

/-- Increasing search inside a class discards exactly the new right endpoints. -/
theorem append_iff (f : Word) (x : Nat) (h : Within f x) (hf : Free f) :
    Free (fun i => if i = x then true else f i) ↔
      ∀ a b, f a = true → f b = true → a+x ≠ 2*b := by
  constructor
  · intro H a b ha hb he
    have hax := h a ha
    have hbx := h b hb
    have ha' : (if a = x then true else f a) = true := by simp [show a ≠ x by omega, ha]
    have hb' : (if b = x then true else f b) = true := by simp [show b ≠ x by omega, hb]
    have := H a b x ha' hb' (by simp) he
    omega
  · intro H a b c ha hb hc he
    dsimp only at ha hb hc
    by_cases e : a=x
    · subst a
      by_cases e' : c=x
      · exact e'.symm
      rw [ite_eq_right e'] at hc
      have := h c hc
      rw [ite_eq_right (show b≠x by omega)] at hb
      exact False.elim (H c b hc hb (by omega))
    rw [ite_eq_right e] at ha
    have := h a ha
    by_cases e' : c=x
    · subst c
      rw [ite_eq_right (show b≠x by omega)] at hb
      exact False.elim (H a b ha hb he)
    rw [ite_eq_right e'] at hc
    have := h c hc
    rw [ite_eq_right (show b≠x by omega)] at hb
    exact hf a b c ha hb hc he

def Forbidden (x y z : Nat) := x+y=2*z ∨ x+z=2*y ∨ y+z=2*x

theorem forbidden_iff (x y z : Nat) :
    Forbidden x y z ↔
    (x+y)%2=0 ∧ z=(x+y)/2 ∨ (x ≤ 2*y ∧ z=2*y-x) ∨ (y ≤ 2*x ∧ z=2*x-y) := by
  unfold Forbidden
  omega

/-- Any extension using a further C site has its entire B row in that
    site's compatibility mask. This is the branch bound used in fast.cpp. -/
theorem prune (need loB picked best cap remaining b c : Nat)
    (htotal : b+c+picked = need) (_hb : loB ≤ b) (hcap : c ≤ cap)
    (hfuture : c ≤ remaining) (huses : c > 0 → b ≤ best)
    (hsmall : best + min cap remaining < need - picked) :
    c = 0 := by omega

/-- Separate, finite obligations. Rows of lengths 71,71,70 respectively. -/
def SmallRanks := ∀ g : Word, ∀ n, n ≤ 71 → Within g n → Free g → count g n ≤ 21
def Reject (m t : Nat) := ∀ f, Within f 212 → (∀ r, r < 3 → Free (row f r)) →
    Cross f → count f 212 = m → ∀ r, r < 3 → size f r ≠ t

theorem cap43 (ranks : SmallRanks) (ex : Reject 43 21)
    (f : Word) (hw : Within f 212) (hf : Free f) (hn : count f 212 = 43) :
    ∀ r, r < 3 → size f r ≤ 20 := by
  intro r hr
  obtain ⟨hrow,hcross⟩ := (free_iff f).mp hf
  have h := ranks _ (width r) (by unfold width; split <;> omega) (row_width f hw r hr) (hrow r hr)
  have hn' := ex f hw hrow hcross hn r hr
  unfold size at *
  omega

theorem profile44 (ranks : SmallRanks) (ex21 : Reject 44 21) (ex20 : Reject 44 20)
    (f : Word) (hw : Within f 212) (hf : Free f) (hn : count f 212 = 44) :
    ∀ r, r < 3 → 6 ≤ size f r ∧ size f r ≤ 19 := by
  obtain ⟨hrow,hcross⟩ := (free_iff f).mp hf
  have bound (r : Nat) (hr : r < 3) : size f r ≤ 19 := by
    have h := ranks _ (width r) (by unfold width; split <;> omega) (row_width f hw r hr) (hrow r hr)
    have h1 := ex21 f hw hrow hcross hn r hr
    have h2 := ex20 f hw hrow hcross hn r hr
    unfold size at *
    omega
  have h0 := bound 0 (by decide)
  have h1 := bound 1 (by decide)
  have h2 := bound 2 (by decide)
  have ht := total f
  intro r hr
  have : r=0 ∨ r=1 ∨ r=2 := by omega
  rcases this with h|h|h <;> subst r <;> omega

#print axioms free_iff
#print axioms append_iff
#print axioms forbidden_iff
#print axioms prune
#print axioms cap43
#print axioms profile44
end Residue212
