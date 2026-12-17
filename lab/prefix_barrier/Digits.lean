import Patterns

/-!
# Returning to digit coordinates

Subtract a common period to put the initial term in [0,q). Reversal
uses the complementary step q−b and adds two units of winding at each
index. The normalized certificate uses 24 ticks per original digit.
-/

namespace Geometry

variable {q L U H V : Nat}

structure Bands (q L U H V : Nat) : Prop where
  hlu : L ≤ U
  hu : 2*U ≤ q
  hh : q ≤ 2*H
  hhv : H ≤ V
  hv : V ≤ q
  hd : 3*q+60 < 5*((U-L)+(V-H))

def label (r : Row q L U H V) (i : Nat) : Nat := r.h i % 2

private theorem realize (D : Bands q L U H V) (a b : Nat) (h : Nat → Nat)
    (hb : b < q)
    (hit : ∀ i : Nat, i ≤ 4 →
      q * (h i / 2) + (if h i % 2 = 0 then L else H) ≤ a + i*b ∧
      a + i*b < q * (h i / 2) + (if h i % 2 = 0 then U else V)) :
    ∃ r : Row q L U H V, ∀ i : Nat, i ≤ 4 → label r i = h i % 2 := by
  rcases D with ⟨_, hu, _, _, hv, _⟩
  let d := a / q
  let f := fun i => h i - 2*d
  have ha : a % q + q*d = a := Nat.mod_add_div _ _
  have aux (i : Nat) (hi : i ≤ 4) :
      (q * (f i / 2) + (if f i % 2 = 0 then L else H) ≤ a % q + i*b) ∧
      (a % q + i*b < q * (f i / 2) + (if f i % 2 = 0 then U else V)) ∧
      f i % 2 = h i % 2 := by
    obtain ⟨lo, hi'⟩ := hit i hi
    have le : d ≤ h i / 2 := by
      apply Classical.byContradiction; intro hbad
      have hm := Nat.mul_le_mul_left q (show h i/2 + 1 ≤ d by omega)
      rw [Nat.mul_add, Nat.mul_one] at hm
      split at hi' <;> omega
    have par : f i % 2 = h i % 2 := by unfold f; omega
    have shift : q * (f i / 2) + q*d = q * (h i / 2) := by
      rw [← Nat.mul_add, show f i / 2 + d = h i / 2 by unfold f; omega]
    rw [par]
    exact ⟨by omega, by omega, rfl⟩
  refine ⟨⟨a % q, b, Nat.mod_lt _ (by omega), hb, f,
    fun i hi => (aux i hi).1, fun i hi => (aux i hi).2.1⟩, ?_⟩
  exact fun i hi => (aux i hi).2.2

theorem reverseRow (D : Bands q L U H V) (r : Row q L U H V) (hb : 0 < r.b) :
    ∃ s : Row q L U H V, ∀ i : Nat, i ≤ 4 → label s i = label r (4-i) := by
  let f := fun i => r.h (4-i) + 2*i
  have hit (i : Nat) (hi : i ≤ 4) :
      q * (f i / 2) + (if f i % 2 = 0 then L else H) ≤ r.a + 4*r.b + i*(q-r.b) ∧
      r.a + 4*r.b + i*(q-r.b) < q * (f i / 2) + (if f i % 2 = 0 then U else V) := by
    have lo := r.lo (4-i) (by omega)
    have up := r.hi (4-i) (by omega)
    have shift : f i / 2 = r.h (4-i) / 2 + i := by unfold f; omega
    have par : f i % 2 = r.h (4-i) % 2 := by unfold f; omega
    rw [shift, par, Nat.mul_add, Nat.mul_comm q i, Nat.mul_sub]
    have h1 := Nat.mul_le_mul_left i (Nat.le_of_lt r.hb)
    have h2 := Nat.mul_le_mul_right r.b hi
    rw [Nat.sub_mul] at lo up
    exact ⟨by omega, by omega⟩
  obtain ⟨s, hs⟩ := realize D (r.a + 4*r.b) (q-r.b) f (by have := r.hb; omega) hit
  refine ⟨s, fun i hi => ?_⟩
  rw [hs i hi]
  unfold f label
  omega

/-- A genuinely unbalanced row cannot have zero step. -/
theorem stepPos (D : Bands q L U H V) (r : Row q L U H V)
    (hne : label r 0 + label r 4 ≠ 2 * label r 2) : 0 < r.b := by
  rcases D with ⟨_, hu, hh, _, _, _⟩
  apply Classical.byContradiction; intro bad
  have zero : r.b = 0 := by omega
  have aux (i : Nat) (hi : i ≤ 4) : label r i = (if r.a < H then 0 else 1) := by
    have lo := r.lo i hi
    have up := r.hi i hi
    rw [zero, Nat.mul_zero, Nat.add_zero] at lo up
    have ha := r.ha
    have div : r.h i / 2 = 0 := by
      apply Classical.byContradiction; intro h
      have hm := Nat.mul_le_mul_left q (show 1 ≤ r.h i / 2 by omega)
      rw [Nat.mul_one] at hm
      omega
    rw [div, Nat.mul_zero] at lo up
    unfold label
    split at lo <;> split at up <;> split <;> omega
  rw [aux 0 (by decide), aux 4 (by decide), aux 2 (by decide)] at hne
  omega

/-- Dividing each coordinate down by 24 costs less than five digits. -/
private theorem round24 {a b m n i : Nat} (hi : i ≤ 4)
    (lo : 24*(m+5) ≤ a + i*b) (up : a + i*b + 24 ≤ 24*n) :
    m ≤ a/24 + i*(b/24) ∧ a/24 + i*(b/24) < n := by
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl <;> omega

private theorem forward (D : Bands q L U H V) {x y z : Nat}
    (hx : x + 2*L + 12 = 2*U)
    (hy : y + 2*H = 2*q + 2*L)
    (hz : z + 2*L + 12 + q = 2*V)
    (p : Path q x y z) :
    ∃ r : Row q L U H V, ∀ i : Nat, i ≤ 4 → label r i = p.h i % 2 := by
  have hq : 0 < q := by
    rcases D with ⟨_, _, _, _, _, _⟩
    omega
  refine realize D ((p.a + 24*(L+5))/24) (p.b/24) p.h (by have := p.hb; omega) ?_
  intro i hi
  have lo := p.lo i hi
  have up := p.hi i hi
  have hmq := Nat.mod_add_div (p.h i) 2
  have sh : p.h i * q = p.h i % 2 * q + 2 * (q * (p.h i / 2)) := by
    rw [Nat.mul_comm q (p.h i / 2), ← Nat.mul_assoc, ← Nat.add_mul, hmq]
  rw [Nat.mul_assoc, Nat.add_mul, sh] at lo
  rw [Nat.mul_assoc, sh] at up
  by_cases hp : p.h i % 2 = 0
  · simp only [hp, Nat.zero_mul, ite_true] at lo up ⊢
    exact round24 hi (by omega) (by omega)
  · have hp' : p.h i % 2 = 1 := by omega
    simp only [Nat.one_ne_zero, ite_false, hp', Nat.one_mul] at lo up ⊢
    exact round24 hi (by omega) (by omega)

private theorem swapped (D : Bands q L U H V) {x y z : Nat}
    (hx : x + 2*H + 12 = 2*V)
    (hy : y + 2*L = 2*H)
    (hz : z + 2*H + 12 = 2*U + q)
    (p : Path q x y z) :
    ∃ r : Row q L U H V, ∀ i : Nat, i ≤ 4 → label r i + p.h i % 2 = 1 := by
  have hq : 0 < q := by
    rcases D with ⟨_, _, _, _, _, _⟩
    omega
  let f := fun i => p.h i + 1
  have hit (i : Nat) (hi : i ≤ 4) :
      q * (f i / 2) + (if f i % 2 = 0 then L else H) ≤ (p.a + 24*(H+5))/24 + i*(p.b/24) ∧
      (p.a + 24*(H+5))/24 + i*(p.b/24) <
        q * (f i / 2) + (if f i % 2 = 0 then U else V) := by
    have lo := p.lo i hi
    have up := p.hi i hi
    have hmq := Nat.mod_add_div (p.h i) 2
    have sh : p.h i * q = p.h i % 2 * q + 2 * (q * (p.h i / 2)) := by
      rw [Nat.mul_comm q (p.h i / 2), ← Nat.mul_assoc, ← Nat.add_mul, hmq]
    rw [Nat.mul_assoc, Nat.add_mul, sh] at lo
    rw [Nat.mul_assoc, sh] at up
    by_cases hp : p.h i % 2 = 0
    · have h1 : f i % 2 = 1 := by unfold f; omega
      have h2 : f i / 2 = p.h i / 2 := by unfold f; omega
      simp only [h1, Nat.one_ne_zero, ite_false, hp, h2, Nat.zero_mul, ite_true] at lo up ⊢
      exact round24 hi (by omega) (by omega)
    · have hp' : p.h i % 2 = 1 := by omega
      have h1 : f i % 2 = 0 := by unfold f; omega
      have h2 : f i / 2 = p.h i / 2 + 1 := by unfold f; omega
      simp only [Nat.one_ne_zero, ite_false, hp', h1, h2, Nat.one_mul, ite_true] at lo up ⊢
      rw [Nat.mul_add q _ 1, Nat.mul_one]
      exact round24 hi (by omega) (by omega)
  obtain ⟨r, hr⟩ := realize D ((p.a + 24*(H+5))/24) (p.b/24) f (by have := p.hb; omega) hit
  refine ⟨r, fun i hi => ?_⟩
  rw [hr i hi]
  unfold f
  omega

def Up (q L U H V : Nat) : Prop :=
  ∃ r : Row q L U H V, 2 * label r 2 < label r 0 + label r 4

def Down (q L U H V : Nat) : Prop :=
  ∃ r : Row q L U H V, label r 0 + label r 4 < 2 * label r 2

theorem signs (D : Bands q L U H V) : Up q L U H V ∧ Down q L U H V := by
  have ⟨hlu, hu, hh, hhv, hv, hd⟩ := D
  by_cases h : 2*L + q ≤ 2*H
  · let x := 2*U - (2*L + 12)
    let y := 2*q + 2*L - 2*H
    let z := 2*V - (2*L + 12 + q)
    have hx : x + 2*L + 12 = 2*U := by unfold x; omega
    have hy : y + 2*H = 2*q + 2*L := by unfold y; omega
    have hz : z + 2*L + 12 + q = 2*V := by unfold z; omega
    have dom : Domain q x y z := ⟨by omega, by omega, by omega, by omega⟩
    obtain ⟨p, hp⟩ := positivePath dom
    obtain ⟨n, hn⟩ := negativePath dom
    obtain ⟨r, hr⟩ := forward D hx hy hz p
    obtain ⟨s, hs⟩ := forward D hx hy hz n
    refine ⟨⟨r, ?_⟩, ⟨s, ?_⟩⟩
    · rw [hr 0 (by decide), hr 2 (by decide), hr 4 (by decide)]
      exact hp
    · rw [hs 0 (by decide), hs 2 (by decide), hs 4 (by decide)]
      exact hn
  · let x := 2*V - (2*H + 12)
    let y := 2*H - 2*L
    let z := 2*U + q - (2*H + 12)
    have hx : x + 2*H + 12 = 2*V := by unfold x; omega
    have hy : y + 2*L = 2*H := by unfold y; omega
    have hz : z + 2*H + 12 = 2*U + q := by unfold z; omega
    have dom : Domain q x y z := ⟨by omega, by omega, by omega, by omega⟩
    obtain ⟨p, hp⟩ := positivePath dom
    obtain ⟨n, hn⟩ := negativePath dom
    obtain ⟨r, hr⟩ := swapped D hx hy hz n
    obtain ⟨s, hs⟩ := swapped D hx hy hz p
    refine ⟨⟨r, ?_⟩, ⟨s, ?_⟩⟩
    · have := hr 0 (by decide)
      have := hr 2 (by decide)
      have := hr 4 (by decide)
      omega
    · have := hs 0 (by decide)
      have := hs 2 (by decide)
      have := hs 4 (by decide)
      omega

/-- Two alternating rows. A half-turn rounded down loses at most
two digits over four steps, absorbed by the overlap margin. -/
theorem alternating (D : Bands q L U H V) :
    (∃ r : Row q L U H V, ∀ i : Nat, i ≤ 4 → label r i = i % 2) ∧
    (∃ r : Row q L U H V, ∀ i : Nat, i ≤ 4 → label r i + i % 2 = 1) := by
  have ⟨hlu, hu, hh, hhv, hv, hd⟩ := D
  have inds {i : Nat} (hi : i ≤ 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  constructor
  · let a := max (L+2) (H+2-q/2)
    obtain ⟨r, hr⟩ := realize D a (q/2) (fun i => i) (by omega) (by
      intro i hi
      rcases inds hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> unfold a <;> omega)
    exact ⟨r, hr⟩
  · let a := max (H+2) (q+L+2-q/2)
    obtain ⟨r, hr⟩ := realize D a (q/2) (fun i => i+1) (by omega) (by
      intro i hi
      rcases inds hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> unfold a <;> omega)
    refine ⟨r, fun i hi => ?_⟩
    rw [hr i hi]
    omega

end Geometry
