import Five

/-!
# Counting words supported on the two complete bands

The index of a word is written in base 9s. Its digits are transported
by symbol and read in base 15s. No parity condition is needed here.
-/
namespace Five

private def Fits (q : Int) (d : Nat) (x : Int) : Prop :=
  (0 ≤ x ∧ x < q^d) ∧
  ∀ i, i < d → InBand (q^(i+1)) (x % q^(i+1))

private theorem appendDigit {s j x : Int} {d : Nat}
    (hs : 0 < s) (hj : 0 ≤ j) (hu : j < 9*s) (hf : Fits (15*s) d x) :
    let q := 15*s
    let y := x + q^d * symbol s j
    Fits q (d+1) y ∧ y / q^d = symbol s j ∧ y % q^d = x := by
  let q := 15*s
  let y := x + q^d * symbol s j
  have hq : 0 < q := by unfold q; omega
  have hm : 0 < q^d := Int.pow_pos hq
  have hsym := symbolBand hj hu
  have hl : 0 ≤ symbol s j := by omega
  have hh : symbol s j < q := by unfold q; omega
  have eq : y / q^d = symbol s j ∧ y % q^d = x :=
    (Int.ediv_emod_unique hm).mpr ⟨rfl, hf.1⟩
  refine ⟨⟨⟨Int.add_nonneg hf.1.1 (Int.mul_nonneg (Int.le_of_lt hm) hl), ?_⟩, ?_⟩, eq⟩
  · change x + q^d * symbol s j < q^(d+1)
    have hh' := Int.mul_le_mul_of_nonneg_left (show symbol s j + 1 ≤ q by omega)
      (Int.le_of_lt hm)
    rw [Int.mul_add, Int.mul_one] at hh'
    rw [Int.pow_succ]
    have hx : x < q^d := hf.1.2
    omega
  · intro i hi
    by_cases hid : i = d
    · subst i
      apply symbolPrefix (j:=j) hs hj hu
      change y / q^d % q = symbol s j
      rw [eq.1, Int.emod_eq_of_lt hl hh]
    · have h := hf.2 i (by omega)
      have he : y % q^(i+1) = x % q^(i+1) := by
        obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ d by omega)
        unfold y
        rw [hr, Int.pow_add, Int.mul_assoc, Int.add_mul_emod_self_left]
      change InBand (q^(i+1)) (y % q^(i+1))
      rw [he]
      exact h

private theorem words (s : Nat) (hs : 0 < s) (d : Nat) :
    ∃ f : Nat → Int, (∀ i, i < (9*s)^d → Fits (15*(s:Int)) d (f i)) ∧
      (∀ i j, i < (9*s)^d → j < (9*s)^d → f i = f j → i = j) := by
  induction d with
  | zero =>
    refine ⟨fun _ => 0, ?_, ?_⟩
    · intro i _
      refine ⟨by simp, ?_⟩
      intro j hj
      omega
    · intro i j hi hj _
      simp only [Nat.pow_zero] at hi hj
      omega
  | succ d ih =>
    obtain ⟨f, good, inj⟩ := ih
    let m := (9*s)^d
    let q := 15*(s:Int)
    let g := fun i : Nat => f (i%m) + q^d * symbol s (i/m)
    have hm : 0 < m := Nat.pow_pos (by omega)
    have step (i : Nat) (hi : i < (9*s)^(d+1)) :
        Fits q (d+1) (g i) ∧ g i / q^d = symbol s (i/m) ∧ g i % q^d = f (i%m) := by
      have hj : i/m < 9*s := by
        apply (Nat.div_lt_iff_lt_mul hm).mpr
        rw [Nat.mul_comm]
        rwa [Nat.pow_succ] at hi
      exact appendDigit (s:=(s:Int)) (j:=((i/m : Nat):Int)) (by omega) (Int.natCast_nonneg _)
        (by omega) (good _ (Nat.mod_lt i hm))
    refine ⟨g, fun i hi => (step i hi).1, ?_⟩
    intro i j hi hj he
    have eqDiv := congrArg (fun u : Int => u / q^d) he
    have eqMod := congrArg (fun u : Int => u % q^d) he
    change g i / q^d = g j / q^d at eqDiv
    change g i % q^d = g j % q^d at eqMod
    rw [(step i hi).2.1, (step j hj).2.1] at eqDiv
    rw [(step i hi).2.2, (step j hj).2.2] at eqMod
    have a := symbolInj eqDiv (by omega)
    have b := inj _ _ (Nat.mod_lt i hm) (Nat.mod_lt j hm) eqMod
    have c : i/m = j/m := by omega
    calc
      i = i%m + m*(i/m) := (Nat.mod_add_div i m).symm
      _ = j%m + m*(j/m) := by rw [b,c]
      _ = j := Nat.mod_add_div j m

private theorem weightBounds (q x : Int) (d : Nat) :
    0 ≤ weight (labels q x) d ∧ weight (labels q x) d ≤ (d:Int) := by
  induction d with
  | zero => simp [weight]
  | succ d ih =>
    have t : labels q x d = 0 ∨ labels q x d = 1 := by
      unfold labels label
      split <;> omega
    rw [weight]
    omega

/-- An injection of (9s)^d indices into the union of the d+1 weight classes. -/
theorem outer (s d : Nat) (hs : 0 < s) :
    ∃ x : Nat → Nat,
      (∀ i, i < (9*s)^d → x i < (15*s)^d ∧
        (∃ w : Nat, w ≤ d ∧ Good (15*(s:Int)) d w (x i))) ∧
      (∀ i j, i < (9*s)^d → j < (9*s)^d → x i = x j → i = j) := by
  obtain ⟨f, good, inj⟩ := words s hs d
  refine ⟨fun i => (f i).toNat, ?_, ?_⟩
  · intro i hi
    have h := good i hi
    have hx := Int.toNat_of_nonneg h.1.1
    constructor
    · have hu := h.1.2
      have cast : (((15*s)^d : Nat) : Int) = (15*(s:Int))^d := by simp
      rw [← cast] at hu
      change (f i).toNat < (15*s)^d
      omega
    · let w := weight (labels (15*(s:Int)) (f i)) d
      have hw : 0 ≤ w ∧ w ≤ (d:Int) := weightBounds _ _ _
      refine ⟨w.toNat, by omega, ?_⟩
      rw [hx, Int.toNat_of_nonneg hw.1]
      exact ⟨h.1, h.2, rfl⟩
  · intro i j hi hj he
    have a := (good i hi).1.1
    have b := (good j hj).1.1
    change (f i).toNat = (f j).toNat at he
    exact inj i j hi hj (by omega)

#print axioms outer

end Five
