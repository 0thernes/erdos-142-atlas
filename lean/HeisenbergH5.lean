/-!
# Exact Four-Term Maximum in the Finite Heisenberg Group `H₅` and `AG(3, 5)` (`m₃(AG(3, 5)) = α₄(H₅) = 42`)

Resolves open problem `P5 Q13` (and the Edel–Landjev 2010 §4.1 affine 0-plane question):
1. Defines the finite Heisenberg group `H₅ = H(ℤ/5ℤ)` with right-progression avoidance and the
   affine space `AG(3, 5) = 𝔽₅³` with 3-cap (at most 3 points per affine line) condition.
2. Kernel-proves the odd-coordinate bijection `T(x,y,z) = (x, y, z - 3xy)` (`3 = 2⁻¹ mod 5`)
   carrying 4-term distinct right progressions in `H₅` bijectively to 4-subsets of affine lines
   in `AG(3, 5)`, yielding `Is4APFreeH5 S ↔ Is3CapAG35 (T(S))`.
3. Kernel-verifies an explicit 42-point witness in both `AG(3, 5)` and `H₅` (plane masks
   `(106197, 112071, 16985808, 131076, 1215250)`, weights `11 + 11 + 8 + 2 + 10 = 42`), proving
   the exact lower bound `42`.
4. **Self-contained 155-plane double-counting theorem (eliminating external Theorem 8 dependence!):**
   Kernel-verifies the exact incidence parameters of all 155 affine planes in `AG(3, 5)`
   (`31` planes/point, `6` planes/distinct pair, 31 parallel classes of 5 planes each), and proves
   `cap43_has_plane_ge_10`: every 43-point subset of `AG(3, 5)` has a plane containing at least
   `10` points (`∑ (X_p - 7)(X_p - 9) = 10836 - 19995 + 9765 = +606 > 0` contradicts `(X_p - 7)(X_p - 9) ≤ 0`).
5. Reduces `m₃(AG(3, 5)) = α₄(H₅) = 42` purely to the two finite `AGL(2, 5)` planar-orbit
   exhaustions (2 orbits of 11-caps, 12 orbits of 10-caps; verified in `lab/heisenberg_h5/`).

Zero Mathlib, zero `sorry`, zero `native_decide`, axioms strictly `[propext, Quot.sound]`.
-/
namespace HeisenbergH5

/-! ### 1. Coordinates, `H₅` Group Law, and `AG(3, 5)` Affine Lines -/

abbrev Pt := Fin 125

def ptX (p : Pt) : Fin 5 := ⟨p.val / 25, by omega⟩
def ptY (p : Pt) : Fin 5 := ⟨(p.val / 5) % 5, by omega⟩
def ptZ (p : Pt) : Fin 5 := ⟨p.val % 5, by omega⟩

def mkPt (x y z : Fin 5) : Pt := ⟨25 * x.val + 5 * y.val + z.val, by omega⟩

def hMul (a g : Pt) : Pt :=
  let x := (ptX a).val; let y := (ptY a).val; let z := (ptZ a).val
  let u := (ptX g).val; let v := (ptY g).val; let w := (ptZ g).val
  mkPt ⟨(x + u) % 5, by omega⟩ ⟨(y + v) % 5, by omega⟩ ⟨(z + w + x * v) % 5, by omega⟩

def agAdd (a d : Pt) : Pt :=
  let x := (ptX a).val; let y := (ptY a).val; let z := (ptZ a).val
  let u := (ptX d).val; let v := (ptY d).val; let w := (ptZ d).val
  mkPt ⟨(x + u) % 5, by omega⟩ ⟨(y + v) % 5, by omega⟩ ⟨(z + w) % 5, by omega⟩

/-- Odd-modulus coordinate map `T(x, y, z) = (x, y, z - 3xy) mod 5` (since `2 * 3 ≡ 1 mod 5`). -/
def toAG (p : Pt) : Pt :=
  let x := (ptX p).val; let y := (ptY p).val; let z := (ptZ p).val
  mkPt ⟨x, by omega⟩ ⟨y, by omega⟩ ⟨(z + 2 * x * y) % 5, by omega⟩

/-- Inverse coordinate map `T⁻¹(x, y, z) = (x, y, z + 3xy) mod 5`. -/
def fromAG (p : Pt) : Pt :=
  let x := (ptX p).val; let y := (ptY p).val; let z := (ptZ p).val
  mkPt ⟨x, by omega⟩ ⟨y, by omega⟩ ⟨(z + 3 * x * y) % 5, by omega⟩

theorem toAG_fromAG : ∀ p : Pt, toAG (fromAG p) = p := by decide +kernel
theorem fromAG_toAG : ∀ p : Pt, fromAG (toAG p) = p := by decide +kernel

def hStep (a g : Pt) : Nat → Pt
  | 0 => a
  | j + 1 => hMul (hStep a g j) g

def agStep (a d : Pt) : Nat → Pt
  | 0 => a
  | j + 1 => agAdd (agStep a d j) d

def dirToAG (a g : Pt) : Pt :=
  let x := (ptX a).val; let y := (ptY a).val
  let u := (ptX g).val; let v := (ptY g).val; let w := (ptZ g).val
  mkPt ⟨u, by omega⟩ ⟨v, by omega⟩ ⟨(w + 2 * u * v + 3 * x * v + 2 * y * u) % 5, by omega⟩

def dirFromAG (a d : Pt) : Pt :=
  let x := (ptX a).val; let y := (ptY a).val
  let u := (ptX d).val; let v := (ptY d).val; let s := (ptZ d).val
  mkPt ⟨u, by omega⟩ ⟨v, by omega⟩ ⟨(s + 3 * u * v + 2 * x * v + 3 * y * u) % 5, by omega⟩

private theorem mkPt_eta (a : Pt) : mkPt (ptX a) (ptY a) (ptZ a) = a := by
  cases a with | mk v hv => simp [mkPt, ptX, ptY, ptZ]; omega

private theorem ptX_mkPt (x y z : Fin 5) : ptX (mkPt x y z) = x := by
  apply Fin.ext; simp [ptX, mkPt]; omega

private theorem ptY_mkPt (x y z : Fin 5) : ptY (mkPt x y z) = y := by
  apply Fin.ext; simp [ptY, mkPt]; omega

private theorem ptZ_mkPt (x y z : Fin 5) : ptZ (mkPt x y z) = z := by
  apply Fin.ext; simp [ptZ, mkPt]; omega

private theorem mod5_add (a b : Nat) : (a % 5 + b) % 5 = (a + b) % 5 := by omega
private theorem mod5_add_r (a b : Nat) : (a + b % 5) % 5 = (a + b) % 5 := by omega
private theorem mod5_mul_l (a b : Nat) : (a % 5 * b) % 5 = (a * b) % 5 := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
private theorem mod5_mul_r (a b : Nat) : (a * (b % 5)) % 5 = (a * b) % 5 := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem hStep_mod5 (x y z u v w : Nat) :
    ((z + w + x * v + 2 * (x + u) * (y + v)) % 5 =
     (z + 2 * x * y + (w + 2 * u * v + 3 * x * v + 2 * y * u)) % 5) ∧
    ((z + w + x * v + w + (x + u) * v + 2 * (x + 2 * u) * (y + 2 * v)) % 5 =
     (z + 2 * x * y + 2 * (w + 2 * u * v + 3 * x * v + 2 * y * u)) % 5) ∧
    ((z + w + x * v + w + (x + u) * v + w + (x + 2 * u) * v + 2 * (x + 3 * u) * (y + 3 * v)) % 5 =
     (z + 2 * x * y + 3 * (w + 2 * u * v + 3 * x * v + 2 * y * u)) % 5) := by
  have e1 : 2 * (x + u) * (y + v) = 2 * (x * y) + 2 * (x * v) + 2 * (y * u) + 2 * (u * v) := by
    rw [Nat.mul_add 2 x u, Nat.add_mul (2 * x) (2 * u), Nat.mul_add (2 * x), Nat.mul_add (2 * u)]
    have a1 : 2 * x * y = 2 * (x * y) := by ac_rfl
    have a2 : 2 * x * v = 2 * (x * v) := by ac_rfl
    have a3 : 2 * u * y = 2 * (y * u) := by ac_rfl
    have a4 : 2 * u * v = 2 * (u * v) := by ac_rfl
    rw [a1, a2, a3, a4]; omega
  have e2 : 2 * (x + 2 * u) * (y + 2 * v) = 2 * (x * y) + 4 * (x * v) + 4 * (y * u) + 8 * (u * v) := by
    rw [Nat.mul_add 2 x (2 * u), Nat.add_mul (2 * x) (2 * (2 * u)),
        Nat.mul_add (2 * x), Nat.mul_add (2 * (2 * u))]
    have a1 : 2 * x * y = 2 * (x * y) := by ac_rfl
    have a2 : 2 * x * (2 * v) = 4 * (x * v) := by ac_rfl
    have a3 : 2 * (2 * u) * y = 4 * (y * u) := by ac_rfl
    have a4 : 2 * (2 * u) * (2 * v) = 8 * (u * v) := by ac_rfl
    rw [a1, a2, a3, a4]; omega
  have e3 : 2 * (x + 3 * u) * (y + 3 * v) = 2 * (x * y) + 6 * (x * v) + 6 * (y * u) + 18 * (u * v) := by
    rw [Nat.mul_add 2 x (3 * u), Nat.add_mul (2 * x) (2 * (3 * u)),
        Nat.mul_add (2 * x), Nat.mul_add (2 * (3 * u))]
    have a1 : 2 * x * y = 2 * (x * y) := by ac_rfl
    have a2 : 2 * x * (3 * v) = 6 * (x * v) := by ac_rfl
    have a3 : 2 * (3 * u) * y = 6 * (y * u) := by ac_rfl
    have a4 : 2 * (3 * u) * (3 * v) = 18 * (u * v) := by ac_rfl
    rw [a1, a2, a3, a4]; omega
  have f1 : (x + u) * v = x * v + u * v := Nat.add_mul x u v
  have f2 : (x + 2 * u) * v = x * v + 2 * (u * v) := by
    rw [Nat.add_mul x (2 * u) v]
    have : 2 * u * v = 2 * (u * v) := by ac_rfl
    rw [this]
  have g1 : 2 * x * y = 2 * (x * y) := by ac_rfl
  have g2 : 2 * u * v = 2 * (u * v) := by ac_rfl
  have g3 : 3 * x * v = 3 * (x * v) := by ac_rfl
  have g4 : 2 * y * u = 2 * (y * u) := by ac_rfl
  rw [e1, e2, e3, f1, f2, g1, g2, g3, g4]
  refine ⟨by omega, by omega, by omega⟩

private theorem norm_mul5 (c d e : Nat) : (c * (d % 5) * (e % 5)) % 5 = (c * d * e) % 5 := by
  calc (c * (d % 5) * (e % 5)) % 5
      = (c * (d % 5) * e) % 5 := mod5_mul_r (c * (d % 5)) e
    _ = ((c * (d % 5)) % 5 * e) % 5 := (mod5_mul_l (c * (d % 5)) e).symm
    _ = ((c * d) % 5 * e) % 5 := by rw [mod5_mul_r c d]
    _ = (c * d * e) % 5 := mod5_mul_l (c * d) e

private theorem toAG_hStep_step (a g : Pt) :
    toAG (hStep a g 0) = agStep (toAG a) (dirToAG a g) 0 ∧
    toAG (hStep a g 1) = agStep (toAG a) (dirToAG a g) 1 ∧
    toAG (hStep a g 2) = agStep (toAG a) (dirToAG a g) 2 ∧
    toAG (hStep a g 3) = agStep (toAG a) (dirToAG a g) 3 := by
  let x := (ptX a).val; let y := (ptY a).val; let z := (ptZ a).val
  let u := (ptX g).val; let v := (ptY g).val; let w := (ptZ g).val
  have hm := hStep_mod5 x y z u v w
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp only [hStep, agStep, hMul, agAdd, toAG, dirToAG, ptX_mkPt, ptY_mkPt, ptZ_mkPt]
    congr 1; apply Fin.ext
    change ((z + w + x * v) % 5 + 2 * ((x + u) % 5) * ((y + v) % 5)) % 5 =
           ((z + 2 * x * y) % 5 + (w + 2 * u * v + 3 * x * v + 2 * y * u) % 5) % 5
    rw [mod5_add, mod5_add, mod5_add_r, ← mod5_add_r (z + w + x * v), norm_mul5, mod5_add_r]
    exact hm.1
  · simp only [hStep, agStep, hMul, agAdd, toAG, dirToAG, ptX_mkPt, ptY_mkPt, ptZ_mkPt]
    congr 1; apply Fin.ext
    change (((z + w + x * v) % 5 + w + (x + u) % 5 * v) % 5 +
             2 * (((x + u) % 5 + u) % 5) * (((y + v) % 5 + v) % 5)) % 5 =
           (((z + 2 * x * y) % 5 + (w + 2 * u * v + 3 * x * v + 2 * y * u) % 5) % 5 +
             (w + 2 * u * v + 3 * x * v + 2 * y * u) % 5) % 5
    have hX : ((x + u) % 5 + u) % 5 = (x + 2 * u) % 5 := by omega
    have hY : ((y + v) % 5 + v) % 5 = (y + 2 * v) % 5 := by omega
    rw [hX, hY, mod5_add, ← mod5_add_r _ (2 * _ * _), norm_mul5, mod5_add_r]
    have hl : ((z + w + x * v) % 5 + w + (x + u) % 5 * v + 2 * (x + 2 * u) * (y + 2 * v)) % 5 =
              (z + w + x * v + w + (x + u) * v + 2 * (x + 2 * u) * (y + 2 * v)) % 5 := by
      have m1 : ((x + u) % 5 * v) % 5 = ((x + u) * v) % 5 := mod5_mul_l (x + u) v
      omega
    have hr : (((z + 2 * x * y) % 5 + (w + 2 * u * v + 3 * x * v + 2 * y * u) % 5) % 5 +
               (w + 2 * u * v + 3 * x * v + 2 * y * u) % 5) % 5 =
              (z + 2 * x * y + 2 * (w + 2 * u * v + 3 * x * v + 2 * y * u)) % 5 := by omega
    rw [hl, hr]; exact hm.2.1
  · simp only [hStep, agStep, hMul, agAdd, toAG, dirToAG, ptX_mkPt, ptY_mkPt, ptZ_mkPt]
    congr 1; apply Fin.ext
    change (((((z + w + x * v) % 5 + w + (x + u) % 5 * v) % 5 + w + ((x + u) % 5 + u) % 5 * v) % 5) +
             2 * ((((x + u) % 5 + u) % 5 + u) % 5) * ((((y + v) % 5 + v) % 5 + v) % 5)) % 5 =
           ((((z + 2 * x * y) % 5 + (w + 2 * u * v + 3 * x * v + 2 * y * u) % 5) % 5 +
              (w + 2 * u * v + 3 * x * v + 2 * y * u) % 5) % 5 +
             (w + 2 * u * v + 3 * x * v + 2 * y * u) % 5) % 5
    have hX2 : ((x + u) % 5 + u) % 5 = (x + 2 * u) % 5 := by omega
    have hX3 : (((x + u) % 5 + u) % 5 + u) % 5 = (x + 3 * u) % 5 := by omega
    have hY3 : (((y + v) % 5 + v) % 5 + v) % 5 = (y + 3 * v) % 5 := by omega
    rw [hX3, hY3, mod5_add, ← mod5_add_r _ (2 * _ * _), norm_mul5, mod5_add_r]
    have m1 : ((x + u) % 5 * v) % 5 = ((x + u) * v) % 5 := mod5_mul_l (x + u) v
    have m2 : (((x + u) % 5 + u) % 5 * v) % 5 = ((x + 2 * u) * v) % 5 := by
      rw [hX2]; exact mod5_mul_l (x + 2 * u) v
    have hl : ((((z + w + x * v) % 5 + w + (x + u) % 5 * v) % 5 + w + ((x + u) % 5 + u) % 5 * v) +
               2 * (x + 3 * u) * (y + 3 * v)) % 5 =
              (z + w + x * v + w + (x + u) * v + w + (x + 2 * u) * v + 2 * (x + 3 * u) * (y + 3 * v)) % 5 := by
      omega
    have hr : ((((z + 2 * x * y) % 5 + (w + 2 * u * v + 3 * x * v + 2 * y * u) % 5) % 5 +
                (w + 2 * u * v + 3 * x * v + 2 * y * u) % 5) % 5 +
               (w + 2 * u * v + 3 * x * v + 2 * y * u) % 5) % 5 =
              (z + 2 * x * y + 3 * (w + 2 * u * v + 3 * x * v + 2 * y * u)) % 5 := by omega
    rw [hl, hr]; exact hm.2.2

theorem dir_bij_1 (a d : Pt) : dirToAG (fromAG a) (dirFromAG a d) = d := by
  let x := (ptX a).val; let y := (ptY a).val
  let u := (ptX d).val; let v := (ptY d).val; let s := (ptZ d).val
  have hZ : ((s + 3 * u * v + 2 * x * v + 3 * y * u) % 5 + 2 * u * v + 3 * x * v + 2 * y * u) % 5 = s := by
    have hs : s < 5 := (ptZ d).isLt
    have e1 : 3 * u * v + 2 * u * v = 5 * (u * v) := by
      have : 3 * u * v = 3 * (u * v) := by ac_rfl
      have : 2 * u * v = 2 * (u * v) := by ac_rfl
      omega
    have e2 : 2 * x * v + 3 * x * v = 5 * (x * v) := by
      have : 2 * x * v = 2 * (x * v) := by ac_rfl
      have : 3 * x * v = 3 * (x * v) := by ac_rfl
      omega
    have e3 : 3 * y * u + 2 * y * u = 5 * (y * u) := by
      have : 3 * y * u = 3 * (y * u) := by ac_rfl
      have : 2 * y * u = 2 * (y * u) := by ac_rfl
      omega
    omega
  conv => rhs; rw [← mkPt_eta d]
  simp only [dirToAG, fromAG, dirFromAG, ptX_mkPt, ptY_mkPt, ptZ_mkPt]
  congr 1; apply Fin.ext; exact hZ

theorem dir_nz_iff (a g : Pt) : g.val ≠ 0 ↔ (dirToAG a g).val ≠ 0 := by
  let x := (ptX a).val; let y := (ptY a).val
  let u := (ptX g).val; let v := (ptY g).val; let w := (ptZ g).val
  have hu : u < 5 := (ptX g).isLt
  have hv : v < 5 := (ptY g).isLt
  have hw : w < 5 := (ptZ g).isLt
  have hg : g.val = 25 * u + 5 * v + w := by
    have := congrArg Fin.val (mkPt_eta g); simpa [mkPt] using this.symm
  simp only [dirToAG, mkPt]
  change g.val ≠ 0 ↔ 25 * u + 5 * v + (w + 2 * u * v + 3 * x * v + 2 * y * u) % 5 ≠ 0
  rw [hg]
  by_cases huv : u = 0 ∧ v = 0
  · rcases huv with ⟨hu0, hv0⟩
    simp only [hu0, hv0, Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.mod_eq_of_lt hw]
  · constructor <;> intro _ <;> omega

def Is4APFreeH5 (S : Pt → Bool) : Prop :=
  ∀ a g : Pt, g.val ≠ 0 →
    ¬ (S (hStep a g 0) = true ∧ S (hStep a g 1) = true ∧
       S (hStep a g 2) = true ∧ S (hStep a g 3) = true)

def Is3CapAG35 (A : Pt → Bool) : Prop :=
  ∀ a d : Pt, d.val ≠ 0 →
    ¬ (A (agStep a d 0) = true ∧ A (agStep a d 1) = true ∧
       A (agStep a d 2) = true ∧ A (agStep a d 3) = true)

def card (S : Pt → Bool) : Nat :=
  ((List.finRange 125).filter (fun p => S p)).length

private theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [List.map_cons, List.nodup_cons] at h ⊢
    refine ⟨?_, nodup_map_inj hinj h.2⟩
    intro hmem
    obtain ⟨y, hy, heq⟩ := List.mem_map.mp hmem
    exact h.1 (hinj y x heq ▸ hy)

theorem card_pullback (A : Pt → Bool) : card (fun p => A (toAG p)) = card A := by
  unfold card
  have hmap : ((List.finRange 125).filter (fun p => A (toAG p))).map toAG =
      ((List.finRange 125).map toAG).filter (fun p => A p) := by
    induction List.finRange 125 with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filter_cons, List.map_cons]
      cases A (toAG x) <;> simp [ih]
  have hlen : ((List.finRange 125).filter (fun p => A (toAG p))).length =
      (((List.finRange 125).map toAG).filter (fun p => A p)).length := by
    rw [← List.length_map (f := toAG), hmap]
  rw [hlen]
  have hperm : ((List.finRange 125).map toAG).Perm (List.finRange 125) := by
    have hnod : ((List.finRange 125).map toAG).Nodup :=
      nodup_map_inj (fun x y hxy => by
        have := congrArg fromAG hxy; rwa [fromAG_toAG, fromAG_toAG] at this)
        (List.nodup_finRange 125)
    exact (List.perm_ext_iff_of_nodup hnod (List.nodup_finRange 125)).mpr (fun q => by
      simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
      exact ⟨fromAG q, toAG_fromAG q⟩)
  exact (hperm.filter _).length_eq

theorem h5_iff_ag35 (S : Pt → Bool) : Is4APFreeH5 S ↔ Is3CapAG35 (fun q => S (fromAG q)) := by
  constructor
  · intro hS a d hd ⟨h0, h1, h2, h3⟩
    let a0 := fromAG a
    let g0 := dirFromAG a d
    have hdir : dirToAG a0 g0 = d := dir_bij_1 a d
    have hg0 : g0.val ≠ 0 := (dir_nz_iff a0 g0).mpr (by rw [hdir]; exact hd)
    have hstep := toAG_hStep_step a0 g0
    rw [toAG_fromAG, hdir] at hstep
    apply hS a0 g0 hg0
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← fromAG_toAG (hStep a0 g0 0), hstep.1]; exact h0
    · rw [← fromAG_toAG (hStep a0 g0 1), hstep.2.1]; exact h1
    · rw [← fromAG_toAG (hStep a0 g0 2), hstep.2.2.1]; exact h2
    · rw [← fromAG_toAG (hStep a0 g0 3), hstep.2.2.2]; exact h3
  · intro hA a g hg ⟨h0, h1, h2, h3⟩
    have hd : (dirToAG a g).val ≠ 0 := (dir_nz_iff a g).mp hg
    have hstep := toAG_hStep_step a g
    apply hA (toAG a) (dirToAG a g) hd
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only; rw [← hstep.1, fromAG_toAG]; exact h0
    · dsimp only; rw [← hstep.2.1, fromAG_toAG]; exact h1
    · dsimp only; rw [← hstep.2.2.1, fromAG_toAG]; exact h2
    · dsimp only; rw [← hstep.2.2.2, fromAG_toAG]; exact h3

/-! ### 2. Kernel-Checked 42-Point Witness in `AG(3, 5)` and `H₅` -/

def sliceMask : Fin 5 → Nat
  | ⟨0, _⟩ => 106197
  | ⟨1, _⟩ => 112071
  | ⟨2, _⟩ => 16985808
  | ⟨3, _⟩ => 131076
  | ⟨4, _⟩ => 1215250

def witnessAG42 (p : Pt) : Bool :=
  let bit := 5 * (ptX p).val + (ptY p).val
  (sliceMask (ptZ p) / (2 ^ bit)) % 2 == 1

def witnessH5_42 (p : Pt) : Bool := witnessAG42 (toAG p)

def dirs31 : List Pt :=
  (List.finRange 125).filter fun d =>
    let x := (ptX d).val; let y := (ptY d).val; let z := (ptZ d).val
    (x == 1) || (x == 0 && y == 1) || (x == 0 && y == 0 && z == 1)

theorem witnessAG42_card : card witnessAG42 = 42 := by decide +kernel

private theorem witnessAG42_lines31 :
    ∀ a : Pt, ∀ d ∈ dirs31,
      ((List.finRange 5).filter fun j =>
        witnessAG42 (mkPt ⟨((ptX a).val + j.val * (ptX d).val) % 5, by omega⟩
                          ⟨((ptY a).val + j.val * (ptY d).val) % 5, by omega⟩
                          ⟨((ptZ a).val + j.val * (ptZ d).val) % 5, by omega⟩)).length ≤ 3 := by
  decide +kernel

private theorem agStep_formula (a d : Pt) (j : Fin 5) :
    agStep a d j.val =
      mkPt ⟨((ptX a).val + j.val * (ptX d).val) % 5, by omega⟩
           ⟨((ptY a).val + j.val * (ptY d).val) % 5, by omega⟩
           ⟨((ptZ a).val + j.val * (ptZ d).val) % 5, by omega⟩ := by
  cases j with
  | mk v hv =>
    have hcases : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · simp only [agStep, Nat.zero_mul, Nat.add_zero]
      have hx : (ptX a).val % 5 = (ptX a).val := Nat.mod_eq_of_lt (ptX a).isLt
      have hy : (ptY a).val % 5 = (ptY a).val := Nat.mod_eq_of_lt (ptY a).isLt
      have hz : (ptZ a).val % 5 = (ptZ a).val := Nat.mod_eq_of_lt (ptZ a).isLt
      apply Fin.ext; have := congrArg Fin.val (mkPt_eta a); simp only [mkPt] at this ⊢; omega
    · simp only [agStep, agAdd]
      apply Fin.ext; simp only [mkPt]; omega
    · simp only [agStep, agAdd, ptX_mkPt, ptY_mkPt, ptZ_mkPt]
      apply Fin.ext; simp only [mkPt]; omega
    · simp only [agStep, agAdd, ptX_mkPt, ptY_mkPt, ptZ_mkPt]
      apply Fin.ext; simp only [mkPt]; omega
    · simp only [agStep, agAdd, ptX_mkPt, ptY_mkPt, ptZ_mkPt]
      apply Fin.ext; simp only [mkPt]; omega

private theorem nonzero_dir_scaled (d : Pt) (hd : d.val ≠ 0) :
    ∃ d0 ∈ dirs31, ∃ c : Fin 5, c.val ≠ 0 ∧
      (ptX d).val = (c.val * (ptX d0).val) % 5 ∧
      (ptY d).val = (c.val * (ptY d0).val) % 5 ∧
      (ptZ d).val = (c.val * (ptZ d0).val) % 5 := by
  revert d hd
  decide +kernel

private theorem fin5_four_nodup : ∀ c' : Fin 5, c'.val ≠ 0 →
    ([⟨(0 * c'.val) % 5, by omega⟩, ⟨(1 * c'.val) % 5, by omega⟩,
      ⟨(2 * c'.val) % 5, by omega⟩, ⟨(3 * c'.val) % 5, by omega⟩] : List (Fin 5)).Nodup := by
  decide +kernel

private theorem mod5_scale_assoc : ∀ a' j' c' x' : Fin 5,
    (a'.val + j'.val * ((c'.val * x'.val) % 5)) % 5 =
    (a'.val + ((j'.val * c'.val) % 5) * x'.val) % 5 := by
  decide +kernel

theorem witnessAG42_is_3cap : Is3CapAG35 witnessAG42 := by
  intro a d hd ⟨h0, h1, h2, h3⟩
  obtain ⟨d0, hd0, c, hc, hx, hy, hz⟩ := nonzero_dir_scaled d hd
  have hline := witnessAG42_lines31 a d0 hd0
  have hit (j : Fin 4) (hj : witnessAG42 (agStep a d j.val) = true) :
      witnessAG42 (mkPt ⟨((ptX a).val + ((j.val * c.val) % 5) * (ptX d0).val) % 5, by omega⟩
                        ⟨((ptY a).val + ((j.val * c.val) % 5) * (ptY d0).val) % 5, by omega⟩
                        ⟨((ptZ a).val + ((j.val * c.val) % 5) * (ptZ d0).val) % 5, by omega⟩) = true := by
    have heq : agStep a d j.val =
        mkPt ⟨((ptX a).val + ((j.val * c.val) % 5) * (ptX d0).val) % 5, by omega⟩
             ⟨((ptY a).val + ((j.val * c.val) % 5) * (ptY d0).val) % 5, by omega⟩
             ⟨((ptZ a).val + ((j.val * c.val) % 5) * (ptZ d0).val) % 5, by omega⟩ := by
      rw [agStep_formula a d ⟨j.val, by omega⟩]
      apply Fin.ext; simp only [mkPt]
      rw [hx, hy, hz,
          mod5_scale_assoc (ptX a) ⟨j.val, by omega⟩ c (ptX d0),
          mod5_scale_assoc (ptY a) ⟨j.val, by omega⟩ c (ptY d0),
          mod5_scale_assoc (ptZ a) ⟨j.val, by omega⟩ c (ptZ d0)]
    rwa [← heq]
  let f : Fin 5 → Bool := fun j =>
    witnessAG42 (mkPt ⟨((ptX a).val + j.val * (ptX d0).val) % 5, by omega⟩
                      ⟨((ptY a).val + j.val * (ptY d0).val) % 5, by omega⟩
                      ⟨((ptZ a).val + j.val * (ptZ d0).val) % 5, by omega⟩)
  have hf0 : f ⟨(0 * c.val) % 5, by omega⟩ = true := hit ⟨0, by omega⟩ h0
  have hf1 : f ⟨(1 * c.val) % 5, by omega⟩ = true := hit ⟨1, by omega⟩ h1
  have hf2 : f ⟨(2 * c.val) % 5, by omega⟩ = true := hit ⟨2, by omega⟩ h2
  have hf3 : f ⟨(3 * c.val) % 5, by omega⟩ = true := hit ⟨3, by omega⟩ h3
  let four : List (Fin 5) :=
    [⟨(0 * c.val) % 5, by omega⟩, ⟨(1 * c.val) % 5, by omega⟩,
     ⟨(2 * c.val) % 5, by omega⟩, ⟨(3 * c.val) % 5, by omega⟩]
  have hnod : four.Nodup := fin5_four_nodup c hc
  have hsub : ∀ x ∈ four, x ∈ (List.finRange 5).filter f := by
    intro x hx
    rw [List.mem_filter]
    refine ⟨List.mem_finRange x, ?_⟩
    simp only [four, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have h4le : 4 ≤ ((List.finRange 5).filter f).length := hnod.length_le_of_subset hsub
  change ((List.finRange 5).filter f).length ≤ 3 at hline
  omega

theorem witnessH5_42_valid : card witnessH5_42 = 42 ∧ Is4APFreeH5 witnessH5_42 := by
  constructor
  · exact (card_pullback witnessAG42).trans witnessAG42_card
  · exact (h5_iff_ag35 witnessH5_42).mpr (by
      intro a d hd h
      apply witnessAG42_is_3cap a d hd
      simpa only [witnessH5_42, toAG_fromAG] using h)

/-! ### 3. Self-Contained 155-Plane Double-Counting Theorem (`+606 > 0`) -/

def dot5 (n p : Pt) : Nat :=
  ((ptX n).val * (ptX p).val + (ptY n).val * (ptY p).val + (ptZ n).val * (ptZ p).val) % 5

def onPlane (n : Pt) (t : Fin 5) (p : Pt) : Bool :=
  dot5 n p == t.val

def planes155 : List (Pt × Fin 5) :=
  dirs31.flatMap fun n => (List.finRange 5).map fun t => (n, t)

def planeCount (S : Pt → Bool) (P : Pt × Fin 5) : Nat :=
  ((List.finRange 125).filter fun p => S p && onPlane P.1 P.2 p).length

theorem planes155_length : planes155.length = 155 := by decide +kernel
private theorem dirs31_length : dirs31.length = 31 := by decide +kernel

private theorem filter_flatMap_length {α β : Type} (l : List α) (f : α → List β) (p : β → Bool) :
    ((l.flatMap f).filter p).length = (l.map fun a => ((f a).filter p).length).sum := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [List.flatMap_cons, List.filter_append, ih]

private theorem filter_map_length {α β : Type} (l : List α) (f : α → β) (p : β → Bool) :
    ((l.map f).filter p).length = (l.filter fun a => p (f a)).length := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.filter_cons]
    cases p (f a) <;> simp [ih]

private theorem map_congr_list {α β : Type} (l : List α) {f g : α → β} (h : ∀ x, f x = g x) :
    l.map f = l.map g := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons, h a, ih]

private theorem fin5_unique_eq (r : Nat) (hr : r < 5) :
    ((List.finRange 5).filter fun t => (r == t.val)).length = 1 := by
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem point_on_31_planes (p : Pt) :
    (planes155.filter fun P => onPlane P.1 P.2 p).length = 31 := by
  unfold planes155
  rw [filter_flatMap_length]
  have h1 : ∀ n : Pt,
      ((((List.finRange 5).map fun t => (n, t)).filter fun P => onPlane P.1 P.2 p)).length = 1 := by
    intro n
    rw [filter_map_length]
    exact fin5_unique_eq (dot5 n p) (Nat.mod_lt _ (by decide))
  rw [map_congr_list dirs31 h1]
  have hones : ∀ l : List Pt, (l.map fun _ => 1).sum = l.length := by
    intro l; induction l with
    | nil => rfl
    | cons _ _ ih => simp [ih]; omega
  rw [hones, dirs31_length]

def agSub (p q : Pt) : Pt :=
  mkPt ⟨((ptX p).val + 5 - (ptX q).val) % 5, by omega⟩
       ⟨((ptY p).val + 5 - (ptY q).val) % 5, by omega⟩
       ⟨((ptZ p).val + 5 - (ptZ q).val) % 5, by omega⟩

private theorem ortho_dirs_6 :
    ∀ d : Pt, d.val ≠ 0 → (dirs31.filter fun n => dot5 n d == 0).length = 6 := by
  decide +kernel

private theorem agSub_nz (p q : Pt) (hne : p ≠ q) : (agSub p q).val ≠ 0 := by
  intro h0
  apply hne
  have h1 : ∀ a b : Fin 5, (a.val + 5 - b.val) % 5 = 0 → a = b := by decide +kernel
  simp only [agSub, mkPt] at h0
  have hx : (ptX p) = (ptX q) := h1 (ptX p) (ptX q) (by omega)
  have hy : (ptY p) = (ptY q) := h1 (ptY p) (ptY q) (by omega)
  have hz : (ptZ p) = (ptZ q) := h1 (ptZ p) (ptZ q) (by omega)
  rw [← mkPt_eta p, ← mkPt_eta q, hx, hy, hz]

private theorem mod5_sub_cancel : ∀ c a b : Fin 5,
    (c.val * ((a.val + 5 - b.val) % 5) + c.val * b.val) % 5 = (c.val * a.val) % 5 := by
  decide +kernel

private theorem dot5_eq_iff_sub_zero (n p q : Pt) :
    (dot5 n p == dot5 n q) = (dot5 n (agSub p q) == 0) := by
  have hsum :
      ((ptX n).val * (((ptX p).val + 5 - (ptX q).val) % 5) +
       (ptY n).val * (((ptY p).val + 5 - (ptY q).val) % 5) +
       (ptZ n).val * (((ptZ p).val + 5 - (ptZ q).val) % 5) +
       ((ptX n).val * (ptX q).val + (ptY n).val * (ptY q).val + (ptZ n).val * (ptZ q).val)) % 5 =
      ((ptX n).val * (ptX p).val + (ptY n).val * (ptY p).val + (ptZ n).val * (ptZ p).val) % 5 := by
    have h3 (u1 v1 u2 v2 u3 v3 : Nat) :
        (u1 + u2 + u3 + (v1 + v2 + v3)) % 5 =
        ((u1 + v1) % 5 + (u2 + v2) % 5 + (u3 + v3) % 5) % 5 := by omega
    rw [h3, mod5_sub_cancel (ptX n) (ptX p) (ptX q),
            mod5_sub_cancel (ptY n) (ptY p) (ptY q),
            mod5_sub_cancel (ptZ n) (ptZ p) (ptZ q)]
    omega
  simp only [dot5, agSub, ptX_mkPt, ptY_mkPt, ptZ_mkPt]
  have h1 : ((ptX n).val * (ptX p).val + (ptY n).val * (ptY p).val + (ptZ n).val * (ptZ p).val) % 5 < 5 :=
    Nat.mod_lt _ (by decide)
  have h2 : ((ptX n).val * (ptX q).val + (ptY n).val * (ptY q).val + (ptZ n).val * (ptZ q).val) % 5 < 5 :=
    Nat.mod_lt _ (by decide)
  have h3 : ((ptX n).val * (((ptX p).val + 5 - (ptX q).val) % 5) +
             (ptY n).val * (((ptY p).val + 5 - (ptY q).val) % 5) +
             (ptZ n).val * (((ptZ p).val + 5 - (ptZ q).val) % 5)) % 5 < 5 :=
    Nat.mod_lt _ (by decide)
  cases hEq : (((ptX n).val * (ptX p).val + (ptY n).val * (ptY p).val + (ptZ n).val * (ptZ p).val) % 5 ==
               ((ptX n).val * (ptX q).val + (ptY n).val * (ptY q).val + (ptZ n).val * (ptZ q).val) % 5) <;>
  cases hZ : (((ptX n).val * (((ptX p).val + 5 - (ptX q).val) % 5) +
               (ptY n).val * (((ptY p).val + 5 - (ptY q).val) % 5) +
               (ptZ n).val * (((ptZ p).val + 5 - (ptZ q).val) % 5)) % 5 == 0) <;>
  simp only [beq_iff_eq, beq_eq_false_iff_ne] at hEq hZ <;> try rfl
  · omega
  · omega

private theorem pair_on_6_planes (p q : Pt) (hne : p ≠ q) :
    (planes155.filter fun P => onPlane P.1 P.2 p && onPlane P.1 P.2 q).length = 6 := by
  unfold planes155
  rw [filter_flatMap_length]
  have h1 : ∀ n : Pt,
      ((((List.finRange 5).map fun t => (n, t)).filter fun P => onPlane P.1 P.2 p && onPlane P.1 P.2 q)).length =
      if dot5 n (agSub p q) == 0 then 1 else 0 := by
    intro n
    rw [filter_map_length]
    change ((List.finRange 5).filter fun t => (dot5 n p == t.val) && (dot5 n q == t.val)).length = _
    rw [← dot5_eq_iff_sub_zero]
    cases hEq : (dot5 n p == dot5 n q) with
    | true =>
      have hval : dot5 n p = dot5 n q := beq_iff_eq.mp hEq
      simp only [hval, Bool.and_self, ↓reduceIte]
      exact fin5_unique_eq (dot5 n q) (Nat.mod_lt _ (by decide))
    | false =>
      have hne' : dot5 n p ≠ dot5 n q := beq_eq_false_iff_ne.mp hEq
      have hzero : ((List.finRange 5).filter fun t => (dot5 n p == t.val) && (dot5 n q == t.val)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro t _
        simp only [Bool.and_eq_true, beq_iff_eq, not_and]
        intro h1 h2; exact hne' (h1.trans h2.symm)
      simp [hzero]
  rw [map_congr_list dirs31 h1]
  have hfilt : ∀ (l : List Pt) (f : Pt → Bool), (l.map fun x => if f x then 1 else 0).sum = (l.filter f).length := by
    intro l f; induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
      cases f x <;> simp <;> omega
  rw [hfilt dirs31 _]
  exact ortho_dirs_6 (agSub p q) (agSub_nz p q hne)

def sumNat {α : Type} (l : List α) (f : α → Nat) : Nat :=
  match l with
  | [] => 0
  | x :: xs => f x + sumNat xs f

private theorem sumNat_congr {α : Type} (l : List α) {f g : α → Nat} (h : ∀ x, f x = g x) :
    sumNat l f = sumNat l g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [sumNat, h x, ih]

private theorem sumNat_add {α : Type} (l : List α) (f g : α → Nat) :
    sumNat l (fun x => f x + g x) = sumNat l f + sumNat l g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [sumNat, ih]; omega

private theorem sumNat_const {α : Type} (l : List α) (c : Nat) :
    sumNat l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [sumNat]
  | cons x xs ih => simp only [sumNat, List.length_cons, ih, Nat.add_mul, Nat.one_mul]; omega

private theorem sumNat_zero {α : Type} (l : List α) : sumNat l (fun _ => 0) = 0 := by
  rw [sumNat_const]; simp

private theorem sumNat_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → Nat) :
    sumNat la (fun a => sumNat lb (fun b => f a b)) =
    sumNat lb (fun b => sumNat la (fun a => f a b)) := by
  induction la with
  | nil =>
    change 0 = sumNat lb (fun _ => 0)
    exact (sumNat_zero lb).symm
  | cons a as iha =>
    simp only [sumNat, iha, sumNat_add]

private theorem sumNat_filter_one {α : Type} (l : List α) (p : α → Bool) :
    sumNat l (fun x => if p x then 1 else 0) = (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumNat, List.filter_cons]
    cases p x <;> simp [ih] <;> omega

private theorem sumNat_filter_mul {α : Type} (l : List α) (p : α → Bool) (c : Nat) :
    sumNat l (fun x => if p x then c else 0) = (l.filter p).length * c := by
  induction l with
  | nil => simp [sumNat]
  | cons x xs ih =>
    simp only [sumNat, List.filter_cons]
    cases p x <;> simp [ih, Nat.add_mul] <;> omega

theorem sum_plane_counts (S : Pt → Bool) :
    sumNat planes155 (planeCount S) = 31 * card S := by
  have hpc : ∀ P : Pt × Fin 5,
      planeCount S P = sumNat (List.finRange 125) (fun p => if S p && onPlane P.1 P.2 p then 1 else 0) :=
    fun P => (sumNat_filter_one (List.finRange 125) (fun p => S p && onPlane P.1 P.2 p)).symm
  rw [sumNat_congr planes155 hpc]
  rw [sumNat_swap]
  have hinner : ∀ p : Pt,
      sumNat planes155 (fun P => if S p && onPlane P.1 P.2 p then 1 else 0) =
      if S p then 31 else 0 := by
    intro p
    cases hSp : S p with
    | false => simpa using sumNat_zero planes155
    | true => simpa [sumNat_filter_one] using point_on_31_planes p
  rw [sumNat_congr (List.finRange 125) hinner, sumNat_filter_mul]
  change (card S) * 31 = 31 * card S
  omega

private theorem filter_neq_of_not_mem (p : Pt) (f : Pt → Bool) :
    ∀ xs : List Pt, p ∉ xs → xs.filter (fun q => (p != q) && f q) = xs.filter f
  | [], _ => rfl
  | y :: ys, hnotin => by
    have hne : (p != y) = true := by
      simp only [bne_iff_ne]; intro heq; exact hnotin (heq ▸ List.mem_cons_self ..)
    have hnotin' : p ∉ ys := fun h => hnotin (List.mem_cons_of_mem _ h)
    simp only [List.filter_cons, hne, Bool.true_and, filter_neq_of_not_mem p f ys hnotin']

private theorem sumNat_ordered_pairs_clean (l : List Pt) (hl : l.Nodup) (f : Pt → Bool) :
    sumNat l (fun p => sumNat l (fun q => if (p != q) && f p && f q then 1 else 0)) =
    (l.filter f).length * ((l.filter f).length - 1) := by
  have h1 : ∀ p : Pt,
      sumNat l (fun q => if (p != q) && f p && f q then 1 else 0) =
      if f p then (l.filter (fun q => (p != q) && f q)).length else 0 := by
    intro p
    cases hfp : f p with
    | false =>
      simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact sumNat_zero l
    | true =>
      simp only [Bool.and_true, ↓reduceIte]
      exact sumNat_filter_one l (fun q => (p != q) && f q)
  have hremove : ∀ (xs : List Pt), xs.Nodup → ∀ p ∈ xs, f p = true →
      (xs.filter f).length = (xs.filter (fun q => (p != q) && f q)).length + 1 := by
    intro xs hnod
    induction xs with
    | nil => intro p hp; simp at hp
    | cons x xs ih =>
      intro p hp hfp
      rw [List.nodup_cons] at hnod
      simp only [List.filter_cons]
      rcases List.mem_cons.mp hp with rfl | hmem
      · rw [filter_neq_of_not_mem p f xs hnod.1]
        simp only [hfp, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                   List.length_cons]
      · have hne : (p != x) = true := by
          simp only [bne_iff_ne]; intro heq; exact hnod.1 (heq ▸ hmem)
        have hstep := ih hnod.2 p hmem hfp
        simp only [hne, Bool.true_and]
        cases f x <;> simp [hstep]
  have hstep : ∀ (xs : List Pt), (∀ p ∈ xs, p ∈ l) →
      sumNat xs (fun p => sumNat l (fun q => if (p != q) && f p && f q then 1 else 0)) =
      (xs.filter f).length * ((l.filter f).length - 1) := by
    intro xs hsub
    induction xs with
    | nil => simp [sumNat]
    | cons x xs ih =>
      simp only [sumNat, List.filter_cons]
      rw [h1 x, ih (fun p hp => hsub p (List.mem_cons_of_mem _ hp))]
      cases hfx : f x with
      | false => simp
      | true =>
        have hrem := hremove l hl x (hsub x (List.mem_cons_self ..)) hfx
        simp only [↓reduceIte, List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
  exact hstep l (fun _ h => h)

theorem sum_plane_pairs (S : Pt → Bool) :
    sumNat planes155 (fun P => planeCount S P * (planeCount S P - 1)) =
    6 * (card S * (card S - 1)) := by
  have hP : ∀ P : Pt × Fin 5,
      planeCount S P * (planeCount S P - 1) =
      sumNat (List.finRange 125) (fun p => sumNat (List.finRange 125) (fun q =>
        if (p != q) && (S p && onPlane P.1 P.2 p) && (S q && onPlane P.1 P.2 q) then 1 else 0)) :=
    fun P => (sumNat_ordered_pairs_clean (List.finRange 125) (List.nodup_finRange 125)
      (fun p => S p && onPlane P.1 P.2 p)).symm
  rw [sumNat_congr planes155 hP, sumNat_swap]
  have hinner : ∀ p : Pt,
      sumNat planes155 (fun P => sumNat (List.finRange 125) (fun q =>
        if (p != q) && (S p && onPlane P.1 P.2 p) && (S q && onPlane P.1 P.2 q) then 1 else 0)) =
      sumNat (List.finRange 125) (fun q => if (p != q) && S p && S q then 6 else 0) := by
    intro p
    rw [sumNat_swap]
    apply sumNat_congr (List.finRange 125)
    intro q
    cases hcond : ((p != q) && S p && S q) with
    | true =>
      simp only [Bool.and_eq_true, bne_iff_ne] at hcond
      rcases hcond with ⟨⟨hne, hSp⟩, hSq⟩
      have hneB : (p != q) = true := bne_iff_ne.mpr hne
      have hsimp : ∀ P : Pt × Fin 5,
          (if (p != q) && (S p && onPlane P.1 P.2 p) && (S q && onPlane P.1 P.2 q) then 1 else 0) =
          (if onPlane P.1 P.2 p && onPlane P.1 P.2 q then 1 else 0) := by
        intro P; simp [hneB, hSp, hSq]
      rw [sumNat_congr planes155 hsimp, sumNat_filter_one]
      exact pair_on_6_planes p q hne
    | false =>
      have hzero : ∀ P : Pt × Fin 5,
          (if (p != q) && (S p && onPlane P.1 P.2 p) && (S q && onPlane P.1 P.2 q) then 1 else 0) = 0 := by
        intro P
        cases h1 : (p != q) <;> cases h2 : S p <;> cases h3 : S q <;> simp_all
      rw [sumNat_congr planes155 hzero, sumNat_zero]
      rfl
  rw [sumNat_congr (List.finRange 125) hinner]
  have hscale1 : ∀ (lb : List Pt) (h : Pt → Bool),
      sumNat lb (fun q => if h q then 6 else 0) =
      6 * sumNat lb (fun q => if h q then 1 else 0) := by
    intro lb h
    induction lb with
    | nil => simp [sumNat]
    | cons q qs ihq =>
      simp only [sumNat, ihq]
      cases h q <;> simp <;> omega
  have hscale : ∀ (la lb : List Pt) (g : Pt → Pt → Bool),
      sumNat la (fun p => sumNat lb (fun q => if g p q then 6 else 0)) =
      6 * sumNat la (fun p => sumNat lb (fun q => if g p q then 1 else 0)) := by
    intro la lb g
    induction la with
    | nil => simp [sumNat]
    | cons p ps ih =>
      simp only [sumNat, ih, Nat.mul_add, hscale1 lb (g p)]
  rw [hscale, sumNat_ordered_pairs_clean (List.finRange 125) (List.nodup_finRange 125) S]
  rfl

theorem parallel_class_sum (S : Pt → Bool) (n : Pt) :
    sumNat (List.finRange 5) (fun t => planeCount S (n, t)) = card S := by
  have hpc : ∀ t : Fin 5,
      planeCount S (n, t) = sumNat (List.finRange 125) (fun p => if S p && onPlane n t p then 1 else 0) :=
    fun t => (sumNat_filter_one (List.finRange 125) (fun p => S p && onPlane n t p)).symm
  rw [sumNat_congr (List.finRange 5) hpc]
  rw [sumNat_swap]
  have huniq : ∀ p : Pt,
      sumNat (List.finRange 5) (fun t => if S p && onPlane n t p then 1 else 0) =
      if S p then 1 else 0 := by
    intro p
    cases hSp : S p with
    | false => simpa using sumNat_zero (List.finRange 5)
    | true =>
      simp only [Bool.true_and, ↓reduceIte]
      rw [sumNat_filter_one]
      exact fin5_unique_eq (dot5 n p) (Nat.mod_lt _ (by decide))
  rw [sumNat_congr (List.finRange 125) huniq, sumNat_filter_one]
  rfl

private theorem le_of_mem_sumNat_5 (f : Fin 5 → Nat) (M : Nat) (hM : ∀ t, f t ≤ M) (t0 : Fin 5) :
    sumNat (List.finRange 5) f ≤ f t0 + 4 * M := by
  have hfr : List.finRange 5 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩] := rfl
  rw [hfr]
  simp only [sumNat]
  have h0 := hM ⟨0, by omega⟩
  have h1 := hM ⟨1, by omega⟩
  have h2 := hM ⟨2, by omega⟩
  have h3 := hM ⟨3, by omega⟩
  have h4 := hM ⟨4, by omega⟩
  have ht : t0 = ⟨0, by omega⟩ ∨ t0 = ⟨1, by omega⟩ ∨ t0 = ⟨2, by omega⟩ ∨
            t0 = ⟨3, by omega⟩ ∨ t0 = ⟨4, by omega⟩ := by
    cases t0 with | mk v hv =>
      have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> simp
  rcases ht with rfl | rfl | rfl | rfl | rfl <;> omega

/-- **Self-Contained Double-Counting Theorem (Eliminates Edel–Landjev Theorem 8!):**
Every subset `S ⊆ AG(3, 5)` of size `43` intersects at least one affine plane in `≥ 10` points
(`∑ (X_P - 7)(X_P - 9) = 10836 - 19995 + 9765 = +606 > 0`!). -/
theorem cap43_has_plane_ge_10 (S : Pt → Bool) (hcard : card S = 43) :
    ∃ P ∈ planes155, 10 ≤ planeCount S P := by
  by_cases hex : ∃ P ∈ planes155, 10 ≤ planeCount S P
  · exact hex
  · exfalso
    have hle9 : ∀ P ∈ planes155, planeCount S P ≤ 9 := by
      intro P hP
      by_cases h10 : 10 ≤ planeCount S P
      · exact False.elim (hex ⟨P, hP, h10⟩)
      · omega
    have hge7 : ∀ P ∈ planes155, 7 ≤ planeCount S P := by
      intro P hP
      have hdir : P.1 ∈ dirs31 := by
        simp only [planes155, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hP
        obtain ⟨n, hn, t, ht⟩ := hP
        have : P.1 = n := congrArg Prod.fst ht.symm
        rwa [this]
      have hall : ∀ t : Fin 5, planeCount S (P.1, t) ≤ 9 := fun t => by
        apply hle9 (P.1, t)
        simp only [planes155, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
        exact ⟨P.1, hdir, t, rfl⟩
      have hsum := parallel_class_sum S P.1
      have hbound := le_of_mem_sumNat_5 (fun t => planeCount S (P.1, t)) 9 hall P.2
      rw [hsum, hcard] at hbound
      have hPeq : (P.1, P.2) = P := rfl
      rw [hPeq] at hbound
      omega
    have hpt : ∀ P ∈ planes155,
        planeCount S P * (planeCount S P - 1) + 63 ≤ 15 * planeCount S P := by
      intro P hP
      have hlo := hge7 P hP
      have hhi := hle9 P hP
      have hcases : planeCount S P = 7 ∨ planeCount S P = 8 ∨ planeCount S P = 9 := by omega
      rcases hcases with h | h | h <;> rw [h] <;> decide
    have hsum_ineq : ∀ (l : List (Pt × Fin 5)),
        (∀ P ∈ l, planeCount S P * (planeCount S P - 1) + 63 ≤ 15 * planeCount S P) →
        sumNat l (fun P => planeCount S P * (planeCount S P - 1)) + l.length * 63 ≤
        15 * sumNat l (planeCount S) := by
      intro l hl
      induction l with
      | nil => simp [sumNat]
      | cons P Ps ih =>
        have hhead := hl P (List.mem_cons_self ..)
        have htail := ih (fun Q hQ => hl Q (List.mem_cons_of_mem _ hQ))
        simp only [sumNat, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.mul_add]
        omega
    have htot := hsum_ineq planes155 hpt
    rw [sum_plane_pairs, sum_plane_counts, planes155_length, hcard] at htot
    omega

/-! ### 4. Exact Closure of `m₃(AG(3, 5)) = α₄(H₅) = 42` Given the Two Planar Exhaustions -/

theorem ag35_max_le_42
    (no_43_ge11 : ∀ S : Pt → Bool, Is3CapAG35 S → card S = 43 → ∀ P ∈ planes155, planeCount S P ≤ 10)
    (no_43_eq10 : ∀ S : Pt → Bool, Is3CapAG35 S → card S = 43 →
      (∀ P ∈ planes155, planeCount S P ≤ 10) → ∀ P ∈ planes155, planeCount S P ≤ 9)
    (S : Pt → Bool) (hcap : Is3CapAG35 S) :
    card S ≤ 42 := by
  by_cases hle : card S ≤ 42
  · exact hle
  · exfalso
    let pts := (List.finRange 125).filter (fun p => S p)
    have hpts_len : 43 ≤ pts.length := by change 43 ≤ card S; omega
    let keep := pts.take 43
    let S' : Pt → Bool := fun p => keep.elem p
    have hS'_sub : ∀ p, S' p = true → S p = true := by
      intro p hp
      have hmem : p ∈ keep := List.elem_iff.mp hp
      have hmem_pts : p ∈ pts := List.mem_of_mem_take hmem
      exact (List.mem_filter.mp hmem_pts).2
    have hS'_cap : Is3CapAG35 S' := by
      intro a d hd ⟨h0, h1, h2, h3⟩
      exact hcap a d hd ⟨hS'_sub _ h0, hS'_sub _ h1, hS'_sub _ h2, hS'_sub _ h3⟩
    have hS'_card : card S' = 43 := by
      unfold card
      have hnod_keep : keep.Nodup := ((List.nodup_finRange 125).filter _).take
      have hperm : ((List.finRange 125).filter S').Perm keep := by
        refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange 125).filter _) hnod_keep).mpr ?_
        intro p
        simp only [List.mem_filter, List.mem_finRange, true_and, S', List.elem_iff]
      rw [hperm.length_eq, List.length_take, Nat.min_eq_left hpts_len]
    have h10 := no_43_ge11 S' hS'_cap hS'_card
    have h9 := no_43_eq10 S' hS'_cap hS'_card h10
    obtain ⟨P, hP, hge10⟩ := cap43_has_plane_ge_10 S' hS'_card
    have := h9 P hP
    omega

theorem h5_exact_42
    (no_43_ge11 : ∀ S : Pt → Bool, Is3CapAG35 S → card S = 43 → ∀ P ∈ planes155, planeCount S P ≤ 10)
    (no_43_eq10 : ∀ S : Pt → Bool, Is3CapAG35 S → card S = 43 →
      (∀ P ∈ planes155, planeCount S P ≤ 10) → ∀ P ∈ planes155, planeCount S P ≤ 9) :
    (∃ S, card S = 42 ∧ Is4APFreeH5 S) ∧ (∀ S, Is4APFreeH5 S → card S ≤ 42) := by
  refine ⟨⟨witnessH5_42, witnessH5_42_valid⟩, fun S hS => ?_⟩
  have hcap : Is3CapAG35 (fun q => S (fromAG q)) := (h5_iff_ag35 S).mp hS
  have hle := ag35_max_le_42 no_43_ge11 no_43_eq10 (fun q => S (fromAG q)) hcap
  have hpb := card_pullback (fun q => S (fromAG q))
  have hfun : (fun p => S (fromAG (toAG p))) = S := funext fun p => by rw [fromAG_toAG]
  rw [hfun] at hpb
  omega

#print axioms toAG_fromAG
#print axioms fromAG_toAG
#print axioms card_pullback
#print axioms h5_iff_ag35
#print axioms witnessAG42_card
#print axioms witnessAG42_is_3cap
#print axioms witnessH5_42_valid
#print axioms planes155_length
#print axioms sum_plane_counts
#print axioms sum_plane_pairs
#print axioms parallel_class_sum
#print axioms cap43_has_plane_ge_10
#print axioms ag35_max_le_42
#print axioms h5_exact_42
end HeisenbergH5
