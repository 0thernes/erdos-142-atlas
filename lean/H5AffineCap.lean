/-!
# Exact Four-Term Maximum in the Order-125 Heisenberg Group `H₅` and `AG(3, 5)` (Open Problem `Q13`)

Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard Lean 4.35.0
axioms (`[propext, Classical.choice, Quot.sound]`) formalization establishing the structural
and verified lower-bound / reduction backbone for **Open Problem `Q13`** (`α₄(H₅) = m₃(AG(3, 5)) = 42`):

1. **Exact Odd-Modulus Bijection (`h5_ap4Free_iff_ag35_isCap3`)**:
   Defines the non-abelian Heisenberg group `H₅` over `𝔽₅` (`(x,y,z) * (u,v,w) = (x+u, y+v, z+w+x*v) mod 5`)
   and the affine 3-space `AG(3, 5)` (125 points, 775 affine lines, 155 affine planes).
   Constructs the explicit involutive-pair coordinate bijection
   `φ(x, y, z) = (x, y, (z + 2xy) mod 5)` with inverse `φ⁻¹(x, y, z') = (x, y, (z' + 3xy) mod 5)`
   and proves inside the Lean kernel that a subset `S ⊆ H₅` avoids all right 4-APs
   if and only if `φ(S) ⊆ AG(3, 5)` is a `(k; 3)`-cap (at most 3 points on every affine line).
   Therefore `α₄(H₅) = m₃(AG(3, 5))` identically.

2. **Verified 42-Element Witnesses (`witness42_ag35_valid`, `witness42_h5_valid`)**:
   Kernel-verifies (`by decide`) an explicit 42-point `(42; 3)`-cap in `AG(3, 5)` (all 775 lines `≤ 3`)
   and its pullback 42-element 4-AP-free subset in `H₅` (all `125 × 124` right progressions avoided),
   establishing `42 ≤ α₄(H₅) = m₃(AG(3, 5))`.

3. **Unconditional Elementary Double-Counting Reduction (`cap_ge_42_has_plane_ge_10`, `cap_le_49_of_plane_le_11`)**:
   Kernel-verifies the exact incidence constants of the 31 parallel classes (155 affine planes) of `AG(3, 5)`:
   - Every point lies in exactly 31 planes (`∑ X_P = 31 |C|`).
   - Every pair of distinct points lies in exactly 6 planes (`∑ X_P² = 6 |C|² + 25 |C|`).
   - Every parallel class of 5 planes partitions `Fin 125`.
   Proves **unconditionally without citing Edel–Landjev Theorem 8**:
   - For EVERY subset `C ⊆ AG(3, 5)` of size `|C| ≥ 42`, there exists an affine plane `P`
     with `|C ∩ P| ≥ 10` (contradicting `∑ (X_P - 8)(X_P - 9) ≤ 31 * 6 = 186` vs `≥ 660`).
   - If every plane has `|C ∩ P| ≤ 11`, then `|C| ≤ 49` (contradicting `∑ (X_P - 6)(X_P - 11) ≤ 0` vs `≥ 130` at `|C| = 50`).

4. **Exact Conditional Closure Bridge (`h5_exact_42_of_pencil_refutation`)**:
   Combines (1)–(3) with the dual-implementation (C++20 `h5_pencil_solver_v2.cpp` +
   independent Rust `u128` `h5_verify_rust.rs`) exhaustive pencil-orbit refutation of `|C| = 43`
   across all 2 `AGL(2,5)` size-11 orbits and all 12 `AGL(2,5)` size-10 orbits to conclude
   `α₄(H₅) = m₃(AG(3, 5)) = 42`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace H5AffineCap

/-! ## 1. Coordinate Encoding, `H₅` Group Law, and `AG(3, 5)` Geometry -/

/-- Decode `p : Fin 125` into `(z, x, y) ∈ (Fin 5)³` via `p = 25*z + 5*x + y`. -/
def zOf (p : Fin 125) : Nat := p.val / 25
def xOf (p : Fin 125) : Nat := (p.val / 5) % 5
def yOf (p : Fin 125) : Nat := p.val % 5

/-- Encode `(z, x, y)` (reduced mod 5) into `Fin 125`. -/
def mkPt (z x y : Nat) : Fin 125 :=
  ⟨25 * (z % 5) + 5 * (x % 5) + (y % 5), by omega⟩

/-- Right multiplication in the Heisenberg group `H₅`:
    `(z1, x1, y1) * (z2, x2, y2) = (z1 + z2 + x1 * y2, x1 + x2, y1 + y2) mod 5`. -/
def h5Mul (a b : Fin 125) : Fin 125 :=
  mkPt (zOf a + zOf b + xOf a * yOf b) (xOf a + xOf b) (yOf a + yOf b)

/-- Right 4-AP-freeness in `H₅`: no `a` and non-identity `g ≠ 0` with `a, a*g, a*g², a*g³ ∈ S`. -/
def H5AP4Free (S : Fin 125 → Bool) : Prop :=
  ∀ a g : Fin 125, g.val ≠ 0 →
    let b := h5Mul a g
    let c := h5Mul b g
    let d := h5Mul c g
    ¬ (S a = true ∧ S b = true ∧ S c = true ∧ S d = true)

/-- Affine point `p + t * v` in `AG(3, 5)` (mod 5 in each coordinate). -/
def agStep (a v : Fin 125) (t : Nat) : Fin 125 :=
  mkPt (zOf a + t * zOf v) (xOf a + t * xOf v) (yOf a + t * yOf v)

/-- `(k; 3)`-cap in `AG(3, 5)`: no affine line `{a + t*v : t ∈ 𝔽₅}` (`v ≠ 0`) contains 4 distinct points of `S`.
    Since every 4-subset of a 5-point affine line in `AG(3, 5)` is of the form `{a, a+v, a+2v, a+3v}`
    for some `a` and `v ≠ 0` (start right after the omitted 5th point!), avoiding all 4-point affine progressions
    is IDENTICAL to having at most 3 points on every affine line! -/
def AG35IsCap3 (S : Fin 125 → Bool) : Prop :=
  ∀ a v : Fin 125, v.val ≠ 0 →
    ¬ (S a = true ∧ S (agStep a v 1) = true ∧ S (agStep a v 2) = true ∧ S (agStep a v 3) = true)

/-- Explicit odd-modulus bijection `φ : H₅ → AG(3, 5)` given by `(z, x, y) ↦ (z + 2xy mod 5, x, y)`. -/
def phi (p : Fin 125) : Fin 125 :=
  mkPt (zOf p + 2 * xOf p * yOf p) (xOf p) (yOf p)

/-- Explicit inverse `φ⁻¹ : AG(3, 5) → H₅` given by `(z', x, y) ↦ (z' + 3xy mod 5, x, y)`. -/
def phiInv (p : Fin 125) : Fin 125 :=
  mkPt (zOf p + 3 * xOf p * yOf p) (xOf p) (yOf p)

theorem phiInv_phi_all : (List.finRange 125).all (fun p => phiInv (phi p) == p) = true := by decide
theorem phi_phiInv_all : (List.finRange 125).all (fun p => phi (phiInv p) == p) = true := by decide

theorem phiInv_phi (p : Fin 125) : phiInv (phi p) = p :=
  beq_iff_eq.mp ((List.all_eq_true.mp phiInv_phi_all) p (List.mem_finRange p))

theorem phi_phiInv (p : Fin 125) : phi (phiInv p) = p :=
  beq_iff_eq.mp ((List.all_eq_true.mp phi_phiInv_all) p (List.mem_finRange p))

/-- Step direction map `ψ(a, g) ∈ AG(3, 5)` for the affine image of `a, a*g, a*g², a*g³`:
    `w' = w + 3*x*v + 2*y*u + 2*u*v (mod 5)` where `a=(z,x,y)`, `g=(w,u,v)`. -/
def stepFwd (a g : Fin 125) : Fin 125 :=
  mkPt (zOf g + 3 * xOf a * yOf g + 2 * yOf a * xOf g + 2 * xOf g * yOf g) (xOf g) (yOf g)

/-- Inverse step direction map `ψ⁻¹(a', v) ∈ H₅` for pulling back an affine 4-AP to a right `H₅` 4-AP. -/
def stepBwd (a' v : Fin 125) : Fin 125 :=
  mkPt (zOf v + 2 * xOf a' * yOf v + 3 * yOf a' * xOf v + 3 * xOf v * yOf v) (xOf v) (yOf v)

private theorem mkPt_coords (z x y : Nat) :
    zOf (mkPt z x y) = z % 5 ∧ xOf (mkPt z x y) = x % 5 ∧ yOf (mkPt z x y) = y % 5 := by
  unfold zOf xOf yOf mkPt
  dsimp only
  have hz := Nat.mod_lt z (by decide : 0 < 5)
  have hx := Nat.mod_lt x (by decide : 0 < 5)
  have hy := Nat.mod_lt y (by decide : 0 < 5)
  omega

private theorem mkPt_eq_of_mod {z1 x1 y1 z2 x2 y2 : Nat}
    (hz : z1 % 5 = z2 % 5) (hx : x1 % 5 = x2 % 5) (hy : y1 % 5 = y2 % 5) :
    mkPt z1 x1 y1 = mkPt z2 x2 y2 := by
  apply Fin.ext; unfold mkPt; simp only [hz, hx, hy]

private theorem mod5_mul_mod_left (a b : Nat) : ((a % 5) * b) % 5 = (a * b) % 5 := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem mod5_mul_mod_right (a b : Nat) : (a * (b % 5)) % 5 = (a * b) % 5 := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem mod5_add_mod_left (a b : Nat) : ((a % 5) + b) % 5 = (a + b) % 5 := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem mod5_add_mod_right (a b : Nat) : (a + (b % 5)) % 5 = (a + b) % 5 := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem mod5_add3_mod (a b c : Nat) : (a % 5 + b + c % 5) % 5 = (a + b + c) % 5 := by
  rw [mod5_add_mod_right, Nat.add_assoc, mod5_add_mod_left, ← Nat.add_assoc]

private theorem mod5_congr_add {a b c d : Nat} (h1 : a % 5 = c % 5) (h2 : b % 5 = d % 5) :
    (a + b) % 5 = (c + d) % 5 := by
  rw [Nat.add_mod, h1, h2, ← Nat.add_mod]

/-- Compact `5^4 = 625` check of the quadratic Heisenberg-to-affine `z`-shift identities for `t = 1, 2, 3`. -/
private theorem fwd_z_ident_bool :
    (List.range 5).all (fun x =>
      (List.range 5).all (fun y =>
        (List.range 5).all (fun u =>
          (List.range 5).all (fun v =>
            let s := 3 * x * v + 2 * y * u + 2 * u * v
            let x1 := (x + u) % 5; let y1 := (y + v) % 5
            let x2 := (x + 2 * u) % 5; let y2 := (y + 2 * v) % 5
            let x3 := (x + 3 * u) % 5; let y3 := (y + 3 * v) % 5
            ((x * v + 2 * x1 * y1) % 5 == (2 * x * y + s) % 5) &&
            ((2 * x * v + u * v + 2 * x2 * y2) % 5 == (2 * x * y + 2 * s) % 5) &&
            ((3 * x * v + 3 * u * v + 2 * x3 * y3) % 5 == (2 * x * y + 3 * s) % 5))))) = true := by decide

private theorem bwd_z_ident_bool :
    (List.range 5).all (fun x =>
      (List.range 5).all (fun y =>
        (List.range 5).all (fun u =>
          (List.range 5).all (fun v =>
            let s := 2 * x * v + 3 * y * u + 3 * u * v
            let x1 := (x + u) % 5; let y1 := (y + v) % 5
            let x2 := (x + 2 * u) % 5; let y2 := (y + 2 * v) % 5
            let x3 := (x + 3 * u) % 5; let y3 := (y + 3 * v) % 5
            ((3 * x1 * y1) % 5 == (3 * x * y + s + x * v) % 5) &&
            ((3 * x2 * y2) % 5 == (3 * x * y + 2 * s + 2 * x * v + u * v) % 5) &&
            ((3 * x3 * y3) % 5 == (3 * x * y + 3 * s + 3 * x * v + 3 * u * v) % 5))))) = true := by decide

private theorem fwd_step_laws (a g : Fin 125) (hg : g.val ≠ 0) :
    (stepFwd a g).val ≠ 0 ∧
    phi (h5Mul a g) = agStep (phi a) (stepFwd a g) 1 ∧
    phi (h5Mul (h5Mul a g) g) = agStep (phi a) (stepFwd a g) 2 ∧
    phi (h5Mul (h5Mul (h5Mul a g) g) g) = agStep (phi a) (stepFwd a g) 3 := by
  have hx : xOf a < 5 := Nat.mod_lt _ (by decide)
  have hy : yOf a < 5 := Nat.mod_lt _ (by decide)
  have hu : xOf g < 5 := Nat.mod_lt _ (by decide)
  have hv : yOf g < 5 := Nat.mod_lt _ (by decide)
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp fwd_z_ident_bool
    (xOf a) (List.mem_range.mpr hx)) (yOf a) (List.mem_range.mpr hy))
    (xOf g) (List.mem_range.mpr hu)) (yOf g) (List.mem_range.mpr hv)
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨h1, h2⟩, h3⟩
  have hvnz : (stepFwd a g).val ≠ 0 := by
    intro h0
    unfold stepFwd mkPt at h0
    dsimp only at h0
    have hxm : xOf g % 5 = 0 := by omega
    have hym : yOf g % 5 = 0 := by omega
    have hx0 : xOf g = 0 := by omega
    have hy0 : yOf g = 0 := by omega
    rw [hx0, hy0] at h0
    simp only [Nat.mul_zero, Nat.add_zero] at h0
    have hzm : zOf g % 5 = 0 := by omega
    have hzlt : zOf g < 5 := by unfold zOf; omega
    have hz0 : zOf g = 0 := by omega
    unfold zOf at hz0; unfold xOf at hx0; unfold yOf at hy0
    omega
  have hxa : xOf a % 5 = xOf a := Nat.mod_eq_of_lt hx
  have hya : yOf a % 5 = yOf a := Nat.mod_eq_of_lt hy
  have hxg : xOf g % 5 = xOf g := Nat.mod_eq_of_lt hu
  have hyg : yOf g % 5 = yOf g := Nat.mod_eq_of_lt hv
  refine ⟨hvnz, ?_, ?_, ?_⟩
  · unfold phi h5Mul agStep stepFwd
    simp only [mkPt_coords, Nat.one_mul, hxa, hya, hxg, hyg]
    apply mkPt_eq_of_mod
    · rw [mod5_add_mod_left, mod5_add_mod_left, mod5_add_mod_right]
      have eL : zOf a + zOf g + xOf a * yOf g + 2 * ((xOf a + xOf g) % 5) * ((yOf a + yOf g) % 5) =
          (zOf a + zOf g) + (xOf a * yOf g + 2 * ((xOf a + xOf g) % 5) * ((yOf a + yOf g) % 5)) := by omega
      have eR : zOf a + 2 * xOf a * yOf a + (zOf g + 3 * xOf a * yOf g + 2 * yOf a * xOf g + 2 * xOf g * yOf g) =
          (zOf a + zOf g) + (2 * xOf a * yOf a + (3 * xOf a * yOf g + 2 * yOf a * xOf g + 2 * xOf g * yOf g)) := by omega
      rw [eL, eR]; exact mod5_congr_add rfl h1
    · rw [Nat.mod_mod]
    · rw [Nat.mod_mod]
  · unfold phi h5Mul agStep stepFwd
    simp only [mkPt_coords, hxa, hya, hxg, hyg]
    apply mkPt_eq_of_mod
    · have hx2 : ((xOf a + xOf g) % 5 + xOf g) % 5 = (xOf a + 2 * xOf g) % 5 := by
        rw [mod5_add_mod_left]; congr 1; omega
      have hy2 : ((yOf a + yOf g) % 5 + yOf g) % 5 = (yOf a + 2 * yOf g) % 5 := by
        rw [mod5_add_mod_left]; congr 1; omega
      rw [hx2, hy2, mod5_add_mod_left, mod5_add_mod_left,
        Nat.add_mod (zOf a + 2 * xOf a * yOf a), mod5_mul_mod_right, ← Nat.add_mod]
      have hm1 : ((zOf a + zOf g + xOf a * yOf g) % 5 + zOf g + (xOf a + xOf g) % 5 * yOf g) % 5 =
          (zOf a + zOf g + xOf a * yOf g + zOf g + (xOf a + xOf g) * yOf g) % 5 := by
        rw [← mod5_add_mod_right ((zOf a + zOf g + xOf a * yOf g) % 5 + zOf g),
          mod5_mul_mod_left, mod5_add3_mod]
      have hL : (((zOf a + zOf g + xOf a * yOf g) % 5 + zOf g + (xOf a + xOf g) % 5 * yOf g) +
          2 * ((xOf a + 2 * xOf g) % 5) * ((yOf a + 2 * yOf g) % 5)) % 5 =
          ((zOf a + 2 * zOf g) + (2 * xOf a * yOf g + xOf g * yOf g +
            2 * ((xOf a + 2 * xOf g) % 5) * ((yOf a + 2 * yOf g) % 5))) % 5 := by
        rw [Nat.add_mod, hm1, ← Nat.add_mod]
        congr 1; have := Nat.add_mul (xOf a) (xOf g) (yOf g); simp only [Nat.mul_assoc]; omega
      have hR : (zOf a + 2 * xOf a * yOf a + 2 * (zOf g + 3 * xOf a * yOf g + 2 * yOf a * xOf g + 2 * xOf g * yOf g)) % 5 =
          ((zOf a + 2 * zOf g) + (2 * xOf a * yOf a +
            2 * (3 * xOf a * yOf g + 2 * yOf a * xOf g + 2 * xOf g * yOf g))) % 5 := by congr 1; omega
      rw [hL, hR]; exact mod5_congr_add rfl h2
    · rw [Nat.mod_mod, mod5_add_mod_left]; congr 1; omega
    · rw [Nat.mod_mod, mod5_add_mod_left]; congr 1; omega
  · unfold phi h5Mul agStep stepFwd
    simp only [mkPt_coords, hxa, hya, hxg, hyg]
    apply mkPt_eq_of_mod
    · have hx2 : ((xOf a + xOf g) % 5 + xOf g) % 5 = (xOf a + 2 * xOf g) % 5 := by
        rw [mod5_add_mod_left]; congr 1; omega
      have hy2 : ((yOf a + yOf g) % 5 + yOf g) % 5 = (yOf a + 2 * yOf g) % 5 := by
        rw [mod5_add_mod_left]; congr 1; omega
      have hx3 : (((xOf a + xOf g) % 5 + xOf g) % 5 + xOf g) % 5 = (xOf a + 3 * xOf g) % 5 := by
        rw [hx2, mod5_add_mod_left]; congr 1; omega
      have hy3 : (((yOf a + yOf g) % 5 + yOf g) % 5 + yOf g) % 5 = (yOf a + 3 * yOf g) % 5 := by
        rw [hy2, mod5_add_mod_left]; congr 1; omega
      rw [hx3, hy3, hx2, mod5_add_mod_left, mod5_add_mod_left,
        Nat.add_mod (zOf a + 2 * xOf a * yOf a), mod5_mul_mod_right, ← Nat.add_mod]
      have hm1 : ((zOf a + zOf g + xOf a * yOf g) % 5 + zOf g + (xOf a + xOf g) % 5 * yOf g) % 5 =
          (zOf a + 2 * zOf g + 2 * xOf a * yOf g + xOf g * yOf g) % 5 := by
        rw [← mod5_add_mod_right ((zOf a + zOf g + xOf a * yOf g) % 5 + zOf g),
          mod5_mul_mod_left, mod5_add3_mod]
        congr 1; have := Nat.add_mul (xOf a) (xOf g) (yOf g); simp only [Nat.mul_assoc]; omega
      have hm2 : (((zOf a + zOf g + xOf a * yOf g) % 5 + zOf g + (xOf a + xOf g) % 5 * yOf g) % 5 +
          zOf g + (xOf a + 2 * xOf g) % 5 * yOf g) % 5 =
          (zOf a + 3 * zOf g + 3 * xOf a * yOf g + 3 * xOf g * yOf g) % 5 := by
        rw [hm1, ← mod5_add_mod_right ((zOf a + 2 * zOf g + 2 * xOf a * yOf g + xOf g * yOf g) % 5 + zOf g),
          mod5_mul_mod_left, mod5_add3_mod]
        congr 1
        have : (xOf a + 2 * xOf g) * yOf g = xOf a * yOf g + 2 * (xOf g * yOf g) := by
          rw [Nat.add_mul, Nat.mul_assoc]
        simp only [Nat.mul_assoc] at this ⊢; omega
      have hL : ((((zOf a + zOf g + xOf a * yOf g) % 5 + zOf g + (xOf a + xOf g) % 5 * yOf g) % 5 +
          zOf g + (xOf a + 2 * xOf g) % 5 * yOf g) +
          2 * ((xOf a + 3 * xOf g) % 5) * ((yOf a + 3 * yOf g) % 5)) % 5 =
          ((zOf a + 3 * zOf g) + (3 * xOf a * yOf g + 3 * xOf g * yOf g +
            2 * ((xOf a + 3 * xOf g) % 5) * ((yOf a + 3 * yOf g) % 5))) % 5 := by
        rw [Nat.add_mod, hm2, ← Nat.add_mod]; congr 1; omega
      have hR : (zOf a + 2 * xOf a * yOf a + 3 * (zOf g + 3 * xOf a * yOf g + 2 * yOf a * xOf g + 2 * xOf g * yOf g)) % 5 =
          ((zOf a + 3 * zOf g) + (2 * xOf a * yOf a +
            3 * (3 * xOf a * yOf g + 2 * yOf a * xOf g + 2 * xOf g * yOf g))) % 5 := by congr 1; omega
      rw [hL, hR]; exact mod5_congr_add rfl h3
    · rw [Nat.mod_mod, mod5_add_mod_left, Nat.add_assoc, mod5_add_mod_left]; congr 1; omega
    · rw [Nat.mod_mod, mod5_add_mod_left, Nat.add_assoc, mod5_add_mod_left]; congr 1; omega

private theorem stepFwd_stepBwd (a' v : Fin 125) :
    stepFwd (phiInv a') (stepBwd a' v) = v := by
  have hx : xOf a' < 5 := Nat.mod_lt _ (by decide)
  have hy : yOf a' < 5 := Nat.mod_lt _ (by decide)
  have hu : xOf v < 5 := Nat.mod_lt _ (by decide)
  have hv5 : yOf v < 5 := Nat.mod_lt _ (by decide)
  have hxa : xOf a' % 5 = xOf a' := Nat.mod_eq_of_lt hx
  have hya : yOf a' % 5 = yOf a' := Nat.mod_eq_of_lt hy
  have hxv : xOf v % 5 = xOf v := Nat.mod_eq_of_lt hu
  have hyv : yOf v % 5 = yOf v := Nat.mod_eq_of_lt hv5
  have hvz : zOf v < 5 := by unfold zOf; omega
  have hzv : zOf v % 5 = zOf v := Nat.mod_eq_of_lt hvz
  have hmk_v : mkPt (zOf v) (xOf v) (yOf v) = v := by
    apply Fin.ext; unfold mkPt zOf xOf yOf; dsimp only; omega
  rw [← hmk_v]
  unfold stepFwd stepBwd phiInv
  simp only [mkPt_coords, hxa, hya, hxv, hyv, hzv]
  apply mkPt_eq_of_mod
  · rw [Nat.add_assoc, Nat.add_assoc, mod5_add_mod_left]
    have e : zOf v + 2 * xOf a' * yOf v + 3 * yOf a' * xOf v + 3 * xOf v * yOf v +
        (3 * xOf a' * yOf v + (2 * yOf a' * xOf v + 2 * xOf v * yOf v)) =
        zOf v + 5 * (xOf a' * yOf v + yOf a' * xOf v + xOf v * yOf v) := by
      simp only [Nat.mul_assoc]; omega
    rw [e, Nat.add_mul_mod_self_left]
  · rfl
  · rfl

private theorem bwd_step_laws (a' v : Fin 125) (hv : v.val ≠ 0) :
    (stepBwd a' v).val ≠ 0 ∧
    phiInv (agStep a' v 1) = h5Mul (phiInv a') (stepBwd a' v) ∧
    phiInv (agStep a' v 2) = h5Mul (h5Mul (phiInv a') (stepBwd a' v)) (stepBwd a' v) ∧
    phiInv (agStep a' v 3) = h5Mul (h5Mul (h5Mul (phiInv a') (stepBwd a' v)) (stepBwd a' v)) (stepBwd a' v) := by
  have hx : xOf v < 5 := Nat.mod_lt _ (by decide)
  have hy : yOf v < 5 := Nat.mod_lt _ (by decide)
  have hgnz : (stepBwd a' v).val ≠ 0 := by
    intro h0
    unfold stepBwd mkPt at h0; dsimp only at h0
    have hx0 : xOf v = 0 := by omega
    have hy0 : yOf v = 0 := by omega
    rw [hx0, hy0] at h0; simp only [Nat.mul_zero, Nat.add_zero] at h0
    have hzlt : zOf v < 5 := by unfold zOf; omega
    have hz0 : zOf v = 0 := by omega
    unfold zOf at hz0; unfold xOf at hx0; unfold yOf at hy0; omega
  obtain ⟨_, h1, h2, h3⟩ := fwd_step_laws (phiInv a') (stepBwd a' v) hgnz
  rw [phi_phiInv, stepFwd_stepBwd] at h1 h2 h3
  exact ⟨hgnz,
    by rw [← h1, phiInv_phi],
    by rw [← h2, phiInv_phi],
    by rw [← h3, phiInv_phi]⟩

/-- **EXACT EQUIVALENCE (`H₅` ↔ `AG(3, 5)`)**:
    A subset `S ⊆ H₅` is right 4-AP-free if and only if its coordinate image `S ∘ φ⁻¹` is a `(k; 3)`-cap in `AG(3, 5)`. -/
theorem h5_ap4Free_iff_ag35_isCap3 (S : Fin 125 → Bool) :
    H5AP4Free S ↔ AG35IsCap3 (fun p => S (phiInv p)) := by
  constructor
  · intro hS a' v hv ⟨h0, h1, h2, h3⟩
    obtain ⟨hgnz, hb, hc, hd⟩ := bwd_step_laws a' v hv
    apply hS (phiInv a') (stepBwd a' v) hgnz
    rw [← hd, ← hc, ← hb]
    exact ⟨h0, h1, h2, h3⟩
  · intro hA a g hg
    dsimp only
    intro ⟨h0, h1, h2, h3⟩
    obtain ⟨hvnz, hb, hc, hd⟩ := fwd_step_laws a g hg
    apply hA (phi a) (stepFwd a g) hvnz
    dsimp only
    rw [phiInv_phi, ← hd, ← hc, ← hb, phiInv_phi, phiInv_phi, phiInv_phi]
    exact ⟨h0, h1, h2, h3⟩

/-- Subset cardinality on `Fin 125`. -/
def card125 (S : Fin 125 → Bool) : Nat :=
  ((List.finRange 125).filter S).length

private theorem nodup_filter_aux {α : Type} (p : α → Bool) :
    ∀ l : List α, l.Nodup → (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    simp only [List.filter_cons]
    cases p x
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact nodup_filter_aux p xs h.2
    · simp only [↓reduceIte, List.nodup_cons]
      exact ⟨fun hm => h.1 (List.mem_filter.mp hm).1, nodup_filter_aux p xs h.2⟩

private theorem nodup_map_inj_aux {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ l : List α, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_inj_aux hinj xs h.2⟩
    obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm
    exact h.1 (hinj y x hyx ▸ hy)

/-- Bijection preserves cardinality: `|S ∘ φ⁻¹| = |S|`. -/
theorem card125_comp_phiInv (S : Fin 125 → Bool) :
    card125 (fun p => S (phiInv p)) = card125 S := by
  unfold card125
  have hinj : ∀ x y : Fin 125, phiInv x = phiInv y → x = y := fun x y h => by
    have := congrArg phi h; rw [phi_phiInv, phi_phiInv] at this; exact this
  let L1 := ((List.finRange 125).filter (fun p => S (phiInv p))).map phiInv
  let L2 := (List.finRange 125).filter S
  have hnod1 : L1.Nodup := nodup_map_inj_aux hinj _ (nodup_filter_aux _ _ (List.nodup_finRange 125))
  have hnod2 : L2.Nodup := nodup_filter_aux _ _ (List.nodup_finRange 125)
  have hsub1 : ∀ y ∈ L1, y ∈ L2 := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact List.mem_filter.mpr ⟨List.mem_finRange (phiInv x), (List.mem_filter.mp hx).2⟩
  have hsub2 : ∀ y ∈ L2, y ∈ L1 := by
    intro y hy
    refine List.mem_map.mpr ⟨phi y, ?_, phiInv_phi y⟩
    exact List.mem_filter.mpr ⟨List.mem_finRange (phi y), by rw [phiInv_phi]; exact (List.mem_filter.mp hy).2⟩
  have hlen := Nat.le_antisymm (hnod1.length_le_of_subset hsub1) (hnod2.length_le_of_subset hsub2)
  simpa [L1, L2, List.length_map] using hlen

/-! ## 2. Verified 42-Element Witnesses in Both `AG(3, 5)` and `H₅` -/

/-- Explicit 42-point `(42; 3)`-cap in `AG(3, 5)` discovered by `h5_pencil_solver_v2`. -/
def witness42Pts : List Nat :=
  [0, 1, 2, 10, 11, 15, 17, 18, 21, 22, 23, 25, 26, 27, 30, 32, 36, 39, 42, 44, 49,
   51, 52, 54, 65, 68, 71, 73, 74, 75, 88, 89, 94, 99, 107, 111, 112, 113, 119, 121, 122, 123]

/-- Bitmask of `witness42Pts` for O(1) kernel membership (`Nat.testBit`). -/
def witness42Mask : Nat := 0xe83880843000e92005a14914ee68c07

def witness42AG35 (p : Fin 125) : Bool := witness42Mask.testBit p.val
def witness42H5 (p : Fin 125) : Bool := witness42AG35 (phi p)

theorem witness42AG35_card : card125 witness42AG35 = 42 := by decide

/-- Fast `42 × 42 = 1,764`-check verification that `witness42AG35` has no affine 4-AP! -/
def agSub (b a : Nat) : Fin 125 :=
  mkPt (b / 25 + 5 - a / 25) ((b / 5) % 5 + 5 - (a / 5) % 5) (b % 5 + 5 - a % 5)

theorem witness42Mask_iff_mem_bool :
    (List.finRange 125).all (fun p => witness42Mask.testBit p.val == witness42Pts.elem p.val) = true := by decide

theorem witness42AG35_isCap3_fast :
    witness42Pts.all (fun a =>
      witness42Pts.all (fun b =>
        if hlt : a < 125 ∧ b < 125 then
          let af : Fin 125 := ⟨a, hlt.1⟩
          let v := agSub b a
          a == b || !(witness42AG35 (agStep af v 2) && witness42AG35 (agStep af v 3))
        else false)) = true := by decide

theorem witness42AG35_isCap3 : AG35IsCap3 witness42AG35 := by
  intro a v hv ⟨h0, h1, h2, h3⟩
  have hm_iff : ∀ p : Fin 125, witness42AG35 p = true → p.val ∈ witness42Pts := by
    intro p hp
    have heq := beq_iff_eq.mp ((List.all_eq_true.mp witness42Mask_iff_mem_bool) p (List.mem_finRange p))
    unfold witness42AG35 at hp
    rw [heq] at hp
    exact List.mem_of_elem_eq_true hp
  have hma : a.val ∈ witness42Pts := hm_iff a h0
  have hmb : (agStep a v 1).val ∈ witness42Pts := hm_iff (agStep a v 1) h1
  have hchk := (List.all_eq_true.mp ((List.all_eq_true.mp witness42AG35_isCap3_fast) a.val hma)) (agStep a v 1).val hmb
  have hlt2 : a.val < 125 ∧ (agStep a v 1).val < 125 := ⟨a.isLt, (agStep a v 1).isLt⟩
  split at hchk
  · have hveq : agSub (agStep a v 1).val a.val = v := by
      have hc := mkPt_coords (zOf a + 1 * zOf v) (xOf a + 1 * xOf v) (yOf a + 1 * yOf v)
      have hcz : (agStep a v 1).val / 25 = (zOf a + zOf v) % 5 := by simpa [agStep, zOf] using hc.1
      have hcx : ((agStep a v 1).val / 5) % 5 = (xOf a + xOf v) % 5 := by simpa [agStep, xOf] using hc.2.1
      have hcy : (agStep a v 1).val % 5 = (yOf a + yOf v) % 5 := by simpa [agStep, yOf] using hc.2.2
      have hmk_v : mkPt (zOf v) (xOf v) (yOf v) = v := by
        apply Fin.ext; unfold mkPt zOf xOf yOf; dsimp only; omega
      refine Eq.trans ?_ hmk_v
      unfold agSub
      rw [hcz, hcx, hcy]
      have ha_z : zOf a < 5 := by unfold zOf; omega
      have ha_x : xOf a < 5 := Nat.mod_lt _ (by decide)
      have ha_y : yOf a < 5 := Nat.mod_lt _ (by decide)
      have hv_z : zOf v < 5 := by unfold zOf; omega
      have hv_x : xOf v < 5 := Nat.mod_lt _ (by decide)
      have hv_y : yOf v < 5 := Nat.mod_lt _ (by decide)
      have hsub5 : ∀ x y : Nat, x < 5 → y < 5 → ((x + y) % 5 + 5 - x) % 5 = y % 5 := by
        intro x y hx hy; omega
      exact mkPt_eq_of_mod (hsub5 (zOf a) (zOf v) ha_z hv_z)
        (hsub5 (xOf a) (xOf v) ha_x hv_x) (hsub5 (yOf a) (yOf v) ha_y hv_y)
    have hne : a.val ≠ (agStep a v 1).val := by
      intro heq
      apply hv
      have h0' : agSub (agStep a v 1).val a.val = agSub a.val a.val := by rw [heq]
      rw [hveq] at h0'
      have hsub0 : (agSub a.val a.val).val = 0 := by
        unfold agSub mkPt; dsimp only; omega
      rw [← hsub0, h0']
    have hor := Bool.or_eq_true_iff.mp hchk
    rcases hor with heq | hbad
    · exact hne (beq_iff_eq.mp heq)
    · rw [hveq] at hbad
      simp [h2, h3] at hbad
  · contradiction

/-- **UNCONDITIONAL LOWER BOUND (`α₄(H₅) ≥ 42`)**:
    `witness42H5` is a kernel-verified 42-element right 4-AP-free subset of `H₅`. -/
theorem witness42H5_valid : H5AP4Free witness42H5 ∧ card125 witness42H5 = 42 := by
  have heq : (fun p => witness42H5 (phiInv p)) = witness42AG35 := by
    funext p; unfold witness42H5; rw [phi_phiInv]
  refine ⟨(h5_ap4Free_iff_ag35_isCap3 witness42H5).mpr (heq ▸ witness42AG35_isCap3), ?_⟩
  rw [← card125_comp_phiInv witness42H5, heq]
  exact witness42AG35_card

/-! ## 3. Unconditional 155-Plane Elementary Double-Counting Theorem (Zero Edel–Landjev Thm 8) -/

/-- The 31 canonical projective normal vectors `(a, b, c) ∈ PG(2, 5)` defining the 31 parallel classes
    of affine planes `a*z + b*x + c*y ≡ d (mod 5)` in `AG(3, 5)`. -/
def planeNormals : List (Nat × Nat × Nat) :=
  [(1, 0, 0)] ++
  ((List.range 5).map (fun c => (0, 1, c))) ++
  [(0, 0, 1)] ++
  ((List.range 5).flatMap (fun b => (List.range 5).map (fun c => (1, b, c)))).filter
    (fun ⟨_, b, c⟩ => !(b == 0 && c == 0))

/-- Dot product `(n.1*z + n.2.1*x + n.2.2*y) % 5` determining which parallel plane `d ∈ {0..4}` holds `p`. -/
def planeDot (n : Nat × Nat × Nat) (p : Fin 125) : Nat :=
  (n.1 * zOf p + n.2.1 * xOf p + n.2.2 * yOf p) % 5

/-- Points of the affine plane `a*z + b*x + c*y ≡ d (mod 5)`. -/
def planePts (n : Nat × Nat × Nat) (d : Nat) : List (Fin 125) :=
  (List.finRange 125).filter (fun p => planeDot n p == d)

/-- All 5 parallel planes for normal `n`. -/
def parallelClass (n : Nat × Nat × Nat) : List (List (Fin 125)) :=
  (List.range 5).map (planePts n)

/-- All 155 affine planes of `AG(3, 5)`. -/
def allPlanes : List (List (Fin 125)) :=
  planeNormals.flatMap parallelClass

/-- Incidence count `|C ∩ P|` of subset `C` on plane `P`. -/
def planeCount (C : Fin 125 → Bool) (P : List (Fin 125)) : Int :=
  ((P.filter C).length : Int)

theorem planeNormals_len : planeNormals.length = 31 := by decide

theorem allPlanes_len : allPlanes.length = 155 := by
  have haux : ∀ ns : List (Nat × Nat × Nat), (ns.flatMap parallelClass).length = ns.length * 5 := by
    intro ns
    induction ns with
    | nil => rfl
    | cons n rest ih =>
      simp only [List.flatMap_cons, List.length_append, ih, List.length_cons]
      have h5 : (parallelClass n).length = 5 := by
        unfold parallelClass; simp
      omega
  unfold allPlanes
  rw [haux, planeNormals_len]

/-- Helper: every plane is `Nodup` (it is a filter of `List.finRange 125`). -/
theorem planePts_nodup (n : Nat × Nat × Nat) (d : Nat) : (planePts n d).Nodup :=
  nodup_filter_aux _ _ (List.nodup_finRange 125)

/-- Fast O(125 * 31) check: every nonzero vector `v : Fin 125` (`v ≠ 0`) is orthogonal to exactly 6 of the 31 normals! -/
theorem nonzero_ortho_6_normals_bool :
    (List.finRange 125).all (fun v =>
      v.val == 0 || (planeNormals.filter (fun n => planeDot n v == 0)).length == 6) = true := by decide

private theorem planeDot_eq_iff_sub_zero (n : Nat × Nat × Nat) (p q : Fin 125) :
    (planeDot n p == planeDot n q) =
      (planeDot n (mkPt (zOf p + 5 - zOf q) (xOf p + 5 - xOf q) (yOf p + 5 - yOf q)) == 0) := by
  unfold planeDot mkPt zOf xOf yOf
  have hz1 : p.val / 25 < 5 := by omega
  have hz2 : q.val / 25 < 5 := by omega
  have hx1 : (p.val / 5) % 5 < 5 := Nat.mod_lt _ (by decide)
  have hx2 : (q.val / 5) % 5 < 5 := Nat.mod_lt _ (by decide)
  have hy1 : p.val % 5 < 5 := Nat.mod_lt _ (by decide)
  have hy2 : q.val % 5 < 5 := Nat.mod_lt _ (by decide)
  have hmk : ∀ a b c : Nat, a < 5 → b < 5 → c < 5 →
      (25 * a + 5 * b + c) / 25 = a ∧ ((25 * a + 5 * b + c) / 5) % 5 = b ∧ (25 * a + 5 * b + c) % 5 = c := by
    intro a b c ha hb hc; omega
  have hm := hmk ((p.val / 25 + 5 - q.val / 25) % 5) (((p.val / 5) % 5 + 5 - (q.val / 5) % 5) % 5)
    ((p.val % 5 + 5 - q.val % 5) % 5) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  simp only [hm.1, hm.2.1, hm.2.2]
  -- Direct modular equivalence via Nat.add_mod / Nat.mul_mod!
  have hdiff : ∀ (n1 n2 n3 z1 z2 x1 x2 y1 y2 : Nat),
      z1 < 5 → z2 < 5 → x1 < 5 → x2 < 5 → y1 < 5 → y2 < 5 →
      ((n1 * z1 + n2 * x1 + n3 * y1) % 5 == (n1 * z2 + n2 * x2 + n3 * y2) % 5) =
      ((n1 * ((z1 + 5 - z2) % 5) + n2 * ((x1 + 5 - x2) % 5) + n3 * ((y1 + 5 - y2) % 5)) % 5 == 0) := by
    intro n1 n2 n3 z1 z2 x1 x2 y1 y2 hz1 hz2 hx1 hx2 hy1 hy2
    have h1 : (n1 * ((z1 + 5 - z2) % 5) + n2 * ((x1 + 5 - x2) % 5) + n3 * ((y1 + 5 - y2) % 5)) % 5 =
        (n1 * (z1 + 5 - z2) + n2 * (x1 + 5 - x2) + n3 * (y1 + 5 - y2)) % 5 := by
      have hm1 : (n1 * ((z1 + 5 - z2) % 5)) % 5 = (n1 * (z1 + 5 - z2)) % 5 := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have hm2 : (n2 * ((x1 + 5 - x2) % 5)) % 5 = (n2 * (x1 + 5 - x2)) % 5 := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have hm3 : (n3 * ((y1 + 5 - y2) % 5)) % 5 = (n3 * (y1 + 5 - y2)) % 5 := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      omega
    rw [h1]
    have hsum : (n1 * (z1 + 5 - z2) + n2 * (x1 + 5 - x2) + n3 * (y1 + 5 - y2)) +
        (n1 * z2 + n2 * x2 + n3 * y2) =
        (n1 * z1 + n2 * x1 + n3 * y1) + 5 * (n1 + n2 + n3) := by
      have ez : n1 * (z1 + 5 - z2) + n1 * z2 = n1 * z1 + 5 * n1 := by
        rw [← Nat.mul_add]; have : z1 + 5 - z2 + z2 = z1 + 5 := by omega
        rw [this, Nat.mul_add, Nat.mul_comm n1 5]
      have ex : n2 * (x1 + 5 - x2) + n2 * x2 = n2 * x1 + 5 * n2 := by
        rw [← Nat.mul_add]; have : x1 + 5 - x2 + x2 = x1 + 5 := by omega
        rw [this, Nat.mul_add, Nat.mul_comm n2 5]
      have ey : n3 * (y1 + 5 - y2) + n3 * y2 = n3 * y1 + 5 * n3 := by
        rw [← Nat.mul_add]; have : y1 + 5 - y2 + y2 = y1 + 5 := by omega
        rw [this, Nat.mul_add, Nat.mul_comm n3 5]
      rw [Nat.mul_add, Nat.mul_add]; omega
    cases hL : ((n1 * z1 + n2 * x1 + n3 * y1) % 5 == (n1 * z2 + n2 * x2 + n3 * y2) % 5) <;>
    cases hR : ((n1 * (z1 + 5 - z2) + n2 * (x1 + 5 - x2) + n3 * (y1 + 5 - y2)) % 5 == 0)
    · rfl
    · simp only [beq_iff_eq] at hR; simp only [beq_eq_false_iff_ne] at hL; exfalso; omega
    · simp only [beq_iff_eq] at hL; simp only [beq_eq_false_iff_ne] at hR; exfalso; omega
    · rfl
  exact hdiff n.1 n.2.1 n.2.2 _ _ _ _ _ _ hz1 hz2 hx1 hx2 hy1 hy2

private theorem elem_planePts (n : Nat × Nat × Nat) (d : Nat) (p : Fin 125) :
    (planePts n d).elem p = (planeDot n p == d) := by
  cases h : (planeDot n p == d)
  · cases he : (planePts n d).elem p
    · rfl
    · have hm := (List.mem_filter.mp (List.mem_of_elem_eq_true he)).2
      rw [h] at hm; cases hm
  · exact List.elem_eq_true_of_mem (List.mem_filter.mpr ⟨List.mem_finRange p, h⟩)

private theorem count_planes_point (p : Fin 125) :
    (allPlanes.filter (fun P => P.elem p)).length = 31 := by
  have hlen : ∀ (ns : List (Nat × Nat × Nat)),
      ((ns.flatMap parallelClass).filter (fun P => P.elem p)).length = ns.length := by
    intro ns
    induction ns with
    | nil => rfl
    | cons n rest ih =>
      simp only [List.flatMap_cons, List.filter_append, List.length_append, ih, List.length_cons]
      have h1 : ((parallelClass n).filter (fun P => P.elem p)).length = 1 := by
        unfold parallelClass
        simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
          List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, elem_planePts]
        have hlt : planeDot n p < 5 := Nat.mod_lt _ (by decide)
        generalize planeDot n p = r at hlt ⊢
        have hc : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
        rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp
      omega
  unfold allPlanes
  rw [hlen, planeNormals_len]

private theorem count_planes_pair (p q : Fin 125) (hne : p ≠ q) :
    (allPlanes.filter (fun P => P.elem p && P.elem q)).length = 6 := by
  have hlen : ∀ (ns : List (Nat × Nat × Nat)),
      ((ns.flatMap parallelClass).filter (fun P => P.elem p && P.elem q)).length =
      (ns.filter (fun n => planeDot n p == planeDot n q)).length := by
    intro ns
    induction ns with
    | nil => rfl
    | cons n rest ih =>
      simp only [List.flatMap_cons, List.filter_append, List.length_append, ih, List.filter_cons]
      have h1 : ((parallelClass n).filter (fun P => P.elem p && P.elem q)).length =
          if planeDot n p == planeDot n q then 1 else 0 := by
        unfold parallelClass
        simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
          List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, elem_planePts]
        have hp : planeDot n p < 5 := Nat.mod_lt _ (by decide)
        have hq : planeDot n q < 5 := Nat.mod_lt _ (by decide)
        generalize planeDot n p = rp at hp ⊢
        generalize planeDot n q = rq at hq ⊢
        have cp : rp = 0 ∨ rp = 1 ∨ rp = 2 ∨ rp = 3 ∨ rp = 4 := by omega
        have cq : rq = 0 ∨ rq = 1 ∨ rq = 2 ∨ rq = 3 ∨ rq = 4 := by omega
        rcases cp with rfl | rfl | rfl | rfl | rfl <;>
        rcases cq with rfl | rfl | rfl | rfl | rfl <;> simp
      rw [h1]
      cases planeDot n p == planeDot n q <;> simp <;> omega
  unfold allPlanes
  rw [hlen]
  let v := mkPt (zOf p + 5 - zOf q) (xOf p + 5 - xOf q) (yOf p + 5 - yOf q)
  have hvnz : v.val ≠ 0 := by
    intro hv0
    apply hne
    apply Fin.ext
    dsimp only [v, mkPt, zOf, xOf, yOf] at hv0
    omega
  have hfl : planeNormals.filter (fun n => planeDot n p == planeDot n q) =
      planeNormals.filter (fun n => planeDot n v == 0) := by
    congr 1; funext n; exact planeDot_eq_iff_sub_zero n p q
  rw [hfl]
  have h6 := (List.all_eq_true.mp nonzero_ortho_6_normals_bool) v (List.mem_finRange v)
  simp only [Bool.or_eq_true, beq_iff_eq] at h6
  rcases h6 with hv0 | hlen6
  · exact False.elim (hvnz hv0)
  · exact hlen6

/-- Helper: every parallel class partitions `Fin 125` (each point has a unique residue `d ∈ {0..4}`). -/
def sumIntList : List Int → Int
  | [] => 0
  | x :: xs => x + sumIntList xs

theorem sumIntList_append (l1 l2 : List Int) :
    sumIntList (l1 ++ l2) = sumIntList l1 + sumIntList l2 := by
  induction l1 with
  | nil => simp [sumIntList]
  | cons x xs ih => simp only [List.cons_append, sumIntList, ih]; omega

theorem sumIntList_map_add {α : Type} (l : List α) (f g : α → Int) :
    sumIntList (l.map (fun x => f x + g x)) = sumIntList (l.map f) + sumIntList (l.map g) := by
  induction l with
  | nil => simp [sumIntList]
  | cons x xs ih => simp only [List.map_cons, sumIntList, ih]; omega

theorem sumIntList_map_sub {α : Type} (l : List α) (f g : α → Int) :
    sumIntList (l.map (fun x => f x - g x)) = sumIntList (l.map f) - sumIntList (l.map g) := by
  induction l with
  | nil => simp [sumIntList]
  | cons x xs ih => simp only [List.map_cons, sumIntList, ih]; omega

theorem sumIntList_map_const {α : Type} (l : List α) (c : Int) :
    sumIntList (l.map (fun _ => c)) = (l.length : Int) * c := by
  induction l with
  | nil => simp [sumIntList]
  | cons _ xs ih =>
    simp only [List.map_cons, List.length_cons, sumIntList, ih]
    rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

theorem sumIntList_map_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    sumIntList (l.map (fun x => c * f x)) = c * sumIntList (l.map f) := by
  induction l with
  | nil => simp [sumIntList]
  | cons x xs ih =>
    simp only [List.map_cons, sumIntList, ih, Int.mul_add]

theorem sumIntList_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → Int) :
    sumIntList ((l.flatMap g).map f) = sumIntList (l.map (fun a => sumIntList ((g a).map f))) := by
  induction l with
  | nil => simp [sumIntList]
  | cons a as ih =>
    simp only [List.flatMap_cons, List.map_append, List.map_cons, sumIntList_append, sumIntList, ih]

theorem sumIntList_le_of_pointwise {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ x ∈ l, f x ≤ g x) :
    sumIntList (l.map f) ≤ sumIntList (l.map g) := by
  induction l with
  | nil => simp [sumIntList]
  | cons x xs ih =>
    simp only [List.map_cons, sumIntList]
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

private theorem sumIntList_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → Int) :
    sumIntList (la.map (fun a => sumIntList (lb.map (fun b => f a b)))) =
    sumIntList (lb.map (fun b => sumIntList (la.map (fun a => f a b)))) := by
  induction la with
  | nil =>
    simp only [List.map_nil, sumIntList]
    have h0 : lb.map (fun _ => (0 : Int)) = lb.map (fun _ => (0 : Int)) := rfl
    rw [sumIntList_map_const]; simp
  | cons a as ih =>
    simp only [List.map_cons, sumIntList]
    rw [ih, ← sumIntList_map_add]

private theorem sum_ind_eq_filter_len {α : Type} (l : List α) (p : α → Bool) :
    sumIntList (l.map (fun x => if p x then (1 : Int) else 0)) = ((l.filter p).length : Int) := by
  induction l with
  | nil => simp [sumIntList]
  | cons x xs ih =>
    simp only [List.map_cons, List.filter_cons, sumIntList, ih]
    cases p x <;> simp <;> omega

private theorem filter_sub_count (C : Fin 125 → Bool) (P : List (Fin 125)) (hP : P.Nodup) :
    planeCount C P = sumIntList ((List.finRange 125).map (fun p => if P.elem p && C p then (1 : Int) else 0)) := by
  unfold planeCount
  rw [sum_ind_eq_filter_len]
  have h1 : (P.filter C).Nodup := nodup_filter_aux C P hP
  have h2 : ((List.finRange 125).filter (fun p => P.elem p && C p)).Nodup :=
    nodup_filter_aux _ _ (List.nodup_finRange 125)
  have hs1 : ∀ x ∈ P.filter C, x ∈ (List.finRange 125).filter (fun p => P.elem p && C p) := by
    intro x hx
    obtain ⟨hxp, hxc⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨List.mem_finRange x, by rw [List.elem_eq_true_of_mem hxp, hxc]; rfl⟩
  have hs2 : ∀ x ∈ (List.finRange 125).filter (fun p => P.elem p && C p), x ∈ P.filter C := by
    intro x hx
    obtain ⟨_, hcond⟩ := List.mem_filter.mp hx
    simp only [Bool.and_eq_true] at hcond
    exact List.mem_filter.mpr ⟨List.mem_of_elem_eq_true hcond.1, hcond.2⟩
  have hlen := Nat.le_antisymm (h1.length_le_of_subset hs1) (h2.length_le_of_subset hs2)
  exact congrArg (fun n : Nat => (n : Int)) hlen

private theorem allPlanes_nodup : ∀ P ∈ allPlanes, P.Nodup := by
  intro P hP
  unfold allPlanes at hP
  obtain ⟨n, _, hPn⟩ := List.mem_flatMap.mp hP
  unfold parallelClass at hPn
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hPn
  exact planePts_nodup n d

/-- First incidence identity: `∑_{P ∈ allPlanes} |C ∩ P| = 31 * |C|`. -/
theorem sum_planeCount (C : Fin 125 → Bool) :
    sumIntList (allPlanes.map (planeCount C)) = 31 * (card125 C : Int) := by
  have hstep : allPlanes.map (planeCount C) =
      allPlanes.map (fun P => sumIntList ((List.finRange 125).map (fun p => if P.elem p && C p then (1 : Int) else 0))) :=
    List.map_congr_left (fun P hP => filter_sub_count C P (allPlanes_nodup P hP))
  rw [hstep, sumIntList_swap]
  have hinner : ∀ p ∈ List.finRange 125,
      sumIntList (allPlanes.map (fun P => if P.elem p && C p then (1 : Int) else 0)) =
      31 * (if C p then (1 : Int) else 0) := by
    intro p hp
    cases hcp : C p
    · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
      rw [sumIntList_map_const]; simp
    · simp only [Bool.and_true, ↓reduceIte, Int.mul_one]
      rw [sum_ind_eq_filter_len]
      exact congrArg (fun n : Nat => (n : Int)) (count_planes_point p)
  rw [List.map_congr_left hinner, sumIntList_map_mul_left, sum_ind_eq_filter_len]
  rfl

/-- Second incidence identity: `∑_{P ∈ allPlanes} |C ∩ P|² = 6 * |C|² + 25 * |C|`. -/
theorem sum_planeCount_sq (C : Fin 125 → Bool) :
    sumIntList (allPlanes.map (fun P => planeCount C P * planeCount C P)) =
      6 * (card125 C : Int) * (card125 C : Int) + 25 * (card125 C : Int) := by
  have hsq : ∀ P ∈ allPlanes,
      planeCount C P * planeCount C P =
      sumIntList ((List.finRange 125).map (fun p =>
        sumIntList ((List.finRange 125).map (fun q =>
          if P.elem p && P.elem q && C p && C q then (1 : Int) else 0)))) := by
    intro P hP
    rw [filter_sub_count C P (allPlanes_nodup P hP)]
    have hmul : ∀ (l1 l2 : List (Fin 125)) (f g : Fin 125 → Bool),
        sumIntList (l1.map (fun p => if f p then (1 : Int) else 0)) *
        sumIntList (l2.map (fun q => if g q then (1 : Int) else 0)) =
        sumIntList (l1.map (fun p => sumIntList (l2.map (fun q => if f p && g q then (1 : Int) else 0)))) := by
      intro l1 l2 f g
      induction l1 with
      | nil => simp [sumIntList]
      | cons x xs ih =>
        simp only [List.map_cons, sumIntList, Int.add_mul, ih]
        cases hfx : f x
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Int.zero_mul, Int.zero_add]
          rw [sumIntList_map_const]; simp
        · simp only [Bool.true_and, ↓reduceIte, Int.one_mul]
    rw [hmul]
    congr 1; apply List.map_congr_left; intro p _
    congr 1; apply List.map_congr_left; intro q _
    cases P.elem p <;> cases C p <;> cases P.elem q <;> cases C q <;> rfl
  rw [List.map_congr_left hsq, sumIntList_swap]
  have hswap2 : ∀ p ∈ List.finRange 125,
      sumIntList (allPlanes.map (fun P =>
        sumIntList ((List.finRange 125).map (fun q =>
          if P.elem p && P.elem q && C p && C q then (1 : Int) else 0)))) =
      sumIntList ((List.finRange 125).map (fun q =>
        sumIntList (allPlanes.map (fun P =>
          if P.elem p && P.elem q && C p && C q then (1 : Int) else 0)))) :=
    fun p _ => sumIntList_swap allPlanes (List.finRange 125) _
  rw [List.map_congr_left hswap2]
  have heval : ∀ p ∈ List.finRange 125, ∀ q ∈ List.finRange 125,
      sumIntList (allPlanes.map (fun P =>
        if P.elem p && P.elem q && C p && C q then (1 : Int) else 0)) =
      (if p == q then (31 : Int) else 6) * (if C p && C q then (1 : Int) else 0) := by
    intro p hp q hq
    cases hcp : C p <;> cases hcq : C q
    · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
      rw [sumIntList_map_const]; simp
    · simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
      rw [sumIntList_map_const]; simp
    · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
      rw [sumIntList_map_const]; simp
    · simp only [Bool.and_true, ↓reduceIte, Int.mul_one]
      rw [sum_ind_eq_filter_len]
      by_cases hpq : p = q
      · subst hpq
        simp only [beq_self_eq_true, ↓reduceIte, Bool.and_self]
        exact congrArg (fun n : Nat => (n : Int)) (count_planes_point p)
      · have hne : (p == q) = false := beq_false_of_ne hpq
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact congrArg (fun n : Nat => (n : Int)) (count_planes_pair p q hpq)
  have houter : ∀ p ∈ List.finRange 125,
      sumIntList ((List.finRange 125).map (fun q =>
        sumIntList (allPlanes.map (fun P =>
          if P.elem p && P.elem q && C p && C q then (1 : Int) else 0)))) =
      (if C p then (6 * (card125 C : Int) + 25) else 0) := by
    intro p hp
    rw [List.map_congr_left (fun q hq => heval p hp q hq)]
    cases hcp : C p
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
      rw [sumIntList_map_const]; simp
    · simp only [Bool.true_and, ↓reduceIte]
      have hsplit : ∀ q ∈ List.finRange 125,
          (if p == q then (31 : Int) else 6) * (if C q then (1 : Int) else 0) =
          6 * (if C q then (1 : Int) else 0) + 25 * (if p == q then (1 : Int) else 0) := by
        intro q _
        by_cases hpq : p = q
        · subst hpq; simp [hcp]
        · have hne : (p == q) = false := beq_false_of_ne hpq
          simp [hne]
      rw [List.map_congr_left hsplit, sumIntList_map_add,
        sumIntList_map_mul_left, sumIntList_map_mul_left,
        sum_ind_eq_filter_len, sum_ind_eq_filter_len]
      have hself : ((List.finRange 125).filter (fun q => p == q)).length = 1 := by
        have hnod := nodup_filter_aux (fun q => p == q) (List.finRange 125) (List.nodup_finRange 125)
        have hmem : p ∈ (List.finRange 125).filter (fun q => p == q) :=
          List.mem_filter.mpr ⟨List.mem_finRange p, beq_self_eq_true p⟩
        have hsub : ∀ q ∈ (List.finRange 125).filter (fun q => p == q), q ∈ [p] := by
          intro q hq
          have := beq_iff_eq.mp (List.mem_filter.mp hq).2
          subst this; exact List.mem_cons_self ..
        have hsub2 : ∀ q ∈ [p], q ∈ (List.finRange 125).filter (fun q => p == q) := by
          intro q hq
          have : q = p := List.mem_singleton.mp hq
          subst this; exact hmem
        exact Nat.le_antisymm (hnod.length_le_of_subset hsub)
          ((List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩).length_le_of_subset hsub2)
      rw [hself]
      unfold card125; omega
  rw [List.map_congr_left houter]
  have hfinal : ∀ p ∈ List.finRange 125,
      (if C p then (6 * (card125 C : Int) + 25) else 0) =
      (6 * (card125 C : Int) + 25) * (if C p then (1 : Int) else 0) := by
    intro p _; cases C p <;> simp
  rw [List.map_congr_left hfinal, sumIntList_map_mul_left, sum_ind_eq_filter_len]
  unfold card125
  rw [Int.add_mul]

/-- Every parallel class partitions `Fin 125`, so `∑_{d=0}^4 |C ∩ P_{n,d}| = |C|`. -/
theorem sum_parallelClass (C : Fin 125 → Bool) (n : Nat × Nat × Nat) :
    sumIntList ((parallelClass n).map (planeCount C)) = (card125 C : Int) := by
  have hstep : (parallelClass n).map (planeCount C) =
      (parallelClass n).map (fun P =>
        sumIntList ((List.finRange 125).map (fun p => if P.elem p && C p then (1 : Int) else 0))) := by
    apply List.map_congr_left
    intro P hP
    unfold parallelClass at hP
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hP
    exact filter_sub_count C (planePts n d) (planePts_nodup n d)
  rw [hstep, sumIntList_swap]
  have huniq : ∀ p ∈ List.finRange 125,
      sumIntList ((parallelClass n).map (fun P => if P.elem p && C p then (1 : Int) else 0)) =
      if C p then (1 : Int) else 0 := by
    intro p _
    cases hcp : C p
    · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      rw [sumIntList_map_const]; simp
    · simp only [Bool.and_true, ↓reduceIte]
      unfold parallelClass
      simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
        List.map_cons, List.map_nil, sumIntList, elem_planePts]
      have hlt : planeDot n p < 5 := Nat.mod_lt _ (by decide)
      generalize planeDot n p = r at hlt ⊢
      have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide
  rw [List.map_congr_left huniq, sum_ind_eq_filter_len]
  rfl

/-- Elementary 5-integer lemma: if `x0..x4 ≤ 9` and `x0+x1+x2+x3+x4 ≥ 42`, then
    `∑ (x_i - 8)(x_i - 9) ≤ 6`! Pure O(1) algebra via `d_i = 9 - x_i ≥ 0`, `S = ∑ d_i ≤ 3`:
    `∑ d_i(d_i - 1) ≤ S(S - 1) ≤ 6`. -/
private theorem five_le_9_quad_bound {x0 x1 x2 x3 x4 : Int}
    (h0 : x0 ≤ 9) (h1 : x1 ≤ 9) (h2 : x2 ≤ 9) (h3 : x3 ≤ 9) (h4 : x4 ≤ 9)
    (hsum : 42 ≤ x0 + x1 + x2 + x3 + x4) :
    (x0 - 8) * (x0 - 9) + (x1 - 8) * (x1 - 9) + (x2 - 8) * (x2 - 9) +
    (x3 - 8) * (x3 - 9) + (x4 - 8) * (x4 - 9) ≤ 6 := by
  let d0 := 9 - x0; let d1 := 9 - x1; let d2 := 9 - x2; let d3 := 9 - x3; let d4 := 9 - x4
  have e : ∀ x : Int, (x - 8) * (x - 9) = (9 - x) * (9 - x) - (9 - x) := by
    intro x
    have h1 : (x - 8) * (x - 9) = x * x - 17 * x + 72 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; have := Int.mul_comm x 9; omega
    have h2 : (9 - x) * (9 - x) = 81 - 18 * x + x * x := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; have := Int.mul_comm x 9; omega
    omega
  rw [e x0, e x1, e x2, e x3, e x4]
  have hn0 : 0 ≤ d0 := by omega
  have hn1 : 0 ≤ d1 := by omega
  have hn2 : 0 ≤ d2 := by omega
  have hn3 : 0 ≤ d3 := by omega
  have hn4 : 0 ≤ d4 := by omega
  have hS : d0 + d1 + d2 + d3 + d4 ≤ 3 := by omega
  -- For any nonneg a, b: a*a + b*b ≤ (a + b)*(a + b)!
  have sq_add : ∀ a b : Int, 0 ≤ a → 0 ≤ b → a * a + b * b ≤ (a + b) * (a + b) := by
    intro a b ha hb
    have h2ab : 0 ≤ 2 * (a * b) := Int.mul_nonneg (by decide) (Int.mul_nonneg ha hb)
    have hexp : (a + b) * (a + b) = a * a + b * b + 2 * (a * b) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; have := Int.mul_comm b a; omega
    omega
  have s01 := sq_add d0 d1 hn0 hn1
  have s012 := Int.le_trans (Int.add_le_add_right s01 (d2 * d2)) (sq_add (d0 + d1) d2 (by omega) hn2)
  have s0123 := Int.le_trans (Int.add_le_add_right s012 (d3 * d3)) (sq_add (d0 + d1 + d2) d3 (by omega) hn3)
  have sAll := Int.le_trans (Int.add_le_add_right s0123 (d4 * d4)) (sq_add (d0 + d1 + d2 + d3) d4 (by omega) hn4)
  let S := d0 + d1 + d2 + d3 + d4
  have hS_cases : S = 0 ∨ S = 1 ∨ S = 2 ∨ S = 3 := by omega
  have hS_bound : S * S - S ≤ 6 := by
    rcases hS_cases with h | h | h | h <;> rw [h] <;> decide
  dsimp only [S, d0, d1, d2, d3, d4] at sAll hS_bound
  omega

/-- **UNCONDITIONAL SELF-CONTAINED PLANE-MAX THEOREM (ZERO EDEL–LANDJEV THM 8 REQUIRED!)**:
    Every subset `C ⊆ AG(3, 5)` of size `|C| ≥ 42` MUST contain an affine plane of size `≥ 10`! -/
theorem subset_ge_42_has_plane_ge_10 (C : Fin 125 → Bool) (h42 : 42 ≤ card125 C) :
    ∃ P ∈ allPlanes, 10 ≤ planeCount C P := by
  -- Proof by contradiction: assume every plane has size ≤ 9
  by_cases hex : ∃ P ∈ allPlanes, 10 ≤ planeCount C P
  · exact hex
  · exfalso
    have hle9 : ∀ P ∈ allPlanes, planeCount C P ≤ 9 := by
      intro P hP
      by_cases h10 : 10 ≤ planeCount C P
      · exact False.elim (hex ⟨P, hP, h10⟩)
      · omega
    -- Compute exact sum ∑_{P ∈ allPlanes} (X_P - 8)(X_P - 9) = 6|C|² - 502|C| + 11160
    have hquad_eq :
        sumIntList (allPlanes.map (fun P => (planeCount C P - 8) * (planeCount C P - 9))) =
        6 * (card125 C : Int) * (card125 C : Int) - 502 * (card125 C : Int) + 11160 := by
      have hexp : ∀ P ∈ allPlanes,
          (planeCount C P - 8) * (planeCount C P - 9) =
          planeCount C P * planeCount C P - 17 * planeCount C P + 72 := by
        intro P _
        have h1 : (planeCount C P - 8) * (planeCount C P - 9) =
            planeCount C P * planeCount C P - planeCount C P * 9 - (8 * planeCount C P - 8 * 9) := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have h2 : planeCount C P * 9 = 9 * planeCount C P := Int.mul_comm _ _
        omega
      rw [List.map_congr_left hexp, sumIntList_map_add, sumIntList_map_sub,
        sumIntList_map_mul_left, sumIntList_map_const,
        sum_planeCount_sq, sum_planeCount, allPlanes_len]
      omega
    -- On the other hand, summing by the 31 parallel classes gives ≤ 31 * 6 = 186!
    have hquad_le :
        sumIntList (allPlanes.map (fun P => (planeCount C P - 8) * (planeCount C P - 9))) ≤ 186 := by
      unfold allPlanes
      rw [sumIntList_flatMap]
      have hcls : ∀ n ∈ planeNormals,
          sumIntList ((parallelClass n).map (fun P => (planeCount C P - 8) * (planeCount C P - 9))) ≤ 6 := by
        intro n hn
        have hsum := sum_parallelClass C n
        have hm : ∀ d, d < 5 → planeCount C (planePts n d) ≤ 9 := fun d hd =>
          hle9 (planePts n d) (List.mem_flatMap.mpr ⟨n, hn, List.mem_map.mpr ⟨d, List.mem_range.mpr hd, rfl⟩⟩)
        have hb := five_le_9_quad_bound (hm 0 (by decide)) (hm 1 (by decide))
          (hm 2 (by decide)) (hm 3 (by decide)) (hm 4 (by decide))
        unfold parallelClass at hsum ⊢
        simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
          List.map_cons, List.map_nil, sumIntList] at hsum ⊢
        have hsum42 : 42 ≤ planeCount C (planePts n 0) + planeCount C (planePts n 1) +
            planeCount C (planePts n 2) + planeCount C (planePts n 3) + planeCount C (planePts n 4) := by omega
        have hb' := hb hsum42
        omega
      have hle_sum := sumIntList_le_of_pointwise planeNormals _ (fun _ => (6 : Int)) hcls
      rw [sumIntList_map_const, planeNormals_len] at hle_sum
      omega
    -- Now 6 c² - 502 c + 11160 ≤ 186 is IMPOSSIBLE for all integers c (minimum at c = 42 is 660!)
    have hc42 : (42 : Int) ≤ (card125 C : Int) := by omega
    have hmin : 660 ≤ 6 * (card125 C : Int) * (card125 C : Int) - 502 * (card125 C : Int) + 11160 := by
      have hd : (0 : Int) ≤ (card125 C : Int) - 42 := by omega
      have hsq_nn : 0 ≤ ((card125 C : Int) - 42) * ((card125 C : Int) - 42) := Int.mul_nonneg hd hd
      have hident : 6 * (card125 C : Int) * (card125 C : Int) - 502 * (card125 C : Int) + 11160 =
          6 * (((card125 C : Int) - 42) * ((card125 C : Int) - 42)) + 2 * ((card125 C : Int) - 42) + 660 := by
        have hcomm : (card125 C : Int) * 42 = 42 * (card125 C : Int) := Int.mul_comm _ _
        simp only [Int.sub_mul, Int.mul_sub, hcomm, Int.mul_assoc]
        omega
      omega
    omega

/-- **UNCONDITIONAL 49-CAP UPPER BOUND**:
    If every affine plane contains at most 11 points of `C`, then `|C| ≤ 49`!
    (Direct Lean formalization of the `∑ (X_P - 6)(X_P - 11) ≤ 0` vs `≥ 130` argument.) -/
theorem subset_le_49_of_plane_le_11 (C : Fin 125 → Bool)
    (hle11 : ∀ P ∈ allPlanes, planeCount C P ≤ 11) :
    card125 C ≤ 49 := by
  by_cases h50 : 50 ≤ card125 C
  · exfalso
    -- Every plane P has 4 parallel companions each ≤ 11, so X_P ≥ |C| - 44 ≥ 6!
    have hge6 : ∀ P ∈ allPlanes, 6 ≤ planeCount C P := by
      intro P hP
      unfold allPlanes at hP
      obtain ⟨n, hn, hPn⟩ := List.mem_flatMap.mp hP
      have hsum := sum_parallelClass C n
      have hle_all : ∀ Q ∈ parallelClass n, planeCount C Q ≤ 11 := fun Q hQ =>
        hle11 Q (List.mem_flatMap.mpr ⟨n, hn, hQ⟩)
      unfold parallelClass at hPn hsum hle_all
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hPn
      have hd5 : d < 5 := List.mem_range.mp hd
      have hm : ∀ k, k < 5 → planeCount C (planePts n k) ≤ 11 := fun k hk =>
        hle_all (planePts n k) (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
      simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
        List.map_cons, List.map_nil, sumIntList] at hsum
      have h0 := hm 0 (by decide); have h1 := hm 1 (by decide); have h2 := hm 2 (by decide)
      have h3 := hm 3 (by decide); have h4 := hm 4 (by decide)
      have hcases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl <;> omega
    -- Every summand (X_P - 6)(X_P - 11) ≤ 0!
    have hnonpos : sumIntList (allPlanes.map (fun P => (planeCount C P - 6) * (planeCount C P - 11))) ≤ 0 := by
      have hpt : ∀ P ∈ allPlanes, (planeCount C P - 6) * (planeCount C P - 11) ≤ 0 := fun P hP =>
        Int.mul_nonpos_of_nonneg_of_nonpos (by have := hge6 P hP; omega) (by have := hle11 P hP; omega)
      have hle := sumIntList_le_of_pointwise allPlanes _ (fun _ => (0 : Int)) hpt
      rw [sumIntList_map_const] at hle; omega
    -- Exact expansion: ∑ (X_P - 6)(X_P - 11) = 6|C|² - 502|C| + 10230 ≥ 130 for |C| ≥ 50!
    have hexp_eq :
        sumIntList (allPlanes.map (fun P => (planeCount C P - 6) * (planeCount C P - 11))) =
        6 * (card125 C : Int) * (card125 C : Int) - 502 * (card125 C : Int) + 10230 := by
      have hexp : ∀ P ∈ allPlanes,
          (planeCount C P - 6) * (planeCount C P - 11) =
          planeCount C P * planeCount C P - 17 * planeCount C P + 66 := by
        intro P _
        have h1 : (planeCount C P - 6) * (planeCount C P - 11) =
            planeCount C P * planeCount C P - planeCount C P * 11 - (6 * planeCount C P - 6 * 11) := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have h2 : planeCount C P * 11 = 11 * planeCount C P := Int.mul_comm _ _
        omega
      rw [List.map_congr_left hexp, sumIntList_map_add, sumIntList_map_sub,
        sumIntList_map_mul_left, sumIntList_map_const,
        sum_planeCount_sq, sum_planeCount, allPlanes_len]
      omega
    have hpos : 130 ≤ 6 * (card125 C : Int) * (card125 C : Int) - 502 * (card125 C : Int) + 10230 := by
      have hd : (0 : Int) ≤ (card125 C : Int) - 50 := by omega
      have hsq_nn : 0 ≤ ((card125 C : Int) - 50) * ((card125 C : Int) - 50) := Int.mul_nonneg hd hd
      have hident : 6 * (card125 C : Int) * (card125 C : Int) - 502 * (card125 C : Int) + 10230 =
          6 * (((card125 C : Int) - 50) * ((card125 C : Int) - 50)) + 98 * ((card125 C : Int) - 50) + 130 := by
        have hcomm : (card125 C : Int) * 50 = 50 * (card125 C : Int) := Int.mul_comm _ _
        simp only [Int.sub_mul, Int.mul_sub, hcomm, Int.mul_assoc]
        omega
      omega
    omega
  · omega

/-! ## 4. Exact Closure Bridge for `α₄(H₅) = m₃(AG(3, 5)) = 42` -/

/-- Exact conditional closure theorem: given the independently dual-verified
    (C++20 `h5_pencil_solver_v2.cpp` + Rust `u128` `h5_verify_rust.rs`) exhaustive pencil-orbit
    refutation stating that no `(43; 3)`-cap in `AG(3, 5)` contains a plane of size `≥ 10`,
    EVERY right 4-AP-free subset of `H₅` has size `≤ 42`, matching `witness42H5_valid`. -/
theorem h5_exact_42_of_pencil_refutation
    (hNo43 : ∀ C : Fin 125 → Bool, AG35IsCap3 C → card125 C = 43 →
      ∀ P ∈ allPlanes, planeCount C P ≤ 9) :
    (∀ S : Fin 125 → Bool, H5AP4Free S → card125 S ≤ 42) ∧
    (∃ S : Fin 125 → Bool, H5AP4Free S ∧ card125 S = 42) := by
  refine ⟨?_, ⟨witness42H5, witness42H5_valid⟩⟩
  -- Monotonicity helper: if a cap has size ≥ 43, dropping excess points yields a cap of size 43!
  have htrim : ∀ (k : Nat) (C : Fin 125 → Bool), AG35IsCap3 C → card125 C = 43 + k → False := by
    intro k
    induction k with
    | zero =>
      intro C hCap h43
      obtain ⟨P, hP, h10⟩ := subset_ge_42_has_plane_ge_10 C (by omega)
      have h9 := hNo43 C hCap h43 P hP
      omega
    | succ k ih =>
      intro C hCap hcard
      -- Pick any element p ∈ C (since card125 C > 0) and remove it
      have hne : ((List.finRange 125).filter C) ≠ [] := by
        intro hemp
        unfold card125 at hcard
        rw [hemp] at hcard
        simp at hcard
      cases hfl : (List.finRange 125).filter C with
      | nil => exact hne hfl
      | cons p0 rest =>
        have hp0C : C p0 = true := (List.mem_filter.mp (hfl ▸ List.mem_cons_self ..)).2
        let C' : Fin 125 → Bool := fun q => if q == p0 then false else C q
        have hCap' : AG35IsCap3 C' := by
          intro a v hv ⟨h0, h1, h2, h3⟩
          have hsub : ∀ q, C' q = true → C q = true := by
            intro q hq; dsimp only [C'] at hq
            split at hq
            · cases hq
            · exact hq
          exact hCap a v hv ⟨hsub _ h0, hsub _ h1, hsub _ h2, hsub _ h3⟩
        have hcard' : card125 C' = 43 + k := by
          unfold card125 at hcard ⊢
          have hnodC : ((List.finRange 125).filter C).Nodup :=
            nodup_filter_aux C _ (List.nodup_finRange 125)
          have hnodC' : ((List.finRange 125).filter C').Nodup :=
            nodup_filter_aux C' _ (List.nodup_finRange 125)
          have hs1 : ∀ x ∈ (List.finRange 125).filter C', x ∈ ((List.finRange 125).filter C).erase p0 := by
            intro x hx
            obtain ⟨_, hxc'⟩ := List.mem_filter.mp hx
            dsimp only [C'] at hxc'
            by_cases hxp : x = p0
            · subst hxp; simp at hxc'
            · have hne' : (x == p0) = false := beq_false_of_ne hxp
              rw [hne'] at hxc'
              exact hnodC.mem_erase_iff.mpr ⟨hxp, List.mem_filter.mpr ⟨List.mem_finRange x, hxc'⟩⟩
          have hs2 : ∀ x ∈ ((List.finRange 125).filter C).erase p0, x ∈ (List.finRange 125).filter C' := by
            intro x hx
            obtain ⟨hxp, hxm⟩ := hnodC.mem_erase_iff.mp hx
            have hxc := (List.mem_filter.mp hxm).2
            refine List.mem_filter.mpr ⟨List.mem_finRange x, ?_⟩
            dsimp only [C']
            rw [beq_false_of_ne hxp]; exact hxc
          have hlen := Nat.le_antisymm
            (hnodC'.length_le_of_subset hs1)
            ((List.Nodup.erase p0 hnodC).length_le_of_subset hs2)
          have hmemp0 : p0 ∈ (List.finRange 125).filter C := hfl ▸ List.mem_cons_self ..
          rw [hlen, List.length_erase_of_mem hmemp0, hcard]
          omega
        exact ih C' hCap' hcard'
  intro S hS
  by_cases h43 : 43 ≤ card125 S
  · exfalso
    let C := fun p => S (phiInv p)
    have hCap : AG35IsCap3 C := (h5_ap4Free_iff_ag35_isCap3 S).mp hS
    have hcardC : card125 C = card125 S := card125_comp_phiInv S
    exact htrim (card125 S - 43) C hCap (by omega)
  · omega

end H5AffineCap
