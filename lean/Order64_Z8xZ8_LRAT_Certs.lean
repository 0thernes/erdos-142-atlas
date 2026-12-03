import Order64_Z8xZ8_LRAT_Data

/-!
# Kernel-Checked LRAT Certificates for All 11 `AGL(2, ℤ_4)` Orbits of `ℤ_8 × ℤ_8`

Isolates the 11 pure-kernel `decide` verifications (`4,786` RUP/LRAT steps total) into a
cached `.olean` module imported by `Order64_Z8xZ8_LRAT.lean`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 4096
set_option maxRecDepth 200000
set_option maxHeartbeats 120000000

namespace Order64Z8xZ8LRAT

open LeanLRAT Order64Z8xZ8LRATData

/-- Direct arithmetic encoding of `Z8xZ8.mul` on `Nat` indices `0..63`. -/
def mulZ8x8 (u v : Nat) : Nat :=
  8 * ((u / 8 + v / 8) % 8) + ((u % 8 + v % 8) % 8)

/-- Map an element `e ∈ 0..63` of `ℤ_8 × ℤ_8` to:
    - `0..15`: free variable for `C_{01}` (`x` even, `y` odd)
    - `16..31`: free variable for `C_{10}` (`x` odd, `y` even)
    - `32..47`: free variable for `C_{11}` (`x` odd, `y` odd)
    - `48`: fixed true (`C_{00}` element in `mask`)
    - `49`: fixed false (`C_{00}` element not in `mask`). -/
def elemCode (mask : Nat) (e : Nat) : Nat :=
  let x := e / 8
  let y := e % 8
  let a := x / 2
  let p := x % 2
  let b := y / 2
  let q := y % 2
  let bit := 4 * a + b
  if p == 0 && q == 0 then
    if mask.testBit bit then 48 else 49
  else if p == 0 && q == 1 then bit
  else if p == 1 && q == 0 then 16 + bit
  else 32 + bit

/-- Projected 4-AP clauses matching `gen_order64_lrat_certs.py` in exact clause order. -/
def projAP4Clauses (mask : Nat) : List Clause :=
  (List.range 64).flatMap fun a =>
    (List.range 64).flatMap fun g =>
      let t0 := a
      let t1 := mulZ8x8 t0 g
      let t2 := mulZ8x8 t1 g
      let t3 := mulZ8x8 t2 g
      if decide (t0 < t3) && (t0 != t1) && (t0 != t2) &&
         (t1 != t2) && (t1 != t3) && (t2 != t3) then
        let s0 := elemCode mask t0
        let s1 := elemCode mask t1
        let s2 := elemCode mask t2
        let s3 := elemCode mask t3
        if s0 == 49 || s1 == 49 || s2 == 49 || s3 == 49 then []
        else [([s0, s1, s2, s3].filter (fun s => decide (s < 48))).map negLit]
      else []

def coset01Lits : List Lit := (List.range 16).map posLit
def coset10Lits : List Lit := (List.range 16).map (fun i => posLit (16 + i))
def coset11Lits : List Lit := (List.range 16).map (fun i => posLit (32 + i))

def projAux1 (sz : Nat) : Nat := 48 + sinzAuxCount 48 (48 - (29 - sz))
def projAux2 (sz : Nat) : Nat := projAux1 sz + sinzAuxCount 16 sz
def projAux3 (sz : Nat) : Nat := projAux2 sz + sinzAuxCount 16 sz
def projNumVars (sz : Nat) : Nat := projAux3 sz + sinzAuxCount 16 sz

/-- Full projected 48-variable CNF for `|S| ≥ 29` with `C_{00} = mask`, `|C_{00}| = sz`,
    and `|C_{01}|, |C_{10}|, |C_{11}| ≤ sz`. -/
def z8x8ProjCNF (mask sz : Nat) : List Clause :=
  projAP4Clauses mask ++
  sinzAtLeastVars (List.range 48) (29 - sz) 48 ++
  sinzAtMostLits coset01Lits sz (projAux1 sz) ++
  sinzAtMostLits coset10Lits sz (projAux2 sz) ++
  sinzAtMostLits coset11Lits sz (projAux3 sz)

theorem check_orb_00 : checkLRAT (projNumVars 10) (z8x8ProjCNF 6119 10) lrat_orb_00 = true := by decide
theorem check_orb_01 : checkLRAT (projNumVars 9)  (z8x8ProjCNF 1911 9)  lrat_orb_01 = true := by decide
theorem check_orb_02 : checkLRAT (projNumVars 9)  (z8x8ProjCNF 1917 9)  lrat_orb_02 = true := by decide
theorem check_orb_03 : checkLRAT (projNumVars 9)  (z8x8ProjCNF 5054 9)  lrat_orb_03 = true := by decide
theorem check_orb_04 : checkLRAT (projNumVars 8)  (z8x8ProjCNF 887  8)  lrat_orb_04 = true := by decide
theorem check_orb_05 : checkLRAT (projNumVars 8)  (z8x8ProjCNF 891  8)  lrat_orb_05 = true := by decide
theorem check_orb_06 : checkLRAT (projNumVars 8)  (z8x8ProjCNF 1399 8)  lrat_orb_06 = true := by decide
theorem check_orb_07 : checkLRAT (projNumVars 8)  (z8x8ProjCNF 1879 8)  lrat_orb_07 = true := by decide
theorem check_orb_08 : checkLRAT (projNumVars 8)  (z8x8ProjCNF 1885 8)  lrat_orb_08 = true := by decide
theorem check_orb_09 : checkLRAT (projNumVars 8)  (z8x8ProjCNF 4542 8)  lrat_orb_09 = true := by decide
theorem check_orb_10 : checkLRAT (projNumVars 8)  (z8x8ProjCNF 4590 8)  lrat_orb_10 = true := by decide

theorem orbit_lrat_unsat (orbIdx : Nat) (horb : orbIdx < 11) :
    let pair := z8x8Orbits.getD orbIdx (0, 0)
    ∀ α : Nat → Bool, ¬ (evalCNF α (z8x8ProjCNF pair.2 pair.1) = true) := by
  match orbIdx with
  | 0  => exact lrat_unsat_sound _ _ _ check_orb_00
  | 1  => exact lrat_unsat_sound _ _ _ check_orb_01
  | 2  => exact lrat_unsat_sound _ _ _ check_orb_02
  | 3  => exact lrat_unsat_sound _ _ _ check_orb_03
  | 4  => exact lrat_unsat_sound _ _ _ check_orb_04
  | 5  => exact lrat_unsat_sound _ _ _ check_orb_05
  | 6  => exact lrat_unsat_sound _ _ _ check_orb_06
  | 7  => exact lrat_unsat_sound _ _ _ check_orb_07
  | 8  => exact lrat_unsat_sound _ _ _ check_orb_08
  | 9  => exact lrat_unsat_sound _ _ _ check_orb_09
  | 10 => exact lrat_unsat_sound _ _ _ check_orb_10
  | _ + 11 => omega

end Order64Z8xZ8LRAT
