import Affine3DGeom

/-!
# ParityFarkasCerts.lean — Kernel-Verified Finite World Records for Line-Free Sets in `AG(3, q)`

Zero-Mathlib Lean 4.35.0 formalization of exact integer Farkas-dual certificates proving
strict upper bounds on line-free sets `r_q(AG(3, q))` (equivalently lower bounds on
3D affine line-blocking sets `|B| >= b + 1`) for ALL 9 finite prime-power benchmarks:

1. **Exact-DP Parity-Farkas Certificate (matching Bronder Dec 2026):**
   - `ag3_5_le_72`  : `¬ Nonempty (OddAffine3DBlocker 5 52)`   (`r_5(AG(3,5)) <= 72`)

2. **Zero-DP Parity-Affine Farkas World Records (beating Elsholtz et al. 2025 Thm 1.5):**
   - `ag3_7_le_241`   : `¬ Nonempty (OddAffine3DBlocker 7 101)`  (`r_7(AG(3,7))  <= 241`,   `-3` vs Elsholtz et al.)
   - `ag3_9_le_562`   : `¬ Nonempty (OddAffine3DBlocker 9 166)`  (`r_9(AG(3,9))  <= 562`,   `-3` vs Elsholtz et al.)
   - `ag3_11_le_1083` : `¬ Nonempty (OddAffine3DBlocker 11 247)` (`r_11(AG(3,11)) <= 1083`, `-3` vs Elsholtz et al.)
   - `ag3_13_le_1852` : `¬ Nonempty (OddAffine3DBlocker 13 344)` (`r_13(AG(3,13)) <= 1852`, `-3` vs Elsholtz et al.)
   - `ag3_17_le_4325` : `¬ Nonempty (OddAffine3DBlocker 17 587)` (`r_17(AG(3,17)) <= 4325`, `-4` vs Elsholtz et al.)
   - `ag3_19_le_6126` : `¬ Nonempty (OddAffine3DBlocker 19 732)` (`r_19(AG(3,19)) <= 6126`, `-5` vs Elsholtz et al.)
   - `ag3_23_le_11096`: `¬ Nonempty (OddAffine3DBlocker 23 1070)`(`r_23(AG(3,23)) <= 11096`,`-5` vs Elsholtz et al.)
   - `ag3_25_le_14361`: `¬ Nonempty (OddAffine3DBlocker 25 1263)`(`r_25(AG(3,25)) <= 14361`,`-5` vs Elsholtz et al.)

Every certificate is checked purely by `decide` (zero `native_decide`, zero `bv_decide`,
zero `sorry`, zero custom axioms) and audited strictly within `[propext, Classical.choice, Quot.sound]`.

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington
-/

namespace AG3Q

/-! ## Section 1: List & Parity Summation Helpers -/

def getInt (xs : List Int) (idx : Nat) : Int :=
  xs.getD idx 0

theorem sumInt_map_natCast (xs : List Nat) :
    sumInt (xs.map (fun s : Nat => (s : Int))) = (sumNat xs : Int) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons, sumInt_cons, sumNat_cons]
    omega

theorem sumInt_map_ite_odd (xs : List Nat) (g : Int) :
    sumInt (xs.map (fun s => if s % 2 == 1 then g else 0)) =
    ((xs.filter (fun s => s % 2 == 1)).length : Int) * g := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, sumInt_cons, List.filter_cons]
    cases hb : (a % 2 == 1)
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_add, ih]
    · simp only [↓reduceIte, List.length_cons, ih]
      have hcast : (((xs.filter (fun s => s % 2 == 1)).length + 1 : Nat) : Int) =
          ((xs.filter (fun s => s % 2 == 1)).length : Int) + 1 := by omega
      rw [hcast, Int.add_mul, Int.one_mul, Int.add_comm]

theorem filter_odd_add_even_eq_len (xs : List Nat) :
    (xs.filter (fun k => k % 2 == 1)).length +
    (xs.filter (fun k => k % 2 == 0)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.filter_cons, List.length_cons]
    by_cases h : a % 2 = 1
    · have h1 : (a % 2 == 1) = true := by simp [h]
      have h0 : (a % 2 == 0) = false := by simp [Nat.ne_of_gt (by omega : a % 2 > 0)]
      simp only [h1, h0, ↓reduceIte, Bool.false_eq_true, List.length_cons]; omega
    · have ha0 : a % 2 = 0 := by omega
      have h1 : (a % 2 == 1) = false := by simp [ha0]
      have h0 : (a % 2 == 0) = true := by simp [ha0]
      simp only [h1, h0, ↓reduceIte, Bool.false_eq_true, List.length_cons]; omega

theorem odd_count_le_pred_of_even_len_odd_sum (xs : List Nat)
    (hlen : xs.length % 2 = 0) (hodd : sumNat xs % 2 = 1) :
    (xs.filter (fun k => k % 2 == 1)).length ≤ xs.length - 1 := by
  have heven := exists_even_of_even_len_odd_sum xs hlen hodd
  have hpart := filter_odd_add_even_eq_len xs
  omega

theorem list_all_iff {α : Type} (xs : List α) (p : α → Bool) :
    xs.all p = true ↔ ∀ x ∈ xs, p x = true := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.all_cons, Bool.and_eq_true, ih, List.mem_cons]
    constructor
    · rintro ⟨ha, hxs⟩ x (rfl | hx)
      · exact ha
      · exact hxs x hx
    · intro h
      exact ⟨h a (Or.inl rfl), fun x hx => h x (Or.inr hx)⟩

/-! ## Section 2: Reusable Inner Planar Dual Soundness Lemma -/

def innerDualVal (q s : Nat) (row : Int × Int × Int × Int × Int) : Int :=
  let (a0, a1, a2, b1, b2) := row
  let rhs2 : Int := if s % 2 == 0 then (s : Int) else ((q * q - s : Nat) : Int)
  a0 * ((q * (q + 1) : Nat) : Int) +
  a1 * (((q + 1) * s : Nat) : Int) +
  a2 * ((s * (s - 1) : Nat) : Int) +
  b1 * ((q + 1 : Nat) : Int) +
  b2 * rhs2

def checkInnerRow (q b s : Nat) (nuAt : Nat → Int) (row : Int × Int × Int × Int × Int) : Bool :=
  let (a0, a1, a2, b1, b2) := row
  let sMin := 2 * q - 1
  decide (0 ≤ b1) &&
  decide (0 ≤ b2) &&
  (List.range q).all (fun j =>
    let i := j + 1
    if b + q * i < s + q * sMin then true
    else
      let c1 : Int := if s % 2 == 0 then (if i % 2 == 0 then 1 else 0)
                      else (if i % 2 == 1 then 1 else 0)
      let c2 : Int := if s % 2 == 0 then (if i % 2 == 0 then (i : Int) else 0)
                      else (if i % 2 == 0 then ((q - i : Nat) : Int) else 0)
      decide (a0 + (i : Int) * a1 + ((i * (i - 1) : Nat) : Int) * a2 + b1 * c1 + b2 * c2 ≤ nuAt i))

theorem innerDual_le_plane_sum {q b : Nat} (B : OddAffine3DBlocker q b)
    (p : Nat × (Nat → Nat)) (hp : p ∈ B.planes)
    (nuAt : Nat → Int) (row : Int × Int × Int × Int × Int)
    (hchk : checkInnerRow q b p.1 nuAt row = true) :
    innerDualVal q p.1 row ≤
    sumInt ((List.range q).map (fun j => nuAt (j + 1) * (p.2 (j + 1) : Int))) := by
  rcases row with ⟨a0, a1, a2, b1, b2⟩
  simp only [checkInnerRow, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hb1, hb2⟩, hall⟩
  rw [list_all_iff] at hall
  have hpar := B.plane_parity p hp
  have ht0 := B.plane_t0 p hp
  have ht1 := B.plane_t1 p hp
  have ht2 := B.plane_t2 p hp
  have hq2 := B.q_ge_two
  let c1Fn : Nat → Int := fun i =>
    if p.1 % 2 == 0 then (if i % 2 == 0 then 1 else 0)
    else (if i % 2 == 1 then 1 else 0)
  let c2Fn : Nat → Int := fun i =>
    if p.1 % 2 == 0 then (if i % 2 == 0 then (i : Int) else 0)
    else (if i % 2 == 0 then ((q - i : Nat) : Int) else 0)
  have hstep :
      sumInt ((List.range q).map (fun j =>
        (a0 + ((j + 1 : Nat) : Int) * a1 + (((j + 1) * j : Nat) : Int) * a2 +
         b1 * c1Fn (j + 1) + b2 * c2Fn (j + 1)) * (p.2 (j + 1) : Int))) ≤
      sumInt ((List.range q).map (fun j => nuAt (j + 1) * (p.2 (j + 1) : Int))) := by
    apply sumInt_map_le
    intro j hj
    have hlt : j < q := List.mem_range.mp hj
    have hrow := hall j hj
    by_cases hlow : b + q * (j + 1) < p.1 + q * (2 * q - 1)
    · have ht0j : p.2 (j + 1) = 0 :=
        B.low_secant_zero p hp (j + 1) (by omega) (by omega) hlow
      rw [ht0j]; simp
    · simp only [hlow, ↓reduceIte, decide_eq_true_eq] at hrow
      have hsub : ((j + 1 - 1 : Nat)) = j := Nat.add_sub_cancel j 1
      rw [hsub] at hrow
      have hmul := Int.mul_nonneg
        (by dsimp only [c1Fn, c2Fn]; omega :
          0 ≤ nuAt (j + 1) - (a0 + ((j + 1 : Nat) : Int) * a1 +
            (((j + 1) * j : Nat) : Int) * a2 + b1 * c1Fn (j + 1) + b2 * c2Fn (j + 1)))
        (by omega : 0 ≤ (p.2 (j + 1) : Int))
      rw [Int.sub_mul] at hmul
      omega
  have hsplit :
      sumInt ((List.range q).map (fun j =>
        (a0 + ((j + 1 : Nat) : Int) * a1 + (((j + 1) * j : Nat) : Int) * a2 +
         b1 * c1Fn (j + 1) + b2 * c2Fn (j + 1)) * (p.2 (j + 1) : Int))) =
      a0 * sumInt ((List.range q).map (fun j => (p.2 (j + 1) : Int))) +
      a1 * sumInt ((List.range q).map (fun j => ((j + 1 : Nat) : Int) * (p.2 (j + 1) : Int))) +
      a2 * sumInt ((List.range q).map (fun j => (((j + 1) * j : Nat) : Int) * (p.2 (j + 1) : Int))) +
      b1 * sumInt ((List.range q).map (fun j => c1Fn (j + 1) * (p.2 (j + 1) : Int))) +
      b2 * sumInt ((List.range q).map (fun j => c2Fn (j + 1) * (p.2 (j + 1) : Int))) := by
    rw [← sumInt_map_mul_left, ← sumInt_map_mul_left, ← sumInt_map_mul_left,
        ← sumInt_map_mul_left, ← sumInt_map_mul_left,
        ← sumInt_map_add, ← sumInt_map_add, ← sumInt_map_add, ← sumInt_map_add]
    apply sumInt_map_eq
    intro j _
    grind
  rw [hsplit, ht0, ht1, ht2] at hstep
  dsimp only [innerDualVal]
  by_cases hpe : p.1 % 2 = 0
  · simp only [hpe, ↓reduceIte] at hpar
    have hpeB : (p.1 % 2 == 0) = true := by simp [hpe]
    simp only [hpeB, ↓reduceIte]
    have hc1_eq : sumInt ((List.range q).map (fun j => c1Fn (j + 1) * (p.2 (j + 1) : Int))) =
        sumInt ((List.range q).map (fun j => if (j + 1) % 2 == 0 then (p.2 (j + 1) : Int) else 0)) := by
      apply sumInt_map_eq; intro j _; dsimp only [c1Fn]; simp only [hpeB, ↓reduceIte]
      cases ((j + 1) % 2 == 0) <;> simp
    have hc2_eq : sumInt ((List.range q).map (fun j => c2Fn (j + 1) * (p.2 (j + 1) : Int))) =
        sumInt ((List.range q).map (fun j =>
          if (j + 1) % 2 == 0 then ((j + 1 : Nat) : Int) * (p.2 (j + 1) : Int) else 0)) := by
      apply sumInt_map_eq; intro j _; dsimp only [c2Fn]; simp only [hpeB, ↓reduceIte]
      cases ((j + 1) % 2 == 0) <;> simp
    rw [hc1_eq, hc2_eq] at hstep
    have hb1m := Int.mul_nonneg hb1 (by omega :
      0 ≤ sumInt ((List.range q).map (fun j => if (j + 1) % 2 == 0 then (p.2 (j + 1) : Int) else 0)) - ((q + 1 : Nat) : Int))
    have hb2m := Int.mul_nonneg hb2 (by omega :
      0 ≤ sumInt ((List.range q).map (fun j =>
        if (j + 1) % 2 == 0 then ((j + 1 : Nat) : Int) * (p.2 (j + 1) : Int) else 0)) - (p.1 : Int))
    rw [Int.mul_sub] at hb1m hb2m
    omega
  · simp only [hpe, ↓reduceIte] at hpar
    have hpeB : (p.1 % 2 == 0) = false := by simp [hpe]
    simp only [hpeB, Bool.false_eq_true, ↓reduceIte]
    have hc1_eq : sumInt ((List.range q).map (fun j => c1Fn (j + 1) * (p.2 (j + 1) : Int))) =
        sumInt ((List.range q).map (fun j => if (j + 1) % 2 == 1 then (p.2 (j + 1) : Int) else 0)) := by
      apply sumInt_map_eq; intro j _; dsimp only [c1Fn]; simp only [hpeB, Bool.false_eq_true, ↓reduceIte]
      cases ((j + 1) % 2 == 1) <;> simp
    have hc2_eq : sumInt ((List.range q).map (fun j => c2Fn (j + 1) * (p.2 (j + 1) : Int))) =
        sumInt ((List.range q).map (fun j =>
          if (j + 1) % 2 == 0 then ((q - (j + 1) : Nat) : Int) * (p.2 (j + 1) : Int) else 0)) := by
      apply sumInt_map_eq; intro j _; dsimp only [c2Fn]; simp only [hpeB, Bool.false_eq_true, ↓reduceIte]
      cases ((j + 1) % 2 == 0) <;> simp
    rw [hc1_eq, hc2_eq] at hstep
    have hb1m := Int.mul_nonneg hb1 (by omega :
      0 ≤ sumInt ((List.range q).map (fun j => if (j + 1) % 2 == 1 then (p.2 (j + 1) : Int) else 0)) - ((q + 1 : Nat) : Int))
    have hb2m := Int.mul_nonneg hb2 (by omega :
      0 ≤ sumInt ((List.range q).map (fun j =>
        if (j + 1) % 2 == 0 then ((q - (j + 1) : Nat) : Int) * (p.2 (j + 1) : Int) else 0)) - ((q * q - p.1 : Nat) : Int))
    rw [Int.mul_sub] at hb1m hb2m
    omega

/-! ## Section 3: Zero-DP Parity-Affine Farkas Checker & Soundness Theorem -/

structure PACert where
  q : Nat
  b : Nat
  gsq : Int
  h0 : Int
  h1 : Int
  h2 : Int
  ac : Int
  dc : Int
  ap : List Int
  dp : List Int
  gpp : List Int
  inner : List (Int × Int × Int × Int × Int)

def nuPA (c : PACert) (i s : Nat) : Int :=
  getInt c.ap (i - 1) +
  getInt c.dp (i - 1) * (s : Int) +
  (if s % 2 == 1 then getInt c.gpp (i - 1) else 0)

def checkPACert (c : PACert) : Bool :=
  let q := c.q
  let b := c.b
  let sMin := 2 * q - 1
  let sHi := b - (q - 1) * sMin
  let nS := sHi - sMin + 1
  let Q2 := q * q + q + 1
  let penOk := (List.range q).all (fun j =>
    let i := j + 1
    let g := getInt c.gpp j
    decide (0 ≤ g) &&
    (if g == 0 then true else decide ((b + q * i) % 2 = 1)) &&
    decide (((q + 1 : Nat) : Int) * getInt c.ap j +
            ((b + q * i : Nat) : Int) * getInt c.dp j +
            (q : Int) * g ≤
            c.h0 + (i : Int) * c.h1 + ((i * (i - 1) : Nat) : Int) * c.h2))
  let planeOk := (List.range nS).all (fun si =>
    let s := sMin + si
    let row := c.inner.getD si (0, 0, 0, 0, 0)
    checkInnerRow q b s (fun i => nuPA c i s) row &&
    decide (0 ≤ c.ac + c.dc * (s : Int) + c.gsq * ((s * (s - 1) : Nat) : Int) + innerDualVal q s row))
  let exactRhs : Int :=
    ((q : Int) * c.ac + (b : Int) * c.dc) * (Q2 : Int) +
    c.gsq * (((q + 1) * b * (b - 1) : Nat) : Int) +
    c.h0 * ((q * q * Q2 : Nat) : Int) +
    c.h1 * ((Q2 * b : Nat) : Int) +
    c.h2 * ((b * (b - 1) : Nat) : Int)
  decide (3 ≤ q) &&
  decide (q % 2 = 1) &&
  decide (q * sMin ≤ b) &&
  decide (sHi ≤ q * q) &&
  penOk &&
  planeOk &&
  decide (exactRhs < 0)

theorem checkPACert_sound (c : PACert) (hcert : checkPACert c = true) :
    ¬ Nonempty (OddAffine3DBlocker c.q c.b) := by
  intro ⟨B⟩
  simp only [checkPACert, Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨hq3, hqodd⟩, hbm⟩, hsHi_le⟩, hpen⟩, hplane⟩, hrhs⟩
  rw [list_all_iff] at hpen hplane
  -- Step 1: Every plane contributes >= 0
  have hplanes_nn : 0 ≤ sumInt (B.planes.map (fun p =>
      c.ac + c.dc * (p.1 : Int) + c.gsq * ((p.1 * (p.1 - 1) : Nat) : Int) +
      sumInt ((List.range c.q).map (fun j => nuPA c (j + 1) p.1 * (p.2 (j + 1) : Int))))) := by
    apply sumInt_map_nonneg
    intro p hp
    have hjbs := B.jbs p hp
    have hup := B.plane_size_upper p hp
    have hsi_lt : p.1 - (2 * c.q - 1) < (c.b - (c.q - 1) * (2 * c.q - 1)) - (2 * c.q - 1) + 1 := by omega
    have hpchk := hplane (p.1 - (2 * c.q - 1)) (List.mem_range.mpr hsi_lt)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpchk
    have hs_eq : (2 * c.q - 1) + (p.1 - (2 * c.q - 1)) = p.1 := by omega
    rw [hs_eq] at hpchk
    have hdu := innerDual_le_plane_sum B p hp (fun i => nuPA c i p.1)
      (c.inner.getD (p.1 - (2 * c.q - 1)) (0, 0, 0, 0, 0)) hpchk.1
    omega
  -- Step 2: Split plane sum into affine + quadratic + flag parts
  have hsplit :
      sumInt (B.planes.map (fun p =>
        c.ac + c.dc * (p.1 : Int) + c.gsq * ((p.1 * (p.1 - 1) : Nat) : Int) +
        sumInt ((List.range c.q).map (fun j => nuPA c (j + 1) p.1 * (p.2 (j + 1) : Int))))) =
      sumInt (B.planes.map (fun _ => c.ac)) +
      c.dc * sumInt (B.planes.map (fun p => (p.1 : Int))) +
      c.gsq * sumInt (B.planes.map (fun p => ((p.1 * (p.1 - 1) : Nat) : Int))) +
      sumInt (B.planes.map (fun p =>
        sumInt ((List.range c.q).map (fun j => nuPA c (j + 1) p.1 * (p.2 (j + 1) : Int))))) := by
    rw [← sumInt_map_mul_left, ← sumInt_map_mul_left,
        ← sumInt_map_add, ← sumInt_map_add, ← sumInt_map_add]
  rw [hsplit] at hplanes_nn
  have h1 : sumInt (B.planes.map (fun _ => c.ac)) = ((c.q * (c.q * c.q + c.q + 1) : Nat) : Int) * c.ac := by
    rw [sumInt_map_const, B.planes_len]
  have h2 : sumInt (B.planes.map (fun p => (p.1 : Int))) = (((c.q * c.q + c.q + 1) * c.b : Nat) : Int) :=
    planes_m1 B.toAffine3DBlocker
  have h3 : sumInt (B.planes.map (fun p => ((p.1 * (p.1 - 1) : Nat) : Int))) =
      (((c.q + 1) * c.b * (c.b - 1) : Nat) : Int) := B.planes_m2
  -- Step 3: Upper-bound flag sum via B.flag_coupling and per-line parity-affine pencil bound
  have h4 :
      sumInt (B.planes.map (fun p =>
        sumInt ((List.range c.q).map (fun j => nuPA c (j + 1) p.1 * (p.2 (j + 1) : Int))))) ≤
      c.h0 * ((c.q * c.q * (c.q * c.q + c.q + 1) : Nat) : Int) +
      c.h1 * (((c.q * c.q + c.q + 1) * c.b : Nat) : Int) +
      c.h2 * ((c.b * (c.b - 1) : Nat) : Int) := by
    rw [B.flag_coupling (fun i s => nuPA c i s)]
    have hline_le :
        sumInt (B.lines.map (fun l => sumInt (l.2.map (fun s => nuPA c l.1 s)))) ≤
        sumInt (B.lines.map (fun l =>
          c.h0 + (l.1 : Int) * c.h1 + ((l.1 * (l.1 - 1) : Nat) : Int) * c.h2)) := by
      apply sumInt_map_le
      intro l hl
      have hrange := B.line_occ_range l hl
      have hplen := B.line_pencil_len l hl
      have hpsum := B.line_pencil_sum l hl
      have hj_lt : l.1 - 1 < c.q := by omega
      have hpc := hpen (l.1 - 1) (List.mem_range.mpr hj_lt)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpc
      rcases hpc with ⟨⟨hg_nn, hg_par⟩, hpen_le⟩
      have hi_eq : (l.1 - 1) + 1 = l.1 := by omega
      rw [hi_eq] at hg_par hpen_le
      have hsum_l :
          sumInt (l.2.map (fun s => nuPA c l.1 s)) =
          ((c.q + 1 : Nat) : Int) * getInt c.ap (l.1 - 1) +
          ((c.b + c.q * l.1 : Nat) : Int) * getInt c.dp (l.1 - 1) +
          ((l.2.filter (fun s => s % 2 == 1)).length : Int) * getInt c.gpp (l.1 - 1) := by
        dsimp only [nuPA]
        rw [sumInt_map_add, sumInt_map_add, sumInt_map_const, hplen,
            sumInt_map_mul_left, sumInt_map_natCast, hpsum, sumInt_map_ite_odd]
        rw [Int.mul_comm (getInt c.dp (l.1 - 1))]
      rw [hsum_l]
      by_cases hg0 : getInt c.gpp (l.1 - 1) = 0
      · rw [hg0] at hpen_le ⊢
        simp only [Int.mul_zero] at hpen_le ⊢
        exact hpen_le
      · have hg0B : (getInt c.gpp (l.1 - 1) == 0) = false := by simp [hg0]
        simp only [hg0B, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hg_par
        have hodd_le : (l.2.filter (fun s => s % 2 == 1)).length ≤ c.q := by
          have hle := odd_count_le_pred_of_even_len_odd_sum l.2
            (by rw [hplen]; omega) (by rw [hpsum]; exact hg_par)
          rw [hplen] at hle; omega
        have hgm := Int.mul_nonneg (by omega : 0 ≤ (c.q : Int) - ((l.2.filter (fun s => s % 2 == 1)).length : Int)) hg_nn
        rw [Int.sub_mul] at hgm
        omega
    have hlines_eval :
        sumInt (B.lines.map (fun l =>
          c.h0 + (l.1 : Int) * c.h1 + ((l.1 * (l.1 - 1) : Nat) : Int) * c.h2)) =
        c.h0 * ((c.q * c.q * (c.q * c.q + c.q + 1) : Nat) : Int) +
        c.h1 * (((c.q * c.q + c.q + 1) * c.b : Nat) : Int) +
        c.h2 * ((c.b * (c.b - 1) : Nat) : Int) := by
      rw [sumInt_map_add, sumInt_map_add, sumInt_map_const, B.lines_len,
          sumInt_map_mul_right, B.lines_m1, sumInt_map_mul_right, B.lines_m2]
      grind
    omega
  rw [h1, h2, h3] at hplanes_nn
  have hcast_eq :
      ((c.q * (c.q * c.q + c.q + 1) : Nat) : Int) * c.ac + c.dc * (((c.q * c.q + c.q + 1) * c.b : Nat) : Int) =
      ((c.q : Int) * c.ac + (c.b : Int) * c.dc) * ((c.q * c.q + c.q + 1 : Nat) : Int) := by
    have hqQ : ((c.q * (c.q * c.q + c.q + 1) : Nat) : Int) = (c.q : Int) * ((c.q * c.q + c.q + 1 : Nat) : Int) :=
      Int.natCast_mul c.q (c.q * c.q + c.q + 1)
    have hQb : (((c.q * c.q + c.q + 1) * c.b : Nat) : Int) = ((c.q * c.q + c.q + 1 : Nat) : Int) * (c.b : Int) :=
      Int.natCast_mul (c.q * c.q + c.q + 1) c.b
    rw [hqQ, hQb]; grind
  omega

/-! ## Section 4: Exact `Option Int` Partition-DP Farkas Checker & Soundness (`q = 5`) -/

def optMin (a b : Option Int) : Option Int :=
  match a, b with
  | none, y => y
  | x, none => x
  | some x, some y => some (if x ≤ y then x else y)

theorem optMin_le_left {a b : Option Int} {v : Int} (ha : a = some v) :
    ∃ m, optMin a b = some m ∧ m ≤ v := by
  subst ha
  cases b with
  | none => exact ⟨v, rfl, Int.le_refl v⟩
  | some y =>
    simp only [optMin]
    by_cases h : v ≤ y
    · simp only [h, ↓reduceIte]; exact ⟨v, rfl, Int.le_refl v⟩
    · simp only [h, ↓reduceIte]; exact ⟨y, rfl, by omega⟩

theorem optMin_le_right {a b : Option Int} {v : Int} (hb : b = some v) :
    ∃ m, optMin a b = some m ∧ m ≤ v := by
  subst hb
  cases a with
  | none => exact ⟨v, rfl, Int.le_refl v⟩
  | some x =>
    simp only [optMin]
    by_cases h : x ≤ v
    · simp only [h, ↓reduceIte]; exact ⟨x, rfl, h⟩
    · simp only [h, ↓reduceIte]; exact ⟨v, rfl, Int.le_refl v⟩

def dpCellAux (prev : List (Option Int)) (r : Nat) (w : List Int) (si : Nat) : Option Int :=
  match w with
  | [] => none
  | wi :: ws =>
    let rest := dpCellAux prev r ws (si + 1)
    if si ≤ r then
      match prev.getD (r - si) none with
      | none => rest
      | some pv => optMin (some (pv + wi)) rest
    else rest

theorem dpCellAux_le (prev : List (Option Int)) (r : Nat) (w : List Int) (si : Nat)
    (k : Nat) (hk : k < w.length) (hle : si + k ≤ r) {pv : Int}
    (hprev : prev.getD (r - (si + k)) none = some pv) :
    ∃ m, dpCellAux prev r w si = some m ∧ m ≤ pv + getInt w k := by
  induction w generalizing si k with
  | nil => cases hk
  | cons wi ws ih =>
    cases k with
    | zero =>
      simp only [Nat.add_zero] at hle hprev
      simp only [dpCellAux, hle, ↓reduceIte, hprev, getInt, List.getD_cons_zero]
      exact optMin_le_left rfl
    | succ k' =>
      have hk' : k' < ws.length := by simp at hk; omega
      have hle' : (si + 1) + k' ≤ r := by omega
      have hprev' : prev.getD (r - ((si + 1) + k')) none = some pv := by
        have : (si + 1) + k' = si + (k' + 1) := by omega
        rw [this]; exact hprev
      obtain ⟨m, hm, hmle⟩ := ih (si + 1) k' hk' hle' hprev'
      simp only [dpCellAux, getInt, List.getD_cons_succ]
      by_cases hsi : si ≤ r
      · simp only [hsi, ↓reduceIte]
        cases prev.getD (r - si) none with
        | none => exact ⟨m, hm, hmle⟩
        | some pv0 =>
          obtain ⟨m', hm', hm'le⟩ := optMin_le_right (a := some (pv0 + wi)) hm
          exact ⟨m', hm', Int.le_trans hm'le hmle⟩
      · simp only [hsi, ↓reduceIte]
        exact ⟨m, hm, hmle⟩

def dpStep (w : List Int) (remMax : Nat) (prev : List (Option Int)) : List (Option Int) :=
  (List.range (remMax + 1)).map (fun r => dpCellAux prev r w 0)

def dpTable (w : List Int) (remMax : Nat) : Nat → List (Option Int)
  | 0 => some 0 :: List.replicate remMax none
  | c + 1 => dpStep w remMax (dpTable w remMax c)

def dpMin (w : List Int) (cnt remMax : Nat) : Option Int :=
  (dpTable w remMax cnt).getD remMax none

theorem getD_map_range {α : Type} (n : Nat) (f : Nat → α) (d : α) {r : Nat} (hr : r < n) :
    ((List.range n).map f).getD r d = f r := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr,
             Option.map_some, Option.getD_some]

theorem dpTable_le_sum (w : List Int) (sMin remMax : Nat) (xs : List Nat)
    (hxs : ∀ x ∈ xs, sMin ≤ x ∧ x - sMin < w.length)
    (hrem : sumNat xs - xs.length * sMin ≤ remMax) :
    ∃ m, (dpTable w remMax xs.length).getD (sumNat xs - xs.length * sMin) none = some m ∧
         m ≤ sumInt (xs.map (fun x => getInt w (x - sMin))) := by
  induction xs with
  | nil =>
    refine ⟨0, ?_, Int.le_refl 0⟩
    simp [dpTable]
  | cons a xs ih =>
    have ha := hxs a (List.mem_cons_self ..)
    have hxs' : ∀ x ∈ xs, sMin ≤ x ∧ x - sMin < w.length :=
      fun x hx => hxs x (List.mem_cons_of_mem a hx)
    have hsum_ge : xs.length * sMin ≤ sumNat xs := by
      clear ih hrem ha hxs
      induction xs with
      | nil => simp
      | cons b ys ihy =>
        simp only [List.length_cons, sumNat_cons]
        have hb := (hxs' b (List.mem_cons_self ..)).1
        have hys := ihy (fun y hy => hxs' y (List.mem_cons_of_mem b hy))
        have hmul : (ys.length + 1) * sMin = ys.length * sMin + sMin := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
    have hrem_eq : sumNat (a :: xs) - (a :: xs).length * sMin =
        (a - sMin) + (sumNat xs - xs.length * sMin) := by
      simp only [sumNat_cons, List.length_cons]
      have hmul : (xs.length + 1) * sMin = xs.length * sMin + sMin := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    have hrem' : sumNat xs - xs.length * sMin ≤ remMax := by omega
    obtain ⟨pv, hpv, hpv_le⟩ := ih hxs' hrem'
    simp only [List.length_cons, dpTable, dpStep]
    have hlt : sumNat (a :: xs) - (xs.length + 1) * sMin < remMax + 1 := by
      simp only [List.length_cons] at hrem; omega
    rw [getD_map_range (remMax + 1) _ none hlt]
    have hsub : sumNat (a :: xs) - (xs.length + 1) * sMin - (0 + (a - sMin)) =
        sumNat xs - xs.length * sMin := by
      simp only [List.length_cons] at hrem_eq; omega
    have hprev : (dpTable w remMax xs.length).getD
        (sumNat (a :: xs) - (xs.length + 1) * sMin - (0 + (a - sMin))) none = some pv := by
      rw [hsub]; exact hpv
    obtain ⟨m, hm, hmle⟩ := dpCellAux_le (dpTable w remMax xs.length)
      (sumNat (a :: xs) - (xs.length + 1) * sMin) w 0 (a - sMin) ha.2
      (by simp only [List.length_cons] at hrem_eq; omega) hprev
    refine ⟨m, hm, ?_⟩
    simp only [List.map_cons, sumInt_cons]
    omega

structure DPCert where
  q : Nat
  b : Nat
  l0 : Int
  gsq : Int
  h0 : Int
  h1 : Int
  h2 : Int
  mu : List Int
  nu : List (List Int)
  inner : List (Int × Int × Int × Int × Int)

def checkDPCert (c : DPCert) : Bool :=
  let q := c.q
  let b := c.b
  let sMin := 2 * q - 1
  let sHi := b - (q - 1) * sMin
  let nS := sHi - sMin + 1
  let Q2 := q * q + q + 1
  let classOk :=
    match dpMin (c.mu.map (fun x => -x)) q (b - q * sMin) with
    | none => true
    | some v => decide (0 ≤ c.l0 + v)
  let penOk := (List.range q).all (fun j =>
    let i := j + 1
    let row := c.nu.getD j []
    decide (row.length = nS) &&
    match dpMin (row.map (fun x => -x)) (q + 1) (b + q * i - (q + 1) * sMin) with
    | none => true
    | some v => decide (0 ≤ c.h0 + (i : Int) * c.h1 + ((i * (i - 1) : Nat) : Int) * c.h2 + v))
  let planeOk := (List.range nS).all (fun si =>
    let s := sMin + si
    let row := c.inner.getD si (0, 0, 0, 0, 0)
    checkInnerRow q b s (fun i => getInt (c.nu.getD (i - 1) []) si) row &&
    decide (0 ≤ getInt c.mu si + c.gsq * ((s * (s - 1) : Nat) : Int) + innerDualVal q s row))
  let exactRhs : Int :=
    c.l0 * (Q2 : Int) +
    c.gsq * (((q + 1) * b * (b - 1) : Nat) : Int) +
    c.h0 * ((q * q * Q2 : Nat) : Int) +
    c.h1 * ((Q2 * b : Nat) : Int) +
    c.h2 * ((b * (b - 1) : Nat) : Int)
  decide (3 ≤ q) &&
  decide (q % 2 = 1) &&
  decide (q * sMin ≤ b) &&
  decide (sHi ≤ q * q) &&
  decide (c.mu.length = nS) &&
  classOk &&
  penOk &&
  planeOk &&
  decide (exactRhs < 0)

theorem getInt_map_neg (xs : List Int) (k : Nat) :
    getInt (xs.map (fun x => -x)) k = -(getInt xs k) := by
  induction xs generalizing k with
  | nil => simp [getInt]
  | cons a xs ih =>
    cases k with
    | zero => simp [getInt]
    | succ k' => simpa [getInt] using ih k'

theorem checkDPCert_sound (c : DPCert) (hcert : checkDPCert c = true) :
    ¬ Nonempty (OddAffine3DBlocker c.q c.b) := by
  intro ⟨B⟩
  simp only [checkDPCert, Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨⟨hq3, hqodd⟩, hbm⟩, hsHi_le⟩, hmu_len⟩, hclass⟩, hpen⟩, hplane⟩, hrhs⟩
  rw [list_all_iff] at hpen hplane
  -- Step 1: Every plane contributes >= 0
  have hplanes_nn : 0 ≤ sumInt (B.planes.map (fun p =>
      getInt c.mu (p.1 - (2 * c.q - 1)) + c.gsq * ((p.1 * (p.1 - 1) : Nat) : Int) +
      sumInt ((List.range c.q).map (fun j => getInt (c.nu.getD j []) (p.1 - (2 * c.q - 1)) * (p.2 (j + 1) : Int))))) := by
    apply sumInt_map_nonneg
    intro p hp
    have hjbs := B.jbs p hp
    have hup := B.plane_size_upper p hp
    have hsi_lt : p.1 - (2 * c.q - 1) < (c.b - (c.q - 1) * (2 * c.q - 1)) - (2 * c.q - 1) + 1 := by omega
    have hpchk := hplane (p.1 - (2 * c.q - 1)) (List.mem_range.mpr hsi_lt)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpchk
    have hs_eq : (2 * c.q - 1) + (p.1 - (2 * c.q - 1)) = p.1 := by omega
    rw [hs_eq] at hpchk
    have hdu := innerDual_le_plane_sum B p hp (fun i => getInt (c.nu.getD (i - 1) []) (p.1 - (2 * c.q - 1)))
      (c.inner.getD (p.1 - (2 * c.q - 1)) (0, 0, 0, 0, 0)) hpchk.1
    have hsame :
        sumInt ((List.range c.q).map (fun j => getInt (c.nu.getD (j + 1 - 1) []) (p.1 - (2 * c.q - 1)) * (p.2 (j + 1) : Int))) =
        sumInt ((List.range c.q).map (fun j => getInt (c.nu.getD j []) (p.1 - (2 * c.q - 1)) * (p.2 (j + 1) : Int))) := by
      apply sumInt_map_eq; intro j _; rw [Nat.add_sub_cancel]
    rw [hsame] at hdu
    omega
  -- Step 2: Split plane sum
  have hsplit :
      sumInt (B.planes.map (fun p =>
        getInt c.mu (p.1 - (2 * c.q - 1)) + c.gsq * ((p.1 * (p.1 - 1) : Nat) : Int) +
        sumInt ((List.range c.q).map (fun j => getInt (c.nu.getD j []) (p.1 - (2 * c.q - 1)) * (p.2 (j + 1) : Int))))) =
      sumInt (B.planes.map (fun p => getInt c.mu (p.1 - (2 * c.q - 1)))) +
      c.gsq * sumInt (B.planes.map (fun p => ((p.1 * (p.1 - 1) : Nat) : Int))) +
      sumInt (B.planes.map (fun p =>
        sumInt ((List.range c.q).map (fun j => getInt (c.nu.getD j []) (p.1 - (2 * c.q - 1)) * (p.2 (j + 1) : Int))))) := by
    rw [← sumInt_map_mul_left, ← sumInt_map_add, ← sumInt_map_add]
  rw [hsplit, B.planes_m2] at hplanes_nn
  -- Step 3: Upper bound sum_pi mu(s) <= l0 * Q2 via plane_class_coupling + dpTable_le_sum
  have hmu_le : sumInt (B.planes.map (fun p => getInt c.mu (p.1 - (2 * c.q - 1)))) ≤
      c.l0 * ((c.q * c.q + c.q + 1 : Nat) : Int) := by
    rw [B.plane_class_coupling (fun s => getInt c.mu (s - (2 * c.q - 1)))]
    have hle := sumInt_map_le B.parClasses
      (fun C => sumInt (C.map (fun s => getInt c.mu (s - (2 * c.q - 1)))))
      (fun _ => c.l0) (by
        intro C hC
        have hClen := B.parClass_len C hC
        have hCsum := B.parClass_sum C hC
        have hCmem : ∀ s ∈ C, 2 * c.q - 1 ≤ s ∧ s - (2 * c.q - 1) < (c.mu.map (fun x => -x)).length := by
          intro s hs
          have hj := B.parClass_jbs C hC s hs
          have hup := mem_add_tail_le_sumNat C (2 * c.q - 1) (fun y hy => (B.parClass_jbs C hC y hy).1) hs
          rw [hClen, hCsum] at hup
          rw [List.length_map, hmu_len]; omega
        obtain ⟨m, hm, hmle⟩ := dpTable_le_sum (c.mu.map (fun x => -x)) (2 * c.q - 1) (c.b - c.q * (2 * c.q - 1)) C hCmem
          (by rw [hClen, hCsum]; exact Nat.le_refl _)
        rw [hClen, hCsum] at hm
        have hdp : dpMin (c.mu.map (fun x => -x)) c.q (c.b - c.q * (2 * c.q - 1)) = some m := hm
        rw [hdp] at hclass
        simp only [decide_eq_true_eq] at hclass
        have hneg : sumInt (C.map (fun s => getInt (c.mu.map (fun x => -x)) (s - (2 * c.q - 1)))) =
            -(sumInt (C.map (fun s => getInt c.mu (s - (2 * c.q - 1))))) := by
          have : sumInt (C.map (fun s => getInt (c.mu.map (fun x => -x)) (s - (2 * c.q - 1)))) =
                 sumInt (C.map (fun s => (-1 : Int) * getInt c.mu (s - (2 * c.q - 1)))) := by
            apply sumInt_map_eq; intro s _; rw [getInt_map_neg]; omega
          rw [this, sumInt_map_mul_left]; omega
        rw [hneg] at hmle; omega)
    rw [sumInt_map_const, B.parClasses_len] at hle
    have : ((c.q * c.q + c.q + 1 : Nat) : Int) * c.l0 = c.l0 * ((c.q * c.q + c.q + 1 : Nat) : Int) := Int.mul_comm _ _
    omega
  -- Step 4: Upper bound flag sum via flag_coupling + dpTable_le_sum
  have hnu_le :
      sumInt (B.planes.map (fun p =>
        sumInt ((List.range c.q).map (fun j => getInt (c.nu.getD j []) (p.1 - (2 * c.q - 1)) * (p.2 (j + 1) : Int))))) ≤
      c.h0 * ((c.q * c.q * (c.q * c.q + c.q + 1) : Nat) : Int) +
      c.h1 * (((c.q * c.q + c.q + 1) * c.b : Nat) : Int) +
      c.h2 * ((c.b * (c.b - 1) : Nat) : Int) := by
    have hrew :
        sumInt (B.planes.map (fun p =>
          sumInt ((List.range c.q).map (fun j => getInt (c.nu.getD j []) (p.1 - (2 * c.q - 1)) * (p.2 (j + 1) : Int))))) =
        sumInt (B.planes.map (fun p =>
          sumInt ((List.range c.q).map (fun j => getInt (c.nu.getD (j + 1 - 1) []) (p.1 - (2 * c.q - 1)) * (p.2 (j + 1) : Int))))) := by
      apply sumInt_map_eq; intro p _; apply sumInt_map_eq; intro j _; rw [Nat.add_sub_cancel]
    rw [hrew, B.flag_coupling (fun i s => getInt (c.nu.getD (i - 1) []) (s - (2 * c.q - 1)))]
    have hline_le :
        sumInt (B.lines.map (fun l => sumInt (l.2.map (fun s => getInt (c.nu.getD (l.1 - 1) []) (s - (2 * c.q - 1)))))) ≤
        sumInt (B.lines.map (fun l =>
          c.h0 + (l.1 : Int) * c.h1 + ((l.1 * (l.1 - 1) : Nat) : Int) * c.h2)) := by
      apply sumInt_map_le
      intro l hl
      have hrange := B.line_occ_range l hl
      have hplen := B.line_pencil_len l hl
      have hpsum := B.line_pencil_sum l hl
      have hj_lt : l.1 - 1 < c.q := by omega
      have hpc := hpen (l.1 - 1) (List.mem_range.mpr hj_lt)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpc
      rcases hpc with ⟨hrow_len, hdp_ok⟩
      have hi_eq : (l.1 - 1) + 1 = l.1 := by omega
      rw [hi_eq] at hdp_ok
      have hPmem : ∀ s ∈ l.2, 2 * c.q - 1 ≤ s ∧ s - (2 * c.q - 1) < ((c.nu.getD (l.1 - 1) []).map (fun x => -x)).length := by
        intro s hs
        have hj := B.line_pencil_jbs l hl s hs
        have hup := B.pencil_size_upper l hl s hs
        rw [List.length_map, hrow_len]; omega
      obtain ⟨m, hm, hmle⟩ := dpTable_le_sum ((c.nu.getD (l.1 - 1) []).map (fun x => -x)) (2 * c.q - 1)
        (c.b + c.q * l.1 - (c.q + 1) * (2 * c.q - 1)) l.2 hPmem
        (by rw [hplen, hpsum]; exact Nat.le_refl _)
      rw [hplen, hpsum] at hm
      have hdp : dpMin ((c.nu.getD (l.1 - 1) []).map (fun x => -x)) (c.q + 1)
          (c.b + c.q * l.1 - (c.q + 1) * (2 * c.q - 1)) = some m := hm
      rw [hdp] at hdp_ok
      simp only [decide_eq_true_eq] at hdp_ok
      have hneg : sumInt (l.2.map (fun s => getInt ((c.nu.getD (l.1 - 1) []).map (fun x => -x)) (s - (2 * c.q - 1)))) =
          -(sumInt (l.2.map (fun s => getInt (c.nu.getD (l.1 - 1) []) (s - (2 * c.q - 1))))) := by
        have : sumInt (l.2.map (fun s => getInt ((c.nu.getD (l.1 - 1) []).map (fun x => -x)) (s - (2 * c.q - 1)))) =
               sumInt (l.2.map (fun s => (-1 : Int) * getInt (c.nu.getD (l.1 - 1) []) (s - (2 * c.q - 1)))) := by
          apply sumInt_map_eq; intro s _; rw [getInt_map_neg]; omega
        rw [this, sumInt_map_mul_left]; omega
      rw [hneg] at hmle; omega
    have hlines_eval :
        sumInt (B.lines.map (fun l =>
          c.h0 + (l.1 : Int) * c.h1 + ((l.1 * (l.1 - 1) : Nat) : Int) * c.h2)) =
        c.h0 * ((c.q * c.q * (c.q * c.q + c.q + 1) : Nat) : Int) +
        c.h1 * (((c.q * c.q + c.q + 1) * c.b : Nat) : Int) +
        c.h2 * ((c.b * (c.b - 1) : Nat) : Int) := by
      rw [sumInt_map_add, sumInt_map_add, sumInt_map_const, B.lines_len,
          sumInt_map_mul_right, B.lines_m1, sumInt_map_mul_right, B.lines_m2]
      grind
    omega
  omega

/-! ## Section 5: Certified Finite World Records (`q = 5, 7, 9, 11, 13, 17, 19, 23, 25`) -/

def cert_dp_q5 : DPCert := {
  q := 5,
  b := 52,
  l0 := 1000050,
  gsq := -31150,
  h0 := -492908,
  h1 := 1000000,
  h2 := -289150,
  mu := [0, 142860, 285730, 428562, 571398, 714320, 857070, 999912],
  nu := [
    [79000, 83835, 107252, 112086, -1000000, -1000000, -1000000, -1000000],
    [-44073, 105080, 254233, 403387, 552540, 701693, 850847, 1000000],
    [68402, 93544, 118685, 143827, -460462, -186273, 145064, 279328],
    [416427, 49226, -299392, -231021, -977975, -673049, -471884, -306884],
    [1000000, -27874, -1000000, -1000000, -1000000, -758636, -1000000, -758636]
  ],
  inner := [
    (437622, -358622, 117774, 0, 0),
    (29809, 54026, -16391, 0, 0),
    (-322258, 429510, -141265, 0, 0),
    (-403398, 515482, -166537, 108893, 0),
    (4065010, -2003979, 247744, 0, 0),
    (3681189, -1690345, 200595, 0, 0),
    (2528915, -883451, 44417, 0, 0),
    (2844724, -989592, 67230, 0, 0)
  ]
}

/-- `AG(3, 5)` parity-DP Farkas bound (matching Bronder Dec 2026): no blocker of size 52 (`r_5 <= 72`). -/
theorem ag3_5_le_72 : ¬ Nonempty (OddAffine3DBlocker 5 52) :=
  checkDPCert_sound cert_dp_q5 (by decide)


def cert_pa_q7 : PACert := {
  q := 7,
  b := 101,
  gsq := -5776948,
  h0 := -36327031,
  h1 := -10000000,
  h2 := 2245883,
  ac := -569375500,
  dc := 144182210,
  ap := [190487, -34494060, -29607042, -18739759, -3620836, 18637470, 36000000],
  dp := [-443065, 1898723, 1508234, 779392, -91491, -1245107, -2000000],
  gpp := [0, 823429, 0, 0, 0, 0, 0],
  inner := [
    (253626, -5822985, 1202554, 0, 0),
    (-2818670, -3193753, 647117, 0, 0),
    (-6641683, 186195, -150073, 0, 26706),
    (-9608930, 2710377, -666251, 0, 0),
    (-12239195, 4897577, -1070101, 0, 0),
    (25647892, -14605278, 1622809, 0, 0),
    (41405674, -21937819, 2437535, 0, 0),
    (18686334, -8363264, 760297, 0, 0),
    (26047206, -10914560, 992233, 0, 0),
    (10153792, -2274470, -220754, 0, 0),
    (22135031, -6232684, 165163, 0, 0)
  ]
}

/-- World record `AG(3, 7)`: no blocker of size 101 (`r_7(AG(3, 7)) <= 241`). -/
theorem ag3_7_le_241 : ¬ Nonempty (OddAffine3DBlocker 7 101) :=
  checkPACert_sound cert_pa_q7 (by decide)


def cert_pa_q9 : PACert := {
  q := 9,
  b := 166,
  gsq := -6301127,
  h0 := -47873092,
  h1 := -10000000,
  h2 := 1658495,
  ac := -1115802899,
  dc := 204983459,
  ap := [-43687, -32557638, -32900418, -27015275, -18104305, -5100144, 11880397, 20620864, 36153846],
  dp := [-331877, 1418588, 1352756, 1000899, 551373, -58606, -729347, -1020695, -1538462],
  gpp := [71353, 0, 0, 0, 0, 0, 0, 0, 0],
  inner := [
    (-1421395, -4192877, 682740, 0, 0),
    (-3932448, -2085034, 272790, 0, 0),
    (-6428981, 150984, -216297, 0, 0),
    (-8885097, 2203870, -606713, 0, 0),
    (-11014166, 4072415, -967395, 0, 0),
    (-13405921, 6060931, -1319443, 0, 0),
    (10993042, -5958085, 496507, 0, 0),
    (15345202, -7558215, 629851, 0, 0),
    (20504312, -9598500, 799875, 0, 0),
    (18543248, -7701199, 592400, 0, 0),
    (25000320, -10447915, 819874, 0, 0),
    (23066476, -8562011, 610186, 0, 0),
    (15571090, -3303085, -191753, 0, 0),
    (14106630, -1693114, -360209, 0, 0)
  ]
}

/-- World record `AG(3, 9)`: no blocker of size 166 (`r_9(AG(3, 9)) <= 562`). -/
theorem ag3_9_le_562 : ¬ Nonempty (OddAffine3DBlocker 9 166) :=
  checkPACert_sound cert_pa_q9 (by decide)


def cert_pa_q11 : PACert := {
  q := 11,
  b := 247,
  gsq := -6568144,
  h0 := -60089223,
  h1 := -10000000,
  h2 := 1318994,
  ac := -1890166243,
  dc := 266644147,
  ap := [-71525, -32241046, -32633739, -29243880, -23525609, -13563470, 2027231, 8253678, 12305011, 23089216, 36250000],
  dp := [-268337, 1124712, 1105105, 916375, 657609, 262754, -305612, -493343, -586075, -910618, -1250000],
  gpp := [0, 626703, 0, 0, 0, 0, 0, 0, 0, 603661, 0],
  inner := [
    (-2560173, -3146441, 428827, 0, 0),
    (-3966294, -2008652, 243106, 0, 0),
    (-6243105, -171, -187802, 0, 0),
    (-8093587, 1581974, -490814, 0, 0),
    (-10040519, 3260569, -813116, 0, 0),
    (-12062872, 5014569, -1146974, 0, 0),
    (-13543236, 6226596, -1322076, 0, 0),
    (22142824, -12399798, 953831, 0, 0),
    (29215675, -15277976, 1171291, 0, 0),
    (23003390, -11612786, 861248, 0, 0),
    (21138619, -9631402, 687957, 0, 0),
    (20353778, -8917863, 615843, 0, 0),
    (21373387, -8502983, 566866, 0, 0),
    (18207282, -6497367, 393307, 0, 0),
    (19004835, -5923845, 296716, 0, 0),
    (11879838, -1553613, -262013, 0, 0),
    (12172410, -690522, -395695, 0, 0)
  ]
}

/-- World record `AG(3, 11)`: no blocker of size 247 (`r_11(AG(3, 11)) <= 1083`). -/
theorem ag3_11_le_1083 : ¬ Nonempty (OddAffine3DBlocker 11 247) :=
  checkPACert_sound cert_pa_q11 (by decide)


def cert_pa_q13 : PACert := {
  q := 13,
  b := 344,
  gsq := -6741069,
  h0 := -70007958,
  h1 := -10000000,
  h2 := 1091094,
  ac := -2795125151,
  dc := 324602167,
  ap := [-18709, -30749366, -33624381, -31685345, -27717670, -22495081, -14214755, -2040534, -1598095, 6826199, 15918560, 25661349, 36042554],
  dp := [-226848, 926122, 985065, 875454, 708707, 515772, 240976, -134686, -128148, -353115, -580796, -810485, -1041702],
  gpp := [95254, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  inner := [
    (-2992807, -2601897, 300112, 0, 0),
    (-4731636, -1185121, 45714, 0, 0),
    (-5496127, -552224, -39685, 0, 0),
    (-8056521, 1686068, -518692, 0, 0),
    (-8007341, 1505294, -367481, 0, 0),
    (-9854332, 3030183, -640678, 0, 0),
    (-11103049, 4147306, -836039, 0, 0),
    (-14021860, 6744015, -1385419, 0, 0),
    (23187928, -12522465, 834831, 0, 0),
    (12275566, -6152951, 384559, 0, 0),
    (15267590, -7254766, 453423, 0, 0),
    (12662354, -5350393, 314729, 0, 0),
    (21008440, -9323862, 578216, 0, 0),
    (14363396, -5251831, 291768, 0, 0),
    (19018738, -7242170, 417497, 0, 0),
    (18131762, -6259410, 341286, 0, 0),
    (15816242, -4419157, 121854, 0, 0),
    (12178048, -1784516, -230629, 0, 0),
    (8579684, 827366, -580268, 0, 0),
    (11635499, -545662, -272088, 0, 0)
  ]
}

/-- World record `AG(3, 13)`: no blocker of size 344 (`r_13(AG(3, 13)) <= 1852`). -/
theorem ag3_13_le_1852 : ¬ Nonempty (OddAffine3DBlocker 13 344) :=
  checkPACert_sound cert_pa_q13 (by decide)


def cert_pa_q17 : PACert := {
  q := 17,
  b := 587,
  gsq := -6412018,
  h0 := -94589648,
  h1 := -10000000,
  h2 := 845684,
  ac := -4530008103,
  dc := 406365561,
  ap := [-285621, -29546597, -32660938, -32529394, -30520740, -27727837, -22615211, -14909046, -9121179, 1900884, -5017608, 6772604, 6915768, 14726348, 20305524, 26932294, 35108544],
  dp := [-164650, 663225, 734139, 702408, 627525, 535221, 393771, 195202, 17096, -201710, -27452, -284281, -268746, -419091, -513653, -635013, -760865],
  gpp := [0, 416297, 0, 59393, 0, 65543, 0, 0, 0, 0, 0, 0, 0, 0, 0, 533479, 0],
  inner := [
    (-3860084, -1859069, 167148, 0, 0),
    (-4578626, -1305134, 95970, 0, 0),
    (-6321189, 272818, -252144, 0, 0),
    (-6517964, 304943, -177056, 0, 0),
    (-7448059, 1070388, -299142, 0, 0),
    (-9977116, 3434762, -848471, 0, 0),
    (-11039851, 4332846, -998034, 0, 0),
    (-10401167, 3529546, -692536, 0, 0),
    (-11447219, 4410948, -833948, 0, 0),
    (-12784254, 5583293, -1048098, 0, 0),
    (-14811749, 7446138, -1436605, 0, 0),
    (9835927, -5368749, 268437, 0, 0),
    (12247335, -6069742, 303487, 0, 0),
    (14013887, -6869544, 343477, 0, 0),
    (16824397, -7780591, 389030, 0, 0),
    (12365235, -5290442, 251926, 0, 0),
    (14583907, -5888496, 280405, 0, 0),
    (14813933, -5875640, 276000, 0, 0),
    (15992765, -5923982, 274687, 0, 0),
    (13976831, -4725028, 207164, 0, 0),
    (15045467, -4715032, 202611, 0, 0),
    (8533037, -829774, -302968, 0, 0),
    (8256177, -23856, -430695, 0, 0),
    (8203135, 23905, -328471, 0, 0),
    (2249757, 4204254, -992370, 0, 0),
    (3378774, 3552320, -781482, 0, 0),
    (8776357, 967288, -355479, 0, 0)
  ]
}

/-- World record `AG(3, 17)`: no blocker of size 587 (`r_17(AG(3, 17)) <= 4325`). -/
theorem ag3_17_le_4325 : ¬ Nonempty (OddAffine3DBlocker 17 587) :=
  checkPACert_sound cert_pa_q17 (by decide)


def cert_pa_q19 : PACert := {
  q := 19,
  b := 732,
  gsq := -6506086,
  h0 := -106203496,
  h1 := -10000000,
  h2 := 750434,
  ac := -5791606451,
  dc := 460855467,
  ap := [-456894, -28770078, -33131568, -33339048, -31939898, -29655075, -25176331, -18107663, -7980893, -6887561, -11097311, -1700386, 1800941, 5907426, 12084333, 15648710, 21857838, 28345349, 35517241],
  dp := [-144593, 585323, 672915, 655424, 601696, 531218, 414845, 246577, 19319, -47158, 93826, -125752, -178802, -241022, -334611, -385207, -482695, -580520, -689655],
  gpp := [80157, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  inner := [
    (-4074399, -1652378, 132952, 0, 0),
    (-5214207, -737221, -22490, 0, 0),
    (-6416961, 401097, -279427, 0, 0),
    (-6702120, 461506, -202231, 0, 0),
    (-7291812, 986762, -287626, 0, 0),
    (-9653391, 3123591, -764422, 0, 0),
    (-10619972, 4025736, -942245, 0, 0),
    (-10151198, 3332212, -661403, 0, 0),
    (-10865486, 3982064, -767564, 0, 0),
    (-12033974, 4925802, -917362, 0, 0),
    (-14138565, 6965957, -1377314, 0, 0),
    (-15010129, 7612771, -1443308, 0, 0),
    (9950655, -5258998, 239045, 0, 0),
    (11699618, -5868524, 266751, 0, 0),
    (13595155, -6554827, 297947, 0, 0),
    (15653640, -7326483, 333022, 0, 0),
    (16434237, -7426382, 335284, 0, 0),
    (15935758, -6854147, 304950, 0, 0),
    (14822665, -5959079, 259090, 0, 0),
    (15030726, -5758061, 246703, 0, 0),
    (14611251, -5227408, 218449, 0, 0),
    (14207560, -4705062, 190610, 0, 0),
    (12092245, -3165753, 1620, 0, 0),
    (12367418, -3044580, 35522, 0, 0),
    (6267423, 865104, -531503, 0, 0),
    (3420918, 2842872, -793357, 0, 0),
    (575983, 4819743, -1055099, 0, 0),
    (5297288, 2298122, -601469, 0, 0),
    (2918887, 3996655, -818140, 0, 0),
    (7078178, 1809104, -417583, 0, 0)
  ]
}

/-- World record `AG(3, 19)`: no blocker of size 732 (`r_19(AG(3, 19)) <= 6126`). -/
theorem ag3_19_le_6126 : ¬ Nonempty (OddAffine3DBlocker 19 732) :=
  checkPACert_sound cert_pa_q19 (by decide)


def cert_pa_q23 : PACert := {
  q := 23,
  b := 1070,
  gsq := -6497619,
  h0 := -135840796,
  h1 := -10000000,
  h2 := 626304,
  ac := -8373110043,
  dc := 557244603,
  ap := [-1047458, -28414703, -32926978, -33616900, -32879600, -31388706, -28018909, -22488224, -17669175, -3607042, -1550804, -685600, 433701, -3005537, -3634440, 5679944, 8215842, 10144050, 14862892, 19159843, 24268424, 29568740, 35051860],
  dp := [-111907, 472549, 551505, 549466, 519658, 477050, 400420, 286243, 170426, -71465, -105615, -116430, -130421, -87431, -47414, -195999, -227698, -251801, -310786, -364498, -428355, -492474, -556708],
  gpp := [70077, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  inner := [
    (-4699001, -1314425, 88796, 0, 0),
    (-5616292, -578897, -34132, 0, 0),
    (-5980171, -256839, -82627, 0, 0),
    (-6850694, 431700, -191317, 0, 0),
    (-7299175, 838351, -257698, 0, 0),
    (-7625490, 982682, -220317, 0, 0),
    (-8686324, 2001686, -444127, 0, 0),
    (-8810316, 1943694, -352275, 0, 0),
    (-10147019, 3238567, -642813, 0, 0),
    (-11096829, 4006393, -764718, 0, 0),
    (-11687682, 4555416, -854827, 0, 0),
    (-11333074, 4018824, -638064, 0, 0),
    (-13315810, 5959730, -1081419, 0, 0),
    (-14944572, 7406502, -1369109, 0, 0),
    (16682930, -8963311, 354690, 0, 0),
    (10185031, -5328333, 204936, 0, 0),
    (15659416, -7934253, 309938, 0, 0),
    (8405293, -3905632, 144653, 0, 0),
    (14817718, -7000054, 269137, 0, 0),
    (10670805, -4591232, 170046, 0, 0),
    (11882754, -4975151, 184265, 0, 0),
    (10234731, -3868770, 138170, 0, 0),
    (13435044, -5288557, 194075, 0, 0),
    (12355549, -4478403, 159943, 0, 0),
    (12829830, -4477742, 158416, 0, 0),
    (12469043, -4042039, 139381, 0, 0),
    (12257732, -3684204, 123476, 0, 0),
    (10864275, -2631007, 3282, 0, 0),
    (4739094, 1226484, -555344, 0, 0),
    (7742103, -323479, -270611, 0, 0),
    (-302338, 4674361, -1009956, 0, 0),
    (4673669, 1953823, -541147, 0, 0),
    (3139418, 3092492, -676416, 0, 0),
    (-467980, 5141505, -904716, 0, 0),
    (2334816, 4026778, -735852, 0, 0),
    (5638940, 2296536, -421429, 0, 0)
  ]
}

/-- World record `AG(3, 23)`: no blocker of size 1070 (`r_23(AG(3, 23)) <= 11096`). -/
theorem ag3_23_le_11096 : ¬ Nonempty (OddAffine3DBlocker 23 1070) :=
  checkPACert_sound cert_pa_q23 (by decide)


def cert_pa_q25 : PACert := {
  q := 25,
  b := 1263,
  gsq := -6514013,
  h0 := -151218854,
  h1 := -10000000,
  h2 := 580072,
  ac := -9878546873,
  dc := 607342137,
  ap := [-1176697, -28835797, -32673241, -33618122, -32983368, -31759946, -28866027, -24071197, -17115272, -13055918, -2479028, -8575263, -1058411, -32737, 1236873, -4377103, -629047, 4751549, 8164221, 11917332, 15944521, 20094930, 25219300, 30001465, 34992913],
  dp := [-101417, 435927, 502067, 504751, 481232, 447234, 385021, 291945, 165015, 62366, -86448, -16376, -102777, -114566, -129159, -34996, -87136, -169558, -208784, -251923, -297621, -349941, -404820, -456821, -510059],
  gpp := [0, 291955, 0, 73488, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 349941, 0, 0, 0],
  inner := [
    (-4960325, -1185963, 74349, 0, 0),
    (-5374829, -872743, 40434, 0, 0),
    (-6651963, 302999, -220811, 0, 0),
    (-6752510, 302129, -168675, 0, 0),
    (-8247933, 1696135, -484028, 0, 0),
    (-7458470, 805255, -194721, 0, 0),
    (-9740810, 2986178, -712881, 0, 0),
    (-8543584, 1687535, -315932, 0, 0),
    (-11132694, 4175228, -908070, 0, 0),
    (-9671994, 2613111, -443328, 0, 0),
    (-12431301, 5271001, -1072166, 0, 0),
    (-12077218, 4815501, -893859, 0, 0),
    (-13647070, 6283936, -1208650, 0, 0),
    (-12987282, 5522731, -952267, 0, 0),
    (-14791209, 7225234, -1321254, 0, 0),
    (8143531, -4708148, 168148, 0, 0),
    (15743821, -8278224, 302020, 0, 0),
    (10711933, -5587840, 199566, 0, 0),
    (14938951, -7404811, 266969, 0, 0),
    (8521497, -3994884, 137755, 0, 0),
    (14251575, -6592495, 234268, 0, 0),
    (10638041, -4639455, 159981, 0, 0),
    (13641737, -5820499, 203118, 0, 0),
    (12215333, -5003653, 171460, 0, 0),
    (13084657, -5075937, 173023, 0, 0),
    (11753189, -4308458, 143264, 0, 0),
    (12564145, -4350390, 143659, 0, 0),
    (11309091, -3622646, 115428, 0, 0),
    (12069155, -3638115, 114806, 0, 0),
    (9259245, -1986195, -60173, 0, 0),
    (9496121, -1694840, -106025, 0, 0),
    (555177, 3591488, -849895, 0, 0),
    (6577333, 455560, -361104, 0, 0),
    (3630699, 2197025, -557266, 0, 0),
    (3690097, 2588212, -614211, 0, 0),
    (825811, 4283356, -805226, 0, 0),
    (787335, 4729597, -868288, 0, 0),
    (2150257, 3922730, -670896, 0, 0),
    (5792869, 2186556, -392095, 0, 0)
  ]
}

/-- World record `AG(3, 25)`: no blocker of size 1263 (`r_25(AG(3, 25)) <= 14361`). -/
theorem ag3_25_le_14361 : ¬ Nonempty (OddAffine3DBlocker 25 1263) :=
  checkPACert_sound cert_pa_q25 (by decide)

end AG3Q
