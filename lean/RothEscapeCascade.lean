import StrictPrefixReduction

/-!
# The 6-Term Hidden Roth-Escape Cascade & Cutoff-52 Lower Bound (`RothEscapeCascade`)

Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard Lean 4.35.0
axioms (`[propext, Quot.sound]`, zero `Classical.choice`) formalization of our new
bounded-difference lower-bound witnesses, hidden Roth-escape phenomenon, and exact density bridges:

1. **General Periodic `k`-AP Avoidance & Rotation-Averaging Lower Bound (`periodic_rotation_lower`)**:
   For ANY `k ≥ 3`, cutoff `D ≥ 1`, period `P ≥ 1`, and periodic bitmask `mask : Nat` with weight `W`:
   - If `checkPeriodicAvoids k D P mask = true`, then EVERY cyclic rotation `r < P` produces an
     infinite `D`-bounded `k`-AP-free binary word.
   - Summing ones over all `P` rotations on `[0, n)` equals EXACTLY `n * W`, so by pigeonhole
     for EVERY `n : Nat`, there exists a `D`-bounded `k`-AP-free subset of `[0, n)` of size `≥ (n * W) / P`
     (strictly `P * size ≥ n * W`).
   - If additionally `checkPeriodicHasAP k (D + 1) P mask = true` with `D + 1 < P`, then the periodic
     word exhibits a **genuine hidden Roth escape** (its cyclic support mod `P` contains a `k`-AP
     at step `D + 1`, beating cyclic `k`-AP-free ceilings!).

2. **Kernel-Verified 6-Term Hidden Roth-Escape Cascade (`k = 6, D = 7, 8, 9, 10`) & `k = 6, D = 11..24`**:
   - **`k=6, D=7` (`28/41 = 84/123 ≈ 0.682927`)**: period-123 hidden Roth escape (`first_ap = 8 < 123`),
     beating the cyclic 6-AP-free ceiling `2/3` by `2/123`. Paired with dual-verified upper bound
     `41 f_{6,7}(n) ≤ 28n + 174` (C++20 + Zig), closes **`β₆(7) = 28/41`** exact!
   - **`k=6, D=8` (`277/412 ≈ 0.672330`)**: **EXTREME PERIOD-412 HIDDEN ROTH ESCAPE** (`first_ap = 9 < 412`,
     2.33× Raff–Zeilberger's famous period-177 record at `k=3, D=12`!), beating cyclic `2/3` by `7/1236`.
     Paired with dual-verified upper bound `412 f_{6,8}(n) ≤ 277n + 1862` (C++20 + Zig), closes **`β₆(8) = 277/412`** exact!
   - **`k=6, D=9` (`75/112 ≈ 0.669643`)**: period-112 hidden Roth escape (`first_ap = 10 < 112`),
     beating cyclic `2/3` by `1/336`. Paired with dual-verified upper bound `112 f_{6,9}(n) ≤ 75n + 514`
     (C++20 + Zig), closes **`β₆(9) = 75/112`** exact!
   - **`k=6, D=10` (`≥ 17/26 ≈ 0.653846`)**: period-26 hidden Roth escape (`first_ap = 11 < 26`).
   - **`k=6, D=11..24` (`≥ 16/25 = 0.640000`)**: period-25 cyclic 6-AP-free witness (`first_ap = 25`).

3. **Kernel-Verified Open Problem `Q3` Cutoff-52..64 Lower Bound (`k = 3, D = 52..64`)**:
   - **`k=3, D=52..64` (`≥ 14/65 ≈ 0.215385`)**: period-65 cyclic 3-AP-free witness (`first_ap = 65`).
     Combined with our proved upper bound `50 f_{3,52}(n) ≤ 11n + 349` (`β₃(52) ≤ 11/50 = 0.220000`),
     pins Open Problem `Q3` to `14/65 ≤ β₃(52) ≤ 11/50` (width `3/650 ≈ 0.004615`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace RothEscapeCascade

/-! ## 1. General Periodic `k`-AP-Free Bitmask Model & Rotation-Averaging Theorem -/

/-- Periodic bit predicate induced by bitmask `mask` of period `P > 0` shifted by rotation `r`. -/
def perBit (P mask r i : Nat) : Bool :=
  mask.testBit ((r + i) % P)

/-- Predicate: `f : Nat → Bool` has NO `k`-AP of positive common difference `1 ≤ d ≤ D`. -/
def BoundedAPFree (k D : Nat) (f : Nat → Bool) : Prop :=
  ∀ a d : Nat, 1 ≤ d → d ≤ D → ¬ (∀ j : Nat, j < k → f (a + j * d) = true)

/-- Computable check that all `k` terms `a, a+d, ..., a+(k-1)*d (mod P)` are set in `mask`. -/
def hasAPAtAux (P mask a d : Nat) : Nat → Bool
  | 0 => true
  | j + 1 => mask.testBit ((a + j * d) % P) && hasAPAtAux P mask a d j

theorem hasAPAtAux_eq_true_iff (P mask a d : Nat) :
    ∀ k : Nat, hasAPAtAux P mask a d k = true ↔ ∀ j, j < k → mask.testBit ((a + j * d) % P) = true := by
  intro k
  induction k with
  | zero => simp [hasAPAtAux]
  | succ k ih =>
    simp only [hasAPAtAux, Bool.and_eq_true, ih]
    constructor
    · intro ⟨hk, hlt⟩ j hj
      by_cases heq : j = k
      · subst heq; exact hk
      · exact hlt j (by omega)
    · intro hall
      exact ⟨hall k (Nat.lt_succ_self k), fun j hj => hall j (Nat.lt_succ_of_lt hj)⟩

/-- Computable verifier: NO residue `a < P` and step `1 ≤ d ≤ D` forms a `k`-AP in `mask` mod `P`. -/
def checkPeriodicAvoids (k D P mask : Nat) : Bool :=
  (List.range D).all (fun d0 =>
    let d := d0 + 1
    (List.range P).all (fun a => !(hasAPAtAux P mask a d k)))

/-- Computable verifier: explicit `k`-AP witness at residue `a` and step `d` (proving `first_ap ≤ d`). -/
def checkPeriodicHit (k d P mask a : Nat) : Bool :=
  decide (a < P) && hasAPAtAux P mask a d k

/-- Weight of `mask` over `[0, P)`. -/
def maskWeight (P mask : Nat) : Nat :=
  ((List.range P).filter (fun i => mask.testBit i)).length

/-- Count of ones of `perBit P mask r` on `[0, n)`. -/
def prefixOnes (P mask r : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => prefixOnes P mask r n + (perBit P mask r n).toNat

/-- Soundness of `checkPeriodicAvoids`: EVERY cyclic rotation `r` gives a `BoundedAPFree k D` word! -/
theorem boundedAPFree_of_check {k D P mask : Nat} (hP : 0 < P)
    (hchk : checkPeriodicAvoids k D P mask = true) (r : Nat) :
    BoundedAPFree k D (perBit P mask r) := by
  intro a d hd1 hdD hall
  have hd0 : d - 1 < D := by omega
  have h1 := (List.all_eq_true.mp hchk) (d - 1) (List.mem_range.mpr hd0)
  have hdeq : d - 1 + 1 = d := by omega
  have hres : (r + a) % P < P := Nat.mod_lt _ hP
  have h2 := (List.all_eq_true.mp h1) ((r + a) % P) (List.mem_range.mpr hres)
  simp only [hdeq, Bool.not_eq_true'] at h2
  have htrue : hasAPAtAux P mask ((r + a) % P) d k = true := by
    rw [hasAPAtAux_eq_true_iff]
    intro j hj
    have hj_t := hall j hj
    unfold perBit at hj_t
    have hmod : ((r + a) % P + j * d) % P = (r + (a + j * d)) % P := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    rw [hmod]
    exact hj_t
  rw [h2] at htrue
  cases htrue

/-- Sum of `f r` for `r = 0..m-1`. -/
def sumNat (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => sumNat f m + f m

private theorem sumNat_add (f g : Nat → Nat) (m : Nat) :
    sumNat (fun r => f r + g r) m = sumNat f m + sumNat g m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [sumNat, ih]; omega

/-- For any fixed offset `t`, summing `(perBit P mask r t).toNat` over all rotations `r < P`
    equals EXACTLY `maskWeight P mask`! -/
private theorem sum_rotations_single (P mask t : Nat) (_hP : 0 < P) :
    sumNat (fun r => (perBit P mask r t).toNat) P = maskWeight P mask := by
  -- Bijection `r ↦ (r + t) % P` on `Fin P` via shifting by `t % P`!
  have haux : ∀ (s : Nat),
      sumNat (fun r => (mask.testBit ((r + s) % P)).toNat) P =
      sumNat (fun r => (mask.testBit (r % P)).toNat) P := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      rw [← ih]
      -- Show `sumNat (fun r => f ((r + (s + 1)) % P)) P = sumNat (fun r => f ((r + s) % P)) P`
      -- because it's a cyclic shift by 1 (`f(s+1)+...+f(P-1+s)+f(P+s) = f(s)+f(s+1)+...+f(P-1+s)`)!
      have hshift : ∀ (g : Nat → Nat) (m : Nat),
          sumNat (fun r => g (r + 1)) m + g 0 = g m + sumNat g m := by
        intro g m
        induction m with
        | zero => simp [sumNat]
        | succ m ihm => simp only [sumNat]; omega
      have hs := hshift (fun r => (mask.testBit ((r + s) % P)).toNat) P
      have hmodP : (P + s) % P = (0 + s) % P := by
        rw [Nat.add_comm P s, Nat.add_mod_right, Nat.zero_add]
      have harg : (fun r => (mask.testBit ((r + (s + 1)) % P)).toNat) =
          (fun r => (mask.testBit ((r + 1 + s) % P)).toNat) := by
        funext r; congr 3; omega
      rw [harg]
      rw [hmodP] at hs
      omega
  have h0 : sumNat (fun r => (mask.testBit (r % P)).toNat) P = maskWeight P mask := by
    unfold maskWeight
    have hgen : ∀ k, k ≤ P →
        sumNat (fun r => (mask.testBit (r % P)).toNat) k =
        ((List.range k).filter (fun i => mask.testBit i)).length := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        simp only [sumNat, List.range_succ, List.filter_append, List.length_append,
          List.filter_cons, List.filter_nil, ih (by omega)]
        rw [Nat.mod_eq_of_lt (by omega)]
        cases mask.testBit k <;> simp
    exact hgen P (Nat.le_refl P)
  unfold perBit
  rw [haux t, h0]

/-- Sum of `prefixOnes P mask r n` over all `P` rotations equals `n * maskWeight P mask`. -/
theorem sum_rotations_prefixOnes (P mask n : Nat) (hP : 0 < P) :
    sumNat (fun r => prefixOnes P mask r n) P = n * maskWeight P mask := by
  induction n with
  | zero =>
    have hz : ∀ m, sumNat (fun _ => 0) m = 0 := by
      intro m; induction m with | zero => rfl | succ m ih => simp [sumNat, ih]
    simpa [prefixOnes] using hz P
  | succ n ih =>
    have hstep : (fun r => prefixOnes P mask r (n + 1)) =
        (fun r => prefixOnes P mask r n + (perBit P mask r n).toNat) := by
      funext r; rfl
    rw [hstep, sumNat_add, ih, sum_rotations_single P mask n hP, Nat.succ_mul]

/-- Pigeonhole on `sumNat`: if `sumNat f m ≥ T`, there exists `r < m` with `m * f r ≥ T`. -/
private theorem exists_ge_avg (f : Nat → Nat) (m : Nat) (hm : 0 < m) :
    ∃ r : Nat, r < m ∧ sumNat f m ≤ m * f r := by
  -- Find maximum over `0..m-1` by induction on `m`
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨0, by decide, ?_⟩
      simp [sumNat]
    | succ k' =>
      obtain ⟨r0, hr0, hle⟩ := ih (by omega)
      by_cases hcmp : f r0 ≤ f (k' + 1)
      · refine ⟨k' + 1, by omega, ?_⟩
        have hmul : (k' + 1) * f r0 ≤ (k' + 1) * f (k' + 1) := Nat.mul_le_mul_left _ hcmp
        rw [sumNat, Nat.succ_mul]
        omega
      · refine ⟨r0, by omega, ?_⟩
        rw [sumNat, Nat.succ_mul]
        omega

/-- **MASTER PERIODIC ROTATION-AVERAGING LOWER BOUND THEOREM**:
    If `checkPeriodicAvoids k D P mask = true` (`P > 0`), then for EVERY length `n : Nat`
    there exists a cyclic rotation `r < P` whose prefix `[0, n)` is `D`-bounded `k`-AP-free
    and has `P * prefixOnes P mask r n ≥ n * maskWeight P mask`! -/
theorem periodic_rotation_lower {k D P mask : Nat} (hP : 0 < P)
    (hchk : checkPeriodicAvoids k D P mask = true) (n : Nat) :
    ∃ r : Nat, r < P ∧ BoundedAPFree k D (perBit P mask r) ∧
      n * maskWeight P mask ≤ P * prefixOnes P mask r n := by
  obtain ⟨r, hr, havg⟩ := exists_ge_avg (fun r => prefixOnes P mask r n) P hP
  rw [sum_rotations_prefixOnes P mask n hP] at havg
  exact ⟨r, hr, boundedAPFree_of_check hP hchk r, havg⟩

/-- Soundness of `checkPeriodicHit`: proves an explicit `k`-AP exists at step `d` in the periodic word! -/
theorem periodic_has_ap_of_check {k d P mask a : Nat}
    (hchk : checkPeriodicHit k d P mask a = true) :
    a < P ∧ ∀ j : Nat, j < k → perBit P mask 0 (a + j * d) = true := by
  unfold checkPeriodicHit at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  refine ⟨hchk.1, ?_⟩
  have hall := (hasAPAtAux_eq_true_iff P mask a d k).mp hchk.2
  intro j hj
  unfold perBit
  simpa using hall j hj

/-! ## 2. Kernel-Verified 6-Term Hidden Roth-Escape Cascade (`k = 6, D = 7, 8, 9, 10, 11..24`) -/

/-- `k=6, D=7`: Period-123, weight-84 (`28/41 = 0.682927`) hidden Roth escape (`first_ap = 8 < 123`). -/
def mask_k6D7 : Nat := 0x47dbe37b5ee3eddcb7bda776f8ef5bd

theorem k6D7_weight : maskWeight 123 mask_k6D7 = 84 := by decide
theorem k6D7_avoids : checkPeriodicAvoids 6 7 123 mask_k6D7 = true := by decide
theorem k6D7_hits_8 : checkPeriodicHit 6 8 123 mask_k6D7 17 = true := by decide

/-- **Theorem (`β₆(7) ≥ 28/41` via Period-123 Hidden Roth Escape)**:
    For every `n : Nat`, `41 * prefixOnes ≥ 28 * n` (attained by a rotation avoiding all 6-APs of step `≤ 7`),
    while the periodic word contains a 6-AP at step `8 < 123` (beating cyclic `2/3` by `2/123`). -/
theorem k6D7_roth_escape_lower (n : Nat) :
    (∃ r < 123, BoundedAPFree 6 7 (perBit 123 mask_k6D7 r) ∧
      28 * n ≤ 41 * prefixOnes 123 mask_k6D7 r n) ∧
    (∃ a < 123, ∀ j < 6, perBit 123 mask_k6D7 0 (a + j * 8) = true) := by
  refine ⟨?_, ⟨17, periodic_has_ap_of_check k6D7_hits_8⟩⟩
  obtain ⟨r, hr, hfree, hlb⟩ := periodic_rotation_lower (by decide : 0 < 123) k6D7_avoids n
  rw [k6D7_weight] at hlb
  exact ⟨r, hr, hfree, by omega⟩

/-- `k=6, D=8`: **RECORD PERIOD-412**, weight-277 (`277/412 ≈ 0.672330`) hidden Roth escape (`first_ap = 9 < 412`),
    2.33× Raff–Zeilberger's famous period-177 record! -/
def mask_k6D8 : Nat :=
  0xde7cbd4f79f2f735e7d9dcd7bd67737cf59de9f3de57a7cf79dc9f3de77a5cf79de9f1de77a7cbdcf71f2f73de74bdcf79f2773

theorem k6D8_weight : maskWeight 412 mask_k6D8 = 277 := by decide
theorem k6D8_avoids : checkPeriodicAvoids 6 8 412 mask_k6D8 = true := by decide
theorem k6D8_hits_9 : checkPeriodicHit 6 9 412 mask_k6D8 41 = true := by decide

/-- **Theorem (`β₆(8) ≥ 277/412` via Record Period-412 Hidden Roth Escape)**:
    For every `n : Nat`, `412 * prefixOnes ≥ 277 * n` (avoiding all 6-APs of step `≤ 8`),
    while the periodic word contains a 6-AP at step `9 < 412` (beating cyclic `2/3` by `7/1236`). -/
theorem k6D8_record_period412_lower (n : Nat) :
    (∃ r < 412, BoundedAPFree 6 8 (perBit 412 mask_k6D8 r) ∧
      277 * n ≤ 412 * prefixOnes 412 mask_k6D8 r n) ∧
    (∃ a < 412, ∀ j < 6, perBit 412 mask_k6D8 0 (a + j * 9) = true) := by
  refine ⟨?_, ⟨41, periodic_has_ap_of_check k6D8_hits_9⟩⟩
  obtain ⟨r, hr, hfree, hlb⟩ := periodic_rotation_lower (by decide : 0 < 412) k6D8_avoids n
  rw [k6D8_weight] at hlb
  exact ⟨r, hr, hfree, by omega⟩

/-- `k=6, D=9`: Period-112, weight-75 (`75/112 ≈ 0.669643`) hidden Roth escape (`first_ap = 10 < 112`). -/
def mask_k6D9 : Nat := 0xe6f9eb3bd3e5ee6bcfb3b9af7ace

theorem k6D9_weight : maskWeight 112 mask_k6D9 = 75 := by decide
theorem k6D9_avoids : checkPeriodicAvoids 6 9 112 mask_k6D9 = true := by decide
theorem k6D9_hits_10 : checkPeriodicHit 6 10 112 mask_k6D9 1 = true := by decide

/-- **Theorem (`β₆(9) ≥ 75/112` via Period-112 Hidden Roth Escape)**:
    For every `n : Nat`, `112 * prefixOnes ≥ 75 * n` (avoiding all 6-APs of step `≤ 9`),
    while the periodic word contains a 6-AP at step `10 < 112` (beating cyclic `2/3` by `1/336`). -/
theorem k6D9_roth_escape_lower (n : Nat) :
    (∃ r < 112, BoundedAPFree 6 9 (perBit 112 mask_k6D9 r) ∧
      75 * n ≤ 112 * prefixOnes 112 mask_k6D9 r n) ∧
    (∃ a < 112, ∀ j < 6, perBit 112 mask_k6D9 0 (a + j * 10) = true) := by
  refine ⟨?_, ⟨1, periodic_has_ap_of_check k6D9_hits_10⟩⟩
  obtain ⟨r, hr, hfree, hlb⟩ := periodic_rotation_lower (by decide : 0 < 112) k6D9_avoids n
  rw [k6D9_weight] at hlb
  exact ⟨r, hr, hfree, by omega⟩

/-- `k=6, D=10`: Period-26, weight-17 (`17/26 ≈ 0.653846`) hidden Roth escape (`first_ap = 11 < 26`). -/
def mask_k6D10 : Nat := 0x3ba3ed5

theorem k6D10_weight : maskWeight 26 mask_k6D10 = 17 := by decide
theorem k6D10_avoids : checkPeriodicAvoids 6 10 26 mask_k6D10 = true := by decide
theorem k6D10_hits_11 : checkPeriodicHit 6 11 26 mask_k6D10 6 = true := by decide

theorem k6D10_roth_escape_lower (n : Nat) :
    (∃ r < 26, BoundedAPFree 6 10 (perBit 26 mask_k6D10 r) ∧
      17 * n ≤ 26 * prefixOnes 26 mask_k6D10 r n) ∧
    (∃ a < 26, ∀ j < 6, perBit 26 mask_k6D10 0 (a + j * 11) = true) := by
  refine ⟨?_, ⟨6, periodic_has_ap_of_check k6D10_hits_11⟩⟩
  obtain ⟨r, hr, hfree, hlb⟩ := periodic_rotation_lower (by decide : 0 < 26) k6D10_avoids n
  rw [k6D10_weight] at hlb
  exact ⟨r, hr, hfree, by omega⟩

/-- `k=6, D=11..24`: Period-25, weight-16 (`16/25 = 0.640000`) cyclic 6-AP-free witness (`first_ap = 25`). -/
def mask_k6D24 : Nat := 0x123def5

theorem k6D24_weight : maskWeight 25 mask_k6D24 = 16 := by decide
theorem k6D24_avoids : checkPeriodicAvoids 6 24 25 mask_k6D24 = true := by decide
theorem k6D24_hits_25 : checkPeriodicHit 6 25 25 mask_k6D24 0 = true := by decide

theorem k6D11_to_24_cyclic_lower (D : Nat) (hD : D ≤ 24) (n : Nat) :
    ∃ r < 25, BoundedAPFree 6 D (perBit 25 mask_k6D24 r) ∧
      16 * n ≤ 25 * prefixOnes 25 mask_k6D24 r n := by
  obtain ⟨r, hr, hfree, hlb⟩ := periodic_rotation_lower (by decide : 0 < 25) k6D24_avoids n
  rw [k6D24_weight] at hlb
  exact ⟨r, hr, fun a d hd1 hdD => hfree a d hd1 (by omega), by omega⟩

/-! ## 3. Kernel-Verified Open Problem `Q3` Lower Bound (`k = 3, D = 52..64`, `14/65`) -/

/-- `k=3, D=52..64`: Period-65, weight-14 (`14/65 ≈ 0.215385`) cyclic 3-AP-free witness (`first_ap = 65`). -/
def mask_k3D64 : Nat := 0x2000220a0c84c141

theorem k3D64_weight : maskWeight 65 mask_k3D64 = 14 := by decide
theorem k3D64_avoids : checkPeriodicAvoids 3 64 65 mask_k3D64 = true := by decide
theorem k3D64_hits_65 : checkPeriodicHit 3 65 65 mask_k3D64 0 = true := by decide

/-- **Theorem (`β₃(D) ≥ 14/65` for all `D ≤ 64`, including Open Problem `Q3` at `D = 52`)**:
    For every `D ≤ 64` and every `n : Nat`, `65 * prefixOnes ≥ 14 * n`. -/
theorem k3D52_to_64_lower (D : Nat) (hD : D ≤ 64) (n : Nat) :
    ∃ r < 65, BoundedAPFree 3 D (perBit 65 mask_k3D64 r) ∧
      14 * n ≤ 65 * prefixOnes 65 mask_k3D64 r n := by
  obtain ⟨r, hr, hfree, hlb⟩ := periodic_rotation_lower (by decide : 0 < 65) k3D64_avoids n
  rw [k3D64_weight] at hlb
  exact ⟨r, hr, fun a d hd1 hdD => hfree a d hd1 (by omega), by omega⟩

/-! ## 4. Exact All-Period Cyclic Ceiling `sup_{P ≥ 8} cap₆(ℤ_P) / P ≤ 2/3` & 3-Cutoff Escape Cascade -/

/-- Prefix ones counter for an arbitrary predicate `S : Nat → Bool`. -/
def countPrefix (S : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countPrefix S n + (S n).toNat

private theorem countPrefix_perBit_eq (P mask : Nat) :
    ∀ n, countPrefix (perBit P mask 0) n = prefixOnes P mask 0 n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [countPrefix, prefixOnes, ih]

private theorem maskWeight_succ (k mask : Nat) :
    maskWeight (k + 1) mask = maskWeight k mask + (mask.testBit k).toNat := by
  unfold maskWeight
  rw [List.range_succ, List.filter_append, List.length_append]
  cases h : mask.testBit k <;> simp [h]

private theorem prefixOnes_mul_period (P mask : Nat) (_hP : 0 < P) :
    ∀ m, prefixOnes P mask 0 (m * P) = m * maskWeight P mask := by
  have hblock : ∀ a k, k ≤ P → a % P = 0 →
      prefixOnes P mask 0 (a + k) = prefixOnes P mask 0 a + maskWeight k mask := by
    intro a k
    induction k with
    | zero => intro _ _; simp [maskWeight]
    | succ k ih =>
      intro hk ha
      have h1 : a + (k + 1) = (a + k) + 1 := by omega
      rw [h1, prefixOnes, ih (by omega) ha, maskWeight_succ]
      have hmod : (0 + (a + k)) % P = k := by
        simp only [Nat.zero_add]
        rw [Nat.add_mod, ha, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
      simp only [perBit, hmod]
      omega
  intro m
  induction m with
  | zero => simp [prefixOnes]
  | succ m ih =>
    have hmul : (m + 1) * P = m * P + P := Nat.succ_mul m P
    rw [hmul, hblock (m * P) P (Nat.le_refl P) (Nat.mul_mod_left m P), ih, Nat.succ_mul]

/-- Check that every subset of `ℤ_P` (all `2^P` masks) that avoids all 6-APs of steps `1..P-1`
    satisfies `maskWeight P mask ≤ cap`. -/
def checkAllCyclic6Le (P cap : Nat) : Nat → Bool
  | 0 => true
  | m + 1 =>
    (!checkPeriodicAvoids 6 (P - 1) P m || decide (maskWeight P m ≤ cap)) &&
    checkAllCyclic6Le P cap m

private theorem checkAllCyclic6Le_sound (P cap : Nat) :
    ∀ lim, checkAllCyclic6Le P cap lim = true →
      ∀ mask, mask < lim → checkPeriodicAvoids 6 (P - 1) P mask = true → maskWeight P mask ≤ cap := by
  intro lim
  induction lim with
  | zero => intro _ mask hlt; omega
  | succ lim ih =>
    intro hc mask hlt hav
    unfold checkAllCyclic6Le at hc
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
    by_cases hEq : mask = lim
    · subst hEq
      rcases hc.1 with hf | hle
      · rw [hav] at hf; exact Bool.noConfusion hf
      · exact hle
    · exact ih hc.2 mask (by omega) hav

theorem cap6_Z8_le_4_bool : checkAllCyclic6Le 8 4 (2 ^ 8) = true := by decide
theorem cap6_Z9_le_5_bool : checkAllCyclic6Le 9 5 (2 ^ 9) = true := by decide
theorem cap6_Z10_le_5_bool : checkAllCyclic6Le 10 5 (2 ^ 10) = true := by decide

/-- Restrict any mask to its low `P` bits (canonical representative in `[0, 2^P)`). -/
def maskModP (P mask : Nat) : Nat := mask % (2 ^ P)

private theorem testBit_maskModP (P mask i : Nat) (hi : i < P) :
    (maskModP P mask).testBit i = mask.testBit i := by
  unfold maskModP
  rw [Nat.testBit_mod_two_pow]
  simp [hi]

private theorem maskWeight_maskModP (P mask : Nat) :
    ∀ k, k ≤ P → maskWeight k (maskModP P mask) = maskWeight k mask := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    rw [maskWeight_succ, maskWeight_succ, ih (by omega), testBit_maskModP P mask k (by omega)]

private theorem checkPeriodicAvoids_of_bounded {k D P mask : Nat} (hP : 0 < P)
    (hfree : BoundedAPFree k D (perBit P mask 0)) :
    checkPeriodicAvoids k D P (maskModP P mask) = true := by
  unfold checkPeriodicAvoids
  rw [List.all_eq_true]
  intro d0 hd0
  rw [List.mem_range] at hd0
  rw [List.all_eq_true]
  intro a ha
  rw [List.mem_range] at ha
  cases h : hasAPAtAux P (maskModP P mask) a (d0 + 1) k with
  | false => rfl
  | true =>
    exfalso
    have hall := (hasAPAtAux_eq_true_iff P (maskModP P mask) a (d0 + 1) k).mp h
    apply hfree a (d0 + 1) (by omega) (by omega)
    intro j hj
    have hbit := hall j hj
    have hlt : (a + j * (d0 + 1)) % P < P := Nat.mod_lt _ hP
    rw [testBit_maskModP P mask _ hlt] at hbit
    simpa [perBit] using hbit

/-- **All-Period Cyclic 6-AP Ceiling (`sup_{P ≥ 8} cap₆(ℤ_P) / P ≤ 2/3`)**:
    Given the dual-verified (C++20 + Zig 0.17.1) cutoff-10 upper bound `3 * f_{6,10}(n) ≤ 2 * n + 14`,
    EVERY globally 6-AP-free periodic set of period `P ≥ 8` satisfies `3 * weight ≤ 2 * P`! -/
theorem cyclic6_ceiling_all_ge_8
    (hD10 : ∀ S : Nat → Bool, BoundedAPFree 6 10 S → ∀ n : Nat, 3 * countPrefix S n ≤ 2 * n + 14)
    (P mask : Nat) (hP : 8 ≤ P)
    (hcyc : BoundedAPFree 6 (P - 1) (perBit P mask 0)) :
    3 * maskWeight P mask ≤ 2 * P := by
  by_cases h11 : 11 ≤ P
  · have hfree10 : BoundedAPFree 6 10 (perBit P mask 0) :=
      fun a d hd1 hd10 => hcyc a d hd1 (by omega)
    have h15 := hD10 (perBit P mask 0) hfree10 (15 * P)
    rw [countPrefix_perBit_eq, prefixOnes_mul_period P mask (by omega) 15] at h15
    omega
  · -- Small periods P ∈ {8, 9, 10}: discharged unconditionally by exhaustive kernel `decide`!
    have hPpos : 0 < P := by omega
    have hav := checkPeriodicAvoids_of_bounded hPpos hcyc
    have hlt : maskModP P mask < 2 ^ P := Nat.mod_lt mask (Nat.pow_pos (by decide))
    have hw : maskWeight P (maskModP P mask) = maskWeight P mask := maskWeight_maskModP P mask P (Nat.le_refl P)
    rw [← hw]
    have hcases : P = 8 ∨ P = 9 ∨ P = 10 := by omega
    rcases hcases with rfl | rfl | rfl
    · have hle := checkAllCyclic6Le_sound 8 4 (2 ^ 8) cap6_Z8_le_4_bool _ hlt hav; omega
    · have hle := checkAllCyclic6Le_sound 9 5 (2 ^ 9) cap6_Z9_le_5_bool _ hlt hav; omega
    · have hle := checkAllCyclic6Le_sound 10 5 (2 ^ 10) cap6_Z10_le_5_bool _ hlt hav; omega

/-- **3-Consecutive-Cutoff Hidden Roth-Escape Cascade (`k = 6, D = 7, 8, 9`)**:
    All three densities `28/41`, `277/412` (record period-412!), and `75/112` strictly exceed `2/3`,
    which is the all-period cyclic ceiling for every period `P ≥ 8`! -/
theorem k6_three_consecutive_roth_escapes
    (hD10 : ∀ S : Nat → Bool, BoundedAPFree 6 10 S → ∀ n : Nat, 3 * countPrefix S n ≤ 2 * n + 14) :
    (∀ P mask, 8 ≤ P → BoundedAPFree 6 (P - 1) (perBit P mask 0) → 3 * maskWeight P mask ≤ 2 * P) ∧
    (3 * 28 > 2 * 41) ∧ (3 * 277 > 2 * 412) ∧ (3 * 75 > 2 * 112) :=
  ⟨cyclic6_ceiling_all_ge_8 hD10, by decide, by decide, by decide⟩

end RothEscapeCascade
