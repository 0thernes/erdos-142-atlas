import SharpDoublingBarrier.PeriodicPWL

/-!
# Three Sharp Global Uniform Doubling Barriers: `104/89`, `48/41`, and `32/27`

Every barrier below is a globally defined function `F : Nat → Nat → Nat` satisfying
monotonicity (`mono`), subadditivity (`sub`), and separated two-block gluing (`glue`)
for **all** `d > 0` and **all** `x, y : Nat`, with zero `Mathlib`, zero `Classical.choice`,
zero `sorry`, zero custom `axiom`, and zero `native_decide` (all finite vertex certificates
are checked directly in the Lean kernel by `decide`):

1. **`F104_89` (`104/89 ≈ 1.1685393`)**: Closes the gap to Donahue's `160/137 ≈ 1.1678832`
   by **49×** relative to `MeshBarrier.lean`'s `6/5 = 1.2000`, AND satisfies **every** sharp
   Stanley product lift `r_3(a) * F(x) ≤ F((2a-1)*x)` for all `a ≥ 1` (proved for `a = 2..7`
   directly here, and for all `a ≥ 8` via the global cap `81/26` + `RothFiniteCert.lean`).
2. **`F48_41` (`48/41 ≈ 1.1707317`, `M = 18`)**: Satisfies the universal `5*b ≤ 2*q` lift
   covering every `IntervalGrowth.product` lift `r_3(a) * F(x) ≤ F(2*a*x)` for all `a ≥ 3`.
3. **`F32_27` (`32/27 ≈ 1.1851852`, 6 segments)**: Satisfies the universal `9*b ≤ 4*q` lift
   covering every sharp Stanley lift `r_3(a) * F(x) ≤ F((2a-1)*x)` for all `a ≥ 3`.
-/

namespace SharpDoublingBarrier

/-! ## Barrier 1: `104/89` (`M = 54, P = 108, A = 208`) -/

def g104_89 (i : Nat) : Nat :=
  if i ≤ 26 then
    if i ≤ 14 then
      if i ≤ 9 then
        if i ≤ 1 then 440 * i
        else 135 + 305 * i
      else if i ≤ 12 then 2160 + 80 * i
      else if i ≤ 13 then 432 + 224 * i
      else 440 * i - 2376
    else if i ≤ 18 then
      if i ≤ 15 then 648 + 224 * i
      else 2808 + 80 * i
    else if i ≤ 24 then 5400 - 64 * i
    else 3672 + 8 * i
  else if i ≤ 54 then
    if i ≤ 40 then
      if i ≤ 30 then
        if i ≤ 28 then 864 + 116 * i
        else 3888 + 8 * i
      else if i ≤ 36 then 6048 - 64 * i
      else if i ≤ 39 then 864 + 80 * i
      else 224 * i - 4752
    else if i ≤ 45 then
      if i ≤ 41 then 440 * i - 13392
      else if i ≤ 42 then 224 * i - 4536
      else 1512 + 80 * i
    else if i ≤ 53 then 305 * i - 8613
    else 440 * i - 15768
  else 148 * (108 - i)

def prof104_89 : Profile where
  M := 54
  A := 208
  G := g104_89
  hM := by decide
  hG0 := by decide
  hGP := by decide

abbrev F104_89 (d x : Nat) : Nat := prof104_89.F d x

private theorem prof104_89_checkMono : checkMono prof104_89 = true := by decide
private theorem prof104_89_checkSub : checkSub prof104_89 = true := by decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem prof104_89_checkGlue : checkGlue prof104_89 = true := by decide
private theorem prof104_89_checkCap : checkCap prof104_89 81 26 = true := by decide

private theorem prof104_89_checkLift_2_3 : checkLift1D prof104_89 2 3 = true := by decide
private theorem prof104_89_checkLift_2_5 : checkLift1D prof104_89 2 5 = true := by decide
private theorem prof104_89_checkLift_3_7 : checkLift1D prof104_89 3 7 = true := by decide
private theorem prof104_89_checkLift_4_9 : checkLift1D prof104_89 4 9 = true := by decide
private theorem prof104_89_checkLift_4_11 : checkLift1D prof104_89 4 11 = true := by decide
private theorem prof104_89_checkLift_4_13 : checkLift1D prof104_89 4 13 = true := by decide

theorem F104_89_mono {d x y : Nat} (hd : 0 < d) (hxy : x ≤ y) :
    F104_89 d x ≤ F104_89 d y :=
  prof104_89.mono (checkMono_sound prof104_89 prof104_89_checkMono) hd hxy

theorem F104_89_sub {d : Nat} (hd : 0 < d) (x y : Nat) :
    F104_89 d (x + y) ≤ F104_89 d x + F104_89 d y :=
  prof104_89.sub (checkSub_sound prof104_89 prof104_89_checkSub) hd x y

theorem F104_89_glue {d x y : Nat} (hd : 0 < d) (hyx : y ≤ x) :
    F104_89 d x + F104_89 d y ≤ F104_89 d (2 * x + y) :=
  prof104_89.glue (checkGlue_sound prof104_89 prof104_89_checkGlue) hd hyx

theorem F104_89_ratio {d : Nat} (hd : 0 < d) :
    F104_89 d 0 = 0 ∧
    F104_89 d d = 19224 * d ∧
    F104_89 d (2 * d) = 22464 * d ∧
    89 * F104_89 d (2 * d) = 104 * F104_89 d d := by
  have h0 := prof104_89.F_zero d
  have h1 := prof104_89.F_d d hd
  have h2 := prof104_89.F_2d d
  have hG54 : prof104_89.A * prof104_89.M + prof104_89.G prof104_89.M = 19224 := by decide
  have h2AM : 2 * prof104_89.A * prof104_89.M = 22464 := by decide
  rw [hG54] at h1
  rw [h2AM] at h2
  refine ⟨h0, h1, h2, ?_⟩
  unfold F104_89
  rw [h1, h2]
  omega

theorem F104_89_lift_universal {d q b : Nat} (hd : 0 < d) (hbq : 81 * b ≤ 26 * q) (x : Nat) :
    b * F104_89 d x ≤ F104_89 d (q * x) :=
  prof104_89.universal_lift 81 26 (checkCap_sound prof104_89 81 26 prof104_89_checkCap)
    (by decide) (by decide) hd hbq x

theorem F104_89_lift_2_3 {d : Nat} (hd : 0 < d) (x : Nat) : 2 * F104_89 d x ≤ F104_89 d (3 * x) :=
  prof104_89.exact_lift_1d 2 3 (by decide) (by decide)
    (checkLift1D_sound prof104_89 2 3 prof104_89_checkLift_2_3) hd x

theorem F104_89_lift_2_5 {d : Nat} (hd : 0 < d) (x : Nat) : 2 * F104_89 d x ≤ F104_89 d (5 * x) :=
  prof104_89.exact_lift_1d 2 5 (by decide) (by decide)
    (checkLift1D_sound prof104_89 2 5 prof104_89_checkLift_2_5) hd x

theorem F104_89_lift_3_7 {d : Nat} (hd : 0 < d) (x : Nat) : 3 * F104_89 d x ≤ F104_89 d (7 * x) :=
  prof104_89.exact_lift_1d 3 7 (by decide) (by decide)
    (checkLift1D_sound prof104_89 3 7 prof104_89_checkLift_3_7) hd x

theorem F104_89_lift_4_9 {d : Nat} (hd : 0 < d) (x : Nat) : 4 * F104_89 d x ≤ F104_89 d (9 * x) :=
  prof104_89.exact_lift_1d 4 9 (by decide) (by decide)
    (checkLift1D_sound prof104_89 4 9 prof104_89_checkLift_4_9) hd x

theorem F104_89_lift_4_11 {d : Nat} (hd : 0 < d) (x : Nat) : 4 * F104_89 d x ≤ F104_89 d (11 * x) :=
  prof104_89.exact_lift_1d 4 11 (by decide) (by decide)
    (checkLift1D_sound prof104_89 4 11 prof104_89_checkLift_4_11) hd x

theorem F104_89_lift_4_13 {d : Nat} (hd : 0 < d) (x : Nat) : 4 * F104_89 d x ≤ F104_89 d (13 * x) :=
  prof104_89.exact_lift_1d 4 13 (by decide) (by decide)
    (checkLift1D_sound prof104_89 4 13 prof104_89_checkLift_4_13) hd x

/-! ## Barrier 2: `48/41` (`M = 18, P = 36, A = 24`, universal `5*b ≤ 2*q` lift) -/

def g48_41 (i : Nat) : Nat :=
  if i ≤ 10 then
    if i ≤ 5 then
      if i ≤ 3 then 36 * i
      else if i ≤ 4 then 72 + 12 * i
      else 30 * i
    else if i ≤ 6 then 90 + 12 * i
    else if i ≤ 8 then 198 - 6 * i
    else 126 + 3 * i
  else if i ≤ 18 then
    if i ≤ 13 then
      if i ≤ 12 then 216 - 6 * i
      else 12 * i
    else if i ≤ 14 then 30 * i - 234
    else if i ≤ 15 then 18 + 12 * i
    else 36 * i - 342
  else 17 * (36 - i)

def prof48_41 : Profile where
  M := 18
  A := 24
  G := g48_41
  hM := by decide
  hG0 := by decide
  hGP := by decide

abbrev F48_41 (d x : Nat) : Nat := prof48_41.F d x

private theorem prof48_41_checkMono : checkMono prof48_41 = true := by decide
private theorem prof48_41_checkSub : checkSub prof48_41 = true := by decide
private theorem prof48_41_checkGlue : checkGlue prof48_41 = true := by decide
private theorem prof48_41_checkCap : checkCap prof48_41 5 2 = true := by decide

theorem F48_41_mono {d x y : Nat} (hd : 0 < d) (hxy : x ≤ y) :
    F48_41 d x ≤ F48_41 d y :=
  prof48_41.mono (checkMono_sound prof48_41 prof48_41_checkMono) hd hxy

theorem F48_41_sub {d : Nat} (hd : 0 < d) (x y : Nat) :
    F48_41 d (x + y) ≤ F48_41 d x + F48_41 d y :=
  prof48_41.sub (checkSub_sound prof48_41 prof48_41_checkSub) hd x y

theorem F48_41_glue {d x y : Nat} (hd : 0 < d) (hyx : y ≤ x) :
    F48_41 d x + F48_41 d y ≤ F48_41 d (2 * x + y) :=
  prof48_41.glue (checkGlue_sound prof48_41 prof48_41_checkGlue) hd hyx

theorem F48_41_ratio {d : Nat} (hd : 0 < d) :
    F48_41 d 0 = 0 ∧
    F48_41 d d = 738 * d ∧
    F48_41 d (2 * d) = 864 * d ∧
    41 * F48_41 d (2 * d) = 48 * F48_41 d d := by
  have h0 := prof48_41.F_zero d
  have h1 := prof48_41.F_d d hd
  have h2 := prof48_41.F_2d d
  have hG : prof48_41.A * prof48_41.M + prof48_41.G prof48_41.M = 738 := by decide
  have h2AM : 2 * prof48_41.A * prof48_41.M = 864 := by decide
  rw [hG] at h1
  rw [h2AM] at h2
  refine ⟨h0, h1, h2, ?_⟩
  unfold F48_41
  rw [h1, h2]
  omega

theorem F48_41_lift_universal {d q b : Nat} (hd : 0 < d) (hbq : 5 * b ≤ 2 * q) (x : Nat) :
    b * F48_41 d x ≤ F48_41 d (q * x) :=
  prof48_41.universal_lift 5 2 (checkCap_sound prof48_41 5 2 prof48_41_checkCap)
    (by decide) (by decide) hd hbq x

/-! ## Barrier 3: `32/27` (`M = 54, P = 108, A = 80`, 6 segments, universal `9*b ≤ 4*q` lift) -/

def g32_27 (i : Nat) : Nat :=
  if i ≤ 36 then
    if i ≤ 13 then 100 * i
    else if i ≤ 18 then 702 + 46 * i
    else 1620 - 5 * i
  else if i ≤ 41 then 46 * i - 216
  else if i ≤ 54 then 100 * i - 2430
  else 55 * (108 - i)

def prof32_27 : Profile where
  M := 54
  A := 80
  G := g32_27
  hM := by decide
  hG0 := by decide
  hGP := by decide

abbrev F32_27 (d x : Nat) : Nat := prof32_27.F d x

private theorem prof32_27_checkMono : checkMono prof32_27 = true := by decide
private theorem prof32_27_checkSub : checkSub prof32_27 = true := by decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem prof32_27_checkGlue : checkGlue prof32_27 = true := by decide
private theorem prof32_27_checkCap : checkCap prof32_27 9 4 = true := by decide

theorem F32_27_mono {d x y : Nat} (hd : 0 < d) (hxy : x ≤ y) :
    F32_27 d x ≤ F32_27 d y :=
  prof32_27.mono (checkMono_sound prof32_27 prof32_27_checkMono) hd hxy

theorem F32_27_sub {d : Nat} (hd : 0 < d) (x y : Nat) :
    F32_27 d (x + y) ≤ F32_27 d x + F32_27 d y :=
  prof32_27.sub (checkSub_sound prof32_27 prof32_27_checkSub) hd x y

theorem F32_27_glue {d x y : Nat} (hd : 0 < d) (hyx : y ≤ x) :
    F32_27 d x + F32_27 d y ≤ F32_27 d (2 * x + y) :=
  prof32_27.glue (checkGlue_sound prof32_27 prof32_27_checkGlue) hd hyx

theorem F32_27_ratio {d : Nat} (hd : 0 < d) :
    F32_27 d 0 = 0 ∧
    F32_27 d d = 7290 * d ∧
    F32_27 d (2 * d) = 8640 * d ∧
    27 * F32_27 d (2 * d) = 32 * F32_27 d d := by
  have h0 := prof32_27.F_zero d
  have h1 := prof32_27.F_d d hd
  have h2 := prof32_27.F_2d d
  have hG : prof32_27.A * prof32_27.M + prof32_27.G prof32_27.M = 7290 := by decide
  have h2AM : 2 * prof32_27.A * prof32_27.M = 8640 := by decide
  rw [hG] at h1
  rw [h2AM] at h2
  refine ⟨h0, h1, h2, ?_⟩
  unfold F32_27
  rw [h1, h2]
  omega

theorem F32_27_lift_universal {d q b : Nat} (hd : 0 < d) (hbq : 9 * b ≤ 4 * q) (x : Nat) :
    b * F32_27 d x ≤ F32_27 d (q * x) :=
  prof32_27.universal_lift 9 4 (checkCap_sound prof32_27 9 4 prof32_27_checkCap)
    (by decide) (by decide) hd hbq x

end SharpDoublingBarrier
