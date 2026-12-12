import Mathlib

/-!
A packing bound for arbitrary deletions from the Elsholtz--Roth regions.
Only distinct endpoints, zero vertical carry and horizontal circle cost are used.
-/
open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Seam
abbrev Plane := ℝ × ℝ
abbrev Region := ℝ → ℝ → Prop
abbrev Height := ℝ → ℝ → ℝ
noncomputable section

def cost (w : ℝ) := min (w^2) (min ((w-1)^2) ((w+1)^2))

def Law (V : Region) (f : Height) : Prop :=
  ∀ x s y t z v : ℝ, V x s → V y t → V z v → (x ≠ z ∨ s ≠ v) →
    ∀ i : ℤ, x + z = 2*y + (i : ℝ) → s + v = 2*t →
    2*f y t + cost (x-z) ≤ f x s + f z v

def BoundedOn (V : Region) (f : Height) (M : ℝ) : Prop :=
  ∀ x s y t : ℝ, V x s → V y t → f x s - f y t ≤ M

def Strip (U : Region) (a : ℝ) : Prop :=
  ∀ u s, a ≤ u → u < a+1/32 → 7/32 ≤ s → s < 1/4 →
    U u s ∧ U (u+1/2) s

def Room (U : Region) : Prop :=
  (∀ u s, 1/4 ≤ s → s ≤ 9/32 → s-1/4 ≤ u → u < 1/2 → U u s) ∧
  (Strip U (5/32) ∨ Strip U (10/32))

def E (g : ℝ) : Region := fun u s =>
  (0 ≤ s ∧ s < 1/4 ∧ ∃ v : ℝ, (u = v ∨ u = v+1/2) ∧
    0 ≤ v ∧ v < 1/4 ∧ v < s+1/2-g) ∨
  (1/4 ≤ s ∧ s < 3/4 ∧ 0 ≤ u ∧ s-g ≤ u ∧ u < 1/2)

def Zones (k : ℝ) : Region := fun u s =>
  (0 ≤ s ∧ s < 1/4 ∧ ∃ v : ℝ, (u = v ∨ u = v+1/2) ∧
    0 ≤ v ∧ s-1/4+k ≤ v ∧ v < s+k) ∨
  (1/4 ≤ s ∧ s < 3/4 ∧ 0 ≤ u ∧ s-1/2+k ≤ u ∧ u < 1/2)

theorem roomE {g : ℝ} (l : 1/4 ≤ g) (r : g ≤ 1/2) : Room (E g) := by
  constructor
  · intro u s p q b c
    exact Or.inr ⟨p, by linarith, by linarith, by linarith, c⟩
  left
  intro u s p q b c
  exact ⟨Or.inl ⟨by linarith, c, u, Or.inl rfl, by linarith, by linarith, by linarith⟩,
    Or.inl ⟨by linarith, c, u, Or.inr rfl, by linarith, by linarith, by linarith⟩⟩

theorem roomR {k : ℝ} (l : 0 ≤ k) (r : k ≤ 1/4) : Room (Zones k) := by
  constructor
  · intro u s p q b c
    exact Or.inr ⟨p, by linarith, by linarith, by linarith, c⟩
  rcases le_total k (1/8) with h | h
  · left
    intro u s p q b c
    exact ⟨Or.inl ⟨by linarith, c, u, Or.inl rfl, by linarith, by linarith, by linarith⟩,
      Or.inl ⟨by linarith, c, u, Or.inr rfl, by linarith, by linarith, by linarith⟩⟩
  · right
    intro u s p q b c
    exact ⟨Or.inl ⟨by linarith, c, u, Or.inl rfl, by linarith, by linarith, by linarith⟩,
      Or.inl ⟨by linarith, c, u, Or.inr rfl, by linarith, by linarith, by linarith⟩⟩

variable {U V : Region} {f : Height} {M x h δ a b c d : ℝ} {m : ℕ}

theorem grow (L : Law V f) (w : ℝ) (hw : w ≠ 0)
    (H : ∀ j : ℕ, j ≤ m → V a (h + j*w)) :
    (m:ℝ) * (f a (h+w) - f a h) ≤ f a (h+m*w) - f a h := by
  let F (j : ℕ) := f a (h + j*w)
  have P : ∀ j : ℕ, j < m → F 1 - F 0 ≤ F (j+1) - F j := by
    intro j
    induction j with
    | zero => intro _; exact le_rfl
    | succ j ih =>
      intro e
      have T := L _ _ _ _ _ _ (H j (by omega)) (H (j+1) (by omega))
        (H (j+1+1) (by omega)) (Or.inr (by push_cast; intro he; apply hw; linarith))
        0 (by push_cast; ring) (by push_cast; ring)
      have Z : cost (a-a) = 0 := by norm_num [cost]
      rw [Z] at T
      specialize ih (by omega)
      unfold F at *
      linarith only [ih, T]
  have Q : ∀ j : ℕ, j ≤ m → (j:ℝ) * (F 1 - F 0) ≤ F j - F 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro e
      push_cast
      linarith only [ih (by omega), P j (by omega)]
  simpa [F] using Q m le_rfl

theorem obstruction (L : Law V f) (B : BoundedOn V f M)
    (hm : 0 < m) (hb : 6*M < m) (hp : 0 < δ)
    (A : V a h) (B' : V b h) (C : V c h) (D : V d h)
    (Sh : V (a+1/2) (h-δ))
    (lo : ∀ j : ℕ, j ≤ m → V a (h + j*(-2*δ)))
    (hi : ∀ j : ℕ, j ≤ m → V a (h + j*δ))
    (top : ∀ j : ℕ, j ≤ m → V b (h + j*δ))
    (orient : (b = a+1/4 ∧ c = a-1/8 ∧ d = a+1/8) ∨
              (b = a-1/4 ∧ c = a+1/8 ∧ d = a-1/8)) : False := by
  have am : V a (h-2*δ) := by simpa [sub_eq_add_neg] using lo 1 hm
  have ap : V a (h+δ) := by simpa using hi 1 hm
  have bp : V b (h+δ) := by simpa using top 1 hm
  have J : 1/2 ≤ (f a (h-2*δ) - f a h) + (f a (h+δ) - f a h) +
      (f b (h+δ) - f b h) := by
    have u := L _ _ _ _ _ _ A Sh am (Or.inr (by linarith)) (-1) (by push_cast; ring) (by ring)
    obtain ⟨i, j, v, w, r, s, t, q, z⟩ :
        ∃ i j : ℤ, c+d = 2*a ∧ a+b = 2*d ∧ a+1/2+a = 2*b+i ∧
          a+1/2+b = 2*c+j ∧ cost (c-d) = 1/16 ∧ cost (a-b) = 1/16 ∧
          cost (a+1/2-b) = 1/16 := by
      rcases orient with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
      · refine ⟨0,1,by ring,by ring,by push_cast; ring,by push_cast; ring,?_,?_,?_⟩
        all_goals unfold cost; ring_nf; norm_num
      · refine ⟨1,0,by ring,by ring,by push_cast; ring,by push_cast; ring,?_,?_,?_⟩
        all_goals unfold cost; ring_nf; norm_num
    have X := L _ _ _ _ _ _ C A D (Or.inl (by rcases orient with H|H <;> linarith)) 0
      (by push_cast; linarith) (by ring)
    have Y := L _ _ _ _ _ _ A D B' (Or.inl (by rcases orient with H|H <;> linarith)) 0
      (by push_cast; linarith) (by ring)
    have P := L _ _ _ _ _ _ Sh B' ap (Or.inr (by linarith)) i r (by ring)
    have Q := L _ _ _ _ _ _ Sh C bp (Or.inr (by linarith)) j s (by ring)
    have Z : cost (a-a) = 0 := by norm_num [cost]
    have W : cost (a+1/2-a) = 1/4 := by rw [show a+1/2-a=1/2 by ring]; norm_num [cost]
    linarith only [u, X, Y, P, Q, Z, W, t, q, z]
  have K := mul_le_mul_of_nonneg_left J (Nat.cast_nonneg (α := ℝ) m)
  have F := (grow L _ (by linarith) lo).trans (B _ _ _ _ (lo m le_rfl) A)
  have G := (grow L _ hp.ne' hi).trans (B _ _ _ _ (hi m le_rfl) A)
  have I := (grow L _ hp.ne' top).trans (B _ _ _ _ (top m le_rfl) B')
  rw [show h+ -2*δ = h-2*δ by ring] at F
  linarith only [K, F, G, I, hb]

def tile (δ : ℝ) : Set Plane := Ico 0 (1/32) ×ˢ Ico 0 δ
def shift (δ : ℝ) (k : ℤ × ℤ) : Plane :=
  ((k.1:ℝ)/32, 1/4 + k.2*δ)

theorem hit (R : Room U) (L : Law V f) (B : BoundedOn V f M)
    (hm : 0 < m) (hb : 6*M < m) (hp : 0 < δ) (cap : m*δ ≤ 1/64)
    (p : Plane) (pt : p ∈ tile δ) :
    ∃ k : ℤ × ℤ, p + shift δ k ∈ {q : Plane | U q.1 q.2 ∧ ¬ V q.1 q.2} := by
  rcases p with ⟨x,y⟩
  change x ∈ Ico (0:ℝ) (1/32) ∧ y ∈ Ico (0:ℝ) δ at pt
  rcases pt with ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩
  have lim : ∀ j : ℕ, j ≤ m → 0 ≤ (j:ℝ)*δ ∧ (j:ℝ)*δ ≤ 1/64 := by
    intro j hj
    exact ⟨by positivity, (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hp.le).trans cap⟩
  have small : δ ≤ 1/64 := by simpa using (lim 1 hm).2
  by_contra miss
  have keep (i j : ℤ) {u t : ℝ} (hu : u = x+i/32) (ht : t = y+(1/4+j*δ))
      (ok : U u t) : V u t := by
    subst u t
    by_contra bad
    exact miss ⟨(i,j),ok,bad⟩
  have upper (i : ℤ) (u : ℝ) (e : u = x+i/32) (l : 1/32 ≤ u) (r : u < 1/2)
      (j : ℕ) (hj : j ≤ m) : V u (1/4+y+j*δ) := by
    obtain ⟨j0,j1⟩ := lim j hj
    exact keep i j e (by push_cast; ring) (R.1 _ _ (by linarith) (by linarith) (by linarith) r)
  have mid (i : ℤ) (u : ℝ) (e : u = x+i/32) (l : 1/32 ≤ u) (r : u < 1/2) :
      V u (1/4+y) := by simpa using upper i u e l r 0 (Nat.zero_le _)
  have lower (i : ℤ) (S : Strip U ((i:ℝ)/32)) (il : 1/32 ≤ (i:ℝ)/32) (ir : (i:ℝ)/32 ≤ 10/32) :
      V (x+i/32+1/2) (1/4+y-δ) ∧
      ∀ j : ℕ, j ≤ m → V (x+i/32) (1/4+y+j*(-2*δ)) := by
    constructor
    · apply keep (i+16) (-1) (by push_cast; ring) (by push_cast; ring)
      exact (S _ _ (by linarith) (by linarith) (by linarith) (by linarith)).2
    intro j hj
    rcases j with _ | j
    · apply keep i 0 rfl (by push_cast; ring)
      apply R.1
      all_goals (push_cast; linarith)
    · have z := (lim (j+1) hj).2
      have p0 : 0 ≤ (j:ℝ)*δ := by positivity
      apply keep i (-2*((j:ℤ)+1)) rfl (by push_cast; ring)
      exact (S _ _ (by linarith) (by linarith) (by push_cast at *; linarith)
        (by push_cast at *; linarith)).1
  rcases R.2 with S | S
  · obtain ⟨sh,lo⟩ := lower 5 (by norm_num at S ⊢; exact S) (by norm_num) (by norm_num)
    refine obstruction L B hm hb hp
      (mid 5 (x+5/32) (by norm_num) (by linarith) (by linarith))
      (mid 13 (x+13/32) (by norm_num) (by linarith) (by linarith))
      (mid 1 (x+1/32) (by norm_num) (by linarith) (by linarith))
      (mid 9 (x+9/32) (by norm_num) (by linarith) (by linarith))
      (by norm_num at sh ⊢; exact sh) (by norm_num at lo ⊢; exact lo)
      (upper 5 _ (by norm_num) (by linarith) (by linarith))
      (upper 13 _ (by norm_num) (by linarith) (by linarith))
      (Or.inl ⟨by ring, by ring, by ring⟩)
  · obtain ⟨sh,lo⟩ := lower 10 (by norm_num at S ⊢; exact S) (by norm_num) (by norm_num)
    refine obstruction L B hm hb hp
      (mid 10 (x+10/32) (by norm_num) (by linarith) (by linarith))
      (mid 2 (x+2/32) (by norm_num) (by linarith) (by linarith))
      (mid 14 (x+14/32) (by norm_num) (by linarith) (by linarith))
      (mid 6 (x+6/32) (by norm_num) (by linarith) (by linarith))
      (by norm_num at sh ⊢; exact sh) (by norm_num at lo ⊢; exact lo)
      (upper 10 _ (by norm_num) (by linarith) (by linarith))
      (upper 2 _ (by norm_num) (by linarith) (by linarith))
      (Or.inr ⟨by ring, by ring, by ring⟩)

theorem separate {s x y : ℝ} {i j : ℤ} (hs : 0 < s)
    (X : x ∈ Ico 0 s) (Y : y ∈ Ico 0 s) (H : x+i*s = y+j*s) : i = j := by
  rcases lt_trichotomy i j with lt | eq | gt
  · have a : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
    linarith [X.2, Y.1, mul_le_mul_of_nonneg_right a hs.le]
  · exact eq
  · have a : (j:ℝ)+1 ≤ i := by exact_mod_cast (show j+1 ≤ i by omega)
    linarith [Y.2, X.1, mul_le_mul_of_nonneg_right a hs.le]

theorem packing (D : Set Plane) (hp : 0 < δ)
    (allhit : ∀ p ∈ tile δ, ∃ k, p + shift δ k ∈ D) :
    ENNReal.ofReal (δ/32) ≤ volume D := by
  let T := toMeasurable volume D
  let W (k : ℤ × ℤ) := T ∩ (fun z : Plane => z - shift δ k) ⁻¹' tile δ
  have mw (k) : MeasurableSet (W k) :=
    (measurableSet_toMeasurable volume D).inter
      ((measurableSet_Ico.prod measurableSet_Ico).preimage (measurable_id.sub_const _))
  have dis : Pairwise (fun i j => Disjoint (W i) (W j)) := by
    intro i j ne
    refine Set.disjoint_left.mpr ?_
    intro z zi zj
    have P : z - shift δ i ∈ tile δ := zi.2
    have Q : z - shift δ j ∈ tile δ := zj.2
    apply ne
    apply Prod.ext
    · apply separate (show (0:ℝ) < 1/32 by norm_num) P.1 Q.1
      change z.1 - (i.1:ℝ)/32 + i.1*(1/32) = z.1 - (j.1:ℝ)/32 + j.1*(1/32)
      ring
    · apply separate hp P.2 Q.2
      change z.2 - (1/4+i.2*δ) + i.2*δ = z.2 - (1/4+j.2*δ) + j.2*δ
      ring
  have cov : tile δ ⊆ ⋃ k, (fun z : Plane => z + shift δ k) ⁻¹' W k := by
    intro z hz
    obtain ⟨k,hk⟩ := allhit z hz
    apply mem_iUnion.mpr
    refine ⟨k, subset_toMeasurable volume D hk, ?_⟩
    change z + shift δ k - shift δ k ∈ tile δ
    simpa using hz
  have A : volume (tile δ) = ENNReal.ofReal (δ/32) := by
    rw [tile, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico,
      sub_zero, sub_zero, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/32)]
    congr 1
    ring
  rw [← A]
  calc
    volume (tile δ) ≤ _ := measure_mono cov
    _ ≤ ∑' k, volume ((fun z : Plane => z + shift δ k) ⁻¹' W k) := measure_iUnion_le _
    _ = ∑' k, volume (W k) := tsum_congr fun k => measure_preimage_add_right volume _ _
    _ = volume (⋃ k, W k) := (measure_iUnion dis mw).symm
    _ ≤ volume T := measure_mono (iUnion_subset fun _ => inter_subset_left)
    _ = volume D := measure_toMeasurable D

def loss (U V : Region) := {p : Plane | U p.1 p.2 ∧ ¬ V p.1 p.2}

theorem deletion (R : Room U) (L : Law V f) (B : BoundedOn V f M) (p : 0 ≤ M) :
    ENNReal.ofReal (1 / (2048 * (6*M+1))) ≤ volume (loss U V) := by
  let n : ℕ := ⌊6*M⌋₊ + 1
  have hn : 0 < n := Nat.succ_pos _
  have hb : 6*M < n := by simpa [n] using Nat.lt_floor_add_one (6*M)
  have hu : (n:ℝ) ≤ 6*M+1 := by
    unfold n
    push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ 6*M)]
  let r : ℝ := 1 / (64*n)
  have rp : 0 < r := by unfold r; positivity
  have cap : (n:ℝ)*r ≤ 1/64 := by
    have pos : (0:ℝ) < n := by positivity
    unfold r
    apply le_of_eq
    field_simp
  apply le_trans _ (packing (loss U V) rp (hit R L B hn hb rp cap))
  apply ENNReal.ofReal_le_ofReal
  unfold r
  rw [show (1:ℝ)/(64*n)/32 = 1/(2048*n) by ring]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem firstFloor {g : ℝ} (l : 1/4 ≤ g) (u : g ≤ 1/2)
    (L : Law V f) (B : BoundedOn V f M) (p : 0 ≤ M) :
    ENNReal.ofReal (1 / (2048 * (6*M+1))) ≤ volume (loss (E g) V) :=
  deletion (roomE l u) L B p

theorem planar {k : ℝ} (l : 0 ≤ k) (u : k ≤ 1/4)
    (L : Law V f) (B : BoundedOn V f M) (p : 0 ≤ M) :
    ENNReal.ofReal (1 / (2048 * (6*M+1))) ≤ volume (loss (Zones k) V) :=
  deletion (roomR l u) L B p

def floorAt (k g t : ℝ) : Region := fun x s =>
  1/4 ≤ t ∧ t < 3/4 ∧ E g x s ∧ t-1/2+k ≤ s

theorem tower {k g : ℝ} (uk : k ≤ 1/4) (l : 1/4 ≤ g) (u : g ≤ 1/2)
    (W : ℝ → Region) (F : ℝ → Height) (p : 0 ≤ M)
    (L : ∀ t ∈ Ico (1/4:ℝ) (15/32), Law (W t) (F t))
    (B : ∀ t ∈ Ico (1/4:ℝ) (15/32), BoundedOn (W t) (F t) M) :
    ENNReal.ofReal (7 / (65536 * (6*M+1))) ≤
      volume {z : ℝ × Plane | z.2 ∈ loss (floorAt k g z.1) (W z.1)} := by
  let D := {z : ℝ × Plane | z.2 ∈ loss (floorAt k g z.1) (W z.1)}
  let T := toMeasurable volume D
  let I := Ico (1/4:ℝ) (15/32)
  let w := ENNReal.ofReal (1 / (2048 * (6*M+1)))
  have bound : I.indicator (fun _ => w) ≤ fun t => volume (Prod.mk t ⁻¹' T) := by
    intro t
    by_cases ht : t ∈ I
    · rw [indicator_of_mem ht]
      have ht' : 1/4 ≤ t ∧ t < 15/32 := ht
      have R : Room (floorAt k g t) := by
        constructor
        · intro x s a b c d
          exact ⟨ht'.1, by linarith, (roomE l u).1 x s a b c d, by linarith⟩
        left
        intro x s a b c d
        have Q : Strip (E g) (5/32) := by
          intro v r e h i j
          exact ⟨Or.inl ⟨by linarith,j,v,Or.inl rfl,by linarith,by linarith,by linarith⟩,
            Or.inl ⟨by linarith,j,v,Or.inr rfl,by linarith,by linarith,by linarith⟩⟩
        exact ⟨⟨ht'.1,by linarith,(Q x s a b c d).1,by linarith⟩,
          ⟨ht'.1,by linarith,(Q x s a b c d).2,by linarith⟩⟩
      apply le_trans (deletion R (L t ht) (B t ht) p)
      apply measure_mono
      intro z hz
      change (t,z) ∈ T
      apply subset_toMeasurable volume D
      exact hz
    · rw [indicator_of_notMem ht]
      exact bot_le
  have integral := lintegral_mono (μ := (volume : Measure ℝ)) bound
  rw [lintegral_indicator (show MeasurableSet I from measurableSet_Ico), setLIntegral_const] at integral
  have equality : ENNReal.ofReal (7 / (65536 * (6*M+1))) = w * volume I := by
    unfold w I
    rw [Real.volume_Ico, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have a : 0 < 6*M+1 := by positivity
    field_simp
    ring
  change _ ≤ volume D
  rw [equality, ← measure_toMeasurable D]
  change w * volume I ≤ volume T
  rw [Measure.volume_eq_prod, Measure.prod_apply (show MeasurableSet T from measurableSet_toMeasurable volume D)]
  exact integral

#print axioms firstFloor
#print axioms planar
#print axioms tower
end
end Seam
