import Init
import Std
namespace M03.Reset
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

-- Each pair is a nonnegative integer weight and signed integer score.
def layer (j : Nat) : List (Nat × Int) → Int
  | [] => 0
  | (w,x)::xs => (if j ≤ w then x else 0) + layer j xs

def truncScore (W : Nat) : List (Nat × Int) → Int
  | [] => 0
  | (w,x)::xs => (Int.ofNat (min W w)) * x + truncScore W xs

theorem trunc_zero (xs : List (Nat × Int)) : truncScore 0 xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rcases a with ⟨w,x⟩; simp [truncScore, ih]

theorem trunc_step (W : Nat) (xs : List (Nat × Int)) :
    truncScore (W+1) xs = truncScore W xs + layer (W+1) xs := by
  induction xs with
  | nil => simp [truncScore, layer]
  | cons a xs ih =>
    rcases a with ⟨w,x⟩
    by_cases h : W+1 ≤ w
    · have h' : W ≤ w := by omega
      simp only [truncScore, layer, ih, ite_eq_left h, Nat.min_eq_left h, Nat.min_eq_left h']
      have hmul : Int.ofNat (W+1) * x = Int.ofNat W * x + x := by
        simp [Int.natCast_succ, Int.add_mul]
      rw [hmul]
      omega
    · have h' : w ≤ W := by omega
      simp only [truncScore, layer, ih, ite_eq_right h, Nat.min_eq_right h',
        Nat.min_eq_right (show w ≤ W+1 by omega), Int.zero_add]
      omega

-- Layer-cake selection: exact finite, signed scores are allowed.
theorem good_layer (W : Nat) (xs : List (Nat × Int)) (σ : Int)
    (hW : 0 < W) (h : Int.ofNat W * σ ≤ truncScore W xs) :
    ∃ j : Nat, 1 ≤ j ∧ j ≤ W ∧ σ ≤ layer j xs := by
  induction W with
  | zero => omega
  | succ n ih =>
    by_cases hg : σ ≤ layer (n+1) xs
    · exact ⟨n+1, by omega, by omega, hg⟩
    · rw [trunc_step] at h
      have hmul : Int.ofNat (n+1) * σ = Int.ofNat n * σ + σ := by
        simp [Int.natCast_succ, Int.add_mul]
      rw [hmul] at h
      have hp : Int.ofNat n * σ < truncScore n xs := by omega
      have hn : 0 < n := by
        by_cases hz : n = 0
        · subst n
          simp [trunc_zero] at hp
        · omega
      obtain ⟨j,hj,hjn,hscore⟩ := ih hn (Int.le_of_lt hp)
      exact ⟨j,hj,by omega,hscore⟩

def layerCount (j : Nat) : List (Nat × Int) → Nat
  | [] => 0
  | (w,_)::xs => (if j ≤ w then 1 else 0) + layerCount j xs

theorem layer_count_bound (j : Nat) (xs : List (Nat × Int)) (M : Int)
    (h : ∀ z ∈ xs, z.2 ≤ M) : layer j xs ≤ Int.ofNat (layerCount j xs) * M := by
  induction xs with
  | nil => simp [layer, layerCount]
  | cons a xs ih =>
    rcases a with ⟨w,x⟩
    have hx := h (w,x) (by simp)
    have hi := ih (fun z hz => h z (by simp [hz]))
    by_cases hw : j ≤ w
    · simp only [layer, layerCount, ite_eq_left hw]
      have hm : Int.ofNat (1 + layerCount j xs) * M =
          M + Int.ofNat (layerCount j xs) * M := by
        rw [Nat.add_comm 1]
        simp [Int.natCast_succ, Int.add_mul, Int.add_comm]
      rw [hm]
      omega
    · simp only [layer, layerCount, ite_eq_right hw, Int.zero_add, Nat.zero_add]
      exact hi

theorem large_good_layer (W : Nat) (xs : List (Nat × Int)) (σ M : Int)
    (hW : 0 < W) (h : Int.ofNat W * σ ≤ truncScore W xs)
    (hM : ∀ z ∈ xs, z.2 ≤ M) :
    ∃ j : Nat, 1 ≤ j ∧ j ≤ W ∧ σ ≤ layer j xs ∧
      σ ≤ Int.ofNat (layerCount j xs) * M := by
  obtain ⟨j,hj,hjW,hs⟩ := good_layer W xs σ hW h
  exact ⟨j,hj,hjW,hs,Int.le_trans hs (layer_count_bound j xs M hM)⟩

theorem trunc_equals_full (W : Nat) (xs : List (Nat × Int))
    (h : ∀ z ∈ xs, z.1 ≤ W) :
    truncScore W xs = (xs.map (fun z => Int.ofNat z.1 * z.2)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rcases a with ⟨w,x⟩
    have hw := h (w,x) (by simp)
    have hi := ih (fun z hz => h z (by simp [hz]))
    simp [truncScore, Nat.min_eq_right hw, hi]

def residueDist (p x : Nat) : Nat :=
  min (x % p) (p - x % p)
def tentWeight (p m x : Nat) : Nat := m - residueDist p (x*x)
def tentScore (p m : Nat) : Int :=
  ((List.range p).map (fun x => (tentWeight p m x, 2 * Int.ofNat (tentWeight p m x) - Int.ofNat m))).foldl
    (fun acc z => acc + Int.ofNat z.1 * z.2) 0

theorem tent_bounded (p m x : Nat) : tentWeight p m x ≤ m := Nat.sub_le _ _
theorem tent_positive_support (p m x : Nat) (h : 0 < tentWeight p m x) :
    residueDist p (x*x) < m := by unfold tentWeight at h; omega
theorem tent_positive_small (p m x : Nat) (h : 0 < tentWeight p m x)
    (hm : 4*m ≤ p) : 4 * residueDist p (x*x) < p := by
  have ht := tent_positive_support p m x h
  omega
theorem small_score : 0 < tentScore 257 64 := by decide
def apSignedScore (p m a q len : Nat) : Int :=
  ((List.range len).map (fun i => 2 * Int.ofNat (tentWeight p m (a+q*i)) - Int.ofNat m)).sum

theorem witness_65537 : apSignedScore 65537 16384 0 128 270 = 3488 := by decide
theorem witness_in_range : 0 + 128 * (270-1) < 65537 := by decide

theorem long_ap_step_cap (a q len : Nat)
    (hL : 271 ≤ len) (hin : a+q*(len-1) < 65537) : q ≤ 242 := by
  have hm : q*270 ≤ q*(len-1) := Nat.mul_le_mul_left q (by omega)
  have hp : q*270 ≤ 65536 := by omega
  have ht := (Nat.le_div_iff_mul_le (show 0 < 270 by decide)).mpr hp
  exact ht

-- Generic exact prefix-certificate interface. The executable checker
-- independently constructs the running minimum of all eligible prefixes.
theorem prefix_certificate (L : Nat) (pref lower : Nat → Int)
    (hmin : ∀ i j, i+L ≤ j → lower j ≤ pref i)
    (hcheck : ∀ j, L ≤ j → pref j ≤ lower j)
    (i j : Nat) (hij : i+L ≤ j) : pref j - pref i ≤ 0 := by
  have h := Int.le_trans (hcheck j (by omega)) (hmin i j hij)
  omega

#print axioms witness_65537
#print axioms witness_in_range
#print axioms long_ap_step_cap
#print axioms prefix_certificate
#print axioms trunc_zero
#print axioms trunc_step
#print axioms good_layer
#print axioms layer_count_bound
#print axioms large_good_layer
#print axioms trunc_equals_full
#print axioms tent_bounded
#print axioms tent_positive_support
#print axioms tent_positive_small
#print axioms small_score
end M03.Reset
