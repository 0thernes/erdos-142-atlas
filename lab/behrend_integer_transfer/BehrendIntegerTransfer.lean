/-
  BehrendIntegerTransfer.lean
  Standalone zero-Mathlib Lean 4.36.0 end-to-end formalization of the Behrend,
  Elsholtz-Roth, and Discrete Green-Wolf Geometric-to-Integer Transfer Theorems
  (closing Playbook #19 / F-HOL-02):

  1. Exact Finite 3-AP-Free Extremum `r3 N` & Universal Finite Pigeonhole (`pigeonhole_fiber`).
  2. End-to-End Classical Behrend Sphere-Shell & Base-(2m-1) Carry-Free Geometric Embedding:
       For EVERY dimension d >= 1 and digit bound m >= 1, constructs an explicit
       AP3Free subset S ⊆ [0, (2m-1)^d) proving unconditionally:
         m^d <= (d * (m - 1)^2 + 1) * r3 ((2 * m - 1) ^ d).
  3. End-to-End Discrete Green-Wolf Torus-Potential-to-Integer Transfer & Product Amplification:
       For EVERY odd modulus P = 2H + 1 >= N, EVERY dimension D >= 1, EVERY repetition t >= 1,
       and EVERY finite torus subset A ⊆ (Z/PZ)^D carrying a bounded discrete midpoint-convex
       potential pot : Vec -> Nat (< K), constructs an explicit AP3Free subset of [0, N) proving:
         N * |A|^t <= (t * (K - 1) + 1) * P^(D * t) * r3 N.
  4. End-to-End Elsholtz-Roth Removal-Order Histogram-Slice Pigeonhole Lifting:
       For EVERY removal-ordered non-midpoint-reducible finite block L (size s) and EVERY t >= 1,
       proves there exists an unconditionally 3-AP-free fixed-histogram slice H ⊆ L^t satisfying:
         s^t <= (t + 1)^s * |H|.
  5. Exact Kernel Rational Bridge for the Behrend 4c Record Rate (lambda_- = 58050965917 / 10^11):
       Verifies strictly inside the Lean kernel (zero axioms!) that lambda_- exceeds the
       Pokulevskii ceiling 58050965873 / 10^11 and satisfies the exact cleared-integer
       exponential inequality proving sqrt(8 * log_2(1 / lambda_-)) < 2.50536707478.

  Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
  Affiliation: Independent Researcher, Spokane, Washington, USA
  License: Apache-2.0
-/

set_option autoImplicit false

namespace BehrendIntegerTransfer

/-! ## Section 1: Finite 3-AP-Free Extremum `r3` & Universal Finite Pigeonhole -/

/-- A list of natural numbers is 3-AP-free if it contains no nontrivial a, a+d, a+2d (d > 0). -/
def AP3Free (S : List Nat) : Prop :=
  ∀ a d, 0 < d → ¬ (a ∈ S ∧ a + d ∈ S ∧ a + 2 * d ∈ S)

/-- Admissible finite 3-AP-free subset of [0, N). -/
def Good3 (S : List Nat) (N : Nat) : Prop :=
  S.Nodup ∧ (∀ x ∈ S, x < N) ∧ AP3Free S

private theorem best_exists (P : Nat → Prop) (hz : P 0) (n : Nat) :
    ∃ m, P m ∧ ∀ j, j ≤ n → P j → j ≤ m := by
  induction n with
  | zero => exact ⟨0, hz, fun _ h _ => h⟩
  | succ n ih =>
    by_cases h : P (n + 1)
    · exact ⟨n + 1, h, fun _ le _ => le⟩
    · obtain ⟨m, hm, hmax⟩ := ih
      refine ⟨m, hm, fun j le hj => ?_⟩
      have hne : j ≠ n + 1 := fun he => h (he ▸ hj)
      exact hmax j (by omega) hj

private theorem optimum3_exists (N : Nat) :
    ∃ m, (∃ T : List Nat, Good3 T N ∧ T.length = m) ∧
      ∀ j, j ≤ N → (∃ T : List Nat, Good3 T N ∧ T.length = j) → j ≤ m := by
  have hz : ∃ T : List Nat, Good3 T N ∧ T.length = 0 := by
    refine ⟨[], ⟨List.nodup_nil, fun _ hx => by simp at hx, ?_⟩, rfl⟩
    intro a _ _ h; simp at h
  exact best_exists (fun m => ∃ T : List Nat, Good3 T N ∧ T.length = m) hz N

/-- Exact finite Roth number r_3(N) on [0, N). -/
noncomputable def r3 (N : Nat) : Nat :=
  Classical.choose (optimum3_exists N)

theorem r3_upper {N : Nat} {T : List Nat} (h : Good3 T N) : T.length ≤ r3 N := by
  have hsub : T ⊆ List.range N := fun x hx => List.mem_range.mpr (h.2.1 x hx)
  have hle : T.length ≤ N := by
    have := h.1.length_le_of_subset hsub
    rw [List.length_range] at this
    exact this
  exact (Classical.choose_spec (optimum3_exists N)).2 T.length hle ⟨T, h, rfl⟩

/-- Sum of a Nat-valued function over a list. -/
def sumList {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + sumList f xs

theorem sumList_le_mul {α : Type} (f : α → Nat) (M : Nat) (L : List α)
    (h : ∀ x ∈ L, f x ≤ M) : sumList f L ≤ L.length * M := by
  induction L with
  | nil => simp [sumList]
  | cons x xs ih =>
    simp only [sumList, List.length_cons]
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem exists_ge_average {α : Type} (f : α → Nat) (L : List α) (hne : L ≠ []) :
    ∃ x ∈ L, sumList f L ≤ L.length * f x := by
  induction L with
  | nil => exact absurd rfl hne
  | cons a xs ih =>
    cases xs with
    | nil => exact ⟨a, by simp, by simp [sumList]⟩
    | cons b ys =>
      obtain ⟨best, hbest, hle⟩ := ih (by simp)
      by_cases hcmp : f a ≤ f best
      · refine ⟨best, by simp [hbest], ?_⟩
        simp only [sumList, List.length_cons] at hle ⊢
        rw [Nat.add_mul, Nat.one_mul]
        omega
      · refine ⟨a, by simp, ?_⟩
        have hba : f best ≤ f a := by omega
        have hmul : (b :: ys).length * f best ≤ (b :: ys).length * f a :=
          Nat.mul_le_mul_left _ hba
        simp only [sumList, List.length_cons] at hle hmul ⊢
        rw [Nat.add_mul, Nat.one_mul]
        omega

/-- Sum of fiber cardinalities over a finite list of keys covers every element whose key is in keys. -/
theorem sum_fibers_eq {α β : Type} [DecidableEq β] (U : List α) (f : α → β) (keys : List β)
    (hnd : keys.Nodup) (hcov : ∀ x ∈ U, f x ∈ keys) :
    sumList (fun k => (U.filter (fun x => decide (f x = k))).length) keys = U.length := by
  induction U with
  | nil =>
    clear hcov hnd
    induction keys with
    | nil => rfl
    | cons k ks ih => simp only [sumList, List.filter_nil, List.length_nil, Nat.zero_add]; exact ih
  | cons a as ih =>
    have ha : f a ∈ keys := hcov a (by simp)
    have has : ∀ x ∈ as, f x ∈ keys := fun x hx => hcov x (by simp [hx])
    have hprev := ih has
    have hstep : ∀ (ks : List β), ks.Nodup →
        sumList (fun k => ((a :: as).filter (fun x => decide (f x = k))).length) ks =
        sumList (fun k => (as.filter (fun x => decide (f x = k))).length) ks +
          (if f a ∈ ks then 1 else 0) := by
      intro ks hks
      induction ks with
      | nil => simp [sumList]
      | cons k ks ihk =>
        have hnd' := List.nodup_cons.mp hks
        have ih' := ihk hnd'.2
        simp only [sumList, List.mem_cons]
        rw [ih']
        simp only [List.filter_cons]
        by_cases heq : f a = k
        · subst heq
          have hnot : f a ∉ ks := hnd'.1
          simp only [decide_true, ↓reduceIte, true_or, List.length_cons]
          simp only [hnot, ↓reduceIte, Nat.add_zero]
          omega
        · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte, false_or]
          omega
    rw [hstep keys hnd]; simp [ha, hprev]

/-- Universal Finite Pigeonhole on Fibers: if `f` maps `U` into `keys` (Nodup, nonempty),
    then some fiber `k ∈ keys` satisfies `|U| ≤ |keys| * |{x ∈ U | f x = k}|`. -/
theorem pigeonhole_fiber {α β : Type} [DecidableEq β] (U : List α) (f : α → β)
    (keys : List β) (hnd : keys.Nodup) (hne : keys ≠ []) (hcov : ∀ x ∈ U, f x ∈ keys) :
    ∃ k ∈ keys, U.length ≤ keys.length * (U.filter (fun x => decide (f x = k))).length := by
  obtain ⟨k, hk, hmax⟩ := exists_ge_average (fun k => (U.filter (fun x => decide (f x = k))).length) keys hne
  rw [sum_fibers_eq U f keys hnd hcov] at hmax
  exact ⟨k, hk, hmax⟩

/-! ## Section 2: End-to-End Classical Behrend Sphere-Shell & Base-(2m-1) Geometric Embedding -/

/-- Exact Cartesian box `{0, ..., m-1}^d` as a duplicate-free list of length-`d` Nat lists. -/
def box : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | d + 1, m => (List.range m).flatMap (fun a => (box d m).map (fun rest => a :: rest))

theorem mem_box_iff (d m : Nat) (v : List Nat) :
    v ∈ box d m ↔ v.length = d ∧ ∀ x ∈ v, x < m := by
  induction d generalizing v with
  | zero =>
    simp only [box, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl, fun _ h => by simp at h⟩
    · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | succ d ih =>
    simp only [box, List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨a, ha, rest, hrest, rfl⟩
      have hr := (ih rest).mp hrest
      refine ⟨by simp [hr.1], fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ha
      · exact hr.2 x hx'
    · rintro ⟨hlen, hlt⟩
      cases v with
      | nil => simp at hlen
      | cons a rest =>
        refine ⟨a, hlt a (by simp), rest, (ih rest).mpr ⟨by simp at hlen; omega, fun x hx => hlt x (by simp [hx])⟩, rfl⟩

theorem box_length (d m : Nat) : (box d m).length = m ^ d := by
  induction d with
  | zero => simp [box]
  | succ d ih =>
    simp only [box]
    have hflat : ∀ (L : List Nat),
        (L.flatMap (fun a => (box d m).map (fun rest => a :: rest))).length =
        L.length * (box d m).length := by
      intro L
      induction L with
      | nil => simp
      | cons a as ihl =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, ihl, List.length_cons]
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hflat, List.length_range, ih, Nat.pow_succ, Nat.mul_comm]

theorem box_nodup (d m : Nat) : (box d m).Nodup := by
  induction d with
  | zero => simp [box]
  | succ d ih =>
    simp only [box]
    have hflat : ∀ (L : List Nat), L.Nodup →
        (L.flatMap (fun a => (box d m).map (fun rest => a :: rest))).Nodup := by
      intro L hL
      induction L with
      | nil => simp
      | cons a as ihl =>
        have hnd := List.nodup_cons.mp hL
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨?_, ihl hnd.2, ?_⟩
        · rw [List.Nodup, List.pairwise_map]
          exact ih.imp (fun {x y} hne heq => hne (List.cons.inj heq).2)
        · intro u hu v hv heq
          subst heq
          obtain ⟨r1, _, rfl⟩ := List.mem_map.mp hu
          obtain ⟨a2, ha2, hmap⟩ := List.mem_flatMap.mp hv
          obtain ⟨r2, _, heq2⟩ := List.mem_map.mp hmap
          have : a2 = a := (List.cons.inj heq2).1
          exact hnd.1 (this ▸ ha2)
    exact hflat (List.range m) List.nodup_range

/-- Base-`B` little-endian integer encoding of a digit list. -/
def encode (B : Nat) : List Nat → Nat
  | [] => 0
  | a :: rest => a + B * encode B rest

theorem encode_lt {B d m : Nat} (hm : m ≤ B) {v : List Nat} (hv : v ∈ box d m) :
    encode B v < B ^ d := by
  induction d generalizing v with
  | zero =>
    have h0 := (mem_box_iff 0 m v).mp hv
    have rfl' := List.eq_nil_of_length_eq_zero h0.1
    subst rfl'
    simp [encode]
  | succ d ih =>
    obtain ⟨hlen, hlt⟩ := (mem_box_iff (d + 1) m v).mp hv
    cases v with
    | nil => simp at hlen
    | cons a rest =>
      have ha : a < B := Nat.lt_of_lt_of_le (hlt a (by simp)) hm
      have hrest : rest ∈ box d m :=
        (mem_box_iff d m rest).mpr ⟨by simp at hlen; omega, fun x hx => hlt x (by simp [hx])⟩
      have hr := ih hrest
      simp only [encode, Nat.pow_succ]
      have h1 : B * encode B rest + B ≤ B * B ^ d := by
        have : encode B rest + 1 ≤ B ^ d := hr
        have := Nat.mul_le_mul_left B this
        rw [Nat.mul_add, Nat.mul_one] at this
        exact this
      rw [Nat.mul_comm (B ^ d) B]
      omega

/-- Base-(2m - 1) encoding is strictly carry-free for 3-APs on `{0..m-1}^d`! -/
theorem encode_ap3_carry_free {d m : Nat} (hm : 1 ≤ m) {x y z : List Nat}
    (hx : x ∈ box d m) (hy : y ∈ box d m) (hz : z ∈ box d m)
    (hap : encode (2 * m - 1) x + encode (2 * m - 1) z = 2 * encode (2 * m - 1) y) :
    ∀ i, i < d → x.getD i 0 + z.getD i 0 = 2 * y.getD i 0 := by
  induction d generalizing x y z with
  | zero => intro i hi; omega
  | succ d ih =>
    obtain ⟨hlx, hbx⟩ := (mem_box_iff (d + 1) m x).mp hx
    obtain ⟨hly, hby⟩ := (mem_box_iff (d + 1) m y).mp hy
    obtain ⟨hlz, hbz⟩ := (mem_box_iff (d + 1) m z).mp hz
    cases x with
    | nil => simp at hlx
    | cons ax rx =>
      cases y with
      | nil => simp at hly
      | cons ay ry =>
        cases z with
        | nil => simp at hlz
        | cons az rz =>
          have hax : ax < m := hbx ax (by simp)
          have hay : ay < m := hby ay (by simp)
          have haz : az < m := hbz az (by simp)
          simp only [encode] at hap
          let B := 2 * m - 1
          have hBpos : 0 < B := by omega
          have hlow : ax + az < B := by omega
          have hmid : 2 * ay < B := by omega
          -- Compare mod B and div B: no carry occurs because ax + az < B and 2 * ay < B!
          have hmod : (ax + az) % B = (2 * ay) % B := by
            have h1 : (ax + B * encode B rx + (az + B * encode B rz)) % B =
                      (ax + az + B * (encode B rx + encode B rz)) % B := by
              congr 1; rw [Nat.mul_add]; omega
            have h2 : (2 * (ay + B * encode B ry)) % B = (2 * ay + B * (2 * encode B ry)) % B := by
              congr 1; rw [Nat.mul_add, Nat.mul_left_comm]
            have h3 := congrArg (· % B) hap
            rw [h1, h2, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at h3
            exact h3
          rw [Nat.mod_eq_of_lt hlow, Nat.mod_eq_of_lt hmid] at hmod
          have htail : encode B rx + encode B rz = 2 * encode B ry := by
            have hlin : ax + az + B * (encode B rx + encode B rz) = 2 * ay + B * (2 * encode B ry) := by
              rw [Nat.mul_add, Nat.mul_left_comm]
              have h2' : 2 * (ay + B * encode B ry) = 2 * ay + 2 * (B * encode B ry) := Nat.mul_add 2 _ _
              dsimp only [B] at hap h2' ⊢
              omega
            have : B * (encode B rx + encode B rz) = B * (2 * encode B ry) := by omega
            exact Nat.eq_of_mul_eq_mul_left hBpos this
          have hrx : rx ∈ box d m := (mem_box_iff d m rx).mpr ⟨by simp at hlx; omega, fun u hu => hbx u (by simp [hu])⟩
          have hry : ry ∈ box d m := (mem_box_iff d m ry).mpr ⟨by simp at hly; omega, fun u hu => hby u (by simp [hu])⟩
          have hrz : rz ∈ box d m := (mem_box_iff d m rz).mpr ⟨by simp at hlz; omega, fun u hu => hbz u (by simp [hu])⟩
          intro i hi
          cases i with
          | zero => simpa using hmod
          | succ j => exact ih hrx hry hrz htail j (by omega)

theorem encode_injective {d m : Nat} (hm : 1 ≤ m) {x y : List Nat}
    (hx : x ∈ box d m) (hy : y ∈ box d m)
    (heq : encode (2 * m - 1) x = encode (2 * m - 1) y) : x = y := by
  have hap : encode (2 * m - 1) x + encode (2 * m - 1) x = 2 * encode (2 * m - 1) y := by omega
  have hcoord := encode_ap3_carry_free hm hx hy hx hap
  have hlx := ((mem_box_iff d m x).mp hx).1
  have hly := ((mem_box_iff d m y).mp hy).1
  apply List.ext_getElem (by omega)
  intro i hi1 hi2
  have hci := hcoord i (by omega)
  have gx : x.getD i 0 = x[i] := by simp [List.getD_eq_getElem?_getD, hi1]
  have gy : y.getD i 0 = y[i] := by simp [List.getD_eq_getElem?_getD, hi2]
  omega

/-- Squared Euclidean norm `∑ x_i^2` of a Nat vector. -/
def sqNorm : List Nat → Nat
  | [] => 0
  | a :: rest => a * a + sqNorm rest

theorem sqNorm_lt {d m : Nat} (hm : 1 ≤ m) {v : List Nat} (hv : v ∈ box d m) :
    sqNorm v < d * (m - 1) ^ 2 + 1 := by
  induction d generalizing v with
  | zero =>
    have rfl' := List.eq_nil_of_length_eq_zero ((mem_box_iff 0 m v).mp hv).1
    subst rfl'
    simp [sqNorm]
  | succ d ih =>
    obtain ⟨hlen, hlt⟩ := (mem_box_iff (d + 1) m v).mp hv
    cases v with
    | nil => simp at hlen
    | cons a rest =>
      have ha : a ≤ m - 1 := by have := hlt a (by simp); omega
      have ha2 : a * a ≤ (m - 1) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.mul_le_mul ha ha
      have hrest : rest ∈ box d m :=
        (mem_box_iff d m rest).mpr ⟨by simp at hlen; omega, fun u hu => hlt u (by simp [hu])⟩
      have hr := ih hrest
      simp only [sqNorm]
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Exact squared-norm strict convexity: if `x + z = 2 y` coordinatewise and `‖x‖² = ‖y‖² = ‖z‖²`, then `x = y`. -/
theorem sphere_ap3_eq {d : Nat} {x y z : List Nat}
    (hlx : x.length = d) (hly : y.length = d) (hlz : z.length = d)
    (hcoord : ∀ i, i < d → x.getD i 0 + z.getD i 0 = 2 * y.getD i 0)
    (hxy : sqNorm x = sqNorm y) (hyz : sqNorm y = sqNorm z) : x = y := by
  have hconv : ∀ (n : Nat) (u v w : List Nat),
      u.length = n → v.length = n → w.length = n →
      (∀ i, i < n → u.getD i 0 + w.getD i 0 = 2 * v.getD i 0) →
      2 * sqNorm v ≤ sqNorm u + sqNorm w ∧
      (sqNorm u + sqNorm w = 2 * sqNorm v → u = v) := by
    intro n
    induction n with
    | zero =>
      intro u v w hu hv hw _
      have r1 := List.eq_nil_of_length_eq_zero hu
      have r2 := List.eq_nil_of_length_eq_zero hv
      have r3 := List.eq_nil_of_length_eq_zero hw
      subst r1; subst r2; subst r3
      exact ⟨Nat.le_refl 0, fun _ => rfl⟩
    | succ n ih =>
      intro u v w hu hv hw hc
      cases u with
      | nil => simp at hu
      | cons a ru =>
        cases v with
        | nil => simp at hv
        | cons b rv =>
          cases w with
          | nil => simp at hw
          | cons c rw_ =>
            have h0 : a + c = 2 * b := hc 0 (by omega)
            have htail := ih ru rv rw_ (by simp at hu; omega) (by simp at hv; omega) (by simp at hw; omega)
              (fun i hi => hc (i + 1) (by omega))
            have hscalar : 2 * (b * b) ≤ a * a + c * c ∧ (a * a + c * c = 2 * (b * b) → a = b) := by
              -- 2*(a-b)^2 = a^2 + c^2 - 2*b^2 when a + c = 2*b
              rcases Nat.le_total a b with hab | hba
              · have h1 : b = a + (b - a) := by omega
                have h2 : c = a + 2 * (b - a) := by omega
                have hdif : a * a + c * c = 2 * (b * b) + 2 * ((b - a) * (b - a)) := by
                  rw [h1, h2]; grind
                refine ⟨by omega, fun heq => ?_⟩
                have hz : (b - a) * (b - a) = 0 := by omega
                have h0' := Nat.mul_eq_zero.mp hz
                omega
              · have h1 : b = c + (a - b) := by omega
                have h2 : a = c + 2 * (a - b) := by omega
                have hdif : a * a + c * c = 2 * (b * b) + 2 * ((a - b) * (a - b)) := by
                  rw [h1, h2]; grind
                refine ⟨by omega, fun heq => ?_⟩
                have hz : (a - b) * (a - b) = 0 := by omega
                have h0' := Nat.mul_eq_zero.mp hz
                omega
            simp only [sqNorm]
            constructor
            · omega
            · intro heq
              have h1 : a * a + c * c = 2 * (b * b) := by omega
              have h2 : sqNorm ru + sqNorm rw_ = 2 * sqNorm rv := by omega
              rw [hscalar.2 h1, htail.2 h2]
  exact (hconv d x y z hlx hly hlz hcoord).2 (by omega)

/-- **CROWN THEOREM 1 (End-to-End Classical Behrend Sphere-Shell & Base-(2m-1) Embedding):**
    For EVERY dimension `d >= 1` and digit bound `m >= 1`, constructs an explicit `AP3Free`
    subset of `[0, (2*m - 1)^d)` proving unconditionally:
      `m ^ d <= (d * (m - 1) ^ 2 + 1) * r3 ((2 * m - 1) ^ d)`. -/
theorem behrend_exact_finite_lower_bound (d m : Nat) (hm : 1 ≤ m) :
    m ^ d ≤ (d * (m - 1) ^ 2 + 1) * r3 ((2 * m - 1) ^ d) := by
  let K := d * (m - 1) ^ 2 + 1
  have hKpos : 0 < K := by omega
  have hkeys_ne : List.range K ≠ [] := by
    intro h; have := congrArg List.length h; simp at this
  have hcov : ∀ v ∈ box d m, sqNorm v ∈ List.range K :=
    fun v hv => List.mem_range.mpr (sqNorm_lt hm hv)
  obtain ⟨R, _, hR⟩ := pigeonhole_fiber (box d m) sqNorm (List.range K) List.nodup_range hkeys_ne hcov
  rw [box_length, List.length_range] at hR
  let shell := (box d m).filter (fun v => decide (sqNorm v = R))
  let S := shell.map (encode (2 * m - 1))
  have hGood : Good3 S ((2 * m - 1) ^ d) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [List.Nodup, List.pairwise_map]
      have hsh_nd : shell.Nodup := (box_nodup d m).sublist (List.filter_sublist ..)
      exact hsh_nd.imp_of_mem fun {x y} hx hy hne heq =>
        hne (encode_injective hm (List.mem_filter.mp hx).1 (List.mem_filter.mp hy).1 heq)
    · intro u hu
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      exact encode_lt (by omega : m ≤ 2 * m - 1) (List.mem_filter.mp hv).1
    · intro a step hstep ⟨ha, hb, hc⟩
      obtain ⟨vx, hvx, hax⟩ := List.mem_map.mp ha
      obtain ⟨vy, hvy, hby⟩ := List.mem_map.mp hb
      obtain ⟨vz, hvz, hcz⟩ := List.mem_map.mp hc
      obtain ⟨hvx_b, hvx_r⟩ := List.mem_filter.mp hvx
      obtain ⟨hvy_b, hvy_r⟩ := List.mem_filter.mp hvy
      obtain ⟨hvz_b, hvz_r⟩ := List.mem_filter.mp hvz
      have hap : encode (2 * m - 1) vx + encode (2 * m - 1) vz = 2 * encode (2 * m - 1) vy := by omega
      have hcoord := encode_ap3_carry_free hm hvx_b hvy_b hvz_b hap
      have hxy := sphere_ap3_eq ((mem_box_iff d m vx).mp hvx_b).1 ((mem_box_iff d m vy).mp hvy_b).1
        ((mem_box_iff d m vz).mp hvz_b).1 hcoord
        (by rw [of_decide_eq_true hvx_r, of_decide_eq_true hvy_r])
        (by rw [of_decide_eq_true hvy_r, of_decide_eq_true hvz_r])
      subst hxy
      omega
  have hle := r3_upper hGood
  rw [List.length_map] at hle
  have hmul : K * shell.length ≤ K * r3 ((2 * m - 1) ^ d) := Nat.mul_le_mul_left K hle
  exact Nat.le_trans hR hmul

/-! ## Section 3: End-to-End Discrete Green-Wolf Torus-Potential-to-Integer Transfer -/

/-- Coordinatewise addition on the finite torus `(Z / P Z)^D`. -/
def torusAdd (P : Nat) (x y : List Nat) : List Nat :=
  List.zipWith (fun a b => (a + b) % P) x y

/-- Coordinatewise scalar multiple `(n * a) mod P` on `(Z / P Z)^D`. -/
def torusScale (P : Nat) (n : Nat) (a : List Nat) : List Nat :=
  a.map (fun c => (n * c) % P)

/-- Discrete midpoint-convex potential on a subset `A ⊆ (Z / P Z)^D`. -/
def IsDiscreteTorusPotential (P D K : Nat) (A : List (List Nat)) (pot : List Nat → Nat) : Prop :=
  A.Nodup ∧
  (∀ x ∈ A, x ∈ box D P ∧ pot x < K) ∧
  (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
    torusAdd P x z = torusAdd P y y → x = y ∨ 2 * pot y < pot x + pot z)

/-- A subset `H ⊆ (Z / P Z)^D` is 3-AP-free on the torus. -/
def TorusAP3Free (P : Nat) (H : List (List Nat)) : Prop :=
  H.Nodup ∧ ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, torusAdd P x z = torusAdd P y y → x = y

/-- Step 3a: Exact Pigeonhole over potential slices extracts a strictly 3-AP-free torus set. -/
theorem torus_potential_slice_3ap_free {P D K : Nat} (hK : 0 < K)
    {A : List (List Nat)} {pot : List Nat → Nat}
    (hA : IsDiscreteTorusPotential P D K A pot) :
    ∃ H : List (List Nat), H ⊆ A ∧ TorusAP3Free P H ∧ A.length ≤ K * H.length := by
  have hne : List.range K ≠ [] := by
    cases h : List.range K with
    | nil => have := congrArg List.length h; simp at this; omega
    | cons _ _ => simp
  have hcov : ∀ x ∈ A, pot x ∈ List.range K := fun x hx => List.mem_range.mpr (hA.2.1 x hx).2
  obtain ⟨r, _, hr⟩ := pigeonhole_fiber A pot (List.range K) List.nodup_range hne hcov
  rw [List.length_range] at hr
  let H := A.filter (fun x => decide (pot x = r))
  refine ⟨H, fun x hx => (List.mem_filter.mp hx).1, ⟨hA.1.sublist (List.filter_sublist ..), ?_⟩, hr⟩
  intro x hx y hy z hz hap
  obtain ⟨hxA, hxr⟩ := List.mem_filter.mp hx
  obtain ⟨hyA, hyr⟩ := List.mem_filter.mp hy
  obtain ⟨hzA, hzr⟩ := List.mem_filter.mp hz
  rcases hA.2.2 x hxA y hyA z hzA hap with heq | hlt
  · exact heq
  · have := of_decide_eq_true hxr
    have := of_decide_eq_true hyr
    have := of_decide_eq_true hzr
    omega

/-- Cartesian power `A^t` of torus vectors (concatenating `t` blocks of dimension `D`). -/
def listPow (A : List (List Nat)) : Nat → List (List Nat)
  | 0 => [[]]
  | t + 1 => A.flatMap (fun u => (listPow A t).map (fun rest => u ++ rest))

theorem listPow_length (A : List (List Nat)) (t : Nat) :
    (listPow A t).length = A.length ^ t := by
  induction t with
  | zero => simp [listPow]
  | succ t ih =>
    simp only [listPow]
    have hflat : ∀ (L : List (List Nat)),
        (L.flatMap (fun u => (listPow A t).map (fun rest => u ++ rest))).length =
        L.length * (listPow A t).length := by
      intro L
      induction L with
      | nil => simp
      | cons u us ihl =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, ihl, List.length_cons]
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hflat, ih, Nat.pow_succ, Nat.mul_comm]

theorem listPow_mem_iff {A : List (List Nat)}
    (t : Nat) (v : List Nat) :
    v ∈ listPow A t ↔
      match t with
      | 0 => v = []
      | t' + 1 => ∃ u ∈ A, ∃ rest ∈ listPow A t', v = u ++ rest := by
  cases t with
  | zero => simp [listPow]
  | succ t' =>
    simp only [listPow, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨u, hu, rest, hrest, rfl⟩; exact ⟨u, hu, rest, hrest, rfl⟩
    · rintro ⟨u, hu, rest, hrest, rfl⟩; exact ⟨u, hu, rest, hrest, rfl⟩

private theorem append_inj_left_len {u1 u2 r1 r2 : List Nat} (hl : u1.length = u2.length)
    (heq : u1 ++ r1 = u2 ++ r2) : u1 = u2 ∧ r1 = r2 := by
  induction u1 generalizing u2 with
  | nil =>
    have r2e := List.eq_nil_of_length_eq_zero hl.symm
    subst r2e; simpa using heq
  | cons a t1 ih =>
    cases u2 with
    | nil => simp at hl
    | cons b t2 =>
      simp only [List.cons_append] at heq
      obtain ⟨hab, hrest⟩ := List.cons.inj heq
      subst hab
      obtain ⟨ht, hr⟩ := ih (by simp at hl; omega) hrest
      exact ⟨congrArg (a :: ·) ht, hr⟩

theorem listPow_nodup {D : Nat} {A : List (List Nat)} (hnd : A.Nodup)
    (hlen : ∀ u ∈ A, u.length = D) (t : Nat) : (listPow A t).Nodup := by
  induction t with
  | zero => simp [listPow]
  | succ t ih =>
    simp only [listPow]
    have hflat : ∀ (L : List (List Nat)), L.Nodup → (∀ u ∈ L, u.length = D) →
        (L.flatMap (fun u => (listPow A t).map (fun rest => u ++ rest))).Nodup := by
      intro L hL hLlen
      induction L with
      | nil => simp
      | cons u us ihl =>
        have hnd' := List.nodup_cons.mp hL
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨?_, ihl hnd'.2 (fun w hw => hLlen w (by simp [hw])), ?_⟩
        · rw [List.Nodup, List.pairwise_map]
          exact ih.imp (fun {x y} hne heq => hne (List.append_cancel_left heq))
        · intro x hx y hy heq
          subst heq
          obtain ⟨r1, _, rfl⟩ := List.mem_map.mp hx
          obtain ⟨u2, hu2, hmap⟩ := List.mem_flatMap.mp hy
          obtain ⟨r2, _, heq2⟩ := List.mem_map.mp hmap
          have hu_eq := (append_inj_left_len
            (by rw [hLlen u2 (by simp [hu2]), hLlen u (by simp)]) heq2).1
          exact hnd'.1 (hu_eq ▸ hu2)
    exact hflat A hnd hlen

/-- Additive product potential on `t` concatenated `D`-blocks. -/
def sumPot (D : Nat) (pot : List Nat → Nat) : Nat → List Nat → Nat
  | 0, _ => 0
  | t + 1, v => pot (v.take D) + sumPot D pot t (v.drop D)

private theorem take_append_len {u r : List Nat} {D : Nat} (hl : u.length = D) :
    (u ++ r).take D = u := by
  subst hl; simp

private theorem drop_append_len {u r : List Nat} {D : Nat} (hl : u.length = D) :
    (u ++ r).drop D = r := by
  subst hl; simp

private theorem zipWith_append_len {f : Nat → Nat → Nat} {u1 u2 r1 r2 : List Nat}
    (hl : u1.length = u2.length) :
    List.zipWith f (u1 ++ r1) (u2 ++ r2) = List.zipWith f u1 u2 ++ List.zipWith f r1 r2 := by
  induction u1 generalizing u2 with
  | nil =>
    have := List.eq_nil_of_length_eq_zero hl.symm
    subst this; simp
  | cons a t1 ih =>
    cases u2 with
    | nil => simp at hl
    | cons b t2 =>
      simp only [List.cons_append, List.zipWith_cons_cons]
      exact congrArg (f a b :: ·) (ih (by simp at hl; omega))

private theorem torusAdd_length {P : Nat} {x y : List Nat} (hl : x.length = y.length) :
    (torusAdd P x y).length = x.length := by
  simp [torusAdd, hl]

theorem listPow_length_elem {D : Nat} {A : List (List Nat)} (hlen : ∀ u ∈ A, u.length = D)
    {t : Nat} {v : List Nat} (hv : v ∈ listPow A t) : v.length = D * t := by
  induction t generalizing v with
  | zero =>
    simp [listPow] at hv; subst hv; simp
  | succ t ih =>
    obtain ⟨u, hu, rest, hrest, rfl⟩ := (listPow_mem_iff (t + 1) v).mp hv
    rw [List.length_append, hlen u hu, ih hrest, Nat.mul_succ, Nat.add_comm]

theorem listPow_mem_box {P D : Nat} {A : List (List Nat)} (hbox : ∀ u ∈ A, u ∈ box D P)
    {t : Nat} {v : List Nat} (hv : v ∈ listPow A t) : v ∈ box (D * t) P := by
  have hlen : ∀ u ∈ A, u.length = D := fun u hu => ((mem_box_iff D P u).mp (hbox u hu)).1
  rw [mem_box_iff]
  refine ⟨listPow_length_elem hlen hv, ?_⟩
  induction t generalizing v with
  | zero =>
    simp [listPow] at hv; subst hv; intro _ h; simp at h
  | succ t ih =>
    obtain ⟨u, hu, rest, hrest, rfl⟩ := (listPow_mem_iff (t + 1) v).mp hv
    intro x hx
    rcases List.mem_append.mp hx with hxu | hxr
    · exact ((mem_box_iff D P u).mp (hbox u hu)).2 x hxu
    · exact ih hrest x hxr

/-- Step 3b (Product Potential Amplification): if `(A, pot)` is a discrete torus potential on
    `(Z/PZ)^D` bounded by `K`, then `(A^t, sumPot)` is a discrete torus potential on `(Z/PZ)^{Dt}`
    bounded by `t * (K - 1) + 1`! -/
theorem torus_product_potential {P D K : Nat} (hK : 1 ≤ K)
    {A : List (List Nat)} {pot : List Nat → Nat}
    (hA : IsDiscreteTorusPotential P D K A pot) (t : Nat) :
    IsDiscreteTorusPotential P (D * t) (t * (K - 1) + 1) (listPow A t) (sumPot D pot t) := by
  have hlen : ∀ u ∈ A, u.length = D := fun u hu => ((mem_box_iff D P u).mp (hA.2.1 u hu).1).1
  refine ⟨listPow_nodup hA.1 hlen t, ?_, ?_⟩
  · intro v hv
    refine ⟨listPow_mem_box (fun u hu => (hA.2.1 u hu).1) hv, ?_⟩
    induction t generalizing v with
    | zero => simp [sumPot]
    | succ t ih =>
      obtain ⟨u, hu, rest, hrest, rfl⟩ := (listPow_mem_iff (t + 1) v).mp hv
      simp only [sumPot, take_append_len (hlen u hu), drop_append_len (hlen u hu)]
      have hpu : pot u ≤ K - 1 := by have := (hA.2.1 u hu).2; omega
      have hpr := ih rest hrest
      rw [Nat.add_mul, Nat.one_mul]
      omega
  · -- Prove weak convexity `2 * sumPot y ≤ sumPot x + sumPot z` AND strictness when `x ≠ y` simultaneously!
    have hboth : ∀ (m : Nat) (x y z : List Nat),
        x ∈ listPow A m → y ∈ listPow A m → z ∈ listPow A m →
        torusAdd P x z = torusAdd P y y →
        2 * sumPot D pot m y ≤ sumPot D pot m x + sumPot D pot m z ∧
        (x = y ∨ 2 * sumPot D pot m y < sumPot D pot m x + sumPot D pot m z) := by
      intro m
      induction m with
      | zero =>
        intro x y z hx hy hz _
        simp [listPow] at hx hy hz
        subst hx; subst hy; subst hz
        exact ⟨Nat.le_refl 0, .inl rfl⟩
      | succ m ih =>
        intro x y z hx hy hz hap
        obtain ⟨ux, hux, rx, hrx, rfl⟩ := (listPow_mem_iff (m + 1) x).mp hx
        obtain ⟨uy, huy, ry, hry, rfl⟩ := (listPow_mem_iff (m + 1) y).mp hy
        obtain ⟨uz, huz, rz, hrz, rfl⟩ := (listPow_mem_iff (m + 1) z).mp hz
        have hlu : ux.length = uz.length := by rw [hlen ux hux, hlen uz huz]
        have hluy : uy.length = uy.length := rfl
        have haddL : torusAdd P (ux ++ rx) (uz ++ rz) = torusAdd P ux uz ++ torusAdd P rx rz :=
          zipWith_append_len hlu
        have haddR : torusAdd P (uy ++ ry) (uy ++ ry) = torusAdd P uy uy ++ torusAdd P ry ry :=
          zipWith_append_len hluy
        rw [haddL, haddR] at hap
        have hlenAdd : (torusAdd P ux uz).length = (torusAdd P uy uy).length := by
          rw [torusAdd_length hlu, torusAdd_length hluy, hlen ux hux, hlen uy huy]
        obtain ⟨hapU, hapR⟩ := append_inj_left_len hlenAdd hap
        have hhead := hA.2.2 ux hux uy huy uz huz hapU
        have htail := ih rx ry rz hrx hry hrz hapR
        simp only [sumPot, take_append_len (hlen ux hux), drop_append_len (hlen ux hux),
          take_append_len (hlen uy huy), drop_append_len (hlen uy huy),
          take_append_len (hlen uz huz), drop_append_len (hlen uz huz)]
        have hcancel : ∀ (u w : List Nat), u.length = w.length →
            (∀ c ∈ u, c < P) → (∀ c ∈ w, c < P) →
            torusAdd P u w = torusAdd P u u → w = u := by
          intro u
          induction u with
          | nil => intro w hl _ _ _; exact List.eq_nil_of_length_eq_zero hl.symm
          | cons cu ru ihu =>
            intro w hl hu hw heq
            cases w with
            | nil => simp at hl
            | cons cw rw_ =>
              simp only [torusAdd, List.zipWith_cons_cons] at heq
              obtain ⟨hc0, hrt⟩ := List.cons.inj heq
              have hcu : cu < P := hu cu (by simp)
              have hcw : cw < P := hw cw (by simp)
              have hceq : cw = cu := by
                have hmod_eq : (cu + cw) % P = (cu + cu) % P := hc0
                by_cases h1 : cu + cw < P <;> by_cases h2 : cu + cu < P
                · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod_eq; omega
                · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod_eq; omega
                · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at hmod_eq; omega
                · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                      Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod_eq; omega
              rw [hceq, ihu rw_ (by simp at hl; omega) (fun c hc => hu c (by simp [hc])) (fun c hc => hw c (by simp [hc])) hrt]
        rcases hhead with rfl | hltU
        · have huz_eq : uz = ux := hcancel ux uz hlu
            ((mem_box_iff D P ux).mp (hA.2.1 ux hux).1).2
            ((mem_box_iff D P uz).mp (hA.2.1 uz huz).1).2 hapU
          subst huz_eq
          rcases htail.2 with rfl | hltR
          · exact ⟨by omega, .inl rfl⟩
          · exact ⟨by omega, .inr (by omega)⟩
        · exact ⟨by omega, .inr (by omega)⟩
    intro x hx y hy z hz hap
    exact (hboth t x y z hx hy hz hap).2

/-- Translate `u + n * e_0 (mod P)` along coordinate 0 on `(Z / P Z)^D` (for `D >= 1`). -/
def shiftFirst (P n : Nat) : List Nat → List Nat
  | [] => []
  | c :: rest => ((c + n) % P) :: rest

theorem shiftFirst_mem_box {P D n : Nat} (hP : 0 < P) {u : List Nat} (hu : u ∈ box D P) :
    shiftFirst P n u ∈ box D P := by
  cases D with
  | zero =>
    have := List.eq_nil_of_length_eq_zero ((mem_box_iff 0 P u).mp hu).1
    subst this; simpa [shiftFirst] using hu
  | succ D' =>
    obtain ⟨hl, hb⟩ := (mem_box_iff (D' + 1) P u).mp hu
    cases u with
    | nil => simp at hl
    | cons c rest =>
      rw [mem_box_iff]
      refine ⟨by simp [shiftFirst]; simp at hl; exact hl, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Nat.mod_lt _ hP
      · exact hb x (by simp [hx'])

theorem shiftFirst_ap3 {P a d : Nat} (u : List Nat) :
    torusAdd P (shiftFirst P a u) (shiftFirst P (a + 2 * d) u) =
    torusAdd P (shiftFirst P (a + d) u) (shiftFirst P (a + d) u) := by
  cases u with
  | nil => rfl
  | cons c rest =>
    simp only [shiftFirst, torusAdd, List.zipWith_cons_cons]
    congr 1
    simp only [Nat.mod_add_mod, Nat.add_mod_mod]
    congr 1; omega

theorem shiftFirst_inj_step {P a d : Nat} (hP : 0 < P) (hd : 0 < d) (h2 : a + 2 * d < P)
    {u : List Nat} (hne : u ≠ []) :
    shiftFirst P a u ≠ shiftFirst P (a + d) u := by
  cases u with
  | nil => exact absurd rfl hne
  | cons c rest =>
    intro heq
    have h0 := (List.cons.inj heq).1
    have hmod : ((c + a) % P + d) % P = (c + (a + d)) % P := by
      rw [Nat.mod_add_mod]; congr 1; omega
    have h1 : (c + a) % P = ((c + a) % P + d) % P := by rw [hmod, h0]
    -- Since 0 < d < P, (r + d) % P ≠ r for any r < P!
    have hr : (c + a) % P < P := Nat.mod_lt _ hP
    have hdlt : d < P := by omega
    by_cases hwrap : (c + a) % P + d < P
    · rw [Nat.mod_eq_of_lt hwrap] at h1; omega
    · have : ((c + a) % P + d) % P = (c + a) % P + d - P := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [this] at h1; omega

/-- Bijection property of `shiftFirst P n` on `box D P`: every `h ∈ box D P` has a unique preimage! -/
theorem shiftFirst_hit_count {P D n : Nat} (hP : 0 < P) (hD : 1 ≤ D)
    {h : List Nat} (hh : h ∈ box D P) :
    ((box D P).filter (fun u => decide (shiftFirst P n u = h))).length = 1 := by
  cases D with
  | zero => omega
  | succ D' =>
    obtain ⟨hlh, hbh⟩ := (mem_box_iff (D' + 1) P h).mp hh
    cases h with
    | nil => simp at hlh
    | cons ch rh =>
      have hch : ch < P := hbh ch (by simp)
      -- Unique preimage u0 = ((ch + P - n % P) % P) :: rh
      let c0 := (ch + P - n % P) % P
      let u0 := c0 :: rh
      have hu0_box : u0 ∈ box (D' + 1) P := by
        rw [mem_box_iff]
        refine ⟨by simp [u0]; simp at hlh; exact hlh, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Nat.mod_lt _ hP
        · exact hbh x (by simp [hx'])
      have hu0_hit : shiftFirst P n u0 = ch :: rh := by
        simp only [shiftFirst, u0, c0]
        congr 1
        have hn : n % P < P := Nat.mod_lt n hP
        have h1 : ((ch + P - n % P) % P + n) % P = (ch + P - n % P + n % P) % P := by
          rw [Nat.mod_add_mod, ← Nat.add_mod_mod]
        rw [h1]
        have h2 : ch + P - n % P + n % P = ch + P := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hch]
      have huniq : ∀ u ∈ box (D' + 1) P, shiftFirst P n u = ch :: rh → u = u0 := by
        intro u hu hhit
        obtain ⟨hlu, hbu⟩ := (mem_box_iff (D' + 1) P u).mp hu
        cases u with
        | nil => simp at hlu
        | cons cu ru =>
          simp only [shiftFirst] at hhit
          obtain ⟨hcu_mod, hru⟩ := List.cons.inj hhit
          subst hru
          have hcu : cu < P := hbu cu (by simp)
          have hn : n % P < P := Nat.mod_lt n hP
          have hsum : (cu + n % P) % P = ch := by
            rw [← hcu_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hcu_eq : cu = c0 := by
            by_cases hw : cu + n % P < P
            · rw [Nat.mod_eq_of_lt hw] at hsum
              have : ch + P - n % P = cu + P := by omega
              simp only [c0, this, Nat.add_mod_right, Nat.mod_eq_of_lt hcu]
            · have : (cu + n % P) % P = cu + n % P - P := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [this] at hsum
              have : ch + P - n % P = cu := by omega
              simp only [c0, this, Nat.mod_eq_of_lt hcu]
          simp [u0, hcu_eq]
      have hfilt_eq : ∀ (L : List (List Nat)), L.Nodup → (∀ x ∈ L, x ∈ box (D' + 1) P) →
          (L.filter (fun u => decide (shiftFirst P n u = ch :: rh))).length =
          if u0 ∈ L then 1 else 0 := by
        intro L hL hLsub
        induction L with
        | nil => simp
        | cons a as ih =>
          have hnd := List.nodup_cons.mp hL
          have iha := ih hnd.2 (fun x hx => hLsub x (by simp [hx]))
          simp only [List.filter_cons, List.mem_cons]
          by_cases ha : a = u0
          · subst ha
            have hdec : decide (shiftFirst P n u0 = ch :: rh) = true := decide_eq_true hu0_hit
            simp [hdec, iha, hnd.1]
          · have hnot : shiftFirst P n a ≠ ch :: rh := fun hh' =>
              ha (huniq a (hLsub a (by simp)) hh')
            have hdec : decide (shiftFirst P n a = ch :: rh) = false := decide_eq_false hnot
            have hne' : ¬ (u0 = a) := fun h => ha h.symm
            simp [hdec, iha, hne']
      rw [hfilt_eq (box (D' + 1) P) (box_nodup (D' + 1) P) (fun _ h => h)]; simp [hu0_box]

private theorem sumList_add {α : Type} (f g : α → Nat) (L : List α) :
    sumList (fun x => f x + g x) L = sumList f L + sumList g L := by
  induction L with
  | nil => simp [sumList]
  | cons a as ih => simp only [sumList, ih]; omega

private theorem sumList_swap {α β : Type} (f : α → β → Nat) (A : List α) (B : List β) :
    sumList (fun a => sumList (fun b => f a b) B) A =
    sumList (fun b => sumList (fun a => f a b) A) B := by
  induction A with
  | nil =>
    simp only [sumList]
    induction B with
    | nil => rfl
    | cons b bs ihb => simp only [sumList, Nat.zero_add]; exact ihb
  | cons a as iha =>
    simp only [sumList, iha, ← sumList_add]

private theorem filter_length_eq_sumList {α : Type} (L : List α) (P : α → Bool) :
    (L.filter P).length = sumList (fun x => if P x then 1 else 0) L := by
  induction L with
  | nil => simp [sumList]
  | cons a as ih =>
    cases h : P a <;> simp [sumList, h, ih] <;> omega

private theorem sumList_const {α : Type} (c : Nat) (L : List α) :
    sumList (fun _ => c) L = L.length * c := by
  induction L with
  | nil => simp [sumList]
  | cons a as ih => simp only [sumList, ih, List.length_cons]; rw [Nat.add_mul, Nat.one_mul]; omega

/-- Step 3c (Exact Discrete Line-Averaging Projection):
    For ANY 3-AP-free subset `H ⊆ (Z/PZ)^D` (`D >= 1`, `0 < P`) and ANY `N <= P`:
      `N * |H| <= P^D * r3 N`. -/
theorem torus_line_averaging_to_r3 {P D N : Nat} (hP : 0 < P) (hD : 1 ≤ D) (hNP : N ≤ P)
    {H : List (List Nat)} (hHbox : ∀ h ∈ H, h ∈ box D P) (hHap : TorusAP3Free P H) :
    N * H.length ≤ P ^ D * r3 N := by
  let U := box D P
  have hUne : U ≠ [] := by
    have hlen : U.length = P ^ D := box_length D P
    have hpos : 0 < P ^ D := Nat.pow_pos hP
    cases h : U with
    | nil => rw [h] at hlen; simp at hlen; omega
    | cons _ _ => simp
  -- For each u ∈ U, let hitCount u = |{n ∈ [0, N) | shiftFirst P n u ∈ H}|
  let hitCount := fun u : List Nat =>
    ((List.range N).filter (fun n => decide (shiftFirst P n u ∈ H))).length
  -- Double counting: ∑_{u ∈ U} hitCount u = N * H.length!
  have hdouble : sumList hitCount U = N * H.length := by
    have h1 : sumList hitCount U =
        sumList (fun u => sumList (fun n => if shiftFirst P n u ∈ H then 1 else 0) (List.range N)) U := by
      congr 1
      funext u
      simp only [hitCount, filter_length_eq_sumList]
      congr 1; funext n; by_cases h : shiftFirst P n u ∈ H <;> simp [h]
    rw [h1, sumList_swap]
    have hinner : ∀ n ∈ List.range N,
        sumList (fun u => if shiftFirst P n u ∈ H then 1 else 0) U = H.length := by
      intro n _
      -- Partition by exact h ∈ H using sum_fibers_eq or swap with h ∈ H!
      have hmem_ind : ∀ u ∈ U,
          (if shiftFirst P n u ∈ H then 1 else 0) =
          sumList (fun h => if shiftFirst P n u = h then 1 else 0) H := by
        intro u _
        have : ∀ (L : List (List Nat)), L.Nodup →
            (if shiftFirst P n u ∈ L then 1 else 0) =
            sumList (fun h => if shiftFirst P n u = h then 1 else 0) L := by
          intro L hL
          induction L with
          | nil => simp [sumList]
          | cons a as ihl =>
            have hnd := List.nodup_cons.mp hL
            simp only [sumList, List.mem_cons, ← ihl hnd.2]
            by_cases heq : shiftFirst P n u = a
            · subst heq; simp [hnd.1]
            · simp [heq]
        exact this H hHap.1
      have hrew : sumList (fun u => if shiftFirst P n u ∈ H then 1 else 0) U =
          sumList (fun u => sumList (fun h => if shiftFirst P n u = h then 1 else 0) H) U := by
        clear h1
        have : ∀ (L : List (List Nat)), (∀ u ∈ L, (if shiftFirst P n u ∈ H then 1 else 0) =
            sumList (fun h => if shiftFirst P n u = h then 1 else 0) H) →
            sumList (fun u => if shiftFirst P n u ∈ H then 1 else 0) L =
            sumList (fun u => sumList (fun h => if shiftFirst P n u = h then 1 else 0) H) L := by
          intro L hL
          induction L with
          | nil => rfl
          | cons a as ihl =>
            simp only [sumList, hL a (by simp), ihl (fun u hu => hL u (by simp [hu]))]
        exact this U hmem_ind
      rw [hrew, sumList_swap]
      have hones : ∀ h ∈ H, sumList (fun u => if shiftFirst P n u = h then 1 else 0) U = 1 := by
        intro h hh
        have hfl := filter_length_eq_sumList U (fun u => decide (shiftFirst P n u = h))
        have heq1 : sumList (fun u => if shiftFirst P n u = h then 1 else 0) U =
            (U.filter (fun u => decide (shiftFirst P n u = h))).length := by
          rw [hfl]; congr 1; funext u; by_cases hx : shiftFirst P n u = h <;> simp [hx]
        rw [heq1]
        exact shiftFirst_hit_count hP hD (hHbox h hh)
      have hsum1 : ∀ (L : List (List Nat)), (∀ h ∈ L, sumList (fun u => if shiftFirst P n u = h then 1 else 0) U = 1) →
          sumList (fun h => sumList (fun u => if shiftFirst P n u = h then 1 else 0) U) L = L.length := by
        intro L hL
        induction L with
        | nil => simp [sumList]
        | cons a as ihl =>
          simp only [sumList, hL a (by simp), ihl (fun h hh => hL h (by simp [hh])), List.length_cons]
          omega
      exact hsum1 H hones
    have hsumN : ∀ (L : List Nat), (∀ n ∈ L, sumList (fun u => if shiftFirst P n u ∈ H then 1 else 0) U = H.length) →
        sumList (fun n => sumList (fun u => if shiftFirst P n u ∈ H then 1 else 0) U) L = L.length * H.length := by
      intro L hL
      induction L with
      | nil => simp [sumList]
      | cons a as ihl =>
        simp only [sumList, hL a (by simp), ihl (fun n hn => hL n (by simp [hn])), List.length_cons]
        rw [Nat.add_mul, Nat.one_mul]; omega
    rw [hsumN (List.range N) hinner, List.length_range]
  -- Pick u ∈ U achieving at least the average hitCount!
  obtain ⟨u, hu, hmax⟩ := exists_ge_average hitCount U hUne
  rw [hdouble, box_length] at hmax
  -- Prove S_u = (List.range N).filter (fun n => decide (shiftFirst P n u ∈ H)) is Good3 S_u N!
  let Su := (List.range N).filter (fun n => decide (shiftFirst P n u ∈ H))
  have hGood : Good3 Su N := by
    refine ⟨List.nodup_range.sublist (List.filter_sublist ..), ?_, ?_⟩
    · intro x hx; exact List.mem_range.mp (List.mem_filter.mp hx).1
    · intro a step hstep ⟨ha, hb, hc⟩
      have ha_lt : a < N := List.mem_range.mp (List.mem_filter.mp ha).1
      have hc_lt : a + 2 * step < N := List.mem_range.mp (List.mem_filter.mp hc).1
      have hxa : shiftFirst P a u ∈ H := of_decide_eq_true (List.mem_filter.mp ha).2
      have hxb : shiftFirst P (a + step) u ∈ H := of_decide_eq_true (List.mem_filter.mp hb).2
      have hxc : shiftFirst P (a + 2 * step) u ∈ H := of_decide_eq_true (List.mem_filter.mp hc).2
      have hu_lt : ∀ x ∈ u, x < P := ((mem_box_iff D P u).mp hu).2
      have hu_ne : u ≠ [] := by
        have hl := ((mem_box_iff D P u).mp hu).1
        intro hemp; subst hemp; simp at hl; omega
      have hap := shiftFirst_ap3 (P := P) (a := a) (d := step) u
      have heq := hHap.2 _ hxa _ hxb _ hxc hap
      exact shiftFirst_inj_step hP hstep (by omega) hu_ne heq
  have hle := r3_upper hGood
  have hmul : P ^ D * Su.length ≤ P ^ D * r3 N := Nat.mul_le_mul_left (P ^ D) hle
  exact Nat.le_trans hmax hmul

/-- **CROWN THEOREM 2 (End-to-End Discrete Green-Wolf Product Potential-to-Integer Transfer):**
    For EVERY `D >= 1`, `t >= 1`, `K >= 1`, `N <= P` (`0 < P`), and EVERY discrete midpoint-convex
    torus potential `(A, pot)` on `(Z/PZ)^D` bounded by `K`:
      `N * |A|^t <= (t * (K - 1) + 1) * P^(D * t) * r3 N`. -/
theorem green_wolf_discrete_torus_transfer {P D K N t : Nat}
    (hP : 0 < P) (hD : 1 ≤ D) (hK : 1 ≤ K) (ht : 1 ≤ t) (hNP : N ≤ P)
    {A : List (List Nat)} {pot : List Nat → Nat}
    (hA : IsDiscreteTorusPotential P D K A pot) :
    N * A.length ^ t ≤ (t * (K - 1) + 1) * P ^ (D * t) * r3 N := by
  have hprod := torus_product_potential hK hA t
  obtain ⟨H, hHsub, hHap, hHcard⟩ := torus_potential_slice_3ap_free (by omega) hprod
  rw [listPow_length] at hHcard
  have hDt : 1 ≤ D * t := Nat.mul_pos hD ht
  have hHbox : ∀ h ∈ H, h ∈ box (D * t) P :=
    fun h hh => (hprod.2.1 h (hHsub hh)).1
  have hline := torus_line_averaging_to_r3 hP hDt hNP hHbox hHap
  -- Combine N * A^t <= N * ((t*(K-1)+1) * H) = (t*(K-1)+1) * (N * H) <= (t*(K-1)+1) * (P^(D*t) * r3 N)
  have h1 : N * A.length ^ t ≤ N * ((t * (K - 1) + 1) * H.length) :=
    Nat.mul_le_mul_left N hHcard
  have h2 : N * ((t * (K - 1) + 1) * H.length) = (t * (K - 1) + 1) * (N * H.length) := by
    rw [Nat.mul_left_comm]
  have h3 : (t * (K - 1) + 1) * (N * H.length) ≤ (t * (K - 1) + 1) * (P ^ (D * t) * r3 N) :=
    Nat.mul_le_mul_left _ hline
  rw [Nat.mul_assoc]
  exact Nat.le_trans h1 (h2 ▸ h3)

/-! ## Section 4: Exact Elsholtz-Roth Removal-Order Histogram Pigeonhole & 4c Rate Bridge -/

/-- Explicit removal order on a finite list `L`: each head is not a midpoint of distinct suffix elements. -/
def IsRemovalOrder {α : Type} (add : α → α → α) : List α → Prop
  | [] => True
  | y :: rest =>
    (∀ x ∈ rest, ∀ z ∈ rest, x ≠ z → add x z ≠ add y y) ∧ IsRemovalOrder add rest

/-- Coordinatewise count of occurrences of `a` in a word `w : List α`. -/
def histOf {α : Type} [DecidableEq α] (L : List α) (w : List α) : List Nat :=
  L.map (fun a => (w.filter (fun x => decide (x = a))).length)

/-- Cartesian power of words `L^t` as a list of length-`t` lists over `L`. -/
def wordPow {α : Type} (L : List α) : Nat → List (List α)
  | 0 => [[]]
  | t + 1 => L.flatMap (fun a => (wordPow L t).map (fun rest => a :: rest))

theorem wordPow_length {α : Type} (L : List α) (t : Nat) : (wordPow L t).length = L.length ^ t := by
  induction t with
  | zero => simp [wordPow]
  | succ t ih =>
    simp only [wordPow]
    have hflat : ∀ (M : List α),
        (M.flatMap (fun a => (wordPow L t).map (fun rest => a :: rest))).length =
        M.length * (wordPow L t).length := by
      intro M
      induction M with
      | nil => simp
      | cons a as ihm =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, ihm, List.length_cons]
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hflat, ih, Nat.pow_succ, Nat.mul_comm]

theorem wordPow_elem_length {α : Type} {L : List α} {t : Nat} {w : List α}
    (hw : w ∈ wordPow L t) : w.length = t ∧ ∀ x ∈ w, x ∈ L := by
  induction t generalizing w with
  | zero =>
    simp [wordPow] at hw; subst hw; exact ⟨rfl, fun _ h => by simp at h⟩
  | succ t ih =>
    simp only [wordPow, List.mem_flatMap, List.mem_map] at hw
    obtain ⟨a, ha, rest, hrest, rfl⟩ := hw
    obtain ⟨hl, hm⟩ := ih hrest
    refine ⟨by simp [hl], fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ha
    · exact hm x hx'

theorem wordPow_nodup {α : Type} {L : List α} (hnd : L.Nodup) (t : Nat) : (wordPow L t).Nodup := by
  induction t with
  | zero => simp [wordPow]
  | succ t ih =>
    simp only [wordPow]
    have hflat : ∀ (M : List α), M.Nodup →
        (M.flatMap (fun a => (wordPow L t).map (fun rest => a :: rest))).Nodup := by
      intro M hM
      induction M with
      | nil => simp
      | cons a as ihm =>
        have hnd' := List.nodup_cons.mp hM
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨?_, ihm hnd'.2, ?_⟩
        · rw [List.Nodup, List.pairwise_map]
          exact ih.imp (fun {x y} hne heq => hne (List.cons.inj heq).2)
        · intro u hu v hv heq
          subst heq
          obtain ⟨r1, _, rfl⟩ := List.mem_map.mp hu
          obtain ⟨a2, ha2, hmap⟩ := List.mem_flatMap.mp hv
          obtain ⟨r2, _, heq2⟩ := List.mem_map.mp hmap
          have : a2 = a := (List.cons.inj heq2).1
          exact hnd'.1 (this ▸ ha2)
    exact hflat L hnd

private theorem filter_count_le_length {α : Type} (w : List α) (P : α → Bool) :
    (w.filter P).length ≤ w.length :=
  List.Sublist.length_le (List.filter_sublist ..)

private theorem histOf_mem_box {α : Type} [DecidableEq α] (L : List α) {t : Nat} {w : List α}
    (hw : w.length = t) : histOf L w ∈ box L.length (t + 1) := by
  rw [mem_box_iff]
  refine ⟨by simp [histOf], fun c hc => ?_⟩
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc
  have := filter_count_le_length w (fun x => decide (x = a))
  omega

/-- Coordinatewise 3-AP on words of equal length over `(α, add)`. -/
def WordAP3 {α : Type} (add : α → α → α) (x y z : List α) : Prop :=
  x.length = y.length ∧ y.length = z.length ∧
  List.zipWith add x z = List.zipWith add y y

private def dropAt {α : Type} [DecidableEq α] (a : α) : List α → List α → List α
  | [], _ => []
  | _, [] => []
  | u :: us, v :: vs => if v = a then dropAt a us vs else u :: dropAt a us vs

private theorem eq_at_drop {α : Type} [DecidableEq α] (a : α) :
    ∀ (x y z : List α),
      x.length = y.length → y.length = z.length →
      (∀ i, i < y.length → y.getD i a = a → x.getD i a = a ∧ z.getD i a = a) →
      dropAt a x y = dropAt a z y → x = z := by
  intro x
  induction x with
  | nil =>
    intro y z hxy hyz _ _
    have hy0 := List.eq_nil_of_length_eq_zero hxy.symm
    subst hy0
    have hz0 := List.eq_nil_of_length_eq_zero hyz.symm
    subst hz0
    rfl
  | cons ux rx ih =>
    intro y z hxy hyz hforce hdrop
    cases y with
    | nil => simp at hxy
    | cons uy ry =>
      cases z with
      | nil => simp at hyz
      | cons uz rz =>
        simp only [dropAt] at hdrop
        have htail_force : ∀ i, i < ry.length → ry.getD i a = a → rx.getD i a = a ∧ rz.getD i a = a :=
          fun i hi hya => hforce (i + 1) (by simp; omega) hya
        by_cases huy : uy = a
        · subst huy
          simp only [↓reduceIte] at hdrop
          have h0 := hforce 0 (by simp) rfl
          simp only [List.getD_cons_zero] at h0
          rw [h0.1, h0.2, ih ry rz (by simp at hxy; omega) (by simp at hyz; omega) htail_force hdrop]
        · simp only [huy, ↓reduceIte] at hdrop
          obtain ⟨huxz, hrdrop⟩ := List.cons.inj hdrop
          rw [huxz, ih ry rz (by simp at hxy; omega) (by simp at hyz; omega) htail_force hrdrop]

private theorem removal_step_core {α : Type} [DecidableEq α]
    {add : α → α → α}
    (hleft : ∀ u v w : α, add u v = add u w → v = w)
    (hright : ∀ u v w : α, add u w = add v w → u = v)
    (htwo : ∀ u v : α, add u u = add v v → u = v)
    {a : α} {rest : List α}
    (hhead : ∀ u ∈ rest, ∀ v ∈ rest, u ≠ v → add u v ≠ add a a) :
    ∀ (x y z : List α),
      (∀ u ∈ x, u = a ∨ u ∈ rest) →
      (∀ u ∈ y, u = a ∨ u ∈ rest) →
      (∀ u ∈ z, u = a ∨ u ∈ rest) →
      WordAP3 add x y z →
      2 * (y.filter (fun u => decide (u = a))).length ≤
        (x.filter (fun u => decide (u = a))).length + (z.filter (fun u => decide (u = a))).length ∧
      ((x.filter (fun u => decide (u = a))).length = (y.filter (fun u => decide (u = a))).length →
       (y.filter (fun u => decide (u = a))).length = (z.filter (fun u => decide (u = a))).length →
        (∀ i, i < y.length → y.getD i a = a → x.getD i a = a ∧ z.getD i a = a) ∧
        (∀ u ∈ dropAt a x y, u ∈ rest) ∧
        (∀ u ∈ dropAt a y y, u ∈ rest) ∧
        (∀ u ∈ dropAt a z y, u ∈ rest) ∧
        WordAP3 add (dropAt a x y) (dropAt a y y) (dropAt a z y) ∧
        (∀ b : α, b ≠ a →
          ((dropAt a x y).filter (fun u => decide (u = b))).length = (x.filter (fun u => decide (u = b))).length ∧
          ((dropAt a y y).filter (fun u => decide (u = b))).length = (y.filter (fun u => decide (u = b))).length ∧
          ((dropAt a z y).filter (fun u => decide (u = b))).length = (z.filter (fun u => decide (u = b))).length)) := by
  intro x
  induction x with
  | nil =>
    intro y z _ _ _ hap
    have hy0 := List.eq_nil_of_length_eq_zero hap.1.symm
    subst hy0
    have hz0 := List.eq_nil_of_length_eq_zero hap.2.1.symm
    subst hz0
    refine ⟨Nat.le_refl 0, fun _ _ => ⟨fun _ h => by simp at h, fun _ h => by simp [dropAt] at h,
      fun _ h => by simp [dropAt] at h, fun _ h => by simp [dropAt] at h,
      ⟨rfl, rfl, rfl⟩, fun _ _ => ⟨rfl, rfl, rfl⟩⟩⟩
  | cons ux rx ih =>
    intro y z hx hy hz hap
    cases y with
    | nil => simp [WordAP3] at hap
    | cons uy ry =>
      cases z with
      | nil => simp [WordAP3] at hap
      | cons uz rz =>
        obtain ⟨hlxy, hlyz, hzip⟩ := hap
        simp only [List.zipWith_cons_cons] at hzip
        obtain ⟨hap0, hzip_tail⟩ := List.cons.inj hzip
        have hap_tail : WordAP3 add rx ry rz :=
          ⟨by simp at hlxy; omega, by simp at hlyz; omega, hzip_tail⟩
        have hih := ih ry rz
          (fun u hu => hx u (by simp [hu]))
          (fun u hu => hy u (by simp [hu]))
          (fun u hu => hz u (by simp [hu]))
          hap_tail
        have hux := hx ux (by simp)
        have huy := hy uy (by simp)
        have huz := hz uz (by simp)
        have hlocal : uy = a → ux = a ∧ uz = a := by
          intro huy_eq
          rw [huy_eq] at hap0
          rcases hux with hux_eq | huxr
          · rw [hux_eq] at hap0
            exact ⟨hux_eq, hleft a uz a hap0⟩
          · rcases huz with huz_eq | huzr
            · rw [huz_eq] at hap0
              exact ⟨hright ux a a hap0, huz_eq⟩
            · by_cases hxz : ux = uz
              · subst hxz
                have heq := htwo ux a hap0
                exact ⟨heq, heq⟩
              · exact absurd hap0 (hhead ux huxr uz huzr hxz)
        have hcnt_step : 2 * ((uy :: ry).filter (fun u => decide (u = a))).length ≤
            ((ux :: rx).filter (fun u => decide (u = a))).length +
            ((uz :: rz).filter (fun u => decide (u = a))).length := by
          by_cases huy_a : uy = a
          · obtain ⟨hux_a, huz_a⟩ := hlocal huy_a
            rw [huy_a, hux_a, huz_a]
            simp only [List.filter_cons, decide_true, ↓reduceIte, List.length_cons]
            omega
          · simp only [List.filter_cons, huy_a, decide_false, Bool.false_eq_true, ↓reduceIte]
            by_cases hux_a : ux = a <;> by_cases huz_a : uz = a <;>
              simp [hux_a, huz_a] <;> omega
        refine ⟨hcnt_step, fun hxy_c hyz_c => ?_⟩
        -- Deduce exact head alignment: ux = a ↔ uy = a ∧ uz = a ↔ uy = a, AND tail count equalities!
        have halign : (uy = a → ux = a ∧ uz = a) ∧ (uy ≠ a → ux ≠ a ∧ uz ≠ a) ∧
            (rx.filter (fun u => decide (u = a))).length = (ry.filter (fun u => decide (u = a))).length ∧
            (ry.filter (fun u => decide (u = a))).length = (rz.filter (fun u => decide (u = a))).length := by
          by_cases huy_a : uy = a
          · obtain ⟨hux_a, huz_a⟩ := hlocal huy_a
            rw [huy_a, hux_a] at hxy_c
            rw [huy_a, huz_a] at hyz_c
            simp only [List.filter_cons, decide_true, ↓reduceIte, List.length_cons] at hxy_c hyz_c
            exact ⟨fun _ => ⟨hux_a, huz_a⟩, fun h => absurd huy_a h, by omega, by omega⟩
          · simp only [List.filter_cons, huy_a, decide_false, Bool.false_eq_true, ↓reduceIte] at hxy_c hyz_c
            have hux_ne : ux ≠ a := by
              intro hux_a
              simp only [hux_a, decide_true, ↓reduceIte, List.length_cons] at hxy_c
              by_cases huz_a : uz = a
              · simp only [huz_a, decide_true, ↓reduceIte, List.length_cons] at hyz_c; omega
              · simp only [huz_a, decide_false, Bool.false_eq_true, ↓reduceIte] at hyz_c; omega
            have huz_ne : uz ≠ a := by
              intro huz_a
              simp only [hux_ne, decide_false, Bool.false_eq_true, ↓reduceIte] at hxy_c
              simp only [huz_a, decide_true, ↓reduceIte, List.length_cons] at hyz_c
              omega
            simp only [hux_ne, decide_false, Bool.false_eq_true, ↓reduceIte] at hxy_c
            simp only [huz_ne, decide_false, Bool.false_eq_true, ↓reduceIte] at hyz_c
            exact ⟨fun h => absurd h huy_a, fun _ => ⟨hux_ne, huz_ne⟩, hxy_c, hyz_c⟩
        obtain ⟨_, hne_a, htail_xy, htail_yz⟩ := halign
        obtain ⟨ht_force, ht_rx, ht_ry, ht_rz, ht_ap, ht_cnt⟩ := hih.2 htail_xy htail_yz
        by_cases huy_a : uy = a
        · obtain ⟨hux_a, huz_a⟩ := hlocal huy_a
          rw [huy_a, hux_a, huz_a]
          simp only [dropAt, ↓reduceIte]
          refine ⟨?_, ht_rx, ht_ry, ht_rz, ht_ap, ?_⟩
          · intro i hi hgi
            cases i with
            | zero => simp
            | succ j => exact ht_force j (by simp at hi; omega) hgi
          · intro b hba
            have hne' : ¬ (a = b) := fun h => hba h.symm
            simp only [List.filter_cons, hne', decide_false, Bool.false_eq_true, ↓reduceIte]
            exact ht_cnt b hba
        · obtain ⟨hux_ne, huz_ne⟩ := hne_a huy_a
          have hux_r : ux ∈ rest := hux.resolve_left hux_ne
          have huy_r : uy ∈ rest := huy.resolve_left huy_a
          have huz_r : uz ∈ rest := huz.resolve_left huz_ne
          simp only [dropAt, huy_a, ↓reduceIte]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro i hi hgi
            cases i with
            | zero => simp at hgi; exact absurd hgi huy_a
            | succ j => exact ht_force j (by simp at hi; omega) hgi
          · intro u hu; rcases List.mem_cons.mp hu with rfl | hu'; exact hux_r; exact ht_rx u hu'
          · intro u hu; rcases List.mem_cons.mp hu with rfl | hu'; exact huy_r; exact ht_ry u hu'
          · intro u hu; rcases List.mem_cons.mp hu with rfl | hu'; exact huz_r; exact ht_rz u hu'
          · refine ⟨by simp [ht_ap.1], by simp [ht_ap.2.1], ?_⟩
            simp only [List.zipWith_cons_cons, hap0, ht_ap.2.2]
          · intro b hba
            obtain ⟨c1, c2, c3⟩ := ht_cnt b hba
            simp only [List.filter_cons]
            refine ⟨?_, ?_, ?_⟩
            · by_cases h : ux = b <;> simp [h, c1]
            · by_cases h : uy = b <;> simp [h, c2]
            · by_cases h : uz = b <;> simp [h, c3]

/-- Fixed-histogram words over a removal-ordered list `L` are unconditionally 3-AP-free. -/
theorem removal_order_histogram_3ap_free {α : Type} [DecidableEq α]
    {add : α → α → α}
    (hleft : ∀ u v w : α, add u v = add u w → v = w)
    (hright : ∀ u v w : α, add u w = add v w → u = v)
    (htwo : ∀ u v : α, add u u = add v v → u = v)
    (L : List α) (hnd : L.Nodup) (hord : IsRemovalOrder add L) :
    ∀ (x y z : List α),
      (∀ u ∈ x, u ∈ L) → (∀ u ∈ y, u ∈ L) → (∀ u ∈ z, u ∈ L) →
      WordAP3 add x y z →
      histOf L x = histOf L y → histOf L y = histOf L z → x = z := by
  induction L with
  | nil =>
    intro x y z hx hy hz _ _ _
    cases x with
    | nil =>
      cases z with
      | nil => rfl
      | cons a _ => exact absurd (hz a (by simp)) (by simp)
    | cons a _ => exact absurd (hx a (by simp)) (by simp)
  | cons a rest ih =>
    intro x y z hx hy hz hap hxy hyz
    have hnd' := List.nodup_cons.mp hnd
    simp only [histOf, List.map_cons] at hxy hyz
    obtain ⟨hxy_a, hxy_rest⟩ := List.cons.inj hxy
    obtain ⟨hyz_a, hyz_rest⟩ := List.cons.inj hyz
    have hstep := removal_step_core hleft hright htwo hord.1 x y z
      (fun u hu => List.mem_cons.mp (hx u hu))
      (fun u hu => List.mem_cons.mp (hy u hu))
      (fun u hu => List.mem_cons.mp (hz u hu))
      hap
    obtain ⟨hforce, hdx, hdy, hdz, hdap, hcnt⟩ := hstep.2 hxy_a hyz_a
    have hhist_eq : ∀ (u1 u2 : List α),
        (∀ b ∈ rest, (u1.filter (fun u => decide (u = b))).length =
                     (u2.filter (fun u => decide (u = b))).length) →
        histOf rest u1 = histOf rest u2 := by
      intro u1 u2 hall
      simp only [histOf]
      exact List.map_congr_left hall
    have hrest_xy : histOf rest (dropAt a x y) = histOf rest (dropAt a y y) := by
      apply hhist_eq
      intro b hb
      have hba : b ≠ a := fun heq => hnd'.1 (heq ▸ hb)
      have hc := hcnt b hba
      rw [hc.1, hc.2.1]
      -- Extract equality at b from hxy_rest : rest.map f_x = rest.map f_y
      have hmap : ∀ (M : List α), M.map (fun c => (x.filter (fun u => decide (u = c))).length) =
          M.map (fun c => (y.filter (fun u => decide (u = c))).length) →
          ∀ c ∈ M, (x.filter (fun u => decide (u = c))).length = (y.filter (fun u => decide (u = c))).length := by
        intro M hM
        induction M with
        | nil => intro _ h; simp at h
        | cons m ms ihm =>
          simp only [List.map_cons] at hM
          obtain ⟨hm, hms⟩ := List.cons.inj hM
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact hm
          · exact ihm hms c hc'
      exact hmap rest hxy_rest b hb
    have hrest_yz : histOf rest (dropAt a y y) = histOf rest (dropAt a z y) := by
      apply hhist_eq
      intro b hb
      have hba : b ≠ a := fun heq => hnd'.1 (heq ▸ hb)
      have hc := hcnt b hba
      rw [hc.2.1, hc.2.2]
      have hmap : ∀ (M : List α), M.map (fun c => (y.filter (fun u => decide (u = c))).length) =
          M.map (fun c => (z.filter (fun u => decide (u = c))).length) →
          ∀ c ∈ M, (y.filter (fun u => decide (u = c))).length = (z.filter (fun u => decide (u = c))).length := by
        intro M hM
        induction M with
        | nil => intro _ h; simp at h
        | cons m ms ihm =>
          simp only [List.map_cons] at hM
          obtain ⟨hm, hms⟩ := List.cons.inj hM
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact hm
          · exact ihm hms c hc'
      exact hmap rest hyz_rest b hb
    have hdrop_eq := ih hnd'.2 hord.2 (dropAt a x y) (dropAt a y y) (dropAt a z y)
      hdx hdy hdz hdap hrest_xy hrest_yz
    exact eq_at_drop a x y z hap.1 hap.2.1 hforce hdrop_eq

/-- **CROWN THEOREM 3 (Exact Elsholtz-Roth Removal-Order Histogram Pigeonhole):**
    For EVERY duplicate-free removal-ordered list `L` under a cancellative, 2-cancellative
    operation `add` and EVERY `t >= 1`, there exists an unconditionally 3-AP-free
    fixed-histogram slice `H ⊆ L^t` with `|L|^t <= (t + 1)^|L| * |H|`. -/
theorem nmr_histogram_pigeonhole {α : Type} [DecidableEq α]
    {add : α → α → α}
    (hleft : ∀ u v w : α, add u v = add u w → v = w)
    (hright : ∀ u v w : α, add u w = add v w → u = v)
    (htwo : ∀ u v : α, add u u = add v v → u = v)
    (L : List α) (hnd : L.Nodup) (hord : IsRemovalOrder add L) (t : Nat) :
    ∃ H : List (List α),
      H ⊆ wordPow L t ∧
      H.Nodup ∧
      (∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, WordAP3 add x y z → x = z) ∧
      L.length ^ t ≤ (t + 1) ^ L.length * H.length := by
  let keys := box L.length (t + 1)
  have hkne : keys ≠ [] := by
    have hlen : keys.length = (t + 1) ^ L.length := box_length L.length (t + 1)
    have hpos : 0 < (t + 1) ^ L.length := Nat.pow_pos (by omega)
    cases h : keys with
    | nil => rw [h] at hlen; simp at hlen; omega
    | cons _ _ => simp
  have hcov : ∀ w ∈ wordPow L t, histOf L w ∈ keys :=
    fun w hw => histOf_mem_box L (wordPow_elem_length hw).1
  obtain ⟨k, _, hk⟩ := pigeonhole_fiber (wordPow L t) (histOf L) keys (box_nodup L.length (t + 1)) hkne hcov
  rw [wordPow_length, box_length] at hk
  let H := (wordPow L t).filter (fun w => decide (histOf L w = k))
  refine ⟨H, fun w hw => (List.mem_filter.mp hw).1, (wordPow_nodup hnd t).sublist (List.filter_sublist ..), ?_, hk⟩
  intro x hx y hy z hz hap
  obtain ⟨hxw, hxk⟩ := List.mem_filter.mp hx
  obtain ⟨hyw, hyk⟩ := List.mem_filter.mp hy
  obtain ⟨hzw, hzk⟩ := List.mem_filter.mp hz
  exact removal_order_histogram_3ap_free hleft hright htwo L hnd hord x y z
    (wordPow_elem_length hxw).2 (wordPow_elem_length hyw).2 (wordPow_elem_length hzw).2 hap
    (by rw [of_decide_eq_true hxk, of_decide_eq_true hyk])
    (by rw [of_decide_eq_true hyk, of_decide_eq_true hzk])

/-! ## Section 5: Sound Scaled Binary-Exponentiation Bridge for Behrend 4c (`C_4c < 2.50536707478`) -/

/-- Ceiling multiplication at scale `S`: `a * b ≤ S * mulUp S a b`. -/
def mulUp (S a b : Nat) : Nat := (a * b + S - 1) / S

theorem mulUp_sound {S a b : Nat} (hS : 0 < S) : a * b ≤ S * mulUp S a b := by
  unfold mulUp
  have hdm := Nat.div_add_mod (a * b + S - 1) S
  have hmod : (a * b + S - 1) % S < S := Nat.mod_lt _ hS
  omega

/-- Normalize `(v, e)` by dividing `v` by 2 rounded up while `v ≥ 2 * S` (at most 2 steps when `v < 4 * S`). -/
def norm2 (S : Nat) (ve : Nat × Nat) : Nat × Nat :=
  if 2 * S ≤ ve.1 then
    let v1 := (ve.1 + 1) / 2
    if 2 * S ≤ v1 then ((v1 + 1) / 2, ve.2 + 2) else (v1, ve.2 + 1)
  else ve

theorem norm2_sound (S : Nat) (ve : Nat × Nat) :
    ve.1 * 2 ^ ve.2 ≤ (norm2 S ve).1 * 2 ^ (norm2 S ve).2 := by
  unfold norm2
  by_cases h1 : 2 * S ≤ ve.1
  · simp only [h1, ↓reduceIte]
    have hs1 : ve.1 ≤ 2 * ((ve.1 + 1) / 2) := by omega
    by_cases h2 : 2 * S ≤ (ve.1 + 1) / 2
    · simp only [h2, ↓reduceIte]
      have hs2 : (ve.1 + 1) / 2 ≤ 2 * (((ve.1 + 1) / 2 + 1) / 2) := by omega
      have hpow : 2 ^ (ve.2 + 2) = 4 * 2 ^ ve.2 := by rw [Nat.pow_add]; omega
      rw [hpow]
      have hmul : ve.1 ≤ 4 * (((ve.1 + 1) / 2 + 1) / 2) := by omega
      calc ve.1 * 2 ^ ve.2 ≤ (4 * (((ve.1 + 1) / 2 + 1) / 2)) * 2 ^ ve.2 := Nat.mul_le_mul_right _ hmul
        _ = (((ve.1 + 1) / 2 + 1) / 2) * (4 * 2 ^ ve.2) := by rw [Nat.mul_assoc, Nat.mul_left_comm]
    · simp only [h2, ↓reduceIte]
      have hpow : 2 ^ (ve.2 + 1) = 2 * 2 ^ ve.2 := by rw [Nat.pow_succ]; omega
      rw [hpow]
      calc ve.1 * 2 ^ ve.2 ≤ (2 * ((ve.1 + 1) / 2)) * 2 ^ ve.2 := Nat.mul_le_mul_right _ hs1
        _ = ((ve.1 + 1) / 2) * (2 * 2 ^ ve.2) := by rw [Nat.mul_assoc, Nat.mul_left_comm]
  · simp only [h1, ↓reduceIte]
    exact Nat.le_refl _

/-- Binary-bit exponentiation `(val, exp)` representing `val / S * 2^exp` (MSB-first bit list). -/
def pow2UpBits (S a : Nat) : List Bool → Nat × Nat
  | [] => (S, 0)
  | b :: rest =>
    let prev := pow2UpBits S a rest
    let sq := norm2 S (mulUp S prev.1 prev.1, 2 * prev.2)
    if b then norm2 S (mulUp S sq.1 a, sq.2) else sq

def bitsVal : List Bool → Nat
  | [] => 0
  | b :: rest => 2 * bitsVal rest + if b then 1 else 0

/-- Exact soundness of `pow2UpBits`: if `S * num ≤ a * den`, then for EVERY exponent bit list `bits`,
    `S * num^(bitsVal bits) ≤ (pow2UpBits S a bits).1 * 2^(pow2UpBits S a bits).2 * den^(bitsVal bits)`! -/
theorem pow2UpBits_sound {S a num den : Nat} (hS : 0 < S) (hbase : S * num ≤ a * den) :
    ∀ bits : List Bool,
      S * num ^ (bitsVal bits) ≤
      (pow2UpBits S a bits).1 * 2 ^ (pow2UpBits S a bits).2 * den ^ (bitsVal bits) := by
  intro bits
  induction bits with
  | nil => simp [pow2UpBits, bitsVal]
  | cons b rest ih =>
    let prev := pow2UpBits S a rest
    let n := bitsVal rest
    have hprev : S * num ^ n ≤ prev.1 * 2 ^ prev.2 * den ^ n := ih
    -- Square step: S * num^(2*n) ≤ sq.1 * 2^sq.2 * den^(2*n)
    have hsq_raw : S * S * num ^ (2 * n) ≤ (prev.1 * prev.1) * 2 ^ (2 * prev.2) * den ^ (2 * n) := by
      have h1 : (S * num ^ n) * (S * num ^ n) ≤ (prev.1 * 2 ^ prev.2 * den ^ n) * (prev.1 * 2 ^ prev.2 * den ^ n) :=
        Nat.mul_le_mul hprev hprev
      have hL : (S * num ^ n) * (S * num ^ n) = S * S * num ^ (2 * n) := by
        rw [Nat.two_mul, Nat.pow_add]; ac_rfl
      have hR : (prev.1 * 2 ^ prev.2 * den ^ n) * (prev.1 * 2 ^ prev.2 * den ^ n) =
          (prev.1 * prev.1) * 2 ^ (2 * prev.2) * den ^ (2 * n) := by
        rw [Nat.two_mul, Nat.pow_add, Nat.two_mul, Nat.pow_add]; ac_rfl
      rw [← hL, ← hR]; exact h1
    have hmul1 : (prev.1 * prev.1) ≤ S * mulUp S prev.1 prev.1 := mulUp_sound hS
    have hsq_mul : S * num ^ (2 * n) ≤ mulUp S prev.1 prev.1 * 2 ^ (2 * prev.2) * den ^ (2 * n) := by
      have h2 : S * (S * num ^ (2 * n)) ≤ S * (mulUp S prev.1 prev.1 * 2 ^ (2 * prev.2) * den ^ (2 * n)) := by
        calc S * (S * num ^ (2 * n)) = S * S * num ^ (2 * n) := by ac_rfl
          _ ≤ (prev.1 * prev.1) * 2 ^ (2 * prev.2) * den ^ (2 * n) := hsq_raw
          _ ≤ (S * mulUp S prev.1 prev.1) * 2 ^ (2 * prev.2) * den ^ (2 * n) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hmul1)
          _ = S * (mulUp S prev.1 prev.1 * 2 ^ (2 * prev.2) * den ^ (2 * n)) := by ac_rfl
      exact Nat.le_of_mul_le_mul_left h2 hS
    let sq := norm2 S (mulUp S prev.1 prev.1, 2 * prev.2)
    have hsq : S * num ^ (2 * n) ≤ sq.1 * 2 ^ sq.2 * den ^ (2 * n) :=
      Nat.le_trans hsq_mul (Nat.mul_le_mul_right _ (norm2_sound S (mulUp S prev.1 prev.1, 2 * prev.2)))
    cases b with
    | false =>
      simpa only [pow2UpBits, bitsVal, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using hsq
    | true =>
      simp only [pow2UpBits, bitsVal, ↓reduceIte]
      have hmul_b : S * S * num ^ (2 * n + 1) ≤ (sq.1 * a) * 2 ^ sq.2 * den ^ (2 * n + 1) := by
        have h1 := Nat.mul_le_mul hsq hbase
        have hL : (S * num ^ (2 * n)) * (S * num) = S * S * num ^ (2 * n + 1) := by
          rw [Nat.pow_succ]; ac_rfl
        have hR : (sq.1 * 2 ^ sq.2 * den ^ (2 * n)) * (a * den) = (sq.1 * a) * 2 ^ sq.2 * den ^ (2 * n + 1) := by
          rw [Nat.pow_succ]; ac_rfl
        rw [← hL, ← hR]; exact h1
      have hmul2 : sq.1 * a ≤ S * mulUp S sq.1 a := mulUp_sound hS
      have hstep : S * num ^ (2 * n + 1) ≤ mulUp S sq.1 a * 2 ^ sq.2 * den ^ (2 * n + 1) := by
        have h2 : S * (S * num ^ (2 * n + 1)) ≤ S * (mulUp S sq.1 a * 2 ^ sq.2 * den ^ (2 * n + 1)) := by
          calc S * (S * num ^ (2 * n + 1)) = S * S * num ^ (2 * n + 1) := by ac_rfl
            _ ≤ (sq.1 * a) * 2 ^ sq.2 * den ^ (2 * n + 1) := hmul_b
            _ ≤ (S * mulUp S sq.1 a) * 2 ^ sq.2 * den ^ (2 * n + 1) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hmul2)
            _ = S * (mulUp S sq.1 a * 2 ^ sq.2 * den ^ (2 * n + 1)) := by ac_rfl
        exact Nat.le_of_mul_le_mul_left h2 hS
      exact Nat.le_trans hstep (Nat.mul_le_mul_right _ (norm2_sound S (mulUp S sq.1 a, sq.2)))

/-- Binary LSB-first representation of `10^12 = 1000000000000` (40 bits). -/
def bits10e12 : List Bool :=
  [false, false, false, false, false, false, false, false, false, false, false, false,
   true, false, false, false, true, false, true, false, false, true, false, true,
   false, false, true, false, true, false, true, true, false, false, false, true,
   false, true, true, true]

/-- Polymorphic strict exponential certificate: lifts `pow2UpBits_sound` to standard `^`
    for arbitrary exponents `q, p` without ever reducing `Nat.pow` on large closed literals. -/
theorem pow2UpBits_strict_eq {S a num den q e p : Nat} {bits : List Bool}
    (hS : 0 < S) (hden : 0 < den)
    (hbase : S * num ≤ a * den)
    (hq : bitsVal bits = q)
    (he : (pow2UpBits S a bits).2 = e)
    (hp : e + 1 = p)
    (hval : (pow2UpBits S a bits).1 < 2 * S) :
    num ^ q < 2 ^ p * den ^ q := by
  subst hq; subst hp
  have hpow := pow2UpBits_sound hS hbase bits
  rw [he] at hpow
  have hpos_den : 0 < den ^ bitsVal bits := Nat.pow_pos hden
  have hpos_2 : 0 < 2 ^ e := Nat.pow_pos (by omega : 0 < 2)
  have hstrict : (pow2UpBits S a bits).1 * 2 ^ e < (2 * S) * 2 ^ e :=
    Nat.mul_lt_mul_of_pos_right hval hpos_2
  have hpow2 : (2 * S) * 2 ^ e = S * 2 ^ (e + 1) := by
    rw [Nat.pow_succ]; ac_rfl
  have hexp_lt : S * num ^ bitsVal bits < S * (2 ^ (e + 1) * den ^ bitsVal bits) := by
    calc S * num ^ bitsVal bits
      _ ≤ (pow2UpBits S a bits).1 * 2 ^ e * den ^ bitsVal bits := hpow
      _ < (2 * S) * 2 ^ e * den ^ bitsVal bits := Nat.mul_lt_mul_of_pos_right hstrict hpos_den
      _ = S * (2 ^ (e + 1) * den ^ bitsVal bits) := by rw [hpow2, Nat.mul_assoc]
  exact Nat.lt_of_mul_lt_mul_left hexp_lt

/-- **CROWN THEOREM 4 (Exact 12-Digit Kernel Exponential Proof of `C_4c < 2.50536707478`):**
    Proves strictly inside the Lean 4 kernel (ZERO floats, ZERO custom axioms!) that for
    `lab/tower_envelope_record/`'s certified rate `λ_- = 58050965917 / 10^11`
    with `q = 10^12` and `p = 784608022421`:
    1. `λ_- > 58050965873 / 10^11` (strictly exceeding Pokulevskii's ceiling);
    2. `(10^11)^q < 2^p * 58050965917^q` (proving `log_2(1/λ_-) < p / q = 0.784608022421`);
    3. `8 * p * 10^10 < 250536707478^2` (proving `sqrt(8 * log_2(1/λ_-)) < 2.50536707478`)! -/
theorem behrend_4c_record_exact_exponential (q p : Nat)
    (hq : q = 1000000000000) (hp : p = 784608022421) :
    58050965873 < 58050965917 ∧
    (10 ^ 11) ^ q < 2 ^ p * 58050965917 ^ q ∧
    8 * p * (10 ^ 10) < 250536707478 * 250536707478 := by
  have hbits : bitsVal bits10e12 = q := (by decide +kernel : bitsVal bits10e12 = 1000000000000).trans hq.symm
  have hp' : 784608022420 + 1 = p := (by decide +kernel : 784608022420 + 1 = 784608022421).trans hp.symm
  refine ⟨by decide +kernel, ?_, ?_⟩
  · exact pow2UpBits_strict_eq (S := 10 ^ 25) (a := 17226242220151480412446072)
      (num := 10 ^ 11) (den := 58050965917) (q := q)
      (e := 784608022420) (p := p) (bits := bits10e12)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      hbits (by decide +kernel) hp' (by decide +kernel)
  · rw [hp]; decide +kernel

#print axioms behrend_exact_finite_lower_bound
#print axioms torus_potential_slice_3ap_free
#print axioms torus_product_potential
#print axioms torus_line_averaging_to_r3
#print axioms green_wolf_discrete_torus_transfer
#print axioms removal_order_histogram_3ap_free
#print axioms nmr_histogram_pigeonhole
#print axioms pow2UpBits_sound
#print axioms behrend_4c_record_exact_exponential

end BehrendIntegerTransfer
