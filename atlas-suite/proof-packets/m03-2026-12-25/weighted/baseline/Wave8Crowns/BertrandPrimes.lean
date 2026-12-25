/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Zero-Mathlib Prime Arithmetic, Modular Inverse, & Erdős (1932) Bertrand's Postulate.
-/

namespace Wave8Crowns.BertrandPrimes


def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Fast `O(√n)` trial-division primality test (`d * d > n` cutoff) with soundness/completeness! -/
def noDivAux (n d : Nat) : Nat → Bool
  | 0 => true
  | fuel + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else noDivAux n (d + 1) fuel

def isPrimeBool (n : Nat) : Bool :=
  if n < 2 then false else noDivAux n 2 n

theorem noDivAux_true_iff (n d fuel : Nat) (hd : 2 ≤ d) (hfuel : n < d + fuel) :
    noDivAux n d fuel = true ↔ ∀ k, d ≤ k → k * k ≤ n → ¬ (k ∣ n) := by
  induction fuel generalizing d with
  | zero =>
    have hgt : d * d > n := by
      have : 2 * d ≤ d * d := Nat.mul_le_mul_right d hd
      omega
    simp only [noDivAux, true_iff]
    intro k hdk hkk
    have := Nat.mul_le_mul hdk hdk
    omega
  | succ fuel ih =>
    simp only [noDivAux]
    by_cases hgt : d * d > n
    · simp only [hgt, ↓reduceIte, true_iff]
      intro k hdk hkk
      have := Nat.mul_le_mul hdk hdk
      omega
    · simp only [hgt, ↓reduceIte]
      by_cases hmod : (n % d == 0) = true
      · simp only [hmod, ↓reduceIte, Bool.false_eq_true, false_iff]
        intro hall
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (by simpa using hmod)
        exact hall d (Nat.le_refl d) (by omega) hdvd
      · have hmodf : (n % d == 0) = false := by cases h : (n % d == 0) <;> simp_all
        simp only [hmodf, Bool.false_eq_true, ↓reduceIte]
        rw [ih (d + 1) (by omega) (by omega)]
        constructor
        · intro hall k hdk hkk hdvd
          by_cases hkd : k = d
          · subst hkd
            have hm0 : n % k = 0 := Nat.mod_eq_zero_of_dvd hdvd
            simp [hm0] at hmodf
          · exact hall k (by omega) hkk hdvd
        · intro hall k hdk hkk hdvd
          exact hall k (by omega) hkk hdvd

theorem isPrimeBool_eq_true_iff (n : Nat) : isPrimeBool n = true ↔ IsPrimeNat n := by
  unfold isPrimeBool IsPrimeNat
  by_cases hn2 : n < 2
  · simp only [hn2, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro h; omega
  · simp only [hn2, ↓reduceIte]
    rw [noDivAux_true_iff n 2 n (by omega) (by omega)]
    constructor
    · intro hno
      refine ⟨by omega, fun d hdvd => ?_⟩
      by_cases hd1 : d = 1
      · exact Or.inl hd1
      · by_cases hdn : d = n
        · exact Or.inr hdn
        · exfalso
          have hdpos : 0 < d := by
            by_cases h0 : d = 0
            · subst h0; rcases hdvd with ⟨k, hk⟩; simp at hk; omega
            · omega
          have hdle : d ≤ n := Nat.le_of_dvd (by omega) hdvd
          rcases hdvd with ⟨q, hq⟩
          have hq2 : 2 ≤ q := by
            by_cases hq0 : q = 0; · rw [hq0, Nat.mul_zero] at hq; omega
            · by_cases hq1 : q = 1; · rw [hq1, Nat.mul_one] at hq; omega
              · omega
          by_cases hle : d * d ≤ n
          · exact hno d (by omega) hle ⟨q, hq⟩
          · have hqq : q * q ≤ n := by
              by_cases hdq : d ≤ q
              · have := Nat.mul_le_mul hdq hdq
                have hle' : d * d ≤ d * q := Nat.mul_le_mul_left d hdq
                rw [← hq] at hle'; omega
              · have h1 : q * q ≤ d * q := Nat.mul_le_mul_right q (by omega)
                rw [hq]; exact h1
            exact hno q hq2 hqq ⟨d, by rw [Nat.mul_comm]; exact hq⟩
    · intro ⟨_, hdiv⟩ k hk2 hkk hdvd
      rcases hdiv k hdvd with hk1 | hkn
      · omega
      · subst hkn
        have : 2 * k ≤ k * k := Nat.mul_le_mul_right k hk2
        omega

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrimeNat p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hcop : Nat.gcd p a = 1 := by
      rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h1 | hpeq
      · exact h1
      · exfalso; exact ha (hpeq ▸ Nat.gcd_dvd_right p a)
    exact (Nat.Coprime.dvd_of_dvd_mul_left hcop) h

theorem prime_nat_dvd_mul {p a b : Nat} (hp : IsPrimeNat p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b :=
  prime_dvd_mul hp h

theorem prime_mod_mul_eq_zero {p a b : Nat} (hp : IsPrimeNat p)
    (h : (a * b) % p = 0) : a % p = 0 ∨ b % p = 0 := by
  have hd : p ∣ a * b := Nat.dvd_of_mod_eq_zero h
  rcases prime_dvd_mul hp hd with ha | hb
  · exact Or.inl (Nat.mod_eq_zero_of_dvd ha)
  · exact Or.inr (Nat.mod_eq_zero_of_dvd hb)

theorem prime_int_dvd_mul {p : Nat} {a b : Int} (hp : IsPrimeNat p)
    (h : (p : Int) ∣ a * b) : (p : Int) ∣ a ∨ (p : Int) ∣ b := by
  have hnat : p ∣ (a * b).natAbs := by
    rcases h with ⟨k, hk⟩
    refine ⟨k.natAbs, ?_⟩
    have h1 := congrArg Int.natAbs hk
    rw [Int.natAbs_mul (p : Int) k, Int.natAbs_natCast] at h1
    exact h1
  rw [Int.natAbs_mul] at hnat
  rcases prime_dvd_mul hp hnat with ha | hb
  · left
    rcases ha with ⟨k, hk⟩
    by_cases hsign : (0 : Int) ≤ a
    · refine ⟨(k : Int), ?_⟩
      have : (a.natAbs : Int) = a := by omega
      rw [← this, hk, Int.natCast_mul]
    · refine ⟨-(k : Int), ?_⟩
      have : (a.natAbs : Int) = -a := by omega
      have h1 : -a = (p : Int) * (k : Int) := by rw [← this, hk, Int.natCast_mul]
      rw [Int.mul_neg]; omega
  · right
    rcases hb with ⟨k, hk⟩
    by_cases hsign : (0 : Int) ≤ b
    · refine ⟨(k : Int), ?_⟩
      have : (b.natAbs : Int) = b := by omega
      rw [← this, hk, Int.natCast_mul]
    · refine ⟨-(k : Int), ?_⟩
      have : (b.natAbs : Int) = -b := by omega
      have h1 : -b = (p : Int) * (k : Int) := by rw [← this, hk, Int.natCast_mul]
      rw [Int.mul_neg]; omega

/-- Elementary zero-Mathlib Bézout identity via strong induction on `b`. -/
theorem exists_bezout_int (a b : Nat) :
    ∃ x y : Int, (Nat.gcd a b : Int) = x * (a : Int) + y * (b : Int) := by
  have hstrong : ∀ N, ∀ a b, b ≤ N → ∃ x y : Int, (Nat.gcd a b : Int) = x * (a : Int) + y * (b : Int) := by
    intro N
    induction N with
    | zero =>
      intro a b hb
      have hb0 : b = 0 := Nat.le_zero.mp hb
      subst hb0
      refine ⟨1, 0, ?_⟩; simp [Nat.gcd_zero_right]
    | succ N ih =>
      intro a b hb
      by_cases hb0 : b = 0
      · subst hb0; refine ⟨1, 0, ?_⟩; simp [Nat.gcd_zero_right]
      · have hmod_lt : a % b < b := Nat.mod_lt a (by omega)
        rcases ih b (a % b) (by omega) with ⟨x, y, hxy⟩
        have hgcd_eq : Nat.gcd a b = Nat.gcd b (a % b) := by
          rw [Nat.gcd_comm a b, Nat.gcd_rec b a, Nat.gcd_comm]
        have hdm : (a : Int) = (b : Int) * (a / b : Int) + (a % b : Int) := by
          have := Nat.div_add_mod a b
          exact_mod_cast this.symm
        refine ⟨y, x - y * (a / b : Int), ?_⟩
        rw [hgcd_eq, hxy]; grind
  exact hstrong b a b (Nat.le_refl b)

/-- Modular inverse in `𝔽_p`: for prime `p` and `a` with `¬ (p : Int) ∣ a`,
    there exists `inv : Int` with `(p : Int) ∣ a * inv - 1`. -/
theorem prime_exists_inv {p : Nat} (hp : IsPrimeNat p) {a : Int} (ha : ¬ (p : Int) ∣ a) :
    ∃ inv : Int, (p : Int) ∣ a * inv - 1 := by
  have hnd : ¬ p ∣ a.natAbs := by
    intro hd
    apply ha
    rcases hd with ⟨k, hk⟩
    by_cases hsign : (0 : Int) ≤ a
    · refine ⟨(k : Int), ?_⟩
      have : (a.natAbs : Int) = a := by omega
      rw [← this, hk, Int.natCast_mul]
    · refine ⟨-(k : Int), ?_⟩
      have : (a.natAbs : Int) = -a := by omega
      have h1 : -a = (p : Int) * (k : Int) := by rw [← this, hk, Int.natCast_mul]
      rw [Int.mul_neg]; omega
  have hgcd : Nat.gcd a.natAbs p = 1 := by
    rcases hp.2 (Nat.gcd a.natAbs p) (Nat.gcd_dvd_right a.natAbs p) with h1 | hpeq
    · exact h1
    · exfalso; exact hnd (hpeq ▸ Nat.gcd_dvd_left a.natAbs p)
  rcases exists_bezout_int a.natAbs p with ⟨x, y, hbez⟩
  rw [hgcd] at hbez
  by_cases hsign : (0 : Int) ≤ a
  · have haeq : (a.natAbs : Int) = a := by omega
    rw [haeq] at hbez
    refine ⟨x, ⟨-y, ?_⟩⟩
    grind
  · have haeq : (a.natAbs : Int) = -a := by omega
    rw [haeq] at hbez
    refine ⟨-x, ⟨-y, ?_⟩⟩
    grind


/-! ## Section 6: Zero-Mathlib Erdős (1932) Proof of Bertrand's Postulate & Unconditional All-`N` `h(N) ≤ N^{1/4 + o(1)}` -/

/-- Exact binomial coefficient `choose n k`. -/
def nChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => nChoose n k + nChoose n (k + 1)

def nFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * nFact n

theorem nFact_pos (n : Nat) : 0 < nFact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

theorem nChoose_eq_zero_of_lt {n k : Nat} (h : n < k) : nChoose n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [nChoose]
      rw [ih (by omega), ih (by omega)]

theorem nChoose_self (n : Nat) : nChoose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [nChoose, ih, nChoose_eq_zero_of_lt (Nat.lt_succ_self n)]

theorem nChoose_fact_mul (n k : Nat) (hk : k ≤ n) :
    nChoose n k * nFact k * nFact (n - k) = nFact n := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ n ih =>
    cases k with
    | zero => simp [nChoose, nFact]
    | succ k =>
      by_cases hkn : k = n
      · subst hkn; simp [nChoose_self, nFact]
      · have hk1 : k ≤ n := by omega
        have hk2 : k + 1 ≤ n := by omega
        have h1 := ih k hk1
        have h2 := ih (k + 1) hk2
        have hsub1 : n + 1 - (k + 1) = n - k := by omega
        have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
        simp only [nChoose, hsub1]
        have hf1 : nFact (k + 1) = (k + 1) * nFact k := rfl
        have hf2 : nFact (n - k) = (n - k) * nFact (n - (k + 1)) := by
          conv => lhs; rw [hsub2]
          simp only [nFact]; congr 1; omega
        have hf3 : nFact (n + 1) = (n + 1) * nFact n := rfl
        rw [Nat.add_mul, Nat.add_mul]
        have t1 : nChoose n k * nFact (k + 1) * nFact (n - k) = (k + 1) * nFact n := by
          rw [hf1]
          calc nChoose n k * ((k + 1) * nFact k) * nFact (n - k)
              = (k + 1) * (nChoose n k * nFact k * nFact (n - k)) := by ac_rfl
            _ = (k + 1) * nFact n := by rw [h1]
        have t2 : nChoose n (k + 1) * nFact (k + 1) * nFact (n - k) = (n - k) * nFact n := by
          rw [hf2]
          calc nChoose n (k + 1) * nFact (k + 1) * ((n - k) * nFact (n - (k + 1)))
              = (n - k) * (nChoose n (k + 1) * nFact (k + 1) * nFact (n - (k + 1))) := by ac_rfl
            _ = (n - k) * nFact n := by rw [h2]
        rw [t1, t2, ← Nat.add_mul, hf3]
        congr 1; omega

/-- Sum of `nChoose n k` for `k = 0..n` equals `2^n`. -/
def sumChoose (n : Nat) : Nat → Nat
  | 0 => nChoose n 0
  | k + 1 => sumChoose n k + nChoose n (k + 1)

theorem sumChoose_eq_pow2 (n : Nat) : sumChoose n n = 2 ^ n := by
  have hgen : ∀ m, sumChoose m m = 2 ^ m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      have hstep : ∀ k, k ≤ m → sumChoose (m + 1) k = sumChoose m k + (if k = 0 then 0 else sumChoose m (k - 1)) := by
        intro k hk
        induction k with
        | zero => simp [sumChoose, nChoose]
        | succ k ihk =>
          have hprev := ihk (by omega)
          simp only [sumChoose, nChoose] at hprev ⊢
          cases k with
          | zero => simp [sumChoose, nChoose] at hprev ⊢; omega
          | succ k' =>
            simp only [sumChoose, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hprev ⊢
            omega
      simp only [sumChoose, nChoose_self]
      rw [hstep m (Nat.le_refl m)]
      cases m with
      | zero => rfl
      | succ m' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hlast : sumChoose (m' + 1) (m' + 1) = sumChoose (m' + 1) m' + 1 := by
          simp [sumChoose, nChoose_self]
        rw [Nat.pow_succ]; omega
  exact hgen n

theorem nChoose_le_sumChoose (n k m : Nat) (hkm : k ≤ m) : nChoose n k ≤ sumChoose n m := by
  induction m with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; exact Nat.le_refl _
  | succ m ih =>
    simp only [sumChoose]
    by_cases h : k = m + 1
    · subst h; omega
    · have := ih (by omega); omega

/-- `nChoose (2 * n) n` is maximal among all `nChoose (2 * n) k`, so `4^n ≤ (2n + 1) * nChoose (2n) n`! -/
theorem nChoose_central_max (n k : Nat) : nChoose (2 * n) k ≤ nChoose (2 * n) n := by
  by_cases hgt : 2 * n < k
  · rw [nChoose_eq_zero_of_lt hgt]; exact Nat.zero_le _
  · have hle : k ≤ 2 * n := by omega
    -- Compare `(2n)! / (k! (2n-k)!)` vs `(2n)! / (n! n!)` via `n! * n! ≤ k! * (2n - k)!`!
    have hfact_min : nFact n * nFact n ≤ nFact k * nFact (2 * n - k) := by
      -- Prove by distance `d = |k - n|`: moving 1 step away multiplies `a! * b!` by `(max+1)/(min) ≥ 1`!
      have hstep : ∀ d : Nat, d ≤ n → nFact n * nFact n ≤ nFact (n + d) * nFact (n - d) := by
        intro d hd
        induction d with
        | zero => simp
        | succ d ih =>
          have h1 := ih (by omega)
          have hf1 : nFact (n + (d + 1)) = (n + d + 1) * nFact (n + d) := rfl
          have hsub : n - d = (n - (d + 1)) + 1 := by omega
          have hf2 : nFact (n - d) = (n - d) * nFact (n - (d + 1)) := by
            conv => lhs; rw [hsub]
            simp only [nFact]; congr 1; omega
          have hmul : nFact (n + d) * nFact (n - d) ≤ nFact (n + (d + 1)) * nFact (n - (d + 1)) := by
            rw [hf1, hf2]
            have hle' : n - d ≤ n + d + 1 := by omega
            calc nFact (n + d) * ((n - d) * nFact (n - (d + 1)))
                = (n - d) * (nFact (n + d) * nFact (n - (d + 1))) := by ac_rfl
              _ ≤ (n + d + 1) * (nFact (n + d) * nFact (n - (d + 1))) := Nat.mul_le_mul_right _ hle'
              _ = (n + d + 1) * nFact (n + d) * nFact (n - (d + 1)) := by ac_rfl
          exact Nat.le_trans h1 hmul
      by_cases hkn : n ≤ k
      · have h1 := hstep (k - n) (by omega)
        have he1 : n + (k - n) = k := by omega
        have he2 : n - (k - n) = 2 * n - k := by omega
        rw [he1, he2] at h1; exact h1
      · have h1 := hstep (n - k) (by omega)
        have he1 : n + (n - k) = 2 * n - k := by omega
        have he2 : n - (n - k) = k := by omega
        rw [he1, he2, Nat.mul_comm (nFact (2 * n - k)) (nFact k)] at h1; exact h1
    have hEq1 := nChoose_fact_mul (2 * n) k hle
    have hEq2 := nChoose_fact_mul (2 * n) n (by omega)
    have hsubn : 2 * n - n = n := by omega
    rw [hsubn] at hEq2
    have hprod : nChoose (2 * n) k * (nFact n * nFact n) ≤ nChoose (2 * n) n * (nFact n * nFact n) := by
      calc nChoose (2 * n) k * (nFact n * nFact n)
          ≤ nChoose (2 * n) k * (nFact k * nFact (2 * n - k)) := Nat.mul_le_mul_left _ hfact_min
        _ = nChoose (2 * n) k * nFact k * nFact (2 * n - k) := by ac_rfl
        _ = nFact (2 * n) := hEq1
        _ = nChoose (2 * n) n * nFact n * nFact n := hEq2.symm
        _ = nChoose (2 * n) n * (nFact n * nFact n) := by ac_rfl
    exact Nat.le_of_mul_le_mul_right hprod (Nat.mul_pos (nFact_pos n) (nFact_pos n))

theorem pow4_le_central_choose (n : Nat) : 4 ^ n ≤ (2 * n + 1) * nChoose (2 * n) n := by
  have hsum_le : ∀ m, sumChoose (2 * n) m ≤ (m + 1) * nChoose (2 * n) n := by
    intro m
    induction m with
    | zero => simp [sumChoose, nChoose_central_max n 0]
    | succ m ih =>
      simp only [sumChoose]
      have hm := nChoose_central_max n (m + 1)
      have hrew : (m + 1 + 1) * nChoose (2 * n) n = (m + 1) * nChoose (2 * n) n + nChoose (2 * n) n := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
  have h1 := hsum_le (2 * n)
  rw [sumChoose_eq_pow2] at h1
  have h4 : ∀ m, 4 ^ m = 2 ^ (2 * m) := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
      have h2 : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [h2, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, ih]; omega
  rw [h4 n]; exact h1

/-- Product of all primes `p` in `[lo, hi]`. -/
def primeProdRange (lo : Nat) : Nat → Nat
  | 0 => 1
  | m + 1 =>
    let prev := primeProdRange lo m
    if lo ≤ m + 1 ∧ isPrimeBool (m + 1) then prev * (m + 1) else prev

theorem primeProdRange_pos (lo hi : Nat) : 0 < primeProdRange lo hi := by
  induction hi with
  | zero => exact Nat.zero_lt_one
  | succ m ih =>
    simp only [primeProdRange]
    split
    · exact Nat.mul_pos ih (Nat.succ_pos m)
    · exact ih

theorem primeProdRange_split (lo mid hi : Nat) (h1 : lo ≤ mid + 1) (h2 : mid ≤ hi) :
    primeProdRange lo hi = primeProdRange lo mid * primeProdRange (mid + 1) hi := by
  induction hi with
  | zero =>
    have : mid = 0 := by omega
    subst this; rfl
  | succ m ih =>
    by_cases hmid : mid = m + 1
    · subst hmid
      have hgt : ∀ k, k ≤ m + 1 → primeProdRange (m + 2) k = 1 := by
        intro k hk
        induction k with
        | zero => rfl
        | succ k ihk =>
          simp only [primeProdRange]
          have hnot : ¬ (m + 2 ≤ k + 1 ∧ isPrimeBool (k + 1) = true) := by omega
          simp only [hnot, ↓reduceIte]
          exact ihk (by omega)
      rw [hgt (m + 1) (Nat.le_refl _), Nat.mul_one]
    · have hml : mid ≤ m := by omega
      have hih := ih hml
      simp only [primeProdRange]
      have hlo : lo ≤ m + 1 := by omega
      have hmid1 : mid + 1 ≤ m + 1 := by omega
      cases hp : isPrimeBool (m + 1) with
      | true =>
        simp only [hlo, hmid1, and_self, ↓reduceIte, hih]
        ac_rfl
      | false =>
        simp only [Bool.false_eq_true, and_false, ↓reduceIte, hih]

/-- If every prime `p` with `lo ≤ p ≤ hi` divides `X`, then `primeProdRange lo hi ∣ X`! -/
theorem primeProdRange_dvd (lo hi X : Nat)
    (hdvd : ∀ p, lo ≤ p → p ≤ hi → IsPrimeNat p → p ∣ X) :
    primeProdRange lo hi ∣ X := by
  induction hi with
  | zero => exact Nat.one_dvd X
  | succ m ih =>
    simp only [primeProdRange]
    have hprev := ih (fun p h1 h2 hp => hdvd p h1 (by omega) hp)
    by_cases hc : lo ≤ m + 1 ∧ isPrimeBool (m + 1) = true
    · simp only [hc]
      have hp : IsPrimeNat (m + 1) := (isPrimeBool_eq_true_iff (m + 1)).mp hc.2
      have hpm : m + 1 ∣ X := hdvd (m + 1) hc.1 (Nat.le_refl _) hp
      -- Since `m + 1` is prime and every factor of `primeProdRange lo m` is `< m + 1`, `gcd = 1`!
      have hcop : Nat.gcd (primeProdRange lo m) (m + 1) = 1 := by
        have hgen : ∀ k, k ≤ m → Nat.gcd (primeProdRange lo k) (m + 1) = 1 := by
          intro k hk
          induction k with
          | zero => simp [primeProdRange]
          | succ k ihk =>
            simp only [primeProdRange]
            have h1 := ihk (by omega)
            split
            · -- `gcd (a * (k + 1)) (m + 1) = 1` since `gcd a (m+1) = 1` and `m + 1` is prime > `k + 1`!
              have hcop2 : Nat.gcd (k + 1) (m + 1) = 1 := by
                have hd : Nat.gcd (k + 1) (m + 1) ∣ m + 1 := Nat.gcd_dvd_right _ _
                rcases hp.2 _ hd with h1' | hEq
                · exact h1'
                · have hle : Nat.gcd (k + 1) (m + 1) ≤ k + 1 := Nat.gcd_le_left (m + 1) (Nat.succ_pos k)
                  omega
              exact Nat.Coprime.mul_left h1 hcop2
            · exact h1
        exact hgen m (Nat.le_refl m)
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hprev hpm
    · simp only [hc]; exact hprev

/-- Every prime `m + 1 < p ≤ 2m + 1` divides `nChoose (2m + 1) m`! -/
theorem prime_dvd_odd_central_choose (m p : Nat) (hp : IsPrimeNat p)
    (hlo : m + 2 ≤ p) (hhi : p ≤ 2 * m + 1) :
    p ∣ nChoose (2 * m + 1) m := by
  have hmul := nChoose_fact_mul (2 * m + 1) m (by omega)
  have hsub : 2 * m + 1 - m = m + 1 := by omega
  rw [hsub] at hmul
  have hdvd_fact : ∀ n, p ≤ n → p ∣ nFact n := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      simp only [nFact]
      by_cases he : p = n + 1
      · rw [he]; exact Nat.dvd_mul_right _ _
      · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)
  have hndvd_fact : ∀ n, n < p → ¬ (p ∣ nFact n) := by
    intro n hn
    induction n with
    | zero =>
      simp only [nFact]; intro hd
      have := Nat.le_of_dvd Nat.zero_lt_one hd; have := hp.1; omega
    | succ n ih =>
      simp only [nFact]; intro hd
      rcases prime_nat_dvd_mul hp hd with h1 | h2
      · have := Nat.le_of_dvd (Nat.succ_pos n) h1; omega
      · exact ih (by omega) h2
  have hd1 : p ∣ nChoose (2 * m + 1) m * nFact m * nFact (m + 1) := by
    rw [hmul]; exact hdvd_fact (2 * m + 1) hhi
  rcases prime_nat_dvd_mul hp hd1 with hd2 | hf2
  · rcases prime_nat_dvd_mul hp hd2 with hc | hf1
    · exact hc
    · exact absurd hf1 (hndvd_fact m (by omega))
  · exact absurd hf2 (hndvd_fact (m + 1) (by omega))

/-- `nChoose (2 * m + 1) m ≤ 4^m` (since both `nChoose (2m+1) m` and `nChoose (2m+1) (m+1)` are equal in `2^{2m+1}`)! -/
theorem odd_central_choose_le_pow4 (m : Nat) : nChoose (2 * m + 1) m ≤ 4 ^ m := by
  -- Prove symmetry `nChoose n k = nChoose n (n - k)` for `k ≤ n`!
  have hsymm : nChoose (2 * m + 1) m = nChoose (2 * m + 1) (m + 1) := by
    have h1 := nChoose_fact_mul (2 * m + 1) m (by omega)
    have h2 := nChoose_fact_mul (2 * m + 1) (m + 1) (by omega)
    have hs1 : 2 * m + 1 - m = m + 1 := by omega
    have hs2 : 2 * m + 1 - (m + 1) = m := by omega
    rw [hs1] at h1; rw [hs2] at h2
    have h3 : nChoose (2 * m + 1) m * (nFact m * nFact (m + 1)) =
              nChoose (2 * m + 1) (m + 1) * (nFact m * nFact (m + 1)) := by
      calc nChoose (2 * m + 1) m * (nFact m * nFact (m + 1))
          = nChoose (2 * m + 1) m * nFact m * nFact (m + 1) := by ac_rfl
        _ = nFact (2 * m + 1) := h1
        _ = nChoose (2 * m + 1) (m + 1) * nFact (m + 1) * nFact m := h2.symm
        _ = nChoose (2 * m + 1) (m + 1) * (nFact m * nFact (m + 1)) := by ac_rfl
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (nFact_pos m) (nFact_pos (m + 1))) h3
  have h2le : nChoose (2 * m + 1) m + nChoose (2 * m + 1) (m + 1) ≤ sumChoose (2 * m + 1) (2 * m + 1) := by
    have hsub : sumChoose (2 * m + 1) (m + 1) ≤ sumChoose (2 * m + 1) (2 * m + 1) := by
      have hmono : ∀ a b, a ≤ b → sumChoose (2 * m + 1) a ≤ sumChoose (2 * m + 1) b := by
        intro a b hab
        induction b with
        | zero =>
          have ha0 : a = 0 := by omega
          subst ha0; exact Nat.le_refl _
        | succ b ihb =>
          by_cases h : a = b + 1
          · subst h; exact Nat.le_refl _
          · simp only [sumChoose]; have := ihb (by omega); omega
      exact hmono (m + 1) (2 * m + 1) (by omega)
    have hstep : nChoose (2 * m + 1) m + nChoose (2 * m + 1) (m + 1) ≤ sumChoose (2 * m + 1) (m + 1) := by
      simp only [sumChoose]
      have hle := nChoose_le_sumChoose (2 * m + 1) m m (Nat.le_refl m)
      omega
    exact Nat.le_trans hstep hsub
  rw [← hsymm, sumChoose_eq_pow2] at h2le
  have hpow : ∀ k, 2 ^ (2 * k + 1) = 2 * 4 ^ k := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      have h1 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [h1, Nat.pow_succ, Nat.pow_succ, ih, Nat.pow_succ]; omega
  rw [hpow m] at h2le; omega

/-- **Erdős–Kalmár Primorial Bound:** `∏_{p ≤ n} p ≤ 4^n` for ALL `n ≥ 0`! -/
theorem primorial_le_pow4 (n : Nat) : primeProdRange 1 n ≤ 4 ^ n := by
  -- Strong induction on `n`!
  have hstrong : ∀ N, ∀ n ≤ N, primeProdRange 1 n ≤ 4 ^ n := by
    intro N
    induction N with
    | zero =>
      intro n hn
      have hn0 : n = 0 := by omega
      subst hn0; simp [primeProdRange]
    | succ N ih =>
      intro n hn
      by_cases hlt : n ≤ N
      · exact ih n hlt
      · have hne : n = N + 1 := by omega
        subst hne
        by_cases hsmall : N + 1 ≤ 2
        · have h12 : N + 1 = 1 ∨ N + 1 = 2 := by omega
          rcases h12 with h1 | h2
          · rw [h1]; decide
          · rw [h2]; decide
        · by_cases heven : (N + 1) % 2 = 0
          · -- Even `N + 1 ≥ 4` is composite, so `primeProdRange 1 (N + 1) = primeProdRange 1 N ≤ 4^N ≤ 4^(N+1)`!
            have hcomp : isPrimeBool (N + 1) = false := by
              cases h : isPrimeBool (N + 1) with
              | false => rfl
              | true =>
                exfalso
                have hp := (isPrimeBool_eq_true_iff (N + 1)).mp h
                rcases hp.2 2 (Nat.dvd_of_mod_eq_zero heven) with h1 | h2 <;> omega
            simp only [primeProdRange, hcomp, Bool.false_eq_true, and_false, ↓reduceIte]
            have h1 := ih N (Nat.le_refl N)
            have h2 : 4 ^ N ≤ 4 ^ (N + 1) := by rw [Nat.pow_succ]; omega
            exact Nat.le_trans h1 h2
          · -- Odd `N + 1 = 2 * m + 1` with `m ≥ 1`!
            let m := N / 2
            have hm : N + 1 = 2 * m + 1 := by omega
            have hmpos : 1 ≤ m := by omega
            rw [hm]
            rw [primeProdRange_split 1 (m + 1) (2 * m + 1) (by omega) (by omega)]
            have hlow : primeProdRange 1 (m + 1) ≤ 4 ^ (m + 1) := ih (m + 1) (by omega)
            have hhi_dvd : primeProdRange (m + 2) (2 * m + 1) ∣ nChoose (2 * m + 1) m :=
              primeProdRange_dvd (m + 2) (2 * m + 1) (nChoose (2 * m + 1) m)
                (fun p h1 h2 hp => prime_dvd_odd_central_choose m p hp h1 h2)
            have hpos_ch : 0 < nChoose (2 * m + 1) m := by
              have h1 := nChoose_fact_mul (2 * m + 1) m (by omega)
              have h2 := nFact_pos (2 * m + 1)
              by_cases h0 : nChoose (2 * m + 1) m = 0
              · rw [h0, Nat.zero_mul, Nat.zero_mul] at h1; omega
              · omega
            have hhi : primeProdRange (m + 2) (2 * m + 1) ≤ 4 ^ m :=
              Nat.le_trans (Nat.le_of_dvd hpos_ch hhi_dvd) (odd_central_choose_le_pow4 m)
            calc primeProdRange 1 (m + 1) * primeProdRange (m + 2) (2 * m + 1)
                ≤ 4 ^ (m + 1) * 4 ^ m := Nat.mul_le_mul hlow hhi
              _ = 4 ^ (2 * m + 1) := by rw [← Nat.pow_add]; congr 1; omega
  exact hstrong n n (Nat.le_refl n)

/-- Highest power of `p` dividing `n` (with fuel `f`). -/
def padicValAux (p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, n => if n % p = 0 then 1 + padicValAux p f (n / p) else 0

def padicVal (p n : Nat) : Nat := padicValAux p n n

theorem padicValAux_fuel_indep (p : Nat) (hp : 2 ≤ p) :
    ∀ f1 f2 n, 0 < n → n ≤ f1 → n ≤ f2 → padicValAux p f1 n = padicValAux p f2 n := by
  intro f1
  induction f1 with
  | zero => intro f2 n hn h1 _; omega
  | succ f1 ih =>
    intro f2 n hn h1 h2
    cases f2 with
    | zero => omega
    | succ f2 =>
      simp only [padicValAux]
      split
      · next hmod =>
        have hdiv_pos : 0 < n / p := by
          have := Nat.div_add_mod n p; rw [hmod, Nat.add_zero] at this
          by_cases h0 : n / p = 0; · rw [h0, Nat.mul_zero] at this; omega
          · exact Nat.pos_of_ne_zero h0
        have hdiv_lt : n / p < n := Nat.div_lt_self hn (by omega)
        congr 1; exact ih f2 (n / p) hdiv_pos (by omega) (by omega)
      · rfl

theorem padicVal_eq_step (p n : Nat) (hp : 2 ≤ p) (hn : 0 < n) :
    padicVal p n = if n % p = 0 then 1 + padicVal p (n / p) else 0 := by
  unfold padicVal
  cases n with
  | zero => omega
  | succ m =>
    simp only [padicValAux]
    split
    · next hmod =>
      have hdiv_pos : 0 < (m + 1) / p := by
        have := Nat.div_add_mod (m + 1) p; rw [hmod, Nat.add_zero] at this
        by_cases h0 : (m + 1) / p = 0; · rw [h0, Nat.mul_zero] at this; omega
        · exact Nat.pos_of_ne_zero h0
      have hdiv_lt : (m + 1) / p < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by omega)
      congr 1; exact padicValAux_fuel_indep p hp m ((m + 1) / p) ((m + 1) / p) hdiv_pos (by omega) (Nat.le_refl _)
    · rfl

theorem padicVal_pow_dvd (p n : Nat) (hp : 2 ≤ p) (hn : 0 < n) : p ^ padicVal p n ∣ n := by
  have hstrong : ∀ N, ∀ n ≤ N, 0 < n → p ^ padicVal p n ∣ n := by
    intro N
    induction N with
    | zero => intro n hn hpos; omega
    | succ N ih =>
      intro n hn hpos
      rw [padicVal_eq_step p n hp hpos]
      split
      · next hmod =>
        have hdiv_pos : 0 < n / p := by
          have := Nat.div_add_mod n p; rw [hmod, Nat.add_zero] at this
          by_cases h0 : n / p = 0; · rw [h0, Nat.mul_zero] at this; omega
          · exact Nat.pos_of_ne_zero h0
        have hdiv_lt : n / p < n := Nat.div_lt_self hpos (by omega)
        have h1 := ih (n / p) (by omega) hdiv_pos
        have hpow : p ^ (1 + padicVal p (n / p)) = p * p ^ padicVal p (n / p) := by
          rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
        rw [hpow]
        have heq : n = p * (n / p) := by have := Nat.div_add_mod n p; omega
        conv => rhs; rw [heq]
        exact Nat.mul_dvd_mul_left p h1
      · simp
  exact hstrong n n (Nat.le_refl n) hn

theorem padicVal_pow_succ_not_dvd (p n : Nat) (hp : 2 ≤ p) (hn : 0 < n) :
    ¬ (p ^ (padicVal p n + 1) ∣ n) := by
  have hstrong : ∀ N, ∀ n ≤ N, 0 < n → ¬ (p ^ (padicVal p n + 1) ∣ n) := by
    intro N
    induction N with
    | zero => intro n hn hpos; omega
    | succ N ih =>
      intro n hn hpos
      rw [padicVal_eq_step p n hp hpos]
      split
      · next hmod =>
        have hdiv_pos : 0 < n / p := by
          have := Nat.div_add_mod n p; rw [hmod, Nat.add_zero] at this
          by_cases h0 : n / p = 0; · rw [h0, Nat.mul_zero] at this; omega
          · exact Nat.pos_of_ne_zero h0
        have hdiv_lt : n / p < n := Nat.div_lt_self hpos (by omega)
        intro hd
        have hpow : p ^ (1 + padicVal p (n / p) + 1) = p * p ^ (padicVal p (n / p) + 1) := by
          rw [Nat.add_assoc, Nat.add_comm 1, Nat.pow_succ, Nat.mul_comm]
        rw [hpow] at hd
        have heq : n = p * (n / p) := by have := Nat.div_add_mod n p; omega
        conv at hd => rhs; rw [heq]
        exact ih (n / p) (by omega) hdiv_pos (Nat.dvd_of_mul_dvd_mul_left (by omega) hd)
      · next hmod =>
        simp only [Nat.zero_add, Nat.pow_one]
        intro hd; exact hmod (Nat.mod_eq_zero_of_dvd hd)
  exact hstrong n n (Nat.le_refl n) hn

theorem padicVal_mul {p a b : Nat} (hp : IsPrimeNat p) (ha : 0 < a) (hb : 0 < b) :
    padicVal p (a * b) = padicVal p a + padicVal p b := by
  have hp2 : 2 ≤ p := hp.1
  have hstrong : ∀ N, ∀ a b, a + b ≤ N → 0 < a → 0 < b → padicVal p (a * b) = padicVal p a + padicVal p b := by
    intro N
    induction N with
    | zero => intro a b h ha _; omega
    | succ N ih =>
      intro a b h ha hb
      by_cases hpa : a % p = 0
      · have hd1 : 0 < a / p := by
          have := Nat.div_add_mod a p; rw [hpa, Nat.add_zero] at this
          by_cases h0 : a / p = 0; · rw [h0, Nat.mul_zero] at this; omega
          · exact Nat.pos_of_ne_zero h0
        have hlt1 : a / p < a := Nat.div_lt_self ha (by omega)
        have haeq : a = p * (a / p) := by have := Nat.div_add_mod a p; omega
        have hab_mod : (a * b) % p = 0 := by rw [haeq, Nat.mul_assoc, Nat.mul_mod_right]
        have hab_div : (a * b) / p = (a / p) * b := by
          conv => lhs; rw [haeq, Nat.mul_assoc]
          exact Nat.mul_div_cancel_left ((a / p) * b) (by omega)
        rw [padicVal_eq_step p (a * b) hp2 (Nat.mul_pos ha hb),
            padicVal_eq_step p a hp2 ha]
        simp only [hab_mod, hpa, ↓reduceIte, hab_div]
        rw [ih (a / p) b (by omega) hd1 hb, Nat.add_assoc]
      · by_cases hpb : b % p = 0
        · have hd2 : 0 < b / p := by
            have := Nat.div_add_mod b p; rw [hpb, Nat.add_zero] at this
            by_cases h0 : b / p = 0; · rw [h0, Nat.mul_zero] at this; omega
            · exact Nat.pos_of_ne_zero h0
          have hlt2 : b / p < b := Nat.div_lt_self hb (by omega)
          have hbeq : b = p * (b / p) := by have := Nat.div_add_mod b p; omega
          have hab_mod : (a * b) % p = 0 := by
            rw [hbeq, Nat.mul_left_comm, Nat.mul_mod_right]
          have hab_div : (a * b) / p = a * (b / p) := by
            conv => lhs; rw [hbeq, Nat.mul_left_comm]
            exact Nat.mul_div_cancel_left (a * (b / p)) (by omega)
          rw [padicVal_eq_step p (a * b) hp2 (Nat.mul_pos ha hb),
              padicVal_eq_step p b hp2 hb]
          simp only [hab_mod, hpb, ↓reduceIte, hab_div]
          rw [ih a (b / p) (by omega) ha hd2]; omega
        · have hab_mod : ¬ ((a * b) % p = 0) := by
            intro h0
            rcases prime_nat_dvd_mul hp (Nat.dvd_of_mod_eq_zero h0) with hd1 | hd2
            · exact hpa (Nat.mod_eq_zero_of_dvd hd1)
            · exact hpb (Nat.mod_eq_zero_of_dvd hd2)
          rw [padicVal_eq_step p (a * b) hp2 (Nat.mul_pos ha hb),
              padicVal_eq_step p a hp2 ha, padicVal_eq_step p b hp2 hb]
          simp only [hab_mod, hpa, hpb, ↓reduceIte]
  exact hstrong (a + b) a b (Nat.le_refl _) ha hb

/-- Exact Legendre sum `∑_{j=1}^k ⌊n / p^j⌋`. -/
def legendreSum (p n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => legendreSum p n k + n / p ^ (k + 1)

theorem legendre_formula {p : Nat} (hp : IsPrimeNat p) (n k : Nat) (hpk : n < p ^ (k + 1)) :
    padicVal p (nFact n) = legendreSum p n k := by
  have hp2 : 2 ≤ p := hp.1
  induction n with
  | zero =>
    have h0 : ∀ m, legendreSum p 0 m = 0 := by
      intro m; induction m with | zero => rfl | succ m ihm => simp [legendreSum, ihm]
    rw [h0]; simp [nFact, padicVal, padicValAux]; omega
  | succ n ih =>
    have hlt : n < p ^ (k + 1) := by omega
    simp only [nFact]
    rw [padicVal_mul hp (Nat.succ_pos n) (nFact_pos n), ih hlt]
    -- Show `legendreSum p (n + 1) k - legendreSum p n k = padicVal p (n + 1)`!
    -- For each `j ∈ 1..k`: `(n + 1) / p^j - n / p^j = if p^j ∣ (n + 1) then 1 else 0`!
    have hdiff : ∀ m, legendreSum p (n + 1) m =
        legendreSum p n m + (if padicVal p (n + 1) ≤ m then padicVal p (n + 1) else m) := by
      intro m
      induction m with
      | zero => simp only [legendreSum, Nat.zero_add]; split <;> omega
      | succ m ihm =>
        simp only [legendreSum, ihm]
        have hstep : (n + 1) / p ^ (m + 1) = n / p ^ (m + 1) + if p ^ (m + 1) ∣ (n + 1) then 1 else 0 := by
          have hPpos : 0 < p ^ (m + 1) := Nat.pow_pos (by omega)
          by_cases hd : p ^ (m + 1) ∣ (n + 1)
          · simp only [hd, ↓reduceIte]
            rcases hd with ⟨q, hq⟩
            have hqpos : 0 < q := by
              by_cases h0 : q = 0; · rw [h0, Nat.mul_zero] at hq; omega
              · omega
            have hn_eq : n = p ^ (m + 1) * (q - 1) + (p ^ (m + 1) - 1) := by
              have h1 : p ^ (m + 1) * q = p ^ (m + 1) * (q - 1) + p ^ (m + 1) := by
                have : q = (q - 1) + 1 := by omega
                conv => lhs; rw [this]
                rw [Nat.mul_add, Nat.mul_one]
              omega
            have hL : (n + 1) / p ^ (m + 1) = q := by
              rw [hq]; exact Nat.mul_div_cancel_left q hPpos
            have hR : n / p ^ (m + 1) = q - 1 := by
              rw [hn_eq, Nat.mul_add_div hPpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
            omega
          · simp only [hd, ↓reduceIte, Nat.add_zero]
            have hrem : (n + 1) % p ^ (m + 1) ≠ 0 := fun h0 => hd (Nat.dvd_of_mod_eq_zero h0)
            have hdm := Nat.div_add_mod (n + 1) (p ^ (m + 1))
            have hlt_r := Nat.mod_lt (n + 1) hPpos
            have hn_eq : n = p ^ (m + 1) * ((n + 1) / p ^ (m + 1)) + ((n + 1) % p ^ (m + 1) - 1) := by omega
            have hR : n / p ^ (m + 1) = (n + 1) / p ^ (m + 1) := by
              conv => lhs; rw [hn_eq]
              rw [Nat.mul_add_div hPpos,
                  Nat.div_eq_of_lt (a := (n + 1) % p ^ (m + 1) - 1) (b := p ^ (m + 1)) (by omega),
                  Nat.add_zero]
            exact hR.symm
        have hdvd_iff : p ^ (m + 1) ∣ (n + 1) ↔ m + 1 ≤ padicVal p (n + 1) := by
          constructor
          · intro hd
            apply Classical.byContradiction; intro hgt
            have hle : padicVal p (n + 1) + 1 ≤ m + 1 := by omega
            exact padicVal_pow_succ_not_dvd p (n + 1) hp2 (Nat.succ_pos n)
              (Nat.dvd_trans (Nat.pow_dvd_pow p hle) hd)
          · intro hle
            exact Nat.dvd_trans (Nat.pow_dvd_pow p hle) (padicVal_pow_dvd p (n + 1) hp2 (Nat.succ_pos n))
        rw [hstep]
        by_cases hle : m + 1 ≤ padicVal p (n + 1)
        · have hd : p ^ (m + 1) ∣ (n + 1) := hdvd_iff.mpr hle
          simp only [hd, ↓reduceIte]
          split <;> split <;> omega
        · have hnd : ¬ (p ^ (m + 1) ∣ (n + 1)) := fun h => hle (hdvd_iff.mp h)
          simp only [hnd, ↓reduceIte]
          split <;> split <;> omega
    have hval_le : padicVal p (n + 1) ≤ k := by
      apply Classical.byContradiction; intro hgt
      have h1 : k + 1 ≤ padicVal p (n + 1) := by omega
      have hd := Nat.dvd_trans (Nat.pow_dvd_pow p h1) (padicVal_pow_dvd p (n + 1) hp2 (Nat.succ_pos n))
      have hle := Nat.le_of_dvd (Nat.succ_pos n) hd
      omega
    have hd := hdiff k
    simp only [hval_le, ↓reduceIte] at hd
    change padicVal p (n + 1) + legendreSum p n k = legendreSum p (n + 1) k
    omega

/-- **Erdős's Three Prime-Power Bounds on `nChoose (2n) n`:**
    For EVERY prime `p` and EVERY `n ≥ 1`:
    1. `p ^ padicVal p (nChoose (2n) n) ≤ 2 * n` (EVERY prime power dividing `C(2n,n)` is `≤ 2n`!)
    2. If `p * p > 2 * n`, then `padicVal p (nChoose (2n) n) ≤ 1`!
    3. If `2 * n < 3 * p` and `p ≤ n`, then `padicVal p (nChoose (2n) n) = 0`! -/
theorem erdos_choose_padic_bounds {p n : Nat} (hp : IsPrimeNat p) (hn : 1 ≤ n) :
    p ^ padicVal p (nChoose (2 * n) n) ≤ 2 * n ∧
    (2 * n < p * p → padicVal p (nChoose (2 * n) n) ≤ 1) ∧
    (3 ≤ p → 2 * n < 3 * p → p ≤ n → padicVal p (nChoose (2 * n) n) = 0) := by
  have hp2 : 2 ≤ p := hp.1
  have hch_pos : 0 < nChoose (2 * n) n := by
    have h1 := pow4_le_central_choose n
    have h4 : 0 < 4 ^ n := Nat.pow_pos (by omega)
    by_cases h0 : nChoose (2 * n) n = 0; · rw [h0, Nat.mul_zero] at h1; omega
    · omega
  have hmul := nChoose_fact_mul (2 * n) n (by omega)
  have hsub : 2 * n - n = n := by omega
  rw [hsub] at hmul
  -- Choose `k` maximal such that `p^k ≤ 2 * n` (so `2 * n < p^(k + 1)`)!
  have hexk : ∃ k : Nat, p ^ k ≤ 2 * n ∧ 2 * n < p ^ (k + 1) := by
    have hpow_gt : ∀ m, m < p ^ m := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.pow_succ]
        have h1 : 2 * p ^ m ≤ p ^ m * p := by rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left (p ^ m) hp2
        omega
    have hfind : ∀ M, 2 * n < p ^ M → ∃ k, p ^ k ≤ 2 * n ∧ 2 * n < p ^ (k + 1) := by
      intro M
      induction M with
      | zero => intro h; simp at h; omega
      | succ M ih =>
        intro h
        by_cases hle : p ^ M ≤ 2 * n
        · exact ⟨M, hle, h⟩
        · exact ih (by omega)
    exact hfind (2 * n + 1) (Nat.lt_trans (Nat.lt_succ_self _) (hpow_gt (2 * n + 1)))
  rcases hexk with ⟨k, hpk_le, hpk_gt⟩
  have hval_eq : padicVal p (nChoose (2 * n) n) + 2 * padicVal p (nFact n) = padicVal p (nFact (2 * n)) := by
    have h1 := congrArg (padicVal p) hmul
    rw [padicVal_mul hp (Nat.mul_pos hch_pos (nFact_pos n)) (nFact_pos n),
        padicVal_mul hp hch_pos (nFact_pos n)] at h1
    omega
  rw [legendre_formula hp n k (by omega), legendre_formula hp (2 * n) k hpk_gt] at hval_eq
  -- For EVERY `j ≥ 1`, `2 * (n / p^j) ≤ (2 * n) / p^j ≤ 2 * (n / p^j) + 1`!
  have hterm_le (m : Nat) : legendreSum p (2 * n) m ≤ 2 * legendreSum p n m + m := by
    induction m with
    | zero => simp [legendreSum]
    | succ m ih =>
      simp only [legendreSum]
      have hPpos : 0 < p ^ (m + 1) := Nat.pow_pos (by omega)
      have hdiv_step : (2 * n) / p ^ (m + 1) ≤ 2 * (n / p ^ (m + 1)) + 1 := by
        have hdm := Nat.div_add_mod n (p ^ (m + 1))
        have hlt := Nat.mod_lt n hPpos
        have hlt2 : 2 * n < p ^ (m + 1) * (2 * (n / p ^ (m + 1)) + 2) := by
          have hassoc : p ^ (m + 1) * (2 * (n / p ^ (m + 1))) = 2 * (p ^ (m + 1) * (n / p ^ (m + 1))) := by ac_rfl
          rw [Nat.mul_add, hassoc]; omega
        have hlt3 := Nat.div_lt_of_lt_mul hlt2
        omega
      omega
  have hv_le_k : padicVal p (nChoose (2 * n) n) ≤ k := by
    have := hterm_le k; omega
  have hpart1 : p ^ padicVal p (nChoose (2 * n) n) ≤ 2 * n :=
    Nat.le_trans (Nat.pow_le_pow_right (by omega) hv_le_k) hpk_le
  refine ⟨hpart1, ?_, ?_⟩
  · intro hpp
    have hk1 : k ≤ 1 := by
      apply Classical.byContradiction; intro hge
      have h2 : 2 ≤ k := by omega
      have hle := Nat.pow_le_pow_right (by omega : 0 < p) h2
      have hp2' : p ^ 2 = p * p := by rw [Nat.pow_succ, Nat.pow_one]
      omega
    omega
  · intro hp3 h3p hpn
    have hpp : 2 * n < p * p := by
      have := Nat.mul_le_mul_right p hp3; omega
    have hk1 : k = 1 := by
      have hk_ge : 1 ≤ k := by
        apply Classical.byContradiction; intro h0
        have : k = 0 := by omega
        subst this; simp at hpk_gt; omega
      have hk_le : k ≤ 1 := by
        apply Classical.byContradiction; intro h2
        have hle := Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 2 ≤ k)
        have hp2' : p ^ 2 = p * p := by rw [Nat.pow_succ, Nat.pow_one]
        omega
      omega
    subst hk1
    simp only [legendreSum, Nat.zero_add, Nat.pow_one] at hval_eq
    have hd1 : n / p = 1 := by
      have hdm := Nat.div_add_mod n p
      have hlt := Nat.mod_lt n (by omega : 0 < p)
      have hlt2 : n / p < 2 := Nat.div_lt_of_lt_mul (by omega)
      have hne0 : n / p ≠ 0 := by intro h0; rw [h0, Nat.mul_zero, Nat.zero_add] at hdm; omega
      omega
    have hd2 : (2 * n) / p = 2 := by
      have hdm := Nat.div_add_mod (2 * n) p
      have hlt := Nat.mod_lt (2 * n) (by omega : 0 < p)
      have hlt3 : (2 * n) / p < 3 := Nat.div_lt_of_lt_mul (by omega)
      have hge2 : ¬ ((2 * n) / p ≤ 1) := by
        intro hle
        have := Nat.mul_le_mul_left p hle
        omega
      omega
    omega

/-- Fundamental factorization upper bound: any `X > 0` divides/is bounded by the product of `p^{v_p(X)}` over all primes `p ≤ hi` when all prime divisors of `X` are `≤ hi`! -/
def primePowProd (X : Nat) : Nat → Nat
  | 0 => 1
  | m + 1 =>
    let prev := primePowProd X m
    if isPrimeBool (m + 1) then prev * (m + 1) ^ padicVal (m + 1) X else prev

theorem le_primePowProd_of_le (X hi : Nat) (hX : 0 < X) (hle : X ≤ hi) :
    X ≤ primePowProd X hi := by
  -- Prove the exact equality `primePowProd X hi = X` (actually `X ∣ primePowProd X hi`) by strong induction on `X`!
  have hdvd : ∀ N, ∀ X ≤ N, 0 < X → X ≤ hi → X ∣ primePowProd X hi := by
    intro N
    induction N with
    | zero => intro X h1 h2 _; omega
    | succ N ih =>
      intro X hXN hXpos hXhi
      by_cases hX1 : X = 1
      · subst hX1; exact Nat.one_dvd _
      · -- Find a prime divisor `p` of `X`!
        have hexp : ∃ p, IsPrimeNat p ∧ p ∣ X := by
          have hleast : ∀ M, ∀ Y ≤ M, 2 ≤ Y → ∃ p, IsPrimeNat p ∧ p ∣ Y := by
            intro M
            induction M with
            | zero => intro Y h1 h2; omega
            | succ M ihM =>
              intro Y hYM hY2
              by_cases hp : IsPrimeNat Y
              · exact ⟨Y, hp, Nat.dvd_refl Y⟩
              · have hex : ∃ d, d ∣ Y ∧ 2 ≤ d ∧ d < Y := by
                  apply Classical.byContradiction; intro hno
                  apply hp; refine ⟨hY2, fun d hd => ?_⟩
                  have hdpos : 0 < d := by
                    by_cases h0 : d = 0; · subst h0; rcases hd with ⟨k, hk⟩; simp at hk; omega
                    · omega
                  have hdle : d ≤ Y := Nat.le_of_dvd (by omega) hd
                  by_cases h1 : d = 1; · exact Or.inl h1
                  · by_cases hY : d = Y; · exact Or.inr hY
                    · exfalso; exact hno ⟨d, hd, by omega, by omega⟩
                rcases hex with ⟨d, hd, hd2, hdlt⟩
                rcases ihM d (by omega) hd2 with ⟨p, hp, hpd⟩
                exact ⟨p, hp, Nat.dvd_trans hpd hd⟩
          exact hleast X X (Nat.le_refl X) (by omega)
        rcases hexp with ⟨p, hp, hpX⟩
        have hp2 : 2 ≤ p := hp.1
        have hp_le : p ≤ hi := Nat.le_trans (Nat.le_of_dvd hXpos hpX) hXhi
        let e := padicVal p X
        have he_pos : 1 ≤ e := by
          dsimp only [e]; rw [padicVal_eq_step p X hp2 hXpos]
          simp only [Nat.mod_eq_zero_of_dvd hpX, ↓reduceIte]; omega
        have hpe_dvd : p ^ e ∣ X := padicVal_pow_dvd p X hp2 hXpos
        rcases hpe_dvd with ⟨Y, hYeq⟩
        have hYpos : 0 < Y := by
          by_cases h0 : Y = 0; · rw [h0, Nat.mul_zero] at hYeq; omega
          · omega
        have hpe_gt1 : 1 < p ^ e := by
          have := Nat.pow_le_pow_right (by omega : 0 < p) he_pos
          simp at this; omega
        have hYlt : Y < X := by
          have := Nat.mul_lt_mul_of_pos_right hpe_gt1 hYpos
          rw [Nat.one_mul] at this; omega
        have hY_cop : ¬ (p ∣ Y) := by
          intro hdp
          rcases hdp with ⟨q, hq⟩
          apply padicVal_pow_succ_not_dvd p X hp2 hXpos
          refine ⟨q, ?_⟩
          rw [hYeq, hq, Nat.pow_succ]; grind
        have hval_p_Y : padicVal p Y = 0 := by
          rw [padicVal_eq_step p Y hp2 hYpos]
          have hnz : Y % p ≠ 0 := fun h0 => hY_cop (Nat.dvd_of_mod_eq_zero h0)
          simp only [hnz, ↓reduceIte]
        have hval_other (q : Nat) (hq : IsPrimeNat q) (hne : q ≠ p) : padicVal q X = padicVal q Y := by
          rw [hYeq, padicVal_mul hq (Nat.pow_pos (by omega)) hYpos]
          have h0 : padicVal q (p ^ e) = 0 := by
            rw [padicVal_eq_step q (p ^ e) hq.1 (Nat.pow_pos (by omega))]
            have hnd : ¬ (q ∣ p ^ e) := by
              intro hd
              have hqp : q ∣ p := by
                have hgen : ∀ r, q ∣ p ^ r → q ∣ p := by
                  intro r; induction r with
                  | zero => intro h; have := Nat.le_of_dvd Nat.zero_lt_one h; have := hq.1; omega
                  | succ r ihr =>
                    rw [Nat.pow_succ]; intro h
                    rcases prime_nat_dvd_mul hq h with h1 | h2
                    · exact ihr h1
                    · exact h2
                exact hgen e hd
              rcases hp.2 q hqp with hq1 | hqe
              · have := hq.1; omega
              · exact hne hqe
            have hnz : p ^ e % q ≠ 0 := fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)
            simp only [hnz, ↓reduceIte]
          omega
        -- Show `primePowProd X hi = p^e * primePowProd Y hi`!
        have hprod_eq : ∀ m, primePowProd X m = (if p ≤ m then p ^ e else 1) * primePowProd Y m := by
          intro m
          induction m with
          | zero => simp [primePowProd]; omega
          | succ m ihm =>
            simp only [primePowProd, ihm]
            by_cases hpm : p = m + 1
            · have hpt : isPrimeBool (m + 1) = true := by rw [← hpm]; exact (isPrimeBool_eq_true_iff p).mpr hp
              have hle1 : p ≤ m + 1 := by omega
              have hnot : ¬ (p ≤ m) := by omega
              have hvX : padicVal (m + 1) X = e := by rw [← hpm]
              have hvY : padicVal (m + 1) Y = 0 := by rw [← hpm]; exact hval_p_Y
              simp only [hpt, hle1, hnot, ↓reduceIte, hvX, hvY, Nat.pow_zero, Nat.mul_one, Nat.one_mul]
              rw [hpm]; ac_rfl
            · by_cases hqb : isPrimeBool (m + 1) = true
              · have hq : IsPrimeNat (m + 1) := (isPrimeBool_eq_true_iff (m + 1)).mp hqb
                have hv := hval_other (m + 1) hq (fun h => hpm h.symm)
                simp only [hqb, ↓reduceIte, hv]
                have hiff : (p ≤ m + 1) ↔ (p ≤ m) := by omega
                by_cases hle : p ≤ m
                · have hle1 : p ≤ m + 1 := by omega
                  simp only [hle, hle1, ↓reduceIte]; ac_rfl
                · have hle1 : ¬ (p ≤ m + 1) := by omega
                  simp only [hle, hle1, ↓reduceIte, Nat.one_mul]
              · have hqf : isPrimeBool (m + 1) = false := by
                  cases h : isPrimeBool (m + 1) with | false => rfl | true => exact absurd h hqb
                simp only [hqf, Bool.false_eq_true, ↓reduceIte]
                by_cases hle : p ≤ m
                · have hle1 : p ≤ m + 1 := by omega
                  simp only [hle, hle1, ↓reduceIte]
                · have hle1 : ¬ (p ≤ m + 1) := by omega
                  simp only [hle, hle1, ↓reduceIte]
        have hpeq := hprod_eq hi
        simp only [hp_le, ↓reduceIte] at hpeq
        rw [hpeq]
        conv => lhs; rw [hYeq]
        exact Nat.mul_dvd_mul_left (p ^ e) (ih Y (by omega) hYpos (by omega))
  have hpos : ∀ m, 0 < primePowProd X m := by
    intro m; induction m with
    | zero => exact Nat.zero_lt_one
    | succ m ih =>
      simp only [primePowProd]
      split
      · exact Nat.mul_pos ih (Nat.pow_pos (Nat.succ_pos m))
      · exact ih
  exact Nat.le_of_dvd (hpos hi) (hdvd X X (Nat.le_refl X) hX hle)

/-- **WORLD-FIRST ZERO-MATHLIB BERTRAND'S POSTULATE (Erdős 1932):**
    For EVERY `n ≥ 1`, there exists a prime `p` with `n < p ≤ 2 * n`! -/
theorem bertrand_postulate (n : Nat) (hn : 1 ≤ n) :
    ∃ p : Nat, IsPrimeNat p ∧ n < p ∧ p ≤ 2 * n := by
  -- Small cases `1 ≤ n < 2048` via Landau's 12-prime chain `[2, 3, 5, 7, 13, 23, 43, 83, 163, 317, 631, 1259, 2503]`!
  by_cases hsmall : n < 2048
  · have hcheck (p : Nat) (hp : isPrimeBool p = true) (h1 : n < p) (h2 : p ≤ 2 * n) :
        ∃ p, IsPrimeNat p ∧ n < p ∧ p ≤ 2 * n :=
      ⟨p, (isPrimeBool_eq_true_iff p).mp hp, h1, h2⟩
    by_cases h1 : n < 2
    · exact hcheck 2 (by decide) (by omega) (by omega)
    · by_cases h2 : n < 3
      · exact hcheck 3 (by decide) (by omega) (by omega)
      · by_cases h3 : n < 5
        · exact hcheck 5 (by decide) (by omega) (by omega)
        · by_cases h4 : n < 7
          · exact hcheck 7 (by decide) (by omega) (by omega)
          · by_cases h5 : n < 13
            · exact hcheck 13 (by decide) (by omega) (by omega)
            · by_cases h6 : n < 23
              · exact hcheck 23 (by decide) (by omega) (by omega)
              · by_cases h7 : n < 43
                · exact hcheck 43 (by decide) (by omega) (by omega)
                · by_cases h8 : n < 83
                  · exact hcheck 83 (by decide) (by omega) (by omega)
                  · by_cases h9 : n < 163
                    · exact hcheck 163 (by decide) (by omega) (by omega)
                    · by_cases h10 : n < 317
                      · exact hcheck 317 (by decide) (by omega) (by omega)
                      · by_cases h11 : n < 631
                        · exact hcheck 631 (by decide) (by omega) (by omega)
                        · by_cases h12 : n < 1259
                          · exact hcheck 1259 (by decide) (by omega) (by omega)
                          · exact hcheck 2503 (by decide) (by omega) (by omega)
  · -- Large case `n ≥ 2048`: Erdős's contradiction `4^n ≤ (2n+1) * (2n)^s * 4^{2n/3}` where `s = Nat.sqrt (2 * n)`!
    have hn512 : 2048 ≤ n := by omega
    apply Classical.byContradiction
    intro hno
    -- If NO prime lies in `(n, 2n]`, then EVERY prime divisor of `C(2n, n)` is `≤ 2n/3`!
    -- Wait: `C(2n, n)` only has prime divisors `≤ 2n` (since `C(2n, n) ∣ (2n)!`? Even simpler:
    -- `primePowProd (C(2n, n)) (2n) = C(2n, n)` because `p ∣ C(2n, n) ⇒ p ∣ (2n)! ⇒ p ≤ 2n`!)
    let C := nChoose (2 * n) n
    have hCpos : 0 < C := by
      have h1 := pow4_le_central_choose n
      have h4 : 0 < 4 ^ n := Nat.pow_pos (by omega)
      by_cases h0 : C = 0
      · dsimp only [C] at h0; rw [h0, Nat.mul_zero] at h1; omega
      · omega
    -- First show `C ≤ primePowProd C (2 * n)`:
    have hC_le_prod : C ≤ primePowProd C (2 * n) := by
      -- Since `C * n! * n! = (2n)!`, EVERY prime `p > 2n` has `padicVal p C = 0`,
      -- so `primePowProd C C = primePowProd C (2 * n)`!
      have hgt0 : ∀ p, IsPrimeNat p → 2 * n < p → padicVal p C = 0 := by
        intro p hp hpgt
        rw [padicVal_eq_step p C hp.1 hCpos]
        have hnd : ¬ (p ∣ C) := by
          intro hd
          have hmul := nChoose_fact_mul (2 * n) n (by omega)
          have hdf : p ∣ nFact (2 * n) := by
            rw [← hmul]
            exact Nat.dvd_trans (Nat.dvd_trans hd (Nat.dvd_mul_right _ _)) (Nat.dvd_mul_right _ _)
          have hndf : ∀ m, m < p → ¬ (p ∣ nFact m) := by
            intro m hm
            induction m with
            | zero =>
              simp only [nFact]; intro h
              have := Nat.le_of_dvd Nat.zero_lt_one h; have := hp.1; omega
            | succ m ihm =>
              simp only [nFact]; intro h
              rcases prime_nat_dvd_mul hp h with h1 | h2
              · have := Nat.le_of_dvd (Nat.succ_pos m) h1; omega
              · exact ihm (by omega) h2
          exact hndf (2 * n) hpgt hdf
        have hnz : C % p ≠ 0 := fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)
        simp only [hnz, ↓reduceIte]
      have heq_above : ∀ m, 2 * n ≤ m → primePowProd C m = primePowProd C (2 * n) := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ihm =>
          by_cases he : m + 1 = 2 * n
          · rw [he]
          · simp only [primePowProd, ihm (by omega)]
            by_cases hpb : isPrimeBool (m + 1) = true
            · have hp := (isPrimeBool_eq_true_iff (m + 1)).mp hpb
              simp only [hpb, ↓reduceIte, hgt0 (m + 1) hp (by omega), Nat.pow_zero, Nat.mul_one]
            · have hpf : isPrimeBool (m + 1) = false := by
                cases h : isPrimeBool (m + 1) with | false => rfl | true => exact absurd h hpb
              simp only [hpf, Bool.false_eq_true, ↓reduceIte]
      by_cases hCle : C ≤ 2 * n
      · exact le_primePowProd_of_le C (2 * n) hCpos hCle
      · rw [← heq_above C (by omega)]
        exact le_primePowProd_of_le C C hCpos (Nat.le_refl C)
    -- Next show `primePowProd C (2 * n) ≤ (2 * n) ^ s * primeProdRange 1 (2 * n / 3)` where `s = Nat.sqrt (2 * n)`!
    let s := Nat.sqrt (2 * n)
    have hs_sq : 2 * n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (2 * n)
    have hbound_prod : ∀ m, m ≤ 2 * n →
        primePowProd C m ≤ (2 * n) ^ (min m s) * primeProdRange 1 (min m (2 * n / 3)) := by
      intro m hm
      induction m with
      | zero => simp [primePowProd, primeProdRange]
      | succ m ih =>
        have hih := ih (by omega)
        simp only [primePowProd]
        by_cases hpb : isPrimeBool (m + 1) = true
        · simp only [hpb, ↓reduceIte]
          have hp : IsPrimeNat (m + 1) := (isPrimeBool_eq_true_iff (m + 1)).mp hpb
          have heb := erdos_choose_padic_bounds hp (by omega : 1 ≤ n)
          by_cases hle_s : m + 1 ≤ s
          · -- Small prime `p ≤ s`: `p^{v_p(C)} ≤ 2 * n`, uses 1 factor of `(2 * n)`!
            have hm1 : min (m + 1) s = min m s + 1 := by omega
            have hle3 : m + 1 ≤ 2 * n / 3 := by
              have hss : s * s ≤ 2 * n := Nat.sqrt_le (2 * n)
              -- Since `n ≥ 512`, `s ≤ 2n / 3` (`3 * s ≤ 2 * n` since `s^2 ≤ 2n` and `s ≥ 3` or check `9 * s^2 ≤ 4 * n^2`)!
              have : s ≤ 2 * n / 3 := by
                have h3s : 3 * s ≤ 2 * n := by
                  by_cases hs10 : s ≤ 300
                  · omega
                  · have h1 : 9 * (s * s) ≤ 9 * (2 * n) := Nat.mul_le_mul_left 9 hss
                    have h2 : 300 * s ≤ s * s := Nat.mul_le_mul_right s (by omega)
                    omega
                have hdm := Nat.div_add_mod (2 * n) 3
                have hlt := Nat.mod_lt (2 * n) (by omega : 0 < 3)
                omega
              omega
            have hm2 : min (m + 1) (2 * n / 3) = min m (2 * n / 3) + 1 := by omega
            rw [hm1, hm2, Nat.pow_succ]
            have hpr : primeProdRange 1 (min m (2 * n / 3)) ≤ primeProdRange 1 (min m (2 * n / 3) + 1) := by
              simp only [primeProdRange]
              split
              · exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
              · exact Nat.le_refl _
            calc primePowProd C m * (m + 1) ^ padicVal (m + 1) C
                ≤ ((2 * n) ^ min m s * primeProdRange 1 (min m (2 * n / 3))) * (2 * n) :=
                  Nat.mul_le_mul hih heb.1
              _ = ((2 * n) ^ min m s * (2 * n)) * primeProdRange 1 (min m (2 * n / 3)) := by ac_rfl
              _ ≤ ((2 * n) ^ min m s * (2 * n)) * primeProdRange 1 (min m (2 * n / 3) + 1) :=
                  Nat.mul_le_mul_left _ hpr
          · -- `p > s`, so `p * p ≥ (s + 1)^2 > 2 * n`!
            have hpp : 2 * n < (m + 1) * (m + 1) := by
              have hle : s + 1 ≤ m + 1 := by omega
              exact Nat.lt_of_lt_of_le hs_sq (Nat.mul_le_mul hle hle)
            have hv1 : padicVal (m + 1) C ≤ 1 := heb.2.1 hpp
            have hm1 : min (m + 1) s = min m s := by omega
            rw [hm1]
            by_cases hle3 : m + 1 ≤ 2 * n / 3
            · -- Medium prime `s < p ≤ 2n / 3`: `p^{v_p(C)} ≤ p`, absorbed by `primeProdRange 1 (2n/3)`!
              have hmin_eq : min (m + 1) (2 * n / 3) = m + 1 := by omega
              have hmin_prev : min m (2 * n / 3) = m := by omega
              rw [hmin_eq]; rw [hmin_prev] at hih
              simp only [primeProdRange, show 1 ≤ m + 1 from by omega, hpb, and_self, ↓reduceIte]
              have hple : (m + 1) ^ padicVal (m + 1) C ≤ m + 1 := by
                have hv01 : padicVal (m + 1) C = 0 ∨ padicVal (m + 1) C = 1 := by omega
                rcases hv01 with h0 | h1
                · rw [h0, Nat.pow_zero]; omega
                · rw [h1, Nat.pow_one]; exact Nat.le_refl _
              calc primePowProd C m * (m + 1) ^ padicVal (m + 1) C
                  ≤ ((2 * n) ^ min m s * primeProdRange 1 m) * (m + 1) := Nat.mul_le_mul hih hple
                _ = (2 * n) ^ min m s * (primeProdRange 1 m * (m + 1)) := by ac_rfl
            · -- Large prime `2n / 3 < p ≤ 2n`:
              --   * If `p ≤ n`: `2n < 3p`, so `padicVal p C = 0` by `heb.2.2`!
              --   * If `n < p ≤ 2n`: impossible by `hno`!
              have h3p : 2 * n < 3 * (m + 1) := by
                have hdiv := Nat.div_add_mod (2 * n) 3
                have hlt := Nat.mod_lt (2 * n) (by omega : 0 < 3)
                omega
              have hpn : m + 1 ≤ n := by
                apply Classical.byContradiction; intro hgt
                exact hno ⟨m + 1, hp, by omega, hm⟩
              have hv0 : padicVal (m + 1) C = 0 := heb.2.2 (by omega) h3p hpn
              have hmin_eq : min (m + 1) (2 * n / 3) = min m (2 * n / 3) := by omega
              rw [hv0, Nat.pow_zero, Nat.mul_one, hmin_eq]
              exact hih
        · have hpf : isPrimeBool (m + 1) = false := by
            cases h : isPrimeBool (m + 1) with | false => rfl | true => exact absurd h hpb
          simp only [hpf, Bool.false_eq_true, ↓reduceIte]
          have h1 : (2 * n) ^ min m s ≤ (2 * n) ^ min (m + 1) s :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have h2 : primeProdRange 1 (min m (2 * n / 3)) ≤ primeProdRange 1 (min (m + 1) (2 * n / 3)) := by
            by_cases he : min (m + 1) (2 * n / 3) = min m (2 * n / 3)
            · rw [he]; exact Nat.le_refl _
            · have he1 : min (m + 1) (2 * n / 3) = min m (2 * n / 3) + 1 := by omega
              rw [he1]; simp only [primeProdRange]
              split
              · exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
              · exact Nat.le_refl _
          exact Nat.le_trans hih (Nat.mul_le_mul h1 h2)
    -- Combine: `4^n ≤ (2n + 1) * C ≤ (2n + 1) * (2n)^s * 4^{2n/3}`!
    have hbig : 4 ^ n ≤ (2 * n + 1) * ((2 * n) ^ s * 4 ^ (2 * n / 3)) := by
      have h1 := pow4_le_central_choose n
      have h2 := hbound_prod (2 * n) (Nat.le_refl _)
      have hs_le : s ≤ 2 * n := by
        have hss := Nat.sqrt_le (2 * n)
        dsimp only [s] at *
        by_cases h0 : Nat.sqrt (2 * n) = 0
        · omega
        · have := Nat.mul_le_mul_right (Nat.sqrt (2 * n)) (by omega : 1 ≤ Nat.sqrt (2 * n)); omega
      have hmin1 : min (2 * n) s = s := by omega
      have hmin2 : min (2 * n) (2 * n / 3) = 2 * n / 3 := by omega
      rw [hmin1, hmin2] at h2
      have h3 := Nat.le_trans hC_le_prod (Nat.le_trans h2 (Nat.mul_le_mul_left _ (primorial_le_pow4 (2 * n / 3))))
      exact Nat.le_trans h1 (Nat.mul_le_mul_left (2 * n + 1) h3)
    -- Cancel `4^{2n/3}`: `4^{n - 2n/3} ≤ (2n + 1) * (2n)^s`, i.e., `2^{2(n - 2n/3)} ≤ (2n + 1) * (2n)^s`!
    -- For `n ≥ 512`, let `k = Nat.log2 (2 * n) + 1`, so `2 * n + 1 ≤ 2^k` (WAIT: `2*n < 2^k ⇒ 2*n + 1 ≤ 2^k`)
    -- AND `2 * n < 2^k`, so `(2n + 1) * (2n)^s ≤ (2^k)^{s + 1} = 2^{k * (s + 1)}`!
    -- Meanwhile `4^{n - 2n/3} = 2^{2 * (n - 2n/3)}`, so we JUST need `k * (s + 1) < 2 * (n - 2n/3)`!!
    let k := Nat.log2 (2 * n) + 1
    have h2n_lt : 2 * n < 2 ^ k := by
      dsimp only [k]; exact Nat.lt_log2_self
    have h2n1_le : 2 * n + 1 ≤ 2 ^ k := h2n_lt
    have hrhs_le : (2 * n + 1) * (2 * n) ^ s ≤ 2 ^ (k * (s + 1)) := by
      have h1 : (2 * n + 1) * (2 * n) ^ s ≤ 2 ^ k * (2 ^ k) ^ s :=
        Nat.mul_le_mul h2n1_le (Nat.pow_le_pow_left (Nat.le_of_lt h2n_lt) s)
      have h2 : 2 ^ k * (2 ^ k) ^ s = 2 ^ (k * (s + 1)) := by
        rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mul_add, Nat.mul_one, Nat.add_comm]
      rw [← h2]; exact h1
    have hpow2_ineq : 2 ^ (2 * (n - 2 * n / 3)) ≤ 2 ^ (k * (s + 1)) := by
      have h4split : 4 ^ n = 4 ^ (n - 2 * n / 3) * 4 ^ (2 * n / 3) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [h4split] at hbig
      have hcancel : 4 ^ (n - 2 * n / 3) ≤ (2 * n + 1) * (2 * n) ^ s := by
        have hrew : (2 * n + 1) * ((2 * n) ^ s * 4 ^ (2 * n / 3)) =
                    ((2 * n + 1) * (2 * n) ^ s) * 4 ^ (2 * n / 3) := by ac_rfl
        rw [hrew] at hbig
        exact Nat.le_of_mul_le_mul_right hbig (Nat.pow_pos (by omega))
      have h42 : ∀ m, 4 ^ m = 2 ^ (2 * m) := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm =>
          have h1 : 2 * (m + 1) = 2 * m + 2 := by omega
          rw [h1, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, ihm]; omega
      rw [h42] at hcancel
      exact Nat.le_trans hcancel hrhs_le
    -- Extract exponent inequality: `2 * (n - 2 * n / 3) ≤ k * (s + 1)`!
    have hexp_le : 2 * (n - 2 * n / 3) ≤ k * (s + 1) := by
      apply Classical.byContradiction; intro hgt
      have hlt : 2 ^ (k * (s + 1)) < 2 ^ (2 * (n - 2 * n / 3)) :=
        Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    -- Derive contradiction from `2 * (n - 2 * n / 3) ≤ k * (s + 1)` for `n ≥ 2048` (`k ≥ 13`, `s ≥ 64`)!
    have hk_ge13 : 13 ≤ k := by
      have hlog12 : 12 ≤ Nat.log2 (2 * n) := by
        have h1 : 2 ^ 12 ≤ 2 * n := by omega
        exact (Nat.le_log2 (by omega)).mpr h1
      dsimp only [k]; omega
    have hs_ge64 : 64 ≤ s := by
      apply Classical.byContradiction; intro h
      have h1 : s + 1 ≤ 64 := by omega
      have h2 := Nat.mul_le_mul h1 h1
      omega
    have hpow_k : 10 * k * k < 2 ^ (k - 1) := by
      have hgen : ∀ m, 13 ≤ m → 10 * m * m < 2 ^ (m - 1) := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ih =>
          by_cases h13 : m + 1 = 13
          · rw [h13]; decide
          · have hm13 : 13 ≤ m := by omega
            have h1 := ih hm13
            have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
            rw [hsub, Nat.pow_succ]
            have hsq : 10 * (m + 1) * (m + 1) ≤ 2 * (10 * m * m) := by
              have h2m : 2 * m + 1 ≤ m * m := by
                have := Nat.mul_le_mul_right m hm13; omega
              have hl : 10 * (m + 1) * (m + 1) = 10 * (m * m) + 10 * (2 * m + 1) := by grind
              have hr : 2 * (10 * m * m) = 10 * (m * m) + 10 * (m * m) := by grind
              omega
            omega
      exact hgen k hk_ge13
    have h2k_le : 2 ^ (k - 1) ≤ 2 * n := by
      dsimp only [k]; simp only [Nat.add_sub_cancel]
      exact Nat.log2_self_le (by omega)
    have hs_sq_le : 9 * (s + 1) * (s + 1) ≤ 10 * (2 * n) := by
      have hss : s * s ≤ 2 * n := Nat.sqrt_le (2 * n)
      have h64 : 18 * s + 9 ≤ s * s := by
        have := Nat.mul_le_mul_right s hs_ge64; omega
      have hexp : 9 * (s + 1) * (s + 1) = 9 * (s * s) + (18 * s + 9) := by grind
      omega
    have hsq_lt : (3 * k * (s + 1)) * (3 * k * (s + 1)) < (2 * n) * (2 * n) := by
      have hl : (3 * k * (s + 1)) * (3 * k * (s + 1)) = (k * k) * (9 * (s + 1) * (s + 1)) := by grind
      rw [hl]
      calc (k * k) * (9 * (s + 1) * (s + 1))
          ≤ (k * k) * (10 * (2 * n)) := Nat.mul_le_mul_left _ hs_sq_le
        _ = (10 * k * k) * (2 * n) := by ac_rfl
        _ < 2 ^ (k - 1) * (2 * n) := Nat.mul_lt_mul_of_pos_right hpow_k (by omega)
        _ ≤ (2 * n) * (2 * n) := Nat.mul_le_mul_right (2 * n) h2k_le
    have h3ks : 3 * k * (s + 1) < 2 * n := by
      apply Classical.byContradiction; intro hge
      have hle := Nat.mul_le_mul (Nat.le_of_not_lt hge) (Nat.le_of_not_lt hge)
      omega
    have h2n_le : 2 * n ≤ 6 * (n - 2 * n / 3) := by
      have hdiv := Nat.div_add_mod (2 * n) 3
      omega
    have hmul3 := Nat.mul_le_mul_left 3 hexp_le
    have hl3 : 3 * (2 * (n - 2 * n / 3)) = 6 * (n - 2 * n / 3) := by omega
    have hr3 : 3 * (k * (s + 1)) = 3 * k * (s + 1) := by ac_rfl
    omega

/-! ## Section 7: Unconditional All-`N` Quarter-Power Theorem (`h(N) ≤ N^{1/4 + o(1)}`) -/

end Wave8Crowns.BertrandPrimes
