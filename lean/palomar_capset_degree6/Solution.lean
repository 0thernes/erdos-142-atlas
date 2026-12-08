-- SPDX-License-Identifier: Apache-2.0
import Challenge

/-!
# Palomar Zero-Import Solution (`lean/palomar_capset_degree6/Solution.lean`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Proves all 4 target propositions in `Challenge.lean` with zero Mathlib, zero `sorry`,
zero `admit`, zero `native_decide`, and axioms strictly within `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarCapSetDegree6

/-! ## Target 1 & 2: Degree-6 Cap-Set Dual PSD, Separation for All `n ≥ 4`, and `F_3^2` Base -/

private theorem pow3_ge_81 {n : Nat} (hn : 4 ≤ n) : 81 ≤ 3 ^ n := by
  have h : 3 ^ 4 ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) hn
  exact Nat.le_trans (by decide) h

theorem solve_degree6_capset_dual_and_separation : Target_Degree6_CapSet_Dual_And_Separation := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, by decide⟩
  intro n hn
  have hN81 : (81 : Int) ≤ ((3 ^ n : Nat) : Int) := Int.ofNat_le.mpr (pow3_ge_81 hn)
  unfold t1Dual t2Dual
  omega

theorem solve_f3_2_exact_cap_base : Target_F3_2_Exact_Cap_Base :=
  ⟨by decide, by decide, by decide, by decide⟩

/-! ## Target 3 & 4: Self-Contained Universal Composite/Even-`k` Cutoff Laws & Periodic Closures -/

private def Periodic (f : Nat → Bool) (p : Nat) : Prop :=
  ∀ i : Nat, f (i + p) = f i

private def CutoffFree (k D : Nat) (f : Nat → Bool) : Prop :=
  ∀ a d : Nat, 1 ≤ d → d ≤ D → ¬ (∀ j : Nat, j < k → f (a + j * d) = true)

private theorem admissible_range_of_cutoffFree {k D : Nat} {f : Nat → Bool}
    (hf : CutoffFree k D f) (n : Nat) :
    Admissible k D ((List.range n).map f) := by
  rintro ⟨a, d, hd1, hd2, hall⟩
  apply hf a d hd1 hd2
  intro j hj
  have hget := hall j hj
  have hlt : a + j * d < n := by
    by_cases h : a + j * d < n
    · exact h
    · exfalso
      have hlen : ((List.range n).map f).length = n := by simp
      have hnone : ((List.range n).map f)[a + j * d]? = none := List.getElem?_eq_none (by omega)
      rw [hnone] at hget; cases hget
  have hlen : a + j * d < ((List.range n).map f).length := by simp [hlt]
  rw [List.getElem?_eq_getElem hlen, List.getElem_map, List.getElem_range] at hget
  exact Option.some.inj hget

private theorem range_add_split (m p : Nat) :
    List.range (m + p) = List.range m ++ (List.range p).map (· + m) := by
  induction p with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, List.range_succ, ih, List.range_succ, List.map_append, List.map_cons,
      List.map_nil, List.append_assoc]
    have hEq : m + k = k + m := Nat.add_comm m k
    rw [hEq]

private theorem periodic_shift_count (f : Nat → Bool) (p : Nat) (hper : Periodic f p) :
    ∀ m : Nat, ((List.range p).map (fun i => f (i + m))).count true =
      ((List.range p).map f).count true := by
  intro m
  induction m with
  | zero => simp
  | succ m' ih =>
    have h0 : ∀ q : Nat, ((List.range q).map (fun i => f (i + (m' + 1)))).count true =
        ((List.range q).map (fun i => f ((i + 1) + m'))).count true := by
      intro q; congr 1; apply List.map_congr_left; intro i _; congr 1; omega
    rw [h0 p, ← ih]
    cases p with
    | zero => rfl
    | succ p' =>
      have hL : List.range (p' + 1) = 0 :: (List.range p').map (· + 1) := List.range_succ_eq_map
      have hR : List.range (p' + 1) = List.range p' ++ [p'] := List.range_succ
      have h1 : (List.range (p' + 1)).map (fun i => f ((i + 1) + m')) =
          ((List.range p').map (fun i => f ((i + 1) + m'))) ++ [f ((p' + 1) + m')] := by
        rw [hR, List.map_append, List.map_cons, List.map_nil]
      have h2 : (List.range (p' + 1)).map (fun i => f (i + m')) =
          f m' :: ((List.range p').map (fun i => f ((i + 1) + m'))) := by
        conv => lhs; rw [hL]
        simp only [List.map_cons, List.map_map, Function.comp_def, Nat.zero_add]
      have hp_eq : f ((p' + 1) + m') = f m' := by
        have hcomm : (p' + 1) + m' = m' + (p' + 1) := Nat.add_comm _ _
        rw [hcomm, hper m']
      rw [h1, h2, List.count_append, List.count_cons, List.count_cons, List.count_nil, hp_eq]
      omega

private theorem count_periodic_lower (f : Nat → Bool) (p c : Nat) (hp : 0 < p)
    (hper : Periodic f p) (hcnt : ((List.range p).map f).count true = c) :
    ∀ n : Nat, c * n ≤ p * ((List.range n).map f).count true + p * c := by
  intro n
  have hdiv : ∀ q r : Nat, r < p →
      q * c ≤ ((List.range (q * p + r)).map f).count true := by
    intro q r hr
    induction q with
    | zero => simp
    | succ q' ih =>
      have hEq : (q' + 1) * p + r = (q' * p + r) + p := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [hEq, range_add_split, List.map_append, List.map_map, List.count_append]
      have hsh := periodic_shift_count f p hper (q' * p + r)
      have hblk : ((List.range p).map (f ∘ (· + (q' * p + r)))).count true = c := by
        simpa [Function.comp_def, hcnt] using hsh
      rw [hblk, Nat.add_mul, Nat.one_mul]
      omega
  have h1 := hdiv (n / p) (n % p) (Nat.mod_lt n hp)
  have hnd : n / p * p + n % p = n := by
    have := Nat.div_add_mod n p; rw [Nat.mul_comm] at this; exact this
  rw [hnd] at h1
  have hmul := Nat.mul_le_mul_left p h1
  have hrem : n % p < p := Nat.mod_lt n hp
  have hstep : c * n = c * (n / p * p) + c * (n % p) := by rw [← Nat.mul_add, hnd]
  have hstep2 : c * (n / p * p) = p * (n / p * c) := by
    rw [Nat.mul_comm c (n / p * p), Nat.mul_assoc, Nat.mul_comm p c, ← Nat.mul_assoc, Nat.mul_comm (n / p * c) p]
  have hstep3 : c * (n % p) ≤ p * c := by
    rw [Nat.mul_comm p c]; exact Nat.mul_le_mul_left c (Nat.le_of_lt hrem)
  omega

private def primeModWord (M i : Nat) : Bool := decide (i % M ≠ M - 1)

private theorem primeModWord_periodic (M : Nat) : Periodic (primeModWord M) M := by
  intro i; unfold primeModWord; rw [Nat.add_mod_right]

private theorem primeModWord_block_count {M : Nat} (hM : 1 ≤ M) :
    ((List.range M).map (primeModWord M)).count true = M - 1 := by
  have haux : ∀ m : Nat, m ≤ M - 1 → ((List.range m).map (primeModWord M)).count true = m := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m' ih =>
      intro hm
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.count_append, ih (by omega)]
      have hval : primeModWord M m' = true := by
        unfold primeModWord; rw [Nat.mod_eq_of_lt (by omega)]; exact decide_eq_true (by omega)
      simp [hval]
  have hrange : List.range M = List.range (M - 1) ++ [M - 1] := by
    have hEq : M = (M - 1) + 1 := by omega
    conv => lhs; rw [hEq]
    exact List.range_succ
  rw [hrange, List.map_append, List.map_cons, List.map_nil, List.count_append, haux (M - 1) (Nat.le_refl _)]
  have hlast : primeModWord M (M - 1) = false := by
    unfold primeModWord; rw [Nat.mod_eq_of_lt (by omega)]; exact decide_eq_false (fun h => h rfl)
  simp [hlast]

private theorem exists_mod_hit_of_coprime {M d a t : Nat} (hM : 0 < M) (ht : t < M)
    (hcop : Nat.gcd d M = 1) :
    ∃ j : Nat, j < M ∧ (a + j * d) % M = t := by
  have hinj_le : ∀ j1 j2 : Nat, j1 < M → j2 < M → j1 ≤ j2 → (a + j1 * d) % M = (a + j2 * d) % M → j1 = j2 := by
    intro j1 j2 hj1 hj2 hle heq
    have hdvd : M ∣ (j2 - j1) * d := by
      have hdiff : (a + j2 * d) - (a + j1 * d) = (j2 - j1) * d := by rw [Nat.sub_mul]; omega
      have hle2 : a + j1 * d ≤ a + j2 * d := Nat.add_le_add_left (Nat.mul_le_mul_right d hle) a
      have hmod : ((a + j2 * d) - (a + j1 * d)) % M = 0 := by
        have h1 := Nat.div_add_mod (a + j1 * d) M
        have h2 := Nat.div_add_mod (a + j2 * d) M
        have hq : (a + j1 * d) / M ≤ (a + j2 * d) / M := Nat.div_le_div_right hle2
        have hsub : (a + j2 * d) - (a + j1 * d) = M * ((a + j2 * d) / M - (a + j1 * d) / M) := by
          rw [Nat.mul_sub]; omega
        rw [hsub, Nat.mul_mod_right]
      rw [hdiff] at hmod
      exact Nat.dvd_of_mod_eq_zero hmod
    have hdvd' : M ∣ j2 - j1 := by
      have hcg : Nat.Coprime M d := by
        unfold Nat.Coprime; rw [Nat.gcd_comm]; exact hcop
      exact hcg.dvd_of_dvd_mul_right hdvd
    rcases hdvd' with ⟨q, hq⟩
    cases q with
    | zero => omega
    | succ q' =>
      have : M ≤ M * (q' + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos q')
      omega
  have hinj : ∀ j1 j2 : Nat, j1 < M → j2 < M → (a + j1 * d) % M = (a + j2 * d) % M → j1 = j2 := by
    intro j1 j2 hj1 hj2 heq
    rcases Nat.le_total j1 j2 with hle | hle
    · exact hinj_le j1 j2 hj1 hj2 hle heq
    · exact (hinj_le j2 j1 hj2 hj1 hle heq.symm).symm
  -- Pigeonhole on M distinct residues in [0, M): the image of range M hits every t < M!
  let img := (List.range M).map (fun j => (a + j * d) % M)
  have hnd : img.Nodup := by
    have hmap_nd : ∀ (L : List Nat), L.Nodup →
        (∀ x ∈ L, ∀ y ∈ L, (a + x * d) % M = (a + y * d) % M → x = y) →
        (L.map (fun j => (a + j * d) % M)).Nodup := by
      intro L; induction L with
      | nil => intro _ _; exact List.nodup_nil
      | cons x xs ihL =>
        intro hndL hinjL
        rcases List.nodup_cons.mp hndL with ⟨hx_not, hxs_nd⟩
        refine List.nodup_cons.mpr ⟨?_, ihL hxs_nd (fun u hu v hv heq =>
          hinjL u (List.mem_cons_of_mem x hu) v (List.mem_cons_of_mem x hv) heq)⟩
        intro hmem
        rcases List.mem_map.mp hmem with ⟨y, hy, heq⟩
        have hxy := hinjL y (List.mem_cons_of_mem x hy) x (by simp) heq
        subst hxy; exact hx_not hy
    exact hmap_nd (List.range M) List.nodup_range (fun x hx y hy heq =>
      hinj x y (List.mem_range.mp hx) (List.mem_range.mp hy) heq)
  have hsub : ∀ x ∈ img, x ∈ List.range M := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
    exact List.mem_range.mpr (Nat.mod_lt _ hM)
  have hmem_t : t ∈ img := by
    apply Classical.byContradiction
    intro hnot
    have hsub2 : ∀ x ∈ img, x ∈ (List.range M).erase t := by
      intro x hx
      have hne : x ≠ t := fun h => hnot (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x hx)
    have hle : img.length ≤ ((List.range M).erase t).length := by
      have haux : ∀ (A B : List Nat), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
        intro A; induction A with
        | nil => intro _ _ _; exact Nat.zero_le _
        | cons u us iha =>
          intro B hndu hinc
          have huB : u ∈ B := hinc u (by simp)
          have hus_nd : us.Nodup := (List.nodup_cons.mp hndu).2
          have hu_not : u ∉ us := (List.nodup_cons.mp hndu).1
          have hus_sub : ∀ x ∈ us, x ∈ B.erase u := fun x hx =>
            (List.mem_erase_of_ne (fun h => by subst h; exact hu_not hx)).mpr (hinc x (List.mem_cons_of_mem u hx))
          have hrec := iha (B.erase u) hus_nd hus_sub
          have her : (B.erase u).length + 1 = B.length := by
            have := List.length_erase_of_mem huB; have hpos : 0 < B.length := List.length_pos_of_mem huB; omega
          simp only [List.length_cons]; omega
      exact haux img ((List.range M).erase t) hnd hsub2
    have hlt_len : ((List.range M).erase t).length < M := by
      have hmemR : t ∈ List.range M := List.mem_range.mpr ht
      have := List.length_erase_of_mem hmemR
      simp at this; omega
    have himg_len : img.length = M := by simp [img]
    omega
  rcases List.mem_map.mp hmem_t with ⟨j, hj, heq⟩
  exact ⟨j, List.mem_range.mp hj, heq⟩

private theorem primeModWord_lower_bound {k M D : Nat} (hM : 2 ≤ M) (hMk : M ≤ k)
    (hcop : AllStepsCoprime M D) (n : Nat) :
    ∃ w : List Bool, w.length = n ∧ Admissible k D w ∧
      (M - 1) * n ≤ M * w.count true + M * (M - 1) := by
  have hcf : CutoffFree k D (primeModWord M) := by
    intro a d hd1 hd2 hall
    obtain ⟨j, hj_lt, hj_hit⟩ := exists_mod_hit_of_coprime (a := a) (by omega)
      (show M - 1 < M by omega) (hcop d hd1 hd2)
    have htrue := hall j (by omega)
    unfold primeModWord at htrue
    exact (of_decide_eq_true htrue) hj_hit
  refine ⟨(List.range n).map (primeModWord M), by simp,
          admissible_range_of_cutoffFree hcf n,
          count_periodic_lower (primeModWord M) M (M - 1) (by omega)
            (primeModWord_periodic M) (primeModWord_block_count (by omega)) n⟩

private theorem step1_block_upper {k D : Nat} (hk : 2 ≤ k) (hD : 1 ≤ D) (w : List Bool)
    (hadm : Admissible k D w) :
    k * w.count true ≤ (k - 1) * w.length + (k - 1) := by
  suffices h : ∀ n : Nat, ∀ u : List Bool, u.length = n → Admissible k D u →
      k * u.count true ≤ (k - 1) * u.length + (k - 1) from h w.length w rfl hadm
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u hlen hu
    by_cases hlt : n < k
    · have hle : u.count true ≤ u.length := List.count_le_length
      have h1 : k * u.count true = (k - 1) * u.count true + u.count true := by
        have : k = (k - 1) + 1 := by omega
        conv => lhs; rw [this, Nat.add_mul, Nat.one_mul]
      have h2 : (k - 1) * u.count true ≤ (k - 1) * u.length := Nat.mul_le_mul_left (k - 1) hle
      omega
    · -- First k entries of u cannot all be true, so there is some false at index i < k!
      have hex_false : ∃ i : Nat, i < k ∧ u[i]? = some false := by
        apply Classical.byContradiction
        intro hnone
        apply hu
        refine ⟨0, 1, by decide, hD, fun j hj => ?_⟩
        have hjl : 0 + j * 1 < u.length := by omega
        rw [List.getElem?_eq_getElem hjl]
        cases hb : u[0 + j * 1]'hjl with
        | true => rfl
        | false =>
          exfalso; apply hnone
          exact ⟨j, hj, by rw [List.getElem?_eq_getElem (by omega : j < u.length)]; simpa using hb⟩
      rcases hex_false with ⟨i, hi_lt, hi_false⟩
      let pref := u.take (i + 1)
      let suf := u.drop (i + 1)
      have hu_eq : u = pref ++ suf := (List.take_append_drop (i + 1) u).symm
      have hpref_len : pref.length = i + 1 := by
        simp only [pref, List.length_take]; omega
      have hsuf_len : suf.length = n - (i + 1) := by
        simp only [suf, List.length_drop, hlen]
      have hpref_false : 1 ≤ pref.count false := by
        have hmem : false ∈ pref := by
          have hi_p : i < pref.length := by omega
          have hget : pref[i]? = some false := by
            simp only [pref, List.getElem?_take_of_lt (show i < i + 1 by omega), hi_false]
          have hget' : pref[i]'hi_p = false := Option.some.inj (by rw [← List.getElem?_eq_getElem hi_p, hget])
          rw [← hget']; exact List.getElem_mem hi_p
        exact List.count_pos_iff.mpr hmem
      have hcnt_p : pref.count true + pref.count false = pref.length := by
        clear hpref_false hu_eq hpref_len hsuf_len
        induction pref with
        | nil => rfl
        | cons b bs ihp => cases b <;> simp [List.length_cons] <;> omega
      have hpref_tr : pref.count true ≤ i := by omega
      have hsuf_adm : Admissible k D suf := by
        rintro ⟨a, d, hd1, hd2, hall⟩
        apply hu
        refine ⟨a + (i + 1), d, hd1, hd2, fun j hj => ?_⟩
        have hget := hall j hj
        have hEq : a + (i + 1) + j * d = (i + 1) + (a + j * d) := by omega
        rw [hEq, ← List.getElem?_drop]; exact hget
      have hih := ih suf.length (by omega) suf rfl hsuf_adm
      have hcnt_u : u.count true = pref.count true + suf.count true := by
        conv => lhs; rw [hu_eq, List.count_append]
      have hlen_u : u.length = (i + 1) + suf.length := by omega
      have hmul_p : k * pref.count true ≤ (k - 1) * (i + 1) := by
        have h1 : k * pref.count true ≤ k * i := Nat.mul_le_mul_left k hpref_tr
        have h2 : k * i = (k - 1) * i + i := by
          have : k = (k - 1) + 1 := by omega
          conv => lhs; rw [this, Nat.add_mul, Nat.one_mul]
        have h3 : (k - 1) * (i + 1) = (k - 1) * i + (k - 1) := by rw [Nat.mul_add, Nat.mul_one]
        omega
      rw [hcnt_u, hlen_u, Nat.mul_add, Nat.mul_add]
      omega

private def zeroPosAux : Nat → List Bool → List Nat
  | _, [] => []
  | i, false :: rest => i :: zeroPosAux (i + 1) rest
  | i, true :: rest => zeroPosAux (i + 1) rest

private def StrictlyInc : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a < b ∧ StrictlyInc (b :: rest)

private def lastD : Nat → List Nat → Nat
  | a, [] => a
  | _, b :: rest => lastD b rest

private theorem zeroPosAux_length (i : Nat) (w : List Bool) : (zeroPosAux i w).length = w.count false := by
  induction w generalizing i with
  | nil => rfl
  | cons b rest ih => cases b <;> simp [zeroPosAux, ih]

private theorem count_true_add_false (w : List Bool) : w.count true + w.count false = w.length := by
  induction w with
  | nil => rfl
  | cons b rest ih => cases b <;> simp [List.length_cons] <;> omega

private theorem zeroPosAux_bounds (i : Nat) (w : List Bool) :
    ∀ x ∈ zeroPosAux i w, i ≤ x ∧ x < i + w.length := by
  induction w generalizing i with
  | nil => intro x hx; cases hx
  | cons b rest ih =>
    intro x hx; cases b with
    | false =>
      simp only [zeroPosAux, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · simp
      · have h := ih (i + 1) x hx'; simp only [List.length_cons]; omega
    | true =>
      have h := ih (i + 1) x hx; simp only [List.length_cons]; omega

private theorem zeroPosAux_strict (i : Nat) (w : List Bool) : StrictlyInc (zeroPosAux i w) := by
  induction w generalizing i with
  | nil => trivial
  | cons b rest ih =>
    cases b with
    | true => exact ih (i + 1)
    | false =>
      simp only [zeroPosAux]
      cases hz : zeroPosAux (i + 1) rest with
      | nil => trivial
      | cons y ys =>
        have hrec := ih (i + 1); rw [hz] at hrec
        have hlt : i + 1 ≤ y := (zeroPosAux_bounds (i + 1) rest y (by rw [hz]; simp)).1
        exact ⟨by omega, hrec⟩

private theorem mem_zeroPosAux_iff (i : Nat) (w : List Bool) (x : Nat) :
    x ∈ zeroPosAux i w ↔ i ≤ x ∧ w[x - i]? = some false := by
  induction w generalizing i with
  | nil => simp only [zeroPosAux, List.not_mem_nil, false_iff, not_and]; intro _; simp
  | cons b rest ih =>
    cases b with
    | false =>
      simp only [zeroPosAux, List.mem_cons, ih]
      by_cases hxi : x = i
      · subst hxi; simp
      · constructor
        · rintro (rfl | ⟨hle, hget⟩)
          · exact absurd rfl hxi
          · refine ⟨by omega, ?_⟩
            have heq : x - i = (x - (i + 1)) + 1 := by omega
            rw [heq]; exact hget
        · rintro ⟨hle, hget⟩
          right
          refine ⟨by omega, ?_⟩
          have heq : x - i = (x - (i + 1)) + 1 := by omega
          rw [heq] at hget; exact hget
    | true =>
      simp only [zeroPosAux, ih]
      by_cases hxi : x = i
      · subst hxi; constructor <;> intro h <;> simp at h <;> omega
      · constructor
        · rintro ⟨hle, hget⟩
          refine ⟨by omega, ?_⟩
          have heq : x - i = (x - (i + 1)) + 1 := by omega
          rw [heq]; exact hget
        · rintro ⟨hle, hget⟩
          refine ⟨by omega, ?_⟩
          have heq : x - i = (x - (i + 1)) + 1 := by omega
          rw [heq] at hget; exact hget

private theorem strict_head_lt_mem {a : Nat} {L : List Nat} (hst : StrictlyInc (a :: L)) :
    ∀ x ∈ L, a < x := by
  induction L generalizing a with
  | nil => intro _ hx; cases hx
  | cons b bs ih =>
    intro x hx; rcases List.mem_cons.mp hx with rfl | hxb
    · exact hst.1
    · exact Nat.lt_trans hst.1 (ih hst.2 x hxb)

private theorem strict_tail {a : Nat} {L : List Nat} (hst : StrictlyInc (a :: L)) : StrictlyInc L := by
  cases L with | nil => trivial | cons _ _ => exact hst.2

private theorem lastD_le_of_strict {a : Nat} {L : List Nat} (hst : StrictlyInc (a :: L)) : a ≤ lastD a L := by
  induction L generalizing a with
  | nil => exact Nat.le_refl a
  | cons b bs ih => exact Nat.le_trans (Nat.le_of_lt hst.1) (ih hst.2)

private theorem lastD_mem (a : Nat) (L : List Nat) : lastD a L ∈ a :: L := by
  induction L generalizing a with
  | nil => simp [lastD]
  | cons b bs ih => exact List.mem_cons_of_mem a (ih b)

private theorem lastD_append (a : Nat) (P R : List Nat) : lastD a (P ++ R) = lastD (lastD a P) R := by
  induction P generalizing a with | nil => rfl | cons b bs ih => exact ih b

private theorem mem_le_lastD {a : Nat} {A : List Nat} (hA : StrictlyInc (a :: A)) :
    ∀ y ∈ a :: A, y ≤ lastD a A := by
  induction A generalizing a with
  | nil => intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; subst hy; exact Nat.le_refl _
  | cons b bs ih =>
    intro y hy; rcases List.mem_cons.mp hy with rfl | hy'
    · exact lastD_le_of_strict hA
    · exact ih hA.2 y hy'

private theorem no_false_interval_le {k D : Nat} (hk : 1 ≤ k) (hD : 1 ≤ D) {w : List Bool}
    (hadm : Admissible k D w) {lo hi : Nat} (hhi : hi ≤ w.length)
    (hfree : ∀ x, lo < x → x < hi → w[x]? ≠ some false) : hi - lo ≤ k := by
  by_cases hgt : k < hi - lo
  · exfalso
    apply hadm
    refine ⟨lo + 1, 1, by decide, hD, fun j hj => ?_⟩
    have hlt : lo + 1 + j * 1 < w.length := by omega
    rw [List.getElem?_eq_getElem hlt]
    cases hb : w[lo + 1 + j * 1]'hlt with
    | true => rfl
    | false =>
      exfalso; apply hfree (lo + 1 + j * 1) (by omega) (by omega)
      rw [List.getElem?_eq_getElem hlt, hb]
  · omega

private theorem no_false_step2_bound {k D : Nat} (hk : 1 ≤ k) (hD : 2 ≤ D) {w : List Bool}
    (hadm : Admissible k D w) {start : Nat} (hlast : start + (k - 1) * 2 < w.length)
    (hfree : ∀ j : Nat, j < k → w[start + j * 2]? ≠ some false) : False := by
  apply hadm
  refine ⟨start, 2, by decide, hD, fun j hj => ?_⟩
  have hlt : start + j * 2 < w.length := by
    have : j * 2 ≤ (k - 1) * 2 := Nat.mul_le_mul_right 2 (by omega)
    omega
  rw [List.getElem?_eq_getElem hlt]
  cases hb : w[start + j * 2]'hlt with
  | true => rfl
  | false => exfalso; apply hfree j hj; rw [List.getElem?_eq_getElem hlt, hb]

private def splitParity (p : Nat) : List Nat → List Nat × List Nat
  | [] => ([], [])
  | x :: xs =>
    if x % 2 = p then
      let (P, R) := splitParity p xs
      (x :: P, R)
    else ([], x :: xs)

private theorem splitParity_spec (p : Nat) (L : List Nat) :
    let (P, R) := splitParity p L
    L = P ++ R ∧ (∀ x ∈ P, x % 2 = p) ∧ (∀ y ys, R = y :: ys → y % 2 ≠ p) := by
  induction L with
  | nil => exact ⟨rfl, (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
  | cons x xs ih =>
    unfold splitParity
    by_cases hx : x % 2 = p
    · simp only [hx, ite_true]
      rcases hsp : splitParity p xs with ⟨P, R⟩
      rw [hsp] at ih
      refine ⟨by rw [ih.1]; rfl, ?_, ih.2.2⟩
      intro z hz; rcases List.mem_cons.mp hz with rfl | hz'
      · exact hx
      · exact ih.2.1 z hz'
    · simp only [hx, ite_false]
      refine ⟨rfl, (fun _ h => by cases h), ?_⟩
      intro y ys heq; cases heq; exact hx

private def CoversZerosIn (w : List Bool) (lo hi : Nat) (L : List Nat) : Prop :=
  ∀ x : Nat, lo < x → x < hi → w[x]? = some false → x ∈ L

private theorem telescoping_even_blocks {m D : Nat} (hm : 2 ≤ m) (hD : 2 ≤ D) {w : List Bool}
    (hadm : Admissible (2 * m) D w) :
    ∀ (len : Nat) (u v : Nat) (L : List Nat),
      L.length = len → u < v → u % 2 ≠ v % 2 → StrictlyInc (v :: L) →
      (∀ x ∈ v :: L, x < w.length) → CoversZerosIn w u (lastD v L) (v :: L) →
      2 * (lastD v L - u) - (v - u) ≤ 2 * (2 * m - 1) * (L.length + 1) := by
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
    intro u v L hlen huv hpar hst hlt hcov
    have hvu_le : v - u ≤ 2 * m - 1 := by
      have h1 : v - u ≤ 2 * m := no_false_interval_le (by omega) (by omega) hadm
        (Nat.le_of_lt (hlt v (by simp))) (fun x hux hxv hfalse => by
          have hxlt : x < lastD v L := Nat.lt_of_lt_of_le hxv (lastD_le_of_strict hst)
          rcases List.mem_cons.mp (hcov x hux hxlt hfalse) with rfl | hxL
          · omega
          · have := strict_head_lt_mem hst x hxL; omega)
      omega
    rcases hsp : splitParity (v % 2) L with ⟨P, R⟩
    have hspec := splitParity_spec (v % 2) L; rw [hsp] at hspec
    rcases hspec with ⟨hL_eq, hP_par, hR_par⟩
    let vLast := lastD v P
    have hst_vP : StrictlyInc (v :: P) := by
      rw [hL_eq] at hst
      have haux : ∀ (A B : List Nat), StrictlyInc (A ++ B) → StrictlyInc A := by
        intro A; induction A with
        | nil => intro _ _; trivial
        | cons a as iha => intro B hAB; cases as with | nil => trivial | cons _ _ => exact ⟨hAB.1, iha B hAB.2⟩
      exact haux (v :: P) R hst
    have hv_le_vLast : v ≤ vLast := lastD_le_of_strict hst_vP
    have hvLast_lt : vLast < w.length := hlt vLast (by
      rw [hL_eq]; exact List.mem_cons.mpr (by
        rcases List.mem_cons.mp (lastD_mem v P) with hEq | hP
        · exact Or.inl hEq
        · exact Or.inr (List.mem_append_left R hP)))
    have hvP_par : ∀ x ∈ v :: P, x % 2 = v % 2 := by
      intro x hx; rcases List.mem_cons.mp hx with rfl | hxP
      · rfl
      · exact hP_par x hxP
    have hvL_par : vLast % 2 = v % 2 := hvP_par vLast (lastD_mem v P)
    cases R with
    | nil =>
      have hL_P : L = P := by rw [hL_eq, List.append_nil]
      have hlast_eq : lastD v L = vLast := by rw [hL_P]
      rw [hlast_eq, hL_P]
      have hvLast_u : vLast - u ≤ 4 * m - 1 := by
        by_cases hgt : 4 * m ≤ vLast - u
        · exfalso
          apply no_false_step2_bound (k := 2 * m) (by omega) hD hadm (start := u + 2) (by omega)
          intro j hj hfalse
          have hmem := hcov (u + 2 + j * 2) (by omega) (by rw [hlast_eq]; omega) hfalse
          rw [hL_P] at hmem; have := hvP_par _ hmem; omega
        · omega
      cases P with
      | nil => change 2 * (v - u) - (v - u) ≤ 2 * (2 * m - 1) * (0 + 1); omega
      | cons p1 P' =>
        cases P' with
        | nil =>
          have hp1_v : p1 - v ≤ 2 * m := no_false_interval_le (by omega) (by omega) hadm
            (Nat.le_of_lt (hlt p1 (by rw [hL_P]; simp))) (fun x hvx hxp hfalse => by
              have hmem := hcov x (by omega) (by rw [hlast_eq]; exact hxp) hfalse
              rw [hL_P] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with rfl | rfl <;> omega)
          change 2 * (p1 - u) - (v - u) ≤ 2 * (2 * m - 1) * (1 + 1); omega
        | cons p2 P'' =>
          have hmul : 2 * (2 * m - 1) * 3 ≤ 2 * (2 * m - 1) * ((p1 :: p2 :: P'').length + 1) :=
            Nat.mul_le_mul_left (2 * (2 * m - 1)) (by simp)
          omega
    | cons w0 L' =>
      have hw0_par : w0 % 2 = u % 2 := by have hne := hR_par w0 L' rfl; omega
      have hst_R : StrictlyInc (vLast :: w0 :: L') := by
        have haux : ∀ (a : Nat) (A B : List Nat), StrictlyInc (a :: (A ++ B)) → StrictlyInc (lastD a A :: B) := by
          intro a A; induction A generalizing a with
          | nil => intro B h; exact h
          | cons b bs iha => intro B h; exact iha b B h.2
        rw [hL_eq] at hst; exact haux v P (w0 :: L') hst
      have hvLast_lt_w0 : vLast < w0 := hst_R.1
      have hw0_lt : w0 < w.length := hlt w0 (by rw [hL_eq]; simp)
      have hlast_eq : lastD v L = lastD w0 L' := by rw [hL_eq, lastD_append]; rfl
      have hw0_u : w0 - u ≤ 4 * m := by
        by_cases hgt : 4 * m < w0 - u
        · exfalso
          apply no_false_step2_bound (k := 2 * m) (by omega) hD hadm (start := u + 2) (by omega)
          intro j hj hfalse
          have hx_lt_end : u + 2 + j * 2 < lastD v L := by
            have := lastD_le_of_strict (strict_tail hst_R); rw [hlast_eq]; omega
          have hmem := hcov (u + 2 + j * 2) (by omega) hx_lt_end hfalse
          rw [hL_eq] at hmem
          rcases List.mem_cons.mp hmem with heq | hPR
          · omega
          · rcases List.mem_append.mp hPR with hP | hR
            · have := hP_par _ hP; omega
            · rcases List.mem_cons.mp hR with heq | hL'
              · omega
              · have := strict_head_lt_mem (strict_tail hst_R) _ hL'; omega
        · omega
      have hw0_vLast : w0 - vLast ≤ 2 * m - 1 := by
        have h1 : w0 - vLast ≤ 2 * m := no_false_interval_le (by omega) (by omega) hadm
          (Nat.le_of_lt hw0_lt) (fun x hvx hxw hfalse => by
            have hx_lt_end : x < lastD v L := by
              have := lastD_le_of_strict (strict_tail hst_R); rw [hlast_eq]; omega
            have hmem := hcov x (by omega) hx_lt_end hfalse
            rw [hL_eq] at hmem
            rcases List.mem_cons.mp hmem with rfl | hPR
            · omega
            · rcases List.mem_append.mp hPR with hP | hR
              · have := mem_le_lastD hst_vP x (List.mem_cons_of_mem v hP); omega
              · rcases List.mem_cons.mp hR with rfl | hL'
                · omega
                · have := strict_head_lt_mem (strict_tail hst_R) x hL'; omega)
        omega
      have hblock : 2 * (vLast - v) + (v - u) + (w0 - vLast) ≤ 2 * (2 * m - 1) * (P.length + 1) := by
        cases P with
        | nil =>
          change w0 - v ≤ 2 * m - 1 at hw0_vLast
          change 2 * (v - v) + (v - u) + (w0 - v) ≤ 2 * (2 * m - 1) * (0 + 1); omega
        | cons p1 P' =>
          cases P' with
          | nil =>
            have hp1_lt_w0 : p1 < w0 := hvLast_lt_w0
            have hp1_v : p1 - v ≤ 2 * m := no_false_interval_le (by omega) (by omega) hadm
              (Nat.le_of_lt (hlt p1 (by rw [hL_eq]; simp))) (fun x hvx hxp hfalse => by
                have hx_lt_end : x < lastD v L := by
                  have := lastD_le_of_strict (strict_tail hst_R); rw [hlast_eq]; omega
                have hmem := hcov x (by omega) hx_lt_end hfalse
                rw [hL_eq] at hmem; simp only [List.mem_cons, List.mem_append] at hmem
                rcases hmem with rfl | (hP | hR)
                · omega
                · simp at hP; omega
                · rcases hR with rfl | hL'
                  · omega
                  · have := strict_head_lt_mem (strict_tail hst_R) x hL'; omega)
            change w0 - p1 ≤ 2 * m - 1 at hw0_vLast
            change 2 * (p1 - v) + (v - u) + (w0 - p1) ≤ 2 * (2 * m - 1) * (1 + 1); omega
          | cons p2 P'' =>
            have hmul : 2 * (2 * m - 1) * 3 ≤ 2 * (2 * m - 1) * ((p1 :: p2 :: P'').length + 1) :=
              Nat.mul_le_mul_left (2 * (2 * m - 1)) (by simp)
            omega
      have hL'_lt : L'.length < len := by rw [← hlen, hL_eq]; simp; omega
      have hcov' : CoversZerosIn w vLast (lastD w0 L') (w0 :: L') := by
        intro x hvx hxend hfalse
        have hmem := hcov x (by omega) (by rw [hlast_eq]; exact hxend) hfalse
        rw [hL_eq] at hmem
        rcases List.mem_cons.mp hmem with rfl | hPR
        · omega
        · rcases List.mem_append.mp hPR with hP | hR
          · have := mem_le_lastD hst_vP x (List.mem_cons_of_mem v hP); omega
          · exact hR
      have hih := ih L'.length hL'_lt vLast w0 L' rfl hvLast_lt_w0 (by omega)
        (strict_tail hst_R) (fun x hx => hlt x (by rw [hL_eq]; exact List.mem_cons_of_mem v (List.mem_append_right P hx))) hcov'
      have hlen_eq : L.length + 1 = (P.length + 1) + (L'.length + 1) := by rw [hL_eq]; simp; omega
      have hlast_ge : w0 ≤ lastD w0 L' := lastD_le_of_strict (strict_tail hst_R)
      rw [hlast_eq, hlen_eq, Nat.mul_add]; omega

private theorem even_step2_upper {m D : Nat} (hm : 2 ≤ m) (hD : 2 ≤ D) (w : List Bool)
    (hadm : Admissible (2 * m) D w) :
    (2 * m - 1) * w.count true ≤ (2 * m - 2) * w.length + 6 * m := by
  have hcnt := count_true_add_false w
  let Z := zeroPosAux 0 w
  have hZ_len : Z.length = w.count false := zeroPosAux_length 0 w
  have hZ_st : StrictlyInc Z := zeroPosAux_strict 0 w
  have hZ_lt : ∀ x ∈ Z, x < w.length := fun x hx => by have := zeroPosAux_bounds 0 w x hx; omega
  have hZ_cov : ∀ x, x < w.length → w[x]? = some false → x ∈ Z := fun x _ hf =>
    (mem_zeroPosAux_iff 0 w x).mpr ⟨Nat.zero_le x, by simpa using hf⟩
  suffices hmain : w.length ≤ (2 * m - 1) * Z.length + 6 * m by
    have hmul : (2 * m - 1) * w.count true + (2 * m - 1) * Z.length = (2 * m - 1) * w.length := by
      rw [hZ_len, ← Nat.mul_add, hcnt]
    have h1 : (2 * m - 1) * w.length = (2 * m - 2) * w.length + w.length := by
      have : 2 * m - 1 = (2 * m - 2) + 1 := by omega
      rw [this, Nat.add_mul, Nat.one_mul]
    omega
  cases hZ_eq : Z with
  | nil =>
    have hle : w.length ≤ 2 * m := by
      by_cases hgt : 2 * m ≤ w.length
      · exfalso; apply hadm
        refine ⟨0, 1, by decide, by omega, fun j hj => ?_⟩
        have hlt : 0 + j * 1 < w.length := by omega
        rw [List.getElem?_eq_getElem hlt]
        cases hb : w[0 + j * 1]'hlt with
        | true => rfl
        | false =>
          have hmem := hZ_cov (0 + j * 1) hlt (by rw [List.getElem?_eq_getElem hlt, hb])
          rw [hZ_eq] at hmem; cases hmem
      · omega
    omega
  | cons z0 Z' =>
    rw [hZ_eq] at hZ_st hZ_lt
    rcases hsp : splitParity (z0 % 2) Z' with ⟨P0, R0⟩
    have hspec := splitParity_spec (z0 % 2) Z'; rw [hsp] at hspec
    rcases hspec with ⟨hZ'_eq, hP0_par, hR0_par⟩
    cases R0 with
    | nil =>
      have hlen_le : w.length ≤ 4 * m := by
        by_cases hgt : 4 * m < w.length
        · exfalso
          let start := if z0 % 2 = 0 then 1 else 0
          apply no_false_step2_bound (k := 2 * m) (by omega) hD hadm (start := start) (by dsimp only [start]; split <;> omega)
          intro j hj hfalse
          have hlt : start + j * 2 < w.length := by dsimp only [start]; split <;> omega
          have hmem := hZ_cov (start + j * 2) hlt hfalse
          rw [hZ_eq, hZ'_eq, List.append_nil] at hmem
          rcases List.mem_cons.mp hmem with heq | hP0
          · dsimp only [start] at heq; split at heq <;> omega
          · have := hP0_par _ hP0; dsimp only [start] at this; split at this <;> omega
        · omega
      omega
    | cons v1 L1 =>
      let u0 := lastD z0 P0
      have hst_B0 : StrictlyInc (z0 :: P0) := by
        rw [hZ'_eq] at hZ_st
        have haux : ∀ (A B : List Nat), StrictlyInc (A ++ B) → StrictlyInc A := by
          intro A; induction A with
          | nil => intro _ _; trivial
          | cons a as iha => intro B hAB; cases as with | nil => trivial | cons _ _ => exact ⟨hAB.1, iha B hAB.2⟩
        exact haux (z0 :: P0) (v1 :: L1) hZ_st
      have hst_tail : StrictlyInc (u0 :: v1 :: L1) := by
        have haux : ∀ (a : Nat) (A B : List Nat), StrictlyInc (a :: (A ++ B)) → StrictlyInc (lastD a A :: B) := by
          intro a A; induction A generalizing a with
          | nil => intro B h; exact h
          | cons b bs iha => intro B h; exact iha b B h.2
        rw [hZ'_eq] at hZ_st; exact haux z0 P0 (v1 :: L1) hZ_st
      have hu0_v1 : u0 < v1 := hst_tail.1
      have hv1_par : v1 % 2 ≠ z0 % 2 := hR0_par v1 L1 rfl
      have hu0_par : u0 % 2 = z0 % 2 := by
        rcases List.mem_cons.mp (lastD_mem z0 P0) with hEq | hP0
        · exact congrArg (· % 2) hEq
        · exact hP0_par u0 hP0
      have hv1_le : v1 ≤ 4 * m := by
        by_cases hgt : 4 * m < v1
        · exfalso
          let start := v1 % 2
          apply no_false_step2_bound (k := 2 * m) (by omega) hD hadm (start := start)
            (by have := hZ_lt v1 (by rw [hZ'_eq]; simp); dsimp only [start]; omega)
          intro j hj hfalse
          have hlt_v1 : start + j * 2 < v1 := by dsimp only [start]; omega
          have hlt_w : start + j * 2 < w.length := Nat.lt_trans hlt_v1 (hZ_lt v1 (by rw [hZ'_eq]; simp))
          have hmem := hZ_cov (start + j * 2) hlt_w hfalse
          rw [hZ_eq, hZ'_eq] at hmem
          rcases List.mem_cons.mp hmem with heq | hPR
          · dsimp only [start] at heq; omega
          · rcases List.mem_append.mp hPR with hP0 | hR
            · have := hP0_par _ hP0; dsimp only [start] at this; omega
            · rcases List.mem_cons.mp hR with heq | hL1
              · omega
              · have := strict_head_lt_mem (strict_tail hst_tail) _ hL1; omega
        · omega
      let zEnd := lastD v1 L1
      have hlast_Z : zEnd = lastD z0 Z' := by rw [hZ'_eq, lastD_append]; rfl
      have hle_end : ∀ y ∈ z0 :: Z', y ≤ zEnd := by rw [hlast_Z]; exact mem_le_lastD hZ_st
      have hsuf : w.length - zEnd ≤ 2 * m := no_false_interval_le (by omega) (by omega) hadm
        (Nat.le_refl w.length) (fun x hzx hxw hfalse => by
          have hmem := hZ_cov x hxw hfalse; rw [hZ_eq] at hmem
          have := hle_end x hmem; omega)
      have hcov1 : CoversZerosIn w u0 zEnd (v1 :: L1) := by
        intro x hux hxend hfalse
        have hxlt : x < w.length := Nat.lt_trans hxend (hZ_lt zEnd (by rw [hZ'_eq]; exact List.mem_cons_of_mem z0 (List.mem_append_right P0 (lastD_mem v1 L1))))
        have hmem := hZ_cov x hxlt hfalse; rw [hZ_eq, hZ'_eq] at hmem
        rcases List.mem_cons.mp hmem with rfl | hPR
        · have := lastD_le_of_strict hst_B0; omega
        · rcases List.mem_append.mp hPR with hP0 | hR
          · have := mem_le_lastD hst_B0 x (List.mem_cons_of_mem z0 hP0); omega
          · exact hR
      have htel := telescoping_even_blocks hm hD hadm L1.length u0 v1 L1 rfl hu0_v1 (by omega)
        (strict_tail hst_tail)
        (fun x hx => hZ_lt x (by rw [hZ'_eq]; exact List.mem_cons_of_mem z0 (List.mem_append_right P0 hx)))
        hcov1
      rw [Nat.mul_assoc 2 (2 * m - 1) (L1.length + 1)] at htel
      have hL1_le : L1.length + 1 ≤ (z0 :: Z').length := by rw [hZ'_eq]; simp; omega
      have hmul_le : (2 * m - 1) * (L1.length + 1) ≤ (2 * m - 1) * (z0 :: Z').length :=
        Nat.mul_le_mul_left (2 * m - 1) hL1_le
      have hu0_le_end : u0 ≤ zEnd := Nat.le_trans (Nat.le_of_lt hu0_v1) (lastD_le_of_strict (strict_tail hst_tail))
      have hzEnd_le : zEnd ≤ w.length := Nat.le_of_lt (hZ_lt zEnd (by rw [hZ'_eq]; exact List.mem_cons_of_mem z0 (List.mem_append_right P0 (lastD_mem v1 L1))))
      omega

theorem solve_composite_even_cutoff_laws : Target_Composite_Even_Cutoff_Laws := by
  refine ⟨?_, ?_, ?_⟩
  · intro k D hk hD hcop
    exact ⟨by omega, ⟨k - 1, fun w hadm => step1_block_upper hk hD w hadm⟩,
           ⟨k * (k - 1), fun n => primeModWord_lower_bound hk (Nat.le_refl k) hcop n⟩⟩
  · intro m D hm hD w hadm
    exact even_step2_upper hm hD w hadm
  · intro m D hm hD hcop
    exact ⟨by omega, ⟨6 * m, fun w hadm => even_step2_upper hm hD w hadm⟩,
           ⟨(2 * m - 1) * (2 * m - 2), fun n => primeModWord_lower_bound (k := 2 * m) (M := 2 * m - 1) (by omega) (by omega) hcop n⟩⟩

private def periodicBlockWord (pat : List Bool) (i : Nat) : Bool :=
  pat.getD (i % pat.length) false

private theorem periodicBlockWord_periodic (pat : List Bool) : Periodic (periodicBlockWord pat) pat.length := by
  intro i; unfold periodicBlockWord; rw [Nat.add_mod_right]

private theorem periodicBlockWord_block_count (pat : List Bool) :
    ((List.range pat.length).map (periodicBlockWord pat)).count true = pat.count true := by
  have hmap : (List.range pat.length).map (periodicBlockWord pat) = pat := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range, periodicBlockWord, Nat.mod_eq_of_lt hi2,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]
  rw [hmap]

private def periodicBlockCheck (k D : Nat) (pat : List Bool) : Bool :=
  (List.range D).all fun d' =>
    let d := d' + 1
    (List.range pat.length).all fun a =>
      (List.range k).any fun j => !(periodicBlockWord pat (a + j * d))

private theorem periodicBlock_lower {k D : Nat} {pat : List Bool}
    (hL : 0 < pat.length) (hchk : periodicBlockCheck k D pat = true) (n : Nat) :
    ∃ w : List Bool, w.length = n ∧ Admissible k D w ∧
      pat.count true * n ≤ pat.length * w.count true + pat.length * pat.count true := by
  have hcf : CutoffFree k D (periodicBlockWord pat) := by
    intro a d hd1 hd2 hall
    have h1 := List.all_eq_true.mp hchk (d - 1) (List.mem_range.mpr (by omega))
    have hd_eq : (d - 1) + 1 = d := by omega
    have h2 := List.all_eq_true.mp h1 (a % pat.length) (List.mem_range.mpr (Nat.mod_lt a hL))
    rcases List.any_eq_true.mp h2 with ⟨j, hj_mem, hj_false⟩
    have htrue := hall j (List.mem_range.mp hj_mem)
    have hmod_eq : periodicBlockWord pat (a % pat.length + j * d) = periodicBlockWord pat (a + j * d) := by
      unfold periodicBlockWord; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hd_eq, hmod_eq, htrue] at hj_false
    simp at hj_false
  refine ⟨(List.range n).map (periodicBlockWord pat), by simp,
          admissible_range_of_cutoffFree hcf n,
          count_periodic_lower (periodicBlockWord pat) pat.length (pat.count true) hL
            (periodicBlockWord_periodic pat) (periodicBlockWord_block_count pat) n⟩

theorem solve_exact_periodic_closures_k7d8_k9d9 : Target_Exact_Periodic_Closures_K7D8_K9D9 := by
  constructor
  · intro n
    have hlen : witnessK7D8.length = 84 := by decide
    have hcnt : witnessK7D8.count true = 62 := by decide
    have hchk : periodicBlockCheck 7 8 witnessK7D8 = true := by decide
    obtain ⟨w, hwl, hwa, hwb⟩ := periodicBlock_lower (by omega) hchk n
    rw [hlen, hcnt] at hwb
    exact ⟨w, hwl, hwa, by omega⟩
  · intro n
    have hlen : witnessK9D9.length = 63 := by decide
    have hcnt : witnessK9D9.count true = 50 := by decide
    have hchk : periodicBlockCheck 9 9 witnessK9D9 = true := by decide
    obtain ⟨w, hwl, hwa, hwb⟩ := periodicBlock_lower (by omega) hchk n
    rw [hlen, hcnt] at hwb
    exact ⟨w, hwl, hwa, hwb⟩

end PalomarCapSetDegree6
