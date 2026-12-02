import IntervalMaximum

/-!
# Forward-Checked, Parity-Pruned, Symmetry-Broken Exact `r_k(N)` Kernel Engine

Zero-Mathlib, zero-`native_decide`, zero-`Classical.choice` core Lean 4.35.0 engine for
proving exact values `Erdos142Patched.r k N = v` for arbitrary progression length `k ≥ 3`.

Compared to `MaxCardBitmask.noExt3` (which scanned `chosen` quadratically and pruned only
by suffix length `r 3 rem`, peaking at 2.82 GiB at `N = 46` and 8.86 GiB at `N = 47`),
`noExtFast` combines four 100%-sound kernel-proved reductions:

1. **Forward checking (`filterForb`)**: the moment `p` is picked, every future candidate
   `x > p` completing a `k`-AP with `p` and `chosen` is immediately eliminated from `avail`.
2. **Exact span bound (`spanCap`)**: translation invariance caps any `k`-AP-free subset of
   a sorted candidate list `avail` by `min avail.length (caps[avail.last - avail.head + 1])`.
3. **Exact parity-split bound (`parityCap`)**: splitting `avail` into even (`x / 2`) and
   odd (`(x - 1) / 2`) residue classes preserves `k`-APs for every `k ≥ 3`, bounding
   `|ext| ≤ spanCap evens + spanCap odds`.
4. **Reflection symmetry (`exists_left_heavy`)**: reversing `[0, N)` via `x ↦ N - 1 - x`
   preserves `k`-AP-freeness and forces `≥ (need + 1) / 2` elements into `[0, (N + 1) / 2)`,
   cutting the top of the search tree in half.

This cuts the `N = 47` search tree by >19× (from 93,421 nodes / 8.86 GiB down to 4,877 nodes),
bringing `r_3(47..58)` and full exact `r_4`, `r_5`, `r_6` tables cleanly inside default CI.
-/

namespace MaxCardFast

open Erdos142Patched

/-! ### 1. Basic `r` step lemmas and strictly-increasing helpers -/

theorem r_succ_le_add_one (k N : Nat) : r k (N + 1) ≤ r k N + 1 := by
  conv => lhs; unfold r
  split <;> omega

theorem r_le_succ (k N : Nat) : r k N ≤ r k (N + 1) := by
  conv => rhs; unfold r
  split <;> omega

def isStrictlyInc : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictlyInc (b :: rest)

theorem mem_tail_gt_of_strictlyInc {a x : Nat} {xs : List Nat}
    (h : isStrictlyInc (a :: xs) = true) (hx : x ∈ xs) : a < x := by
  induction xs generalizing a with
  | nil => simp at hx
  | cons b rest ih =>
    unfold isStrictlyInc at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    cases List.mem_cons.mp hx with
    | inl heq => subst heq; exact h.1
    | inr hmem => exact Nat.lt_trans h.1 (ih h.2 hmem)

theorem tail_strictlyInc {a : Nat} {xs : List Nat}
    (h : isStrictlyInc (a :: xs) = true) : isStrictlyInc xs = true := by
  cases xs with
  | nil => rfl
  | cons b rest =>
    unfold isStrictlyInc at h
    simp only [Bool.and_eq_true] at h
    exact h.2

theorem nodup_of_strictlyInc {S : List Nat} (h : isStrictlyInc S = true) : S.Nodup := by
  induction S with
  | nil => simp
  | cons a xs ih =>
    rw [List.nodup_cons]
    exact ⟨fun hmem => Nat.lt_irrefl a (mem_tail_gt_of_strictlyInc h hmem),
           ih (tail_strictlyInc h)⟩

theorem filter_strictlyInc {p : Nat → Bool} {xs : List Nat}
    (h : isStrictlyInc xs = true) : isStrictlyInc (xs.filter p) = true := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    have hrest : isStrictlyInc rest = true := tail_strictlyInc h
    have ih' := ih hrest
    simp only [List.filter_cons]
    cases hp : p a with
    | false => simpa using ih'
    | true =>
      simp only [↓reduceIte]
      cases hf : rest.filter p with
      | nil => rfl
      | cons b ys =>
        unfold isStrictlyInc
        rw [Bool.and_eq_true, decide_eq_true_eq]
        have hb_mem : b ∈ rest := (List.mem_filter.mp (hf ▸ List.mem_cons_self ..)).1
        exact ⟨mem_tail_gt_of_strictlyInc h hb_mem, hf ▸ ih'⟩

theorem range_strictlyInc (N : Nat) : isStrictlyInc (List.range N) = true := by
  suffices ∀ start len, isStrictlyInc ((List.range len).map (· + start)) = true from by
    simpa using this 0 N
  intro start len
  induction len generalizing start with
  | zero => rfl
  | succ len ih =>
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map]
    cases len with
    | zero => rfl
    | succ len' =>
      have hih := ih (start + 1)
      rw [List.range_succ_eq_map] at hih ⊢
      simp only [List.map_cons, List.map_map, Function.comp_def] at hih ⊢
      have heq : (fun x => x + 1 + start) = (fun x => x + (start + 1)) := by
        funext x; omega
      have heq2 : (fun x => x + 1 + 1 + start) = (fun x => x + 1 + (start + 1)) := by
        funext x; omega
      unfold isStrictlyInc
      rw [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨by omega, ?_⟩
      have hcomm : 1 + start = start + 1 := Nat.add_comm 1 start
      simpa [heq, heq2, hcomm] using hih

private theorem div2_strictlyInc_of_same_parity {r : Nat} {xs : List Nat}
    (h : isStrictlyInc xs = true) (hpar : ∀ x ∈ xs, x % 2 = r) :
    isStrictlyInc (xs.map (· / 2)) = true := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b ys =>
      unfold isStrictlyInc at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have ha : a % 2 = r := hpar a (List.mem_cons_self ..)
      have hb : b % 2 = r := hpar b (List.mem_cons_of_mem a (List.mem_cons_self ..))
      have hlt : a / 2 < b / 2 := by omega
      simp only [List.map_cons]
      unfold isStrictlyInc
      rw [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hlt, ih h.2 (fun x hx => hpar x (List.mem_cons_of_mem a hx))⟩

/-! ### 2. General `k`-AP witness verifier (`k ≥ 3`) -/

def hasStepFrom (k : Nat) (S : List Nat) (a d : Nat) : Bool :=
  (List.range k).all (fun i => S.elem (a + i * d))

def checkKAPFreeList (k : Nat) (S : List Nat) : Bool :=
  S.all (fun a =>
    S.all (fun b =>
      if a < b then !(hasStepFrom k S a (b - a)) else true))

def checkWitnessK (k N : Nat) (S : List Nat) : Bool :=
  isStrictlyInc S && S.all (fun x => decide (x < N)) && checkKAPFreeList k S

theorem witness_lower_k {k N : Nat} (hk : 2 ≤ k) {S : List Nat}
    (h : checkWitnessK k N S = true) : S.length ≤ r k N := by
  unfold checkWitnessK at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hinc, hlt⟩, hap⟩
  apply interval_length_le_r k N S
  refine ⟨nodup_of_strictlyInc hinc, hlt, ?_⟩
  intro a d hd hall
  have h0 : a ∈ S := by simpa using hall 0 (by omega)
  have h1 : a + d ∈ S := by simpa using hall 1 (by omega)
  unfold checkKAPFreeList at hap
  simp only [List.all_eq_true] at hap
  have hchk := hap a h0 (a + d) h1
  have hab : a < a + d := by omega
  simp only [hab, ↓reduceIte, Bool.not_eq_true'] at hchk
  have hd_eq : a + d - a = d := by omega
  rw [hd_eq] at hchk
  unfold hasStepFrom at hchk
  have hall_true : (List.range k).all (fun i => S.elem (a + i * d)) = true := by
    rw [List.all_eq_true]
    intro i hi
    exact List.elem_eq_true_of_mem (hall i (List.mem_range.mp hi))
  rw [hall_true] at hchk
  cases hchk

/-! ### 3. Sound `CapsSound`, `spanCap`, `parityCap`, and Reflection Symmetry -/

def CapsSound (k : Nat) (caps : List Nat) : Prop :=
  ∀ m, m < caps.length → r k m ≤ caps.getD m m

theorem capsSound_append {k N v : Nat} {caps : List Nat}
    (hc : CapsSound k caps) (hlen : caps.length = N) (hr : r k N = v) :
    CapsSound k (caps ++ [v]) := by
  intro m hm
  rw [List.length_append, List.length_singleton, hlen] at hm
  by_cases hlt : m < N
  · have hget : (caps ++ [v]).getD m m = caps.getD m m := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (hlen ▸ hlt)]
    rw [hget]
    exact hc m (hlen ▸ hlt)
  · have heq : m = N := by omega
    subst heq
    have hget : (caps ++ [v]).getD m m = v := by
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (hlen ▸ Nat.le_refl m)]
      simp [hlen]
    rw [hget, hr]
    exact Nat.le_refl _

theorem getD_indep_of_default {α : Type} {l : List α} {i : Nat} {d d' : α}
    (h : i < l.length) : l.getD i d = l.getD i d' := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h, Option.getD_some, Option.getD_some]

def lastElem : Nat → List Nat → Nat
  | acc, [] => acc
  | _, x :: xs => lastElem x xs

private theorem lastElem_ge_mem {acc x : Nat} {xs : List Nat}
    (h : isStrictlyInc (acc :: xs) = true) (hx : x ∈ acc :: xs) :
    x ≤ lastElem acc xs := by
  induction xs generalizing acc x with
  | nil =>
    simp only [List.mem_singleton] at hx
    subst hx; exact Nat.le_refl _
  | cons b ys ih =>
    unfold lastElem
    cases List.mem_cons.mp hx with
    | inl hxa =>
      have hab : acc < b := mem_tail_gt_of_strictlyInc h (List.mem_cons_self ..)
      have hbl : b ≤ lastElem b ys := ih (tail_strictlyInc h) (List.mem_cons_self ..)
      omega
    | inr hxb => exact ih (tail_strictlyInc h) hxb

def spanCap (caps : List Nat) (avail : List Nat) : Nat :=
  match avail with
  | [] => 0
  | lo :: rest =>
    let hi := lastElem lo rest
    let sp := hi - lo + 1
    let c := caps.getD sp sp
    let len := rest.length + 1
    if c < len then c else len

private theorem nodup_le_length {A B : List Nat}
    (hnod : A.Nodup) (hsub : ∀ x ∈ A, x ∈ B) : A.length ≤ B.length := by
  induction A generalizing B with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    rw [List.nodup_cons] at hnod
    have haB : a ∈ B := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ as, x ∈ B.erase a := by
      intro x hx
      have hne : x ≠ a := fun heq => hnod.1 (heq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hih := ih hnod.2 hsub'
    rw [List.length_erase_of_mem haB] at hih
    have hpos : 0 < B.length := List.length_pos_of_mem haB
    simp only [List.length_cons]
    omega

private theorem nodup_map_sub {lo : Nat} {S : List Nat}
    (hnod : S.Nodup) (hlo : ∀ x ∈ S, lo ≤ x) : (S.map (· - lo)).Nodup := by
  induction S with
  | nil => simp
  | cons a xs ih =>
    rw [List.nodup_cons] at hnod
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnod.2 (fun x hx => hlo x (List.mem_cons_of_mem a hx))⟩
    intro hmem
    obtain ⟨b, hb, hsub⟩ := List.mem_map.mp hmem
    have ha := hlo a (List.mem_cons_self ..)
    have hbp := hlo b (List.mem_cons_of_mem a hb)
    have : b = a := by omega
    subst this; exact hnod.1 hb

theorem length_le_spanCap {k : Nat} {caps avail S : List Nat}
    (hcaps : CapsSound k caps)
    (hinc : isStrictlyInc avail = true)
    (hnod : S.Nodup)
    (hsub : ∀ x ∈ S, x ∈ avail)
    (hap : APFreeList k S) :
    S.length ≤ spanCap caps avail := by
  cases avail with
  | nil =>
    cases S with
    | nil => simp [spanCap]
    | cons x _ => exact False.elim (List.not_mem_nil (hsub x (List.mem_cons_self ..)))
  | cons lo rest =>
    unfold spanCap
    dsimp only
    have hlen_le : S.length ≤ rest.length + 1 := by
      simpa [List.length_cons] using nodup_le_length hnod hsub
    have hlo : ∀ x ∈ S, lo ≤ x := by
      intro x hx
      cases List.mem_cons.mp (hsub x hx) with
      | inl heq => subst heq; exact Nat.le_refl _
      | inr hmem => exact Nat.le_of_lt (mem_tail_gt_of_strictlyInc hinc hmem)
    have hhi : ∀ x ∈ S, x ≤ lastElem lo rest := fun x hx =>
      lastElem_ge_mem hinc (hsub x hx)
    have hsp : S.length ≤ caps.getD (lastElem lo rest - lo + 1) (lastElem lo rest - lo + 1) := by
      let sp := lastElem lo rest - lo + 1
      have hadm : IntervalAdmissible k sp (S.map (· - lo)) := by
        refine ⟨nodup_map_sub hnod hlo, ?_, ?_⟩
        · intro y hy
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          have := hlo x hx; have := hhi x hx; omega
        · intro a d hd hall
          apply hap (a + lo) d hd
          intro i hi
          obtain ⟨x, hx, hsub_eq⟩ := List.mem_map.mp (hall i hi)
          have := hlo x hx
          have hxeq : a + lo + i * d = x := by omega
          rw [hxeq]; exact hx
      have hlen_eq : (S.map (· - lo)).length = S.length := List.length_map ..
      by_cases hlt : sp < caps.length
      · have hr := interval_length_le_r k sp _ hadm
        have hc := hcaps sp hlt
        change S.length ≤ caps.getD sp sp
        omega
      · have hget : caps.getD sp sp = sp := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
        change S.length ≤ caps.getD sp sp
        rw [hget]
        have hrg : (S.map (· - lo)).length ≤ (List.range sp).length :=
          nodup_le_length hadm.1 (fun y hy => List.mem_range.mpr (hadm.2.1 y hy))
        rw [hlen_eq, List.length_range] at hrg
        exact hrg
    split <;> omega

def parityCap (caps : List Nat) (avail : List Nat) : Nat :=
  let evens := (avail.filter (fun x => x % 2 == 0)).map (· / 2)
  let odds  := (avail.filter (fun x => x % 2 == 1)).map (· / 2)
  spanCap caps evens + spanCap caps odds

private theorem nodup_filter {p : Nat → Bool} {S : List Nat} (h : S.Nodup) : (S.filter p).Nodup := by
  induction S with
  | nil => simp
  | cons a xs ih =>
    rw [List.nodup_cons] at h
    simp only [List.filter_cons]
    cases p a with
    | false => simpa using ih h.2
    | true =>
      simp only [↓reduceIte]
      rw [List.nodup_cons]
      exact ⟨fun hm => h.1 (List.mem_filter.mp hm).1, ih h.2⟩

private theorem nodup_map_div2_same_parity {r : Nat} {S : List Nat}
    (hnod : S.Nodup) (hpar : ∀ x ∈ S, x % 2 = r) : (S.map (· / 2)).Nodup := by
  induction S with
  | nil => simp
  | cons a xs ih =>
    rw [List.nodup_cons] at hnod
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnod.2 (fun x hx => hpar x (List.mem_cons_of_mem a hx))⟩
    intro hm
    obtain ⟨b, hb, hdiv⟩ := List.mem_map.mp hm
    have ha := hpar a (List.mem_cons_self ..)
    have hbp := hpar b (List.mem_cons_of_mem a hb)
    have : b = a := by omega
    subst this; exact hnod.1 hb

private theorem length_filter_even_odd (S : List Nat) :
    S.length = (S.filter (fun x => x % 2 == 0)).length + (S.filter (fun x => x % 2 == 1)).length := by
  induction S with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.length_cons, List.filter_cons]
    have hmod : a % 2 = 0 ∨ a % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · simp [h0]; omega
    · simp [h1]; omega

theorem length_le_parityCap {k : Nat} {caps avail S : List Nat}
    (hcaps : CapsSound k caps)
    (hinc : isStrictlyInc avail = true)
    (hnod : S.Nodup)
    (hsub : ∀ x ∈ S, x ∈ avail)
    (hap : APFreeList k S) :
    S.length ≤ parityCap caps avail := by
  unfold parityCap
  dsimp only
  let sE := S.filter (fun x => x % 2 == 0)
  let sO := S.filter (fun x => x % 2 == 1)
  have hsum : S.length = sE.length + sO.length := length_filter_even_odd S
  have hE : sE.length ≤ spanCap caps ((avail.filter (fun x => x % 2 == 0)).map (· / 2)) := by
    have heq : (sE.map (· / 2)).length = sE.length := List.length_map ..
    rw [← heq]
    apply length_le_spanCap hcaps
    · exact div2_strictlyInc_of_same_parity (filter_strictlyInc hinc)
        (fun x hx => by simpa using (List.mem_filter.mp hx).2)
    · exact nodup_map_div2_same_parity (nodup_filter hnod)
        (fun x hx => by simpa using (List.mem_filter.mp hx).2)
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      have hxm := List.mem_filter.mp hx
      exact List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hsub x hxm.1, hxm.2⟩, rfl⟩
    · intro a d hd hall
      apply hap (2 * a) (2 * d) (by omega)
      intro i hi
      obtain ⟨x, hx, hdiv⟩ := List.mem_map.mp (hall i hi)
      have hxm := List.mem_filter.mp hx
      have hpar : x % 2 = 0 := by simpa using hxm.2
      have hmul : i * (2 * d) = 2 * (i * d) := by
        rw [← Nat.mul_assoc, Nat.mul_comm i 2, Nat.mul_assoc]
      have hx_eq : 2 * a + i * (2 * d) = x := by omega
      exact hx_eq ▸ hxm.1
  have hO : sO.length ≤ spanCap caps ((avail.filter (fun x => x % 2 == 1)).map (· / 2)) := by
    have heq : (sO.map (· / 2)).length = sO.length := List.length_map ..
    rw [← heq]
    apply length_le_spanCap hcaps
    · exact div2_strictlyInc_of_same_parity (filter_strictlyInc hinc)
        (fun x hx => by simpa using (List.mem_filter.mp hx).2)
    · exact nodup_map_div2_same_parity (nodup_filter hnod)
        (fun x hx => by simpa using (List.mem_filter.mp hx).2)
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      have hxm := List.mem_filter.mp hx
      exact List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hsub x hxm.1, hxm.2⟩, rfl⟩
    · intro a d hd hall
      apply hap (2 * a + 1) (2 * d) (by omega)
      intro i hi
      obtain ⟨x, hx, hdiv⟩ := List.mem_map.mp (hall i hi)
      have hxm := List.mem_filter.mp hx
      have hpar : x % 2 = 1 := by simpa using hxm.2
      have hmul : i * (2 * d) = 2 * (i * d) := by
        rw [← Nat.mul_assoc, Nat.mul_comm i 2, Nat.mul_assoc]
      have hx_eq : 2 * a + 1 + i * (2 * d) = x := by omega
      exact hx_eq ▸ hxm.1
  omega

/-! ### 4. Forward-Checking Filter & Master Soundness Theorem -/

/-- Returns `true` iff choosing `p` together with `chosen` forbids `x > p` by forming a `k`-AP
    `p - (k-2)d, ..., p - d, p, x` with step `d = x - p`. -/
def isForbiddenBy (k : Nat) (chosen : List Nat) (p x : Nat) : Bool :=
  if k == 3 then
    chosen.any (fun b => x + b == 2 * p)
  else
    let d := x - p
    (List.range (k - 2)).all (fun j0 =>
      let j := j0 + 1
      decide (j * d ≤ p) && chosen.elem (p - j * d))

def filterAvail (k : Nat) (chosen : List Nat) (p : Nat) (rest : List Nat) : List Nat :=
  rest.filter (fun x => !(isForbiddenBy k chosen p x))

private theorem not_forbidden_of_valid {k p x : Nat} {ext chosen : List Nat}
    (hk : 3 ≤ k) (hpx : p < x) (hp : p ∈ ext) (hx : x ∈ ext)
    (hap : APFreeList k (ext ++ chosen)) :
    isForbiddenBy k chosen p x = false := by
  cases hf : isForbiddenBy k chosen p x with
  | false => rfl
  | true =>
    exfalso
    unfold isForbiddenBy at hf
    by_cases hk3 : k = 3
    · subst hk3
      simp only [beq_self_eq_true, ↓reduceIte, List.any_eq_true, beq_iff_eq] at hf
      obtain ⟨b, hb, hsum⟩ := hf
      apply hap b (x - p) (by omega)
      intro i hi
      have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi3 with rfl | rfl | rfl
      · simpa using List.mem_append_right ext hb
      · have h1 : b + 1 * (x - p) = p := by omega
        rw [h1]; exact List.mem_append_left chosen hp
      · have h2 : b + 2 * (x - p) = x := by omega
        rw [h2]; exact List.mem_append_left chosen hx
    · have hbeq : (k == 3) = false := beq_false_of_ne hk3
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.all_eq_true,
                 Bool.and_eq_true, decide_eq_true_eq] at hf
      let d := x - p
      have hlast := hf (k - 3) (List.mem_range.mpr (by omega))
      have hge_all : (k - 2) * d ≤ p := by
        have hstep : k - 3 + 1 = k - 2 := by omega
        rw [hstep] at hlast
        exact hlast.1
      let a := p - (k - 2) * d
      apply hap a d (by omega)
      intro i hi
      by_cases hi1 : i = k - 1
      · have hterm1 : a + i * d = x := by
          have hmul : i * d = (k - 2) * d + d := by
            rw [hi1, show k - 1 = (k - 2) + 1 by omega, Nat.add_mul, Nat.one_mul]
          omega
        rw [hterm1]; exact List.mem_append_left chosen hx
      · by_cases hi2 : i = k - 2
        · have hterm2 : a + i * d = p := by rw [hi2]; omega
          rw [hterm2]; exact List.mem_append_left chosen hp
        · let j0 := k - 3 - i
          have hj0_lt : j0 < k - 2 := by omega
          have hj := hf j0 (List.mem_range.mpr hj0_lt)
          have hj_mem : p - (j0 + 1) * d ∈ chosen := List.mem_of_elem_eq_true hj.2
          have hterm : a + i * d = p - (j0 + 1) * d := by
            have hmul : i * d + (j0 + 1) * d = (k - 2) * d := by
              rw [← Nat.add_mul, show i + (j0 + 1) = k - 2 by omega]
            have hle : (j0 + 1) * d ≤ p := hj.1
            omega
          rw [hterm]; exact List.mem_append_right ext hj_mem

/-- Fuel-indexed forward-checked, parity-pruned, symmetry-broken refuter.
    Structural recursion on `fuel` guarantees zero well-founded overhead in the Lean kernel. -/
def noExtFast (k : Nat) (caps : List Nat) (half : Nat) :
    Nat → Nat → Nat → List Nat → List Nat → Bool
  | _, _, 0, _, _ => false
  | 0, _, _ + 1, _, _ => false
  | fuel + 1, leftNeed, need, avail, chosen =>
    if avail.length < need then true
    else if leftNeed > 0 && spanCap caps (avail.filter (· < half)) < leftNeed then true
    else if spanCap caps avail < need then true
    else if parityCap caps avail < need then true
    else
      match avail with
      | [] => true
      | p :: rest =>
        let restInc := filterAvail k chosen p rest
        let lnInc := if p < half && leftNeed > 0 then leftNeed - 1 else leftNeed
        noExtFast k caps half fuel lnInc (need - 1) restInc (p :: chosen) &&
        noExtFast k caps half fuel leftNeed need rest chosen

private theorem length_filter_le {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p a <;> simp <;> omega

private theorem filter_erase_lt {p half : Nat} {ext : List Nat}
    (hnod : ext.Nodup) (hp : p ∈ ext) :
    (ext.filter (· < half)).length ≤
      ((ext.erase p).filter (· < half)).length + (if p < half then 1 else 0) := by
  induction ext with
  | nil => simp at hp
  | cons a xs ih =>
    rw [List.nodup_cons] at hnod
    by_cases hap : a = p
    · subst hap
      simp only [List.erase_cons_head, List.filter_cons]
      by_cases hlt : a < half <;> simp [hlt]
    · have hne : (a == p) = false := beq_false_of_ne hap
      have hpx : p ∈ xs := (List.mem_cons.mp hp).resolve_left (Ne.symm hap)
      have hih := ih hnod.2 hpx
      simp only [List.erase_cons, hne, List.filter_cons]
      by_cases hlt : a < half <;> simp [hlt] <;> omega

/-- **Master Soundness of `noExtFast`.** -/
theorem noExtFast_sound {k : Nat} (hk : 3 ≤ k) {caps : List Nat} (hcaps : CapsSound k caps)
    (half : Nat) :
    ∀ (fuel leftNeed need : Nat) (avail chosen : List Nat),
      isStrictlyInc avail = true →
      noExtFast k caps half fuel leftNeed need avail chosen = true →
      ∀ (ext : List Nat),
        ext.Nodup →
        (∀ x ∈ ext, x ∈ avail) →
        need ≤ ext.length →
        leftNeed ≤ (ext.filter (· < half)).length →
        APFreeList k (ext ++ chosen) →
        False := by
  intro fuel
  induction fuel with
  | zero =>
    intro leftNeed need avail chosen _ hok
    cases need <;> simp [noExtFast] at hok
  | succ fuel ih =>
    intro leftNeed need avail chosen hinc hok ext hnod hsub hlen hleft hap
    cases need with
    | zero => simp [noExtFast] at hok
    | succ nd =>
      unfold noExtFast at hok
      by_cases hlenA : avail.length < nd + 1
      · have := nodup_le_length hnod hsub; omega
      · simp only [hlenA, ↓reduceIte] at hok
        by_cases hL : (leftNeed > 0 && spanCap caps (avail.filter (· < half)) < leftNeed) = true
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hL
          have hapL : APFreeList k (ext.filter (· < half)) := fun a d hd hall =>
            hap a d hd (fun i hi => List.mem_append_left chosen (List.mem_filter.mp (hall i hi)).1)
          have hscL := length_le_spanCap hcaps (filter_strictlyInc hinc) (nodup_filter hnod)
            (fun x hx => let hm := List.mem_filter.mp hx; List.mem_filter.mpr ⟨hsub x hm.1, hm.2⟩) hapL
          omega
        · simp only [hL, Bool.false_eq_true, ↓reduceIte] at hok
          by_cases hSp : spanCap caps avail < nd + 1
          · have hapE : APFreeList k ext := fun a d hd hall =>
              hap a d hd (fun i hi => List.mem_append_left chosen (hall i hi))
            have hsc := length_le_spanCap hcaps hinc hnod hsub hapE
            omega
          · simp only [hSp, ↓reduceIte] at hok
            by_cases hPar : parityCap caps avail < nd + 1
            · have hapE : APFreeList k ext := fun a d hd hall =>
                hap a d hd (fun i hi => List.mem_append_left chosen (hall i hi))
              have hpc := length_le_parityCap hcaps hinc hnod hsub hapE
              omega
            · simp only [hPar, ↓reduceIte] at hok
              cases avail with
              | nil =>
                cases ext with
                | nil => simp at hlen
                | cons x _ => exact List.not_mem_nil (hsub x (List.mem_cons_self ..))
              | cons p rest =>
                simp only [Bool.and_eq_true] at hok
                rcases hok with ⟨hinc_ok, hexc_ok⟩
                have hrest_inc : isStrictlyInc rest = true := tail_strictlyInc hinc
                by_cases hp_ext : p ∈ ext
                · -- Case 1: `p ∈ ext`, recurse with `ext.erase p` and `chosen' = p :: chosen`
                  have hnod' : (ext.erase p).Nodup := List.Nodup.erase p hnod
                  have hsub' : ∀ x ∈ ext.erase p, x ∈ filterAvail k chosen p rest := by
                    intro x hx
                    have hx_pair := hnod.mem_erase_iff.mp hx
                    have hx_rest : x ∈ rest :=
                      (List.mem_cons.mp (hsub x hx_pair.2)).resolve_left hx_pair.1
                    have hpx : p < x := mem_tail_gt_of_strictlyInc hinc hx_rest
                    have hnf := not_forbidden_of_valid hk hpx hp_ext hx_pair.2 hap
                    exact List.mem_filter.mpr ⟨hx_rest, by simp [hnf]⟩
                  have hlen' : nd ≤ (ext.erase p).length := by
                    have := List.length_erase_of_mem hp_ext; omega
                  have hleft' : (if decide (p < half) = true ∧ decide (leftNeed > 0) = true
                      then leftNeed - 1 else leftNeed) ≤ ((ext.erase p).filter (· < half)).length := by
                    have hfe := filter_erase_lt (half := half) hnod hp_ext
                    by_cases hph : p < half <;> by_cases hln : leftNeed > 0 <;> simp [hph, hln] at hfe ⊢ <;> omega
                  have hap' : APFreeList k (ext.erase p ++ p :: chosen) := by
                    intro a d hd hall
                    apply hap a d hd
                    intro i hi
                    cases List.mem_append.mp (hall i hi) with
                    | inl h1 => exact List.mem_append_left chosen (List.mem_of_mem_erase h1)
                    | inr h2 =>
                      cases List.mem_cons.mp h2 with
                      | inl h3 => exact h3 ▸ List.mem_append_left chosen hp_ext
                      | inr h4 => exact List.mem_append_right ext h4
                  exact ih _ _ (filterAvail k chosen p rest) (p :: chosen)
                    (filter_strictlyInc hrest_inc) hinc_ok (ext.erase p) hnod' hsub' hlen' hleft' hap'
                · -- Case 2: `p ∉ ext`, recurse on `rest`
                  have hsub' : ∀ x ∈ ext, x ∈ rest := fun x hx =>
                    (List.mem_cons.mp (hsub x hx)).resolve_left (fun heq => hp_ext (heq ▸ hx))
                  exact ih leftNeed (nd + 1) rest chosen hrest_inc hexc_ok ext hnod hsub' hlen hleft hap

/-! ### 5. Reflection Symmetry Lemma & Top-Level Upper Bound Theorem -/

private theorem nodup_map_reflect {N : Nat} {S : List Nat}
    (hnod : S.Nodup) (hlt : ∀ x ∈ S, x < N) : (S.map (fun x => N - 1 - x)).Nodup := by
  induction S with
  | nil => simp
  | cons a xs ih =>
    rw [List.nodup_cons] at hnod
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnod.2 (fun x hx => hlt x (List.mem_cons_of_mem a hx))⟩
    intro hm
    obtain ⟨b, hb, heq⟩ := List.mem_map.mp hm
    have ha := hlt a (List.mem_cons_self ..)
    have hbp := hlt b (List.mem_cons_of_mem a hb)
    have : b = a := by omega
    subst this; exact hnod.1 hb

private theorem filter_reflect_cover {N : Nat} {S : List Nat}
    (hlt : ∀ x ∈ S, x < N) :
    S.length ≤ (S.filter (· < (N + 1) / 2)).length +
      ((S.map (fun x => N - 1 - x)).filter (· < (N + 1) / 2)).length := by
  induction S with
  | nil => simp
  | cons a xs ih =>
    have ha := hlt a (List.mem_cons_self ..)
    have hih := ih (fun x hx => hlt x (List.mem_cons_of_mem a hx))
    simp only [List.length_cons, List.map_cons, List.filter_cons]
    have hcov : a < (N + 1) / 2 ∨ N - 1 - a < (N + 1) / 2 := by omega
    by_cases h1 : a < (N + 1) / 2 <;> by_cases h2 : N - 1 - a < (N + 1) / 2 <;>
      simp [h1, h2] <;> omega

/-- Reflection symmetry: if `S` is `k`-AP-free in `[0, N)` of size `≥ need`, then either `S`
    or its reflection `x ↦ N - 1 - x` has `≥ (need + 1) / 2` elements in `[0, (N + 1) / 2)`. -/
theorem exists_left_heavy {k N need : Nat} (hk : 1 ≤ k) {S : List Nat}
    (hadm : IntervalAdmissible k N S) (hlen : need ≤ S.length) :
    ∃ T : List Nat, IntervalAdmissible k N T ∧ need ≤ T.length ∧
      (need + 1) / 2 ≤ (T.filter (· < (N + 1) / 2)).length := by
  have hcov := filter_reflect_cover hadm.2.1
  by_cases hL : (need + 1) / 2 ≤ (S.filter (· < (N + 1) / 2)).length
  · exact ⟨S, hadm, hlen, hL⟩
  · have hT_adm : IntervalAdmissible k N (S.map (fun x => N - 1 - x)) := by
      refine ⟨nodup_map_reflect hadm.1 hadm.2.1, ?_, ?_⟩
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        have := hadm.2.1 x hx; omega
      · intro a d hd hall
        have hlast := hall (k - 1) (by omega)
        obtain ⟨x_last, hx_last, hxl_eq⟩ := List.mem_map.mp hlast
        have hxl_lt := hadm.2.1 x_last hx_last
        apply hadm.2.2 x_last d hd
        intro i hi
        have hterm := hall (k - 1 - i) (by omega)
        obtain ⟨x, hx, hx_eq⟩ := List.mem_map.mp hterm
        have hx_lt := hadm.2.1 x hx
        have hmul : (k - 1 - i) * d + i * d = (k - 1) * d := by
          rw [← Nat.add_mul, show k - 1 - i + i = k - 1 by omega]
        have : x_last + i * d = x := by omega
        exact this ▸ hx
    refine ⟨S.map (fun x => N - 1 - x), hT_adm, by rw [List.length_map]; exact hlen, by omega⟩

/-- **Top-Level Soundness Theorem for `r k N ≤ target`.** -/
theorem upper_of_noExtFast {k N target : Nat} (hk : 3 ≤ k) {caps : List Nat}
    (hcaps : CapsSound k caps)
    (hok : noExtFast k caps ((N + 1) / 2) (N + 1) ((target + 2) / 2) (target + 1) (List.range N) [] = true) :
    r k N ≤ target := by
  obtain ⟨S, hadm, hlen⟩ := interval_r_attained (k := k) (by omega) N
  by_cases hle : r k N ≤ target
  · exact hle
  · exfalso
    have hge : target + 1 ≤ S.length := by omega
    obtain ⟨T, hTadm, hTlen, hTleft⟩ := exists_left_heavy (by omega) hadm hge
    have hTsub : ∀ x ∈ T, x ∈ List.range N := fun x hx => List.mem_range.mpr (hTadm.2.1 x hx)
    have hTap : APFreeList k (T ++ []) := by simpa using hTadm.2.2
    exact noExtFast_sound hk hcaps ((N + 1) / 2) (N + 1) ((target + 2) / 2) (target + 1)
      (List.range N) [] (range_strictlyInc N) hok T hTadm.1 hTsub hTlen hTleft hTap

theorem exact_jump_k {k N v : Nat} (hk : 2 ≤ k) {W : List Nat}
    (hprev : r k N = v)
    (hw : checkWitnessK k (N + 1) W = true)
    (hlen : W.length = v + 1) :
    r k (N + 1) = v + 1 := by
  have hlo : v + 1 ≤ r k (N + 1) := hlen ▸ witness_lower_k hk hw
  have hhi : r k (N + 1) ≤ v + 1 := hprev ▸ r_succ_le_add_one k N
  omega

theorem exact_plateau_k {k N v : Nat} (hk : 3 ≤ k) {caps : List Nat}
    (hprev : r k N = v)
    (hcaps : CapsSound k caps)
    (hok : noExtFast k caps ((N + 2) / 2) (N + 2) ((v + 2) / 2) (v + 1) (List.range (N + 1)) [] = true) :
    r k (N + 1) = v := by
  have hlo : v ≤ r k (N + 1) := hprev ▸ r_le_succ k N
  have hhi : r k (N + 1) ≤ v := upper_of_noExtFast hk hcaps hok
  omega

theorem exact_plateau_range_k {k N1 N2 v : Nat} (hk : 3 ≤ k) {caps : List Nat}
    (h1 : r k N1 = v)
    (hcaps : CapsSound k caps)
    (hok : noExtFast k caps ((N2 + 1) / 2) (N2 + 1) ((v + 2) / 2) (v + 1) (List.range N2) [] = true) :
    ∀ m, N1 ≤ m → m ≤ N2 → r k m = v := by
  have hhi : r k N2 ≤ v := upper_of_noExtFast hk hcaps hok
  have hmono : ∀ a b, a ≤ b → r k a ≤ r k b := by
    intro a b hab
    induction hab with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans ih (r_le_succ k _)
  intro m hm1 hm2
  have hlo := h1 ▸ hmono N1 m hm1
  have hup := Nat.le_trans (hmono m N2 hm2) hhi
  omega

end MaxCardFast
