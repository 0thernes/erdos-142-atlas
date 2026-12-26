import ParityFarkasCerts

/-!
A finite certificate for the partition inequalities of `checkDPCert`.

The input weight at index i corresponds to a plane of size (2q-1)+i.
The potential for n entries of total excess r has three terms, a constant
per entry, a linear function of r and a correction at r modulo k.  The
integer scale 840 clears the slope denominators of the data at q = 19.
The proof works for any list of integer weights. It bounds every reachable
DP cell, including those obtained with repeated indices.
-/

namespace AG3Q.Residue

structure Envelope where
  slope : Int
  offsets : List Int

def value (p : Envelope) (w : List Int) (n r : Nat) : Int :=
  (n : Int) * (840 * getInt w 0) + (r : Int) * p.slope +
    getInt p.offsets (r % p.offsets.length)

def transitions (p : Envelope) (w : List Int) (d : Nat) : Bool :=
  let k := p.offsets.length
  decide (0 < k) && decide (getInt p.offsets 0 = 0) &&
  (List.range k).all (fun a =>
    (List.range w.length).all (fun i =>
      if i > d then true else
      decide (getInt p.offsets a + 840 * getInt w i ≤
              840 * getInt w 0 + (i : Int) * p.slope + getInt p.offsets ((a + i) % k))))

theorem step {p : Envelope} {w : List Int} {d : Nat}
    (h : transitions p w d = true) (n r i : Nat) (hi : i < w.length) (hd : i ≤ d) :
    value p w n r + 840 * getInt w i ≤ value p w (n + 1) (r + i) := by
  simp only [transitions, Bool.and_eq_true, decide_eq_true_eq, list_all_iff] at h
  have ht := h.2 (r % p.offsets.length) (List.mem_range.mpr (Nat.mod_lt r h.1.1))
    i (List.mem_range.mpr hi)
  simp only [Nat.not_lt_of_ge hd, ↓reduceIte, decide_eq_true_eq, Nat.mod_add_mod] at ht
  simp only [value, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
  omega

private theorem cell {prev : List (Option Int)} {r : Nat} {a : Int}
    (w : List Int) (si : Nat)
    (h : ∀ i, i < w.length → si + i ≤ r → ∀ u : Int,
         prev.getD (r - (si + i)) none = some u → a ≤ 840 * (u + getInt w i))
    (v : Int) (hv : dpCellAux prev r w si = some v) : a ≤ 840 * v := by
  induction w generalizing si v with
  | nil => simp [dpCellAux] at hv
  | cons x xs ih =>
    have tail : ∀ y : Int, dpCellAux prev r xs (si + 1) = some y → a ≤ 840 * y := by
      apply ih
      intro i hi hsi u hu
      have ha : si + (i + 1) = si + 1 + i := by omega
      have hx := h (i + 1) (by simp; omega) (by omega) u (by rw [ha]; exact hu)
      simpa [getInt] using hx
    by_cases hr : si ≤ r
    · simp only [dpCellAux, hr, ↓reduceIte] at hv
      cases hu : prev.getD (r - si) none with
      | none => rw [hu] at hv; exact tail v hv
      | some u =>
        have hx := h 0 (by simp) (by omega) u hu
        simp only [getInt, List.getD_cons_zero] at hx
        rw [hu] at hv
        cases hy : dpCellAux prev r xs (si + 1) with
        | none => simp [hy, optMin] at hv; omega
        | some y =>
          have ht := tail y hy
          simp only [hy, optMin, Option.some.injEq] at hv
          split at hv <;> omega
    · simp only [dpCellAux, hr, ↓reduceIte] at hv
      exact tail v hv

theorem table {p : Envelope} {w : List Int} {d : Nat} (h : transitions p w d = true)
    (n r : Nat) (hr : r ≤ d) (v : Int)
    (hv : (dpTable (w.map (fun x => -x)) d n).getD r none = some v) :
    -value p w n r ≤ 840 * v := by
  induction n generalizing r v with
  | zero =>
    cases r with
    | zero =>
      simp only [transitions, Bool.and_eq_true, decide_eq_true_eq] at h
      simp [dpTable] at hv
      subst v
      simp [value, h.1.2]
    | succ r =>
      have he : r < d := by omega
      simp [dpTable, List.getD_eq_getElem?_getD, he] at hv
  | succ n ih =>
    rw [dpTable, dpStep, getD_map_range _ _ _ (Nat.lt_succ_of_le hr)] at hv
    refine cell _ 0 ?_ v hv
    intro i hi hir u hu
    rw [List.length_map] at hi
    rw [Nat.zero_add] at hu hir
    have hb := ih (r - i) (by omega) u hu
    have hs := step h n (r - i) i hi (by omega)
    rw [Nat.sub_add_cancel hir] at hs
    rw [getInt_map_neg]
    omega

def valid (p : Envelope) (w : List Int) (n d : Nat) (upper : Int) : Bool :=
  transitions p w d && decide (value p w n d ≤ 840 * upper)

theorem valid_sound {p : Envelope} {w : List Int} {n d : Nat} {upper : Int}
    (h : valid p w n d upper = true) :
    (match dpMin (w.map (fun x => -x)) n d with
     | none => true
     | some v => decide (0 ≤ upper + v)) = true := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  cases hv : dpMin (w.map (fun x => -x)) n d with
  | none => rfl
  | some v =>
    have ht := table h.1 n d (Nat.le_refl d) v hv
    simp only [decide_eq_true_eq]
    omega

-- Partition certificate bridge. Only the two large DP evaluations change.
def check (c : DPCert) (par : Envelope) (pens : List Envelope) : Bool :=
  let q := c.q
  let b := c.b
  let sMin := 2 * q - 1
  let sHi := b - (q - 1) * sMin
  let nS := sHi - sMin + 1
  let Q2 := q * q + q + 1
  let classOk := valid par c.mu q (b - q * sMin) c.l0
  let penOk := (List.range q).all (fun j =>
    let i := j + 1
    let row := c.nu.getD j []
    decide (row.length = nS) &&
    valid (pens.getD j par) row (q + 1) (b + q * i - (q + 1) * sMin)
      (c.h0 + (i : Int) * c.h1 + ((i * (i - 1) : Nat) : Int) * c.h2))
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

theorem check_sound {c : DPCert} {par : Envelope} {pens : List Envelope}
    (h : check c par pens = true) : checkDPCert c = true := by
  simp only [check, Bool.and_eq_true, list_all_iff, decide_eq_true_eq] at h
  simp only [checkDPCert, Bool.and_eq_true, list_all_iff, decide_eq_true_eq]
  rcases h with ⟨⟨⟨⟨hbase, hclass⟩, hpen⟩, hplane⟩, hrhs⟩
  refine ⟨⟨⟨⟨hbase, valid_sound hclass⟩, ?_⟩, hplane⟩, hrhs⟩
  intro i hi
  exact ⟨(hpen i hi).1, valid_sound (hpen i hi).2⟩

end AG3Q.Residue
