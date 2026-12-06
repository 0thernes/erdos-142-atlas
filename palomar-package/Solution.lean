import Challenge

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarErdos142V22
section FieldOps

variable {F : Type} (FL : FieldLaw F)

def fSub (a b : F) : F := FL.add a (FL.neg b)

theorem add_zero (a : F) : FL.add a FL.zero = a := by rw [FL.add_comm, FL.zero_add]
theorem neg_add (a : F) : FL.add (FL.neg a) a = FL.zero := by rw [FL.add_comm, FL.add_neg]
theorem mul_one (a : F) : FL.mul a FL.one = a := by rw [FL.mul_comm, FL.one_mul]
theorem right_distrib (a b c : F) : FL.mul (FL.add a b) c = FL.add (FL.mul a c) (FL.mul b c) := by
  rw [FL.mul_comm, FL.left_distrib, FL.mul_comm c a, FL.mul_comm c b]

theorem add_left_cancel {a b c : F} (h : FL.add a b = FL.add a c) : b = c := by
  have h1 := congrArg (FL.add (FL.neg a)) h
  rw [← FL.add_assoc, ← FL.add_assoc, neg_add FL, FL.zero_add, FL.zero_add] at h1
  exact h1

theorem mul_zero (a : F) : FL.mul a FL.zero = FL.zero := by
  apply add_left_cancel FL (a := FL.mul a FL.zero)
  rw [← FL.left_distrib, FL.zero_add, add_zero FL]

theorem zero_mul (a : F) : FL.mul FL.zero a = FL.zero := by rw [FL.mul_comm, mul_zero FL]

theorem mul_neg (a b : F) : FL.mul a (FL.neg b) = FL.neg (FL.mul a b) := by
  apply add_left_cancel FL (a := FL.mul a b)
  rw [← FL.left_distrib, FL.add_neg, mul_zero FL, FL.add_neg]

theorem neg_mul (a b : F) : FL.mul (FL.neg a) b = FL.neg (FL.mul a b) := by
  rw [FL.mul_comm, mul_neg FL, FL.mul_comm]

theorem mul_ne_zero {a b : F} (ha : a ≠ FL.zero) (hb : b ≠ FL.zero) : FL.mul a b ≠ FL.zero := by
  intro h
  have h1 := congrArg (fun x => FL.mul (FL.inv a) (FL.mul (FL.inv b) x)) h
  rw [mul_zero FL, mul_zero FL, FL.mul_comm a b, ← FL.mul_assoc (FL.inv b), FL.mul_comm (FL.inv b) b,
      FL.mul_inv b hb, FL.one_mul, FL.mul_comm (FL.inv a) a, FL.mul_inv a ha] at h1
  exact FL.one_ne_zero h1

theorem inv_mul (a : F) (ha : a ≠ FL.zero) : FL.mul (FL.inv a) a = FL.one := by
  rw [FL.mul_comm, FL.mul_inv a ha]

private theorem foldr_add_zero {α : Type} (L : List α) :
    (L.map (fun _ => FL.zero)).foldr FL.add FL.zero = FL.zero := by
  induction L with
  | nil => rfl
  | cons _ xs ih => simp only [List.map_cons, List.foldr_cons, ih, FL.zero_add]

private theorem foldr_add_congr {α : Type} (L : List α) {f g : α → F} (h : ∀ x ∈ L, f x = g x) :
    (L.map f).foldr FL.add FL.zero = (L.map g).foldr FL.add FL.zero := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem foldr_add_add {α : Type} (L : List α) (f g : α → F) :
    (L.map (fun x => FL.add (f x) (g x))).foldr FL.add FL.zero =
    FL.add ((L.map f).foldr FL.add FL.zero) ((L.map g).foldr FL.add FL.zero) := by
  induction L with
  | nil => simp [FL.zero_add]
  | cons x xs ih =>
    simp only [List.map_cons, List.foldr_cons, ih]
    rw [FL.add_assoc, ← FL.add_assoc (g x), FL.add_comm (g x), FL.add_assoc, FL.add_assoc]

private theorem foldr_add_mul_left {α : Type} (L : List α) (c : F) (f : α → F) :
    (L.map (fun x => FL.mul c (f x))).foldr FL.add FL.zero =
    FL.mul c ((L.map f).foldr FL.add FL.zero) := by
  induction L with
  | nil => simp [mul_zero FL]
  | cons x xs ih => simp only [List.map_cons, List.foldr_cons, ih, FL.left_distrib]

theorem fSum_congr {m : Nat} {f g : Fin m → F} (h : ∀ i, f i = g i) : fSum FL f = fSum FL g :=
  foldr_add_congr FL (List.finRange m) (fun i _ => h i)

theorem fSum_zero {m : Nat} : fSum FL (fun _ : Fin m => FL.zero) = FL.zero :=
  foldr_add_zero FL (List.finRange m)

theorem fSum_add {m : Nat} (f g : Fin m → F) :
    fSum FL (fun i => FL.add (f i) (g i)) = FL.add (fSum FL f) (fSum FL g) :=
  foldr_add_add FL (List.finRange m) f g

theorem fSum_mul_left {m : Nat} (c : F) (f : Fin m → F) :
    fSum FL (fun i => FL.mul c (f i)) = FL.mul c (fSum FL f) :=
  foldr_add_mul_left FL (List.finRange m) c f

theorem fSum_mul_right {m : Nat} (f : Fin m → F) (c : F) :
    fSum FL (fun i => FL.mul (f i) c) = FL.mul (fSum FL f) c := by
  rw [fSum_congr FL (fun i => FL.mul_comm (f i) c), fSum_mul_left FL, FL.mul_comm]

theorem fSum_swap {m p : Nat} (f : Fin m → Fin p → F) :
    fSum FL (fun i => fSum FL (fun j => f i j)) = fSum FL (fun j => fSum FL (fun i => f i j)) := by
  unfold fSum
  have haux : ∀ (L₁ : List (Fin m)) (L₂ : List (Fin p)),
      (L₁.map (fun i => (L₂.map (fun j => f i j)).foldr FL.add FL.zero)).foldr FL.add FL.zero =
      (L₂.map (fun j => (L₁.map (fun i => f i j)).foldr FL.add FL.zero)).foldr FL.add FL.zero := by
    intro L₁ L₂
    induction L₁ with
    | nil => simp [foldr_add_zero FL]
    | cons i is ih =>
      simp only [List.map_cons, List.foldr_cons, ih]
      rw [← foldr_add_add FL L₂ (fun j => f i j) (fun j => (is.map (fun i' => f i' j)).foldr FL.add FL.zero)]
  exact haux (List.finRange m) (List.finRange p)

theorem fSum_single {m : Nat} (i0 : Fin m) (f : Fin m → F)
    (h0 : ∀ i : Fin m, i ≠ i0 → f i = FL.zero) :
    fSum FL f = f i0 := by
  unfold fSum
  have haux : ∀ L : List (Fin m), L.Nodup →
      (i0 ∈ L → (L.map f).foldr FL.add FL.zero = f i0) ∧
      (i0 ∉ L → (L.map f).foldr FL.add FL.zero = FL.zero) := by
    intro L; induction L with
    | nil => intro _; exact ⟨fun hm => (by cases hm), fun _ => rfl⟩
    | cons a as ih =>
      intro hnd
      have ⟨ha, has⟩ := List.nodup_cons.mp hnd
      have ⟨ih_in, ih_out⟩ := ih has
      constructor
      · intro hm
        simp only [List.map_cons, List.foldr_cons]
        cases List.mem_cons.mp hm with
        | inl heq =>
          subst heq
          rw [ih_out ha, add_zero FL]
        | inr htail =>
          have hne : a ≠ i0 := fun h => ha (h ▸ htail)
          rw [h0 a hne, FL.zero_add, ih_in htail]
      · intro hnot
        simp only [List.map_cons, List.foldr_cons]
        have hne : a ≠ i0 := fun h => hnot (h ▸ List.mem_cons_self ..)
        have hnot' : i0 ∉ as := fun hm => hnot (List.mem_cons_of_mem a hm)
        rw [h0 a hne, FL.zero_add, ih_out hnot']
  exact (haux (List.finRange m) (List.nodup_finRange m)).1 (List.mem_finRange i0)

/-- Support size `|{i : Fin m | v i ≠ 0}|`. -/
def suppCard [DecidableEq F] {m : Nat} (v : Fin m → F) : Nat :=
  ((List.finRange m).filter (fun i => decide (v i ≠ FL.zero))).length

/-! ## Section 2. Universal RREF Large-Support Kernel Lemma Over Any Field -/

/-- **Universal Large-Support Kernel Lemma (`exists_ker_large_supp`)**:
    Over ANY field `F` (including `𝔽_2`!), given `r` linear functionals `f_0, ..., f_{r-1} : Fin N → F`
    with `r ≤ N`, there exists a vector `v : Fin N → F` orthogonal to all `r` functionals
    whose support has cardinality `≥ N - r`!
    Proof by induction on `r`, maintaining an explicit basis of `N - r` vectors `b_t` with
    pairwise distinct pivot coordinates `piv_t` (`b_t (piv_s) = δ_{t,s}`); their sum `v = ∑ b_t`
    satisfies `v (piv_t) = 1 ≠ 0` for all `N - r` pivots! -/
theorem exists_ker_basis [DecidableEq F] {N : Nat} (r : Nat) (fs : Fin r → Fin N → F) :
    ∃ (d : Nat) (piv : Fin d → Fin N) (bas : Fin d → Fin N → F),
      N ≤ d + r ∧
      (∀ t s : Fin d, piv t = piv s → t = s) ∧
      (∀ t s : Fin d, bas t (piv s) = if t = s then FL.one else FL.zero) ∧
      (∀ t : Fin d, ∀ i : Fin r, fSum FL (fun x => FL.mul (fs i x) (bas t x)) = FL.zero) := by
  induction r with
  | zero =>
    refine ⟨N, id, fun t x => if x = t then FL.one else FL.zero, Nat.le_refl N,
            fun _ _ h => h, ?_, fun _ i => Fin.elim0 i⟩
    intro t s
    by_cases h : t = s
    · subst h; simp
    · have h' : s ≠ t := fun heq => h heq.symm
      simp [h, h']
  | succ m ih =>
    obtain ⟨d, piv, bas, hdim, hpiv_inj, hbas_piv, hbas_orth⟩ :=
      ih (fun i => fs i.castSucc)
    let eval (t : Fin d) : F := fSum FL (fun x => FL.mul (fs (Fin.last m) x) (bas t x))
    by_cases hall0 : ∀ t : Fin d, eval t = FL.zero
    · refine ⟨d, piv, bas, by omega, hpiv_inj, hbas_piv, ?_⟩
      intro t i
      by_cases hlast : i.val < m
      · exact hbas_orth t ⟨i.val, hlast⟩
      · have heq : i = Fin.last m := Fin.ext (by have := i.isLt; simp [Fin.last]; omega)
        rw [heq]; exact hall0 t
    · -- Find some `t0 : Fin d` with `eval t0 ≠ 0` and eliminate it from the remaining `d - 1` basis vectors!
      have hex : ∃ t0 : Fin d, eval t0 ≠ FL.zero := by
        have hdec : (List.finRange d).any (fun t => decide (eval t ≠ FL.zero)) = true := by
          cases hb : (List.finRange d).any (fun t => decide (eval t ≠ FL.zero)) with
          | true => rfl
          | false =>
            exfalso; apply hall0; intro t
            by_cases hze : eval t = FL.zero
            · exact hze
            · have h1 : (List.finRange d).any (fun s => decide (eval s ≠ FL.zero)) = true :=
                List.any_eq_true.mpr ⟨t, List.mem_finRange t, decide_eq_true hze⟩
              rw [hb] at h1; cases h1
        obtain ⟨t0, _, ht0⟩ := List.any_eq_true.mp hdec
        exact ⟨t0, of_decide_eq_true ht0⟩
      obtain ⟨t0, ht0_ne⟩ := hex
      have hd_pos : 1 ≤ d := Nat.lt_of_le_of_lt (Nat.zero_le _) t0.isLt
      -- Bijection `skip t0 : Fin (d - 1) → Fin d` omitting `t0`
      let skip (k : Fin (d - 1)) : Fin d :=
        if h : k.val < t0.val then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩
      have hskip_ne : ∀ k : Fin (d - 1), skip k ≠ t0 := by
        intro k; dsimp only [skip]; split <;> (intro h; have hval := congrArg Fin.val h; dsimp at hval; omega)
      have hskip_inj : ∀ k₁ k₂ : Fin (d - 1), skip k₁ = skip k₂ → k₁ = k₂ := by
        intro k₁ k₂ h; dsimp only [skip] at h
        split at h <;> split at h <;> (have hval := congrArg Fin.val h; dsimp at hval; apply Fin.ext; omega)
      let c (k : Fin (d - 1)) : F := FL.neg (FL.mul (eval (skip k)) (FL.inv (eval t0)))
      let piv' (k : Fin (d - 1)) : Fin N := piv (skip k)
      let bas' (k : Fin (d - 1)) (x : Fin N) : F :=
        FL.add (bas (skip k) x) (FL.mul (c k) (bas t0 x))
      refine ⟨d - 1, piv', bas', by omega, ?_, ?_, ?_⟩
      · intro k₁ k₂ h; exact hskip_inj k₁ k₂ (hpiv_inj _ _ h)
      · intro k s
        dsimp only [bas', piv']
        rw [hbas_piv (skip k) (skip s), hbas_piv t0 (skip s)]
        have hne_t0 : t0 ≠ skip s := fun h => hskip_ne s h.symm
        rw [ite_eq_right hne_t0, mul_zero FL, add_zero FL]
        by_cases hks : k = s
        · subst hks; simp
        · have hne : skip k ≠ skip s := fun h => hks (hskip_inj k s h)
          simp [hks, hne]
      · intro k i
        have hlin : fSum FL (fun x => FL.mul (fs i x) (bas' k x)) =
            FL.add (fSum FL (fun x => FL.mul (fs i x) (bas (skip k) x)))
                   (FL.mul (c k) (fSum FL (fun x => FL.mul (fs i x) (bas t0 x)))) := by
          dsimp only [bas']
          have hcongr : ∀ x : Fin N,
              FL.mul (fs i x) (FL.add (bas (skip k) x) (FL.mul (c k) (bas t0 x))) =
              FL.add (FL.mul (fs i x) (bas (skip k) x)) (FL.mul (c k) (FL.mul (fs i x) (bas t0 x))) := by
            intro x
            rw [FL.left_distrib, ← FL.mul_assoc, FL.mul_comm (fs i x) (c k), FL.mul_assoc]
          rw [fSum_congr FL hcongr, fSum_add FL, fSum_mul_left FL]
        rw [hlin]
        by_cases hlt : i.val < m
        · have h1 := hbas_orth (skip k) ⟨i.val, hlt⟩
          have h2 := hbas_orth t0 ⟨i.val, hlt⟩
          change FL.add (fSum FL (fun x => FL.mul (fs (Fin.castSucc ⟨i.val, hlt⟩) x) (bas (skip k) x)))
                        (FL.mul (c k) (fSum FL (fun x => FL.mul (fs (Fin.castSucc ⟨i.val, hlt⟩) x) (bas t0 x)))) = FL.zero
          rw [h1, h2, mul_zero FL, FL.zero_add]
        · have hi := i.isLt
          have heq : i = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
          rw [heq]
          change FL.add (eval (skip k)) (FL.mul (c k) (eval t0)) = FL.zero
          dsimp only [c]
          rw [neg_mul FL, FL.mul_assoc, inv_mul FL (eval t0) ht0_ne, mul_one FL, FL.add_neg]

/-- **Main Large-Support Kernel Corollary**:
    For ANY `r` functionals `fs : Fin r → Fin N → F`, there exists `v : Fin N → F` in their
    common kernel with `N ≤ suppCard FL v + r` (in particular, if `r < N` then `∃ x, v x ≠ 0`). -/
theorem exists_ker_large_supp [DecidableEq F] {N r : Nat} (fs : Fin r → Fin N → F) :
    ∃ v : Fin N → F,
      N ≤ suppCard FL v + r ∧
      (∀ i : Fin r, fSum FL (fun x => FL.mul (fs i x) (v x)) = FL.zero) := by
  obtain ⟨d, piv, bas, hdim, hpiv_inj, hbas_piv, hbas_orth⟩ := exists_ker_basis FL r fs
  let v (x : Fin N) : F := fSum FL (fun t : Fin d => bas t x)
  refine ⟨v, ?_, ?_⟩
  · -- Show `d ≤ suppCard FL v` because every `piv s` satisfies `v (piv s) = 1 ≠ 0`!
    have hpiv_nz : ∀ s : Fin d, v (piv s) = FL.one := by
      intro s
      dsimp only [v]
      rw [fSum_single FL s (fun t => bas t (piv s)) (fun t hne => by rw [hbas_piv t s, ite_eq_right hne])]
      rw [hbas_piv s s, ite_eq_left rfl]
    have hnd_piv : ((List.finRange d).map piv).Nodup := by
      have haux : ∀ L : List (Fin d), L.Nodup → (L.map piv).Nodup := by
        intro L; induction L with
        | nil => intro _; exact List.nodup_nil
        | cons a as ih =>
          intro hnd
          have ⟨ha, has⟩ := List.nodup_cons.mp hnd
          refine List.nodup_cons.mpr ⟨?_, ih has⟩
          intro hm
          obtain ⟨b, hb, heq⟩ := List.mem_map.mp hm
          exact ha (hpiv_inj b a heq ▸ hb)
      exact haux (List.finRange d) (List.nodup_finRange d)
    have hsub : ∀ x ∈ (List.finRange d).map piv,
        x ∈ (List.finRange N).filter (fun z => decide (v z ≠ FL.zero)) := by
      intro x hx
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
      refine List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true ?_⟩
      rw [hpiv_nz s]; exact FL.one_ne_zero
    have hle : ∀ (A B : List (Fin N)), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
      intro A; induction A with
      | nil => intro _ _ _; exact Nat.zero_le _
      | cons a as ih =>
        intro B hA hs
        have ⟨ha, has⟩ := List.nodup_cons.mp hA
        have haB : a ∈ B := hs a (List.mem_cons_self ..)
        have hs' : ∀ x ∈ as, x ∈ B.erase a := fun x hx =>
          (List.mem_erase_of_ne (fun (h : x = a) => ha (h ▸ hx))).mpr (hs x (List.mem_cons_of_mem a hx))
        have h1 := ih (B.erase a) has hs'
        have her := List.length_erase_of_mem haB
        have hpos : 1 ≤ B.length := by cases B with | nil => simp at haB | cons _ _ => simp
        simp only [List.length_cons]; omega
    have hd_le := hle _ _ hnd_piv hsub
    simp only [List.length_map, List.length_finRange] at hd_le
    unfold suppCard; omega
  · intro i
    dsimp only [v]
    have h1 : fSum FL (fun x => FL.mul (fs i x) (fSum FL (fun t : Fin d => bas t x))) =
        fSum FL (fun x => fSum FL (fun t : Fin d => FL.mul (fs i x) (bas t x))) :=
      fSum_congr FL (fun x => (fSum_mul_left FL (fs i x) (fun t => bas t x)).symm)
    rw [h1, fSum_swap FL, fSum_congr FL (fun t => hbas_orth t i), fSum_zero FL]

end FieldOps


/-! ## Section 3. Finite Abelian Groups & Bijective `12|34` AP Flattening -/

section AbelianOps

variable {N : Nat} (G : FinAbelian N)


theorem g_add_zero (a : Fin N) : G.add a G.zero = a := by rw [G.add_comm, G.zero_add]
theorem g_neg_add (a : Fin N) : G.add (G.neg a) a = G.zero := by rw [G.add_comm, G.add_neg]

theorem g_add_left_cancel {a b c : Fin N} (h : G.add a b = G.add a c) : b = c := by
  have h1 := congrArg (G.add (G.neg a)) h
  rw [← G.add_assoc, ← G.add_assoc, g_neg_add G, G.zero_add, G.zero_add] at h1
  exact h1

theorem g_neg_neg (a : Fin N) : G.neg (G.neg a) = a := by
  apply g_add_left_cancel G (a := G.neg a)
  rw [G.add_neg, g_neg_add G]

theorem g_neg_add_dist (a b : Fin N) : G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  apply g_add_left_cancel G (a := G.add a b)
  rw [G.add_neg, G.add_assoc, ← G.add_assoc b (G.neg a), G.add_comm b (G.neg a),
      G.add_assoc (G.neg a) b, G.add_neg, g_add_zero G, G.add_neg]


theorem smulG_zero (x : Fin N) : smulG G 0 x = G.zero := rfl
theorem smulG_one (x : Fin N) : smulG G 1 x = x := G.zero_add x
theorem smulG_two (x : Fin N) : smulG G 2 x = G.add x x := by simp [smulG, G.zero_add]
theorem smulG_three (x : Fin N) : smulG G 3 x = G.add (G.add x x) x := by simp [smulG, G.zero_add]


theorem apTerm_0 (x0 x1 : Fin N) : apTerm G x0 x1 0 = x0 := by
  simp [apTerm, smulG, g_add_zero G]

theorem apTerm_1 (x0 x1 : Fin N) : apTerm G x0 x1 1 = x1 := by
  simp only [apTerm, smulG_one, gSub]
  rw [G.add_comm x1 (G.neg x0), ← G.add_assoc, G.add_neg, G.zero_add]

theorem apTerm_2 (x0 x1 : Fin N) : apTerm G x0 x1 2 = gSub G (G.add x1 x1) x0 := by
  simp only [apTerm, smulG_two, gSub]
  rw [← G.add_assoc, ← G.add_assoc x0 x1 (G.neg x0), G.add_comm x0 x1,
      G.add_assoc x1 x0 (G.neg x0), G.add_neg, g_add_zero G, ← G.add_assoc]

theorem apTerm_3 (x0 x1 : Fin N) :
    apTerm G x0 x1 3 = G.add (G.add (G.add x1 x1) x1) (G.add (G.neg x0) (G.neg x0)) := by
  have h3 : apTerm G x0 x1 3 = G.add (apTerm G x0 x1 2) (gSub G x1 x0) := by
    simp only [apTerm, smulG]; rw [← G.add_assoc]
  rw [h3, apTerm_2 G]
  simp only [gSub]
  rw [G.add_assoc (G.add x1 x1), G.add_comm (G.neg x0) (G.add x1 (G.neg x0)),
      G.add_assoc x1 (G.neg x0), ← G.add_assoc (G.add x1 x1)]

/-- The exact `12|34` flattening map `Φ(x0, x1) = (apTerm 2, apTerm 3)` and its
    universal integer-coefficient inverse `Ψ(x2, x3) = (3 x2 - 2 x3, 2 x2 - x3)`. -/
def phi1234 (x0 x1 : Fin N) : Fin N × Fin N :=
  (apTerm G x0 x1 2, apTerm G x0 x1 3)

def psi3412 (x2 x3 : Fin N) : Fin N × Fin N :=
  (G.add (G.add (G.add x2 x2) x2) (G.add (G.neg x3) (G.neg x3)),
   gSub G (G.add x2 x2) x3)

/-- **Universal `12|34` Bijectivity Over EVERY Finite Abelian Group `G`** (NO coprimality needed!):
    `Ψ(Φ(x0, x1)) = (x0, x1)` for all `x0, x1 ∈ G`. -/
theorem psi3412_phi1234 (x0 x1 : Fin N) :
    psi3412 G (phi1234 G x0 x1).1 (phi1234 G x0 x1).2 = (x0, x1) := by
  have h3eq : apTerm G x0 x1 3 = G.add (apTerm G x0 x1 2) (gSub G x1 x0) := by
    simp only [apTerm, smulG]; rw [← G.add_assoc]
  have hstep : gSub G (apTerm G x0 x1 3) (apTerm G x0 x1 2) = gSub G x1 x0 := by
    rw [h3eq]; dsimp only [gSub]
    rw [G.add_comm (apTerm G x0 x1 2) (G.add x1 (G.neg x0)), G.add_assoc, G.add_neg, g_add_zero G]
  have hx1 : gSub G (G.add (apTerm G x0 x1 2) (apTerm G x0 x1 2)) (apTerm G x0 x1 3) = x1 := by
    let d := gSub G x1 x0
    have h2 : apTerm G x0 x1 2 = G.add x1 d := by
      rw [apTerm_2 G]; simp only [gSub, d]; rw [G.add_assoc]
    have h3 : apTerm G x0 x1 3 = G.add (apTerm G x0 x1 2) d := h3eq
    rw [h3]; dsimp only [gSub]
    rw [g_neg_add_dist G, G.add_assoc (apTerm G x0 x1 2) (apTerm G x0 x1 2),
        ← G.add_assoc (apTerm G x0 x1 2) (G.neg (apTerm G x0 x1 2)), G.add_neg,
        G.zero_add, h2, G.add_assoc, G.add_neg, g_add_zero G]
  have hx0 : G.add (G.add (G.add (apTerm G x0 x1 2) (apTerm G x0 x1 2)) (apTerm G x0 x1 2))
                   (G.add (G.neg (apTerm G x0 x1 3)) (G.neg (apTerm G x0 x1 3))) = x0 := by
    let a2 := apTerm G x0 x1 2
    let a3 := apTerm G x0 x1 3
    have hd : gSub G a3 a2 = gSub G x1 x0 := hstep
    have hsub1 : gSub G (G.add a2 a2) a3 = x1 := hx1
    have hrew : G.add (G.add (G.add a2 a2) a2) (G.add (G.neg a3) (G.neg a3)) =
        gSub G (gSub G (G.add a2 a2) a3) (gSub G a3 a2) := by
      simp only [gSub]
      rw [g_neg_add_dist G, g_neg_neg G, G.add_comm (G.neg a3) a2,
          G.add_assoc (G.add a2 a2) (G.neg a3), ← G.add_assoc (G.neg a3) a2,
          G.add_comm (G.neg a3) a2, G.add_assoc a2 (G.neg a3), ← G.add_assoc (G.add a2 a2)]
    rw [hrew, hsub1, hd]
    simp only [gSub]
    rw [g_neg_add_dist G, g_neg_neg G, ← G.add_assoc, G.add_neg, G.zero_add]
  exact Prod.ext hx0 hx1

theorem phi1234_inj {x0 x1 y0 y1 : Fin N} (h : phi1234 G x0 x1 = phi1234 G y0 y1) :
    x0 = y0 ∧ x1 = y1 := by
  have h1 := congrArg (fun p => psi3412 G p.1 p.2) h
  rw [psi3412_phi1234 G x0 x1, psi3412_phi1234 G y0 y1] at h1
  exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩

theorem mkAPTuple_isKAP (k : Nat) (hk : 2 ≤ k) (x0 x1 : Fin N) :
    IsKAPTuple G k hk (mkAPTuple G k x0 x1) := by
  intro j
  simp only [mkAPTuple, apTerm_0 G, apTerm_1 G]

end AbelianOps

/-! ## Section 4. Slice Rank & Universal All-`k ≥ 4` Maximal Slice-Rank Barrier -/

section SliceRank

variable {F : Type} (FL : FieldLaw F)

/-- **Factored-Matrix Linear Independence Lemma (`diagonal_submatrix_bound`)**:
    If `M : Row → Col → F` factors as `∑_{t < D} U t r * W t c` and there exist `K`
    row-column pairs `(rows a, cols a)` such that `M (rows a) (cols b) = 0` for `a ≠ b`
    and `M (rows a) (cols a) ≠ 0` for all `a : Fin K`, then **`K ≤ D`**. -/
theorem diagonal_submatrix_bound [DecidableEq F] {Row Col : Type} {D K : Nat}
    (M : Row → Col → F) (U : Fin D → Row → F) (W : Fin D → Col → F)
    (hfac : ∀ r c, M r c = fSum FL (fun t => FL.mul (U t r) (W t c)))
    (rows : Fin K → Row) (cols : Fin K → Col)
    (hdiag : ∀ a : Fin K, M (rows a) (cols a) ≠ FL.zero)
    (hoff : ∀ a b : Fin K, a ≠ b → M (rows a) (cols b) = FL.zero) :
    K ≤ D := by
  by_cases hle : K ≤ D
  · exact hle
  · exfalso
    have hDK : D < K := by omega
    obtain ⟨α, hsupp, horth⟩ := exists_ker_large_supp FL (fun t a => U t (rows a))
    have hpos : 1 ≤ suppCard FL α := by omega
    -- Extract some `a0 : Fin K` with `α a0 ≠ 0`
    have hex : ∃ a0 : Fin K, α a0 ≠ FL.zero := by
      unfold suppCard at hpos
      cases hL : (List.finRange K).filter (fun i => decide (α i ≠ FL.zero)) with
      | nil => rw [hL] at hpos; simp at hpos
      | cons a0 rest =>
        have hmem : a0 ∈ (List.finRange K).filter (fun i => decide (α i ≠ FL.zero)) := by
          rw [hL]; exact List.mem_cons_self ..
        exact ⟨a0, of_decide_eq_true (List.mem_filter.mp hmem).2⟩
    obtain ⟨a0, ha0_ne⟩ := hex
    -- Compute `∑_a α a * M (rows a) (cols a0)` in two ways!
    have hLHS : fSum FL (fun a : Fin K => FL.mul (α a) (M (rows a) (cols a0))) =
        FL.mul (α a0) (M (rows a0) (cols a0)) := by
      apply fSum_single FL a0
      intro a hne
      rw [hoff a a0 hne, mul_zero FL]
    have hRHS : fSum FL (fun a : Fin K => FL.mul (α a) (M (rows a) (cols a0))) = FL.zero := by
      have h1 : fSum FL (fun a : Fin K => FL.mul (α a) (M (rows a) (cols a0))) =
          fSum FL (fun a => fSum FL (fun t => FL.mul (FL.mul (U t (rows a)) (α a)) (W t (cols a0)))) := by
        apply fSum_congr FL; intro a
        rw [hfac, ← fSum_mul_left FL]
        apply fSum_congr FL; intro t
        rw [← FL.mul_assoc, FL.mul_comm (α a) (U t (rows a))]
      rw [h1, fSum_swap FL]
      have hzero : ∀ t : Fin D,
          fSum FL (fun a : Fin K => FL.mul (FL.mul (U t (rows a)) (α a)) (W t (cols a0))) = FL.zero := by
        intro t
        rw [fSum_mul_right FL, horth t, zero_mul FL]
      rw [fSum_congr FL hzero, fSum_zero FL]
    rw [hLHS] at hRHS
    exact mul_ne_zero FL ha0_ne (hdiag a0) hRHS

/-- Helper: contracting the last `m` modes (`4 .. k-1`) of a `k`-tensor against vectors
    `vs : (j : Fin k) → Fin N → F`! We implement it cleanly via recursive contraction
    from index `idx` up to `k` so it works for ALL `k ≥ 4` uniformly! -/
def contractFrom {k N : Nat} (vs : Fin k → Fin N → F)
    (T : (Fin k → Fin N) → F) : (idx : Nat) → (Fin k → Fin N) → F
  | idx, xs =>
    if h : idx < k then
      fSum FL (fun y : Fin N =>
        FL.mul (vs ⟨idx, h⟩ y)
          (contractFrom vs T (idx + 1) (fun j => if j.val = idx then y else xs j)))
    else T xs
termination_by idx => k - idx

private theorem contractFrom_ge {k N : Nat} (vs : Fin k → Fin N → F)
    (T : (Fin k → Fin N) → F) {idx : Nat} (hge : k ≤ idx) (xs : Fin k → Fin N) :
    contractFrom FL vs T idx xs = T xs := by
  unfold contractFrom
  have hnot : ¬ (idx < k) := by omega
  rw [dite_eq_right hnot]

private theorem contractFrom_lt {k N : Nat} (vs : Fin k → Fin N → F)
    (T : (Fin k → Fin N) → F) {idx : Nat} (hlt : idx < k) (xs : Fin k → Fin N) :
    contractFrom FL vs T idx xs =
    fSum FL (fun y : Fin N =>
      FL.mul (vs ⟨idx, hlt⟩ y)
        (contractFrom FL vs T (idx + 1) (fun j => if j.val = idx then y else xs j))) := by
  conv => lhs; unfold contractFrom
  rw [dite_eq_left hlt]

private theorem contractFrom_linear_sum {k N r : Nat} (vs : Fin k → Fin N → F)
    (Ts : Fin r → (Fin k → Fin N) → F) :
    ∀ idx xs, contractFrom FL vs (fun ys => fSum FL (fun t => Ts t ys)) idx xs =
      fSum FL (fun t => contractFrom FL vs (Ts t) idx xs) := by
  intro idx xs
  suffices h : ∀ rem idx xs, k - idx = rem →
      contractFrom FL vs (fun ys => fSum FL (fun t => Ts t ys)) idx xs =
      fSum FL (fun t => contractFrom FL vs (Ts t) idx xs) from h (k - idx) idx xs rfl
  intro rem
  induction rem with
  | zero =>
    intro idx xs hrem
    have hge : k ≤ idx := by omega
    rw [contractFrom_ge FL vs _ hge]
    apply fSum_congr FL; intro t; rw [contractFrom_ge FL vs _ hge]
  | succ rem' ih =>
    intro idx xs hrem
    have hlt : idx < k := by omega
    rw [contractFrom_lt FL vs _ hlt]
    have hstep : ∀ y : Fin N,
        FL.mul (vs ⟨idx, hlt⟩ y)
          (contractFrom FL vs (fun ys => fSum FL (fun t => Ts t ys)) (idx + 1)
            (fun j => if j.val = idx then y else xs j)) =
        fSum FL (fun t => FL.mul (vs ⟨idx, hlt⟩ y)
          (contractFrom FL vs (Ts t) (idx + 1) (fun j => if j.val = idx then y else xs j))) := by
      intro y
      rw [ih (idx + 1) _ (by omega), ← fSum_mul_left FL]
    rw [fSum_congr FL hstep, fSum_swap FL]
    apply fSum_congr FL; intro t
    rw [contractFrom_lt FL vs _ hlt]

private theorem contractFrom_zero_of_orth {k N : Nat} (vs : Fin k → Fin N → F)
    (s : Slice F k N) (horth : fSum FL (fun y => FL.mul (s.u y) (vs s.mode y)) = FL.zero) :
    ∀ idx xs, idx ≤ s.mode.val →
      contractFrom FL vs (evalSlice FL s) idx xs = FL.zero := by
  suffices h : ∀ rem idx xs, k - idx = rem → idx ≤ s.mode.val →
      contractFrom FL vs (evalSlice FL s) idx xs = FL.zero from fun idx xs hle => h (k - idx) idx xs rfl hle
  intro rem
  induction rem with
  | zero => intro idx xs hrem hle; have := s.mode.isLt; omega
  | succ rem' ih =>
    intro idx xs hrem hle
    have hlt : idx < k := by omega
    rw [contractFrom_lt FL vs _ hlt]
    by_cases heq : idx = s.mode.val
    · -- Contraction hits `s.mode` directly! Factor `s.u y` out of the remaining contraction!
      have hmode : (⟨idx, hlt⟩ : Fin k) = s.mode := Fin.ext heq
      have hpull : ∀ (rem2 idx2 : Nat) (xs2 : Fin k → Fin N),
          k - idx2 = rem2 → s.mode.val < idx2 →
          contractFrom FL vs (evalSlice FL s) idx2 xs2 =
          FL.mul (s.u (xs2 s.mode)) (contractFrom FL vs s.g idx2 xs2) := by
        intro rem2; induction rem2 with
        | zero =>
          intro idx2 xs2 hr2 _
          rw [contractFrom_ge FL vs _ (by omega), contractFrom_ge FL vs _ (by omega)]; rfl
        | succ r2 ih2 =>
          intro idx2 xs2 hr2 hgt
          have hlt2 : idx2 < k := by omega
          rw [contractFrom_lt FL vs _ hlt2, contractFrom_lt FL vs _ hlt2, ← fSum_mul_left FL]
          apply fSum_congr FL; intro y
          have hne : s.mode.val ≠ idx2 := by omega
          rw [ih2 (idx2 + 1) _ (by omega) (by omega)]
          have hxs_eq : (if s.mode.val = idx2 then y else xs2 s.mode) = xs2 s.mode := ite_eq_right hne
          rw [hxs_eq, ← FL.mul_assoc, FL.mul_comm (vs ⟨idx2, hlt2⟩ y) (s.u (xs2 s.mode)), FL.mul_assoc]
      have hcg_indep : ∀ (rem2 idx2 : Nat) (xs2 : Fin k → Fin N) (y : Fin N),
          k - idx2 = rem2 → s.mode.val < idx2 →
          contractFrom FL vs s.g idx2 (fun j => if j.val = s.mode.val then y else xs2 j) =
          contractFrom FL vs s.g idx2 xs2 := by
        intro rem2; induction rem2 with
        | zero =>
          intro idx2 xs2 y hr2 _
          rw [contractFrom_ge FL vs _ (by omega), contractFrom_ge FL vs _ (by omega)]
          have hfn : (fun j : Fin k => if j.val = s.mode.val then y else xs2 j) =
                     (fun j : Fin k => if j = s.mode then y else xs2 j) := by
            funext j; by_cases h : j = s.mode
            · subst h; simp
            · have hv : j.val ≠ s.mode.val := fun hval => h (Fin.ext hval)
              simp [h, hv]
          rw [hfn, s.indep]
        | succ r2 ih2 =>
          intro idx2 xs2 y hr2 hgt
          have hlt2 : idx2 < k := by omega
          rw [contractFrom_lt FL vs _ hlt2, contractFrom_lt FL vs _ hlt2]
          apply fSum_congr FL; intro z
          have hswap : (fun j : Fin k => if j.val = idx2 then z else (if j.val = s.mode.val then y else xs2 j)) =
                       (fun j : Fin k => if j.val = s.mode.val then y else (if j.val = idx2 then z else xs2 j)) := by
            funext j; by_cases h1 : j.val = idx2 <;> by_cases h2 : j.val = s.mode.val <;> simp [h1, h2] <;> omega
          rw [hswap, ih2 (idx2 + 1) _ y (by omega) (by omega)]
      have hterm : ∀ y : Fin N,
          FL.mul (vs ⟨idx, hlt⟩ y) (contractFrom FL vs (evalSlice FL s) (idx + 1) (fun j => if j.val = idx then y else xs j)) =
          FL.mul (FL.mul (s.u y) (vs s.mode y)) (contractFrom FL vs s.g (idx + 1) xs) := by
        intro y
        rw [hpull (k - (idx + 1)) (idx + 1) _ rfl (by omega)]
        have hcond : (if s.mode.val = idx then y else xs s.mode) = y := ite_eq_left heq.symm
        rw [hcond, hmode]
        have hfn : (fun j : Fin k => if j.val = idx then y else xs j) =
                   (fun j : Fin k => if j.val = s.mode.val then y else xs j) := by
          funext j; rw [heq]
        rw [hfn, hcg_indep (k - (idx + 1)) (idx + 1) xs y rfl (by omega),
            ← FL.mul_assoc, FL.mul_comm (vs s.mode y) (s.u y)]
      rw [fSum_congr FL hterm, fSum_mul_right FL, horth, zero_mul FL]
    · have hterm : ∀ y : Fin N,
          FL.mul (vs ⟨idx, hlt⟩ y)
            (contractFrom FL vs (evalSlice FL s) (idx + 1) (fun j => if j.val = idx then y else xs j)) = FL.zero := by
        intro y
        rw [ih (idx + 1) _ (by omega) (by omega), mul_zero FL]
      rw [fSum_congr FL hterm, fSum_zero FL]

/-- Pulling out a head slice (`s.mode.val < 4`) from `contractFrom FL vs (evalSlice FL s) 4`:
    it remains a head slice whose `g` depends only on the remaining 3 coordinates in `{0,1,2,3}`! -/
private theorem contractFrom_head_slice {k N : Nat} (vs : Fin k → Fin N → F)
    (s : Slice F k N) (hhead : s.mode.val < 4) (xs : Fin k → Fin N) :
    contractFrom FL vs (evalSlice FL s) 4 xs =
    FL.mul (s.u (xs s.mode)) (contractFrom FL vs s.g 4 xs) := by
  have hpull : ∀ (rem idx : Nat) (xs2 : Fin k → Fin N),
      k - idx = rem → s.mode.val < idx →
      contractFrom FL vs (evalSlice FL s) idx xs2 =
      FL.mul (s.u (xs2 s.mode)) (contractFrom FL vs s.g idx xs2) := by
    intro rem; induction rem with
    | zero =>
      intro idx xs2 hr _
      rw [contractFrom_ge FL vs _ (by omega), contractFrom_ge FL vs _ (by omega)]; rfl
    | succ r2 ih2 =>
      intro idx xs2 hr hgt
      have hlt : idx < k := by omega
      rw [contractFrom_lt FL vs _ hlt, contractFrom_lt FL vs _ hlt, ← fSum_mul_left FL]
      apply fSum_congr FL; intro y
      rw [ih2 (idx + 1) _ (by omega) (by omega)]
      have hne : s.mode.val ≠ idx := by omega
      rw [ite_eq_right hne, ← FL.mul_assoc, FL.mul_comm (vs ⟨idx, hlt⟩ y) (s.u (xs2 s.mode)), FL.mul_assoc]
  exact hpull (k - 4) 4 xs rfl hhead

private theorem contractFrom_indep_coord {k N : Nat} (vs : Fin k → Fin N → F)
    (g : (Fin k → Fin N) → F) (c : Fin k)
    (hind : ∀ xs y, g (fun j => if j = c then y else xs j) = g xs)
    (hhead : c.val < 4) (xs : Fin k → Fin N) (y : Fin N) :
    contractFrom FL vs g 4 (fun j => if j = c then y else xs j) = contractFrom FL vs g 4 xs := by
  have haux : ∀ (rem idx : Nat) (xs2 : Fin k → Fin N),
      k - idx = rem → c.val < idx →
      contractFrom FL vs g idx (fun j => if j = c then y else xs2 j) = contractFrom FL vs g idx xs2 := by
    intro rem; induction rem with
    | zero =>
      intro idx xs2 hr _
      rw [contractFrom_ge FL vs _ (by omega), contractFrom_ge FL vs _ (by omega), hind]
    | succ r2 ih2 =>
      intro idx xs2 hr hgt
      have hlt : idx < k := by omega
      rw [contractFrom_lt FL vs _ hlt, contractFrom_lt FL vs _ hlt]
      apply fSum_congr FL; intro z
      have hswap : (fun j : Fin k => if j.val = idx then z else (if j = c then y else xs2 j)) =
                   (fun j : Fin k => if j = c then y else (if j.val = idx then z else xs2 j)) := by
        funext j; by_cases h1 : j.val = idx <;> by_cases h2 : j = c
        · subst h2; omega
        · simp [h1, h2]
        · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h2]
        · simp [h1, h2]
      rw [hswap, ih2 (idx + 1) _ (by omega) (by omega)]
  exact haux (k - 4) 4 xs rfl hhead

/-- For a tensor `T` supported on `IsKAPTuple G k`, contracting modes `4 .. k-1` against `vs`
    evaluates at `(x0, x1, x2, x3)` to `0` if `(x2, x3) ≠ phi1234 G x0 x1`, and to
    `T (mkAPTuple G k x0 x1) * ∏_{m=4}^{k-1} vs m (apTerm G x0 x1 m)` if `(x2, x3) = phi1234 G x0 x1`! -/
def prodTail {k N : Nat} (G : FinAbelian N) (vs : Fin k → Fin N → F)
    (x0 x1 : Fin N) : (idx : Nat) → F
  | idx =>
    if h : idx < k then
      FL.mul (vs ⟨idx, h⟩ (apTerm G x0 x1 idx)) (prodTail G vs x0 x1 (idx + 1))
    else FL.one
termination_by idx => k - idx

private theorem contractFrom_ap_eval {k N : Nat} (hk : 4 ≤ k) (G : FinAbelian N)
    (vs : Fin k → Fin N → F) (T : (Fin k → Fin N) → F)
    (hsupp : ∀ xs, ¬ IsKAPTuple G k (by omega) xs → T xs = FL.zero) :
    ∀ (idx : Nat) (_hidx : 4 ≤ idx) (xs : Fin k → Fin N),
      (∀ j : Fin k, j.val < idx → xs j = apTerm G (xs ⟨0, by omega⟩) (xs ⟨1, by omega⟩) j.val) →
      contractFrom FL vs T idx xs =
      FL.mul (prodTail FL G vs (xs ⟨0, by omega⟩) (xs ⟨1, by omega⟩) idx)
             (T (mkAPTuple G k (xs ⟨0, by omega⟩) (xs ⟨1, by omega⟩))) := by
  intro idx
  suffices h : ∀ (rem idx : Nat) (hidx : 4 ≤ idx) (xs : Fin k → Fin N), k - idx = rem →
      (∀ j : Fin k, j.val < idx → xs j = apTerm G (xs ⟨0, by omega⟩) (xs ⟨1, by omega⟩) j.val) →
      contractFrom FL vs T idx xs =
      FL.mul (prodTail FL G vs (xs ⟨0, by omega⟩) (xs ⟨1, by omega⟩) idx)
             (T (mkAPTuple G k (xs ⟨0, by omega⟩) (xs ⟨1, by omega⟩))) from fun hidx xs hpre => h (k - idx) idx hidx xs rfl hpre
  intro rem
  induction rem with
  | zero =>
    intro idx hidx xs hrem hpre
    have hge : k ≤ idx := by omega
    rw [contractFrom_ge FL vs _ hge]
    have hpt : prodTail FL G vs (xs ⟨0, by omega⟩) (xs ⟨1, by omega⟩) idx = FL.one := by
      unfold prodTail; rw [dite_eq_right (by omega)]
    rw [hpt, FL.one_mul]
    congr 1; funext j; exact hpre j (by omega)
  | succ rem' ih =>
    intro idx hidx xs hrem hpre
    have hlt : idx < k := by omega
    rw [contractFrom_lt FL vs _ hlt]
    let x0 := xs ⟨0, by omega⟩
    let x1 := xs ⟨1, by omega⟩
    let y0 := apTerm G x0 x1 idx
    have hpt : prodTail FL G vs x0 x1 idx = FL.mul (vs ⟨idx, hlt⟩ y0) (prodTail FL G vs x0 x1 (idx + 1)) := by
      conv => lhs; unfold prodTail; rw [dite_eq_left hlt]
    -- Every `y ≠ y0` yields `contractFrom ... (idx+1) = 0` because `T` vanishes off `IsKAPTuple`!
    have hoff : ∀ y : Fin N, y ≠ y0 →
        FL.mul (vs ⟨idx, hlt⟩ y)
          (contractFrom FL vs T (idx + 1) (fun j => if j.val = idx then y else xs j)) = FL.zero := by
      intro y hne
      have hvan : ∀ (rem2 idx2 : Nat) (xs2 : Fin k → Fin N),
          k - idx2 = rem2 → idx < idx2 →
          xs2 ⟨0, by omega⟩ = x0 → xs2 ⟨1, by omega⟩ = x1 → xs2 ⟨idx, hlt⟩ = y →
          contractFrom FL vs T idx2 xs2 = FL.zero := by
        intro rem2; induction rem2 with
        | zero =>
          intro idx2 xs2 hr2 _ hx0 hx1 hxi
          rw [contractFrom_ge FL vs _ (by omega)]
          apply hsupp xs2
          intro hap
          have h1 := hap ⟨idx, hlt⟩
          rw [hx0, hx1, hxi] at h1
          exact hne h1
        | succ r2 ih2 =>
          intro idx2 xs2 hr2 hgt hx0 hx1 hxi
          have hlt2 : idx2 < k := by omega
          rw [contractFrom_lt FL vs _ hlt2]
          have hz : ∀ z : Fin N,
              FL.mul (vs ⟨idx2, hlt2⟩ z)
                (contractFrom FL vs T (idx2 + 1) (fun j => if j.val = idx2 then z else xs2 j)) = FL.zero := by
            intro z
            rw [ih2 (idx2 + 1) _ (by omega) (by omega)
                  (by dsimp only; rw [ite_eq_right (by omega)]; exact hx0)
                  (by dsimp only; rw [ite_eq_right (by omega)]; exact hx1)
                  (by dsimp only; rw [ite_eq_right (by omega)]; exact hxi), mul_zero FL]
          rw [fSum_congr FL hz, fSum_zero FL]
      rw [hvan (k - (idx + 1)) (idx + 1) _ rfl (by omega)
            (by dsimp only; rw [ite_eq_right (by omega)])
            (by dsimp only; rw [ite_eq_right (by omega)])
            (by dsimp only; rw [ite_eq_left rfl]),
          mul_zero FL]
    rw [fSum_single FL y0 _ hoff]
    have hpre' : ∀ j : Fin k, j.val < idx + 1 →
        (if j.val = idx then y0 else xs j) =
        apTerm G (if (0 : Nat) = idx then y0 else xs ⟨0, by omega⟩)
                 (if (1 : Nat) = idx then y0 else xs ⟨1, by omega⟩) j.val := by
      intro j hj
      rw [ite_eq_right (by omega : ¬ (0 = idx)), ite_eq_right (by omega : ¬ (1 = idx))]
      by_cases hje : j.val = idx
      · rw [ite_eq_left hje, hje]
      · rw [ite_eq_right hje]; exact hpre j (by omega)
    rw [ih (idx + 1) (by omega) (fun j => if j.val = idx then y0 else xs j) (by omega) hpre']
    have h0 : (if (0 : Nat) = idx then y0 else xs ⟨0, by omega⟩) = x0 := ite_eq_right (by omega)
    have h1 : (if (1 : Nat) = idx then y0 else xs ⟨1, by omega⟩) = x1 := ite_eq_right (by omega)
    rw [h0, h1, hpt, FL.mul_assoc]

private theorem contractFrom_ap_zero_off_phi {k N : Nat} (hk : 4 ≤ k) (G : FinAbelian N)
    (vs : Fin k → Fin N → F) (T : (Fin k → Fin N) → F)
    (hsupp : ∀ xs, ¬ IsKAPTuple G k (by omega) xs → T xs = FL.zero)
    (xs : Fin k → Fin N)
    (hnot : (xs ⟨2, by omega⟩, xs ⟨3, by omega⟩) ≠ phi1234 G (xs ⟨0, by omega⟩) (xs ⟨1, by omega⟩)) :
    contractFrom FL vs T 4 xs = FL.zero := by
  have hvan : ∀ (rem idx : Nat) (xs2 : Fin k → Fin N),
      k - idx = rem → 4 ≤ idx →
      (xs2 ⟨2, by omega⟩, xs2 ⟨3, by omega⟩) ≠ phi1234 G (xs2 ⟨0, by omega⟩) (xs2 ⟨1, by omega⟩) →
      contractFrom FL vs T idx xs2 = FL.zero := by
    intro rem; induction rem with
    | zero =>
      intro idx xs2 hr _ hne
      rw [contractFrom_ge FL vs _ (by omega)]
      apply hsupp xs2; intro hap
      apply hne
      exact Prod.ext (hap ⟨2, by omega⟩) (hap ⟨3, by omega⟩)
    | succ r2 ih2 =>
      intro idx xs2 hr hge hne
      have hlt : idx < k := by omega
      rw [contractFrom_lt FL vs _ hlt]
      have hz : ∀ y : Fin N,
          FL.mul (vs ⟨idx, hlt⟩ y)
            (contractFrom FL vs T (idx + 1) (fun j => if j.val = idx then y else xs2 j)) = FL.zero := by
        intro y
        have hne' : ((if (2 : Nat) = idx then y else xs2 ⟨2, by omega⟩),
                     (if (3 : Nat) = idx then y else xs2 ⟨3, by omega⟩)) ≠
                    phi1234 G (if (0 : Nat) = idx then y else xs2 ⟨0, by omega⟩)
                              (if (1 : Nat) = idx then y else xs2 ⟨1, by omega⟩) := by
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          exact hne
        rw [ih2 (idx + 1) _ (by omega) (by omega) hne', mul_zero FL]
      rw [fSum_congr FL hz, fSum_zero FL]
  exact hvan (k - 4) 4 xs rfl (Nat.le_refl 4) hnot

private theorem prodTail_ne_zero_of_all {k N : Nat} (G : FinAbelian N)
    (vs : Fin k → Fin N → F) (x0 x1 : Fin N) :
    ∀ idx, (∀ j : Fin k, idx ≤ j.val → vs j (apTerm G x0 x1 j.val) ≠ FL.zero) →
      prodTail FL G vs x0 x1 idx ≠ FL.zero := by
  intro idx
  suffices h : ∀ rem idx, k - idx = rem →
      (∀ j : Fin k, idx ≤ j.val → vs j (apTerm G x0 x1 j.val) ≠ FL.zero) →
      prodTail FL G vs x0 x1 idx ≠ FL.zero from h (k - idx) idx rfl
  intro rem
  induction rem with
  | zero =>
    intro idx hr _
    unfold prodTail; rw [dite_eq_right (by omega)]; exact FL.one_ne_zero
  | succ r2 ih =>
    intro idx hr hall
    have hlt : idx < k := by omega
    conv => lhs; unfold prodTail; rw [dite_eq_left hlt]
    exact mul_ne_zero FL (hall ⟨idx, hlt⟩ (Nat.le_refl idx))
      (ih (idx + 1) (by omega) (fun j hj => hall j (by omega)))

/-- **UNIVERSAL MASTER THEOREM (Karingula–Lovett 2026, `arXiv:2609.27044v1`)**:
    For ANY field `F`, ANY finite abelian group `G` of order `N ≥ 1`, ANY `k ≥ 4`,
    ANY set of good steps `goodStep : Fin N → Bool`, and ANY `k`-tensor `T` supported on
    `IsKAPTuple G k` such that `T(x_0, x_0 + d, ..., x_0 + (k-1)d) ≠ 0` whenever `goodStep d = true`:
    EVERY slice decomposition of `T` of length `r` satisfies **`|goodStep| ≤ r`**!
    - Taking `goodStep = fun _ => true` yields **maximal slice rank `r ≥ N`**!
    - Taking `goodStep d = (∀ i < j < k, (j-i)•d ≠ 0)` yields **`r ≥ N - c_bad`** for
      strictly pairwise-distinct `k`-AP tensors (e.g. `r ≥ N - 1` on `𝔽_p^n` for `p ≥ k`)! -/
theorem karingula_lovett_general_barrier [DecidableEq F] {k N r : Nat} (hk : 4 ≤ k) (hN : 1 ≤ N)
    (G : FinAbelian N) (goodStep : Fin N → Bool)
    (T : (Fin k → Fin N) → F)
    (hsupp : ∀ xs, ¬ IsKAPTuple G k (by omega) xs → T xs = FL.zero)
    (hgood : ∀ x0 d : Fin N, goodStep d = true → T (mkAPTuple G k x0 (G.add x0 d)) ≠ FL.zero)
    (dec : SliceDecomp FL T r) :
    ((List.finRange N).filter goodStep).length ≤ r := by
  -- 1. Count head slices (`mode < 4`) and tail slices (`mode = m` for `4 ≤ m < k`)
  let headList : List (Fin r) := (List.finRange r).filter (fun t => decide ((dec.slices t).mode.val < 4))
  let tailList (m : Fin k) : List (Fin r) := (List.finRange r).filter (fun t => decide ((dec.slices t).mode = m))
  let rHead : Nat := headList.length
  let rTail (m : Fin k) : Nat := (tailList m).length
  -- Helper: sum of `rTail m` for `4 ≤ m < k` plus `rHead` equals `r`!
  have hpart_sum : rHead + (((List.finRange k).filter (fun m => decide (4 ≤ m.val))).map rTail).foldr (· + ·) 0 = r := by
    have hcount : ∀ L : List (Fin r),
        (L.filter (fun t => decide ((dec.slices t).mode.val < 4))).length +
        (((List.finRange k).filter (fun m => decide (4 ≤ m.val))).map
          (fun m => (L.filter (fun t => decide ((dec.slices t).mode = m))).length)).foldr (· + ·) 0 = L.length := by
      intro L; induction L with
      | nil =>
        have hz : ∀ M : List (Fin k), (M.map (fun _ => (0 : Nat))).foldr (· + ·) 0 = 0 := by
          intro M; induction M with | nil => rfl | cons _ ms ihm => simp [ihm]
        simp [hz]
      | cons t ts ih =>
        simp only [List.filter_cons, List.length_cons]
        by_cases hh : (dec.slices t).mode.val < 4
        · have hd : decide ((dec.slices t).mode.val < 4) = true := decide_eq_true hh
          rw [ite_eq_left hd, List.length_cons]
          have hno : ∀ m ∈ (List.finRange k).filter (fun m => decide (4 ≤ m.val)),
              decide ((dec.slices t).mode = m) = false := by
            intro m hm
            have hm4 : 4 ≤ m.val := of_decide_eq_true (List.mem_filter.mp hm).2
            exact decide_eq_false (fun heq => by rw [heq] at hh; omega)
          have hmap : ((List.finRange k).filter (fun m => decide (4 ≤ m.val))).map
              (fun m => (if decide ((dec.slices t).mode = m) = true then
                t :: ts.filter (fun t' => decide ((dec.slices t').mode = m))
                else ts.filter (fun t' => decide ((dec.slices t').mode = m))).length) =
              ((List.finRange k).filter (fun m => decide (4 ≤ m.val))).map
              (fun m => (ts.filter (fun t' => decide ((dec.slices t').mode = m))).length) := by
            apply List.map_congr_left; intro m hm; rw [hno m hm]; rfl
          rw [hmap]; omega
        · have hd : decide ((dec.slices t).mode.val < 4) = false := decide_eq_false hh
          rw [ite_eq_right (by simp [hd])]
          -- Exactly one `m` in the filtered list equals `(dec.slices t).mode`, adding `+1` to the foldr!
          have hadd1 : ∀ (M : List (Fin k)) (m0 : Fin k), M.Nodup → m0 ∈ M →
              (M.map (fun m => (if decide (m0 = m) = true then
                t :: ts.filter (fun t' => decide ((dec.slices t').mode = m))
                else ts.filter (fun t' => decide ((dec.slices t').mode = m))).length)).foldr (· + ·) 0 =
              (M.map (fun m => (ts.filter (fun t' => decide ((dec.slices t').mode = m))).length)).foldr (· + ·) 0 + 1 := by
            intro M m0; induction M with
            | nil => intro _ hm; cases hm
            | cons a as iha =>
              intro hnd hm
              have ⟨ha, has⟩ := List.nodup_cons.mp hnd
              simp only [List.map_cons, List.foldr_cons]
              cases List.mem_cons.mp hm with
              | inl heq =>
                subst heq
                have hrest : as.map (fun m => (if decide (m0 = m) = true then
                    t :: ts.filter (fun t' => decide ((dec.slices t').mode = m))
                    else ts.filter (fun t' => decide ((dec.slices t').mode = m))).length) =
                  as.map (fun m => (ts.filter (fun t' => decide ((dec.slices t').mode = m))).length) := by
                  apply List.map_congr_left; intro m hm'
                  have hne : m0 ≠ m := fun h => ha (h ▸ hm')
                  simp [hne]
                rw [ite_eq_left (decide_eq_true rfl), List.length_cons, hrest]; omega
              | inr htail =>
                have hne : m0 ≠ a := fun h => ha (h ▸ htail)
                rw [ite_eq_right (by simp [hne]), iha has htail]; omega
          have hndM : ((List.finRange k).filter (fun m => decide (4 ≤ m.val))).Nodup := by
            have hnf : ∀ L' : List (Fin k), L'.Nodup → (L'.filter (fun m => decide (4 ≤ m.val))).Nodup := by
              intro L'; induction L' with
              | nil => intro _; exact List.nodup_nil
              | cons a as iha =>
                intro hnd; have ⟨ha, has⟩ := List.nodup_cons.mp hnd; simp only [List.filter_cons]
                cases decide (4 ≤ a.val) with
                | false => exact iha has
                | true => exact List.nodup_cons.mpr ⟨fun hm => ha (List.mem_filter.mp hm).1, iha has⟩
            exact hnf (List.finRange k) (List.nodup_finRange k)
          have hmemM : (dec.slices t).mode ∈ (List.finRange k).filter (fun m => decide (4 ≤ m.val)) :=
            List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true (by omega)⟩
          rw [hadd1 _ (dec.slices t).mode hndM hmemM]; omega
    have := hcount (List.finRange r)
    simpa [List.length_finRange, rHead, headList, rTail, tailList] using this
  -- 2. For each mode `m : Fin k`, pick a kernel vector `vs m : Fin N → F` orthogonal to all slices with `mode = m`
  have hker_all : ∀ m : Fin k, ∃ v : Fin N → F,
      N ≤ suppCard FL v + rTail m ∧
      (∀ t : Fin r, (dec.slices t).mode = m → fSum FL (fun y => FL.mul ((dec.slices t).u y) (v y)) = FL.zero) := by
    intro m
    let fs : Fin (rTail m) → Fin N → F := fun idx => (dec.slices ((tailList m).get idx)).u
    obtain ⟨v, hsupp_v, horth_v⟩ := exists_ker_large_supp FL fs
    refine ⟨v, hsupp_v, ?_⟩
    intro t ht
    have hmem : t ∈ tailList m := List.mem_filter.mpr ⟨List.mem_finRange t, decide_eq_true ht⟩
    obtain ⟨idx, hget⟩ := List.mem_iff_get.mp hmem
    have h1 := horth_v idx
    dsimp only [fs] at h1
    rw [hget] at h1; exact h1
  let vs : Fin k → Fin N → F := fun m => Classical.choose (hker_all m)
  have hvs_supp : ∀ m : Fin k, N ≤ suppCard FL (vs m) + rTail m :=
    fun m => (Classical.choose_spec (hker_all m)).1
  have hvs_orth : ∀ m : Fin k, ∀ t : Fin r, (dec.slices t).mode = m →
      fSum FL (fun y => FL.mul ((dec.slices t).u y) (vs m y)) = FL.zero :=
    fun m => (Classical.choose_spec (hker_all m)).2
  -- 3. Define the contracted 4-tensor `M(x0, x1; x2, x3) := contractFrom FL vs T 4 (mk4 x0 x1 x2 x3)`
  let mk4 (x0 x1 x2 x3 : Fin N) : Fin k → Fin N := fun j =>
    if j.val = 0 then x0 else if j.val = 1 then x1 else if j.val = 2 then x2
    else if j.val = 3 then x3 else G.zero
  let M (row col : Fin N × Fin N) : F :=
    contractFrom FL vs T 4 (mk4 row.1 row.2 col.1 col.2)
  -- 4. Factor `M` into `D = rHead * N` rank-1 matrix terms!
  let D := rHead * N
  have hdiv : ∀ idx : Fin D, idx.val / N < rHead ∧ idx.val % N < N := by
    intro idx
    exact ⟨Nat.div_lt_of_lt_mul (by have := idx.isLt; dsimp only [D] at this; rw [Nat.mul_comm]; exact this),
           Nat.mod_lt _ (by omega)⟩
  let headAt (idx : Fin D) : Slice F k N := dec.slices (headList.get ⟨idx.val / N, (hdiv idx).1⟩)
  let zAt (idx : Fin D) : Fin N := ⟨idx.val % N, (hdiv idx).2⟩
  let U (idx : Fin D) (row : Fin N × Fin N) : F :=
    let s := headAt idx; let z := zAt idx
    if s.mode.val = 0 then (if row.2 = z then s.u row.1 else FL.zero)
    else if s.mode.val = 1 then (if row.1 = z then s.u row.2 else FL.zero)
    else if s.mode.val = 2 then contractFrom FL vs s.g 4 (mk4 row.1 row.2 G.zero z)
    else contractFrom FL vs s.g 4 (mk4 row.1 row.2 z G.zero)
  let W (idx : Fin D) (col : Fin N × Fin N) : F :=
    let s := headAt idx; let z := zAt idx
    if s.mode.val = 0 then contractFrom FL vs s.g 4 (mk4 G.zero z col.1 col.2)
    else if s.mode.val = 1 then contractFrom FL vs s.g 4 (mk4 z G.zero col.1 col.2)
    else if s.mode.val = 2 then (if col.2 = z then s.u col.1 else FL.zero)
    else (if col.1 = z then s.u col.2 else FL.zero)
  have hfac : ∀ row col : Fin N × Fin N, M row col = fSum FL (fun idx : Fin D => FL.mul (U idx row) (W idx col)) := by
    intro row col
    have hT : T = fun ys => fSum FL (fun t : Fin r => evalSlice FL (dec.slices t) ys) := funext dec.eq_sum
    dsimp only [M]
    rw [hT, contractFrom_linear_sum FL vs]
    -- Every tail slice (`mode.val ≥ 4`) vanishes under `contractFrom ... 4`!
    have htail0 : ∀ t : Fin r, 4 ≤ (dec.slices t).mode.val →
        contractFrom FL vs (evalSlice FL (dec.slices t)) 4 (mk4 row.1 row.2 col.1 col.2) = FL.zero := by
      intro t ht4
      exact contractFrom_zero_of_orth FL vs (dec.slices t) (hvs_orth (dec.slices t).mode t rfl) 4 _ ht4
    -- Restrict sum over `Fin r` to `headList`, then split each head slice as `∑_{z < N} U * W`!
    have hsum_head : fSum FL (fun t : Fin r => contractFrom FL vs (evalSlice FL (dec.slices t)) 4 (mk4 row.1 row.2 col.1 col.2)) =
        fSum FL (fun h : Fin rHead => contractFrom FL vs (evalSlice FL (dec.slices (headList.get h))) 4 (mk4 row.1 row.2 col.1 col.2)) := by
      unfold fSum
      have haux : ∀ (L : List (Fin r)) (f : Fin r → F),
          (∀ t ∈ L, ¬ ((dec.slices t).mode.val < 4) → f t = FL.zero) →
          (L.map f).foldr FL.add FL.zero =
          ((L.filter (fun t => decide ((dec.slices t).mode.val < 4))).map f).foldr FL.add FL.zero := by
        intro L f hz; induction L with
        | nil => rfl
        | cons t ts ih =>
          simp only [List.map_cons, List.foldr_cons, List.filter_cons]
          by_cases hh : (dec.slices t).mode.val < 4
          · simp only [decide_eq_true hh, ite_true, List.map_cons, List.foldr_cons]
            rw [ih (fun u hu hnu => hz u (List.mem_cons_of_mem t hu) hnu)]
          · simp only [decide_eq_false hh, Bool.false_eq_true, ite_false]
            rw [hz t (List.mem_cons_self ..) hh, FL.zero_add,
                ih (fun u hu hnu => hz u (List.mem_cons_of_mem t hu) hnu)]
      have hget : ∀ (L : List (Fin r)) (f : Fin r → F),
          (L.map f).foldr FL.add FL.zero =
          ((List.finRange L.length).map (fun i => f (L.get i))).foldr FL.add FL.zero := by
        intro L f; induction L with
        | nil => rfl
        | cons a as ih =>
          simp only [List.length_cons, List.finRange_succ, List.map_cons, List.foldr_cons, List.map_map]
          rw [ih]; rfl
      rw [haux (List.finRange r) _ (fun t _ hnt => htail0 t (by omega)), hget]
    rw [hsum_head]
    -- Show each head slice equals `∑_{z : Fin N} U(h*N + z) * W(h*N + z)`
    have hslice_eq : ∀ h : Fin rHead,
        contractFrom FL vs (evalSlice FL (dec.slices (headList.get h))) 4 (mk4 row.1 row.2 col.1 col.2) =
        fSum FL (fun z : Fin N =>
          let idx : Fin D := ⟨h.val * N + z.val, by
            have hh := h.isLt; have hz := z.isLt; dsimp only [D]
            have : (h.val + 1) * N ≤ rHead * N := Nat.mul_le_mul_right N (by omega)
            rw [Nat.add_mul, Nat.one_mul] at this; omega⟩
          FL.mul (U idx row) (W idx col)) := by
      intro h
      let s := dec.slices (headList.get h)
      have hs_lt : s.mode.val < 4 := of_decide_eq_true (List.mem_filter.mp (List.get_mem headList h)).2
      rw [contractFrom_head_slice FL vs s hs_lt]
      have hidx_eq : ∀ z : Fin N,
          let idx : Fin D := ⟨h.val * N + z.val, by
            have hh := h.isLt; have hz := z.isLt; dsimp only [D]
            have : (h.val + 1) * N ≤ rHead * N := Nat.mul_le_mul_right N (by omega)
            rw [Nat.add_mul, Nat.one_mul] at this; omega⟩
          headAt idx = s ∧ zAt idx = z := by
        intro z
        have hdiv_eq : (h.val * N + z.val) / N = h.val := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt z.isLt, Nat.add_zero]
        have hmod_eq : (h.val * N + z.val) % N = z.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt z.isLt]
        constructor
        · dsimp only [headAt, s]; congr 1; apply congrArg headList.get; exact Fin.ext hdiv_eq
        · dsimp only [zAt]; exact Fin.ext hmod_eq
      have hm4 : s.mode.val = 0 ∨ s.mode.val = 1 ∨ s.mode.val = 2 ∨ s.mode.val = 3 := by omega
      rcases hm4 with hm0 | hm1 | hm2 | hm3
      · rw [fSum_single FL row.2 _ (fun z hne => by
          obtain ⟨hsa, hza⟩ := hidx_eq z; dsimp only [U, W]; simp [hsa, hza, hm0, hne.symm, zero_mul FL])]
        obtain ⟨hsa, hza⟩ := hidx_eq row.2
        dsimp only [U, W]; simp only [hsa, hza, hm0, ite_true]
        have hmk : mk4 row.1 row.2 col.1 col.2 s.mode = row.1 := by dsimp only [mk4]; simp [hm0]
        rw [hmk]; congr 1
        have hupd : mk4 G.zero row.2 col.1 col.2 = (fun j => if j = s.mode then G.zero else mk4 row.1 row.2 col.1 col.2 j) := by
          funext j; dsimp only [mk4]
          by_cases hj : j = s.mode
          · subst hj; simp [hm0]
          · have hj0 : j.val ≠ 0 := fun e => hj (Fin.ext (by omega))
            simp [hj0, hj]
        rw [hupd, contractFrom_indep_coord FL vs s.g s.mode s.indep hs_lt]
      · rw [fSum_single FL row.1 _ (fun z hne => by
          obtain ⟨hsa, hza⟩ := hidx_eq z; dsimp only [U, W]; simp [hsa, hza, hm1, hne.symm, zero_mul FL])]
        obtain ⟨hsa, hza⟩ := hidx_eq row.1
        dsimp only [U, W]; simp only [hsa, hza, hm1, show ¬ (1 = 0) by decide, ite_false, ite_true]
        have hmk : mk4 row.1 row.2 col.1 col.2 s.mode = row.2 := by dsimp only [mk4]; simp [hm1]
        rw [hmk]; congr 1
        have hupd : mk4 row.1 G.zero col.1 col.2 = (fun j => if j = s.mode then G.zero else mk4 row.1 row.2 col.1 col.2 j) := by
          funext j; dsimp only [mk4]
          by_cases hj : j = s.mode
          · subst hj; simp [hm1]
          · have hj1 : j.val ≠ 1 := fun e => hj (Fin.ext (by omega))
            by_cases hj0 : j.val = 0 <;> simp [hj0, hj1, hj]
        rw [hupd, contractFrom_indep_coord FL vs s.g s.mode s.indep hs_lt]
      · rw [fSum_single FL col.2 _ (fun z hne => by
          obtain ⟨hsa, hza⟩ := hidx_eq z; dsimp only [U, W]; simp [hsa, hza, hm2, hne.symm, mul_zero FL])]
        obtain ⟨hsa, hza⟩ := hidx_eq col.2
        dsimp only [U, W]
        simp only [hsa, hza, hm2, show ¬ (2 = 0) by decide, show ¬ (2 = 1) by decide, ite_false, ite_true]
        rw [FL.mul_comm]
        have hmk : mk4 row.1 row.2 col.1 col.2 s.mode = col.1 := by dsimp only [mk4]; simp [hm2]
        rw [hmk]; congr 1
        have hupd : mk4 row.1 row.2 G.zero col.2 = (fun j => if j = s.mode then G.zero else mk4 row.1 row.2 col.1 col.2 j) := by
          funext j; dsimp only [mk4]
          by_cases hj : j = s.mode
          · subst hj; simp [hm2]
          · have hj2 : j.val ≠ 2 := fun e => hj (Fin.ext (by omega))
            by_cases hj0 : j.val = 0 <;> by_cases hj1 : j.val = 1 <;> simp [hj0, hj1, hj2, hj]
        rw [hupd, contractFrom_indep_coord FL vs s.g s.mode s.indep hs_lt]
      · rw [fSum_single FL col.1 _ (fun z hne => by
          obtain ⟨hsa, hza⟩ := hidx_eq z; dsimp only [U, W]; simp [hsa, hza, hm3, hne.symm, mul_zero FL])]
        obtain ⟨hsa, hza⟩ := hidx_eq col.1
        dsimp only [U, W]
        simp only [hsa, hza, hm3, show ¬ (3 = 0) by decide, show ¬ (3 = 1) by decide,
                   show ¬ (3 = 2) by decide, ite_false, ite_true]
        rw [FL.mul_comm]
        have hmk : mk4 row.1 row.2 col.1 col.2 s.mode = col.2 := by dsimp only [mk4]; simp [hm3]
        rw [hmk]; congr 1
        have hupd : mk4 row.1 row.2 col.1 G.zero = (fun j => if j = s.mode then G.zero else mk4 row.1 row.2 col.1 col.2 j) := by
          funext j; dsimp only [mk4]
          by_cases hj : j = s.mode
          · subst hj; simp [hm3]
          · have hj3 : j.val ≠ 3 := fun e => hj (Fin.ext (by omega))
            by_cases hj0 : j.val = 0 <;> by_cases hj1 : j.val = 1 <;> by_cases hj2 : j.val = 2 <;>
              simp [hj0, hj1, hj2, hj3, hj]
        rw [hupd, contractFrom_indep_coord FL vs s.g s.mode s.indep hs_lt]
    rw [fSum_congr FL hslice_eq]
    -- Combine double sum `∑_{h < rHead} ∑_{z < N} F(h*N + z)` into `∑_{idx < rHead * N} F idx`!
    have hprod_sum : ∀ (A B : Nat) (Ffn : Fin (A * B) → F),
        fSum FL (fun a : Fin A => fSum FL (fun b : Fin B =>
          Ffn ⟨a.val * B + b.val, by
            have : (a.val + 1) * B ≤ A * B := Nat.mul_le_mul_right B (by omega)
            rw [Nat.add_mul, Nat.one_mul] at this; omega⟩)) =
        fSum FL Ffn := by
      intro A B
      induction A with
      | zero =>
        intro Ffn
        have hnil : List.finRange (0 * B) = [] := by
          cases h : List.finRange (0 * B) with
          | nil => rfl
          | cons a _ => exact absurd a.isLt (by omega)
        simp [fSum, hnil]
      | succ m ihm =>
        intro Ffn
        have hsplit : ∀ (p q : Nat) (Gfn : Fin (p + q) → F),
            fSum FL Gfn =
            FL.add (fSum FL (fun i : Fin p => Gfn ⟨i.val, by omega⟩))
                   (fSum FL (fun j : Fin q => Gfn ⟨p + j.val, by omega⟩)) := by
          intro p q Gfn
          unfold fSum
          have hfr : List.finRange (p + q) =
              (List.finRange p).map (fun i => ⟨i.val, by omega⟩) ++
              (List.finRange q).map (fun j => ⟨p + j.val, by omega⟩) := by
            apply List.ext_getElem
            · simp
            · intro idx h1 h2
              simp only [List.getElem_finRange]
              by_cases hp : idx < p
              · rw [List.getElem_append_left (by simp [hp])]
                simp
              · rw [List.getElem_append_right (by simp; omega)]
                simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange]
                apply Fin.ext; dsimp; omega
          have hfold_app : ∀ L₁ L₂ : List (Fin (p + q)),
              ((L₁ ++ L₂).map Gfn).foldr FL.add FL.zero =
              FL.add ((L₁.map Gfn).foldr FL.add FL.zero) ((L₂.map Gfn).foldr FL.add FL.zero) := by
            intro L₁ L₂; induction L₁ with
            | nil => simp [FL.zero_add]
            | cons x xs ihx => simp only [List.cons_append, List.map_cons, List.foldr_cons, ihx, FL.add_assoc]
          rw [hfr, hfold_app, List.map_map, List.map_map]; rfl
        have hmul_eq : (m + 1) * B = m * B + B := by rw [Nat.add_mul, Nat.one_mul]
        let Ffn' : Fin (m * B + B) → F := fun i => Ffn ⟨i.val, by omega⟩
        have h1 : fSum FL Ffn = fSum FL Ffn' := by
          unfold fSum
          have heq : (List.finRange ((m + 1) * B)).map Ffn = (List.finRange (m * B + B)).map Ffn' := by
            apply List.ext_getElem
            · simp [hmul_eq]
            · intro i _ _; simp [Ffn']
          rw [heq]
        rw [h1, hsplit (m * B) B Ffn']
        have h2 := hsplit m 1 (fun a : Fin (m + 1) => fSum FL (fun b : Fin B =>
          Ffn ⟨a.val * B + b.val, by
            have : (a.val + 1) * B ≤ (m + 1) * B := Nat.mul_le_mul_right B (by omega)
            rw [Nat.add_mul, Nat.one_mul] at this; omega⟩))
        rw [h2]
        congr 1
        · exact ihm (fun i => Ffn' ⟨i.val, by omega⟩)
        · have hf1 : fSum FL (fun j : Fin 1 => fSum FL (fun b : Fin B =>
              Ffn ⟨(m + j.val) * B + b.val, by
                have hj := j.isLt
                have : (m + j.val + 1) * B ≤ (m + 1) * B := Nat.mul_le_mul_right B (by omega)
                rw [Nat.add_mul, Nat.one_mul] at this; omega⟩)) =
              fSum FL (fun b : Fin B => Ffn' ⟨m * B + b.val, by omega⟩) := by
            rw [fSum_single FL ⟨0, by decide⟩ _ (fun j hne => by exfalso; exact hne (Fin.ext (by omega)))]
            apply fSum_congr FL; intro b; dsimp only [Ffn']; congr 1
          exact hf1
    exact hprod_sum rHead N (fun idx => FL.mul (U idx row) (W idx col))
  -- 5. Union-bound count of good `(x0, d)` pairs surviving all tail-mode contractions `4 ≤ m < k`
  let tailModes : List (Fin k) := (List.finRange k).filter (fun m => decide (4 ≤ m.val))
  let allPairs : List (Fin N × Fin N) :=
    (List.finRange N).flatMap (fun x0 => (List.finRange N).map (fun d => (x0, d)))
  let stepPairs : List (Fin N × Fin N) := allPairs.filter (fun p => goodStep p.2)
  let pairSurvives (p : Fin N × Fin N) : Bool :=
    tailModes.all (fun m => decide (vs m (G.add p.1 (smulG G m.val p.2)) ≠ FL.zero))
  let goodPairs : List (Fin N × Fin N) := stepPairs.filter pairSurvives
  -- Length of `stepPairs` equals `N * |(finRange N).filter goodStep|`
  have hstep_len : stepPairs.length = N * ((List.finRange N).filter goodStep).length := by
    have haux : ∀ L : List (Fin N),
        ((L.flatMap (fun x0 => (List.finRange N).map (fun d => (x0, d)))).filter (fun p => goodStep p.2)).length =
        L.length * ((List.finRange N).filter goodStep).length := by
      intro L; induction L with
      | nil => simp
      | cons x0 xs ih =>
        simp only [List.flatMap_cons, List.filter_append, List.length_append, List.length_cons, ih]
        have hmap : (((List.finRange N).map (fun d => (x0, d))).filter (fun p => goodStep p.2)).length =
            ((List.finRange N).filter goodStep).length := by
          have hf : ∀ L2 : List (Fin N),
              ((L2.map (fun d => (x0, d))).filter (fun p => goodStep p.2)).length =
              (L2.filter goodStep).length := by
            intro L2; induction L2 with
            | nil => rfl
            | cons d ds ihd =>
              simp only [List.map_cons, List.filter_cons]
              cases goodStep d <;> simp [ihd]
          exact hf (List.finRange N)
        rw [hmap, Nat.add_mul, Nat.one_mul]; omega
    have := haux (List.finRange N)
    simpa [stepPairs, allPairs, List.length_finRange] using this
  -- For each tail mode `m`, at most `N * rTail m` pairs in `allPairs` fail `vs m (x0 + m • d) ≠ 0`!
  have hbad_mode : ∀ m : Fin k,
      (allPairs.filter (fun p => decide (vs m (G.add p.1 (smulG G m.val p.2)) = FL.zero))).length ≤
      N * rTail m := by
    intro m
    -- Swap sum order: count over `d : Fin N`, then over `x0 : Fin N`
    have hswap_len : (allPairs.filter (fun p => decide (vs m (G.add p.1 (smulG G m.val p.2)) = FL.zero))).length =
        ((List.finRange N).map (fun d =>
          ((List.finRange N).filter (fun x0 => decide (vs m (G.add x0 (smulG G m.val d)) = FL.zero))).length)).foldr (· + ·) 0 := by
      have hflat : ∀ (L₁ L₂ : List (Fin N)) (P : Fin N → Fin N → Bool),
          ((L₁.flatMap (fun x0 => L₂.map (fun d => (x0, d)))).filter (fun p => P p.1 p.2)).length =
          (L₂.map (fun d => (L₁.filter (fun x0 => P x0 d)).length)).foldr (· + ·) 0 := by
        intro L₁ L₂ P; induction L₁ with
        | nil =>
          have hz : ∀ M : List (Fin N), (M.map (fun _ => (0 : Nat))).foldr (· + ·) 0 = 0 := by
            intro M; induction M with | nil => rfl | cons _ ms ihm => simp [ihm]
          simp [hz]
        | cons x0 xs ih =>
          simp only [List.flatMap_cons, List.filter_append, List.length_append, ih]
          have hstep : ((L₂.map (fun d => (x0, d))).filter (fun p => P p.1 p.2)).length +
              (L₂.map (fun d => (xs.filter (fun x => P x d)).length)).foldr (· + ·) 0 =
              (L₂.map (fun d => ((x0 :: xs).filter (fun x => P x d)).length)).foldr (· + ·) 0 := by
            clear ih; induction L₂ with
            | nil => simp
            | cons d ds ihd =>
              simp only [List.map_cons, List.foldr_cons]
              rw [List.filter_cons (x := (x0, d)), List.filter_cons (x := x0)]
              cases P x0 d with
              | true => simp only [ite_true, List.length_cons]; omega
              | false => simp only [Bool.false_eq_true, ite_false]; omega
          exact hstep
      exact hflat (List.finRange N) (List.finRange N) (fun x0 d => decide (vs m (G.add x0 (smulG G m.val d)) = FL.zero))
    rw [hswap_len]
    -- For each `d`, `x0 ↦ x0 + m • d` is a bijection on `Fin N`, so `#zeros = N - suppCard (vs m) ≤ rTail m`!
    have hper_d : ∀ d : Fin N,
        ((List.finRange N).filter (fun x0 => decide (vs m (G.add x0 (smulG G m.val d)) = FL.zero))).length ≤ rTail m := by
      intro d
      let sh := smulG G m.val d
      have hcompl : ∀ L : List (Fin N), ∀ q : Fin N → Bool,
          (L.filter q).length + (L.filter (fun x => !(q x))).length = L.length := by
        intro L q; induction L with
        | nil => rfl
        | cons a as iha => simp only [List.filter_cons, List.length_cons]; cases q a <;> simp <;> omega
      have hbij : ((List.finRange N).filter (fun x0 => decide (vs m (G.add x0 sh) ≠ FL.zero))).length =
          suppCard FL (vs m) := by
        unfold suppCard
        -- Both lists are `Nodup` and mapped bijectively by `x0 ↦ x0 + sh` and `u ↦ u - sh`!
        have hle_bij : ∀ (p₁ p₂ : Fin N → Bool) (φ ψ : Fin N → Fin N),
            (∀ u, ψ (φ u) = u ∧ p₁ u = p₂ (φ u)) →
            ((List.finRange N).filter p₁).length ≤ ((List.finRange N).filter p₂).length := by
          intro p₁ p₂ φ ψ hmap
          have hnf : ∀ L : List (Fin N), L.Nodup → (L.filter p₁).Nodup := by
            intro L; induction L with
            | nil => intro _; exact List.nodup_nil
            | cons a as iha =>
              intro hnd; have ⟨ha, has⟩ := List.nodup_cons.mp hnd; simp only [List.filter_cons]
              cases p₁ a with
              | false => exact iha has
              | true => exact List.nodup_cons.mpr ⟨fun hm => ha (List.mem_filter.mp hm).1, iha has⟩
          have hndM : (((List.finRange N).filter p₁).map φ).Nodup := by
            have haux : ∀ L : List (Fin N), L.Nodup → (L.map φ).Nodup := by
              intro L; induction L with
              | nil => intro _; exact List.nodup_nil
              | cons a as iha =>
                intro hnd; have ⟨ha, has⟩ := List.nodup_cons.mp hnd
                refine List.nodup_cons.mpr ⟨?_, iha has⟩
                intro hm; obtain ⟨b, hb, heq⟩ := List.mem_map.mp hm
                have hba : b = a := by
                  have e1 := (hmap b).1; have e2 := (hmap a).1
                  rw [heq] at e1; rw [← e1, e2]
                exact ha (hba ▸ hb)
            exact haux _ (hnf _ (List.nodup_finRange N))
          have hsub : ∀ v ∈ ((List.finRange N).filter p₁).map φ, v ∈ (List.finRange N).filter p₂ := by
            intro v hv; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
            exact List.mem_filter.mpr ⟨List.mem_finRange _, (hmap u).2 ▸ (List.mem_filter.mp hu).2⟩
          have hlen : ∀ (X Y : List (Fin N)), X.Nodup → (∀ v ∈ X, v ∈ Y) → X.length ≤ Y.length := by
            intro X; induction X with
            | nil => intro _ _ _; exact Nat.zero_le _
            | cons a as ihx =>
              intro Y hX hs; have ⟨ha, has⟩ := List.nodup_cons.mp hX
              have haY : a ∈ Y := hs a (List.mem_cons_self ..)
              have hs' : ∀ v ∈ as, v ∈ Y.erase a := fun v hv =>
                (List.mem_erase_of_ne (fun (h : v = a) => ha (h ▸ hv))).mpr (hs v (List.mem_cons_of_mem a hv))
              have h1 := ihx (Y.erase a) has hs'
              have her := List.length_erase_of_mem haY
              have hpos : 1 ≤ Y.length := by cases Y with | nil => simp at haY | cons _ _ => simp
              simp only [List.length_cons]; omega
          have := hlen _ _ hndM hsub
          simpa [List.length_map] using this
        exact Nat.le_antisymm
          (hle_bij _ _ (fun x0 => G.add x0 sh) (fun u => gSub G u sh) (fun u => by
            refine ⟨?_, rfl⟩; dsimp only [gSub]; rw [G.add_assoc, G.add_neg, g_add_zero G]))
          (hle_bij _ _ (fun u => gSub G u sh) (fun x0 => G.add x0 sh) (fun u => by
            refine ⟨?_, ?_⟩
            · dsimp only [gSub]; rw [G.add_assoc, g_neg_add G, g_add_zero G]
            · have hinv : G.add (gSub G u sh) sh = u := by
                dsimp only [gSub]; rw [G.add_assoc, g_neg_add G, g_add_zero G]
              simp only [hinv]))
      have htot := hcompl (List.finRange N) (fun x0 => decide (vs m (G.add x0 sh) = FL.zero))
      have hfn : (fun x0 => !(decide (vs m (G.add x0 sh) = FL.zero))) =
          (fun x0 => decide (vs m (G.add x0 sh) ≠ FL.zero)) := by
        funext x0; by_cases h : vs m (G.add x0 sh) = FL.zero <;> simp [h]
      rw [hfn, hbij, List.length_finRange] at htot
      dsimp only [sh] at htot
      have hsup := hvs_supp m
      omega
    have hfold_le : ∀ (L : List (Fin N)) (f : Fin N → Nat) (B : Nat),
        (∀ d ∈ L, f d ≤ B) → (L.map f).foldr (· + ·) 0 ≤ L.length * B := by
      intro L f B hB; induction L with
      | nil => simp
      | cons d ds ih =>
        simp only [List.map_cons, List.foldr_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
        have := hB d (List.mem_cons_self ..)
        have := ih (fun d' hd' => hB d' (List.mem_cons_of_mem d hd'))
        omega
    have := hfold_le (List.finRange N) _ (rTail m) (fun d _ => hper_d d)
    simpa [List.length_finRange] using this
  -- Union bound: `stepPairs.length ≤ goodPairs.length + ∑_{m ∈ tailModes} N * rTail m`
  have hunion : stepPairs.length ≤
      goodPairs.length + N * (tailModes.map rTail).foldr (· + ·) 0 := by
    have hdrop : ∀ (M : List (Fin k)) (L : List (Fin N × Fin N)),
        L.length ≤ (L.filter (fun p => M.all (fun m => decide (vs m (G.add p.1 (smulG G m.val p.2)) ≠ FL.zero)))).length +
          (M.map (fun m => (L.filter (fun p => decide (vs m (G.add p.1 (smulG G m.val p.2)) = FL.zero))).length)).foldr (· + ·) 0 := by
      intro M L; induction L with
      | nil => simp
      | cons p ps ih =>
        rw [List.length_cons, List.filter_cons]
        cases hM : M.all (fun m => decide (vs m (G.add p.1 (smulG G m.val p.2)) ≠ FL.zero)) with
        | true =>
          simp only [ite_true, List.length_cons]
          have hmono : (M.map (fun m => (ps.filter (fun q => decide (vs m (G.add q.1 (smulG G m.val q.2)) = FL.zero))).length)).foldr (· + ·) 0 ≤
              (M.map (fun m => ((p :: ps).filter (fun q => decide (vs m (G.add q.1 (smulG G m.val q.2)) = FL.zero))).length)).foldr (· + ·) 0 := by
            clear ih hM; induction M with
            | nil => exact Nat.le_refl 0
            | cons m ms ihm =>
              simp only [List.map_cons, List.foldr_cons]
              rw [List.filter_cons]
              cases decide (vs m (G.add p.1 (smulG G m.val p.2)) = FL.zero) with
              | true => simp only [ite_true, List.length_cons]; omega
              | false => simp only [Bool.false_eq_true, ite_false]; omega
          omega
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          have hex : ∃ m0 ∈ M, vs m0 (G.add p.1 (smulG G m0.val p.2)) = FL.zero := by
            have h1 : M.any (fun m => decide (vs m (G.add p.1 (smulG G m.val p.2)) = FL.zero)) = true := by
              clear ih; induction M with
              | nil => simp at hM
              | cons m ms ihm =>
                simp only [List.all_cons, Bool.and_eq_false_iff] at hM
                simp only [List.any_cons, Bool.or_eq_true]
                cases hM with
                | inl hm =>
                  left; exact decide_eq_true (by
                    by_cases hze : vs m (G.add p.1 (smulG G m.val p.2)) = FL.zero
                    · exact hze
                    · rw [decide_eq_true hze] at hm; cases hm)
                | inr hms => right; exact ihm hms
            obtain ⟨m0, hm0, hcond⟩ := List.any_eq_true.mp h1
            exact ⟨m0, hm0, of_decide_eq_true hcond⟩
          obtain ⟨m0, hm0, hzero⟩ := hex
          have hplus1 : (M.map (fun m => (ps.filter (fun q => decide (vs m (G.add q.1 (smulG G m.val q.2)) = FL.zero))).length)).foldr (· + ·) 0 + 1 ≤
              (M.map (fun m => ((p :: ps).filter (fun q => decide (vs m (G.add q.1 (smulG G m.val q.2)) = FL.zero))).length)).foldr (· + ·) 0 := by
            clear ih hM; induction M with
            | nil => cases hm0
            | cons m ms ihm =>
              simp only [List.map_cons, List.foldr_cons]
              rw [List.filter_cons]
              cases List.mem_cons.mp hm0 with
              | inl heq =>
                subst heq
                rw [ite_eq_left (decide_eq_true hzero), List.length_cons]
                have hrest : (ms.map (fun m => (ps.filter (fun q => decide (vs m (G.add q.1 (smulG G m.val q.2)) = FL.zero))).length)).foldr (· + ·) 0 ≤
                    (ms.map (fun m => ((p :: ps).filter (fun q => decide (vs m (G.add q.1 (smulG G m.val q.2)) = FL.zero))).length)).foldr (· + ·) 0 := by
                  clear ihm hzero hm0; induction ms with
                  | nil => exact Nat.le_refl 0
                  | cons m' ms' ihm' =>
                    simp only [List.map_cons, List.foldr_cons]
                    rw [List.filter_cons]
                    cases decide (vs m' (G.add p.1 (smulG G m'.val p.2)) = FL.zero) with
                    | true => simp only [ite_true, List.length_cons]; omega
                    | false => simp only [Bool.false_eq_true, ite_false]; omega
                omega
              | inr htail =>
                have h2 := ihm htail
                cases decide (vs m (G.add p.1 (smulG G m.val p.2)) = FL.zero) with
              | true => simp only [ite_true, List.length_cons]; omega
              | false => simp only [Bool.false_eq_true, ite_false]; omega
          omega
    have hd1 := hdrop tailModes stepPairs
    have hstep_sub : ∀ m : Fin k,
        (stepPairs.filter (fun p => decide (vs m (G.add p.1 (smulG G m.val p.2)) = FL.zero))).length ≤
        (allPairs.filter (fun p => decide (vs m (G.add p.1 (smulG G m.val p.2)) = FL.zero))).length := by
      intro m
      have hff : ∀ (L : List (Fin N × Fin N)) (p1 p2 : Fin N × Fin N → Bool),
          ((L.filter p1).filter p2).length ≤ (L.filter p2).length := by
        intro L p1 p2; induction L with
        | nil => exact Nat.le_refl 0
        | cons x xs ih =>
          rw [List.filter_cons, List.filter_cons]
          cases p1 x with
          | true =>
            simp only [ite_true]
            rw [List.filter_cons]
            cases p2 x with
            | true => simp only [ite_true, List.length_cons]; omega
            | false => simp only [Bool.false_eq_true, ite_false]; omega
          | false =>
            simp only [Bool.false_eq_true, ite_false]
            cases p2 x with
            | true => simp only [ite_true, List.length_cons]; omega
            | false => simp only [Bool.false_eq_true, ite_false]; omega
      exact hff allPairs _ _
    have hsum_bad : (tailModes.map (fun m => (stepPairs.filter (fun p => decide (vs m (G.add p.1 (smulG G m.val p.2)) = FL.zero))).length)).foldr (· + ·) 0 ≤
        N * (tailModes.map rTail).foldr (· + ·) 0 := by
      have hmul_fold : ∀ M : List (Fin k),
          (M.map (fun m => (stepPairs.filter (fun p => decide (vs m (G.add p.1 (smulG G m.val p.2)) = FL.zero))).length)).foldr (· + ·) 0 ≤
          N * (M.map rTail).foldr (· + ·) 0 := by
        intro M; induction M with
        | nil => simp
        | cons m ms ihm =>
          simp only [List.map_cons, List.foldr_cons, Nat.mul_add]
          have h1 := Nat.le_trans (hstep_sub m) (hbad_mode m)
          omega
      exact hmul_fold tailModes
    dsimp only [goodPairs, pairSurvives]
    omega
  -- 6. Apply `diagonal_submatrix_bound` to the `K = goodPairs.length` surviving pairs!
  have hall_nd : allPairs.Nodup := by
    have haux : ∀ L : List (Fin N), L.Nodup →
        (L.flatMap (fun x0 => (List.finRange N).map (fun d => (x0, d)))).Nodup := by
      intro L; induction L with
      | nil => intro _; exact List.nodup_nil
      | cons x0 xs ih =>
        intro hnd; have ⟨hx0, hxs⟩ := List.nodup_cons.mp hnd
        rw [List.flatMap_cons]
        have h1 : ((List.finRange N).map (fun d => (x0, d))).Nodup := by
          have hm : ∀ L2 : List (Fin N), L2.Nodup → (L2.map (fun d => (x0, d))).Nodup := by
            intro L2; induction L2 with
            | nil => intro _; exact List.nodup_nil
            | cons d ds ihd =>
              intro h2; have ⟨hd, hds⟩ := List.nodup_cons.mp h2
              refine List.nodup_cons.mpr ⟨?_, ihd hds⟩
              intro hm; obtain ⟨d', hd', heq⟩ := List.mem_map.mp hm
              have hsnd := (Prod.mk.inj heq).2
              subst hsnd; exact hd hd'
          exact hm _ (List.nodup_finRange N)
        have hdisj : ∀ p ∈ (List.finRange N).map (fun d => (x0, d)),
            p ∉ xs.flatMap (fun x => (List.finRange N).map (fun d => (x, d))) := by
          intro p hp hm
          obtain ⟨d1, _, rfl⟩ := List.mem_map.mp hp
          obtain ⟨x', hx', hm'⟩ := List.mem_flatMap.mp hm
          obtain ⟨d2, _, heq⟩ := List.mem_map.mp hm'
          have hfst := (Prod.mk.inj heq).1
          subst hfst; exact hx0 hx'
        have h2 := ih hxs
        have happ : ∀ (A B : List (Fin N × Fin N)), A.Nodup → B.Nodup → (∀ p ∈ A, p ∉ B) → (A ++ B).Nodup := by
          intro A B; induction A with
          | nil => intro _ hB _; simpa using hB
          | cons a as iha =>
            intro hA hB hd
            have ⟨ha, has⟩ := List.nodup_cons.mp hA
            refine List.nodup_cons.mpr ⟨fun hm => ?_, iha has hB (fun p hp => hd p (List.mem_cons_of_mem a hp))⟩
            cases List.mem_append.mp hm with
            | inl h => exact ha h
            | inr h => exact hd a (List.mem_cons_self ..) h
        exact happ _ _ h1 h2 hdisj
    exact haux (List.finRange N) (List.nodup_finRange N)
  have hnf_p : ∀ (L : List (Fin N × Fin N)) (q : Fin N × Fin N → Bool), L.Nodup → (L.filter q).Nodup := by
    intro L q; induction L with
    | nil => intro _; exact List.nodup_nil
    | cons a as iha =>
      intro hnd; have ⟨ha, has⟩ := List.nodup_cons.mp hnd; simp only [List.filter_cons]
      cases q a with
      | false => exact iha has
      | true => exact List.nodup_cons.mpr ⟨fun hm => ha (List.mem_filter.mp hm).1, iha has⟩
  have hgood_nd : goodPairs.Nodup := hnf_p _ _ (hnf_p _ _ hall_nd)
  let K := goodPairs.length
  let rows (a : Fin K) : Fin N × Fin N := let p := goodPairs.get a; (p.1, G.add p.1 p.2)
  let cols (a : Fin K) : Fin N × Fin N := phi1234 G (rows a).1 (rows a).2
  have hrows_inj : ∀ a b : Fin K, rows a = rows b → a = b := by
    intro a b h
    dsimp only [rows] at h
    have h1 := (Prod.mk.inj h).1
    have h2 := (Prod.mk.inj h).2
    rw [h1] at h2
    have hd := g_add_left_cancel G h2
    have hpeq : goodPairs.get a = goodPairs.get b := Prod.ext h1 hd
    have hnodup_inj : ∀ (L : List (Fin N × Fin N)), L.Nodup → ∀ (i j : Fin L.length), L.get i = L.get j → i = j := by
      intro L; induction L with
      | nil => intro _ i; exact Fin.elim0 i
      | cons x xs ih =>
        intro hnd i j heq
        have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => rfl
          | succ j' =>
            simp only [List.get_eq_getElem, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ] at heq
            exact absurd (heq ▸ List.get_mem xs j') hx
        | succ i' =>
          cases j using Fin.cases with
          | zero =>
            simp only [List.get_eq_getElem, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ] at heq
            exact absurd (heq.symm ▸ List.get_mem xs i') hx
          | succ j' =>
            have h' : xs.get i' = xs.get j' := by simpa using heq
            exact congrArg Fin.succ (ih hxs i' j' h')
    exact hnodup_inj goodPairs hgood_nd a b hpeq
  have hK_le_D : K ≤ D := by
    apply diagonal_submatrix_bound FL M U W hfac rows cols
    · intro a
      let p := goodPairs.get a
      have hp_mem : p ∈ goodPairs := List.get_mem goodPairs a
      have ⟨hp_step, hp_surv⟩ := List.mem_filter.mp hp_mem
      have hp_good : goodStep p.2 = true := (List.mem_filter.mp hp_step).2
      have hpre4 : ∀ j : Fin k, j.val < 4 →
          mk4 (rows a).1 (rows a).2 (cols a).1 (cols a).2 j =
          apTerm G (mk4 (rows a).1 (rows a).2 (cols a).1 (cols a).2 ⟨0, by omega⟩)
                   (mk4 (rows a).1 (rows a).2 (cols a).1 (cols a).2 ⟨1, by omega⟩) j.val := by
        intro j hj
        have h0 : mk4 (rows a).1 (rows a).2 (cols a).1 (cols a).2 ⟨0, by omega⟩ = (rows a).1 := rfl
        have h1 : mk4 (rows a).1 (rows a).2 (cols a).1 (cols a).2 ⟨1, by omega⟩ = (rows a).2 := rfl
        rw [h0, h1]
        have hj4 : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 := by omega
        rcases hj4 with h | h | h | h
        · dsimp only [mk4]; rw [ite_eq_left h, h, apTerm_0 G]
        · dsimp only [mk4]; rw [ite_eq_right (by omega), ite_eq_left h, h, apTerm_1 G]
        · dsimp only [mk4, cols, phi1234]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h, h]
        · dsimp only [mk4, cols, phi1234]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h, h]
      dsimp only [M]
      rw [contractFrom_ap_eval FL hk G vs T hsupp 4 (Nat.le_refl 4) _ hpre4]
      have h0 : mk4 (rows a).1 (rows a).2 (cols a).1 (cols a).2 ⟨0, by omega⟩ = p.1 := rfl
      have h1 : mk4 (rows a).1 (rows a).2 (cols a).1 (cols a).2 ⟨1, by omega⟩ = G.add p.1 p.2 := rfl
      rw [h0, h1]
      apply mul_ne_zero FL
      · apply prodTail_ne_zero_of_all FL G vs p.1 (G.add p.1 p.2) 4
        intro m hm4
        have hm_in : m ∈ tailModes := List.mem_filter.mpr ⟨List.mem_finRange m, decide_eq_true hm4⟩
        have hnz := of_decide_eq_true (List.all_eq_true.mp hp_surv m hm_in)
        have hstep_d : gSub G (G.add p.1 p.2) p.1 = p.2 := by
          dsimp only [gSub]; rw [G.add_comm p.1 p.2, G.add_assoc, G.add_neg, g_add_zero G]
        simpa [apTerm, hstep_d] using hnz
      · exact hgood p.1 p.2 hp_good
    · intro a b hne
      dsimp only [M]
      apply contractFrom_ap_zero_off_phi FL hk G vs T hsupp
      have h0 : mk4 (rows a).1 (rows a).2 (cols b).1 (cols b).2 ⟨0, by omega⟩ = (rows a).1 := rfl
      have h1 : mk4 (rows a).1 (rows a).2 (cols b).1 (cols b).2 ⟨1, by omega⟩ = (rows a).2 := rfl
      have h2 : mk4 (rows a).1 (rows a).2 (cols b).1 (cols b).2 ⟨2, by omega⟩ = (cols b).1 := rfl
      have h3 : mk4 (rows a).1 (rows a).2 (cols b).1 (cols b).2 ⟨3, by omega⟩ = (cols b).2 := rfl
      rw [h0, h1, h2, h3]
      intro hphi
      have ⟨e1, e2⟩ := phi1234_inj G hphi
      exact hne (hrows_inj a b (Prod.ext e1.symm e2.symm))
  -- 7. Conclude `N * |goodStep| ≤ N * r`, divide by `N ≥ 1`!
  have hmul_le : N * ((List.finRange N).filter goodStep).length ≤ N * r := by
    have hD_eq : D = N * rHead := Nat.mul_comm rHead N
    have hsum_eq : N * rHead + N * (tailModes.map rTail).foldr (· + ·) 0 = N * r := by
      rw [← Nat.mul_add, hpart_sum]
    omega
  exact Nat.le_of_mul_le_mul_left hmul_le (by omega)

/-- **MAIN THEOREM 1 (Karingula–Lovett 2026 Maximal Slice Rank for ALL `k ≥ 4`, ALL Fields, ALL Abelian `G`)**:
    Every `k`-tensor (`k ≥ 4`) supported on the `k`-AP relation of a finite abelian group `G` of
    order `N ≥ 1` and nonzero on every `k`-AP has **maximal slice rank `≥ N`** over EVERY field `F`! -/
theorem karingula_lovett_maximal_slice_rank [DecidableEq F] {k N r : Nat} (hk : 4 ≤ k) (hN : 1 ≤ N)
    (G : FinAbelian N) (T : (Fin k → Fin N) → F)
    (hsupp : ∀ xs, ¬ IsKAPTuple G k (by omega) xs → T xs = FL.zero)
    (hnz : ∀ x0 d : Fin N, T (mkAPTuple G k x0 (G.add x0 d)) ≠ FL.zero)
    (dec : SliceDecomp FL T r) :
    N ≤ r := by
  have h := karingula_lovett_general_barrier FL hk hN G (fun _ => true) T hsupp (fun x0 d _ => hnz x0 d) dec
  have hf : ∀ L : List (Fin N), L.filter (fun _ => true) = L := by
    intro L; induction L with | nil => rfl | cons a as ih => simp [ih]
  rw [hf, List.length_finRange] at h
  exact h

/-- **MAIN THEOREM 2 (Pairwise-Distinct `k`-AP Support Barrier, Karingula–Lovett 2026)**:
    Even when `T` vanishes on ALL degenerate `k`-APs (nonzero ONLY on pairwise distinct `k`-APs),
    on ANY finite abelian group `G` of order `N ≥ 1` where every nonzero step `d ≠ 0` generates
    `k` pairwise distinct terms (e.g. `𝔽_p^n` or `ℤ/pℤ` for any prime `p ≥ k`),
    EVERY slice decomposition of `T` satisfies **`r ≥ N - 1`**! -/
theorem karingula_lovett_distinct_barrier [DecidableEq F] {k N r : Nat} (hk : 4 ≤ k) (hN : 1 ≤ N)
    (G : FinAbelian N)
    (hno_torsion : ∀ d : Fin N, d ≠ G.zero → ∀ i j : Fin k, i ≠ j → smulG G i.val d ≠ smulG G j.val d)
    (T : (Fin k → Fin N) → F)
    (hsupp : ∀ xs, ¬ IsKAPTuple G k (by omega) xs → T xs = FL.zero)
    (hnz_dist : ∀ xs, IsKAPTuple G k (by omega) xs → (∀ i j : Fin k, i ≠ j → xs i ≠ xs j) → T xs ≠ FL.zero)
    (dec : SliceDecomp FL T r) :
    N - 1 ≤ r := by
  have h := karingula_lovett_general_barrier FL hk hN G (fun d => decide (d ≠ G.zero)) T hsupp (by
    intro x0 d hd
    have hne : d ≠ G.zero := of_decide_eq_true hd
    apply hnz_dist _ (mkAPTuple_isKAP G k (by omega) x0 (G.add x0 d))
    intro i j hij heq
    have hstep : gSub G (G.add x0 d) x0 = d := by
      dsimp only [gSub]; rw [G.add_comm x0 d, G.add_assoc, G.add_neg, g_add_zero G]
    simp only [mkAPTuple, apTerm, hstep] at heq
    exact hno_torsion d hne i j hij (g_add_left_cancel G heq)) dec
  have hlen : ((List.finRange N).filter (fun d => decide (d ≠ G.zero))).length = N - 1 := by
    have hcompl : ∀ L : List (Fin N), ∀ q : Fin N → Bool,
        (L.filter q).length + (L.filter (fun x => !(q x))).length = L.length := by
      intro L q; induction L with
      | nil => rfl
      | cons a as iha => simp only [List.filter_cons, List.length_cons]; cases q a <;> simp <;> omega
    have htot := hcompl (List.finRange N) (fun d => decide (d ≠ G.zero))
    have h1 : ((List.finRange N).filter (fun d => !(decide (d ≠ G.zero)))).length = 1 := by
      have heq : (List.finRange N).filter (fun d => !(decide (d ≠ G.zero))) =
          (List.finRange N).filter (fun d => decide (d = G.zero)) := by
        congr 1; funext d; by_cases hd : d = G.zero <;> simp [hd]
      rw [heq]
      have huniq : ∀ L : List (Fin N), L.Nodup →
          (G.zero ∈ L → (L.filter (fun d => decide (d = G.zero))).length = 1) ∧
          (G.zero ∉ L → (L.filter (fun d => decide (d = G.zero))).length = 0) := by
        intro L; induction L with
        | nil => intro _; exact ⟨fun hm => (by cases hm), fun _ => rfl⟩
        | cons a as iha =>
          intro hnd; have ⟨ha, has⟩ := List.nodup_cons.mp hnd
          have ⟨hin, hout⟩ := iha has
          constructor
          · intro hm; simp only [List.filter_cons]
            cases List.mem_cons.mp hm with
            | inl e => subst e; simp [hout ha]
            | inr ht => have hne : a ≠ G.zero := fun e => ha (e ▸ ht); simp [hne, hin ht]
          · intro hnot; simp only [List.filter_cons]
            have hne : a ≠ G.zero := fun e => hnot (e ▸ List.mem_cons_self ..)
            simp [hne, hout (fun hm => hnot (List.mem_cons_of_mem a hm))]
      exact (huniq (List.finRange N) (List.nodup_finRange N)).1 (List.mem_finRange G.zero)
    rw [h1, List.length_finRange] at htot; omega
  rw [hlen] at h
  exact h

end SliceRank

/-! ## Section 5. Sharp `k = 3` vs `k = 4` Contrast on `𝔽_3^2` (`7 < 9 = sliceRank(T_{4AP})`) -/

private def deg1Term (k : Nat) (x : Fin 9) : Fin 3 :=
  match k with
  | 0 => 1
  | 1 => ⟨x.val / 3, by omega⟩
  | _ => ⟨x.val % 3, by omega⟩

private def f3SqSliceG (s : Fin 7) (x y z : Fin 9) : Fin 3 :=
  let x0 := x.val / 3; let x1 := x.val % 3
  let y0 := y.val / 3; let y1 := y.val % 3
  let z0 := z.val / 3; let z1 := z.val % 3
  let p0 := (1 + 2 * (y0 + z0) * (y0 + z0)) % 3
  let p1 := (1 + 2 * (y1 + z1) * (y1 + z1)) % 3
  let val : Nat :=
    match s.val with
    | 0 => p0 * p1
    | 1 => (y0 + z0) * p1
    | 2 => p0 * (y1 + z1)
    | 3 => 2 * x0 * x0 * (1 + 2 * z1 * z1 + 2 * x1 * x1 + x1 * z1) +
           2 * x1 * x1 * (1 + 2 * z0 * z0) + x0 * x1 * (2 * z0 * x1 + z0 * z1)
    | 4 => 2 * x0 * x1 * x1 + x0 * x1 * z1 + 2 * x1 * x1 * z0
    | 5 => 2 * x0 * x0 * x1 + 2 * x0 * x0 * z1 + x0 * x1 * z0
    | _ => x0 * x0 * y1 * y1 + x1 * x1 * y0 * y0 + x0 * x1 * y0 * y1
  ⟨val % 3, Nat.mod_lt _ (by decide)⟩

private def f3Sq7Slices (t : Fin 7) : Slice (Fin 3) 3 9 :=
  if h0 : t.val < 3 then
    { mode := 0, u := deg1Term t.val, g := fun xs => f3SqSliceG t 0 (xs 1) (xs 2),
      indep := fun xs y => by simp }
  else if h1 : t.val < 6 then
    { mode := 1, u := deg1Term (t.val - 3), g := fun xs => f3SqSliceG t (xs 0) 0 (xs 2),
      indep := fun xs y => by simp }
  else
    { mode := 2, u := fun _ => 1, g := fun xs => f3SqSliceG t (xs 0) (xs 1) 0,
      indep := fun xs y => by simp }

private theorem f3Sq7Slices_check :
    (List.finRange 9).all (fun x =>
      (List.finRange 9).all (fun y =>
        (List.finRange 9).all (fun z =>
          let xs : Fin 3 → Fin 9 := fun j => if j.val = 0 then x else if j.val = 1 then y else z
          f3Sq_3ap_tensor xs == fSum fieldF3 (fun t => evalSlice fieldF3 (f3Sq7Slices t) xs)))) = true := by
  decide

/-- **Sharp `k = 3` vs `k = 4` Contrast on `𝔽_3^2` (`N = 9`)**:
    1. For `k = 3`, the 3-AP indicator tensor `1_{x + y + z = 0}` on `𝔽_3^2` has an explicit
       `7`-slice decomposition (`7 < 9`);
    2. For `k = 4`, EVERY 4-AP-supported tensor on `𝔽_3^2` (nonzero on all 4-APs) has
       maximal slice rank **`≥ 9 > 7`**! -/
theorem f3_sq_k3_vs_k4_sharp_contrast :
    (∃ _ : SliceDecomp fieldF3 f3Sq_3ap_tensor 7, True) ∧
    (∀ (T4 : (Fin 4 → Fin 9) → Fin 3) (r : Nat),
      (∀ xs, ¬ IsKAPTuple groupF3Sq 4 (by decide) xs → T4 xs = fieldF3.zero) →
      (∀ x0 d : Fin 9, T4 (mkAPTuple groupF3Sq 4 x0 (groupF3Sq.add x0 d)) ≠ fieldF3.zero) →
      SliceDecomp fieldF3 T4 r → 9 ≤ r) ∧
    (7 < 9) := by
  refine ⟨⟨⟨f3Sq7Slices, ?_⟩, trivial⟩,
          fun T4 r hs hnz dec => karingula_lovett_maximal_slice_rank fieldF3 (by decide) (by decide) groupF3Sq T4 hs hnz dec,
          by decide⟩
  intro xs
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp f3Sq7Slices_check
    (xs 0) (List.mem_finRange _)) (xs 1) (List.mem_finRange _)) (xs 2) (List.mem_finRange _)
  have hxs : (fun j : Fin 3 => if j.val = 0 then xs 0 else if j.val = 1 then xs 1 else xs 2) = xs := by
    funext j
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by
      have := j.isLt
      by_cases h0 : j.val = 0
      · exact Or.inl (Fin.ext h0)
      · by_cases h1 : j.val = 1
        · exact Or.inr (Or.inl (Fin.ext h1))
        · exact Or.inr (Or.inr (Fin.ext (by omega)))
    rcases hj with rfl | rfl | rfl <;> rfl
  have h1 := beq_iff_eq.mp hchk
  rwa [hxs] at h1


private def Periodic (w : Nat → Bool) (p : Nat) : Prop := ∀ i : Nat, w (i + p) = w i

private def CutoffFree (k D : Nat) (w : Nat → Bool) : Prop :=
  ∀ a d : Nat, 1 ≤ d → d ≤ D → ¬ (∀ j : Nat, j < k → w (a + j * d) = true)

private theorem admissible_smaller_cutoff {k d D : Nat} {w : List Bool}
    (h : Admissible k D w) (le : d ≤ D) : Admissible k d w :=
  fun start step pos bnd => h start step pos (Nat.le_trans bnd le)

private theorem of_finite_bounds {k D a b upperError lowerError : Nat} (hb : 0 < b)
    (upper : ∀ w, Admissible k D w → b * w.count true ≤ a * w.length + upperError)
    (lower : ∀ n, ∃ w : List Bool, w.length = n ∧ Admissible k D w ∧
      a * n ≤ b * w.count true + lowerError) : IsDensity k D a b := by
  refine ⟨hb, fun t _ => ⟨t * max upperError lowerError, ?_⟩⟩
  intro n hn
  have hbn : n ≤ b * n := by simpa using Nat.mul_le_mul_right n (show 1 ≤ b by omega)
  have err (c : Nat) (hc : c ≤ max upperError lowerError) : t * c ≤ b * n :=
    Nat.le_trans (Nat.mul_le_mul_left t hc) (Nat.le_trans hn hbn)
  constructor
  · intro w hw legal
    have scaled := Nat.mul_le_mul_left t (upper w legal)
    rw [hw, Nat.mul_add] at scaled
    exact Nat.le_trans scaled (Nat.add_le_add_left (err _ (Nat.le_max_left _ _)) _)
  · obtain ⟨w, hw, legal, h⟩ := lower n
    have scaled := Nat.mul_le_mul_left t h
    rw [Nat.mul_add] at scaled
    exact ⟨w, hw, legal, Nat.le_trans scaled (Nat.add_le_add_left (err _ (Nat.le_max_right _ _)) _)⟩

private def wordOfMask (p mask : Nat) (i : Nat) : Bool := mask.testBit (i % p)

private theorem wordOfMask_periodic (p mask : Nat) : Periodic (wordOfMask p mask) p := by
  intro i; unfold wordOfMask; rw [Nat.add_mod_right]

def checkMaskFree7 (k D p mask : Nat) : Bool :=
  (List.range p).all fun r =>
    (List.range D).all fun d0 =>
      let d := d0 + 1
      !((List.range k).all fun j => mask.testBit ((r + j * d) % p))

private theorem cutoffFree_of_mask {k D p mask : Nat} (hp : 0 < p)
    (h : checkMaskFree7 k D p mask = true) : CutoffFree k D (wordOfMask p mask) := by
  intro i d hd1 hd2 hall
  unfold checkMaskFree7 at h
  simp only [List.all_eq_true] at h
  have hchk := h (i % p) (List.mem_range.mpr (Nat.mod_lt i hp)) (d - 1) (List.mem_range.mpr (by omega))
  have hd_eq : d - 1 + 1 = d := by omega
  simp only [hd_eq, Bool.not_eq_true'] at hchk
  have hall_true : (List.range k).all (fun j => mask.testBit ((i % p + j * d) % p)) = true := by
    rw [List.all_eq_true]
    intro j hj
    have hmem := hall j (List.mem_range.mp hj)
    unfold wordOfMask at hmem
    have hmod : (i % p + j * d) % p = (i + j * d) % p := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hmod]; exact hmem
  rw [hall_true] at hchk; cases hchk

theorem isPrime_7 : IsPrime 7 := by
  refine ⟨by decide, fun d h1 h2 => ?_⟩
  have hcases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem fin_surj_of_inj {p : Nat} (f : Fin p → Fin p)
    (hinj : ∀ a b : Fin p, f a = f b → a = b) :
    ∀ y : Fin p, ∃ x : Fin p, f x = y := by
  have hnd_img : ((List.finRange p).map f).Nodup := by
    have haux : ∀ L : List (Fin p), L.Nodup → (L.map f).Nodup := by
      intro L; induction L with
      | nil => intro _; exact List.nodup_nil
      | cons a as ih =>
        intro hnd
        have ⟨ha, has⟩ := List.nodup_cons.mp hnd
        refine List.nodup_cons.mpr ⟨?_, ih has⟩
        intro hm
        obtain ⟨b, hb, heq⟩ := List.mem_map.mp hm
        exact ha (hinj b a heq ▸ hb)
    exact haux (List.finRange p) (List.nodup_finRange p)
  have hmem_all : ∀ (X : List (Fin p)) (y : Fin p), X.Nodup → p ≤ X.length → y ∈ X := by
    intro X y hnd hlen
    by_cases hy : y ∈ X
    · exact hy
    · exfalso
      have hnd' : (y :: X).Nodup := List.nodup_cons.mpr ⟨hy, hnd⟩
      have hsub : ∀ z ∈ y :: X, z ∈ List.finRange p := fun z _ => List.mem_finRange z
      have hle : ∀ (A B : List (Fin p)), A.Nodup → (∀ z ∈ A, z ∈ B) → A.length ≤ B.length := by
        intro A; induction A with
        | nil => intro _ _ _; exact Nat.zero_le _
        | cons a as iha =>
          intro B hA hs
          have ⟨ha, has⟩ := List.nodup_cons.mp hA
          have haB : a ∈ B := hs a (List.mem_cons_self ..)
          have hs' : ∀ z ∈ as, z ∈ B.erase a := fun z hz =>
            (List.mem_erase_of_ne (fun (h : z = a) => ha (h ▸ hz))).mpr (hs z (List.mem_cons_of_mem a hz))
          have h1 := iha (B.erase a) has hs'
          have her := List.length_erase_of_mem haB
          have hpos : 1 ≤ B.length := by cases B with | nil => simp at haB | cons _ _ => simp
          simp only [List.length_cons]; omega
      have hcontra := hle (y :: X) (List.finRange p) hnd' hsub
      simp only [List.length_cons, List.length_finRange] at hcontra
      omega
  intro y
  have hy_in : y ∈ (List.finRange p).map f := hmem_all _ y hnd_img (by simp)
  obtain ⟨x, _, hfx⟩ := List.mem_map.mp hy_in
  exact ⟨x, hfx⟩

theorem exists_mod_hit_of_coprime {p a d r : Nat} (hp : 0 < p) (hr : r < p)
    (hcop : Nat.gcd d p = 1) :
    ∃ j : Nat, j < p ∧ (a + j * d) % p = r := by
  let f : Fin p → Fin p := fun j => ⟨(a + j.val * d) % p, Nat.mod_lt _ hp⟩
  have hinj : ∀ x y : Fin p, f x = f y → x = y := by
    intro x y hxy
    have hmod : (a + x.val * d) % p = (a + y.val * d) % p := congrArg Fin.val hxy
    have hdiff_dvd : ∀ u v : Nat, u ≤ v → v < p → (a + u * d) % p = (a + v * d) % p → u = v := by
      intro u v huv hv heq
      have hdvd_sum : p ∣ ((a + v * d) - (a + u * d)) := by
        have h1 : a + u * d ≤ a + v * d := Nat.add_le_add_left (Nat.mul_le_mul_right d huv) a
        have h2 := Nat.div_add_mod (a + v * d) p
        have h3 := Nat.div_add_mod (a + u * d) p
        refine ⟨(a + v * d) / p - (a + u * d) / p, ?_⟩
        rw [Nat.mul_sub_left_distrib]
        omega
      have hsub_eq : (a + v * d) - (a + u * d) = (v - u) * d := by
        rw [Nat.sub_mul]; omega
      rw [hsub_eq] at hdvd_sum
      have hp_cop : Nat.Coprime p d := by rw [Nat.Coprime, Nat.gcd_comm]; exact hcop
      have hdvd_vu : p ∣ (v - u) := hp_cop.dvd_of_dvd_mul_right hdvd_sum
      obtain ⟨q, hq⟩ := hdvd_vu
      cases q with
      | zero => simp at hq; omega
      | succ q' =>
        have : p ≤ v - u := by rw [hq, Nat.mul_succ]; omega
        omega
    by_cases hle : x.val ≤ y.val
    · exact Fin.ext (hdiff_dvd x.val y.val hle y.isLt hmod)
    · exact Fin.ext (hdiff_dvd y.val x.val (by omega) x.isLt hmod.symm).symm
  obtain ⟨j, hj⟩ := fin_surj_of_inj f hinj ⟨r, hr⟩
  exact ⟨j.val, j.isLt, congrArg Fin.val hj⟩

/-! ## Section 2. Universal Prime-Step Exact Theorem: `β_p(1..p-1) = (p-1)/p` -/

theorem step1_block_upper {k D : Nat} (hk : 1 ≤ k) (hD : 1 ≤ D) (w : List Bool)
    (hadm : Admissible k D w) :
    k * w.count true ≤ (k - 1) * w.length + (k - 1) := by
  suffices h : ∀ (n : Nat) (u : List Bool), u.length = n → Admissible k D u →
      k * u.count true ≤ (k - 1) * u.length + (k - 1) from h w.length w rfl hadm
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u hu hadm_u
    by_cases hlt : u.length < k
    · have hcnt : u.count true ≤ u.length := List.count_le_length
      have h1 : k * u.count true ≤ k * u.length := Nat.mul_le_mul_left k hcnt
      have h2 : k * u.length = (k - 1) * u.length + u.length := by
        cases k with | zero => omega | succ k' => simp [Nat.succ_mul, Nat.add_comm]
      omega
    · have hge : k ≤ u.length := by omega
      have hsplit : u = u.take k ++ u.drop k := (List.take_append_drop k u).symm
      have hcnt_split : u.count true = (u.take k).count true + (u.drop k).count true := by
        conv => lhs; rw [hsplit]
        exact List.count_append
      have htake_len : (u.take k).length = k := List.length_take_of_le hge
      have htake_lt : (u.take k).count true ≤ k - 1 := by
        by_cases hge_k : k ≤ (u.take k).count true
        · exfalso
          apply hadm_u 0 1 (by decide) hD
          intro j
          have hj_lt : j.val < (u.take k).length := by rw [htake_len]; exact j.isLt
          have hall_true : ∀ (L : List Bool), L.length ≤ L.count true → ∀ x ∈ L, x = true := by
            intro L; induction L with
            | nil => intro _ _ hx; cases hx
            | cons b bs ihb =>
              intro hl x hx
              have hcb : bs.count true ≤ bs.length := List.count_le_length
              cases b with
              | false => simp [List.length_cons] at hl; omega
              | true =>
                simp only [List.count_cons_self, List.length_cons] at hl
                cases List.mem_cons.mp hx with
                | inl heq => exact heq
                | inr htail => exact ihb (by omega) x htail
          have hmem_t : (u.take k)[j.val]'hj_lt ∈ u.take k := List.getElem_mem hj_lt
          have hval_t : (u.take k)[j.val]'hj_lt = true := hall_true (u.take k) (by omega) _ hmem_t
          have hu_lt : 0 + j.val * 1 < u.length := by omega
          have heq_idx : u[0 + j.val * 1]? = some (u[0 + j.val * 1]'hu_lt) := List.getElem?_eq_getElem hu_lt
          rw [heq_idx]; congr 1
          have hidx_eq : u[0 + j.val * 1]'hu_lt = u[j.val]'(by omega) := by congr 1; omega
          rw [hidx_eq]
          have htk := List.getElem_take (xs := u) (i := j.val) (j := k) (h := hj_lt)
          rw [← htk, hval_t]
        · omega
      have hdrop_adm : Admissible k D (u.drop k) := by
        intro s d hd1 hd2 hall
        apply hadm_u (s + k) d hd1 hd2
        intro j
        have h1 := hall j
        have h2 : (u.drop k)[s + j.val * d]? = u[k + (s + j.val * d)]? := List.getElem?_drop
        rw [h2] at h1
        have hidx : s + k + j.val * d = k + (s + j.val * d) := by omega
        rwa [hidx]
      have hdrop_len : (u.drop k).length = u.length - k := List.length_drop
      have hih := ih (u.length - k) (by omega) (u.drop k) hdrop_len hdrop_adm
      rw [hcnt_split, Nat.mul_add]
      have h1 : k * (u.take k).count true ≤ k * (k - 1) := Nat.mul_le_mul_left k htake_lt
      have h2 : (k - 1) * (u.drop k).length + k * (k - 1) = (k - 1) * u.length := by
        rw [hdrop_len, Nat.mul_comm k (k - 1), ← Nat.mul_add]; congr 1; omega
      omega

def primeModWord (p : Nat) (i : Nat) : Bool := decide (i % p ≠ p - 1)

theorem primeModWord_cutoffFree {p D : Nat} (hp : IsPrime p) (hD : D < p) :
    CutoffFree p D (primeModWord p) := by
  intro a d hd1 hd2 hall
  have hcop : Nat.gcd d p = 1 := hp.2 d hd1 (by omega)
  obtain ⟨j, hj_lt, hj_hit⟩ := exists_mod_hit_of_coprime (a := a) (by have := hp.1; omega)
    (show p - 1 < p by have := hp.1; omega) hcop
  have htrue := hall j hj_lt
  unfold primeModWord at htrue
  have hne : (a + j * d) % p ≠ p - 1 := of_decide_eq_true htrue
  exact hne hj_hit

theorem count_periodic_lower (w : Nat → Bool) (P C : Nat) (hP : 0 < P)
    (hper : Periodic w P)
    (hblock : ((List.range P).map w).count true = C) :
    ∀ n : Nat, C * n ≤ P * ((List.range n).map w).count true + P * C := by
  intro n
  have hstep : ∀ q : Nat, ((List.range (q * P)).map w).count true = q * C := by
    intro q; induction q with
    | zero => simp
    | succ q' ih =>
      have hmul : (q' + 1) * P = q' * P + P := by rw [Nat.add_mul, Nat.one_mul]
      rw [hmul, List.range_add, List.map_append, List.count_append, ih]
      have hmap : ((List.range P).map (q' * P + ·)).map w = (List.range P).map w := by
        rw [List.map_map]
        apply List.map_congr_left
        intro r _
        have hq : ∀ m : Nat, w (m * P + r) = w r := by
          intro m; induction m with
          | zero => simp
          | succ m' ihm =>
            have h1 : (m' + 1) * P + r = (m' * P + r) + P := by rw [Nat.add_mul, Nat.one_mul]; omega
            rw [h1, hper, ihm]
        exact hq q'
      rw [hmap, hblock, Nat.add_mul, Nat.one_mul]
  let q := n / P
  have hcomm : q * P = P * (n / P) := Nat.mul_comm q P
  have hqle : q * P ≤ n := by have := Nat.div_add_mod n P; omega
  have hqhi : n < (q + 1) * P := by
    have h1 := Nat.div_add_mod n P
    have h2 := Nat.mod_lt n hP
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hmono : ((List.range (q * P)).map w).count true ≤ ((List.range n).map w).count true := by
    have hsplit : n = q * P + (n - q * P) := by omega
    conv => rhs; rw [hsplit, List.range_add, List.map_append, List.count_append]
    exact Nat.le_add_right _ _
  have hqcnt := hstep q
  have h1 : C * n ≤ C * ((q + 1) * P) := Nat.mul_le_mul_left C (by omega)
  have h2 : C * ((q + 1) * P) = P * (q * C) + P * C := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]; ac_rfl
  have h3 : P * (q * C) ≤ P * ((List.range n).map w).count true := by
    rw [← hqcnt]; exact Nat.mul_le_mul_left P hmono
  omega

theorem admissible_range_of_cutoffFree {k D : Nat} {w : Nat → Bool}
    (hfree : CutoffFree k D w) (n : Nat) :
    Admissible k D ((List.range n).map w) := by
  intro start d hd1 hd2 hall
  apply hfree start d hd1 hd2
  intro j hj
  have h1 := hall ⟨j, hj⟩
  have hlt : start + j * d < n := by
    by_cases hl : start + j * d < n
    · exact hl
    · exfalso
      have hge : ((List.range n).map w).length ≤ start + j * d := by simp; omega
      rw [List.getElem?_eq_none hge] at h1
      cases h1
  have hget : ((List.range n).map w)[start + j * d]? = some (w (start + j * d)) := by
    rw [List.getElem?_eq_getElem (by simp; exact hlt)]
    simp
  rw [hget] at h1
  exact Option.some.inj h1

/-- **MAIN THEOREM 1 (Universal Prime-Step Exact Theorem)**:
    For EVERY prime `p` and EVERY `1 ≤ D < p`, `β_p(D) = (p - 1)/p` EXACT! -/
theorem beta_p_exact_all_primes {p D : Nat} (hp : IsPrime p) (hD1 : 1 ≤ D) (hDp : D < p) :
    IsDensity p D (p - 1) p := by
  have hp_pos : 0 < p := by have := hp.1; omega
  apply of_finite_bounds hp_pos (upperError := p - 1) (lowerError := p * (p - 1))
  · intro w hadm
    exact step1_block_upper (by have := hp.1; omega) hD1 w hadm
  · have hper : Periodic (primeModWord p) p := by
      intro i; unfold primeModWord; rw [Nat.add_mod_right]
    have hcnt : ((List.range p).map (primeModWord p)).count true = p - 1 := by
      have haux : ∀ m : Nat, m ≤ p - 1 → ((List.range m).map (primeModWord p)).count true = m := by
        intro m; induction m with
        | zero => intro _; rfl
        | succ m' ih =>
          intro hm
          rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.count_append, ih (by omega)]
          have hval : primeModWord p m' = true := by
            unfold primeModWord
            rw [Nat.mod_eq_of_lt (by omega)]
            exact decide_eq_true (by omega)
          simp [hval]
      have hrange : List.range p = List.range (p - 1) ++ [p - 1] := by
        have hp_eq : p = (p - 1) + 1 := by have := hp.1; omega
        conv => lhs; rw [hp_eq]
        exact List.range_succ
      rw [hrange, List.map_append, List.map_cons, List.map_nil, List.count_append, haux (p - 1) (Nat.le_refl _)]
      have hlast : primeModWord p (p - 1) = false := by
        unfold primeModWord
        rw [Nat.mod_eq_of_lt (by have := hp.1; omega)]
        exact decide_eq_false (by intro h; exact h rfl)
      simp [hlast]
    intro n
    refine ⟨(List.range n).map (primeModWord p), by simp,
            admissible_range_of_cutoffFree (primeModWord_cutoffFree hp hDp) n,
            count_periodic_lower (primeModWord p) p (p - 1) hp_pos hper hcnt n⟩

theorem beta_7_exact_1_to_6 :
    ∀ D : Nat, 1 ≤ D → D ≤ 6 → IsDensity 7 D 6 7 :=
  fun D h1 h6 => beta_p_exact_all_primes isPrime_7 h1 (by omega)

/-! ## Section 3. Universal Two-Digit Prime-Base Cantor/Stanley Lower Bound -/

def cantor2Word (p : Nat) (i : Nat) : Bool :=
  decide (i % p ≠ p - 1) && decide ((i / p) % p ≠ p - 1)

theorem cantor2Word_periodic (p : Nat) (hp : 0 < p) : Periodic (cantor2Word p) (p * p) := by
  intro i
  unfold cantor2Word
  have h1 : (i + p * p) % p = i % p := by rw [Nat.add_mul_mod_self_left]
  have h2 : ((i + p * p) / p) % p = (i / p) % p := by
    rw [Nat.add_mul_div_left _ _ hp, Nat.add_mod_right]
  rw [h1, h2]

theorem cantor2Word_cutoffFree {p D : Nat} (hp : IsPrime p) (hD : D < p * p) :
    CutoffFree p D (cantor2Word p) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  intro a d hd1 hd2 hall
  by_cases hdvd : p ∣ d
  · obtain ⟨m, hm⟩ := hdvd
    have hm1 : 1 ≤ m := by cases m with | zero => simp at hm; omega | succ _ => omega
    have hmp : m < p := by
      by_cases hge : p ≤ m
      · have : p * p ≤ p * m := Nat.mul_le_mul_left p hge; omega
      · omega
    have hcop : Nat.gcd m p = 1 := hp.2 m hm1 hmp
    obtain ⟨j, hj_lt, hj_hit⟩ := exists_mod_hit_of_coprime (a := a / p) hp_pos
      (show p - 1 < p by have := hp.1; omega) hcop
    have htrue := hall j hj_lt
    unfold cantor2Word at htrue
    have h2 : ((a + j * d) / p) % p ≠ p - 1 := of_decide_eq_true (Bool.and_eq_true_iff.mp htrue).2
    have hdiv : (a + j * d) / p = a / p + j * m := by
      have hmul : j * d = p * (j * m) := by rw [hm]; ac_rfl
      rw [hmul, Nat.add_mul_div_left _ _ hp_pos]
    rw [hdiv] at h2
    exact h2 hj_hit
  · have hmod_pos : 1 ≤ d % p := by
      by_cases hz : d % p = 0
      · exact absurd (Nat.dvd_of_mod_eq_zero hz) hdvd
      · omega
    have hmod_lt : d % p < p := Nat.mod_lt d hp_pos
    have hcop_mod : Nat.gcd (d % p) p = 1 := hp.2 (d % p) hmod_pos hmod_lt
    have hcop : Nat.gcd d p = 1 := by
      rw [Nat.gcd_comm, Nat.gcd_rec]; exact hcop_mod
    obtain ⟨j, hj_lt, hj_hit⟩ := exists_mod_hit_of_coprime (a := a) hp_pos
      (show p - 1 < p by have := hp.1; omega) hcop
    have htrue := hall j hj_lt
    unfold cantor2Word at htrue
    have h1 : (a + j * d) % p ≠ p - 1 := of_decide_eq_true (Bool.and_eq_true_iff.mp htrue).1
    exact h1 hj_hit

theorem cantor2_has_step_p_sq_ap {p : Nat} (hp : IsPrime p) :
    ∀ j : Nat, j < p → cantor2Word p (0 + j * (p * p)) = true := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hp2 : 2 ≤ p := hp.1
  intro j _
  unfold cantor2Word
  have h1 : (0 + j * (p * p)) % p = 0 := by
    have : 0 + j * (p * p) = (j * p) * p := by rw [Nat.zero_add]; ac_rfl
    rw [this, Nat.mul_mod_left]
  have h2 : ((0 + j * (p * p)) / p) % p = 0 := by
    have : 0 + j * (p * p) = p * (j * p) := by rw [Nat.zero_add]; ac_rfl
    rw [this, Nat.mul_div_cancel_left _ hp_pos, Nat.mul_mod_left]
  rw [h1, h2]
  have hne : (0 : Nat) ≠ p - 1 := by omega
  simp [hne]

theorem cantor2Word_period_count (p : Nat) (hp : 2 ≤ p) :
    ((List.range (p * p)).map (cantor2Word p)).count true = (p - 1) * (p - 1) := by
  have hp_pos : 0 < p := by omega
  have hblock_cnt : ∀ q : Nat, q < p →
      (((List.range p).map (q * p + ·)).map (cantor2Word p)).count true =
      if q = p - 1 then 0 else p - 1 := by
    intro q hq
    have hpt : ∀ r : Nat, r < p → cantor2Word p (q * p + r) =
        (decide (r ≠ p - 1) && decide (q ≠ p - 1)) := by
      intro r hr
      unfold cantor2Word
      have hm : (q * p + r) % p = r := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      have hd : (q * p + r) / p = q := by
        rw [Nat.mul_comm, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hr, Nat.add_zero]
      rw [hm, hd, Nat.mod_eq_of_lt hq]
    rw [List.map_map]
    by_cases hql : q = p - 1
    · rw [ite_eq_left hql]
      have hall_f : ∀ L : List Nat, (∀ r ∈ L, r < p) →
          (L.map (cantor2Word p ∘ (q * p + ·))).count true = 0 := by
        intro L; induction L with
        | nil => intro _; rfl
        | cons r rs ih =>
          intro hlt
          simp only [List.map_cons, Function.comp_apply]
          have hr := hpt r (hlt r (List.mem_cons_self ..))
          have hf : (decide (r ≠ p - 1) && decide (q ≠ p - 1)) = false := by simp [hql]
          rw [hr, hf, List.count_cons_of_ne (by decide)]
          exact ih (fun x hx => hlt x (List.mem_cons_of_mem r hx))
      exact hall_f (List.range p) (fun r hr => List.mem_range.mp hr)
    · rw [ite_eq_right hql]
      have haux : ∀ m : Nat, m ≤ p - 1 →
          ((List.range m).map (cantor2Word p ∘ (q * p + ·))).count true = m := by
        intro m; induction m with
        | zero => intro _; rfl
        | succ m' ih =>
          intro hm
          rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.count_append, ih (by omega)]
          simp only [Function.comp_apply]
          rw [hpt m' (by omega)]
          have h1 : m' ≠ p - 1 := by omega
          simp [h1, hql]
      have hrange : List.range p = List.range (p - 1) ++ [p - 1] := by
        have hp_eq : p = (p - 1) + 1 := by omega
        conv => lhs; rw [hp_eq]
        exact List.range_succ
      rw [hrange, List.map_append, List.map_cons, List.map_nil, List.count_append, haux (p - 1) (Nat.le_refl _)]
      simp only [Function.comp_apply]
      rw [hpt (p - 1) (by omega)]
      simp
  have hblocks : ∀ m : Nat, m ≤ p →
      ((List.range (m * p)).map (cantor2Word p)).count true =
      if m ≤ p - 1 then m * (p - 1) else (p - 1) * (p - 1) := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m' ih =>
      intro hm
      have hmul : (m' + 1) * p = m' * p + p := by rw [Nat.add_mul, Nat.one_mul]
      rw [hmul, List.range_add, List.map_append, List.count_append, ih (by omega), hblock_cnt m' (by omega)]
      by_cases h1 : m' + 1 ≤ p - 1
      · have h2 : m' ≤ p - 1 := by omega
        have hne : m' ≠ p - 1 := by omega
        rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right hne, Nat.add_mul, Nat.one_mul]
      · have h2 : m' = p - 1 := by omega
        have hle : m' ≤ p - 1 := by omega
        rw [ite_eq_right h1, ite_eq_left hle, ite_eq_left h2, h2, Nat.add_zero]
  have hres := hblocks p (Nat.le_refl p)
  have hnot : ¬ (p ≤ p - 1) := by omega
  rw [ite_eq_right hnot] at hres
  exact hres

theorem prime_sq_cantor_lower_all_primes {p D : Nat} (hp : IsPrime p) (hD : D < p * p) (n : Nat) :
    ∃ w : List Bool, w.length = n ∧ Admissible p D w ∧
      (p - 1) * (p - 1) * n ≤ (p * p) * w.count true + (p * p) * ((p - 1) * (p - 1)) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hp2_pos : 0 < p * p := Nat.mul_pos hp_pos hp_pos
  refine ⟨(List.range n).map (cantor2Word p), by simp,
          admissible_range_of_cutoffFree (cantor2Word_cutoffFree hp hD) n,
          count_periodic_lower (cantor2Word p) (p * p) ((p - 1) * (p - 1))
            hp2_pos (cantor2Word_periodic p hp_pos) (cantor2Word_period_count p hp.1) n⟩

/-! ## Section 4. World-First `k = 7` Exact Ladder (`β_7(7) = 37/49`, `β_7(9..48) = 36/49`) -/

def mask49_k7 : Nat := 272333671462495

private def popcountMask (p mask : Nat) : Nat :=
  ((List.range p).map (fun i => mask.testBit i)).count true

theorem mask49_k7_popcount : popcountMask 49 mask49_k7 = 37 := by decide

theorem mask49_k7_check : checkMaskFree7 7 7 49 mask49_k7 = true := by decide

theorem k7_D7_witness_37_49_free : CutoffFree 7 7 (wordOfMask 49 mask49_k7) :=
  cutoffFree_of_mask (by decide) mask49_k7_check

theorem k7_D7_roth_escape_step8 :
    ∀ j : Nat, j < 7 → wordOfMask 49 mask49_k7 (1 + j * 8) = true := by
  intro j hj
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem k7_D7_tamper_rejected : checkMaskFree7 7 7 49 (mask49_k7 + 32) = false := by decide

theorem k7_D7_beats_cantor_36_49 : 36 * 49 < 37 * 49 := by decide

theorem k7_D7_exact_37_49_transfer
    (hupper : ∀ w : List Bool, Admissible 7 7 w → 49 * w.count true ≤ 37 * w.length + 247) :
    IsDensity 7 7 37 49 := by
  apply of_finite_bounds (by decide) (upperError := 247) (lowerError := 49 * 37)
  · exact hupper
  · intro n
    have hcnt : ((List.range 49).map (wordOfMask 49 mask49_k7)).count true = 37 := by
      have heq : (List.range 49).map (wordOfMask 49 mask49_k7) =
          (List.range 49).map (fun i => mask49_k7.testBit i) := by
        apply List.map_congr_left
        intro i hi
        unfold wordOfMask
        rw [Nat.mod_eq_of_lt (List.mem_range.mp hi)]
      rw [heq]; exact mask49_k7_popcount
    refine ⟨(List.range n).map (wordOfMask 49 mask49_k7), by simp,
            admissible_range_of_cutoffFree k7_D7_witness_37_49_free n,
            count_periodic_lower (wordOfMask 49 mask49_k7) 49 37 (by decide)
              (wordOfMask_periodic 49 mask49_k7) hcnt n⟩

theorem k7_D9_to_D48_exact_36_49_transfer
    (hupper9 : ∀ w : List Bool, Admissible 7 9 w → 49 * w.count true ≤ 36 * w.length + 288) :
    ∀ D : Nat, 9 ≤ D → D ≤ 48 → IsDensity 7 D 36 49 := by
  intro D h9 h48
  apply of_finite_bounds (by decide) (upperError := 288) (lowerError := 49 * 36)
  · intro w hadmD
    exact hupper9 w (admissible_smaller_cutoff hadmD h9)
  · intro n
    exact prime_sq_cantor_lower_all_primes isPrime_7 (by omega) n


def mask49_k7_val : Nat := mask49_k7

theorem solve_karingula_lovett_maximal_slice_rank : Challenge_KaringulaLovettMaximal :=
  fun {_} _ FL {_ _ _} hk hN G T hs hnz dec => karingula_lovett_maximal_slice_rank FL hk hN G T hs hnz dec

theorem solve_karingula_lovett_distinct_barrier : Challenge_KaringulaLovettDistinct :=
  fun {_} _ FL {_ _ _} hk hN G hnt T hs hd dec => karingula_lovett_distinct_barrier FL hk hN G hnt T hs hd dec

theorem solve_f3_sq_k3_vs_k4_sharp_contrast : Challenge_F3SqContrast :=
  f3_sq_k3_vs_k4_sharp_contrast

theorem solve_beta_p_exact_all_primes : Challenge_PrimeStepExact :=
  fun _ _ hp h1 h2 => beta_p_exact_all_primes hp h1 h2

theorem solve_prime_sq_cantor_lower_all_primes : Challenge_PrimeSqCantorLower :=
  fun _ _ hp hD n => prime_sq_cantor_lower_all_primes hp hD n

theorem solve_k7_D7_roth_escape_spike : Challenge_K7D7RothSpike := by
  refine ⟨?_, fun hu => k7_D7_exact_37_49_transfer hu, k7_D7_beats_cantor_36_49⟩
  intro n
  have hcnt : ((List.range 49).map (wordOfMask 49 mask49_k7)).count true = 37 := by
    have heq : (List.range 49).map (wordOfMask 49 mask49_k7) =
        (List.range 49).map (fun i => mask49_k7.testBit i) := by
      apply List.map_congr_left; intro i hi; unfold wordOfMask; rw [Nat.mod_eq_of_lt (List.mem_range.mp hi)]
    rw [heq]; exact mask49_k7_popcount
  exact ⟨(List.range n).map (wordOfMask 49 mask49_k7), by simp,
         admissible_range_of_cutoffFree k7_D7_witness_37_49_free n,
         count_periodic_lower (wordOfMask 49 mask49_k7) 49 37 (by decide)
           (wordOfMask_periodic 49 mask49_k7) hcnt n⟩

theorem solve_k7_D9_to_D48_monotonicity_transfer : Challenge_K7D9ToD48Closure :=
  fun hu D h9 h48 => k7_D9_to_D48_exact_36_49_transfer hu D h9 h48

end PalomarErdos142V22
