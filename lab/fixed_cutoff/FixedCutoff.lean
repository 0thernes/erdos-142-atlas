/-
SPDX-License-Identifier: Apache-2.0
Fixed cutoffs and growing progression lengths. Lean 4.35.0, bundled library only.
A hole is an unoccupied integer. Indices and positions start at zero.
-/
import Std

set_option autoImplicit false
namespace FixedCutoff

/-- Strictly increasing holes meeting every allowed progression. -/
structure Hits (k D : Nat) (h : Nat → Nat) : Prop where
  strict : ∀ i j, i < j → h i < h j
  meets : ∀ a d, 1 ≤ d → d ≤ D → ∃ i j, j < k ∧ h i = a + j*d

/-- q is a legal spacing. Every larger candidate has a small divisor ≤ R. -/
structure Sieve (k D q R : Nat) : Prop where
  positive : 0 < q
  short : q ≤ k
  radius : 1 ≤ R ∧ R ≤ D
  clean : ∀ d, 2 ≤ d → d ≤ D → ¬ d ∣ q
  cover : ∀ g, q < g → g ≤ k → ∃ d, 2 ≤ d ∧ d ≤ R ∧ d ∣ g

private theorem cardinal (xs ys : List Nat) (nd : xs.Nodup)
    (sub : ∀ a ∈ xs, a ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, nd'⟩ := List.nodup_cons.mp nd
    have mem := sub x (List.mem_cons_self ..)
    have small := ih (ys.erase x) nd' (by
      intro a ha
      have ne : a ≠ x := by intro eq; subst a; exact hx ha
      exact (List.mem_erase_of_ne ne).mpr (sub a (List.mem_cons_of_mem _ ha)))
    rw [List.length_erase_of_mem mem] at small
    have pos : 0 < ys.length := by cases ys <;> simp_all
    rw [List.length_cons]
    omega

private theorem missing (d : Nat) (hd : 2 ≤ d) (f : Nat → Nat) :
    ∃ r < d, ∀ j, j < d-1 → f j ≠ r := by
  apply Classical.byContradiction
  intro fail
  have sub : ∀ a ∈ List.range d, a ∈ (List.range (d-1)).map f := by
    intro a ha
    apply Classical.byContradiction
    intro absent
    apply fail
    refine ⟨a, List.mem_range.mp ha, ?_⟩
    intro j hj he
    exact absent (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, he⟩)
  have := cardinal _ _ List.nodup_range sub
  simp only [List.length_map, List.length_range] at this
  omega

variable {k D R q t : Nat} {h : Nat → Nat}

theorem gap (hit : Hits k D h) (pos : 1 ≤ D) (i : Nat) :
    h (i+1) ≤ h i + k := by
  obtain ⟨m,j,hj,e⟩ := hit.meets (h i+1) 1 (by decide) pos
  rw [Nat.mul_one] at e
  by_cases hm : m ≤ i
  · rcases Nat.eq_or_lt_of_le hm with rfl | hlt
    · omega
    · have := hit.strict m i hlt; omega
  · rcases Nat.eq_or_lt_of_le (show i+1 ≤ m by omega) with eq | lt
    · rw [eq]; omega
    · have := hit.strict _ _ lt; omega

/-- Two of the d interior holes coincide modulo d. The open interval
between the flanking holes must therefore have fewer than d*k sites. -/
theorem collision (hit : Hits k D h) (i d : Nat) (hd : 2 ≤ d) (hi : d ≤ D)
    (div : d ∣ h (i+2) - h (i+1)) :
    h (i+(d+1)) ≤ h i + d*k := by
  let a := h i + 1
  let f := fun j => (h (i+2+j) - a) % d
  obtain ⟨r,hr,miss⟩ := missing d hd f
  obtain ⟨m,j,hj,e⟩ := hit.meets (a+r) d (by omega) hi
  have fmr : (h m - a) % d = r := by
    rw [e, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hr]
  have lo : i < m := by
    dsimp [a] at e
    by_cases eq : i = m
    · subst m; omega
    by_cases lt : m < i
    · have := hit.strict _ _ lt; omega
    omega
  have ge : i+(d+1) ≤ m := by
    apply Classical.byContradiction
    intro small
    by_cases fst : m = i+1
    · subst m
      have h1 : a ≤ h (i+1) := hit.strict i _ (Nat.lt_succ_self _)
      have h2 := hit.strict (i+1) (i+2) (by omega)
      obtain ⟨b,hb⟩ := div
      apply miss 0 (by omega)
      change (h (i+2) - a) % d = r
      rw [show h (i+2) - a = h (i+1) - a + d*b by omega,
          Nat.add_mul_mod_self_left, fmr]
    · apply miss (m-(i+2)) (by omega)
      unfold f
      rw [show i+2+(m-(i+2)) = m by omega, fmr]
  have stop : h (i+(d+1)) ≤ h m := by
    rcases Nat.eq_or_lt_of_le ge with eq | lt
    · exact Nat.le_of_eq (congrArg h eq)
    · exact Nat.le_of_lt (hit.strict _ _ lt)
  have close := Nat.mul_le_mul_right d hj
  rw [Nat.succ_mul, Nat.mul_comm k d] at close
  dsimp [a] at e
  omega

/-- Number of gaps larger than the sieve spacing before index n. -/
def excess (h : Nat → Nat) (q : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => excess h q n + if h n + q < h (n+1) then 1 else 0

def charged (h : Nat → Nat) (q t i : Nat) := h i + excess h q i * t

def potential (h : Nat → Nat) (q t i : Nat) :=
  max (charged h q t i + q) (charged h q t (i+1))

private theorem account (h : Nat → Nat) (q t i n : Nat) :
    excess h q (i+n) * t ≤ excess h q i * t + n*t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, excess, Nat.add_mul, Nat.succ_mul]
    split <;> simp only [Nat.one_mul, Nat.zero_mul] <;> omega

private theorem next (hit : Hits k D h) (s : Sieve k D q R) (t i : Nat) :
    potential h q t i ≤ charged h q t i + (k+t) := by
  have hstep := gap hit (Nat.le_trans s.radius.1 s.radius.2) i
  have pay := account h q t i 1
  rw [Nat.one_mul] at pay
  have := s.short
  unfold potential charged
  omega

/-- At least one jump, of at most R+1 indices, respects the linear budget. -/
theorem jump (hit : Hits k D h) (s : Sieve k D q R)
    (room : (R+2)*(k-q+t) ≤ k) (i : Nat) :
    ∃ m, 0 < m ∧ m ≤ R+1 ∧
      potential h q t (i+m) ≤ potential h q t i + m*q := by
  by_cases bad : h (i+1) + q < h (i+2)
  · have len := gap hit (Nat.le_trans s.radius.1 s.radius.2) (i+1)
    rw [show i+1+1 = i+2 by rfl] at len
    obtain ⟨d,hd,hr,hdiv⟩ := s.cover (h (i+2) - h (i+1)) (by omega) (by omega)
    have span := collision hit i d hd (Nat.le_trans hr s.radius.2) hdiv
    have pay := account h q t i (d+1)
    have after := next hit s t (i+(d+1))
    have before : charged h q t i + q ≤ potential h q t i := Nat.le_max_left ..
    have room' := Nat.le_trans (Nat.mul_le_mul_right (k-q+t)
      (show d+2 ≤ R+2 by omega)) room
    have split : k + t = q + (k-q+t) := by have := s.short; omega
    have cost : (d+2)*(k+t) ≤ (d+2)*q + k := by
      rw [split, Nat.mul_add]
      omega
    simp only [Nat.add_mul, Nat.mul_add, Nat.two_mul] at cost
    refine ⟨d+1, by omega, by omega, ?_⟩
    rw [Nat.succ_mul] at pay
    rw [Nat.succ_mul]
    unfold charged at before after
    omega
  · refine ⟨1, by decide, by omega, ?_⟩
    have eq : excess h q (i+2) = excess h q (i+1) := by
      rw [excess, ite_eq_right bad, Nat.add_zero]
    rw [Nat.one_mul]
    unfold potential charged
    rw [show i+1+1 = i+2 by rfl, eq]
    omega

private theorem advance (hit : Hits k D h) (s : Sieve k D q R)
    (room : (R+2)*(k-q+t) ≤ k) (n i : Nat) :
    charged h q t (i+n+1) ≤ potential h q t i + n*q + R*(k-q+t) := by
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    by_cases short : n ≤ R
    · have unit (j : Nat) : charged h q t (j+1) ≤ charged h q t j + (k+t) :=
        Nat.le_trans (Nat.le_max_right ..) (next hit s t j)
      have bound : ∀ z, charged h q t (i+1+z) ≤ charged h q t (i+1) + z*(k+t) := by
        intro z
        induction z with
        | zero => simp
        | succ z hz =>
          rw [← Nat.add_assoc, Nat.succ_mul]
          have := unit (i+1+z)
          omega
      have init : charged h q t (i+1) ≤ potential h q t i := Nat.le_max_right ..
      have cost := Nat.mul_le_mul_right (k-q+t) short
      have b := bound n
      rw [show i+1+n = i+n+1 by omega,
          show k+t = q+(k-q+t) by have := s.short; omega, Nat.mul_add] at b
      omega
    · obtain ⟨m,hm,hR,step⟩ := jump hit s room i
      have hh := ih (n-m) (by omega) (i+m)
      rw [show i+m+(n-m) = i+n by omega] at hh
      have split : m*q+(n-m)*q = n*q := by
        rw [← Nat.add_mul, show m+(n-m) = n by omega]
      omega

theorem stability (hit : Hits k D h) (s : Sieve k D q R)
    (room : (R+2)*(k-q+t) ≤ k) (n : Nat) :
    h n + excess h q n*t ≤ h 0 + n*q + (R+1)*(k-q+t) := by
  cases n with
  | zero => simp [excess]
  | succ n =>
    have a := advance hit s room n 0
    rw [Nat.zero_add] at a
    have b := next hit s t 0
    unfold charged at a b
    rw [excess, Nat.zero_mul] at b
    rw [Nat.succ_mul, Nat.succ_mul]
    have := s.short
    omega

#print axioms stability


/-- The modular construction. The finite permutation argument follows the
Atlas proof in lean/CutoffUniversalCompositeLaws.lean (Apache-2.0). -/
theorem lattice (s : Sieve k D q R) : Hits k D (fun i => i*q) := by
  refine ⟨fun _ _ lt => Nat.mul_lt_mul_of_pos_right lt s.positive, ?_⟩
  intro a d hd hi
  have co : Nat.Coprime q d := by
    have pos := Nat.gcd_pos_of_pos_left d s.positive
    have le := Nat.le_of_dvd hd (Nat.gcd_dvd_right q d)
    change Nat.gcd q d = 1
    by_cases h2 : 2 ≤ Nat.gcd q d
    · exact (s.clean _ h2 (Nat.le_trans le hi) (Nat.gcd_dvd_left ..)).elim
    omega
  let f := fun j => (a + j*d) % q
  have inj (x y : Nat) (xy : x ≤ y) (hy : y < q) (eq : f x = f y) : x = y := by
    have hdvd : q ∣ (y-x)*d := by
      refine ⟨(a+y*d)/q - (a+x*d)/q, ?_⟩
      have hx := Nat.div_add_mod (a+x*d) q
      have hyy := Nat.div_add_mod (a+y*d) q
      unfold f at eq
      rw [Nat.mul_sub, Nat.sub_mul]
      omega
    have div := co.dvd_of_dvd_mul_right hdvd
    by_cases pos : 0 < y-x
    · have := Nat.le_of_dvd pos div; omega
    omega
  have nd (xs : List Nat) (ok : xs.Nodup) (sub : ∀ x ∈ xs, x < q) :
      (xs.map f).Nodup := by
    induction xs with
    | nil => exact List.nodup_nil
    | cons x xs ih =>
      obtain ⟨ab,tail⟩ := List.nodup_cons.mp ok
      have rest : ∀ v ∈ xs, v < q := fun v hv => sub v (List.mem_cons_of_mem x hv)
      refine List.nodup_cons.mpr ⟨?_, ih tail rest⟩
      intro mem
      obtain ⟨v,hv,eq⟩ := List.mem_map.mp mem
      have same : v = x := by
        rcases Nat.le_total v x with l | r
        · exact inj v x l (sub _ (List.mem_cons_self ..)) eq
        · exact (inj x v r (rest v hv) eq.symm).symm
      exact ab (same ▸ hv)
  have mem : 0 ∈ (List.range q).map f := by
    apply Classical.byContradiction
    intro fail
    have sub : ∀ x ∈ (List.range q).map f, x ∈ (List.range q).erase 0 := by
      intro x hx
      have ne : x ≠ 0 := by intro e; subst x; exact fail hx
      apply (List.mem_erase_of_ne ne).mpr
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
      exact List.mem_range.mpr (Nat.mod_lt _ s.positive)
    have le := cardinal _ _ (nd _ List.nodup_range (fun _ hx => List.mem_range.mp hx)) sub
    rw [List.length_erase_of_mem (List.mem_range.mpr s.positive),
        List.length_map, List.length_range] at le
    have := s.positive
    omega
  obtain ⟨j,hj,e⟩ := List.mem_map.mp mem
  obtain ⟨i,hi'⟩ := Nat.dvd_of_mod_eq_zero e
  exact ⟨i,j,Nat.lt_of_lt_of_le (List.mem_range.mp hj) s.short,
    (Nat.mul_comm i q).trans hi'.symm⟩

theorem boundary (hit : Hits k D h) (s : Sieve k D q R)
    (room : (R+2)*(k-q+t) ≤ k) (n : Nat) :
    h n + excess h q n*t ≤ n*q + (k-1) + (R+1)*(k-q+t) := by
  obtain ⟨i,j,hj,e⟩ := hit.meets 0 1 (by decide) (Nat.le_trans s.radius.1 s.radius.2)
  simp at e
  have := stability hit s room n
  cases i with
  | zero => omega
  | succ i => have := hit.strict 0 (i+1) (by omega); omega

#print axioms lattice
#print axioms boundary


variable {p L : Nat}

/-- There are p holes per L sites. The bound has no boundary term. -/
theorem periodic (hit : Hits k D h) (s : Sieve k D q R)
    (room : (R+2)*(k-q+t) ≤ k) (cycle : ∀ i, h (i+p) = h i + L) :
    L + excess h q p*t ≤ p*q := by
  have shift (i : Nat) : excess h q (i+p) = excess h q i + excess h q p := by
    induction i with
    | zero => simp [excess]
    | succ i ih =>
      rw [show i+1+p = i+p+1 by omega, excess, ih, cycle,
          show i+p+1 = i+1+p by omega, cycle, excess]
      have eq : h i + L + q < h (i+1) + L ↔ h i + q < h (i+1) := by omega
      simp only [eq]
      omega
  have repeatCost (n : Nat) :
      charged h q t (n*p) = h 0 + n*(L + excess h q p*t) := by
    induction n with
    | zero => simp [charged, excess]
    | succ n ih =>
      unfold charged at *
      rw [Nat.succ_mul, cycle, shift, Nat.add_mul, Nat.succ_mul]
      omega
  let n := (R+1)*(k-q+t) + 1
  have a := stability hit s room (n*p)
  change charged h q t (n*p) ≤ _ at a
  rw [repeatCost, Nat.mul_assoc n p q] at a
  apply Classical.byContradiction
  intro fail
  have b := Nat.mul_le_mul_left n (show p*q+1 ≤ L + excess h q p*t by omega)
  rw [Nat.mul_succ] at b
  dsimp [n] at *
  omega

theorem rigidity (hit : Hits k D h) (s : Sieve k D q R)
    (room : (R+2)*(k-q+t) ≤ k) (ht : 0 < t) (hp : 0 < p)
    (cycle : ∀ i, h (i+p) = h i + p*q) : ∀ i, h (i+1) = h i + q := by
  have free := periodic hit s room cycle
  have zero : excess h q p = 0 := by
    by_cases pos : 0 < excess h q p
    · have := Nat.mul_pos pos ht; omega
    omega
  have sub (n : Nat) (hn : n ≤ p) : excess h q n = 0 := by
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hn
    have mono (z : Nat) : excess h q n ≤ excess h q (n+z) := by
      induction z with
      | zero => exact Nat.le_refl _
      | succ z ih => rw [← Nat.add_assoc, excess]; omega
    have m := mono b
    rw [← hb, zero] at m
    omega
  have small (i : Nat) : h (i+1) ≤ h i + q := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases lt : i < p
      · have z := sub (i+1) lt
        rw [excess] at z
        split at z <;> omega
      · have b := ih (i-p) (by omega)
        have c := cycle (i-p)
        have d := cycle (i-p+1)
        rw [show i-p+p = i by omega] at c
        rw [show i-p+1+p = i+1 by omega] at d
        omega
  have bound (i n : Nat) : h (i+n) ≤ h i + n*q := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← Nat.add_assoc, Nat.succ_mul]
      have := small (i+n)
      omega
  intro i
  have b := bound (i+1) (p-1)
  rw [show i+1+(p-1) = i+p by omega, cycle, Nat.sub_mul, Nat.one_mul] at b
  have := small i
  have := Nat.mul_le_mul_right q hp
  rw [Nat.one_mul] at this
  omega

#print axioms periodic
#print axioms rigidity


private theorem chooseSpacing {a : Nat} (ha : 0 < a) (hD : 1 ≤ D)
    (clean : ∀ d, 2 ≤ d → d ≤ D → ¬ d ∣ a) (le : a ≤ k) :
    ∃ q, a ≤ q ∧ Sieve k D q D := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases good : ∀ d, 2 ≤ d → d ≤ D → ¬ d ∣ k+1
    · exact ⟨k+1,le,Nat.lt_of_lt_of_le ha le, Nat.le_refl _, ⟨hD,Nat.le_refl _⟩,
        good, fun _ _ _ => by omega⟩
    have bad : ∃ d, 2 ≤ d ∧ d ≤ D ∧ d ∣ k+1 := by
      apply Classical.byContradiction
      intro h
      exact good (fun d lo hi dv => h ⟨d,lo,hi,dv⟩)
    have lt : a ≤ k := by
      by_cases eq : a = k+1
      · rw [eq] at clean; exact (good clean).elim
      omega
    obtain ⟨q,l,s⟩ := ih lt
    refine ⟨q,l,s.positive,Nat.le_succ_of_le s.short,s.radius,s.clean,?_⟩
    intro g hg hi
    rcases Nat.eq_or_lt_of_le hi with rfl | lt'
    · exact bad
    · exact s.cover g hg (by omega)

/-- For fixed D take M to be any positive common multiple of 2 through D.
Beyond the displayed threshold there is always room for a unit penalty. -/
theorem eventual {M : Nat} (hD : 1 ≤ D) (hm : 0 < M)
    (common : ∀ d, 2 ≤ d → d ≤ D → d ∣ M) (large : (D+2)*M ≤ k) :
    ∃ q, Sieve k D q D ∧ (D+2)*(k-q+1) ≤ k := by
  let x := (k-1)/M
  have pos := Nat.mul_pos (show 0 < D+2 by omega) hm
  have balance : M*x + (k-1)%M = k-1 := Nat.div_add_mod _ _
  have rem := Nat.mod_lt (k-1) hm
  have seed (d : Nat) (lo : 2 ≤ d) (hi : d ≤ D) : ¬ d ∣ M*x+1 := by
    intro dv
    have mul : d ∣ M*x := Nat.dvd_mul_right_of_dvd (common d lo hi) _
    have one : d ∣ 1 := (Nat.dvd_add_iff_right mul).mpr dv
    have := Nat.le_of_dvd (by decide : 0 < 1) one
    omega
  obtain ⟨q,ge,s⟩ := chooseSpacing (Nat.succ_pos _) hD seed (show M*x+1 ≤ k by omega)
  refine ⟨q,s,Nat.le_trans (Nat.mul_le_mul_left _ ?_) large⟩
  omega

#print axioms eventual


/-- Count holes in [0,N). -/
def count (h : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => count h n + if h (count h n) = n then 1 else 0

theorem count_spec (hit : Hits k D h) (N i : Nat) : i < count h N ↔ h i < N := by
  induction N generalizing i with
  | zero => simp [count]
  | succ n ih =>
    rw [count]
    have b := ih i
    have c := ih (count h n)
    rcases Nat.lt_trichotomy i (count h n) with lt | eq | gt
    · split <;> omega
    · rw [eq]; split <;> omega
    · have := hit.strict _ _ gt; split <;> omega

/-- Sharp density in integer form. A uniform bound for every admissible
sequence and a matching bound for a single sequence at every prefix. -/
theorem sharp (s : Sieve k D q R) (room : (R+2)*(k-q+t) ≤ k) :
    (∀ g, Hits k D g → ∀ N, N + excess g q (count g N)*t ≤
       count g N*q + (k-1) + (R+1)*(k-q+t)) ∧
    (∃ g, Hits k D g ∧ ∀ N, count g N*q ≤ N+(q-1)) := by
  constructor
  · intro g hit N
    have := count_spec hit N (count g N)
    have b := boundary hit s room (count g N)
    omega
  · refine ⟨_,lattice s,?_⟩
    intro N
    generalize hx : count (fun i => i*q) N = x
    cases x with
    | zero => simp
    | succ x =>
      have b := (count_spec (lattice s) N x).mp (by omega)
      change x*q < N at b
      rw [Nat.succ_mul]
      omega

#print axioms sharp


/-- A finite word occupies [0,N). Values outside that interval are ignored. -/
def Avoids (k D N : Nat) (w : Nat → Bool) : Prop :=
  ∀ a d, 1 ≤ d → d ≤ D → ∃ j, j < k ∧ (N ≤ a+j*d ∨ w (a+j*d) = false)

def zeros (w : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => zeros w n + if w n = false then 1 else 0

private theorem least (P : Nat → Prop) (n : Nat) (pn : P n) :
    ∃ m, P m ∧ ∀ i, P i → m ≤ i := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases b : ∃ i, i < n ∧ P i
    · obtain ⟨i,lt,pi⟩ := b
      exact ih i lt pi
    · refine ⟨n,pn,?_⟩
      intro i pi
      by_cases lt : i < n
      · exact (b ⟨i,lt,pi⟩).elim
      omega

theorem extension {N : Nat} {w : Nat → Bool} (ok : Avoids k D N w) :
    ∃ h, Hits k D h ∧ zeros w N = count h N := by
  let P := fun x => N ≤ x ∨ w x = false
  have existsNext (a : Nat) : ∃ m, (a ≤ m ∧ P m) ∧ ∀ i, a ≤ i ∧ P i → m ≤ i :=
    least _ (a+N) ⟨by omega, Or.inl (by omega)⟩
  let f := fun a => Classical.choose (existsNext a)
  have spec (a : Nat) : (a ≤ f a ∧ P (f a)) ∧ ∀ i, a ≤ i ∧ P i → f a ≤ i :=
    Classical.choose_spec (existsNext a)
  let h : Nat → Nat := Nat.rec (f 0) (fun _ prev => f (prev+1))
  have step (i : Nat) : h i < h (i+1) := (spec (h i+1)).1.1
  have strict (i j : Nat) (lt : i < j) : h i < h j := by
    induction j with
    | zero => omega
    | succ j ih =>
      have := step j
      by_cases eq : i = j
      · subst i; assumption
      have := ih (by omega)
      omega
  have first (a : Nat) : h (count h a) = f a := by
    induction a with
    | zero => rfl
    | succ a ih =>
      rw [count]
      split
      next eq =>
        change f (h (count h a)+1) = f (a+1)
        rw [eq]
      next ne =>
        rw [Nat.add_zero, ih]
        have l := (spec a).1
        have r := (spec (a+1)).1
        have := (spec a).2 _ ⟨by omega,r.2⟩
        have := (spec (a+1)).2 _ ⟨by omega,l.2⟩
        omega
  have atHole (a : Nat) : h (count h a) = a ↔ P a := by
    rw [first]
    constructor
    · intro eq; exact eq ▸ (spec a).1.2
    · intro pa
      exact Nat.le_antisymm ((spec a).2 _ ⟨Nat.le_refl _,pa⟩) (spec a).1.1
  refine ⟨h,⟨strict,?_⟩,?_⟩
  · intro a d lo hi
    obtain ⟨j,hj,miss⟩ := ok a d lo hi
    exact ⟨count h (a+j*d),j,hj,(atHole _).mpr miss⟩
  · have same (n : Nat) (b : n ≤ N) : zeros w n = count h n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [zeros, count, ih (by omega)]
        have eq : h (count h n) = n ↔ w n = false := by
          rw [atHole]; simp [P, show ¬ N ≤ n by omega]
        simp only [eq]
    exact same N (Nat.le_refl _)

/-- Both sides for finite binary words. The lower witness works for all N. -/
theorem finiteWords (s : Sieve k D q R) (room : (R+2)*(k-q+t) ≤ k) :
    (∀ N w, Avoids k D N w → N ≤ zeros w N*q + (k-1) + (R+1)*(k-q+t)) ∧
    (∃ w, ∀ N, Avoids k D N w ∧ zeros w N*q ≤ N+(q-1)) := by
  obtain ⟨upper,g,hit,lower⟩ := sharp s room
  constructor
  · intro N w ok
    obtain ⟨h,hh,eq⟩ := extension ok
    rw [eq]
    have := upper h hh N
    omega
  · let w := fun n => decide (g (count g n) ≠ n)
    refine ⟨w,?_⟩
    intro N
    constructor
    · intro a d lo hi
      obtain ⟨i,j,hj,eq⟩ := hit.meets a d lo hi
      have b := count_spec hit (a+j*d) i
      have c := count_spec hit (a+j*d) (count g (a+j*d))
      have e : count g (a+j*d) = i := by
        by_cases lt : count g (a+j*d) < i
        · have := hit.strict _ _ lt; omega
        omega
      exact ⟨j,hj, Or.inr (by simp [w,e,eq])⟩
    · have same (n : Nat) : zeros w n = count g n := by
        induction n with
        | zero => rfl
        | succ n ih => rw [zeros, count, ih]; simp [w]
      rw [same]
      exact lower N

#print axioms finiteWords


/-- A concrete plateau beyond the two easiest spacings k and k-1. -/
theorem fifteen (lo : 3 ≤ D) (hi : D ≤ 12) :
    Sieve 15 D 13 3 ∧ (3+2)*(15-13+1) ≤ 15 := by
  refine ⟨⟨by decide, by decide, ⟨by decide,lo⟩,?_,?_⟩,by decide⟩
  · intro d a b
    have : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨
        d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · intro g a b
    have : g = 14 ∨ g = 15 := by omega
    rcases this with rfl|rfl
    · exact ⟨2,by decide,by decide,by decide⟩
    · exact ⟨3,by decide,by decide,by decide⟩

/-- The k=10 example from the composite cutoff ladder. -/
def ten (a : Nat) := decide (a%23 ≠ 6 ∧ a%23 ≠ 13 ∧ a%23 ≠ 20)

theorem outside : (∀ N, Avoids 10 3 N ten) ∧ zeros ten 23 * 7 < 23 := by
  refine ⟨?_,by decide⟩
  have check : (List.range 23).all (fun a => [1,2,3].all (fun d =>
      (List.range 10).any (fun j => !ten (a+j*d)))) = true := by decide
  intro N a d lo hi
  have b := List.all_eq_true.mp check (a%23) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have c := List.all_eq_true.mp b d (by simp; omega)
  obtain ⟨j,hj,eq⟩ := List.any_eq_true.mp c
  refine ⟨j,List.mem_range.mp hj,Or.inr ?_⟩
  have m : (a%23 + j*d)%23 = (a + j*d)%23 := Nat.mod_add_mod _ _ _
  unfold ten at *
  rw [m] at eq
  simp at eq ⊢
  omega

#print axioms fifteen
#print axioms outside

end FixedCutoff
