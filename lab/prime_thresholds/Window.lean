-- SPDX-License-Identifier: MIT OR Apache-2.0
-- Alexander Stephen Donahue, 2026
import Lattice
import RunCost

/-!
Arithmetic consequences of singleton blocks in a genuine hitting set.
A sentinel a places the first block at a+1,...,a+p.
-/

namespace Grid142
open Finset

structure SingletonRun (p n a L : ℕ) (H : Finset ℕ) (f : ℕ → ℕ) : Prop where
  edge : a+L*p ≤ n
  bounds : ∀ i, i < L → 1 ≤ f i ∧ f i ≤ p
  single : ∀ i, i < L → ∀ x, a+i*p < x → x ≤ a+(i+1)*p →
    (x ∈ H ↔ x = a+i*p+f i)

variable {p n a L d : ℕ} {H : Finset ℕ} {f : ℕ → ℕ}

def slice (H : Finset ℕ) (a b : ℕ) : Finset ℕ :=
  H.filter fun x => a < x ∧ x ≤ b

/-- Every length-dp window represents all d residue classes. -/
theorem window_hit (hp : 0 < p) (hit : Hit p n H) (hd : 0 < d)
    (hedge : a+d*p ≤ n) (y : ℕ) :
    ∃ x ∈ slice H a (a+d*p), x ≡ y [MOD d] := by
  obtain ⟨r,hr⟩ := (step_permutation hd (Nat.coprime_one_right d) (a+1)).2
    (⟨y%d,Nat.mod_lt _ hd⟩ : Fin d)
  have he : a+1+r.val*1 ≡ y [MOD d] := congrArg Fin.val hr
  rw [Nat.mul_one] at he
  have hend : a+1+r.val+(p-1)*d ≤ a+d*p := by
    have := r.isLt
    rw [Nat.mul_comm d p, Nat.sub_mul,Nat.one_mul]
    have hm := Nat.mul_le_mul_right d hp
    rw [Nat.one_mul] at hm
    omega
  obtain ⟨t,ht,hx⟩ := hit.2 _ d (by omega) hd (hend.trans hedge)
  have hmax := Nat.mul_le_mul_right d (show t ≤ p-1 by omega)
  refine ⟨_, mem_filter.mpr ⟨hx,by omega,by omega⟩, ?_⟩
  exact Nat.ModEq.trans (by simp [Nat.ModEq]) he

/-- Every d-block window contributes at least d hits, including when d=0. -/
theorem window_card (hp : 0 < p) (hit : Hit p n H) (hedge : a+d*p ≤ n) :
    d ≤ (slice H a (a+d*p)).card := by
  by_cases hd : 0 < d
  · have sub : range d ⊆ (slice H a (a+d*p)).image (fun x => x%d) := by
      intro y hy
      obtain ⟨x,hx,he⟩ := window_hit hp hit hd hedge y
      exact mem_image.mpr ⟨x,hx,(show x%d = y%d from he).trans (Nat.mod_eq_of_lt (mem_range.mp hy))⟩
    simpa only [card_range] using (card_le_card sub).trans card_image_le
  · omega

/-- Every hit in a window of a singleton run is the prescribed hit
in one of its d blocks. -/
theorem SingletonRun.locate (run : SingletonRun p n a L H f)
    (hp : 0 < p) {u : ℕ} (hu : u+d ≤ L)
    {x : ℕ} (hx : x ∈ slice H (a+u*p) (a+u*p+d*p)) :
    ∃ j : Fin d, x = a+(u+j.val)*p+f (u+j.val) := by
  obtain ⟨hm,hl,hr⟩ := mem_filter.mp hx
  let y := x-(a+u*p+1)
  let j := y/p
  have hj : j < d := (Nat.div_lt_iff_lt_mul hp).mpr (by unfold y; omega)
  have lo : j*p ≤ y := Nat.div_mul_le_self _ _
  have hi : y < (j+1)*p := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self j)
  refine ⟨⟨j,hj⟩, (run.single (u+j) (by omega) x ?_ ?_).mp hm⟩
  · rw [Nat.add_mul]; unfold y at lo; omega
  · rw [Nat.add_assoc, Nat.add_mul]; unfold y at hi; omega

/-- In a singleton run the residue map of any d consecutive blocks
is a permutation, even when d is not prime. -/
theorem SingletonRun.permutation (run : SingletonRun p n a L H f)
    (hp : 0 < p) (hit : Hit p n H) {u : ℕ} (hd : 0 < d) (hu : u+d ≤ L) :
    Function.Bijective (fun j : Fin d =>
      (⟨(a+(u+j.val)*p+f (u+j.val))%d, Nat.mod_lt _ hd⟩ : Fin d)) := by
  let g := fun j : Fin d => (⟨(a+(u+j.val)*p+f (u+j.val))%d, Nat.mod_lt _ hd⟩ : Fin d)
  have sur : Function.Surjective g := by
    intro y
    have hedge : a+u*p+d*p ≤ n := by
      have h := Nat.mul_le_mul_right p hu
      rw [Nat.add_mul] at h
      have := run.edge
      omega
    obtain ⟨x,hx,he⟩ := window_hit hp hit hd hedge y.val
    obtain ⟨j,rfl⟩ := run.locate hp hu hx
    exact ⟨j,Fin.ext ((show _ % d = y.val % d from he).trans (Nat.mod_eq_of_lt y.isLt))⟩
  exact ⟨Finite.injective_iff_surjective.mpr sur,sur⟩

/-- Comparing overlapping d-windows gives equal residues at distance d. -/
theorem SingletonRun.residue (run : SingletonRun p n a L H f)
    (hp : 0 < p) (hit : Hit p n H) (i : ℕ) (hd : 0 < d) (hi : i+d < L) :
    a+i*p+f i ≡ a+(i+d)*p+f (i+d) [MOD d] := by
  let x := a+i*p+f i
  obtain ⟨j,hj⟩ := (run.permutation hp hit (u := i+1) hd (by omega)).2
    (⟨x%d,Nat.mod_lt _ hd⟩ : Fin d)
  have eq : (a+(i+1+j.val)*p+f (i+1+j.val))%d = x%d := congrArg Fin.val hj
  have hlt := j.isLt
  by_cases he : j.val+1 = d
  · rw [show i+1+j.val = i+d by omega] at eq
    exact eq.symm
  · have hh := (run.permutation hp hit (u := i) hd (by omega)).1
    have e : (⟨j.val+1,by omega⟩ : Fin d) = ⟨0,hd⟩ := by
      apply hh
      apply Fin.ext
      change (a+(i+(j.val+1))*p+f (i+(j.val+1)))%d = (a+(i+0)*p+f (i+0))%d
      rw [show i+(j.val+1)=i+1+j.val by omega,Nat.add_zero]
      exact eq
    have bad : j.val+1 = 0 := congrArg Fin.val e
    omega

/-- The offset difference of any two blocks is divisible by their index distance. -/
theorem SingletonRun.divisible (run : SingletonRun p n a L H f)
    (hp : 0 < p) (hit : Hit p n H) :
    ∀ i j, i < j → j < L → j-i ∣ f i - f j := by
  intro i j hij hj
  have he := run.residue hp hit i (d := j-i) (by omega) (by omega)
  have hbase : a+i*p ≡ a+(i+(j-i))*p [MOD j-i] := by
    rw [Nat.add_mul, ← Nat.add_assoc, Nat.mul_comm (j-i)]
    simp [Nat.ModEq]
  have e : f i ≡ f (i+(j-i)) [MOD j-i] := Nat.ModEq.add_left_cancel hbase he
  rw [Nat.add_sub_of_le hij.le] at e
  by_cases h : f j ≤ f i
  · exact (Nat.modEq_iff_dvd' h).mp e.symm
  · rw [Nat.sub_eq_zero_of_le (by omega : f i ≤ f j)]
    exact dvd_zero _

/-- A gap greater than p between successive prescribed hits misses a unit interval. -/
theorem SingletonRun.monotone (run : SingletonRun p n a L H f)
    (hp : 0 < p) (hit : Hit p n H) : ∀ i j, i ≤ j → j < L → f j ≤ f i := by
  have step : ∀ i, i+1 < L → f (i+1) ≤ f i := by
    intro i hi
    have ⟨hlo,hhi⟩ := run.bounds i (by omega)
    have hedge : a+(i+1+1)*p ≤ n :=
      (Nat.add_le_add_left (Nat.mul_le_mul_right p hi) a).trans run.edge
    rw [Nat.succ_mul, Nat.succ_mul] at hedge
    obtain ⟨t,ht,hx⟩ := hit.2 (a+i*p+f i+1) 1 (by omega) (by decide)
      (by rw [Nat.mul_one]; omega)
    rw [Nat.mul_one] at hx
    by_cases hh : a+i*p+f i+1+t ≤ a+(i+1)*p
    · have := (run.single i (by omega) _ (by omega) hh).mp hx
      omega
    · have he := (run.single (i+1) hi _ (Nat.lt_of_not_ge hh)
        (by rw [Nat.succ_mul,Nat.succ_mul]; omega)).mp hx
      rw [Nat.succ_mul] at he
      omega
  intro i j hij hj
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (step _ hj).trans (ih (by omega))

/-- For odd p the offsets must have the same parity across a singleton run. -/
theorem SingletonRun.parity (run : SingletonRun p n a L H f)
    (odd : p % 2 = 1) (hit : Hit p n H) :
    ∀ i, i < L-1 → (f i - f (i+1)) % 2 = 0 := by
  intro i hi
  have inj := (run.permutation (by omega) hit (u := i) (d := 2) (by decide) (by omega)).1
  have hne : (a+i*p+f i)%2 ≠ (a+(i+1)*p+f (i+1))%2 := by
    intro he
    have h : (0 : Fin 2) = 1 := inj (show _ = _ from Fin.ext he)
    exact (by decide : (0 : Fin 2) ≠ 1) h
  rw [Nat.succ_mul] at hne
  omega

#print axioms window_hit
#print axioms SingletonRun.permutation
#print axioms SingletonRun.divisible
#print axioms SingletonRun.monotone
#print axioms SingletonRun.parity

/-- At most the global two surplus hits can occur in a window of whole blocks. -/
theorem window_budget {b u : ℕ} (hp : 0 < p) (hit : Hit p n H)
    (edge : b+(p-1)*p ≤ n) (bound : H.card ≤ p+1) (fit : u+d ≤ p-1) :
    (slice H (b+u*p) (b+u*p+d*p)).card ≤ d+2 := by
  let A := slice H b (b+u*p)
  let B := slice H (b+u*p) (b+u*p+d*p)
  let C := slice H (b+u*p+d*p) (b+u*p+d*p+(p-1-(u+d))*p)
  have e : b+u*p+d*p+(p-1-(u+d))*p ≤ n := by
    have he := Nat.sub_add_cancel fit
    have h := congrArg (fun x => x*p) he
    rw [Nat.add_mul, Nat.add_mul u d] at h
    omega
  have l : u ≤ A.card := window_card hp hit (by omega)
  have r : p-1-(u+d) ≤ C.card := window_card hp hit e
  have ab : Disjoint A B := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    exact (Nat.not_lt_of_le (mem_filter.mp hx).2.2) (mem_filter.mp hy).2.1
  have abc : Disjoint (A ∪ B) C := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    have := (mem_filter.mp hy).2.1
    rcases mem_union.mp hx with h|h <;> have := (mem_filter.mp h).2.2 <;> omega
  have sub : A ∪ B ∪ C ⊆ H := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · rcases mem_union.mp h with g|g <;> exact (mem_filter.mp g).1
    · exact (mem_filter.mp h).1
  have c := (card_le_card sub).trans bound
  rw [card_union_of_disjoint abc, card_union_of_disjoint ab] at c
  change B.card ≤ d+2
  omega

/-- Three distinct later occurrences of residues force at least d+3 hits. -/
theorem three_repeats (hp : 0 < p) (hit : Hit p n H) (hd : 0 < d)
    (hedge : a+d*p ≤ n) (T : Finset ℕ) (size : T.card = 3)
    (pairs : ∀ x ∈ T, x ∈ slice H a (a+d*p) ∧
      ∃ y ∈ slice H a (a+d*p), y < x ∧ y ≡ x [MOD d]) :
    d+3 ≤ (slice H a (a+d*p)).card := by
  let S := slice H a (a+d*p)
  have sub : T ⊆ S := fun x hx => (pairs x hx).1
  have all : range d ⊆ (S \ T).image (fun x => x%d) := by
    intro r hr
    let F := S.filter (fun x => x%d = r)
    have ok : F.Nonempty := by
      obtain ⟨x,hx,he⟩ := window_hit hp hit hd hedge r
      exact ⟨x, mem_filter.mpr ⟨hx,(show x%d=r%d from he).trans (Nat.mod_eq_of_lt (mem_range.mp hr))⟩⟩
    have ⟨hm,he⟩ := mem_filter.mp (F.min'_mem ok)
    refine mem_image.mpr ⟨_,mem_sdiff.mpr ⟨hm,?_⟩,he⟩
    intro ht
    obtain ⟨y,hy,hlt,heq⟩ := (pairs _ ht).2
    have hh : y ∈ F := mem_filter.mpr ⟨hy,(show y%d = (F.min' ok)%d from heq).trans he⟩
    exact (Nat.not_lt_of_le (F.min'_le _ hh)) hlt
  have c := (card_le_card all).trans card_image_le
  have le := card_le_card sub
  rw [card_range,card_sdiff_of_subset sub] at c
  change d+3 ≤ S.card
  omega

def posAt (p a : ℕ) (f : ℕ → ℕ) (i : ℕ) := a+i*p+f i

theorem SingletonRun.on_site (run : SingletonRun p n a L H f) {i : ℕ} (hi : i < L) :
    posAt p a f i ∈ H ∧ a < posAt p a f i ∧ posAt p a f i ≤ a+L*p := by
  have ⟨lo,hi'⟩ := run.bounds i hi
  have hu := Nat.mul_le_mul_right p (show i+1 ≤ L by omega)
  have hb : a+i*p+f i ≤ a+(i+1)*p := by rw [Nat.succ_mul]; omega
  exact ⟨(run.single i hi _ (by omega) hb).mpr rfl,by unfold posAt; omega,by unfold posAt; omega⟩

theorem SingletonRun.ordered (run : SingletonRun p n a L H f) {i j : ℕ}
    (hij : i < j) (hj : j < L) : posAt p a f i < posAt p a f j := by
  have hi := (run.bounds i (by omega)).2
  have hj' := (run.bounds j hj).1
  have h := Nat.mul_le_mul_right p hij
  rw [Nat.succ_mul] at h
  unfold posAt
  omega

#print axioms window_budget
#print axioms three_repeats

/-- Adjacent hits in a singleton run cannot be congruent modulo any
d between 2 and L. Choose a d-window containing both. -/
theorem SingletonRun.adjacent_distinct (run : SingletonRun p n a L H f)
    (hp : 0 < p) (hit : Hit p n H) {i : ℕ} (hi : i+1 < L)
    (hd : 2 ≤ d) (hdL : d ≤ L) :
    ¬ posAt p a f i ≡ posAt p a f (i+1) [MOD d] := by
  intro he
  let u := min i (L-d)
  have hu : u+d ≤ L := by unfold u; omega
  have hr : i-u+1 < d := by unfold u; omega
  have hui : u+(i-u) = i := by unfold u; omega
  have inj := (run.permutation hp hit (u := u) (d := d) (by omega) hu).1
  have h : (⟨i-u, by omega⟩ : Fin d) = ⟨i-u+1,hr⟩ := by
    apply inj
    apply Fin.ext
    change (posAt p a f (u+(i-u)))%d = (posAt p a f (u+(i-u+1)))%d
    rw [← Nat.add_assoc u (i-u),hui]
    exact he
  have : i-u = i-u+1 := congrArg Fin.val h
  omega

/-- A positive drop corresponds to a positive gap g less than p.
The later hit repeats the earlier residue modulo g. -/
theorem SingletonRun.gap_residue (run : SingletonRun p n a L H f)
    {i g : ℕ} (hi : i+1 < L) (hpos : 0 < f i - f (i+1))
    (hg : g = p-(f i-f (i+1))) :
    posAt p a f i ≡ posAt p a f (i+1) [MOD g] := by
  have lo := (run.bounds (i+1) hi).1
  have hu := (run.bounds i (by omega)).2
  have eq : posAt p a f (i+1) = posAt p a f i + g := by
    unfold posAt
    rw [Nat.succ_mul]
    omega
  rw [eq]
  simp [Nat.ModEq]


/-- In a window longer than the run, three later hits repeating an earlier
residue would use a third surplus point. The global block origin b permits
a short tail on either side. -/
theorem SingletonRun.no_triple (run : SingletonRun p n a L H f)
    (hp : 0 < p) (hit : Hit p n H) {b r : ℕ}
    (edge : b+(p-1)*p ≤ n) (bound : H.card ≤ p+1)
    (start : a = b+r*p) (fit : r+L ≤ p-1)
    (hL : L < d) (hupper : d ≤ p-1)
    {i j k : ℕ} (hij : i < j) (hjk : j < k) (hk : k < L-1)
    (ei : posAt p a f i ≡ posAt p a f (i+1) [MOD d])
    (ej : posAt p a f j ≡ posAt p a f (j+1) [MOD d])
    (ek : posAt p a f k ≡ posAt p a f (k+1) [MOD d]) : False := by
  let u := min r (p-1-d)
  let w := b+u*p
  have hu : u+d ≤ p-1 := by unfold u; omega
  have hl : w ≤ a := by
    rw [start]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right p (min_le_left _ _)) _
  have hr : a+L*p ≤ w+d*p := by
    unfold w
    rw [start, Nat.add_assoc, Nat.add_assoc, ← Nat.add_mul, ← Nat.add_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right p (by unfold u; omega)) _
  have he : w+d*p ≤ n := by
    unfold w
    rw [Nat.add_assoc, ← Nat.add_mul]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right p hu) _).trans edge
  let x := posAt p a f
  have site : ∀ t, t < L → x t ∈ slice H w (w+d*p) := by
    intro t ht
    obtain ⟨hm,ho,hc⟩ := run.on_site ht
    exact mem_filter.mpr ⟨hm,lt_of_le_of_lt hl ho, hc.trans hr⟩
  let T : Finset ℕ := {x (i+1),x (j+1),x (k+1)}
  have size : T.card = 3 := by
    have ij : x (i+1) < x (j+1) := run.ordered (by omega) (by omega)
    have jk : x (j+1) < x (k+1) := run.ordered (by omega) (by omega)
    simp [T,ij.ne,jk.ne,(lt_trans ij jk).ne]
  have rep : ∀ t, t < L-1 → x t ≡ x (t+1) [MOD d] →
      x (t+1) ∈ slice H w (w+d*p) ∧
      ∃ y ∈ slice H w (w+d*p), y < x (t+1) ∧ y ≡ x (t+1) [MOD d] := by
    intro t ht eq
    exact ⟨site _ (by omega),x t,site _ (by omega),run.ordered (by omega) (by omega),eq⟩
  have low := three_repeats hp hit (by omega : 0 < d) he T size (by
    intro y hy
    simp only [T,mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact rep i (by omega) ei
    · exact rep j (by omega) ej
    · exact rep k hk ek)
  have high : (slice H w (w+d*p)).card ≤ d+2 := window_budget hp hit edge bound hu
  omega


theorem SingletonRun.twice (run : SingletonRun p n a L H f)
    (hp : 0 < p) (hit : Hit p n H) {b r : ℕ}
    (edge : b+(p-1)*p ≤ n) (bound : H.card ≤ p+1)
    (start : a = b+r*p) (fit : r+L ≤ p-1) :
    AtMostTwo (fun i => f i - f (i+1)) (L-1) := by
  intro i j k hij hjk hk pos eq1 eq2
  change 0 < f i - f (i+1) at pos
  change f i - f (i+1) = f j - f (j+1) at eq1
  change f j - f (j+1) = f k - f (k+1) at eq2
  let g := p-(f i - f (i+1))
  have lo := (run.bounds (i+1) (by omega)).1
  have hi := (run.bounds i (by omega)).2
  have lo' := (run.bounds (j+1) (by omega)).1
  have mono := run.monotone hp hit (i+1) j hij (by omega)
  have hg : 2 ≤ g := by unfold g; omega
  have hu : g ≤ p-1 := by unfold g; omega
  have ei := run.gap_residue (i := i) (g := g) (by omega) pos rfl
  by_cases short : g ≤ L
  · exact run.adjacent_distinct hp hit (i := i) (by omega) hg short ei
  · apply run.no_triple hp hit edge bound start fit (by omega : L < g) hu hij hjk hk ei
    · exact run.gap_residue (by omega) (by omega) (by unfold g; omega)
    · exact run.gap_residue (by omega) (by omega) (by unfold g; omega)

/-- In an interval containing p−1 aligned full blocks, any singleton run
of length at least (p−3)/3 has constant offsets if p is odd and p ≥ 29. -/
theorem SingletonRun.constant (run : SingletonRun p n a L H f)
    (hp : 29 ≤ p) (odd : p % 2 = 1) (hit : Hit p n H) {b r : ℕ}
    (edge : b+(p-1)*p ≤ n) (bound : H.card ≤ p+1)
    (start : a = b+r*p) (fit : r+L ≤ p-1) (long : p-3 ≤ 3*L) :
    ∀ i, i < L → f i = f 0 := by
  have h : 0 < p := by omega
  have span : f 0 - f (L-1) ≤ p-1 := by
    have := (run.bounds 0 (by omega)).2
    have := (run.bounds (L-1) (by omega)).1
    omega
  exact startup_constant f hp long span (run.monotone h hit) (run.divisible h hit)
    (run.parity odd hit) (run.twice h hit edge bound start fit)

#print axioms SingletonRun.adjacent_distinct
#print axioms SingletonRun.no_triple
#print axioms SingletonRun.twice
#print axioms SingletonRun.constant
end Grid142
