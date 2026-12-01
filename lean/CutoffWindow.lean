import IntervalMaximum
import CutoffDensity

/-! Finite windows and separated periodic witnesses for the bounded-step problem. -/
namespace Erdos142Patched
namespace CutoffWindow

/-- The occupied sites of a finite word, in increasing order. -/
def sites (w : List Bool) : List Nat :=
  (List.range w.length).filter fun i => w[i]? == some true

theorem mem_sites {w : List Bool} {i : Nat} : i ∈ sites w ↔ w[i]? = some true := by
  simp only [sites, List.mem_filter, List.mem_range, beq_iff_eq]
  constructor
  · exact And.right
  · intro h
    exact ⟨List.getElem?_eq_some_iff.mp h |>.1, h⟩

private theorem get_occupied_lt {w : List Bool} {x : Nat} (h : w[x]? = some true) :
    x < w.length := (List.getElem?_eq_some_iff.mp h).1

/-- At precisely these lengths a bounded-step word detects every progression. -/
theorem short_window {k D : Nat} {w : List Bool} (hk : 2 ≤ k)
    (short : w.length ≤ (k-1)*(D+1)) :
    CutoffDensity.Admissible k D w ↔ APFreeList k (sites w) := by
  constructor
  · intro legal a d hd hall
    have last := get_occupied_lt (mem_sites.mp (hall (k-1) (by omega)))
    have small : d ≤ D := by
      by_cases low : d ≤ D
      · exact low
      · have := Nat.mul_le_mul_left (k-1) (show D+1 ≤ d by omega)
        omega
    exact legal a d hd small (fun j => mem_sites.mp (hall j.val j.isLt))
  · intro free a d hd _ hall
    exact free a d hd fun i hi => mem_sites.mpr (hall ⟨i,hi⟩)

/-- Prefix of the periodic word whose occupied residues form the list S. -/
def periodicWord (S : List Nat) (period n : Nat) : List Bool :=
  (List.range n).map fun i => S.contains (i % period)

theorem periodic_at {S : List Nat} {p n i : Nat} :
    (periodicWord S p n)[i]? = some true ↔ i < n ∧ i % p ∈ S := by
  by_cases hi : i < n <;> simp [periodicWord, hi]

/-- A run of occupied sites at spacing at most D cannot jump across D empty sites. -/
theorem padded_admissible {k D L : Nat} {S : List Nat} (h : IntervalAdmissible k L S)
    (n : Nat) : CutoffDensity.Admissible k D (periodicWord S (L+D) n) := by
  intro a d hd hD hall
  have mem (i : Nat) (hi : i < k) : (a + i*d) % (L+D) ∈ S :=
    (periodic_at.mp (hall ⟨i,hi⟩)).2
  have nowrap (i : Nat) (hi : i < k) : (a+i*d)%(L+D) = a%(L+D)+i*d := by
    induction i with
    | zero => simp
    | succ i ih =>
      have lt := h.2.1 _ (mem i (by omega))
      have bound : (a+i*d)%(L+D) + d < L+D := by omega
      rw [Nat.succ_mul, ← Nat.add_assoc, ← Nat.mod_add_mod, Nat.mod_eq_of_lt bound,
        ih (by omega), Nat.add_assoc]
  exact h.2.2 (a%(L+D)) d hd fun i hi => nowrap i hi ▸ mem i hi

/-- The first possible excluded step is D+1. Its k sites start at zero. -/
theorem window_threshold {k D n : Nat} (hk : 2 ≤ k) :
    (∀ w : List Bool, w.length = n → CutoffDensity.Admissible k D w →
      APFreeList k (sites w)) ↔ n ≤ (k-1)*(D+1) := by
  constructor
  · intro all
    by_cases h : n ≤ (k-1)*(D+1)
    · exact h
    · have singleton : IntervalAdmissible k 1 [0] := by
        refine ⟨by decide, by simp, ?_⟩
        intro a d pos terms
        have h0 := terms 0 (by omega)
        have h1 := terms 1 (by omega)
        simp at h0 h1
        omega
      let w := periodicWord [0] (1+D) n
      have free := all w (by simp [w, periodicWord]) (padded_admissible singleton n)
      apply False.elim (free 0 (1+D) (by omega) ?_)
      intro i hi
      apply mem_sites.mpr
      apply periodic_at.mpr
      have small := Nat.mul_le_mul_right (D+1) (show i ≤ k-1 by omega)
      constructor
      · simpa only [Nat.zero_add, Nat.add_comm 1 D] using (show i*(D+1) < n by omega)
      · simp
  · intro short w len legal
    exact (short_window hk (len ▸ short)).mp legal

private theorem period_count {S : List Nat} {p : Nat} (distinct : S.Nodup)
    (bound : ∀ x ∈ S, x < p) : (periodicWord S p p).count true = S.length := by
  let q := (List.range p).filter S.contains
  have fwd : q ⊆ S := fun _ h => List.contains_iff_mem.mp (List.mem_filter.mp h).2
  have back : S ⊆ q := fun x hx =>
    List.mem_filter.mpr ⟨List.mem_range.mpr (bound x hx), List.contains_iff_mem.mpr hx⟩
  have eq : q.length = S.length := Nat.le_antisymm
    ((List.Nodup.sublist List.filter_sublist List.nodup_range).length_le_of_subset fwd)
    (distinct.length_le_of_subset back)
  have same : periodicWord S p p = (List.range p).map S.contains := by
    apply List.map_congr_left
    intro i hi
    rw [Nat.mod_eq_of_lt (List.mem_range.mp hi)]
  rw [same, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  rw [← eq]
  congr 1

/-- Each complete copy contributes one occupied site for each residue in S. -/
theorem count_periods {p : Nat} {S : List Nat} (distinct : S.Nodup)
    (bound : ∀ x ∈ S, x < p) (q : Nat) :
    (periodicWord S p (q*p)).count true = q*S.length := by
  induction q with
  | zero => simp [periodicWord]
  | succ q ih =>
    have periodic : (List.range p).map (fun x => S.contains ((q*p+x)%p)) =
        periodicWord S p p := by simp [periodicWord, Nat.add_mod]
    rw [Nat.succ_mul, periodicWord, List.range_add, List.map_append, List.map_map]
    change ((periodicWord S p (q*p)) ++
      (List.range p).map (fun x => S.contains ((q*p+x)%p))).count true = _
    rw [periodic, List.count_append, ih, period_count distinct bound, Nat.succ_mul]

theorem count_padded_periods {k D L : Nat} {S : List Nat} (h : IntervalAdmissible k L S)
    (q : Nat) : (periodicWord S (L+D) (q*(L+D))).count true = q*S.length :=
  count_periods h.1 (fun x hx => by have := h.2.1 x hx; omega) q

private theorem sites_nodup (w : List Bool) : (sites w).Nodup :=
  List.Nodup.sublist List.filter_sublist List.nodup_range

private theorem sites_count (w : List Bool) : w.count true = (sites w).length := by
  have eq : periodicWord (sites w) w.length w.length = w := by
    apply List.ext_getElem
    · simp [periodicWord]
    · intro i _ hi
      apply Bool.eq_iff_iff.mpr
      simp [periodicWord, Nat.mod_eq_of_lt hi, mem_sites, hi]
  simpa only [eq] using period_count (sites_nodup w)
    (fun _ h => get_occupied_lt (mem_sites.mp h))

private theorem block_bound {k D L q : Nat} (hk : 2 ≤ k) (short : L ≤ (k-1)*(D+1))
    {w : List Bool} (len : w.length = q*L) (legal : CutoffDensity.Admissible k D w) :
    w.count true ≤ q*r k L := by
  induction q generalizing w with
  | zero => simp_all
  | succ q ih =>
    have len' : w.length = q*L + L := len.trans (Nat.succ_mul q L)
    have front : (w.take L).length = L := by simp; omega
    have tail : (w.drop L).length = q*L := by simp; omega
    have headLegal : CutoffDensity.Admissible k D (w.take L) := by
      intro a d hd cut hits
      apply legal a d hd cut
      intro j
      have hj := hits j
      have below := get_occupied_lt hj
      rw [front] at below
      rwa [List.getElem?_take_of_lt below] at hj
    have tailLegal : CutoffDensity.Admissible k D (w.drop L) := by
      intro a d hd cut hits
      apply legal (L+a) d hd cut
      intro j
      simpa [List.getElem?_drop, Nat.add_assoc] using hits j
    have headBound := interval_length_le_r k L (sites (w.take L))
      ⟨sites_nodup _, fun x hx => front ▸ get_occupied_lt (mem_sites.mp hx),
       (short_window hk (by omega)).1 headLegal⟩
    have backBound := ih tail tailLegal
    rw [← List.take_append_drop L w, List.count_append, sites_count (w.take L), Nat.succ_mul]
    omega

private theorem cancel_error {u v e q : Nat} (hq : 0 < q)
    (bound : ((e+1)*u)*q ≤ ((e+1)*v+e)*q) : u ≤ v := by
  have canceled := Nat.le_of_mul_le_mul_right bound hq
  by_cases h : u ≤ v
  · exact h
  · have inc := Nat.mul_le_mul_left (e+1) (show v+1 ≤ u by omega)
    rw [Nat.mul_succ] at inc
    omega

/-- The density of an admissible periodic word bounds any accepted limiting
density below. The cross-multiplied form uses integer counts throughout. -/
theorem density_lower_of_period {k D p a b : Nat} {S : List Nat} (hp : 0 < p)
    (distinct : S.Nodup) (bound : ∀ x ∈ S, x < p)
    (legal : ∀ n, CutoffDensity.Admissible k D (periodicWord S p n))
    (density : CutoffDensity.IsDensity k D a b) : b*S.length ≤ a*p := by
  let t := b*p+1
  obtain ⟨N, every⟩ := density.2 t (by dsimp [t]; omega)
  let q := N+1
  have big : N ≤ q*p := by
    have := Nat.mul_le_mul_left q (show 1 ≤ p from hp)
    rw [Nat.mul_one] at this
    exact Nat.le_trans (Nat.le_succ N) this
  have high := (every (q*p) big).1 (periodicWord S p (q*p))
    (by simp [periodicWord]) (legal _)
  rw [count_periods distinct bound q] at high
  apply cancel_error (e := b*p) (q := q) (by dsimp [q]; omega)
  calc (t*(b*S.length))*q = t*(b*(q*S.length)) := by ac_rfl
       _ ≤ t*(a*(q*p)) + b*(q*p) := high
       _ = (t*(a*p)+b*p)*q := by rw [Nat.add_mul (t*(a*p)) (b*p) q]; ac_rfl

/-- The padding lower bound, cross-multiplied at any accepted rational density. -/
theorem density_lower {k D L a b : Nat} (hk : 1 ≤ k) (hp : 0 < L+D)
    (density : CutoffDensity.IsDensity k D a b) : b*r k L ≤ a*(L+D) := by
  obtain ⟨S, h, length⟩ := interval_r_attained hk L
  simpa only [length] using density_lower_of_period hp h.1
    (fun x hx => by have := h.2.1 x hx; omega) (padded_admissible h) density

/-- Every bounded-step density is at most the ordinary density of a short interval. -/
theorem density_upper {k D L a b : Nat} (hk : 2 ≤ k) (hL : 0 < L)
    (short : L ≤ (k-1)*(D+1)) (density : CutoffDensity.IsDensity k D a b) :
    a*L ≤ b*r k L := by
  let t := b*L+1
  obtain ⟨N, every⟩ := density.2 t (by dsimp [t]; omega)
  let q := N+1
  have big : N ≤ q*L := by
    have := Nat.mul_le_mul_left q (show 1 ≤ L from hL)
    rw [Nat.mul_one] at this
    exact Nat.le_trans (Nat.le_succ N) this
  obtain ⟨w, len, legal, low⟩ := (every (q*L) big).2
  have count := block_bound hk short len legal
  apply cancel_error (e := b*L) (q := q) (by dsimp [q]; omega)
  calc (t*(a*L))*q = t*(a*(q*L)) := by ac_rfl
       _ ≤ t*(b*w.count true)+b*(q*L) := low
       _ ≤ t*(b*(q*r k L))+b*(q*L) := Nat.add_le_add_right
         (Nat.mul_le_mul_left t (Nat.mul_le_mul_left b count)) _
       _ = (t*(b*r k L)+b*L)*q := by rw [Nat.add_mul (t*(b*r k L)) (b*L) q]; ac_rfl

/-- Padding and partitioning give the two sides independently, using lengths n and m. -/
theorem density_sandwich {k D n m a b : Nat} (hk : 2 ≤ k)
    (hp : 0 < n+D) (hm : 0 < m) (short : m ≤ (k-1)*(D+1))
    (density : CutoffDensity.IsDensity k D a b) :
    b*r k n ≤ a*(n+D) ∧ a*m ≤ b*r k m :=
  ⟨density_lower (by omega) hp density, density_upper hk hm short density⟩

#print axioms short_window
#print axioms window_threshold
#print axioms padded_admissible
#print axioms count_periods
#print axioms count_padded_periods
#print axioms density_lower_of_period
#print axioms density_lower
#print axioms density_upper
#print axioms density_sandwich

end CutoffWindow
end Erdos142Patched
