/- SPDX-License-Identifier: Apache-2.0
   Reduction of the sharp triple estimate to maximum vertex degree two.
   The cover branching argument adapts Deletion.lean, preserving Far
   on every restricted family and requiring all short traces to be hit. -/
import Deletion
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

open Finset E1.Cover E1.Deletion
namespace E1.Sharp
noncomputable section
variable {V : Type*} [DecidableEq V]

def LowDegree (V : Type*) [DecidableEq V] (g : ℝ) : Prop :=
  ∀ (U : Finset V) (F : Finset (Finset V)) (t m : ℕ),
    (∀ e ∈ F, e ⊆ U ∧ e.card = 3) →
    (∀ x : V, (F.filter fun e => x ∈ e).card ≤ 2) →
    (∀ s ∈ covers U F, t ≤ s.card) → Far 3 U F m →
    ((covers U F).card : ℝ) ≤ 2^U.card * (7/8:ℝ)^t * g^m

def q (i : ℕ) : ℝ := 1 - (1/2 : ℝ)^i

theorem q_pos {k : ℕ} (hk : 0 < k) : 0 < q k := by
  exact sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt hk))

def Budget (k : ℕ) (g : ℝ) (m : ℕ) (L : Finset (Finset V)) (c : ℝ) : Prop :=
  ∀ (U : Finset V) (F : Finset (Finset V)) (t : ℕ),
    (∀ f ∈ F, f.card ≤ k) → (∀ s ∈ covers U F, t ≤ s.card) →
    Far k U F m → Traces U F L →
    ((covers U F).card : ℝ) ≤ 2^U.card * (q k)^t * g^m * c

theorem base (k : ℕ) (g : ℝ) : Budget (V := V) k g 0 ∅ 1 := by
  intro U F t rank low _ _
  rw [pow_zero, mul_one]
  have h := cover_bound U F k t rank low
  have hp : 1 ≤ (2:ℕ)^k := Nat.two_pow_pos k
  have h' : ((covers U F).card : ℝ) * ((2:ℝ)^k)^t ≤
      2^U.card * ((2:ℝ)^k-1)^t := by
    have m := (Nat.cast_le (α := ℝ)).mpr h
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp, Nat.cast_one, Nat.cast_ofNat] using m
  have eq : q k = ((2:ℝ)^k - 1) / 2^k := by
    unfold q
    rw [div_pow, one_pow]
    field_simp
  rw [eq, div_pow, mul_one, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  exact h'

private theorem split_count (U : Finset V) (F : Finset (Finset V)) (x : V) :
    (covers U F).card ≤
      (covers (U.erase x) (F.filter fun f => x ∉ f)).card +
      (covers (U.erase x) F).card := by
  rw [← card_filter_add_card_filter_not (s := covers U F) (fun s => x ∈ s)]
  apply Nat.add_le_add
  · apply card_le_card_of_injOn (fun s => s.erase x)
    · intro s hsf
      obtain ⟨hsu, cov⟩ := mem_covers.mp (mem_filter.mp hsf).1
      refine mem_covers.mpr ⟨erase_subset_erase x hsu, ?_⟩
      intro f hf
      obtain ⟨hf', hxf⟩ := mem_filter.mp hf
      obtain ⟨y, hy, hy'⟩ := cov f hf'
      exact ⟨y,hy,mem_erase.mpr ⟨fun eq => hxf (eq ▸ hy),hy'⟩⟩
    · intro s hs' t ht' eq
      exact (insert_erase (mem_filter.mp hs').2).symm.trans
        ((congrArg (insert x) eq).trans (insert_erase (mem_filter.mp ht').2))
  · apply card_le_card
    intro s hsf
    obtain ⟨hsu, cov⟩ := mem_covers.mp (mem_filter.mp hsf).1
    refine mem_covers.mpr ⟨?_, cov⟩
    intro y hy
    exact mem_erase.mpr ⟨fun eq => (mem_filter.mp hsf).2 (eq ▸ hy), hsu hy⟩


private theorem shift {m : ℕ} {g : ℝ} (_hg : 0 < g) (hl : g ≤ 1) :
    g^(m-1) * g ≤ g^m := by
  cases m with
  | zero => simpa using hl
  | succ n => simp [pow_succ]

private theorem branch {k m : ℕ} (hk : 0 < k) {g : ℝ} (hg : 0 < g) (gl : g ≤ 1)
    {c d : ℝ} {L M N : Finset (Finset V)}
    (hit : Budget k g (m-1) L c) (miss : Budget k g m N d) (x : V)
    (occurs : ∃ e ∈ M, x ∈ e) (keep : ∀ e ∈ L, e ∈ M ∧ x ∉ e)
    (res : ∀ e ∈ N, ∃ f ∈ M, f.erase x = e) :
    Budget k g m M (c / (2 * (q k * g)) + d/2) := by
  intro U F t rank low far tr
  obtain ⟨e, he, hxe⟩ := occurs
  obtain ⟨f, hf, hfe⟩ := tr e he
  have hxu := (mem_inter.mp (show x ∈ f ∩ U by rwa [hfe])).2
  let T := U.erase x
  let G := F.filter fun g => x ∉ g
  have hc : U.card = T.card + 1 := (card_erase_add_one hxu).symm
  have lowG : ∀ s ∈ covers T G, t - 1 ≤ s.card := by
    intro s hsg
    obtain ⟨hst,hcov⟩ := mem_covers.mp hsg
    have lift : insert x s ∈ covers U F := by
      refine mem_covers.mpr ⟨insert_subset hxu (Subset.trans hst (erase_subset _ _)), ?_⟩
      intro g hg
      by_cases hxg : x ∈ g
      · exact ⟨x,hxg,mem_insert_self _ _⟩
      · obtain ⟨y, hy, hy'⟩ := hcov g (mem_filter.mpr ⟨hg,hxg⟩)
        exact ⟨y,hy,mem_insert_of_mem hy'⟩
    have h' := low _ lift
    have hx' : x ∉ s := fun hxs => notMem_erase _ _ (hst hxs)
    rw [card_insert_of_notMem hx'] at h'
    omega
  have lowF : ∀ s ∈ covers T F, t ≤ s.card := by
    intro s hsf
    obtain ⟨hst, hsf'⟩ := mem_covers.mp hsf
    exact low s (mem_covers.mpr ⟨Subset.trans hst (erase_subset _ _), hsf'⟩)
  have aux : ∀ g : Finset V, g ∩ T = (g ∩ U).erase x := by
    intro g
    ext y
    simp only [T, mem_inter, mem_erase, and_left_comm]
  have trG : Traces T G L := by
    intro a ha
    obtain ⟨hm,hn⟩ := keep a ha
    obtain ⟨g,hg,hga⟩ := tr a hm
    have hng : x ∉ g := fun h => hn (hga ▸ mem_inter.mpr ⟨h,hxu⟩)
    exact ⟨g,mem_filter.mpr ⟨hg,hng⟩,by rw [aux,hga,erase_eq_of_notMem hn]⟩
  have trF : Traces T F N := by
    intro a ha
    obtain ⟨b,hb,hba⟩ := res a ha
    obtain ⟨g,hg,hgb⟩ := tr b hb
    exact ⟨g,hg,by rw [aux,hgb,hba]⟩

  have farG : Far k T G (m-1) := by
    intro S hs clean pair
    have lift : ∀ f ∈ F, Disjoint f (insert x S) → f ∈ G ∧ Disjoint f S := by
      intro f hf h
      obtain ⟨hn,hd⟩ := disjoint_insert_right.mp h
      exact ⟨mem_filter.mpr ⟨hf,hn⟩,hd⟩
    have hl := far (insert x S) (insert_subset hxu (Subset.trans hs (erase_subset _ _)))
      (by
        intro f hf h
        obtain ⟨hf',hd⟩ := lift f hf h
        obtain ⟨hft,hk'⟩ := clean f hf' hd
        exact ⟨Subset.trans hft (erase_subset _ _),hk'⟩)
      (by
        intro f hf h a ha h'
        exact pair f (lift f hf h).1 (lift f hf h).2 a (lift a ha h').1 (lift a ha h').2)
    have hx' : x ∉ S := fun h => notMem_erase _ _ (hs h)
    rw [card_insert_of_notMem hx'] at hl
    omega
  have farF : Far k T F m := by
    intro S hs clean pair
    exact far S (Subset.trans hs (erase_subset _ _)) (fun f hf h =>
      ⟨Subset.trans (clean f hf h).1 (erase_subset _ _), (clean f hf h).2⟩) pair
  have hhit := hit T G (t-1) (fun a ha => rank a (mem_filter.mp ha).1) lowG farG trG
  have hmiss := miss T F t rank lowF farF trF
  have hp := q_pos hk
  have hcp : 0 ≤ c := by
    by_contra! nc
    have hn : 2^T.card * (q k)^(t-1) * g^(m-1) * c < 0 := mul_neg_of_pos_of_neg (by positivity) nc
    exact (not_lt_of_ge (Nat.cast_nonneg _)) (lt_of_le_of_lt hhit hn)
  have hx : q k^(t-1) * q k ≤ q k^t := shift hp (by unfold q; exact sub_le_self _ (by positivity))
  have hy : g^(m-1) * g ≤ g^m := shift hg gl
  have hleft : 2^T.card * q k^(t-1) * g^(m-1) * c ≤
      2^U.card * q k^t * g^m * (c / (2*(q k*g))) := by
    rw [hc,pow_succ 2 T.card]
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    have h := mul_le_mul hx hy (by positivity) (by positivity)
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ (2:ℝ)^T.card * 2 * c by positivity)
    linarith only [h']
  have hright : 2^T.card * q k^t * g^m * d = 2^U.card * q k^t * g^m * (d / 2) := by
    rw [hc,pow_succ 2 T.card]
    ring
  rw [mul_add]
  have split := (Nat.cast_le (α := ℝ)).mpr (split_count U F x)
  rw [Nat.cast_add] at split
  exact split.trans (add_le_add (hhit.trans hleft) (hmiss.trans_eq hright))

/-- Insert one residual edge, disjoint from all previously protected edges. -/
theorem short {k m : ℕ} (hk : 0 < k) {g : ℝ} (hg : 0 < g) (gl : g ≤ 1) {c : ℝ} {L : Finset (Finset V)}
    (baseBound : Budget k g (m-1) L c) (e : Finset V) (sep : Away e L) :
    Budget k g m (insert e L) (c * q e.card / (q k*g)) := by
  induction e using Finset.induction_on with
  | empty =>
    intro U F t _ _ _ tr
    obtain ⟨f,hf,hf0⟩ := tr ∅ (mem_insert_self _ _)
    have hz : covers U F = ∅ := by
      apply eq_empty_of_forall_notMem
      intro s hsf
      obtain ⟨hsu,cov⟩ := mem_covers.mp hsf
      obtain ⟨x,hxf,hxs⟩ := cov f hf
      have hx : x ∈ f ∩ U := mem_inter.mpr ⟨hxf,hsu hxs⟩
      rw [hf0] at hx
      exact notMem_empty _ hx
    simp [hz,q]
  | @insert x e hxe ih =>
    have skip : Away e L := fun d hd y hy => sep d hd y (mem_insert_of_mem hy)
    have hn : ∀ d ∈ L, x ∉ d := fun d hd => sep d hd x (mem_insert_self _ _)
    have b := branch (M := insert (insert x e) L) hk hg gl baseBound (ih skip) x
      ⟨_,mem_insert_self _ _,mem_insert_self _ _⟩
      (fun d hd => ⟨mem_insert_of_mem hd,hn d hd⟩) (by
        intro d hd
        rcases mem_insert.mp hd with rfl | hm
        · exact ⟨_,mem_insert_self _ _,erase_insert hxe⟩
        · exact ⟨_,mem_insert_of_mem hm,erase_eq_of_notMem (hn d hm)⟩)
    convert b using 1
    rw [card_insert_of_notMem hxe]
    have hp := q_pos hk
    have hq : q (e.card + 1) = (1 + q e.card)/2 := by
      unfold q
      rw [pow_succ]
      ring
    rw [hq]
    field_simp

private theorem mono_q {a b : ℕ} (h : a ≤ b) : q a ≤ q b := by
  unfold q
  exact sub_le_sub_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) _

private theorem weaken {g c d : ℝ} {m : ℕ} {L : Finset (Finset V)}
    (hg : 0 < g) (b : Budget 3 g m L c) (le : c ≤ d) : Budget 3 g m L d := by
  intro U F t rank low far tr
  have hp : 0 < q 3 := q_pos (by decide)
  exact (b U F t rank low far tr).trans (mul_le_mul_of_nonneg_left le (by positivity))

private theorem add_small {g c : ℝ} {m : ℕ} {L : Finset (Finset V)}
    (hg : 0 < g) (gl : g ≤ 1) (ha : 1/(2*(q 3*g)) ≤ 61/100)
    (hc : 0 ≤ c) (b : Budget 3 g (m-1) L c)
    (e : Finset V) (sep : Away e L) (h : e.card ≤ 2) :
    Budget 3 g m (insert e L) (c * (183/200)) := by
  apply weaken hg (short (by decide : 0 < 3) hg gl b e sep)
  have hp : 0 < q 3 := q_pos (by decide)
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  have hl : q e.card ≤ 3/4 := (mono_q h).trans (by norm_num [q])
  rw [div_le_iff₀ (by positivity)] at ha ⊢
  linarith

private theorem add_point {g c : ℝ} {m : ℕ} {L : Finset (Finset V)}
    (hg : 0 < g) (gl : g ≤ 1) (ha : 1/(2*(q 3*g)) ≤ 61/100)
    (hc : 0 ≤ c) (b : Budget 3 g (m-1) L c)
    (e : Finset V) (sep : Away e L) (h : e.card = 1) :
    Budget 3 g m (insert e L) (c * (61/100)) := by
  apply weaken hg (short (by decide : 0 < 3) hg gl b e sep)
  have hp : 0 < q 3 := q_pos (by decide)
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  rw [h, show q 1 = 1/2 by norm_num [q]]
  rw [div_le_iff₀ (by positivity)] at ha ⊢
  linarith

/-- Two distinct pairs incident with a site have disjoint singleton remainders. -/
private theorem separate {A B : Finset V} {y : V}
    (a : A.card = 2) (b : B.card = 2) (ne : A ≠ B)
    (ya : y ∈ A) (yb : y ∈ B) : Disjoint (A.erase y) (B.erase y) := by
  have ca : (A.erase y).card = 1 := by have := card_erase_add_one ya; omega
  have cb : (B.erase y).card = 1 := by have := card_erase_add_one yb; omega
  obtain ⟨x,hx⟩ := card_eq_one.mp ca
  obtain ⟨z,hz⟩ := card_eq_one.mp cb
  rw [hx,hz]
  apply disjoint_left.mpr
  intro w hw hw'
  have eq : x = z := (mem_singleton.mp hw).symm.trans (mem_singleton.mp hw')
  apply ne
  calc
    A = insert y (A.erase y) := (insert_erase ya).symm
    _ = insert y (B.erase y) := by rw [hx,hz,eq]
    _ = B := insert_erase yb

variable {g : ℝ} {m : ℕ}

private theorem incident
    (hg : 0 < g) (gl : g ≤ 1) (ha : 1/(2*(q 3*g)) ≤ 61/100)
    (one : Budget (V:=V) 3 g (m-1) ∅ 1)
    (twoB : Budget (V:=V) 3 g (m-1-1) ∅ 1)
    (three : Budget (V:=V) 3 g (m-1-1-1) ∅ 1)
    (L : Finset (Finset V)) (A B C : Finset V) (al : A ∈ L) (bl : B ∈ L) (cl : C ∈ L)
    (a : A.card = 2) (b : B.card = 2) (c : C.card = 2)
    (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C) (meet : ¬Disjoint A B) :
    Budget 3 g m L (77/100) := by
  obtain ⟨y,ya,yb⟩ := not_disjoint_iff.mp meet
  have ra : (A.erase y).card = 1 := by have := card_erase_add_one ya; omega
  have rb : (B.erase y).card = 1 := by have := card_erase_add_one yb; omega
  have dab := separate a b ab ya yb
  have sepAB : Away (A.erase y) {B.erase y} := by
    intro d hd z hz
    rw [mem_singleton.mp hd]
    exact disjoint_left.mp dab hz
  have hp : 0 < q 3 := q_pos (by decide)
  by_cases yc : y ∈ C
  · have rc : (C.erase y).card = 1 := by have := card_erase_add_one yc; omega
    have dac := separate a c ac ya yc
    have dbc := separate b c bc yb yc
    have sepC : Away (C.erase y) {A.erase y,B.erase y} := by
      intro d hd z hz
      rcases mem_insert.mp hd with h|h
      · rw [h]
        exact disjoint_right.mp dac hz
      · rw [mem_singleton.mp h]
        exact disjoint_right.mp dbc hz
    have first := add_point (m:=m-1-1) hg gl ha (by norm_num) three (B.erase y) (by simp [Away]) rb
    have second := add_point (m:=m-1) hg gl ha (by norm_num) first (A.erase y) sepAB ra
    have third := add_point (m:=m) hg gl ha (by norm_num) second (C.erase y) sepC rc
    apply weaken hg (branch (M:=L) (by decide) hg gl one third y ⟨A,al,ya⟩
      (by simp) (by
        intro e he
        rcases mem_insert.mp he with rfl|he
        · exact ⟨C,cl,rfl⟩
        rcases mem_insert.mp he with rfl|he
        · exact ⟨A,al,rfl⟩
        exact ⟨B,bl,(mem_singleton.mp he).symm⟩))
    linarith
  · have first := add_point (m:=m-1) hg gl ha (by norm_num) twoB (B.erase y) (by simp [Away]) rb
    have second := add_point (m:=m) hg gl ha (by norm_num) first (A.erase y) sepAB ra
    have keep := add_small (m:=m-1) hg gl ha (by norm_num) twoB C (by simp [Away]) c.le
    apply weaken hg (branch (M:=L) (by decide) hg gl keep second y ⟨A,al,ya⟩
      (by
        intro d hd
        rw [mem_singleton.mp hd]
        exact ⟨cl,yc⟩) (by
        intro e he
        rcases mem_insert.mp he with rfl|he
        · exact ⟨A,al,rfl⟩
        exact ⟨B,bl,(mem_singleton.mp he).symm⟩))
    rw [div_le_iff₀ (by positivity)] at ha
    rw [← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
    linarith

private theorem three_links
    (hg : 0 < g) (gl : g ≤ 1) (ha : 1/(2*(q 3*g)) ≤ 61/100)
    (one : Budget (V:=V) 3 g (m-1) ∅ 1)
    (twoB : Budget (V:=V) 3 g (m-1-1) ∅ 1)
    (three : Budget (V:=V) 3 g (m-1-1-1) ∅ 1)
    (A B C : Finset V) (a : A.card = 2) (b : B.card = 2) (c : C.card = 2)
    (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C) :
    Budget 3 g m {A,B,C} (77/100) := by
  have pair := incident (m:=m) hg gl ha one twoB three {A,B,C}
  by_cases dab : Disjoint A B
  case neg => exact pair A B C (by simp) (by simp) (by simp) a b c ab ac bc dab
  by_cases dac : Disjoint A C
  case neg => exact pair A C B (by simp) (by simp) (by simp) a c b ac ab bc.symm dac
  by_cases dbc : Disjoint B C
  case neg => exact pair B C A (by simp) (by simp) (by simp) b c a bc ab.symm ac.symm dbc
  have first := add_small (m:=m-1-1) hg gl ha (by norm_num) three C (by simp [Away]) c.le
  have second := add_small (m:=m-1) hg gl ha (by norm_num) first B (by
    intro d hd z hz
    rw [mem_singleton.mp hd]
    exact disjoint_left.mp dbc hz) b.le
  have third := add_small (m:=m) hg gl ha (by norm_num) second A (by
    intro d hd z hz
    rcases mem_insert.mp hd with h|h
    · rw [h]
      exact disjoint_left.mp dab hz
    · rw [mem_singleton.mp h]
      exact disjoint_left.mp dac hz) a.le
  exact weaken hg third (by norm_num)
private theorem extract_three {S : Finset (Finset V)} (big : 2 < S.card) :
    ∃ A ∈ S, ∃ B ∈ S, ∃ C ∈ S, A ≠ B ∧ A ≠ C ∧ B ≠ C := by
  obtain ⟨A,a⟩ := card_pos.mp (show 0 < S.card by omega)
  have ca := card_erase_add_one a
  obtain ⟨B,b⟩ := card_pos.mp (show 0 < (S.erase A).card by omega)
  have cb := card_erase_add_one b
  obtain ⟨C,c⟩ := card_pos.mp (show 0 < ((S.erase A).erase B).card by omega)
  obtain ⟨ba,b'⟩ := mem_erase.mp b
  obtain ⟨cb',c'⟩ := mem_erase.mp c
  obtain ⟨ca',c''⟩ := mem_erase.mp c'
  exact ⟨A,a,B,b',C,c'',ba.symm,ca'.symm,cb'.symm⟩

private theorem budget (hg : 0 < g) (gl : g ≤ 1) (ha : 1/(2*(q 3*g)) ≤ 61/100)
    (lowDegree : LowDegree V g) (m : ℕ) : Budget (V:=V) 3 g m ∅ 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m = 0
    · subst m
      exact base 3 g
    have hp : 0 < q 3 := q_pos (by decide)
    have one := ih (m-1) (by omega)
    have twice := ih (m-1-1) (by omega)
    have thrice := ih (m-1-1-1) (by omega)
    intro U F t rank low far _
    by_cases full : ∀ f ∈ F, f ⊆ U ∧ f.card = 3
    · by_cases sparse : ∀ x : V, (F.filter fun e => x ∈ e).card ≤ 2
      · rw [mul_one, show q 3 = 7 / 8 by norm_num [q]]
        exact lowDegree U F t m full sparse low far
      push Not at sparse
      obtain ⟨x,hx⟩ := sparse
      obtain ⟨A,a,B,b,C,c,ab,ac,bc⟩ := extract_three hx
      obtain ⟨af,ax⟩ := mem_filter.mp a
      obtain ⟨bf,bx⟩ := mem_filter.mp b
      obtain ⟨cf,cx⟩ := mem_filter.mp c
      have rem (D : Finset V) (df : D ∈ F) (xd : x ∈ D) : (D.erase x).card = 2 := by
        have h := card_erase_add_one xd
        rw [(full D df).2] at h
        omega
      have diff {D E : Finset V} (xd : x ∈ D) (xe : x ∈ E) (ne : D ≠ E) :
          D.erase x ≠ E.erase x := by
        intro eq
        apply ne
        calc
          D = insert x (D.erase x) := (insert_erase xd).symm
          _ = insert x (E.erase x) := by rw [eq]
          _ = E := insert_erase xe
      have links := three_links (m:=m) hg gl ha one twice thrice
        (A.erase x) (B.erase x) (C.erase x) (rem A af ax) (rem B bf bx) (rem C cf cx)
        (diff ax bx ab) (diff ax cx ac) (diff bx cx bc)
      have bound := branch (M:={A,B,C}) (by decide) hg gl one links x
        ⟨A,by simp,ax⟩ (by simp) (by
          intro d hd
          rcases mem_insert.mp hd with rfl|hd
          · exact ⟨A,by simp,rfl⟩
          rcases mem_insert.mp hd with rfl|hd
          · exact ⟨B,by simp,rfl⟩
          exact ⟨C,by simp,(mem_singleton.mp hd).symm⟩)
      have tr : Traces U F {A,B,C} := by
        intro d hd
        have df : d ∈ F := by
          simp only [mem_insert,mem_singleton] at hd
          rcases hd with rfl|rfl|rfl <;> assumption
        exact ⟨d,df, inter_eq_left.mpr (full d df).1⟩
      exact weaken hg bound (by linarith) U F t rank low far tr
    · push Not at full
      obtain ⟨f,hf,bad⟩ := full
      have small : (f ∩ U).card ≤ 2 := by
        have hsub : f ∩ U ⊆ f := inter_subset_left
        have hc := card_le_card hsub
        have rk := rank f hf
        by_contra h
        have heq := eq_of_subset_of_card_le hsub (by omega)
        exact bad (inter_eq_left.mp heq) (by omega)
      have est := add_small (m:=m) hg gl ha (by norm_num) one (f ∩ U) (by simp [Away]) small
      have tr : Traces U F (insert (f ∩ U) ∅) := by
        intro a ha'
        simp only [mem_insert,notMem_empty,or_false] at ha'
        exact ⟨f,hf,ha'.symm⟩
      exact weaken hg est (by norm_num) U F t rank low far tr

/-- For the endpoint, it suffices to prove the estimate on genuine triples
    with no site in more than two triples. -/
theorem covers_bound (lowDegree : LowDegree V (Real.sqrt (304 / 343)))
    (U : Finset V) (F : Finset (Finset V)) (t m : ℕ)
    (rank : ∀ e ∈ F, e.card ≤ 3) (low : ∀ s ∈ covers U F, t ≤ s.card)
    (far : Far 3 U F m) :
    ((covers U F).card : ℝ) ≤
      2^U.card * (7/8:ℝ)^t * (Real.sqrt (304 / 343))^m := by
  have hg : 0 < Real.sqrt (304 / 343) := by positivity
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ 304/343 by norm_num)
  have gl : Real.sqrt (304 / 343) ≤ 1 := by nlinarith
  have hp : 0 < q 3 := q_pos (by decide)
  have hq : q 3 = 7/8 := by norm_num [q]
  have ha : 1 / (2 * (q 3 * Real.sqrt (304 / 343))) ≤ 61/100 := by
    rw [div_le_iff₀ (by positivity),hq]
    nlinarith
  have h := budget hg gl ha lowDegree m U F t rank low far (by simp [Traces])
  rwa [mul_one,hq] at h

theorem independent (lowDegree : LowDegree V (Real.sqrt (304 / 343)))
    (U : Finset V) (F : Finset (Finset V)) (t m : ℕ) (inside : ∀ e ∈ F, e ⊆ U)
    (rank : ∀ e ∈ F, e.card ≤ 3) (low : ∀ s ∈ covers U F, t ≤ s.card)
    (far : Far 3 U F m) :
    ((U.powerset.filter (fun s => ∀ e ∈ F, ¬ e ⊆ s)).card : ℝ) ≤
      2^U.card * (7/8:ℝ)^t * (Real.sqrt (304 / 343))^m := by
  have h := covers_bound lowDegree U F t m rank low far

  refine le_trans ?_ h
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun s => U \ s)
  · intro s hs
    refine mem_covers.mpr ⟨sdiff_subset, ?_⟩
    intro e he
    obtain ⟨x, hx, hx'⟩ := not_subset.mp ((mem_filter.mp hs).2 e he)
    exact ⟨x,hx,mem_sdiff.mpr ⟨inside e he hx, hx'⟩⟩
  · intro s hs w hw eq
    change U \ s = U \ w at eq
    have hs' := mem_powerset.mp (mem_filter.mp hs).1
    have hw' := mem_powerset.mp (mem_filter.mp hw).1
    ext x
    by_cases hx : x ∈ U
    · simpa only [mem_sdiff,hx,true_and,not_iff_not] using
        (show x ∈ U \ s ↔ x ∈ U \ w by rw [eq])
    · exact iff_of_false (fun h => hx (hs' h)) (fun h => hx (hw' h))


#print axioms covers_bound
#print axioms independent
end
end E1.Sharp
