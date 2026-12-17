/-
SPDX-License-Identifier: Apache-2.0
An adapter for the real, full pair-lifted optimum in GrokThm513.
Local atoms adapt the proofs from GrokThm513. The five lifted constraints
come from SA2ExactSixThirteenths. The weighted recursion below gives
a finite bound by iterating a single three-branch inequality.
-/
import GrokThm513

open Filter Topology Finset
noncomputable section
namespace GrokU.FullLimit

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

private lemma sing_union (i : ℕ) (S : Finset ℕ) :
    ({i} : Finset ℕ) ∪ S = insert i S := Finset.insert_eq i S


noncomputable def sixMoment (N : ℕ) : Moment := by
  classical
  exact fun S =>
    if S ⊆ Finset.range N then
      if S.card = 0 then (1 : ℝ)
      else if S.card = 1 then (6 : ℝ) / 13
      else if S.card = 2 then (2 : ℝ) / 13
      else 0
    else 0

private lemma six_empty (N : ℕ) : sixMoment N ∅ = 1 := by
  classical simp [sixMoment]

private lemma six_singleton {N i : ℕ} (hi : i < N) :
    sixMoment N {i} = 6 / 13 := by
  classical
  have hsub : ({i} : Finset ℕ) ⊆ Finset.range N := singleton_subset_range hi
  simp [sixMoment, hsub]

private lemma six_pair {N x y : ℕ} (hxy : x ≠ y) (hx : x < N) (hy : y < N) :
    sixMoment N {x, y} = 2 / 13 := by
  classical
  have hsub : ({x, y} : Finset ℕ) ⊆ Finset.range N := pair_subset_range hx hy
  have hcard : ({x, y} : Finset ℕ).card = 2 := Finset.card_pair hxy
  simp [sixMoment, hsub, hcard]

private lemma six_triple {N a b c : ℕ} (hab : a < b) (hbc : b < c) (hc : c < N) :
    sixMoment N {a, b, c} = 0 := by
  classical
  have hsub := triple_subset_range (lt_trans hab (lt_trans hbc hc)) (lt_trans hbc hc) hc
  simp [sixMoment, hsub, card_triple hab hbc]

private lemma six_atom_nonneg {N a b c : ℕ} (hab : a < b) (hbc : b < c) (hc : c < N)
    {neg : Finset ℕ} (hneg : neg ⊆ {a, b, c}) :
    0 ≤ atomVal (sixMoment N) {a, b, c} neg := by
  classical
  have ha : a < N := lt_trans hab (lt_trans hbc hc)
  have hb : b < N := lt_trans hbc hc
  have hab' : a ≠ b := ne_of_lt hab
  have hac' : a ≠ c := ne_of_lt (lt_trans hab hbc)
  have hbc' : b ≠ c := ne_of_lt hbc
  have h0 : sixMoment N ∅ = 1 := six_empty N
  have hA : sixMoment N {a} = 6 / 13 := six_singleton ha
  have hB : sixMoment N {b} = 6 / 13 := six_singleton hb
  have hC : sixMoment N {c} = 6 / 13 := six_singleton hc
  have hAB : sixMoment N {a, b} = 2 / 13 := six_pair hab' ha hb
  have hAC : sixMoment N {a, c} = 2 / 13 := six_pair hac' ha hc
  have hBC : sixMoment N {b, c} = 2 / 13 := six_pair hbc' hb hc
  have ht := six_triple hab hbc hc
  have e1 : ({a, b, c} : Finset ℕ).erase a = {b, c} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; omega
  have e2 : ({b, c} : Finset ℕ).erase b = {c} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; omega
  have e4 : ({b, c} : Finset ℕ).erase c = {b} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; omega
  have e5 : ({a, b, c} : Finset ℕ).erase b = {a, c} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; omega
  have e6 : ({a, c} : Finset ℕ).erase c = {a} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; omega
  have e7 : ({a, b, c} : Finset ℕ).erase c = {a, b} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; omega
  have heq : neg =
      (if a ∈ neg then ({a} : Finset ℕ) else ∅) ∪
      (if b ∈ neg then ({b} : Finset ℕ) else ∅) ∪
      (if c ∈ neg then ({c} : Finset ℕ) else ∅) := by
    ext x
    simp only [Finset.mem_union]
    constructor
    · intro hx
      rcases mem_of_triple (hneg hx) with rfl | rfl | rfl <;> simp [hx]
    · rintro ((h | h) | h) <;> split_ifs at h with hm <;> simp_all
  rw [heq]
  by_cases ha' : a ∈ neg <;> by_cases hb' : b ∈ neg <;> by_cases hc' : c ∈ neg
  · have hset : ({a} : Finset ℕ) ∪ {b} ∪ {c} = {a, b, c} := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    simp only [ha', hb', hc', ↓reduceIte, hset]
    rw [atomVal_triple_neg _ hab' hac' hbc', h0, hA, hB, hC, hAB, hAC, hBC]
    linarith
  · have hset : ({a} : Finset ℕ) ∪ {b} ∪ ∅ = {a, b} := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty]; tauto
    simp only [ha', hb', hc', ↓reduceIte, hset]
    rw [atomVal_pair_neg _ (by simp) (by simp) hab', e1, e2, e5, hC, hAC, hBC]
    linarith
  · have hset : ({a} : Finset ℕ) ∪ ∅ ∪ {c} = {a, c} := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty]; tauto
    simp only [ha', hb', hc', ↓reduceIte, hset]
    rw [atomVal_pair_neg _ (by simp) (by simp) hac', e1, e4, e7, hB, hAB, hBC]
    linarith
  · have hset : ({a} : Finset ℕ) ∪ ∅ ∪ ∅ = {a} := by simp
    simp only [ha', hb', hc', ↓reduceIte, hset]
    rw [atomVal_singleton_neg _ (by simp), e1, hBC]
    linarith
  · have hset : (∅ : Finset ℕ) ∪ {b} ∪ {c} = {b, c} := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty]; tauto
    simp only [ha', hb', hc', ↓reduceIte, hset]
    rw [atomVal_pair_neg _ (by simp) (by simp) hbc', e5, e6, e7, hA, hAB, hAC]
    linarith
  · have hset : (∅ : Finset ℕ) ∪ {b} ∪ ∅ = {b} := by simp
    simp only [ha', hb', hc', ↓reduceIte, hset]
    rw [atomVal_singleton_neg _ (by simp), e5, hAC]
    linarith
  · have hset : (∅ : Finset ℕ) ∪ ∅ ∪ {c} = {c} := by simp
    simp only [ha', hb', hc', ↓reduceIte, hset]
    rw [atomVal_singleton_neg _ (by simp), e7, hAB]
    linarith
  · have hset : (∅ : Finset ℕ) ∪ ∅ ∪ ∅ = ∅ := by simp
    simp only [ha', hb', hc', ↓reduceIte, hset, atomVal_empty_neg]
    exact le_of_eq ht.symm

private def mark (a x : ℕ) : ℝ := if a = x then 2/13 else 0

private lemma mark_sum {a b c : ℕ} (h : Is3AP a b c) (x : ℕ) :
    mark a x + mark b x + mark c x ≤ 2/13 := by
  obtain ⟨ab,bc,_⟩ := h
  unfold mark
  split_ifs <;> first | omega | norm_num

-- The cost of each lifted single site, separated by the four pair assignments.
private lemma site {N u v i : ℕ} (uv : u < v) (hv : v < N) (hi : i < N) :
    let y := sixMoment N
    y ({i} ∪ {u,v}) ≤ mark i u + mark i v ∧
    y ({i} ∪ {u}) - y ({i} ∪ {u,v}) ≤ 2/13 + mark i u ∧
    y ({i} ∪ {v}) - y ({i} ∪ {u,v}) ≤ 2/13 + mark i v ∧
    y {i} - y ({i} ∪ {u}) - y ({i} ∪ {v}) + y ({i} ∪ {u,v}) ≤ 2/13 := by
  have hu := lt_trans uv hv
  have huv := six_pair (ne_of_lt uv) hu hv
  have hvu := six_pair (ne_of_gt uv) hv hu
  have u_ne := ne_of_lt uv
  have v_ne := ne_of_gt uv
  dsimp only
  by_cases iu : i = u
  · subst i
    have e : ({u} ∪ {u,v} : Finset ℕ) = {u,v} := by simp
    rw [e]
    norm_num [mark, u_ne, sing_union, six_singleton hu, huv]
  by_cases iv : i = v
  · subst i
    have e : ({v} ∪ {u,v} : Finset ℕ) = {u,v} := by
      ext z; simp only [mem_union,mem_insert,mem_singleton]; tauto
    rw [e]
    norm_num [mark, v_ne, sing_union, six_singleton hv, huv, hvu]
  have hc : ({i,u,v} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [iu,iv]), Finset.card_pair u_ne]
  have h0 : sixMoment N {i,u,v} = 0 := by
    simp [sixMoment, triple_subset_range hi hu hv,hc]
  have h0' : sixMoment N {u,i,v} = 0 := by
    rw [show ({u,i,v} : Finset ℕ) = {i,u,v} by ext; simp only [mem_insert,mem_singleton]; tauto]
    exact h0
  norm_num [mark, iu,iv, sing_union,h0,h0', six_singleton hi, six_pair iu hi hu,
    six_pair iv hi hv]

theorem feasible_six (N : ℕ) : feasibleFull N (sixMoment N) := by
  classical
  refine ⟨six_empty N, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro S hS
    simp only [sixMoment]
    split_ifs <;> first | rfl | omega
  · intro S hS
    simp [sixMoment,hS]
  · intro a b c h hc
    exact six_triple h.1 h.2.1 hc
  · intro i hi
    rw [six_singleton hi]
    norm_num
  · intro a b c hab hbc hc neg hneg
    exact six_atom_nonneg hab hbc hc hneg
  · intro a b c h hc
    rw [six_singleton (lt_of_Is3AP_left h hc), six_singleton (lt_of_Is3AP_mid h hc),
        six_singleton hc]
    norm_num
  · intro a b c h hc u v uv hv kind hk
    have hu := lt_trans uv hv
    obtain ⟨a0,a1,a2,a3⟩ := site uv hv (lt_of_Is3AP_left h hc)
    obtain ⟨b0,b1,b2,b3⟩ := site uv hv (lt_of_Is3AP_mid h hc)
    obtain ⟨c0,c1,c2,c3⟩ := site uv hv hc
    have mu := mark_sum h u
    have mv := mark_sum h v
    interval_cases kind <;>
      simp only [ap2Val, six_pair (ne_of_lt uv) hu hv, six_singleton hu, six_singleton hv]
    · linarith only [a0,b0,c0,mu,mv]
    · linarith only [a1,b1,c1,mu]
    · linarith only [a2,b2,c2,mv]
    · linarith only [a3,b3,c3]

theorem lower (N : ℕ) : N * (6 / 13 : ℝ) ≤ UFull N := by
  have h := le_UFull (feasible_six N)
  have e : obj (sixMoment N) N = N * (6 / 13 : ℝ) := by
    unfold obj
    rw [sum_congr rfl (g := fun _ => (6/13:ℝ)) (fun i hi => six_singleton (mem_range.mp hi))]
    simp
  rwa [e] at h

private lemma A {N : ℕ} {y : Moment} (hy : feasibleFull N y)
    {a b c e f g h i : ℕ}
    (ac : Is3AP a c i) (ab : Is3AP a b e)
    (cf : Is3AP c f h) (eg : Is3AP e g i)
    (be : Is3AP b e h) (ce : Is3AP c e f) (gh : Is3AP g h i) (hi : i < N) :
    y {a} + y {e} + 2*y {h} ≤ 2 + y {a,h} + y {e,h} - y {b,e} - y {c,f} - y {g,i} := by
  have hz := hy.2.2.2.1
  have hp := hy.2.2.2.2.2.2.2
  have hN := lt_of_Is3AP_mid gh hi
  have eN := lt_of_Is3AP_mid be hN
  have q1 := hp a c i ac hi e h be.2.1 hN 3 (by decide)
  have q2 := hp a b e ab eN e h be.2.1 hN 1 (by decide)
  have q3 := hp c f h cf hN c e ce.1 eN 1 (by decide)
  have q4 := hp e g i eg hi h i gh.2.1 hi 2 (by decide)
  have z1 := hz b e h be hN
  have z2 := hz c e f ce (lt_of_Is3AP_mid cf hN)
  have z3 := hz g h i gh hi
  simp only [ap2Val, sing_union] at q1 q2 q3 q4
  have t1 : ({i,e,h} : Finset ℕ) = {e,h,i} := by ext; simp only [mem_insert,mem_singleton]; tauto
  have t2 : ({f,c,e} : Finset ℕ) = {c,e,f} := by ext; simp only [mem_insert,mem_singleton]; tauto
  have t3 : ({h,c,e} : Finset ℕ) = {c,e,h} := by ext; simp only [mem_insert,mem_singleton]; tauto
  have equal : ({i,h,i} : Finset ℕ) = {h,i} := by ext; simp only [mem_insert,mem_singleton]; tauto
  rw [t1, Finset.pair_comm i e, Finset.pair_comm i h] at q1
  rw [show ({e,e} : Finset ℕ) = {e} by simp, show ({e,e,h} : Finset ℕ) = {e,h} by simp] at q2
  rw [t2,t3, Finset.pair_comm f c, Finset.pair_comm h c,
      show ({c,c} : Finset ℕ) = {c} by simp, show ({c,c,e} : Finset ℕ) = {c,e} by simp] at q3
  rw [equal, show ({i,i} : Finset ℕ) = {i} by simp] at q4
  linarith only [q1,q2,q3,q4,z1,z2,z3]

private lemma B {N : ℕ} {y : Moment} (hy : feasibleFull N y)
    {a b c e f : ℕ}
    (ac : Is3AP a c f) (ab : Is3AP a b e)
    (bc : Is3AP b c e) (be : Is3AP b e f) (hf : f < N) :
    y {a} + 2*y {b} + y {c} + 2*y {e} + y {f} ≤
    2 + y {b,c} + y {c,e} + y {a,b} + 2*y {b,e} + y {e,f} + y {a,e} + y {b,f} := by
  have he := lt_of_Is3AP_mid be hf
  have q := hy.2.2.2.2.2.2.2 a c f ac hf b e be.1 he 3 (by decide)
  have z1 := hy.2.2.2.1 a b e ab he
  have z2 := hy.2.2.2.1 b c e bc he
  have z3 := hy.2.2.2.1 b e f be hf
  simp only [ap2Val, sing_union] at q
  rw [show ({c,b,e} : Finset ℕ) = {b,c,e} by ext; simp only [mem_insert,mem_singleton]; tauto,
      show ({f,b,e} : Finset ℕ) = {b,e,f} by ext; simp only [mem_insert,mem_singleton]; tauto,
      Finset.pair_comm c b, Finset.pair_comm f e, Finset.pair_comm f b] at q
  linarith only [q,z1,z2,z3]

private def X (y : Moment) (i : ℕ) : ℝ := y {i}
private def P (y : Moment) (d i : ℕ) : ℝ := y {i,i+d}

private theorem point {N : ℕ} {y : Moment} (hy : feasibleFull N y)
    (t d : ℕ) (hd : 0 < d) (ht : t + 10*d < N) :
    9*X y t + 2*X y (t+2*d) + X y (t+3*d) + 2*X y (t+4*d)
       + 9*X y (t+6*d) + 16*X y (t+9*d) ≤
    18 + 8*P y (9*d) t + 8*P y (3*d) (t+6*d) - 8*P y (3*d) (t+3*d)
      - 8*P y (2*d) (t+5*d) - 8*P y (2*d) (t+8*d)
      + P y d (t+2*d) + P y d (t+3*d) + P y (2*d) t + 2*P y (2*d) (t+2*d)
      + P y (2*d) (t+4*d) + P y (4*d) t + P y (4*d) (t+2*d) := by
  have u := A hy (a:=t) (b:=t+3*d) (c:=t+5*d) (e:=t+6*d) (f:=t+7*d) (g:=t+8*d)
    (h:=t+9*d) (i:=t+10*d) (by unfold Is3AP; omega) (by unfold Is3AP; omega)
    (by unfold Is3AP; omega) (by unfold Is3AP; omega) (by unfold Is3AP; omega)
    (by unfold Is3AP; omega) (by unfold Is3AP; omega) ht
  have v := B hy (a:=t) (b:=t+2*d) (c:=t+3*d) (e:=t+4*d) (f:=t+6*d)
    (by unfold Is3AP; omega) (by unfold Is3AP; omega)
    (by unfold Is3AP; omega) (by unfold Is3AP; omega) (by omega)
  unfold X P
  rw [show t+6*d+3*d=t+9*d by omega, show t+3*d+3*d=t+6*d by omega,
      show t+5*d+2*d=t+7*d by omega, show t+8*d+2*d=t+10*d by omega,
      show t+2*d+d=t+3*d by omega, show t+3*d+d=t+4*d by omega,
      show t+2*d+2*d=t+4*d by omega, show t+4*d+2*d=t+6*d by omega,
      show t+2*d+4*d=t+6*d by omega]
  linarith only [u,v]

private def total (n : ℕ) (f : ℕ → ℝ) := ∑ i ∈ range n, f i

private lemma interval (f : ℕ → ℝ) (hb : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (n : ℕ) :
    0 ≤ total n f ∧ total n f ≤ n := by
  constructor
  · exact sum_nonneg fun i _ => (hb i).1
  · calc
      _ ≤ ∑ _i ∈ range n, (1:ℝ) := sum_le_sum fun i _ => (hb i).2
      _ = _ := by simp

private lemma shift {T N D : ℕ} (eq : T+D = N)
    (f : ℕ → ℝ) (hb : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (k : ℕ) (hk : k ≤ D) :
    total N f - D ≤ (∑ i ∈ range T, f (i+k)) ∧
    (∑ i ∈ range T, f (i+k)) ≤ total N f := by
  have front := interval f hb k
  have back := interval (fun i => f ((k+T)+i)) (fun i => hb _) (D-k)
  have e : total N f = total k f + (∑ i ∈ range T, f (i+k)) +
      total (D-k) (fun i => f ((k+T)+i)) := by
    unfold total
    rw [show N = k+T+(D-k) by omega, sum_range_add, sum_range_add f k T]
    have he : (∑ i ∈ range T, f (k+i)) = ∑ i ∈ range T, f (i+k) :=
      sum_congr rfl fun i _ => by rw [Nat.add_comm k i]
    rw [he]
  rw [Nat.cast_sub hk] at back
  constructor <;> linarith only [e,front.1,front.2,back.1,back.2]

private lemma bounded {N : ℕ} {y : Moment} (hN : 3 ≤ N) (hy : feasibleFull N y)
    (s : Finset ℕ) (hs : s.card ≤ 3) : 0 ≤ y s ∧ y s ≤ 1 := by
  by_cases h : s ⊆ range N
  · exact zero_le_moment_le_one hN hy.to_feasible h hs
  · rw [hy.2.2.1 s h]
    norm_num

private lemma boundedP {N : ℕ} {y : Moment} (hN : 3 ≤ N) (hy : feasibleFull N y)
    (d t : ℕ) : 0 ≤ P y d t ∧ P y d t ≤ 1 := by
  apply bounded hN hy
  by_cases ht : t = t+d
  · have h : d = 0 := by omega
    simp [h]
  · rw [Finset.card_pair ht]; decide

private theorem scale {N : ℕ} {y : Moment} (hy : feasibleFull N y)
    (d : ℕ) (hd : 0 < d) (h : 10*d ≤ N) :
    39 * obj y N ≤ 18 * (N:ℝ) + 450 * (d:ℝ) +
      10*(total N (P y d) - total N (P y (2*d))) +
      2*(total N (P y (4*d)) - total N (P y (2*d))) +
      8*(total N (P y (9*d)) - total N (P y d)) := by
  let T := N-10*d
  have eq : T + 10*d = N := by omega
  have hN : 3 ≤ N := by omega
  have s := Finset.sum_le_sum (s := range T) (fun t ht => point hy t d hd
    (by have := mem_range.mp ht; omega))
  simp only [sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, sum_const, card_range,
    nsmul_eq_mul] at s
  have x := shift eq (X y) (fun i => bounded hN hy {i} (by simp))
  have b (j : ℕ) := shift eq (P y j) (boundedP hN hy j)
  have x0 := (x 0 (by omega)).1
  have b0 (j : ℕ) := (b j 0 (by omega)).2
  simp only [Nat.add_zero] at x0 b0
  change 39 * total N (X y) ≤ _
  have ts : (T:ℝ) + ((10*d:ℕ):ℝ) = N := by exact_mod_cast eq
  have cd : ((10*d:ℕ):ℝ) = 10*(d:ℝ) := by push_cast; rfl
  linarith only [ts, cd, s, x0, (x (2*d) (by omega)).1, (x (3*d) (by omega)).1,
    (x (4*d) (by omega)).1, (x (6*d) (by omega)).1, (x (9*d) (by omega)).1,
    b0 (9*d), (b (3*d) (6*d) (by omega)).2, (b (3*d) (3*d) (by omega)).1,
    (b (2*d) (5*d) (by omega)).1, (b (2*d) (8*d) (by omega)).1,
    (b d (2*d) (by omega)).2, (b d (3*d) (by omega)).2, b0 (2*d),
    (b (2*d) (2*d) (by omega)).2, (b (2*d) (4*d) (by omega)).2, b0 (4*d),
    (b (4*d) (2*d) (by omega)).2]

-- The cost of one path, averaged with probabilities 1/6, 1/6, 2/3.
def cost (l : ℕ) : ℝ := 2700 / 29 * (((41:ℝ)/6)^l - 2^l)

private lemma cost_succ (l : ℕ) :
    cost (l+1) = 450 * (2:ℝ)^l + (41/6) * cost l := by
  unfold cost
  rw [pow_succ, pow_succ]
  ring

private theorem walk {N : ℕ} {y : Moment} (hn : 3 ≤ N) (hy : feasibleFull N y)
    (l x : ℕ) (hx : 0 < x) :
    l * (39 * obj y N - 18 * N) + 12 * total N (P y (2^l*x)) ≤
      12 * (N:ℝ) + x * cost l := by
  have pb (d : ℕ) := interval (P y d) (boundedP hn hy d) N
  induction l generalizing x with
  | zero =>
      have cz : cost 0 = 0 := by simp [cost]
      rw [cz, pow_zero, one_mul, Nat.cast_zero]
      linarith only [(pb x).2]
  | succ l ih =>
      let d := 2^l*x
      have hd : 0 < d := by unfold d; positivity
      have step : 39 * obj y N - 18 * N + 12 * total N (P y (2*d)) ≤
          450 * (d:ℝ) + 2 * total N (P y d) + 2 * total N (P y (4*d)) +
          8 * total N (P y (9*d)) := by
        by_cases h : 10*d ≤ N
        · linarith only [scale hy d hd h]
        · have small : (N:ℝ) < 10 * (d:ℝ) := by exact_mod_cast (lt_of_not_ge h)
          have o : obj y N ≤ (N:ℝ) :=
            (interval (X y) (fun i => bounded hn hy {i} (by simp)) N).2
          linarith only [small,o,(pb (2*d)).2,(pb d).1,(pb (4*d)).1,(pb (9*d)).1,
            Nat.cast_nonneg (α := ℝ) N]
      have a := ih x hx
      have b := ih (4*x) (by omega)
      have c := ih (9*x) (by omega)
      rw [show 2^l*(4*x) = 4*d by unfold d; ring, Nat.cast_mul, Nat.cast_ofNat] at b
      rw [show 2^l*(9*x) = 9*d by unfold d; ring, Nat.cast_mul, Nat.cast_ofNat] at c
      rw [show 2^(l+1)*x = 2*d by unfold d; rw [pow_succ]; ring,
          Nat.cast_succ, cost_succ]
      rw [show (d:ℝ) = (2:ℝ)^l * (x:ℝ) by unfold d; push_cast; rfl] at step
      change (l:ℝ) * _ + 12 * total N (P y d) ≤ _ at a
      linarith only [a,b,c,step]

theorem finite_bound {N L : ℕ} (hn : 3 ≤ N) (hl : 0 < L) :
    L * (39 * UFull N - 18 * N) ≤ 12 * (N:ℝ) + cost L := by
  have lp : 0 < (L:ℝ) := by exact_mod_cast hl
  have b : UFull N ≤ ((12 * (N:ℝ) + cost L) / L + 18*N) / 39 := by
    apply csSup_le (UFull_nonempty N)
    rintro _ ⟨y,hy,rfl⟩
    have w := walk hn hy L 1 (by decide)
    rw [Nat.cast_one, one_mul] at w
    have p := (interval (P y (2^L*1)) (boundedP hn hy _) N).1
    have u : 39 * obj y N - 18 * N ≤ (12 * (N:ℝ) + cost L) / L :=
      (le_div_iff₀ lp).mpr (by linarith only [w,p])
    linarith only [u]
  have u : 39 * UFull N - 18 * N ≤ (12 * (N:ℝ) + cost L) / L := by linarith only [b]
  rw [mul_comm]
  exact (le_div_iff₀ lp).mp u

private theorem upper : UFull_lim ≤ (6:ℝ)/13 := by
  by_contra! h
  let δ := 39 * UFull_lim - 18
  have pos : 0 < δ := by unfold δ; linarith
  obtain ⟨L,hL⟩ := exists_nat_gt (12/δ)
  have lp : 0 < (L:ℝ) := lt_trans (by positivity : 0 < 12 / δ) hL
  have hl : 0 < L := by exact_mod_cast lp
  have gap : 0 < (L:ℝ)*δ - 12 := sub_pos.mpr ((div_lt_iff₀ pos).mp hL)
  obtain ⟨M,hM⟩ := exists_nat_gt (cost L / (L*δ-12))
  let N := M+3
  have mn : (M:ℝ) ≤ N := by exact_mod_cast (show M ≤ N by unfold N; omega)
  have hn : 3 ≤ N := by unfold N; omega
  have big := (div_lt_iff₀ gap).mp (lt_of_lt_of_le hM mn)
  have low := (le_div_iff₀ (show 0 < (N:ℝ) by exact_mod_cast (show 0 < N by omega))).mp
    (UFull_lim_le_div (N := N) (by omega))
  have low' := mul_le_mul_of_nonneg_left low lp.le
  have high := finite_bound hn hl
  unfold δ at big
  linarith only [big,low',high]

theorem exact_limit : UFull_lim = (6:ℝ)/13 := by
  refine le_antisymm upper (ge_of_tendsto tendsto_UFull_div ?_)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  apply (le_div_iff₀ (show 0 < (N:ℝ) by exact_mod_cast hN)).mpr
  rw [mul_comm]
  exact lower N

theorem tends : Tendsto (fun N : ℕ => UFull N / N) atTop (𝓝 ((6:ℝ)/13)) :=
  by rw [← exact_limit]; exact tendsto_UFull_div

theorem positive_infimum :
    sInf {r : ℝ | ∃ n : ℕ, 0 < n ∧ r = UFull n / n} = (6:ℝ)/13 := by
  let S := {r : ℝ | ∃ n : ℕ, 0 < n ∧ r = UFull n / n}
  have base (r) (hr : r ∈ S) : (6:ℝ)/13 ≤ r := by
    obtain ⟨n,hn,rfl⟩ := hr
    rw [← exact_limit]
    exact UFull_lim_le_div hn.ne'
  have hne : S.Nonempty := ⟨UFull 1 / (1:ℕ), 1, by decide, rfl⟩
  have hb : BddBelow S := ⟨_,base⟩
  refine le_antisymm (ge_of_tendsto tends ?_) (le_csInf hne base)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact csInf_le hb ⟨n,hn,rfl⟩

#print axioms feasible_six
#print axioms lower
#print axioms finite_bound
#print axioms exact_limit
#print axioms tends
#print axioms positive_infimum
end GrokU.FullLimit
