-- SPDX-License-Identifier: Apache-2.0
import MakerBreaker5AP
import MakerBreaker5APTable
import MakerBreaker5APShard0
import MakerBreaker5APShard1
import MakerBreaker5APShard2
import MakerBreaker5APShard3
import MakerBreaker5APShard4
import MakerBreaker5APShard5
import MakerBreaker5APShard6
import MakerBreaker5APShard7

/-!
# Unconditional Zero-Mathlib Lean 4.35.0 Proof of `M_MF(5) ≤ 28` (`Q14` Upper Half)

Assembles all 8 kernel-verified strategy DAG shards (10,202 internal canonical nodes +
52,285 inline `O(1)` 2-move fork certificates) to prove:

* `maker_wins_5ap_28_mf : MakerWins5 28 true 0 0`
* `maker_wins_5ap_ge_28 : ∀ N : Nat, 28 ≤ N → MakerWins5 N true 0 0`

Strictly constructive axioms `[propext, Quot.sound]` — ZERO `sorry`, ZERO `native_decide`,
ZERO `Classical.choice`! Also includes 2 live negative tamper controls confirming that
corrupted fork witnesses or missing Breaker replies are rejected by `checkNode`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

namespace MakerBreaker5AP

/-- Linear `O(S)` accumulator inorder traversal of `MBTree` (zero list appends). -/
def toListAcc : MBTree → List (Nat × Nat × Nat) → List (Nat × Nat × Nat)
  | .leaf, acc => acc
  | .node id M B l r, acc => toListAcc l ((id, M, B) :: toListAcc r acc)

private theorem lookup_mem_toListAcc (k : Nat) (t : MBTree) (M B : Nat) (acc : List (Nat × Nat × Nat))
    (h : t.lookup k = some (M, B)) : (k, M, B) ∈ toListAcc t acc := by
  induction t generalizing acc with
  | leaf => cases h
  | node id M0 B0 l r ihl ihr =>
    unfold MBTree.lookup at h
    unfold toListAcc
    have hmem_acc : ∀ (u : MBTree) (x : Nat × Nat × Nat) (a : List (Nat × Nat × Nat)),
        x ∈ a → x ∈ toListAcc u a := by
      intro u
      induction u with
      | leaf => intro x a hx; exact hx
      | node _ _ _ ul ur ihul ihur =>
        intro x a hx
        exact ihul _ _ (List.Mem.tail _ (ihur _ _ hx))
    by_cases heq : k == id
    · simp only [heq, ite_true] at h
      have hk : k = id := beq_iff_eq.mp heq
      injection h with hpair
      injection hpair with hM hB
      subst hk; subst hM; subst hB
      exact hmem_acc l _ _ (List.Mem.head _)
    · simp only [heq] at h
      by_cases hlt : k < id
      · simp only [hlt, ite_true] at h
        exact ihl _ h
      · simp only [hlt, ite_false] at h
        exact hmem_acc l _ _ (List.Mem.tail _ (ihr _ h))

/-- Consume a prefix of `(id, M, B)` triples matching `ns` without concatenating shards. -/
def consumeShard : List (Nat × Nat × Nat) → List Node5 → Option (List (Nat × Nat × Nat))
  | ts, [] => some ts
  | (id, M, B) :: ts, nd :: ns =>
    if (id == nd.id) && (M == nd.M) && (B == nd.B) then consumeShard ts ns else none
  | [], _ :: _ => none

private theorem consumeShard_sound :
    ∀ ns ts rem, consumeShard ts ns = some rem →
      ∀ id M B, (id, M, B) ∈ ts →
        (∃ nd ∈ ns, nd.id = id ∧ nd.M = M ∧ nd.B = B) ∨ (id, M, B) ∈ rem := by
  intro ns
  induction ns with
  | nil =>
    intro ts rem hc id M B hmem
    unfold consumeShard at hc
    injection hc with hEq
    subst hEq
    exact Or.inr hmem
  | cons nd ns' ih =>
    intro ts rem hc id M B hmem
    cases ts with
    | nil => cases hc
    | cons p ts' =>
      rcases p with ⟨id0, M0, B0⟩
      unfold consumeShard at hc
      by_cases hcond : ((id0 == nd.id) && (M0 == nd.M) && (B0 == nd.B)) = true
      · simp only [hcond, ite_true] at hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        cases hmem with
        | head =>
          exact Or.inl ⟨nd, List.Mem.head ns', hcond.1.1.symm, hcond.1.2.symm, hcond.2.symm⟩
        | tail _ hmem' =>
          rcases ih ts' rem hc id M B hmem' with ⟨nd', hnd', h1, h2, h3⟩ | hrem
          · exact Or.inl ⟨nd', List.Mem.tail nd hnd', h1, h2, h3⟩
          · exact Or.inr hrem
      · simp only [hcond] at hc
        cases hc

/-- Match a list of shard lists sequentially against `ts`, requiring exact exhaustion. -/
def matchShards : List (Nat × Nat × Nat) → List (List Node5) → Bool
  | ts, [] => ts.isEmpty
  | ts, sh :: shs =>
    match consumeShard ts sh with
    | none => false
    | some rem => matchShards rem shs

private theorem matchShards_sound :
    ∀ shs ts, matchShards ts shs = true →
      (∀ sh ∈ shs, checkNodeList mbTree5 sh = true) →
      ∀ id M B, (id, M, B) ∈ ts →
        ∃ nd, checkNode mbTree5 nd = true ∧ nd.id = id ∧ nd.M = M ∧ nd.B = B := by
  intro shs
  induction shs with
  | nil =>
    intro ts hm _ id M B hmem
    unfold matchShards at hm
    cases ts with
    | nil => cases hmem
    | cons _ _ => simp at hm
  | cons sh shs' ih =>
    intro ts hm hvalid id M B hmem
    unfold matchShards at hm
    cases hc : consumeShard ts sh with
    | none => rw [hc] at hm; cases hm
    | some rem =>
      rw [hc] at hm
      rcases consumeShard_sound sh ts rem hc id M B hmem with ⟨nd, hnd, h1, h2, h3⟩ | hrem
      · have hsh := hvalid sh (List.Mem.head shs')
        exact ⟨nd, checkNodeList_mem hsh nd hnd, h1, h2, h3⟩
      · exact ih rem hm (fun s hs => hvalid s (List.Mem.tail sh hs)) id M B hrem

def allShards5 : List (List Node5) :=
  [shard0, shard1, shard2, shard3, shard4, shard5, shard6, shard7]

/-- Linear `O(10202)` kernel check matching `mbTree5` against all 8 verified shards! -/
theorem tree_matches_allShards5 : matchShards (toListAcc mbTree5 []) allShards5 = true := by decide

private theorem allShards5_valid : ∀ sh ∈ allShards5, checkNodeList mbTree5 sh = true := by
  intro sh hmem
  unfold allShards5 at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact shard0_valid
  · exact shard1_valid
  · exact shard2_valid
  · exact shard3_valid
  · exact shard4_valid
  · exact shard5_valid
  · exact shard6_valid
  · exact shard7_valid

private theorem mbTree5_all_win : ∀ id cM cB, mbTree5.lookup id = some (cM, cB) → MakerWins5 28 true cM cB := by
  intro id
  refine Nat.strongRecOn id ?_
  intro k ih cM cB hlu
  have hmem := lookup_mem_toListAcc k mbTree5 cM cB [] hlu
  obtain ⟨nd, hnd, hid, hM, hB⟩ := matchShards_sound allShards5 (toListAcc mbTree5 []) tree_matches_allShards5 allShards5_valid k cM cB hmem
  rw [← hM, ← hB]
  apply checkNode_sound _ hnd
  intro cid cM' cB' hlt hlu'
  rw [hid] at hlt
  exact ih cid hlt cM' cB' hlu'

/-- **Theorem (`Q14` Upper Half, Unconditional Kernel Proof):** Maker wins the 5-AP Maker–Breaker game on `[0, 28)` moving first. -/
theorem maker_wins_5ap_28_mf : MakerWins5 28 true 0 0 :=
  mbTree5_all_win 10201 0 0 mbTree5_root

/-- **Theorem (`Q14` All-`N` Extension):** Maker wins the 5-AP Maker–Breaker game moving first on `[0, N)` for EVERY `N ≥ 28`. -/
theorem maker_wins_5ap_ge_28 (N : Nat) (hN : 28 ≤ N) : MakerWins5 N true 0 0 :=
  makerWins5_mono_board hN maker_wins_5ap_28_mf

/-! ## Live Negative Tamper Controls -/

/-- Negative control 1: dropping all Breaker replies at the root node is rejected. -/
theorem tamper_empty_branch_rejected :
    checkNode mbTree5 ⟨10201, 0, 0, 12, .branch []⟩ = false := by decide

/-- Negative control 2: a bogus fork leaf with non-5-AP witness `(a=0, d=1)` on empty board is rejected. -/
theorem tamper_bogus_fork_rejected :
    checkEdge mbTree5 10201 (setBit 0 12) 0 (.fork 0 1 2 3 0 1 0 1) = false := by decide

end MakerBreaker5AP
