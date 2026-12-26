import Init

/-!
A limit of fixed-size local tests. All moments on every set of at most
M vertices are realized by the same marginals of legal empty/singleton
laws. They need not come from one probability law on all n vertices.
-/
set_option autoImplicit false
namespace Angle16.Local

abbrev Moments := List Nat → Int

/-- Null support, one distinct vertex, or at least two distinct vertices. -/
def pseudo (M : Nat) : Moments
  | [] => M
  | i :: xs => if ∀ j ∈ xs, j = i then 1 else 0

def total {α : Type} (xs : List α) (f : α → Int) := (xs.map f).sum

/-- A sample is empty or is one vertex. A repeated index is idempotent. -/
def eval (a : Option Nat) : Moments
  | [] => 1
  | i :: xs => if (∀ j ∈ xs, j = i) ∧ a = some i then 1 else 0

def samples (M : Nat) (I : List Nat) : List (Option Nat) :=
  List.replicate (M - I.length) none ++ I.map some

/-- Exact agreement with empirical laws over legal configurations, including
all monomials and every overlap. Empty and singleton sets avoid every 3-AP. -/
def LocalLaws (M : Nat) (μ : Moments) : Prop :=
  ∀ I : List Nat, I.Nodup → I.length ≤ M →
    ∃ law : List (Option Nat), law.length = M ∧
      (∀ i, some i ∈ law → i ∈ I) ∧
      (∀ S : List Nat, S ⊆ I → μ S = total law (fun a => eval a S))

theorem one_hit (i : Nat) (I : List Nat) (hn : I.Nodup) :
    total I (fun j => if j = i then 1 else 0) = if i ∈ I then 1 else 0 := by
  induction I with
  | nil => simp [total]
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp hn
    have h := ih ht
    unfold total at *
    by_cases e : i = x
    · subst i
      simp [h,hx]
    · simp [Ne.symm e,e,h]

theorem constant {α : Type} (xs : List α) (y : Int) :
    total xs (fun _ => y) = xs.length * y := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    unfold total at *
    simp only [List.map_cons,List.sum_cons,ih,List.length_cons,Int.natCast_add,
      Int.cast_ofNat_Int,Int.add_mul]
    grind

theorem witness (M : Nat) : LocalLaws M (pseudo M) := by
  intro I hn hi
  have size : (samples M I).length = M := by
    simp only [samples,List.length_append,List.length_replicate,List.length_map]
    omega
  refine ⟨samples M I,size,?_,?_⟩
  · intro i he
    simpa [samples] using he
  · intro S hs
    cases S with
    | nil =>
      change (M : Int) = total (samples M I) (fun _ => 1)
      rw [constant,size,Int.mul_one]
    | cons i xs =>
      have hi' : i ∈ I := hs List.mem_cons_self
      by_cases same : ∀ j ∈ xs, j = i
      · have ht := one_hit i I hn
        have side (a : Option Nat) : eval a (i :: xs) = if a = some i then 1 else 0 := by
          unfold eval
          split <;> split <;> grind
        simp only [pseudo, ite_eq_left same, side]
        unfold total at ht ⊢
        simpa [samples,Function.comp_def,hi'] using ht.symm
      · simp only [pseudo,eval, same, false_and, ↓reduceIte]
        rw [constant,Int.mul_zero]

def objective (n : Nat) (μ : Moments) : Int :=
  total (List.range n) (fun i => μ [i])

theorem objective_eq (n M : Nat) : objective n (pseudo M) = n := by
  have h (i : Nat) : pseudo M [i] = 1 := by simp [pseudo]
  simp only [objective,h,constant,List.length_range,Int.mul_one]

/-- Any objective bound valid for all matching local laws loses at least
n/M. This is a restriction on local tests, even with exact marginals. -/
theorem local_limit (n M : Nat) (hp : 0 < M) (num den : Int)
    (bound : ∀ μ, LocalLaws M μ → den * objective n μ ≤ num * M) :
    den * (n : Int) ≤ num * M ∧ 0 < (M : Int) := by
  have h := bound _ (witness M)
  rw [objective_eq] at h
  exact ⟨h,by omega⟩

/-- The value of the global square (1 - sum x_i)^2 before division by M. -/
def globalSquare (n : Nat) (μ : Moments) : Int :=
  μ [] - 2 * objective n μ +
    total (List.range n) (fun i => total (List.range n) (fun j => μ [i,j]))

theorem fails_global (n M : Nat) (hl : M < n) : globalSquare n (pseudo M) < 0 := by
  have hx : total (List.range n) (fun i =>
      total (List.range n) (fun j => pseudo M [i,j])) = n := by
    have he (i : Nat) : total (List.range n) (fun j => pseudo M [i,j]) =
        if i ∈ List.range n then 1 else 0 := by
      simpa only [pseudo, List.mem_singleton, forall_eq] using
        one_hit i (List.range n) List.nodup_range
    simp only [he]
    have hh : total (List.range n) (fun i => if i ∈ List.range n then 1 else 0) =
        total (List.range n) (fun _ => 1) := by
      unfold total
      rw [List.map_congr_left (by intro i hi; exact ite_eq_left hi)]
    rw [hh,constant,List.length_range,Int.mul_one]
  rw [globalSquare,objective_eq,hx,pseudo]
  omega

end Angle16.Local
#print axioms Angle16.Local.witness
#print axioms Angle16.Local.local_limit
#print axioms Angle16.Local.fails_global
