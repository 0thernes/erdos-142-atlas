/-!
# Wave8Crowns.AdditiveCore
## Unconditional Additive Combinatorics Toolkit in Zero-Mathlib Lean 4.36.0
### (Ruzsa Triangle Inequality, Ruzsa Covering, Petridis–Plünnecke–Ruzsa, & Balog–Szemerédi–Gowers)

Proves unconditionally from first principles over ANY abelian group `AbGroup α`
(including `Int`, `Fin N` mod `N`, `F_p^n`, and `(Z/mZ)^n`) with zero Mathlib,
zero `sorry`, zero `native_decide`, `autoImplicit = false`, `warningAsError = true`,
and standard axioms only (`[propext, Classical.choice, Quot.sound]`):
1. `ruzsa_triangle_inequality`: `|A - C| * |B| ≤ |A - B| * |B - C|`
2. `ruzsa_diff_le_sum_mul_sum` & `ruzsa_diff_le_sum_sq`: `|A - A| * |A| ≤ |A + A| ^ 2`
3. `ruzsa_covering_lemma`: `|A + B| ≤ K * |B| → ∃ X ⊆ A, |X| ≤ K ∧ A ⊆ X + (B - B)`
4. `petridis_subset_theorem`: existence of nonempty `X ⊆ A` with
   `|X + B + C| * |X| ≤ |X + B| * |X + C|` for EVERY finite subset `C`!
5. `plunnecke_ruzsa_iterated_sum` & `plunnecke_ruzsa_mixed`:
   `|A + B| ≤ K * |A| → |mB| ≤ K^m * |A|` and `|mB - nB| ≤ K^(m+n) * |A|`!
6. `bsg_energy_to_dense_graph`, `bsg_dense_graph_small_diff`, &
   `balog_szemeredi_gowers_unconditional`:
   exact combinatorial Balog–Szemerédi–Gowers theorem converting high additive energy
   `K * E(A, A) ≥ |A|^3` into `A' ⊆ A` with `|A| ≤ 8 * K * |A'|` and
   `|A' - A'| ≤ 524288 * K^9 * |A|`!

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
-/

namespace Wave8Crowns.AdditiveCore

/-! ### 1. Universal Abelian Group -/

class AbGroup (α : Type) where
  zero : α
  add : α → α → α
  neg : α → α
  add_assoc : ∀ a b c : α, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : α, add a b = add b a
  zero_add : ∀ a : α, add zero a = a
  add_neg_cancel : ∀ a : α, add a (neg a) = zero

namespace AbGroup
variable {α : Type} [AbGroup α]

def sub (a b : α) : α := add a (neg b)

theorem add_zero (a : α) : add a zero = a := by
  rw [add_comm, zero_add]

theorem neg_add_cancel (a : α) : add (neg a) a = zero := by
  rw [add_comm, add_neg_cancel]

theorem add_left_cancel {a b c : α} (h : add a b = add a c) : b = c := by
  have h1 := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, neg_add_cancel, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : α} (h : add a c = add b c) : a = b := by
  rw [add_comm a c, add_comm b c] at h
  exact add_left_cancel h

theorem neg_neg (a : α) : neg (neg a) = a := by
  apply add_left_cancel (a := neg a)
  rw [add_neg_cancel, neg_add_cancel]

theorem neg_add (a b : α) : neg (add a b) = add (neg a) (neg b) := by
  apply add_left_cancel (a := add a b)
  rw [add_neg_cancel]
  have h : add (add a b) (add (neg a) (neg b)) = add (add a (neg a)) (add b (neg b)) := by
    rw [add_assoc, ← add_assoc b (neg a) (neg b), add_comm b (neg a), add_assoc (neg a) b (neg b),
        ← add_assoc a (neg a)]
  rw [h, add_neg_cancel, add_neg_cancel, zero_add]

theorem sub_add_cancel (a b : α) : add (sub a b) b = a := by
  unfold sub; rw [add_assoc, neg_add_cancel, add_zero]

theorem add_sub_cancel (a b : α) : sub (add a b) b = a := by
  unfold sub; rw [add_assoc, add_neg_cancel, add_zero]

theorem sub_eq_add_neg (a b : α) : sub a b = add a (neg b) := rfl

theorem sub_add_sub (a b c : α) : add (sub a b) (sub b c) = sub a c := by
  unfold sub; rw [add_assoc, ← add_assoc (neg b) b (neg c), neg_add_cancel, zero_add]

theorem sub_sub_cancel (a b : α) : sub a (sub a b) = b := by
  unfold sub; rw [neg_add, neg_neg, ← add_assoc, add_neg_cancel, zero_add]

theorem neg_sub (a b : α) : neg (sub a b) = sub b a := by
  unfold sub; rw [neg_add, neg_neg, add_comm]

theorem sub_self (a : α) : sub a a = zero := add_neg_cancel a

theorem neg_zero : neg (zero : α) = zero := by
  apply add_left_cancel (a := zero); rw [add_neg_cancel, zero_add]

end AbGroup

/-- Concrete `AbGroup` instance for the torsion-free integers `ℤ`. -/
instance : AbGroup Int where
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg_cancel := Int.add_right_neg

/-- Concrete `AbGroup` instance for `ℤ/Nℤ` (`Fin N`) for every `N ≥ 1`. -/
@[instance_reducible]
def abGroupFin (N : Nat) (hN : 0 < N) : AbGroup (Fin N) where
  zero := ⟨0, hN⟩
  add a b := ⟨(a.val + b.val) % N, Nat.mod_lt _ hN⟩
  neg a := ⟨(N - a.val % N) % N, Nat.mod_lt _ hN⟩
  add_assoc a b c := by
    apply Fin.ext
    show ((a.val + b.val) % N + c.val) % N = (a.val + (b.val + c.val) % N) % N
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  add_comm a b := by
    apply Fin.ext
    show (a.val + b.val) % N = (b.val + a.val) % N
    rw [Nat.add_comm]
  zero_add a := by
    apply Fin.ext
    show (0 + a.val) % N = a.val
    rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  add_neg_cancel a := by
    apply Fin.ext
    show (a.val + (N - a.val % N) % N) % N = 0
    rw [Nat.add_mod_mod, Nat.mod_eq_of_lt a.isLt]
    have ha : a.val < N := a.isLt
    have hsum : a.val + (N - a.val) = N := by omega
    rw [hsum, Nat.mod_self]

/-! ### 2. Deduplicated List-Backed Finite Sets & Exact Cardinality / Sum Machinery -/

def dedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs =>
    let rest := dedup xs
    if x ∈ rest then rest else x :: rest

theorem mem_dedup {α : Type} [DecidableEq α] {x : α} {l : List α} :
    x ∈ dedup l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedup]
  | cons a t ih =>
    simp only [dedup]
    split
    · rename_i h
      rw [ih, List.mem_cons]
      constructor
      · intro hx; exact Or.inr hx
      · intro hx; rcases hx with rfl | hx
        · exact ih.mp h
        · exact hx
    · simp [List.mem_cons, ih]

theorem nodup_dedup {α : Type} [DecidableEq α] (l : List α) : (dedup l).Nodup := by
  induction l with
  | nil => simp [dedup]
  | cons a t ih =>
    simp only [dedup]
    split
    · exact ih
    · rename_i h
      exact List.nodup_cons.mpr ⟨h, ih⟩

/-- Duplicate-free finite set over `α`. -/
structure FSet (α : Type) where
  elems : List α
  nodup : elems.Nodup

namespace FSet

def card {α : Type} (A : FSet α) : Nat := A.elems.length

instance {α : Type} : Membership α (FSet α) := ⟨fun A x => x ∈ A.elems⟩

instance {α : Type} [DecidableEq α] (x : α) (A : FSet α) : Decidable (x ∈ A) :=
  inferInstanceAs (Decidable (x ∈ A.elems))

def empty {α : Type} : FSet α := ⟨[], List.nodup_nil⟩

def singleton {α : Type} (x : α) : FSet α :=
  ⟨[x], List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩

def filter {α : Type} (p : α → Bool) (A : FSet α) : FSet α :=
  ⟨A.elems.filter p, A.nodup.filter _⟩

def Subset {α : Type} (A B : FSet α) : Prop := ∀ x, x ∈ A → x ∈ B

infixl:50 " ⊆ᶠ " => Subset

def sum {α : Type} (A : FSet α) (f : α → Nat) : Nat :=
  (A.elems.map f).sum

theorem mem_empty {α : Type} {x : α} : ¬(x ∈ (empty : FSet α)) := by
  change ¬(x ∈ ([] : List α)); simp

theorem card_empty {α : Type} : (empty : FSet α).card = 0 := rfl

theorem mem_singleton {α : Type} {x y : α} : x ∈ singleton y ↔ x = y := by
  change x ∈ [y] ↔ x = y; simp

theorem card_singleton {α : Type} (x : α) : (singleton x).card = 1 := rfl

theorem mem_filter {α : Type} {p : α → Bool} {x : α} {A : FSet α} :
    x ∈ filter p A ↔ x ∈ A ∧ p x = true := by
  change x ∈ A.elems.filter p ↔ x ∈ A.elems ∧ p x = true
  exact List.mem_filter

theorem card_filter_add_not {α : Type} (p : α → Bool) (A : FSet α) :
    (filter p A).card + (filter (fun x => !p x) A).card = A.card := by
  have aux : ∀ l : List α, (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      cases hp : p a <;> simp [hp] <;> omega
  exact aux A.elems

theorem sum_congr {α : Type} {A : FSet α} {f g : α → Nat} (h : ∀ x, x ∈ A → f x = g x) :
    A.sum f = A.sum g := by
  have aux : ∀ l : List α, (∀ x, x ∈ l → f x = g x) → (l.map f).sum = (l.map g).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      simp [hl a (List.mem_cons_self ..), ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
  exact aux A.elems h

theorem sum_le_sum {α : Type} {A : FSet α} {f g : α → Nat} (h : ∀ x, x ∈ A → f x ≤ g x) :
    A.sum f ≤ A.sum g := by
  have aux : ∀ l : List α, (∀ x, x ∈ l → f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 := hl a (List.mem_cons_self ..)
      have h2 := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      omega
  exact aux A.elems h

theorem sum_const {α : Type} (A : FSet α) (c : Nat) : A.sum (fun _ => c) = A.card * c := by
  have aux : ∀ l : List α, (l.map (fun _ => c)).sum = l.length * c := by
    intro l
    induction l with
    | nil => simp
    | cons _ t ih => simp [ih, Nat.succ_mul, Nat.add_comm]
  exact aux A.elems

theorem sum_mul_left {α : Type} (A : FSet α) (c : Nat) (f : α → Nat) :
    A.sum (fun x => c * f x) = c * A.sum f := by
  have aux : ∀ l : List α, (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
    intro l
    induction l with
    | nil => simp
    | cons _ t ih => simp [ih, Nat.mul_add]
  exact aux A.elems

theorem sum_add {α : Type} (A : FSet α) (f g : α → Nat) :
    A.sum (fun x => f x + g x) = A.sum f + A.sum g := by
  have aux : ∀ l : List α, (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
    intro l
    induction l with
    | nil => simp
    | cons _ t ih => simp [ih]; omega
  exact aux A.elems

theorem sum_comm {α β : Type} (A : FSet α) (B : FSet β) (f : α → β → Nat) :
    A.sum (fun a => B.sum (fun b => f a b)) = B.sum (fun b => A.sum (fun a => f a b)) := by
  have aux : ∀ la : List α, ∀ lb : List β,
      (la.map (fun a => (lb.map (fun b => f a b)).sum)).sum =
      (lb.map (fun b => (la.map (fun a => f a b)).sum)).sum := by
    intro la lb
    induction la with
    | nil =>
      simp only [List.map_nil, List.sum_nil]
      induction lb with
      | nil => simp
      | cons _ tb ihb =>
        rw [List.map_cons, List.sum_cons, Nat.zero_add]
        exact ihb
    | cons a ta iha =>
      simp only [List.map_cons, List.sum_cons, iha]
      clear iha
      induction lb with
      | nil => simp
      | cons b tb ihb =>
        simp only [List.map_cons, List.sum_cons]
        omega
  exact aux A.elems B.elems

theorem sum_filter_le {α : Type} (p : α → Bool) (A : FSet α) (f : α → Nat) :
    (filter p A).sum f ≤ A.sum f := by
  have aux : ∀ l : List α, ((l.filter p).map f).sum ≤ (l.map f).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      cases hp : p a <;> simp [hp] <;> omega
  exact aux A.elems

theorem sum_filter_add_not {α : Type} (p : α → Bool) (A : FSet α) (f : α → Nat) :
    (filter p A).sum f + (filter (fun x => !p x) A).sum f = A.sum f := by
  have aux : ∀ l : List α,
      ((l.filter p).map f).sum + ((l.filter (fun x => !p x)).map f).sum = (l.map f).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      cases hp : p a <;> simp [hp] <;> omega
  exact aux A.elems

theorem sum_indicator_eq_card_filter {α : Type} (A : FSet α) (p : α → Bool) :
    A.sum (fun x => if p x then 1 else 0) = (filter p A).card := by
  have aux : ∀ l : List α, (l.map (fun x => if p x then 1 else 0)).sum = (l.filter p).length := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      cases hp : p a <;> simp [hp, ih] <;> omega
  exact aux A.elems

/-- Exact integer Cauchy–Schwarz over any `FSet α`:
    `(∑_{a ∈ A} f(a))^2 ≤ |A| * ∑_{a ∈ A} f(a)^2`. -/
theorem nat_cauchy_schwarz {α : Type} (A : FSet α) (f : α → Nat) :
    (A.sum f) ^ 2 ≤ A.card * A.sum (fun a => f a ^ 2) := by
  have hsq_pair : ∀ x y : Nat, 2 * x * y ≤ x ^ 2 + y ^ 2 := by
    have hle : ∀ a b : Nat, a ≤ b → 2 * a * b ≤ a * a + b * b := by
      intro a b hab
      have hb : b = a + (b - a) := (Nat.add_sub_cancel' hab).symm
      generalize b - a = d at hb
      subst hb
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.two_mul, Nat.add_mul, Nat.add_mul a a d, Nat.mul_add d a d]
      have hcomm : d * a = a * d := Nat.mul_comm d a
      rw [hcomm]
      omega
    intro x y
    have hpow : ∀ m : Nat, m ^ 2 = m * m := fun m => by simp [Nat.pow_succ]
    rw [hpow, hpow]
    by_cases hxy : x ≤ y
    · exact hle x y hxy
    · have h := hle y x (by omega)
      have hcomm : 2 * y * x = 2 * x * y := by ac_rfl
      omega
  have hlin : ∀ (c : Nat) (l : List α),
      2 * c * (l.map f).sum ≤ l.length * c ^ 2 + (l.map (fun x => f x ^ 2)).sum := by
    intro c l
    induction l with
    | nil => simp
    | cons b tb iht =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hpair := hsq_pair c (f b)
      have hmul : (tb.length + 1) * c ^ 2 = tb.length * c ^ 2 + c ^ 2 := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hmul, Nat.mul_add]
      omega
  have hstep : ∀ l : List α,
      ((l.map f).sum) ^ 2 ≤ l.length * (l.map (fun a => f a ^ 2)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      let S := (t.map f).sum
      let Q := (t.map (fun x => f x ^ 2)).sum
      let n := t.length
      change (f a + S) ^ 2 ≤ (n + 1) * (f a ^ 2 + Q)
      change S ^ 2 ≤ n * Q at ih
      have h2 : 2 * f a * S ≤ n * (f a) ^ 2 + Q := hlin (f a) t
      have hpow : ∀ m : Nat, m ^ 2 = m * m := fun m => by simp [Nat.pow_succ]
      have hlhs : (f a + S) ^ 2 = f a ^ 2 + 2 * f a * S + S ^ 2 := by
        rw [hpow, hpow, hpow]
        calc (f a + S) * (f a + S)
            = f a * f a + f a * S + (S * f a + S * S) := by rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          _ = f a * f a + 2 * f a * S + S * S := by
              rw [Nat.mul_comm S (f a), Nat.two_mul, Nat.add_mul]; omega
      have hrhs : (n + 1) * (f a ^ 2 + Q) = f a ^ 2 + (n * f a ^ 2 + Q) + n * Q := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]; omega
      rw [hlhs, hrhs]
      omega
  exact hstep A.elems

section DecOps
variable {α β : Type} [DecidableEq α] [DecidableEq β]

def ofList (l : List α) : FSet α := ⟨dedup l, nodup_dedup l⟩

def insert (x : α) (A : FSet α) : FSet α :=
  if hx : x ∈ A.elems then A else ⟨x :: A.elems, List.nodup_cons.mpr ⟨hx, A.nodup⟩⟩

def union (A B : FSet α) : FSet α := ofList (A.elems ++ B.elems)

def inter (A B : FSet α) : FSet α :=
  ⟨A.elems.filter (fun x => decide (x ∈ B)), A.nodup.filter _⟩

def sdiff (A B : FSet α) : FSet α :=
  ⟨A.elems.filter (fun x => !decide (x ∈ B)), A.nodup.filter _⟩

def image (f : α → β) (A : FSet α) : FSet β := ofList (A.elems.map f)

def prod (A : FSet α) (B : FSet β) : FSet (α × β) :=
  ofList (A.elems.flatMap (fun a => B.elems.map (fun b => (a, b))))

theorem mem_insert {x y : α} {A : FSet α} : x ∈ insert y A ↔ x = y ∨ x ∈ A := by
  unfold insert
  split
  · rename_i hy
    constructor
    · intro hx; exact Or.inr hx
    · intro h; rcases h with rfl | hx
      · exact hy
      · exact hx
  · change x ∈ y :: A.elems ↔ x = y ∨ x ∈ A.elems
    exact List.mem_cons

theorem card_insert_of_not_mem {x : α} {A : FSet α} (hx : ¬(x ∈ A)) :
    (insert x A).card = A.card + 1 := by
  have hx' : ¬(x ∈ A.elems) := hx
  unfold insert card
  split
  · rename_i h; exact absurd h hx'
  · rfl

theorem mem_union {x : α} {A B : FSet α} : x ∈ union A B ↔ x ∈ A ∨ x ∈ B := by
  change x ∈ dedup (A.elems ++ B.elems) ↔ x ∈ A.elems ∨ x ∈ B.elems
  rw [mem_dedup, List.mem_append]

theorem mem_inter {x : α} {A B : FSet α} : x ∈ inter A B ↔ x ∈ A ∧ x ∈ B := by
  change x ∈ A.elems.filter (fun y => decide (y ∈ B)) ↔ x ∈ A.elems ∧ x ∈ B
  simp [List.mem_filter]

theorem mem_sdiff {x : α} {A B : FSet α} : x ∈ sdiff A B ↔ x ∈ A ∧ ¬(x ∈ B) := by
  change x ∈ A.elems.filter (fun y => !decide (y ∈ B)) ↔ x ∈ A.elems ∧ ¬(x ∈ B)
  simp [List.mem_filter]

omit [DecidableEq α] in
theorem mem_image {f : α → β} {y : β} {A : FSet α} :
    y ∈ image f A ↔ ∃ x, x ∈ A ∧ f x = y := by
  change y ∈ dedup (A.elems.map f) ↔ ∃ x, x ∈ A.elems ∧ f x = y
  rw [mem_dedup, List.mem_map]

theorem mem_prod {p : α × β} {A : FSet α} {B : FSet β} :
    p ∈ prod A B ↔ p.1 ∈ A ∧ p.2 ∈ B := by
  change p ∈ dedup (A.elems.flatMap (fun a => B.elems.map (fun b => (a, b)))) ↔
    p.1 ∈ A.elems ∧ p.2 ∈ B.elems
  rw [mem_dedup, List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, hp⟩
    rw [List.mem_map] at hp
    rcases hp with ⟨b, hb, rfl⟩
    exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩
    exact ⟨p.1, ha, List.mem_map.mpr ⟨p.2, hb, rfl⟩⟩

theorem length_le_of_nodup_subset {l₁ l₂ : List α} (hnd : l₁.Nodup)
    (hsub : ∀ x, x ∈ l₁ → x ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a t ih =>
    have hnd_a : a ∉ t := (List.nodup_cons.mp hnd).1
    have hnd_t : t.Nodup := (List.nodup_cons.mp hnd).2
    have ha : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hsub_t : ∀ x, x ∈ t → x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd_a (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hlen := ih hnd_t hsub_t
    have herase : (l₂.erase a).length + 1 = l₂.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < l₂.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

theorem card_le_card_of_subset {A B : FSet α} (h : A ⊆ᶠ B) : A.card ≤ B.card :=
  length_le_of_nodup_subset A.nodup h

theorem card_eq_card_of_equiv {A B : FSet α} (h : ∀ x, x ∈ A ↔ x ∈ B) : A.card = B.card :=
  Nat.le_antisymm
    (card_le_card_of_subset fun x hx => (h x).mp hx)
    (card_le_card_of_subset fun x hx => (h x).mpr hx)

theorem card_inter_add_sdiff (A B : FSet α) :
    (inter A B).card + (sdiff A B).card = A.card :=
  card_filter_add_not (fun x => decide (x ∈ B)) A

theorem card_union_add_inter (A B : FSet α) :
    (union A B).card + (inter A B).card = A.card + B.card := by
  have hpart : (union A B).card = (sdiff A B).card + B.card := by
    have hnd : ((sdiff A B).elems ++ B.elems).Nodup := by
      rw [List.nodup_append]
      refine ⟨(sdiff A B).nodup, B.nodup, ?_⟩
      intro x hx y hy hxy
      subst hxy
      exact (mem_sdiff.mp hx).2 hy
    have heq : ∀ x, x ∈ (union A B).elems ↔ x ∈ (sdiff A B).elems ++ B.elems := by
      intro x
      rw [List.mem_append]
      change x ∈ union A B ↔ x ∈ sdiff A B ∨ x ∈ B
      rw [mem_union, mem_sdiff]
      by_cases hxB : x ∈ B <;> simp [hxB]
    have h1 := length_le_of_nodup_subset (union A B).nodup (fun x hx => (heq x).mp hx)
    have h2 := length_le_of_nodup_subset hnd (fun x hx => (heq x).mpr hx)
    rw [List.length_append] at h1 h2
    exact Nat.le_antisymm h1 h2
  have h2 := card_inter_add_sdiff A B
  omega

omit [DecidableEq α] in
theorem card_image_le (f : α → β) (A : FSet α) : (image f A).card ≤ A.card := by
  have hsub : ∀ y, y ∈ (image f A).elems → y ∈ A.elems.map f := fun y hy => mem_dedup.mp hy
  have hle := length_le_of_nodup_subset (image f A).nodup hsub
  rw [List.length_map] at hle
  exact hle

omit [DecidableEq α] in
theorem card_image_of_inj {f : α → β} {A : FSet α}
    (hinj : ∀ x y, x ∈ A → y ∈ A → f x = f y → x = y) :
    (image f A).card = A.card := by
  have hnd : (A.elems.map f).Nodup := by
    have aux : ∀ l : List α, l.Nodup → (∀ x y, x ∈ l → y ∈ l → f x = f y → x = y) →
        (l.map f).Nodup := by
      intro l
      induction l with
      | nil => intros; simp
      | cons a t ih =>
        intro hnd_l hinj_l
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih (List.nodup_cons.mp hnd_l).2
          (fun x y hx hy => hinj_l x y (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hy))⟩
        intro hmem
        rw [List.mem_map] at hmem
        rcases hmem with ⟨b, hb, hfb⟩
        have hba := hinj_l b a (List.mem_cons_of_mem _ hb) (List.mem_cons_self ..) hfb
        exact (List.nodup_cons.mp hnd_l).1 (hba ▸ hb)
    exact aux A.elems A.nodup hinj
  have h1 := card_image_le f A
  have h2 := length_le_of_nodup_subset hnd (fun y hy => mem_dedup.mpr hy)
  rw [List.length_map] at h2
  exact Nat.le_antisymm h1 h2

omit [DecidableEq α] in
theorem card_le_of_inj {A : FSet α} {B : FSet β} (f : α → β)
    (hmap : ∀ x, x ∈ A → f x ∈ B)
    (hinj : ∀ x y, x ∈ A → y ∈ A → f x = f y → x = y) :
    A.card ≤ B.card := by
  have h1 : (image f A).card = A.card := card_image_of_inj hinj
  have h2 : (image f A).card ≤ B.card := card_le_card_of_subset (fun y hy => by
    rcases mem_image.mp hy with ⟨x, hx, rfl⟩
    exact hmap x hx)
  omega

omit [DecidableEq α] [DecidableEq β] in
theorem nodup_flatMap_prod (A : FSet α) (B : FSet β) :
    (A.elems.flatMap (fun a => B.elems.map (fun b => (a, b)))).Nodup := by
  have aux : ∀ l : List α, l.Nodup →
      (l.flatMap (fun a => B.elems.map (fun b => (a, b)))).Nodup := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a t ih =>
      intro hnd_l
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨?_, ih (List.nodup_cons.mp hnd_l).2, ?_⟩
      · exact B.nodup.map (fun b => (a, b)) (fun _ _ hne heq => hne (Prod.mk.inj heq).2)
      · intro p hp q hq hpq
        subst hpq
        rcases List.mem_map.mp hp with ⟨b₁, _, rfl⟩
        rcases List.mem_flatMap.mp hq with ⟨a₂, ha₂, hp₂⟩
        rcases List.mem_map.mp hp₂ with ⟨b₂, _, heq⟩
        exact (List.nodup_cons.mp hnd_l).1 ((Prod.mk.inj heq).1 ▸ ha₂)
  exact aux A.elems A.nodup

theorem card_prod (A : FSet α) (B : FSet β) : (prod A B).card = A.card * B.card := by
  have hnd := nodup_flatMap_prod A B
  have hlen : (A.elems.flatMap (fun a => B.elems.map (fun b => (a, b)))).length =
      A.elems.length * B.elems.length := by
    have aux : ∀ l : List α,
        (l.flatMap (fun a => B.elems.map (fun b => (a, b)))).length = l.length * B.elems.length := by
      intro l
      induction l with
      | nil => simp
      | cons _ t ih =>
        simp [List.flatMap_cons, List.length_append, List.length_map, ih, Nat.succ_mul, Nat.add_comm]
    exact aux A.elems
  have h1 := length_le_of_nodup_subset (prod A B).nodup (fun p hp => mem_dedup.mp hp)
  have h2 := length_le_of_nodup_subset hnd (fun p hp => mem_dedup.mpr hp)
  have h1' : (prod A B).card ≤ (A.elems.flatMap (fun a => B.elems.map (fun b => (a, b)))).length := h1
  have h2' : (A.elems.flatMap (fun a => B.elems.map (fun b => (a, b)))).length ≤ (prod A B).card := h2
  have hcard : A.card * B.card = A.elems.length * B.elems.length := rfl
  omega

theorem not_mem_erase_of_nodup {l : List α} (hnd : l.Nodup) (a : α) : a ∉ l.erase a := by
  induction l with
  | nil => simp
  | cons b t ih =>
    by_cases hba : b = a
    · subst hba
      simp [List.erase_cons_head, (List.nodup_cons.mp hnd).1]
    · have hbeq : ¬(b == a) = true := by simp [hba]
      simp only [List.erase_cons_tail hbeq, List.mem_cons, not_or]
      exact ⟨Ne.symm hba, ih (List.nodup_cons.mp hnd).2⟩

theorem sum_eq_card_prod_filter (A : FSet α) (B : FSet β) (p : α → β → Bool) :
    A.sum (fun a => (filter (fun b => p a b) B).card) =
    (filter (fun ab => p ab.1 ab.2) (prod A B)).card := by
  have h1 : ∀ a, (filter (fun b => p a b) B).card = B.sum (fun b => if p a b then 1 else 0) :=
    fun a => (sum_indicator_eq_card_filter B (fun b => p a b)).symm
  rw [sum_congr (fun a _ => h1 a)]
  have hprod_sum : ∀ f : α × β → Nat,
      (prod A B).sum f = A.sum (fun a => B.sum (fun b => f (a, b))) := by
    intro f
    have hl_nd := nodup_flatMap_prod A B
    have hperm : ∀ l₁ l₂ : List (α × β), l₁.Nodup → l₂.Nodup →
        (∀ x, x ∈ l₁ ↔ x ∈ l₂) → (l₁.map f).sum = (l₂.map f).sum := by
      intro l₁
      induction l₁ with
      | nil =>
        intro l₂ _ _ h
        cases l₂ with
        | nil => simp
        | cons b _ => exfalso; exact List.not_mem_nil ((h b).mpr (List.mem_cons_self ..))
      | cons a t ih =>
        intro l₂ hnd₁ hnd₂ h
        have ha : a ∈ l₂ := (h a).mp (List.mem_cons_self ..)
        have hnd_e : (l₂.erase a).Nodup := hnd₂.erase a
        have heq_e : ∀ x, x ∈ t ↔ x ∈ l₂.erase a := by
          intro x
          constructor
          · intro hx
            have hne : x ≠ a := fun he => (List.nodup_cons.mp hnd₁).1 (he ▸ hx)
            exact (List.mem_erase_of_ne hne).mpr ((h x).mp (List.mem_cons_of_mem _ hx))
          · intro hx
            have hne : x ≠ a := fun hxa => not_mem_erase_of_nodup hnd₂ a (hxa ▸ hx)
            have hx2 := List.mem_of_mem_erase hx
            rcases List.mem_cons.mp ((h x).mpr hx2) with rfl | hxt
            · exact absurd rfl hne
            · exact hxt
        have hsum_er : (l₂.map f).sum = f a + ((l₂.erase a).map f).sum := by
          clear ih heq_e hnd₁ hnd_e h t
          induction l₂ with
          | nil => cases ha
          | cons b tb ih2 =>
            by_cases hba : b = a
            · subst hba; simp [List.erase_cons_head]
            · have hbeq : ¬(b == a) = true := by simp [hba]
              simp only [List.erase_cons_tail hbeq, List.map_cons, List.sum_cons]
              have ha_tb : a ∈ tb := by
                rcases List.mem_cons.mp ha with rfl | htb
                · exact absurd rfl hba
                · exact htb
              rw [ih2 (List.nodup_cons.mp hnd₂).2 ha_tb]
              omega
        rw [List.map_cons, List.sum_cons, hsum_er,
            ih (l₂.erase a) (List.nodup_cons.mp hnd₁).2 hnd_e heq_e]
    have hmem_eq : ∀ x, x ∈ (prod A B).elems ↔
        x ∈ A.elems.flatMap (fun a => B.elems.map (fun b => (a, b))) :=
      fun _ => mem_dedup
    change ((prod A B).elems.map f).sum = _
    rw [hperm (prod A B).elems _ (prod A B).nodup hl_nd hmem_eq]
    have hflat : ∀ l : List α,
        ((l.flatMap (fun a => B.elems.map (fun b => (a, b)))).map f).sum =
        (l.map (fun a => (B.elems.map (fun b => f (a, b))).sum)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]
        have hmap : ((B.elems.map (fun b => (a, b))).map f) = B.elems.map (fun b => f (a, b)) := by
          rw [List.map_map]; rfl
        rw [hmap]
    exact hflat A.elems
  rw [← hprod_sum (fun ab => if p ab.1 ab.2 then 1 else 0)]
  exact sum_indicator_eq_card_filter (prod A B) (fun ab => p ab.1 ab.2)

end DecOps
end FSet

/-! ### 3. Sumsets, Difference Sets, Translates, and Iterated Sumsets -/

section GroupOps
variable {α : Type} [DecidableEq α] [AbGroup α]

def sumset (A B : FSet α) : FSet α :=
  FSet.image (fun p => AbGroup.add p.1 p.2) (FSet.prod A B)

def diffset (A B : FSet α) : FSet α :=
  FSet.image (fun p => AbGroup.sub p.1 p.2) (FSet.prod A B)

def negset (A : FSet α) : FSet α :=
  FSet.image AbGroup.neg A

def translate (x : α) (A : FSet α) : FSet α :=
  FSet.image (fun a => AbGroup.add a x) A

def iterSum (B : FSet α) : Nat → FSet α
  | 0 => FSet.singleton AbGroup.zero
  | n + 1 => sumset (iterSum B n) B

theorem mem_sumset {x : α} {A B : FSet α} :
    x ∈ sumset A B ↔ ∃ a b, a ∈ A ∧ b ∈ B ∧ AbGroup.add a b = x := by
  unfold sumset; rw [FSet.mem_image]
  constructor
  · rintro ⟨⟨a, b⟩, hp, rfl⟩
    exact ⟨a, b, (FSet.mem_prod.mp hp).1, (FSet.mem_prod.mp hp).2, rfl⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨(a, b), FSet.mem_prod.mpr ⟨ha, hb⟩, rfl⟩

theorem mem_diffset {x : α} {A B : FSet α} :
    x ∈ diffset A B ↔ ∃ a b, a ∈ A ∧ b ∈ B ∧ AbGroup.sub a b = x := by
  unfold diffset; rw [FSet.mem_image]
  constructor
  · rintro ⟨⟨a, b⟩, hp, rfl⟩
    exact ⟨a, b, (FSet.mem_prod.mp hp).1, (FSet.mem_prod.mp hp).2, rfl⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨(a, b), FSet.mem_prod.mpr ⟨ha, hb⟩, rfl⟩

theorem mem_negset {x : α} {A : FSet α} :
    x ∈ negset A ↔ AbGroup.neg x ∈ A := by
  unfold negset; rw [FSet.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩; rw [AbGroup.neg_neg]; exact ha
  · intro h; exact ⟨AbGroup.neg x, h, AbGroup.neg_neg x⟩

theorem mem_translate {y x : α} {A : FSet α} :
    y ∈ translate x A ↔ ∃ a, a ∈ A ∧ AbGroup.add a x = y := by
  unfold translate; exact FSet.mem_image

theorem card_translate (x : α) (A : FSet α) : (translate x A).card = A.card :=
  FSet.card_image_of_inj (fun _ _ _ _ h => AbGroup.add_right_cancel h)

theorem card_negset (A : FSet α) : (negset A).card = A.card :=
  FSet.card_image_of_inj (fun _ _ _ _ h => by
    have := congrArg AbGroup.neg h; rwa [AbGroup.neg_neg, AbGroup.neg_neg] at this)

theorem card_sumset_comm (A B : FSet α) : (sumset A B).card = (sumset B A).card :=
  FSet.card_eq_card_of_equiv fun _ => by
    rw [mem_sumset, mem_sumset]
    constructor
    · rintro ⟨a, b, ha, hb, rfl⟩; exact ⟨b, a, hb, ha, AbGroup.add_comm b a⟩
    · rintro ⟨b, a, hb, ha, rfl⟩; exact ⟨a, b, ha, hb, AbGroup.add_comm a b⟩

theorem card_diffset_eq_sumset_neg (A B : FSet α) :
    (diffset A B).card = (sumset A (negset B)).card :=
  FSet.card_eq_card_of_equiv fun _ => by
    rw [mem_diffset, mem_sumset]
    constructor
    · rintro ⟨a, b, ha, hb, rfl⟩
      exact ⟨a, AbGroup.neg b, ha, mem_negset.mpr (by rw [AbGroup.neg_neg]; exact hb), rfl⟩
    · rintro ⟨a, nb, ha, hnb, rfl⟩
      exact ⟨a, AbGroup.neg nb, ha, mem_negset.mp hnb, by rw [AbGroup.sub_eq_add_neg, AbGroup.neg_neg]⟩

theorem sumset_subset_sumset {A A' B B' : FSet α}
    (hA : A ⊆ᶠ A') (hB : B ⊆ᶠ B') : sumset A B ⊆ᶠ sumset A' B' := by
  intro _ hx
  rcases mem_sumset.mp hx with ⟨a, b, ha, hb, rfl⟩
  exact mem_sumset.mpr ⟨a, b, hA a ha, hB b hb, rfl⟩

theorem card_sumset_zero (A : FSet α) : (sumset A (FSet.singleton AbGroup.zero)).card = A.card := by
  apply FSet.card_eq_card_of_equiv
  intro x
  rw [mem_sumset]
  constructor
  · rintro ⟨a, z, ha, hz, rfl⟩
    rw [FSet.mem_singleton.mp hz, AbGroup.add_zero]; exact ha
  · intro hx
    exact ⟨x, AbGroup.zero, hx, FSet.mem_singleton.mpr rfl, AbGroup.add_zero x⟩

/-! ### 4. THEOREM 1 — UNCONDITIONAL RUZSA TRIANGLE INEQUALITY -/

/-- **Unconditional Ruzsa Triangle Inequality** over ANY abelian group `AbGroup α`:
    `|A - C| * |B| ≤ |A - B| * |B - C|`. -/
theorem ruzsa_triangle_inequality (A B C : FSet α) :
    (diffset A C).card * B.card ≤ (diffset A B).card * (diffset B C).card := by
  have hrep : ∀ d : α, ∃ p : α × α, (d ∈ diffset A C → p.1 ∈ A ∧ p.2 ∈ C ∧ AbGroup.sub p.1 p.2 = d) := by
    intro d
    by_cases hd : d ∈ diffset A C
    · rcases mem_diffset.mp hd with ⟨a, c, ha, hc, hsub⟩
      exact ⟨(a, c), fun _ => ⟨ha, hc, hsub⟩⟩
    · exact ⟨(AbGroup.zero, AbGroup.zero), fun h => absurd h hd⟩
  let rep : α → α × α := fun d => Classical.choose (hrep d)
  have hrep_spec : ∀ d, d ∈ diffset A C → (rep d).1 ∈ A ∧ (rep d).2 ∈ C ∧ AbGroup.sub (rep d).1 (rep d).2 = d :=
    fun d => Classical.choose_spec (hrep d)
  let phi : α × α → α × α := fun p =>
    (AbGroup.sub (rep p.1).1 p.2, AbGroup.sub p.2 (rep p.1).2)
  have hmap : ∀ p, p ∈ FSet.prod (diffset A C) B →
      phi p ∈ FSet.prod (diffset A B) (diffset B C) := by
    intro ⟨d, b⟩ hp
    rcases FSet.mem_prod.mp hp with ⟨hd, hb⟩
    rcases hrep_spec d hd with ⟨ha, hc, _⟩
    exact FSet.mem_prod.mpr
      ⟨mem_diffset.mpr ⟨(rep d).1, b, ha, hb, rfl⟩,
       mem_diffset.mpr ⟨b, (rep d).2, hb, hc, rfl⟩⟩
  have hinj : ∀ p₁ p₂, p₁ ∈ FSet.prod (diffset A C) B → p₂ ∈ FSet.prod (diffset A C) B →
      phi p₁ = phi p₂ → p₁ = p₂ := by
    intro ⟨d₁, b₁⟩ ⟨d₂, b₂⟩ hp₁ hp₂ hphi
    rcases FSet.mem_prod.mp hp₁ with ⟨hd₁, _⟩
    rcases FSet.mem_prod.mp hp₂ with ⟨hd₂, _⟩
    rcases hrep_spec d₁ hd₁ with ⟨_, _, hsub₁⟩
    rcases hrep_spec d₂ hd₂ with ⟨_, _, hsub₂⟩
    have hfst : AbGroup.sub (rep d₁).1 b₁ = AbGroup.sub (rep d₂).1 b₂ := (Prod.mk.inj hphi).1
    have hsnd : AbGroup.sub b₁ (rep d₁).2 = AbGroup.sub b₂ (rep d₂).2 := (Prod.mk.inj hphi).2
    have hd_eq : d₁ = d₂ := by
      calc d₁ = AbGroup.sub (rep d₁).1 (rep d₁).2 := hsub₁.symm
        _ = AbGroup.add (AbGroup.sub (rep d₁).1 b₁) (AbGroup.sub b₁ (rep d₁).2) := (AbGroup.sub_add_sub ..).symm
        _ = AbGroup.add (AbGroup.sub (rep d₂).1 b₂) (AbGroup.sub b₂ (rep d₂).2) := by rw [hfst, hsnd]
        _ = AbGroup.sub (rep d₂).1 (rep d₂).2 := AbGroup.sub_add_sub ..
        _ = d₂ := hsub₂
    subst hd_eq
    have hb_eq : b₁ = b₂ := by
      have h1 : AbGroup.sub (rep d₁).1 (AbGroup.sub (rep d₁).1 b₁) =
                AbGroup.sub (rep d₁).1 (AbGroup.sub (rep d₁).1 b₂) := by rw [hfst]
      rwa [AbGroup.sub_sub_cancel, AbGroup.sub_sub_cancel] at h1
    subst hb_eq
    rfl
  have hle := FSet.card_le_of_inj phi hmap hinj
  rw [FSet.card_prod, FSet.card_prod] at hle
  exact hle

/-- Sum-difference Ruzsa triangle inequality: `|A - C| * |B| ≤ |A + B| * |B + C|`. -/
theorem ruzsa_diff_le_sum_mul_sum (A B C : FSet α) :
    (diffset A C).card * B.card ≤ (sumset A B).card * (sumset B C).card := by
  have h := ruzsa_triangle_inequality A (negset B) C
  rw [card_negset] at h
  have h1 : (diffset A (negset B)).card = (sumset A B).card := by
    rw [card_diffset_eq_sumset_neg]
    apply FSet.card_eq_card_of_equiv
    intro _
    rw [mem_sumset, mem_sumset]
    constructor
    · rintro ⟨a, b, ha, hb, rfl⟩
      rw [mem_negset, mem_negset, AbGroup.neg_neg] at hb
      exact ⟨a, b, ha, hb, rfl⟩
    · rintro ⟨a, b, ha, hb, rfl⟩
      exact ⟨a, b, ha, by rw [mem_negset, mem_negset, AbGroup.neg_neg]; exact hb, rfl⟩
  have h2 : (diffset (negset B) C).card = (sumset B C).card := by
    have ha := card_negset (sumset B C)
    have hb : (diffset (negset B) C).card = (negset (sumset B C)).card :=
      FSet.card_eq_card_of_equiv fun _ => by
        rw [mem_diffset, mem_negset, mem_sumset]
        constructor
        · rintro ⟨nb, c, hnb, hc, rfl⟩
          refine ⟨AbGroup.neg nb, c, mem_negset.mp hnb, hc, ?_⟩
          rw [AbGroup.sub_eq_add_neg, AbGroup.neg_add, AbGroup.neg_neg]
        · rintro ⟨b, c, hb, hc, heq⟩
          refine ⟨AbGroup.neg b, c, mem_negset.mpr (by rw [AbGroup.neg_neg]; exact hb), hc, ?_⟩
          have hneg := congrArg AbGroup.neg heq
          rw [AbGroup.neg_neg, AbGroup.neg_add] at hneg
          rw [AbGroup.sub_eq_add_neg]
          exact hneg
    omega
  rw [h1, h2] at h
  exact h

/-- Classical Ruzsa doubling corollary: `|A - A| * |A| ≤ |A + A| ^ 2`. -/
theorem ruzsa_diff_le_sum_sq (A : FSet α) :
    (diffset A A).card * A.card ≤ (sumset A A).card ^ 2 := by
  have h := ruzsa_diff_le_sum_mul_sum A A A
  simpa [Nat.pow_succ] using h

/-! ### 5. THEOREM 2 — UNCONDITIONAL RUZSA COVERING LEMMA -/

def PairwiseDisjointTranslates (X B : FSet α) : Prop :=
  ∀ x₁ x₂, x₁ ∈ X → x₂ ∈ X → x₁ ≠ x₂ →
    ∀ y, y ∈ translate x₁ B → ¬(y ∈ translate x₂ B)

theorem card_sumset_eq_mul_of_disjoint_translates (X B : FSet α)
    (hdisj : PairwiseDisjointTranslates X B) :
    (sumset X B).card = X.card * B.card := by
  have hmap : ∀ p, p ∈ FSet.prod X B → AbGroup.add p.1 p.2 ∈ sumset X B := fun p hp =>
    mem_sumset.mpr ⟨p.1, p.2, (FSet.mem_prod.mp hp).1, (FSet.mem_prod.mp hp).2, rfl⟩
  have hinj : ∀ p₁ p₂, p₁ ∈ FSet.prod X B → p₂ ∈ FSet.prod X B →
      AbGroup.add p₁.1 p₁.2 = AbGroup.add p₂.1 p₂.2 → p₁ = p₂ := by
    intro ⟨x₁, b₁⟩ ⟨x₂, b₂⟩ hp₁ hp₂ heq
    rcases FSet.mem_prod.mp hp₁ with ⟨hx₁, hb₁⟩
    rcases FSet.mem_prod.mp hp₂ with ⟨hx₂, hb₂⟩
    have hx_eq : x₁ = x₂ := by
      apply Classical.byContradiction
      intro hne
      have hy₁ : AbGroup.add b₁ x₁ ∈ translate x₁ B := mem_translate.mpr ⟨b₁, hb₁, rfl⟩
      have hy₂ : AbGroup.add b₁ x₁ ∈ translate x₂ B :=
        mem_translate.mpr ⟨b₂, hb₂, by rw [AbGroup.add_comm b₂ x₂, ← heq, AbGroup.add_comm]⟩
      exact hdisj x₁ x₂ hx₁ hx₂ hne _ hy₁ hy₂
    subst hx_eq
    have hb_eq : b₁ = b₂ := AbGroup.add_left_cancel heq
    subst hb_eq
    rfl
  have hle1 : X.card * B.card ≤ (sumset X B).card := by
    rw [← FSet.card_prod]
    exact FSet.card_le_of_inj (fun p => AbGroup.add p.1 p.2) hmap hinj
  have hle2 : (sumset X B).card ≤ X.card * B.card := by
    rw [← FSet.card_prod]
    exact FSet.card_image_le _ _
  exact Nat.le_antisymm hle2 hle1

theorem exists_maximal_disjoint_translates (A B : FSet α) :
    ∃ X : FSet α, X ⊆ᶠ A ∧ PairwiseDisjointTranslates X B ∧
      ∀ a, a ∈ A → a ∈ X ∨ ∃ x, x ∈ X ∧ ∃ y, y ∈ translate a B ∧ y ∈ translate x B := by
  have step : ∀ rem : Nat, ∀ X : FSet α,
      X ⊆ᶠ A → PairwiseDisjointTranslates X B → A.card - X.card ≤ rem →
      ∃ X' : FSet α, X' ⊆ᶠ A ∧ PairwiseDisjointTranslates X' B ∧
        ∀ a, a ∈ A → a ∈ X' ∨ ∃ x, x ∈ X' ∧ ∃ y, y ∈ translate a B ∧ y ∈ translate x B := by
    intro rem
    induction rem with
    | zero =>
      intro X hXA hdisj hrem
      refine ⟨X, hXA, hdisj, ?_⟩
      intro a ha
      by_cases haX : a ∈ X
      · exact Or.inl haX
      · exfalso
        have h1 := FSet.card_insert_of_not_mem haX
        have h2 : FSet.insert a X ⊆ᶠ A := fun z hz => by
          rcases FSet.mem_insert.mp hz with rfl | hzX
          · exact ha
          · exact hXA z hzX
        have h3 := FSet.card_le_card_of_subset h2
        omega
    | succ r ih =>
      intro X hXA hdisj hrem
      by_cases hmax : ∀ a, a ∈ A → a ∈ X ∨ ∃ x, x ∈ X ∧ ∃ y, y ∈ translate a B ∧ y ∈ translate x B
      · exact ⟨X, hXA, hdisj, hmax⟩
      · have hex : ∃ a, a ∈ A ∧ ¬(a ∈ X) ∧ ∀ x, x ∈ X → ∀ y, y ∈ translate a B → ¬(y ∈ translate x B) := by
          apply Classical.byContradiction
          intro hno
          apply hmax
          intro a ha
          by_cases haX : a ∈ X
          · exact Or.inl haX
          · right
            apply Classical.byContradiction
            intro hno2
            apply hno
            refine ⟨a, ha, haX, ?_⟩
            intro x hx y hya hyx
            exact hno2 ⟨x, hx, y, hya, hyx⟩
        rcases hex with ⟨a, haA, haX, hadisj⟩
        let X1 := FSet.insert a X
        have hX1A : X1 ⊆ᶠ A := fun z hz => by
          rcases FSet.mem_insert.mp hz with rfl | hzX
          · exact haA
          · exact hXA z hzX
        have hX1disj : PairwiseDisjointTranslates X1 B := by
          intro x₁ x₂ hx₁ hx₂ hne y hy₁ hy₂
          rcases FSet.mem_insert.mp hx₁ with rfl | hx₁'
          · rcases FSet.mem_insert.mp hx₂ with rfl | hx₂'
            · exact hne rfl
            · exact hadisj x₂ hx₂' y hy₁ hy₂
          · rcases FSet.mem_insert.mp hx₂ with rfl | hx₂'
            · exact hadisj x₁ hx₁' y hy₂ hy₁
            · exact hdisj x₁ x₂ hx₁' hx₂' hne y hy₁ hy₂
        have hcard1 : X1.card = X.card + 1 := FSet.card_insert_of_not_mem haX
        have hcardle : X1.card ≤ A.card := FSet.card_le_card_of_subset hX1A
        exact ih X1 hX1A hX1disj (by omega)
  exact step A.card FSet.empty (fun _ h => absurd h FSet.mem_empty)
    (fun _ _ h => absurd h FSet.mem_empty) (by simp [FSet.card_empty])

/-- **Unconditional Ruzsa Covering Lemma** over ANY abelian group `AbGroup α`:
    if `B` is nonempty and `|A + B| ≤ K * |B|`, then there exists `X ⊆ A` with
    `|X| ≤ K` and `A ⊆ X + (B - B)`. -/
theorem ruzsa_covering_lemma (A B : FSet α) (K : Nat)
    (hB : 0 < B.card) (hbound : (sumset A B).card ≤ K * B.card) :
    ∃ X : FSet α, X ⊆ᶠ A ∧ X.card ≤ K ∧ A ⊆ᶠ sumset X (diffset B B) := by
  rcases exists_maximal_disjoint_translates A B with ⟨X, hXA, hdisj, hmax⟩
  refine ⟨X, hXA, ?_, ?_⟩
  · have hmul : X.card * B.card = (sumset X B).card :=
      (card_sumset_eq_mul_of_disjoint_translates X B hdisj).symm
    have hsub : (sumset X B).card ≤ (sumset A B).card :=
      FSet.card_le_card_of_subset (sumset_subset_sumset hXA (fun _ h => h))
    have hle : X.card * B.card ≤ K * B.card := by omega
    exact Nat.le_of_mul_le_mul_right hle hB
  · intro a ha
    rcases hmax a ha with haX | ⟨x, hxX, y, hya, hyx⟩
    · cases he : B.elems with
      | nil => unfold FSet.card at hB; rw [he] at hB; simp at hB
      | cons b _ =>
        have hb : b ∈ B := by change b ∈ B.elems; rw [he]; exact List.mem_cons_self ..
        exact mem_sumset.mpr ⟨a, AbGroup.sub b b, haX, mem_diffset.mpr ⟨b, b, hb, hb, rfl⟩,
          by rw [AbGroup.sub_self, AbGroup.add_zero]⟩
    · rcases mem_translate.mp hya with ⟨b₁, hb₁, hy1⟩
      rcases mem_translate.mp hyx with ⟨b₂, hb₂, hy2⟩
      have haeq : AbGroup.add x (AbGroup.sub b₂ b₁) = a := by
        have h1 : AbGroup.add b₁ a = AbGroup.add b₂ x := hy1.trans hy2.symm
        have h2 : AbGroup.add a b₁ = AbGroup.add x b₂ := by
          rw [AbGroup.add_comm a b₁, AbGroup.add_comm x b₂]; exact h1
        have h3 := congrArg (fun z => AbGroup.sub z b₁) h2
        rw [AbGroup.add_sub_cancel] at h3
        rw [h3, AbGroup.sub_eq_add_neg, AbGroup.sub_eq_add_neg, AbGroup.add_assoc]
      exact mem_sumset.mpr ⟨x, AbGroup.sub b₂ b₁, hxX, mem_diffset.mpr ⟨b₂, b₁, hb₂, hb₁, rfl⟩, haeq⟩

/-! ### 6. THEOREM 3 — UNCONDITIONAL PETRIDIS SUBSET THEOREM & PLÜNNECKE–RUZSA -/

theorem exists_petridis_minimizer (A B : FSet α) (hA : 0 < A.card) :
    ∃ X : FSet α, X ⊆ᶠ A ∧ 0 < X.card ∧
      ∀ Y : FSet α, Y ⊆ᶠ A → (sumset X B).card * Y.card ≤ (sumset Y B).card * X.card := by
  have allSubs : ∀ l : List α, l.Nodup →
      ∃ subs : List (FSet α),
        (∀ S, S ∈ subs → S.elems.Nodup ∧ (∀ x, x ∈ S → x ∈ l)) ∧
        (∀ Y : FSet α, (∀ x, x ∈ Y → x ∈ l) → ∃ S, S ∈ subs ∧ ∀ x, x ∈ S ↔ x ∈ Y) := by
    intro l
    induction l with
    | nil =>
      intro _
      refine ⟨[FSet.empty], ?_, ?_⟩
      · intro S hS
        rcases List.mem_singleton.mp hS with rfl
        exact ⟨FSet.empty.nodup, fun _ h => absurd h FSet.mem_empty⟩
      · intro Y hY
        refine ⟨FSet.empty, List.mem_singleton.mpr rfl, fun x => ?_⟩
        constructor
        · intro hx; exact absurd hx FSet.mem_empty
        · intro hx; exact absurd (hY x hx) List.not_mem_nil
    | cons a t ih =>
      intro hnd
      have hnd_t : t.Nodup := (List.nodup_cons.mp hnd).2
      rcases ih hnd_t with ⟨subs, hsubs_ok, hsubs_cov⟩
      let subs' := subs ++ subs.map (fun S => FSet.insert a S)
      refine ⟨subs', ?_, ?_⟩
      · intro S hS
        rcases List.mem_append.mp hS with h1 | h2
        · rcases hsubs_ok S h1 with ⟨hsnd, hssub⟩
          exact ⟨hsnd, fun x hx => List.mem_cons_of_mem _ (hssub x hx)⟩
        · rcases List.mem_map.mp h2 with ⟨S0, hS0, rfl⟩
          rcases hsubs_ok S0 hS0 with ⟨_, hssub⟩
          refine ⟨(FSet.insert a S0).nodup, fun x hx => ?_⟩
          rcases FSet.mem_insert.mp hx with rfl | hx0
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (hssub x hx0)
      · intro Y hY
        let Y0 := FSet.filter (fun x => decide (x ≠ a)) Y
        have hY0 : ∀ x, x ∈ Y0 → x ∈ t := by
          intro x hx
          rcases FSet.mem_filter.mp hx with ⟨hxY, hne⟩
          have hne' : x ≠ a := by simpa using hne
          rcases List.mem_cons.mp (hY x hxY) with rfl | hxt
          · exact absurd rfl hne'
          · exact hxt
        rcases hsubs_cov Y0 hY0 with ⟨S0, hS0, hS0eq⟩
        by_cases haY : a ∈ Y
        · refine ⟨FSet.insert a S0, List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨S0, hS0, rfl⟩)), fun x => ?_⟩
          rw [FSet.mem_insert, hS0eq, FSet.mem_filter]
          by_cases hxa : x = a
          · subst hxa; simp [haY]
          · simp [hxa]
        · refine ⟨S0, List.mem_append.mpr (Or.inl hS0), fun x => ?_⟩
          rw [hS0eq, FSet.mem_filter]
          constructor
          · intro h; exact h.1
          · intro hxY
            have hne : x ≠ a := fun h => haY (h ▸ hxY)
            exact ⟨hxY, by simp [hne]⟩
  rcases allSubs A.elems A.nodup with ⟨subs, hsubs_ok, hsubs_cov⟩
  let subs_ne := subs.filter (fun S => decide (0 < S.card))
  have hne_list : subs_ne ≠ [] := by
    rcases hsubs_cov A (fun _ h => h) with ⟨SA, hSA, hSAeq⟩
    have hcard : SA.card = A.card := FSet.card_eq_card_of_equiv hSAeq
    have hmem : SA ∈ subs_ne := List.mem_filter.mpr ⟨hSA, by simp [hcard, hA]⟩
    intro h; rw [h] at hmem; cases hmem
  have pick_min : ∀ l : List (FSet α), l ≠ [] → (∀ S, S ∈ l → 0 < S.card) →
      ∃ X, X ∈ l ∧ ∀ S, S ∈ l → (sumset X B).card * S.card ≤ (sumset S B).card * X.card := by
    intro l
    induction l with
    | nil => intro h _; exact absurd rfl h
    | cons S0 t ih =>
      intro _ hpos
      cases t with
      | nil =>
        refine ⟨S0, List.mem_cons_self .., fun S hS => ?_⟩
        rcases List.mem_singleton.mp hS with rfl
        exact Nat.le_refl _
      | cons S1 ts =>
        rcases ih (by simp) (fun S hS => hpos S (List.mem_cons_of_mem _ hS)) with ⟨M, hM, hMmin⟩
        have hposM : 0 < M.card := hpos M (List.mem_cons_of_mem _ hM)
        by_cases hcmp : (sumset S0 B).card * M.card ≤ (sumset M B).card * S0.card
        · refine ⟨S0, List.mem_cons_self .., fun S hS => ?_⟩
          rcases List.mem_cons.mp hS with rfl | hSt
          · exact Nat.le_refl _
          · have hMS := hMmin S hSt
            have hmul : (sumset S0 B).card * S.card * M.card ≤ (sumset S B).card * S0.card * M.card := by
              calc (sumset S0 B).card * S.card * M.card
                  = ((sumset S0 B).card * M.card) * S.card := by ac_rfl
                _ ≤ ((sumset M B).card * S0.card) * S.card := Nat.mul_le_mul_right _ hcmp
                _ = ((sumset M B).card * S.card) * S0.card := by ac_rfl
                _ ≤ ((sumset S B).card * M.card) * S0.card := Nat.mul_le_mul_right _ hMS
                _ = (sumset S B).card * S0.card * M.card := by ac_rfl
            exact Nat.le_of_mul_le_mul_right hmul hposM
        · refine ⟨M, List.mem_cons_of_mem _ hM, fun S hS => ?_⟩
          rcases List.mem_cons.mp hS with rfl | hSt
          · omega
          · exact hMmin S hSt
  rcases pick_min subs_ne hne_list (fun S hS => by simpa using (List.mem_filter.mp hS).2) with ⟨X, hX, hXmin⟩
  have hX_in_subs : X ∈ subs := (List.mem_filter.mp hX).1
  have hX_pos : 0 < X.card := by simpa using (List.mem_filter.mp hX).2
  refine ⟨X, (hsubs_ok X hX_in_subs).2, hX_pos, ?_⟩
  intro Y hYA
  by_cases hY0 : Y.card = 0
  · simp [hY0]
  · rcases hsubs_cov Y hYA with ⟨SY, hSY, hSYeq⟩
    have hSY_card : SY.card = Y.card := FSet.card_eq_card_of_equiv hSYeq
    have hSY_sum : (sumset SY B).card = (sumset Y B).card :=
      FSet.card_eq_card_of_equiv fun _ => by
        rw [mem_sumset, mem_sumset]
        constructor
        · rintro ⟨a, b, ha, hb, rfl⟩; exact ⟨a, b, (hSYeq a).mp ha, hb, rfl⟩
        · rintro ⟨a, b, ha, hb, rfl⟩; exact ⟨a, b, (hSYeq a).mpr ha, hb, rfl⟩
    have hSY_ne : SY ∈ subs_ne := List.mem_filter.mpr ⟨hSY, by simp [hSY_card]; omega⟩
    have hle := hXmin SY hSY_ne
    rwa [hSY_card, hSY_sum] at hle

/-- **Unconditional Petridis's Theorem (2012)** over ANY abelian group `AbGroup α`:
    If `X ⊆ A` minimizes `|X + B| / |X|` among nonempty subsets of `A`, then for EVERY finite
    subset `C`:
    `|X + B + C| * |X| ≤ |X + B| * |X + C|`. -/
theorem petridis_subset_theorem (A B : FSet α) (hA : 0 < A.card) :
    ∃ X : FSet α, X ⊆ᶠ A ∧ 0 < X.card ∧
      (sumset X B).card * A.card ≤ (sumset A B).card * X.card ∧
      ∀ C : FSet α, (sumset (sumset X B) C).card * X.card ≤ (sumset X B).card * (sumset X C).card := by
  rcases exists_petridis_minimizer A B hA with ⟨X, hXA, hXpos, hXmin⟩
  refine ⟨X, hXA, hXpos, hXmin A (fun _ h => h), ?_⟩
  intro C
  have hind : ∀ (l : List α) (hnd : l.Nodup),
      (sumset (sumset X B) ⟨l, hnd⟩).card * X.card ≤ (sumset X B).card * (sumset X ⟨l, hnd⟩).card := by
    intro l
    induction l with
    | nil =>
      intro hnd
      have h0 : (sumset (sumset X B) ⟨[], hnd⟩).card = 0 := by
        cases he : (sumset (sumset X B) ⟨[], hnd⟩).elems with
        | nil => unfold FSet.card; rw [he]; rfl
        | cons z _ =>
          exfalso
          have hz : z ∈ sumset (sumset X B) ⟨[], hnd⟩ := by
            change z ∈ (sumset (sumset X B) ⟨[], hnd⟩).elems; rw [he]; exact List.mem_cons_self ..
          rcases mem_sumset.mp hz with ⟨_, c, _, hc, _⟩
          exact List.not_mem_nil hc
      rw [h0]; simp
    | cons c t ih =>
      intro hnd
      have hnd_t : t.Nodup := (List.nodup_cons.mp hnd).2
      let C' : FSet α := ⟨t, hnd_t⟩
      let C1 : FSet α := ⟨c :: t, hnd⟩
      have hIH := ih hnd_t
      let Z : FSet α := FSet.filter (fun x => decide (AbGroup.add x c ∈ sumset X C')) X
      have hZA : Z ⊆ᶠ A := fun x hx => hXA x (FSet.mem_filter.mp hx).1
      have hXC1_eq : (sumset X C1).card = (FSet.union (sumset X C') (translate c X)).card :=
        FSet.card_eq_card_of_equiv fun _ => by
          rw [mem_sumset, FSet.mem_union, mem_sumset, mem_translate]
          constructor
          · rintro ⟨x, c', hx, hc', rfl⟩
            rcases List.mem_cons.mp hc' with rfl | ht'
            · exact Or.inr ⟨x, hx, rfl⟩
            · exact Or.inl ⟨x, c', hx, ht', rfl⟩
          · rintro (⟨x, c', hx, ht', rfl⟩ | ⟨x, hx, rfl⟩)
            · exact ⟨x, c', hx, List.mem_cons_of_mem _ ht', rfl⟩
            · exact ⟨x, c, hx, List.mem_cons_self .., rfl⟩
      have hXC1_inter : (FSet.inter (sumset X C') (translate c X)).card = Z.card := by
        have h1 := card_translate c Z
        have h2 : (FSet.inter (sumset X C') (translate c X)).card = (translate c Z).card :=
          FSet.card_eq_card_of_equiv fun _ => by
            rw [FSet.mem_inter, mem_translate, mem_translate]
            constructor
            · rintro ⟨hy1, ⟨x, hx, rfl⟩⟩
              exact ⟨x, FSet.mem_filter.mpr ⟨hx, by simpa using hy1⟩, rfl⟩
            · rintro ⟨x, hxZ, rfl⟩
              rcases FSet.mem_filter.mp hxZ with ⟨hxX, hxmem⟩
              exact ⟨by simpa using hxmem, ⟨x, hxX, rfl⟩⟩
        omega
      have hXC1_add : (sumset X C1).card + Z.card = (sumset X C').card + X.card := by
        have h := FSet.card_union_add_inter (sumset X C') (translate c X)
        rw [card_translate, hXC1_inter] at h
        rw [hXC1_eq]; exact h
      have hXBC1_eq : (sumset (sumset X B) C1).card =
          (FSet.union (sumset (sumset X B) C') (translate c (sumset X B))).card :=
        FSet.card_eq_card_of_equiv fun _ => by
          rw [mem_sumset, FSet.mem_union, mem_sumset, mem_translate]
          constructor
          · rintro ⟨u, c', hu, hc', rfl⟩
            rcases List.mem_cons.mp hc' with rfl | ht'
            · exact Or.inr ⟨u, hu, rfl⟩
            · exact Or.inl ⟨u, c', hu, ht', rfl⟩
          · rintro (⟨u, c', hu, ht', rfl⟩ | ⟨u, hu, rfl⟩)
            · exact ⟨u, c', hu, List.mem_cons_of_mem _ ht', rfl⟩
            · exact ⟨u, c, hu, List.mem_cons_self .., rfl⟩
      have hZB_in_inter : translate c (sumset Z B) ⊆ᶠ
          FSet.inter (sumset (sumset X B) C') (translate c (sumset X B)) := by
        intro _ hy
        rcases mem_translate.mp hy with ⟨u, hu, rfl⟩
        rcases mem_sumset.mp hu with ⟨z, b, hz, hb, rfl⟩
        rcases FSet.mem_filter.mp hz with ⟨hzX, hzc⟩
        have hzc' : AbGroup.add z c ∈ sumset X C' := by simpa using hzc
        rcases mem_sumset.mp hzc' with ⟨x', c', hx', hc', hxc_eq⟩
        apply FSet.mem_inter.mpr
        refine ⟨?_, mem_translate.mpr ⟨AbGroup.add z b, mem_sumset.mpr ⟨z, b, hzX, hb, rfl⟩, rfl⟩⟩
        have hre : AbGroup.add (AbGroup.add z b) c = AbGroup.add (AbGroup.add x' b) c' := by
          calc AbGroup.add (AbGroup.add z b) c
              = AbGroup.add (AbGroup.add z c) b := by
                  rw [AbGroup.add_assoc, AbGroup.add_comm b c, ← AbGroup.add_assoc]
            _ = AbGroup.add (AbGroup.add x' c') b := by rw [← hxc_eq]
            _ = AbGroup.add (AbGroup.add x' b) c' := by
                  rw [AbGroup.add_assoc, AbGroup.add_comm c' b, ← AbGroup.add_assoc]
        exact mem_sumset.mpr ⟨AbGroup.add x' b, c', mem_sumset.mpr ⟨x', b, hx', hb, rfl⟩, hc', hre.symm⟩
      have hZB_le_inter : (sumset Z B).card ≤
          (FSet.inter (sumset (sumset X B) C') (translate c (sumset X B))).card := by
        rw [← card_translate c (sumset Z B)]
        exact FSet.card_le_card_of_subset hZB_in_inter
      have hXBC1_le : (sumset (sumset X B) C1).card + (sumset Z B).card ≤
          (sumset (sumset X B) C').card + (sumset X B).card := by
        have hu := FSet.card_union_add_inter (sumset (sumset X B) C') (translate c (sumset X B))
        rw [card_translate] at hu
        rw [hXBC1_eq]; omega
      have hminZ : (sumset X B).card * Z.card ≤ (sumset Z B).card * X.card := hXmin Z hZA
      have hmul1 : (sumset (sumset X B) C1).card * X.card + (sumset Z B).card * X.card ≤
          (sumset (sumset X B) C').card * X.card + (sumset X B).card * X.card := by
        rw [← Nat.add_mul, ← Nat.add_mul]
        exact Nat.mul_le_mul_right X.card hXBC1_le
      have hmul2 : (sumset X B).card * (sumset X C1).card + (sumset X B).card * Z.card =
          (sumset X B).card * (sumset X C').card + (sumset X B).card * X.card := by
        rw [← Nat.mul_add, ← Nat.mul_add, hXC1_add]
      change (sumset (sumset X B) C').card * X.card ≤ (sumset X B).card * (sumset X C').card at hIH
      change (sumset (sumset X B) C1).card * X.card ≤ (sumset X B).card * (sumset X C1).card
      omega
  exact hind C.elems C.nodup

/-- **Unconditional Plünnecke–Ruzsa Iterated Sumset Inequality** (Petridis 2012):
    If `|A + B| ≤ K * |A|` with `A` nonempty, then there exists nonempty `X ⊆ A` such that
    for EVERY `m : Nat`, `|X + mB| ≤ K^m * |X|`. -/
theorem plunnecke_ruzsa_iterated_sum (A B : FSet α) (K : Nat)
    (hA : 0 < A.card) (hK : (sumset A B).card ≤ K * A.card) :
    ∃ X : FSet α, X ⊆ᶠ A ∧ 0 < X.card ∧
      ∀ m : Nat, (sumset X (iterSum B m)).card ≤ K ^ m * X.card := by
  rcases petridis_subset_theorem A B hA with ⟨X, hXA, hXpos, hXratio, hPet⟩
  have hXB_le : (sumset X B).card ≤ K * X.card := by
    have h1 : (sumset X B).card * A.card ≤ K * A.card * X.card :=
      Nat.le_trans hXratio (Nat.mul_le_mul_right X.card hK)
    have h2 : (sumset X B).card * A.card ≤ (K * X.card) * A.card := by
      have : K * A.card * X.card = (K * X.card) * A.card := by ac_rfl
      rwa [this] at h1
    exact Nat.le_of_mul_le_mul_right h2 hA
  refine ⟨X, hXA, hXpos, ?_⟩
  intro m
  induction m with
  | zero => simp [iterSum, card_sumset_zero]
  | succ m ih =>
    have hp := hPet (iterSum B m)
    have hre : (sumset X (iterSum B (m + 1))).card = (sumset (sumset X B) (iterSum B m)).card := by
      apply FSet.card_eq_card_of_equiv
      intro _
      rw [mem_sumset, mem_sumset]
      constructor
      · rintro ⟨x, u, hx, hu, rfl⟩
        rcases mem_sumset.mp hu with ⟨y, b, hy, hb, rfl⟩
        refine ⟨AbGroup.add x b, y, mem_sumset.mpr ⟨x, b, hx, hb, rfl⟩, hy, ?_⟩
        rw [AbGroup.add_assoc, AbGroup.add_comm b y, ← AbGroup.add_assoc]
      · rintro ⟨u, y, hu, hy, rfl⟩
        rcases mem_sumset.mp hu with ⟨x, b, hx, hb, rfl⟩
        refine ⟨x, AbGroup.add y b, hx, mem_sumset.mpr ⟨y, b, hy, hb, rfl⟩, ?_⟩
        rw [AbGroup.add_assoc, AbGroup.add_comm y b, ← AbGroup.add_assoc]
    rw [hre]
    have hmul : (sumset (sumset X B) (iterSum B m)).card * X.card ≤
        (K * X.card) * (K ^ m * X.card) :=
      Nat.le_trans hp (Nat.mul_le_mul hXB_le ih)
    have hrhs : (K * X.card) * (K ^ m * X.card) = (K ^ (m + 1) * X.card) * X.card := by
      rw [Nat.pow_succ]; ac_rfl
    rw [hrhs] at hmul
    exact Nat.le_of_mul_le_mul_right hmul hXpos

/-- **Unconditional Plünnecke–Ruzsa Mixed Sum/Difference Inequality**:
    `|A + B| ≤ K * |A|` with `A` nonempty implies `|mB - nB| ≤ K^(m + n) * |A|` for all `m, n`. -/
theorem plunnecke_ruzsa_mixed (A B : FSet α) (K m n : Nat)
    (hA : 0 < A.card) (hK : (sumset A B).card ≤ K * A.card) :
    (diffset (iterSum B m) (iterSum B n)).card ≤ K ^ (m + n) * A.card := by
  rcases plunnecke_ruzsa_iterated_sum A B K hA hK with ⟨X, hXA, hXpos, hXm⟩
  have htri := ruzsa_diff_le_sum_mul_sum (iterSum B m) X (iterSum B n)
  rw [card_sumset_comm (iterSum B m) X] at htri
  have hprod : (diffset (iterSum B m) (iterSum B n)).card * X.card ≤
      (K ^ m * X.card) * (K ^ n * X.card) :=
    Nat.le_trans htri (Nat.mul_le_mul (hXm m) (hXm n))
  have hrew : (K ^ m * X.card) * (K ^ n * X.card) = (K ^ (m + n) * X.card) * X.card := by
    rw [Nat.pow_add]; ac_rfl
  rw [hrew] at hprod
  have hleX : (diffset (iterSum B m) (iterSum B n)).card ≤ K ^ (m + n) * X.card :=
    Nat.le_of_mul_le_mul_right hprod hXpos
  exact Nat.le_trans hleX (Nat.mul_le_mul_left _ (FSet.card_le_card_of_subset hXA))

/-! ### 7. THEOREM 4 — UNCONDITIONAL BALOG–SZEMERÉDI–GOWERS (BSG) THEOREM -/

def repCount (A B : FSet α) (s : α) : Nat :=
  (FSet.filter (fun p => decide (AbGroup.add p.1 p.2 = s)) (FSet.prod A B)).card

def addEnergy (A B : FSet α) : Nat :=
  (sumset A B).sum (fun s => repCount A B s ^ 2)

theorem sum_repCount_eq_card_prod (A B : FSet α) :
    (sumset A B).sum (fun s => repCount A B s) = A.card * B.card := by
  have h1 : (sumset A B).sum (fun s => repCount A B s) =
      (sumset A B).sum (fun s => (FSet.prod A B).sum (fun p => if decide (AbGroup.add p.1 p.2 = s) then 1 else 0)) :=
    FSet.sum_congr (fun s _ => (FSet.sum_indicator_eq_card_filter (FSet.prod A B) _).symm)
  rw [h1, FSet.sum_comm]
  have h2 : ∀ p, p ∈ FSet.prod A B →
      (sumset A B).sum (fun s => if decide (AbGroup.add p.1 p.2 = s) then 1 else 0) = 1 := by
    intro ⟨a, b⟩ hp
    rcases FSet.mem_prod.mp hp with ⟨ha, hb⟩
    have hmem : AbGroup.add a b ∈ sumset A B := mem_sumset.mpr ⟨a, b, ha, hb, rfl⟩
    rw [FSet.sum_indicator_eq_card_filter]
    have heq : (FSet.filter (fun s => decide (AbGroup.add a b = s)) (sumset A B)).card =
        (FSet.singleton (AbGroup.add a b)).card :=
      FSet.card_eq_card_of_equiv fun s => by
        rw [FSet.mem_filter, FSet.mem_singleton]
        constructor
        · rintro ⟨_, h⟩; exact (by simpa using h : AbGroup.add a b = s).symm
        · rintro rfl; exact ⟨hmem, by simp⟩
    rw [heq, FSet.card_singleton]
  rw [FSet.sum_congr h2, FSet.sum_const, Nat.mul_one, FSet.card_prod]

theorem repCount_le_card_left (A B : FSet α) (s : α) : repCount A B s ≤ A.card := by
  unfold repCount
  apply FSet.card_le_of_inj Prod.fst
  · intro p hp
    exact (FSet.mem_prod.mp (FSet.mem_filter.mp hp).1).1
  · intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hp₁ hp₂ haeq
    simp only at haeq
    subst haeq
    have h1 : AbGroup.add a₁ b₁ = s := by simpa using (FSet.mem_filter.mp hp₁).2
    have h2 : AbGroup.add a₁ b₂ = s := by simpa using (FSet.mem_filter.mp hp₂).2
    have hb : b₁ = b₂ := AbGroup.add_left_cancel (h1.trans h2.symm)
    subst hb; rfl

/-- **BSG Step 1 (`bsg_energy_to_dense_graph`)**:
    High additive energy `K * E(A, A) ≥ |A|^3` yields a popular-sum set `S ⊆ A + A`
    with `|S| ≤ 2 * K * |A|` and bipartite edge density `2 * K * |G| ≥ |A|^2`. -/
theorem bsg_energy_to_dense_graph (A : FSet α) (K : Nat)
    (hA : 0 < A.card) (henergy : A.card ^ 3 ≤ K * addEnergy A A) :
    ∃ S : FSet α, S ⊆ᶠ sumset A A ∧
      S.card ≤ 2 * K * A.card ∧
      A.card ^ 2 ≤ 2 * K * (FSet.filter (fun p => decide (AbGroup.add p.1 p.2 ∈ S)) (FSet.prod A A)).card := by
  let pPop : α → Bool := fun s => decide (A.card ≤ 2 * K * repCount A A s)
  let S : FSet α := FSet.filter pPop (sumset A A)
  refine ⟨S, fun _ hx => (FSet.mem_filter.mp hx).1, ?_, ?_⟩
  · have h1 : S.card * A.card ≤ S.sum (fun s => 2 * K * repCount A A s) := by
      rw [← FSet.sum_const S A.card]
      exact FSet.sum_le_sum (fun s hs => by simpa [pPop] using (FSet.mem_filter.mp hs).2)
    have h2 : S.sum (fun s => 2 * K * repCount A A s) = 2 * K * S.sum (fun s => repCount A A s) :=
      FSet.sum_mul_left S (2 * K) (fun s => repCount A A s)
    have h3 : S.sum (fun s => repCount A A s) ≤ (sumset A A).sum (fun s => repCount A A s) :=
      FSet.sum_filter_le pPop (sumset A A) (fun s => repCount A A s)
    rw [sum_repCount_eq_card_prod] at h3
    have h4 : S.card * A.card ≤ (2 * K * A.card) * A.card := by
      have hm := Nat.mul_le_mul_left (2 * K) h3
      rw [← h2] at hm
      have hassoc : 2 * K * (A.card * A.card) = (2 * K * A.card) * A.card := by ac_rfl
      rw [hassoc] at hm
      exact Nat.le_trans h1 hm
    exact Nat.le_of_mul_le_mul_right h4 hA
  · let G := FSet.filter (fun p => decide (AbGroup.add p.1 p.2 ∈ S)) (FSet.prod A A)
    have hG_eq : G.card = S.sum (fun s => repCount A A s) := by
      have hsum : S.sum (fun s => repCount A A s) =
          (FSet.prod A A).sum (fun p => S.sum (fun s => if decide (AbGroup.add p.1 p.2 = s) then 1 else 0)) := by
        unfold repCount
        rw [FSet.sum_congr (fun s _ => (FSet.sum_indicator_eq_card_filter (FSet.prod A A) _).symm),
            FSet.sum_comm]
      rw [hsum]
      have hpt : ∀ p, p ∈ FSet.prod A A →
          S.sum (fun s => if decide (AbGroup.add p.1 p.2 = s) then 1 else 0) =
          (if decide (AbGroup.add p.1 p.2 ∈ S) then 1 else 0) := by
        intro ⟨a, b⟩ _
        rw [FSet.sum_indicator_eq_card_filter]
        by_cases hmem : AbGroup.add a b ∈ S
        · simp only [decide_eq_true hmem, ↓reduceIte]
          have heq : (FSet.filter (fun s => decide (AbGroup.add a b = s)) S).card =
              (FSet.singleton (AbGroup.add a b)).card :=
            FSet.card_eq_card_of_equiv fun s => by
              rw [FSet.mem_filter, FSet.mem_singleton]
              constructor
              · rintro ⟨_, h⟩; exact (by simpa using h : AbGroup.add a b = s).symm
              · rintro rfl; exact ⟨hmem, by simp⟩
          rw [heq, FSet.card_singleton]
        · simp only [decide_eq_false hmem, Bool.false_eq_true, ↓reduceIte]
          cases he : (FSet.filter (fun s => decide (AbGroup.add a b = s)) S).elems with
          | nil => unfold FSet.card; rw [he]; rfl
          | cons s _ =>
            exfalso
            have hs : s ∈ FSet.filter (fun s => decide (AbGroup.add a b = s)) S := by
              change s ∈ (FSet.filter _ S).elems; rw [he]; exact List.mem_cons_self ..
            rcases FSet.mem_filter.mp hs with ⟨hsS, heq⟩
            exact hmem ((by simpa using heq : AbGroup.add a b = s) ▸ hsS)
      rw [FSet.sum_congr hpt, FSet.sum_indicator_eq_card_filter]
    have hsplit := FSet.sum_filter_add_not pPop (sumset A A) (fun s => repCount A A s ^ 2)
    have hEpop : S.sum (fun s => repCount A A s ^ 2) ≤ A.card * G.card := by
      rw [hG_eq, ← FSet.sum_mul_left]
      apply FSet.sum_le_sum
      intro s _
      have hr := repCount_le_card_left A A s
      rw [Nat.pow_succ, Nat.pow_one]
      exact Nat.mul_le_mul_right _ hr
    let Unpop := FSet.filter (fun s => !pPop s) (sumset A A)
    have hEunpop : 2 * K * Unpop.sum (fun s => repCount A A s ^ 2) ≤ A.card ^ 3 := by
      rw [← FSet.sum_mul_left]
      have hstep : Unpop.sum (fun s => 2 * K * repCount A A s ^ 2) ≤
          Unpop.sum (fun s => A.card * repCount A A s) := by
        apply FSet.sum_le_sum
        intro s hs
        have hnot : ¬(A.card ≤ 2 * K * repCount A A s) := by
          have hb := (FSet.mem_filter.mp hs).2; simpa [pPop] using hb
        have hlt : 2 * K * repCount A A s ≤ A.card := by omega
        rw [Nat.pow_succ, Nat.pow_one, ← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ hlt
      have hstep2 : Unpop.sum (fun s => A.card * repCount A A s) ≤ A.card ^ 3 := by
        rw [FSet.sum_mul_left]
        have hle := FSet.sum_filter_le (fun s => !pPop s) (sumset A A) (fun s => repCount A A s)
        rw [sum_repCount_eq_card_prod] at hle
        have h3 : A.card * (A.card * A.card) = A.card ^ 3 := by simp [Nat.pow_succ, Nat.mul_assoc]
        rw [← h3]; exact Nat.mul_le_mul_left _ hle
      exact Nat.le_trans hstep hstep2
    have hcomb : 2 * A.card ^ 3 ≤ 2 * K * (A.card * G.card) + A.card ^ 3 := by
      have h1 : 2 * A.card ^ 3 ≤ 2 * K * addEnergy A A := by
        have hm := Nat.mul_le_mul_left 2 henergy; rwa [← Nat.mul_assoc] at hm
      have h2 : 2 * K * addEnergy A A =
          2 * K * S.sum (fun s => repCount A A s ^ 2) +
          2 * K * Unpop.sum (fun s => repCount A A s ^ 2) := by
        unfold addEnergy; rw [← hsplit, Nat.mul_add]
      have h3 : 2 * K * S.sum (fun s => repCount A A s ^ 2) ≤ 2 * K * (A.card * G.card) :=
        Nat.mul_le_mul_left _ hEpop
      omega
    have hsub : A.card ^ 3 ≤ (2 * K * G.card) * A.card := by
      have hr : 2 * K * (A.card * G.card) = (2 * K * G.card) * A.card := by ac_rfl
      omega
    have hpow : A.card ^ 3 = A.card ^ 2 * A.card := by simp [Nat.pow_succ]
    rw [hpow] at hsub
    exact Nat.le_of_mul_le_mul_right hsub hA

/-- **BSG Step 2 (`bsg_dense_graph_small_diff`)**:
    Given `A`, `S`, `M ≥ 1` with bipartite edge density `|G| ≥ |A|^2 / M`, there exists
    `A' ⊆ A` with `|A| ≤ 4 * M * |A'|` and `|A' - A'| * |A|^3 ≤ 1024 * M^5 * |S|^4`. -/
theorem bsg_dense_graph_small_diff (A S : FSet α) (M : Nat)
    (hA : 0 < A.card) (hM : 0 < M)
    (hdense : A.card ^ 2 ≤ M * (FSet.filter (fun p => decide (AbGroup.add p.1 p.2 ∈ S)) (FSet.prod A A)).card) :
    ∃ A' : FSet α, A' ⊆ᶠ A ∧
      A.card ≤ 4 * M * A'.card ∧
      (diffset A' A').card * A.card ^ 3 ≤ 1024 * M ^ 5 * S.card ^ 4 := by
  let adj : α → α → Bool := fun a b => decide (AbGroup.add a b ∈ S)
  let N_R : α → FSet α := fun b => FSet.filter (fun a => adj a b) A
  let G := FSet.filter (fun p : α × α => adj p.1 p.2) (FSet.prod A A)
  let codeg : α → α → Nat := fun x y => (FSet.filter (fun b => adj x b && adj y b) A).card
  let isBad : α → α → Bool := fun x y => decide (16 * M ^ 2 * codeg x y < A.card)
  let badPairs : α → Nat := fun b =>
    (N_R b).sum (fun x => (N_R b).sum (fun y => if isBad x y then 1 else 0))
  have hbad_sum : 16 * M ^ 2 * A.sum badPairs ≤ A.card ^ 3 := by
    have hswap : A.sum badPairs =
        A.sum (fun x => A.sum (fun y => if isBad x y then codeg x y else 0)) := by
      have h1 : ∀ b, badPairs b =
          A.sum (fun x => A.sum (fun y => if (adj x b && adj y b && isBad x y) then 1 else 0)) := by
        intro b
        have hinner : ∀ x, (N_R b).sum (fun y => if isBad x y then 1 else 0) =
            A.sum (fun y => if (adj y b && isBad x y) then 1 else 0) := by
          intro x
          have hsp := FSet.sum_filter_add_not (fun y => adj y b) A
            (fun y => if (adj y b && isBad x y) then 1 else 0)
          have hzero : (FSet.filter (fun y => !adj y b) A).sum
              (fun y => if (adj y b && isBad x y) then 1 else 0) = 0 := by
            have hz : ∀ y, y ∈ FSet.filter (fun y => !adj y b) A →
                (if (adj y b && isBad x y) then 1 else 0) = 0 := by
              intro y hy
              have hf : adj y b = false := by simpa using (FSet.mem_filter.mp hy).2
              simp [hf]
            rw [FSet.sum_congr hz, FSet.sum_const, Nat.mul_zero]
          have hpos : (N_R b).sum (fun y => if (adj y b && isBad x y) then 1 else 0) =
              (N_R b).sum (fun y => if isBad x y then 1 else 0) := by
            apply FSet.sum_congr
            intro y hy
            have ht : adj y b = true := (FSet.mem_filter.mp hy).2
            simp [ht]
          change (N_R b).sum (fun y => if (adj y b && isBad x y) then 1 else 0) + _ = _ at hsp
          omega
        change (N_R b).sum (fun x => (N_R b).sum (fun y => if isBad x y then 1 else 0)) = _
        rw [FSet.sum_congr (fun x _ => hinner x)]
        have hsp2 := FSet.sum_filter_add_not (fun x => adj x b) A
          (fun x => A.sum (fun y => if (adj x b && adj y b && isBad x y) then 1 else 0))
        have hzero2 : (FSet.filter (fun x => !adj x b) A).sum
            (fun x => A.sum (fun y => if (adj x b && adj y b && isBad x y) then 1 else 0)) = 0 := by
          have hz : ∀ x, x ∈ FSet.filter (fun x => !adj x b) A →
              A.sum (fun y => if (adj x b && adj y b && isBad x y) then 1 else 0) = 0 := by
            intro x hx
            have hf : adj x b = false := by simpa using (FSet.mem_filter.mp hx).2
            rw [FSet.sum_congr (g := fun _ => 0) (fun y _ => by simp [hf]), FSet.sum_const, Nat.mul_zero]
          rw [FSet.sum_congr hz, FSet.sum_const, Nat.mul_zero]
        have hpos2 : (N_R b).sum (fun x => A.sum (fun y => if (adj x b && adj y b && isBad x y) then 1 else 0)) =
            (N_R b).sum (fun x => A.sum (fun y => if (adj y b && isBad x y) then 1 else 0)) := by
          apply FSet.sum_congr
          intro x hx
          have ht : adj x b = true := (FSet.mem_filter.mp hx).2
          apply FSet.sum_congr; intro y _; simp [ht]
        change (N_R b).sum _ + _ = _ at hsp2
        omega
      rw [FSet.sum_congr (fun b _ => h1 b), FSet.sum_comm]
      apply FSet.sum_congr; intro x _
      rw [FSet.sum_comm]
      apply FSet.sum_congr; intro y _
      by_cases hb : isBad x y = true
      · simp only [hb, Bool.and_true, ↓reduceIte]
        exact FSet.sum_indicator_eq_card_filter A (fun b => adj x b && adj y b)
      · have hbf : isBad x y = false := by cases h : isBad x y <;> simp_all
        simp [hbf, FSet.sum_const]
    rw [hswap, ← FSet.sum_mul_left]
    have hle1 : A.sum (fun x => 16 * M ^ 2 * A.sum (fun y => if isBad x y then codeg x y else 0)) ≤
        A.sum (fun _ => A.card * A.card) := by
      apply FSet.sum_le_sum; intro x _
      rw [← FSet.sum_mul_left, ← FSet.sum_const A A.card]
      apply FSet.sum_le_sum; intro y _
      by_cases hb : isBad x y = true
      · simp only [hb, ↓reduceIte]
        have hlt : 16 * M ^ 2 * codeg x y < A.card := by simpa [isBad] using hb
        omega
      · simp [hb]
    rw [FSet.sum_const] at hle1
    have hpow3 : A.card * (A.card * A.card) = A.card ^ 3 := by simp [Nat.pow_succ, Nat.mul_assoc]
    rwa [hpow3] at hle1
  have hdeg_sum : A.sum (fun b => (N_R b).card) = G.card := by
    have h1 := FSet.sum_eq_card_prod_filter A A (fun b a => adj a b)
    have h2 : (FSet.filter (fun p : α × α => adj p.2 p.1) (FSet.prod A A)).card = G.card := by
      have hinj1 : (FSet.filter (fun p : α × α => adj p.2 p.1) (FSet.prod A A)).card ≤ G.card :=
        FSet.card_le_of_inj (fun p => (p.2, p.1))
          (fun p hp => by
            rcases FSet.mem_filter.mp hp with ⟨hpr, hadj⟩
            rcases FSet.mem_prod.mp hpr with ⟨h1, h2⟩
            exact FSet.mem_filter.mpr ⟨FSet.mem_prod.mpr ⟨h2, h1⟩, hadj⟩)
          (fun ⟨a1, b1⟩ ⟨a2, b2⟩ _ _ h => by
            have := Prod.mk.inj h; simp only at this; rw [this.1, this.2])
      have hinj2 : G.card ≤ (FSet.filter (fun p : α × α => adj p.2 p.1) (FSet.prod A A)).card :=
        FSet.card_le_of_inj (fun p => (p.2, p.1))
          (fun p hp => by
            rcases FSet.mem_filter.mp hp with ⟨hpr, hadj⟩
            rcases FSet.mem_prod.mp hpr with ⟨h1, h2⟩
            exact FSet.mem_filter.mpr ⟨FSet.mem_prod.mpr ⟨h2, h1⟩, hadj⟩)
          (fun ⟨a1, b1⟩ ⟨a2, b2⟩ _ _ h => by
            have := Prod.mk.inj h; simp only at this; rw [this.1, this.2])
      exact Nat.le_antisymm hinj1 hinj2
    exact h1.trans h2
  have hdeg_sq : A.card ^ 3 ≤ M ^ 2 * A.sum (fun b => (N_R b).card ^ 2) := by
    have hcs := FSet.nat_cauchy_schwarz A (fun b => (N_R b).card)
    rw [hdeg_sum] at hcs
    have h4 : A.card ^ 4 ≤ M ^ 2 * G.card ^ 2 := by
      have hm := Nat.mul_le_mul hdense hdense
      have hl : A.card ^ 2 * A.card ^ 2 = A.card ^ 4 := by simp [Nat.pow_succ, Nat.mul_assoc]
      have hr : (M * G.card) * (M * G.card) = M ^ 2 * G.card ^ 2 := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
      rwa [hl, hr] at hm
    have h5 : A.card ^ 4 ≤ (M ^ 2 * A.sum (fun b => (N_R b).card ^ 2)) * A.card := by
      have hm := Nat.mul_le_mul_left (M ^ 2) hcs
      have hr : M ^ 2 * (A.card * A.sum (fun b => (N_R b).card ^ 2)) =
          (M ^ 2 * A.sum (fun b => (N_R b).card ^ 2)) * A.card := by ac_rfl
      rw [hr] at hm
      exact Nat.le_trans h4 hm
    have hpow4 : A.card ^ 4 = A.card ^ 3 * A.card := by simp [Nat.pow_succ]
    rw [hpow4] at h5
    exact Nat.le_of_mul_le_mul_right h5 hA
  have havg : A.card * A.card ^ 2 + 16 * M ^ 2 * A.sum badPairs ≤
      A.sum (fun b => 2 * M ^ 2 * (N_R b).card ^ 2) := by
    rw [FSet.sum_mul_left]
    have h2 : 2 * A.card ^ 3 ≤ 2 * M ^ 2 * A.sum (fun b => (N_R b).card ^ 2) := by
      have := Nat.mul_le_mul_left 2 hdeg_sq; rwa [← Nat.mul_assoc] at this
    have h3 : A.card * A.card ^ 2 = A.card ^ 3 := by simp [Nat.pow_succ, Nat.mul_comm]
    omega
  have hex_b0 : ∃ b₀, b₀ ∈ A ∧
      A.card ^ 2 + 16 * M ^ 2 * badPairs b₀ ≤ 2 * M ^ 2 * (N_R b₀).card ^ 2 := by
    apply Classical.byContradiction
    intro hno
    have hlt_all : ∀ b, b ∈ A → 2 * M ^ 2 * (N_R b).card ^ 2 < A.card ^ 2 + 16 * M ^ 2 * badPairs b := by
      intro b hb; apply Classical.byContradiction; intro hge; exact hno ⟨b, hb, by omega⟩
    have hsum_lt : A.sum (fun b => 2 * M ^ 2 * (N_R b).card ^ 2) <
        A.sum (fun b => A.card ^ 2 + 16 * M ^ 2 * badPairs b) := by
      have aux : ∀ l : List α, l ≠ [] → (∀ b, b ∈ l →
          2 * M ^ 2 * (N_R b).card ^ 2 < A.card ^ 2 + 16 * M ^ 2 * badPairs b) →
          (l.map (fun b => 2 * M ^ 2 * (N_R b).card ^ 2)).sum <
          (l.map (fun b => A.card ^ 2 + 16 * M ^ 2 * badPairs b)).sum := by
        intro l
        induction l with
        | nil => intro h _; exact absurd rfl h
        | cons x xs ih =>
          intro _ hall
          have hx := hall x (List.mem_cons_self ..)
          cases xs with
          | nil => simp; exact hx
          | cons y ys =>
            have hxs := ih (by simp) (fun b hb => hall b (List.mem_cons_of_mem _ hb))
            simp only [List.map_cons, List.sum_cons] at hxs ⊢; omega
      have hne_A : A.elems ≠ [] := by
        intro h; unfold FSet.card at hA; rw [h] at hA; simp at hA
      exact aux A.elems hne_A hlt_all
    rw [FSet.sum_mul_left, FSet.sum_add, FSet.sum_const, FSet.sum_mul_left] at hsum_lt
    rw [FSet.sum_mul_left] at havg
    omega
  rcases hex_b0 with ⟨b₀, _, hb0⟩
  let U := N_R b₀
  change A.card ^ 2 + 16 * M ^ 2 * badPairs b₀ ≤ 2 * M ^ 2 * U.card ^ 2 at hb0
  have hU_lb : A.card ≤ 2 * M * U.card := by
    have hsq : A.card ^ 2 ≤ (2 * M * U.card) ^ 2 := by
      have h1 : A.card ^ 2 ≤ 2 * M ^ 2 * U.card ^ 2 := by omega
      have h2 : (2 * M * U.card) ^ 2 = 2 * (2 * M ^ 2 * U.card ^ 2) := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
      omega
    apply Classical.byContradiction
    intro hgt
    have hlt : 2 * M * U.card < A.card := by omega
    have hlt2 : (2 * M * U.card) ^ 2 < A.card ^ 2 := by
      rw [Nat.pow_succ, Nat.pow_one, Nat.pow_succ, Nat.pow_one]
      exact Nat.mul_lt_mul_of_lt_of_le hlt (by omega) (by omega)
    omega
  have hU_bad : 8 * badPairs b₀ ≤ U.card ^ 2 := by
    have h1 : 16 * M ^ 2 * badPairs b₀ ≤ 2 * M ^ 2 * U.card ^ 2 := by omega
    have h2 : (8 * badPairs b₀) * (2 * M ^ 2) ≤ (U.card ^ 2) * (2 * M ^ 2) := by
      have hl : (8 * badPairs b₀) * (2 * M ^ 2) = 16 * M ^ 2 * badPairs b₀ := by
        calc (8 * badPairs b₀) * (2 * M ^ 2) = (8 * 2) * M ^ 2 * badPairs b₀ := by ac_rfl
          _ = 16 * M ^ 2 * badPairs b₀ := rfl
      have hr : (U.card ^ 2) * (2 * M ^ 2) = 2 * M ^ 2 * U.card ^ 2 := by ac_rfl
      rw [hl, hr]; exact h1
    have hpos2M2 : 0 < 2 * M ^ 2 := by
      have : 0 < M * M := Nat.mul_pos hM hM
      rw [Nat.pow_succ, Nat.pow_one]; omega
    exact Nat.le_of_mul_le_mul_right h2 hpos2M2
  let badDeg : α → Nat := fun x => U.sum (fun y => if isBad x y then 1 else 0)
  let A' := FSet.filter (fun x => decide (4 * badDeg x ≤ U.card)) U
  have hA'_sub : A' ⊆ᶠ A := fun x hx => (FSet.mem_filter.mp (FSet.mem_filter.mp hx).1).1
  have hUpos : 0 < U.card := by
    apply Classical.byContradiction
    intro h0
    have hz : U.card = 0 := by omega
    rw [hz, Nat.mul_zero] at hU_lb; omega
  have hA'_card : U.card ≤ 2 * A'.card := by
    let BadV := FSet.filter (fun x => !decide (4 * badDeg x ≤ U.card)) U
    have hpart := FSet.card_filter_add_not (fun x => decide (4 * badDeg x ≤ U.card)) U
    have hBadV : BadV.card * U.card ≤ 4 * badPairs b₀ := by
      have h1 : BadV.card * U.card ≤ BadV.sum (fun x => 4 * badDeg x) := by
        rw [← FSet.sum_const BadV U.card]
        apply FSet.sum_le_sum; intro x hx
        have hgt : ¬(4 * badDeg x ≤ U.card) := by simpa using (FSet.mem_filter.mp hx).2
        omega
      rw [FSet.sum_mul_left] at h1
      have h2 : BadV.sum badDeg ≤ U.sum badDeg := FSet.sum_filter_le _ U badDeg
      exact Nat.le_trans h1 (Nat.mul_le_mul_left 4 h2)
    have hBadV2 : (2 * BadV.card) * U.card ≤ U.card * U.card := by
      have hm := Nat.mul_le_mul_left 2 hBadV
      have hpow : U.card ^ 2 = U.card * U.card := by simp [Nat.pow_succ]
      rw [← Nat.mul_assoc] at hm; omega
    have hBadV_le : 2 * BadV.card ≤ U.card := Nat.le_of_mul_le_mul_right hBadV2 hUpos
    change A'.card + BadV.card = U.card at hpart
    omega
  have hA'_lb : A.card ≤ 4 * M * A'.card := by
    have h1 := Nat.mul_le_mul_left (2 * M) hA'_card
    have h2 : 2 * M * (2 * A'.card) = 4 * M * A'.card := by
      calc 2 * M * (2 * A'.card) = (2 * 2) * M * A'.card := by ac_rfl
        _ = 4 * M * A'.card := rfl
    omega
  have hcodeg_symm : ∀ x y, codeg x y = codeg y x := fun x y =>
    FSet.card_eq_card_of_equiv fun b => by rw [FSet.mem_filter, FSet.mem_filter, Bool.and_comm]
  have hisBad_symm : ∀ x y, isBad x y = isBad y x := fun x y => by simp only [isBad, hcodeg_symm x y]
  have hpaths_all : ∀ x y, x ∈ A' → y ∈ A' →
      A.card ^ 3 ≤ 1024 * M ^ 5 *
        (FSet.filter (fun t : (α × α) × α =>
          decide (AbGroup.add x t.1.1 ∈ S ∧ AbGroup.add t.1.2 t.1.1 ∈ S ∧
                  AbGroup.add t.1.2 t.2 ∈ S ∧ AbGroup.add y t.2 ∈ S))
          (FSet.prod (FSet.prod A A) A)).card := by
    intro x y hxA' hyA'
    have hbdx : 4 * badDeg x ≤ U.card := by simpa using (FSet.mem_filter.mp hxA').2
    have hbdy : 4 * badDeg y ≤ U.card := by simpa using (FSet.mem_filter.mp hyA').2
    let Good := FSet.filter (fun a₁ => !isBad x a₁ && !isBad y a₁) U
    have hGood_card : U.card ≤ 2 * Good.card := by
      have hbadU : U.sum (fun a₁ => (if isBad x a₁ then 1 else 0) + (if isBad y a₁ then 1 else 0)) +
          Good.card ≥ U.card := by
        have hpt : ∀ a₁, a₁ ∈ U →
            1 ≤ (if isBad x a₁ then 1 else 0) + (if isBad y a₁ then 1 else 0) +
                (if (!isBad x a₁ && !isBad y a₁) then 1 else 0) := by
          intro a₁ _; cases isBad x a₁ <;> cases isBad y a₁ <;> simp
        have hs := FSet.sum_le_sum hpt
        rw [FSet.sum_const, Nat.mul_one, FSet.sum_add, FSet.sum_indicator_eq_card_filter] at hs
        exact hs
      rw [FSet.sum_add] at hbadU
      change badDeg x + badDeg y + Good.card ≥ U.card at hbadU
      omega
    let PathSet := FSet.filter (fun t : (α × α) × α =>
      decide (AbGroup.add x t.1.1 ∈ S ∧ AbGroup.add t.1.2 t.1.1 ∈ S ∧
              AbGroup.add t.1.2 t.2 ∈ S ∧ AbGroup.add y t.2 ∈ S))
      (FSet.prod (FSet.prod A A) A)
    have hPath_ge : Good.sum (fun a₁ => codeg x a₁ * codeg a₁ y) ≤ PathSet.card := by
      have hfib : ∀ a₁, a₁ ∈ Good →
          codeg x a₁ * codeg a₁ y ≤
          (FSet.filter (fun t : (α × α) × α => decide (t.1.2 = a₁)) PathSet).card := by
        intro a₁ ha₁
        let L1 := FSet.filter (fun b₁ => adj x b₁ && adj a₁ b₁) A
        let L2 := FSet.filter (fun b₂ => adj a₁ b₂ && adj y b₂) A
        have ha₁A : a₁ ∈ A := (FSet.mem_filter.mp (FSet.mem_filter.mp ha₁).1).1
        rw [← FSet.card_prod L1 L2]
        apply FSet.card_le_of_inj (fun p : α × α => ((p.1, a₁), p.2))
        · intro ⟨b₁, b₂⟩ hp
          rcases FSet.mem_prod.mp hp with ⟨hb₁, hb₂⟩
          rcases FSet.mem_filter.mp hb₁ with ⟨hb₁A, h1⟩
          rcases FSet.mem_filter.mp hb₂ with ⟨hb₂A, h2⟩
          simp only [Bool.and_eq_true] at h1 h2
          have h1a : AbGroup.add x b₁ ∈ S := by simpa [adj] using h1.1
          have h1b : AbGroup.add a₁ b₁ ∈ S := by simpa [adj] using h1.2
          have h2a : AbGroup.add a₁ b₂ ∈ S := by simpa [adj] using h2.1
          have h2b : AbGroup.add y b₂ ∈ S := by simpa [adj] using h2.2
          apply FSet.mem_filter.mpr
          refine ⟨FSet.mem_filter.mpr ⟨FSet.mem_prod.mpr ⟨FSet.mem_prod.mpr ⟨hb₁A, ha₁A⟩, hb₂A⟩,
                  by simp [h1a, h1b, h2a, h2b]⟩, by simp⟩
        · intro ⟨b₁, b₂⟩ ⟨c₁, c₂⟩ _ _ heq
          have hfst := (Prod.mk.inj heq).1
          have hsnd := (Prod.mk.inj heq).2
          have hb := (Prod.mk.inj hfst).1
          simp only at hb hsnd
          rw [hb, hsnd]
      have hsum_le := FSet.sum_le_sum hfib
      have hsum_part : Good.sum (fun a₁ => (FSet.filter (fun t : (α × α) × α => decide (t.1.2 = a₁)) PathSet).card) ≤
          PathSet.card := by
        rw [FSet.sum_congr (fun a₁ _ => (FSet.sum_indicator_eq_card_filter PathSet _).symm), FSet.sum_comm]
        have h1 : PathSet.sum (fun t => Good.sum (fun a₁ => if decide (t.1.2 = a₁) then 1 else 0)) ≤
            PathSet.sum (fun _ => 1) := by
          apply FSet.sum_le_sum; intro t _
          rw [FSet.sum_indicator_eq_card_filter]
          have hsub : FSet.filter (fun a₁ => decide (t.1.2 = a₁)) Good ⊆ᶠ FSet.singleton t.1.2 := by
            intro a₁ ha₁
            have heq : t.1.2 = a₁ := by simpa using (FSet.mem_filter.mp ha₁).2
            exact FSet.mem_singleton.mpr heq.symm
          have hle := FSet.card_le_card_of_subset hsub
          rwa [FSet.card_singleton] at hle
        rw [FSet.sum_const, Nat.mul_one] at h1
        exact h1
      exact Nat.le_trans hsum_le hsum_part
    have hgood_lb : Good.card * A.card ^ 2 ≤ 256 * M ^ 4 * Good.sum (fun a₁ => codeg x a₁ * codeg a₁ y) := by
      rw [← FSet.sum_const Good (A.card ^ 2), ← FSet.sum_mul_left]
      apply FSet.sum_le_sum; intro a₁ ha₁
      have hflags : (!isBad x a₁ && !isBad y a₁) = true := (FSet.mem_filter.mp ha₁).2
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hflags
      have hnb1 : ¬(16 * M ^ 2 * codeg x a₁ < A.card) := by
        intro hlt; have : isBad x a₁ = true := by simp [isBad, hlt]
        rw [hflags.1] at this; cases this
      have hnb2 : ¬(16 * M ^ 2 * codeg a₁ y < A.card) := by
        intro hlt; have : isBad y a₁ = true := by rw [hisBad_symm]; simp [isBad, hlt]
        rw [hflags.2] at this; cases this
      have hmul := Nat.mul_le_mul (show A.card ≤ 16 * M ^ 2 * codeg x a₁ by omega)
                                   (show A.card ≤ 16 * M ^ 2 * codeg a₁ y by omega)
      have hl : A.card * A.card = A.card ^ 2 := by simp [Nat.pow_succ]
      have hr : (16 * M ^ 2 * codeg x a₁) * (16 * M ^ 2 * codeg a₁ y) =
          256 * M ^ 4 * (codeg x a₁ * codeg a₁ y) := by
        have hm : M ^ 2 * M ^ 2 = M ^ 4 := by simp [Nat.pow_succ, Nat.mul_assoc]
        calc (16 * M ^ 2 * codeg x a₁) * (16 * M ^ 2 * codeg a₁ y)
            = (16 * 16) * (M ^ 2 * M ^ 2) * (codeg x a₁ * codeg a₁ y) := by ac_rfl
          _ = 256 * M ^ 4 * (codeg x a₁ * codeg a₁ y) := by rw [hm]
      rwa [hl, hr] at hmul
    have h4MG : A.card ≤ 4 * M * Good.card := by
      have h1 := Nat.mul_le_mul_left (2 * M) hGood_card
      have h2 : 2 * M * (2 * Good.card) = 4 * M * Good.card := by
        calc 2 * M * (2 * Good.card) = (2 * 2) * M * Good.card := by ac_rfl
          _ = 4 * M * Good.card := rfl
      omega
    have hstep1 : A.card ^ 3 ≤ (4 * M * Good.card) * A.card ^ 2 := by
      have h3 : A.card ^ 3 = A.card * A.card ^ 2 := by simp [Nat.pow_succ, Nat.mul_comm]
      rw [h3]; exact Nat.mul_le_mul_right _ h4MG
    have hstep2 : (4 * M * Good.card) * A.card ^ 2 ≤ 1024 * M ^ 5 * PathSet.card := by
      have hm := Nat.mul_le_mul_left (4 * M) (Nat.le_trans hgood_lb (Nat.mul_le_mul_left _ hPath_ge))
      have hl : 4 * M * (Good.card * A.card ^ 2) = (4 * M * Good.card) * A.card ^ 2 := by ac_rfl
      have hr : 4 * M * (256 * M ^ 4 * PathSet.card) = 1024 * M ^ 5 * PathSet.card := by
        have hm5 : M * M ^ 4 = M ^ 5 := by rw [Nat.mul_comm, ← Nat.pow_succ]
        calc 4 * M * (256 * M ^ 4 * PathSet.card)
            = (4 * 256) * (M * M ^ 4) * PathSet.card := by ac_rfl
          _ = 1024 * M ^ 5 * PathSet.card := by rw [hm5]
      rwa [hl, hr] at hm
    exact Nat.le_trans hstep1 hstep2
  refine ⟨A', hA'_sub, hA'_lb, ?_⟩
  have hrep : ∀ d : α, ∃ p : α × α, (d ∈ diffset A' A' → p.1 ∈ A' ∧ p.2 ∈ A' ∧ AbGroup.sub p.1 p.2 = d) := by
    intro d
    by_cases hd : d ∈ diffset A' A'
    · rcases mem_diffset.mp hd with ⟨x, y, hx, hy, hxy⟩; exact ⟨(x, y), fun _ => ⟨hx, hy, hxy⟩⟩
    · exact ⟨(AbGroup.zero, AbGroup.zero), fun h => absurd h hd⟩
  let rep : α → α × α := fun d => Classical.choose (hrep d)
  have hrep_spec : ∀ d, d ∈ diffset A' A' → (rep d).1 ∈ A' ∧ (rep d).2 ∈ A' ∧ AbGroup.sub (rep d).1 (rep d).2 = d :=
    fun d => Classical.choose_spec (hrep d)
  let validTriple : α → ((α × α) × α) → Bool := fun d t =>
    decide (AbGroup.add (rep d).1 t.1.1 ∈ S ∧ AbGroup.add t.1.2 t.1.1 ∈ S ∧
            AbGroup.add t.1.2 t.2 ∈ S ∧ AbGroup.add (rep d).2 t.2 ∈ S)
  let Dom := FSet.filter (fun p : α × ((α × α) × α) => validTriple p.1 p.2)
    (FSet.prod (diffset A' A') (FSet.prod (FSet.prod A A) A))
  let Cod := FSet.prod (FSet.prod S S) (FSet.prod S S)
  let phi : α × ((α × α) × α) → (α × α) × (α × α) := fun p =>
    ((AbGroup.add (rep p.1).1 p.2.1.1, AbGroup.add p.2.1.2 p.2.1.1),
     (AbGroup.add p.2.1.2 p.2.2, AbGroup.add (rep p.1).2 p.2.2))
  have hDom_le_Cod : Dom.card ≤ S.card ^ 4 := by
    have hmap : ∀ p, p ∈ Dom → phi p ∈ Cod := by
      intro ⟨d, ⟨⟨b₁, a₁⟩, b₂⟩⟩ hp
      have hv : AbGroup.add (rep d).1 b₁ ∈ S ∧ AbGroup.add a₁ b₁ ∈ S ∧
                AbGroup.add a₁ b₂ ∈ S ∧ AbGroup.add (rep d).2 b₂ ∈ S := by
        simpa [validTriple] using (FSet.mem_filter.mp hp).2
      exact FSet.mem_prod.mpr ⟨FSet.mem_prod.mpr ⟨hv.1, hv.2.1⟩, FSet.mem_prod.mpr ⟨hv.2.2.1, hv.2.2.2⟩⟩
    have hinj : ∀ p₁ p₂, p₁ ∈ Dom → p₂ ∈ Dom → phi p₁ = phi p₂ → p₁ = p₂ := by
      intro ⟨d₁, ⟨⟨b₁, a₁⟩, c₁⟩⟩ ⟨d₂, ⟨⟨b₂, a₂⟩, c₂⟩⟩ hp₁ hp₂ hphi
      have hd₁ : d₁ ∈ diffset A' A' := (FSet.mem_prod.mp (FSet.mem_filter.mp hp₁).1).1
      have hd₂ : d₂ ∈ diffset A' A' := (FSet.mem_prod.mp (FSet.mem_filter.mp hp₂).1).1
      have hsub₁ := (hrep_spec d₁ hd₁).2.2
      have hsub₂ := (hrep_spec d₂ hd₂).2.2
      have h1 : AbGroup.add (rep d₁).1 b₁ = AbGroup.add (rep d₂).1 b₂ := (Prod.mk.inj (Prod.mk.inj hphi).1).1
      have h2 : AbGroup.add a₁ b₁ = AbGroup.add a₂ b₂ := (Prod.mk.inj (Prod.mk.inj hphi).1).2
      have h3 : AbGroup.add a₁ c₁ = AbGroup.add a₂ c₂ := (Prod.mk.inj (Prod.mk.inj hphi).2).1
      have h4 : AbGroup.add (rep d₁).2 c₁ = AbGroup.add (rep d₂).2 c₂ := (Prod.mk.inj (Prod.mk.inj hphi).2).2
      have key : ∀ x y a b c : α,
          AbGroup.add (AbGroup.sub (AbGroup.add x b) (AbGroup.add a b))
                      (AbGroup.sub (AbGroup.add a c) (AbGroup.add y c)) = AbGroup.sub x y := by
        intro x y a b c
        have s1 : AbGroup.sub (AbGroup.add x b) (AbGroup.add a b) = AbGroup.sub x a := by
          unfold AbGroup.sub
          rw [AbGroup.neg_add, AbGroup.add_assoc, ← AbGroup.add_assoc b (AbGroup.neg a) (AbGroup.neg b),
              AbGroup.add_comm b (AbGroup.neg a), AbGroup.add_assoc (AbGroup.neg a) b (AbGroup.neg b),
              AbGroup.add_neg_cancel, AbGroup.add_zero]
        have s2 : AbGroup.sub (AbGroup.add a c) (AbGroup.add y c) = AbGroup.sub a y := by
          unfold AbGroup.sub
          rw [AbGroup.neg_add, AbGroup.add_assoc, ← AbGroup.add_assoc c (AbGroup.neg y) (AbGroup.neg c),
              AbGroup.add_comm c (AbGroup.neg y), AbGroup.add_assoc (AbGroup.neg y) c (AbGroup.neg c),
              AbGroup.add_neg_cancel, AbGroup.add_zero]
        rw [s1, s2, AbGroup.sub_add_sub]
      have hd_eq : d₁ = d₂ := by
        calc d₁ = AbGroup.sub (rep d₁).1 (rep d₁).2 := hsub₁.symm
          _ = AbGroup.add (AbGroup.sub (AbGroup.add (rep d₁).1 b₁) (AbGroup.add a₁ b₁))
                          (AbGroup.sub (AbGroup.add a₁ c₁) (AbGroup.add (rep d₁).2 c₁)) := (key ..).symm
          _ = AbGroup.add (AbGroup.sub (AbGroup.add (rep d₂).1 b₂) (AbGroup.add a₂ b₂))
                          (AbGroup.sub (AbGroup.add a₂ c₂) (AbGroup.add (rep d₂).2 c₂)) := by rw [h1, h2, h3, h4]
          _ = AbGroup.sub (rep d₂).1 (rep d₂).2 := key ..
          _ = d₂ := hsub₂
      subst hd_eq
      have hb_eq : b₁ = b₂ := AbGroup.add_left_cancel h1; subst hb_eq
      have ha_eq : a₁ = a₂ := AbGroup.add_right_cancel h2; subst ha_eq
      have hc_eq : c₁ = c₂ := AbGroup.add_left_cancel h3; subst hc_eq
      rfl
    have hle := FSet.card_le_of_inj phi hmap hinj
    have hCod : Cod.card = S.card ^ 4 := by simp [Cod, FSet.card_prod, Nat.pow_succ, Nat.mul_assoc]
    omega
  have hsum_dom : (diffset A' A').card * A.card ^ 3 ≤ 1024 * M ^ 5 * Dom.card := by
    have hfib := (FSet.sum_eq_card_prod_filter (diffset A' A') (FSet.prod (FSet.prod A A) A) validTriple).symm
    change Dom.card = _ at hfib
    rw [hfib, ← FSet.sum_mul_left, ← FSet.sum_const (diffset A' A') (A.card ^ 3)]
    apply FSet.sum_le_sum; intro d hd
    rcases hrep_spec d hd with ⟨hx, hy, _⟩
    exact hpaths_all (rep d).1 (rep d).2 hx hy
  exact Nat.le_trans hsum_dom (Nat.mul_le_mul_left _ hDom_le_Cod)

/-- **MAIN UNCONDITIONAL BALOG–SZEMERÉDI–GOWERS THEOREM** over ANY abelian group `AbGroup α`:
    If `A` is a nonempty finite subset of an abelian group and `K ≥ 1` satisfies
    `K * E(A, A) ≥ |A|^3`, then there exists `A' ⊆ A` with:
    1. `|A| ≤ 8 * K * |A'|` (density `≥ 1 / (8 K)`), AND
    2. `|A' - A'| ≤ 524288 * K^9 * |A|` (bounded doubling!). -/
theorem balog_szemeredi_gowers_unconditional (A : FSet α) (K : Nat)
    (hA : 0 < A.card) (hK : 0 < K)
    (henergy : A.card ^ 3 ≤ K * addEnergy A A) :
    ∃ A' : FSet α, A' ⊆ᶠ A ∧
      A.card ≤ 8 * K * A'.card ∧
      (diffset A' A').card ≤ 524288 * K ^ 9 * A.card := by
  rcases bsg_energy_to_dense_graph A K hA henergy with ⟨S, _, hS_card, hG_dense⟩
  have h2K : 0 < 2 * K := by omega
  rcases bsg_dense_graph_small_diff A S (2 * K) hA h2K hG_dense with ⟨A', hA'sub, hA'lb, hdiff⟩
  refine ⟨A', hA'sub, ?_, ?_⟩
  · have h8 : 4 * (2 * K) = 8 * K := by omega
    rwa [h8] at hA'lb
  · have hS4 : S.card ^ 4 ≤ (2 * K * A.card) ^ 4 := by
      have h1 := Nat.mul_le_mul hS_card hS_card
      have h2 := Nat.mul_le_mul h1 h1
      simpa [Nat.pow_succ, Nat.mul_assoc] using h2
    have hmul := Nat.le_trans hdiff (Nat.mul_le_mul_left (1024 * (2 * K) ^ 5) hS4)
    have hconst : 1024 * (2 * K) ^ 5 * (2 * K * A.card) ^ 4 =
        (524288 * K ^ 9 * A.card) * A.card ^ 3 := by
      have h25 : (2 * K) ^ 5 = 32 * K ^ 5 := by
        rw [Nat.mul_pow]
      have h24 : (2 * K * A.card) ^ 4 = 16 * K ^ 4 * A.card ^ 4 := by
        rw [Nat.mul_pow, Nat.mul_pow]
      have hK9 : K ^ 5 * K ^ 4 = K ^ 9 := (Nat.pow_add K 5 4).symm
      have hA4 : A.card ^ 4 = A.card * A.card ^ 3 := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [h25, h24, hA4]
      calc 1024 * (32 * K ^ 5) * (16 * K ^ 4 * (A.card * A.card ^ 3))
          = (1024 * 32 * 16) * (K ^ 5 * K ^ 4) * A.card * A.card ^ 3 := by ac_rfl
        _ = (524288 * K ^ 9 * A.card) * A.card ^ 3 := by rw [hK9]
    rw [hconst] at hmul
    exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos hA)

end GroupOps

end Wave8Crowns.AdditiveCore
