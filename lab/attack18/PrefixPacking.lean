import Std

/-!
Soundness of two pruning rules for the half-interval search.
A cover may depend on the retained seed. Its elements, including
singleton classes, are lists. The permutation premise specifies which
sites remain under consideration after other reductions.
-/
namespace PrefixPacking

def Free (A : Nat → Bool) : Prop :=
  ∀ x y z : Nat, x < y → y < z → x + z = 2 * y →
    A x = true → A y = true → A z = true → False

def Blocks (K : List Nat) (x y : Nat) : Prop :=
  x ≠ y ∧ ∃ z ∈ K, x + y = 2*z ∨ x + z = 2*y ∨ y + z = 2*x

def cost (K R : List Nat) (x : Nat) : Nat :=
  (R.filter (fun r => K.any (fun l => l + r == 2*x))).length

theorem cross_shape (l x r : Nat) (hl : l ≤ 121) (hx : x ≤ 181) (hr : 243 ≤ r)
    (ap : l+x=2*r ∨ l+r=2*x ∨ x+r=2*l) :
    122 ≤ x ∧ l < x ∧ x < r ∧ l+r=2*x := by omega

theorem cross_injective (x l m r : Nat)
    (e : l+r=2*x) (f : m+r=2*x) : l=m := by omega

theorem cross_unique (x l r s : Nat)
    (e : l+r=2*x) (f : l+s=2*x) : r=s := by omega

theorem cross_cost (A : Nat → Bool) (free : Free A) (K R : List Nat)
    (lo : ∀ l ∈ K, l ≤ 121 ∧ A l = true)
    (hi : ∀ r ∈ R, 243 ≤ r)
    (x : Nat) (hx : x ≤ 181) (sel : A x = true) :
    cost K R x ≤ (R.filter (fun r => !A r)).length := by
  induction R with
  | nil => simp [cost]
  | cons r rs ih =>
    have hr := hi r (by simp)
    specialize ih (fun s hs => hi s (by simp [hs]))
    unfold cost at *
    cases e : K.any (fun l => l+r == 2*x) with
    | false =>
      cases h : A r <;> simp [List.filter, e, h] <;> omega
    | true =>
      obtain ⟨l,hl,eq⟩ := List.any_eq_true.mp e
      have t : l + r = 2*x := by simpa using eq
      obtain ⟨le,mem⟩ := lo l hl
      have ord := cross_shape l x r le hx hr (.inr (.inl t))
      have no : A r = false := by
        cases h : A r with
        | false => rfl
        | true => exact (free l x r ord.2.1 ord.2.2.1 t mem sel h).elim
      simp [List.filter,e,no]
      omega

theorem incompatible (A : Nat → Bool) (free : Free A) (K : List Nat)
    (kept : ∀ z ∈ K, A z = true) (x y : Nat)
    (conflict : Blocks K x y) (ax : A x = true) (ay : A y = true) : False := by
  obtain ⟨hne, z, hz, h⟩ := conflict
  have az := kept z hz
  rcases h with e | e | e <;> by_cases o : x < y
  · exact free x z y (by omega) (by omega) e ax az ay
  · exact free y z x (by omega) (by omega) (by omega) ay az ax
  · exact free x y z (by omega) (by omega) e ax ay az
  · exact free z y x (by omega) (by omega) (by omega) az ay ax
  · exact free z x y (by omega) (by omega) (by omega) az ax ay
  · exact free y x z (by omega) (by omega) e ay ax az

theorem none_left (A : Nat → Bool) (v : List Nat)
    (none : ∀ x ∈ v, A x ≠ true) : v.filter A = [] := by
  induction v with
  | nil => rfl
  | cons x xs ih =>
    have f : A x = false := by simpa using none x (by simp)
    specialize ih (fun y hy => none y (by simp [hy]))
    simp [List.filter, f, ih]

theorem class_bound (A : Nat → Bool) (free : Free A) (K : List Nat)
    (kept : ∀ z ∈ K, A z = true) (v : List Nat) (h : v.Pairwise (Blocks K)) :
    (v.filter A).length ≤ 1 := by
  induction v with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨ha,hb⟩ := List.pairwise_cons.mp h
    cases ax : A x with
    | false => simpa [List.filter, ax] using ih hb
    | true =>
      have e := none_left A xs (fun y hy =>
        incompatible A free K kept x y (ha y hy) ax)
      simp [List.filter, ax, e]

theorem packing (A : Nat → Bool) (free : Free A) (K : List Nat)
    (kept : ∀ z ∈ K, A z = true) (groups : List (List Nat))
    (h : ∀ v ∈ groups, v.Pairwise (Blocks K)) :
    (groups.flatten.filter A).length ≤ groups.length := by
  induction groups with
  | nil => simp
  | cons v vs ih =>
    have hv := class_bound A free K kept v (h v (by simp))
    specialize ih (fun w hw => h w (by simp [hw]))
    rw [List.flatten_cons, List.filter_append, List.length_append, List.length_cons]
    omega

/-- A selected left seed list K of size 32-k together with a heavy
left half requires at least k+1 classes of affordable candidates.
For a matching, take two-element classes and leave all other sites single. -/
theorem required_classes (A : Nat → Bool) (free : Free A) (K R pool rejected : List Nat)
    (groups : List (List Nat)) (k b : Nat)
    (lo : ∀ l ∈ K, l ≤ 121 ∧ A l = true)
    (hi : ∀ r ∈ R, 243 ≤ r)
    (budget : (R.filter (fun r => !A r)).length ≤ b)
    (costly : ∀ x ∈ rejected, x ≤ 181 ∧ b < cost K R x)
    (partition : pool.Perm (rejected ++ groups.flatten))
    (classes : ∀ v ∈ groups, v.Pairwise (Blocks K))
    (size : K.length + k = 32)
    (heavy : 33 ≤ K.length + (pool.filter A).length) :
    k+1 ≤ groups.length := by
  have e := none_left A rejected (by
    intro x hx sel
    have c := costly x hx
    have u := cross_cost A free K R lo hi x c.1 sel
    omega)
  have q := (partition.filter A).length_eq
  rw [List.filter_append,e,List.nil_append] at q
  have r := packing A free K (fun l hl => (lo l hl).2) groups classes
  omega

-- For x=122 the cross pairs include (0,244) and (1,243).
example : cost [0,1] [243,244] 122 = 2 := by decide
example : cost [0,1] [243,244] 121 = 0 := by decide
#print axioms cross_cost
#print axioms required_classes
end PrefixPacking
