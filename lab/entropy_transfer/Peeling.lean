import Std

/-!
# Charging accepted pivots in a bounded-codegree peeling trace

Edge lists count multiplicities. Every step removes its pivot from the
vertex list, discards all incident edges and, on acceptance, inserts
the links from exactly the selected level into the next lower level.
The charge holds for every finite prefix, even if it has not stopped.
-/

namespace Peeling

abbrev Sites := List Nat
abbrev Edges := List Sites

def degree (x : Nat) : Edges → Nat
  | [] => 0
  | e :: es => (if x ∈ e then 1 else 0) + degree x es

def pair (x y : Nat) : Edges → Nat
  | [] => 0
  | e :: es => (if x ∈ e ∧ y ∈ e then 1 else 0) + pair x y es

def outside (p : Nat) : Edges → Edges
  | [] => []
  | e :: es => if p ∈ e then outside p es else e :: outside p es

def links (p : Nat) : Edges → Edges
  | [] => []
  | e :: es => if p ∈ e then e.erase p :: links p es else links p es

theorem degreeAppend (x : Nat) (A B : Edges) :
    degree x (A ++ B) = degree x A + degree x B := by
  induction A <;> simp_all [degree, Nat.add_assoc]

theorem pairAppend (x y : Nat) (A B : Edges) :
    pair x y (A ++ B) = pair x y A + pair x y B := by
  induction A <;> simp_all [pair, Nat.add_assoc]

theorem lost (p : Nat) (A : Edges) :
    (outside p A).length + degree p A = A.length := by
  induction A with
  | nil => rfl
  | cons e es ih =>
    by_cases h : p ∈ e <;> simp [outside, degree, h] <;> omega

theorem gained (p : Nat) (A : Edges) :
    (links p A).length = degree p A := by
  induction A with
  | nil => rfl
  | cons e es ih =>
    by_cases h : p ∈ e <;> simp [links, degree, ih, h, Nat.add_comm]

theorem degreeOutside (p x : Nat) (A : Edges) :
    degree x (outside p A) ≤ degree x A := by
  induction A with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    by_cases h : p ∈ e <;> simp only [outside, h, ↓reduceIte, degree] <;> omega

theorem degreeLinks {p x : Nat} (ne : x ≠ p) (A : Edges) :
    degree x (links p A) = pair p x A := by
  induction A with
  | nil => rfl
  | cons e es ih =>
    by_cases h : p ∈ e <;> simp [links, degree, pair, h, ih, List.mem_erase_of_ne ne]

theorem splitPair {p x y : Nat} (nx : x ≠ p) (ny : y ≠ p) (A : Edges) :
    pair x y (outside p A) + pair x y (links p A) = pair x y A := by
  induction A with
  | nil => rfl
  | cons e es ih =>
    by_cases h : p ∈ e <;>
      simp only [outside, links, h, ↓reduceIte, pair,
        List.mem_erase_of_ne nx, List.mem_erase_of_ne ny] <;> omega

/-- Sum f over 1,...,n. -/
def upto (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => upto f n + f (n+1)

theorem termLe (f : Nat → Nat) {i n : Nat} (hi : 1 ≤ i) (hin : i ≤ n) :
    f i ≤ upto f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [upto]
    by_cases eq : i = n+1
    · subst i
      omega
    · have := ih (by omega)
      omega

structure State where
  V : Sites
  E : Nat → Edges

structure Action where
  p : Nat
  level : Nat
  accept : Bool

def target (a : Action) (j : Nat) : Prop := a.accept = true ∧ a.level = j+1
instance (a : Action) (j : Nat) : Decidable (target a j) := by unfold target; infer_instance

def next (s : State) (a : Action) : State where
  V := s.V.erase a.p
  E j := outside a.p (s.E j) ++
    if target a j then links a.p (s.E (j+1)) else []

def Valid (k : Nat) (s : State) : Prop :=
  s.V.Nodup ∧ ∀ j, 1 ≤ j → j ≤ k → ∀ e ∈ s.E j,
    e.Nodup ∧ e ⊆ s.V ∧ e.length = j

def Sparse (k b : Nat) (s : State) : Prop :=
  ∀ x ∈ s.V, ∀ y ∈ s.V, x ≠ y → upto (fun j => pair x y (s.E j)) k ≤ b

def cap (d b j : Nat) : Nat := d^(j-1) + b

def Bounded (k d b : Nat) (s : State) : Prop :=
  ∀ j, 1 ≤ j → j < k → ∀ x ∈ s.V, degree x (s.E j) ≤ cap d b j

/-- Exclude a singleton, or choose a maximum-degree pivot at the first
violating level. No acceptance is permitted on the singleton branch. -/
def Legal (k d : Nat) (s : State) (a : Action) : Prop :=
  a.p ∈ s.V ∧ ((a.level = 1 ∧ a.accept = false ∧ 0 < degree a.p (s.E 1)) ∨
    (2 ≤ a.level ∧ a.level ≤ k ∧
      (∀ x ∈ s.V, degree x (s.E 1) = 0) ∧
      (∀ j, 2 ≤ j → j < a.level → ∀ x ∈ s.V, degree x (s.E j) ≤ d^(j-1)) ∧
      d^(a.level-1) < degree a.p (s.E a.level) ∧
      ∀ x ∈ s.V, degree x (s.E a.level) ≤ degree a.p (s.E a.level)))

inductive Run (k d : Nat) : State → List Action → State → Prop
  | nil (s) : Run k d s [] s
  | cons {s t a rest} : Legal k d s a → Run k d (next s a) rest t →
      Run k d s (a :: rest) t

variable {k d b j : Nat} {s t : State} {a : Action} {w : List Action}

theorem chooseHigh (h : Legal k d s a) (ht : target a j) :
    1 ≤ j ∧ j < k ∧ d^j < degree a.p (s.E (j+1)) ∧
      ∀ x ∈ s.V, degree x (s.E j) ≤ d^(j-1) := by
  obtain ⟨ac, lev⟩ := ht
  rcases h.2 with ⟨_, no, _⟩ | ⟨lo, hi, sing, prev, high, _⟩
  · simp [no] at ac
  · rw [lev] at high
    rw [Nat.add_sub_cancel] at high
    refine ⟨by omega, by omega, high, ?_⟩
    by_cases eq : j = 1
    · subst j
      intro x hx
      rw [sing x hx]
      exact Nat.zero_le _
    · exact prev j (by omega) (by omega)

theorem survival (v : Valid k s) {x : Nat} (hx : x ∈ (next s a).V) :
    x ∈ s.V ∧ x ≠ a.p := by
  have he : x ∈ s.V.erase a.p := hx
  refine ⟨List.erase_subset he, ?_⟩
  intro eq
  subst x
  exact v.1.not_mem_erase he

theorem outsideMem {p : Nat} {e : Sites} {A : Edges} (he : e ∈ outside p A) :
    e ∈ A ∧ p ∉ e := by
  induction A with
  | nil => simp [outside] at he
  | cons f fs ih =>
    by_cases h : p ∈ f
    · simp [outside, h] at he
      exact ⟨List.mem_cons_of_mem _ (ih he).1, (ih he).2⟩
    · simp only [outside, h, ↓reduceIte, List.mem_cons] at he
      rcases he with rfl | he
      · exact ⟨by simp, h⟩
      · exact ⟨List.mem_cons_of_mem _ (ih he).1, (ih he).2⟩

theorem linkMem {p : Nat} {e : Sites} {A : Edges} (he : e ∈ links p A) :
    ∃ f ∈ A, p ∈ f ∧ e = f.erase p := by
  induction A with
  | nil => simp [links] at he
  | cons g gs ih =>
    by_cases h : p ∈ g
    · simp only [links, h, ↓reduceIte, List.mem_cons] at he
      rcases he with he | he
      · exact ⟨g, by simp, h, he⟩
      · obtain ⟨f, hf, hp, eq⟩ := ih he
        exact ⟨f, by simp [hf], hp, eq⟩
    · simp [links, h] at he
      obtain ⟨f, hf, hp, eq⟩ := ih he
      exact ⟨f, by simp [hf], hp, eq⟩

theorem validNext (v : Valid k s) (h : Legal k d s a) : Valid k (next s a) := by
  refine ⟨v.1.erase _, ?_⟩
  intro i lo hi e he
  simp only [next, List.mem_append] at he
  rcases he with he | he
  · obtain ⟨hm, hp⟩ := outsideMem he
    obtain ⟨nd, sub, len⟩ := v.2 i lo hi e hm
    refine ⟨nd, ?_, len⟩
    intro x hx
    have ne : x ≠ a.p := fun eq => hp (eq ▸ hx)
    exact (List.mem_erase_of_ne ne).mpr (sub hx)
  · split at he
    next ht =>
      obtain ⟨f, hf, hp, rfl⟩ := linkMem he
      obtain ⟨nd, sub, len⟩ := v.2 (i+1) (by omega) (chooseHigh h ht).2.1 f hf
      refine ⟨nd.erase _, ?_, by rw [List.length_erase_of_mem hp, len]; omega⟩
      intro x hx
      have ne : x ≠ a.p := by
        intro eq
        subst x
        exact nd.not_mem_erase hx
      exact (List.mem_erase_of_ne ne).mpr (sub (List.erase_subset hx))
    next => simp at he

/-- At most one lower-level link can inherit each occurrence of a pair.
The last summand accounts for links crossing a partial-sum boundary. -/
theorem pairPrefix (h : Legal k d s a) {x y : Nat} (nx : x ≠ a.p) (ny : y ≠ a.p)
    (n : Nat) (hn : n ≤ k) :
    upto (fun j => pair x y ((next s a).E j)) n ≤
      upto (fun j => pair x y (s.E j)) n +
      if n < k then pair x y (links a.p (s.E (n+1))) else 0 := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have prev := ih (by omega)
    simp only [show n < k by omega, ↓reduceIte] at prev
    have sp := splitPair nx ny (s.E (n+1))
    rw [upto, upto]
    by_cases ht : target a (n+1)
    · have lt := (chooseHigh h ht).2.1
      simp only [next, ht, lt, ↓reduceIte, pairAppend]
      simp only [next, pairAppend] at prev
      omega
    · simp only [next, ht, ↓reduceIte, List.append_nil]
      simp only [next] at prev
      omega

theorem sparseNext (v : Valid k s) (h : Legal k d s a) (sp : Sparse k b s) :
    Sparse k b (next s a) := by
  intro x hx y hy ne
  obtain ⟨mx, nx⟩ := survival v hx
  obtain ⟨my, ny⟩ := survival v hy
  have p := pairPrefix h nx ny k (Nat.le_refl _)
  simp only [Nat.lt_irrefl, ↓reduceIte, Nat.add_zero] at p
  exact Nat.le_trans p (sp x mx y my ne)

theorem boundedNext (v : Valid k s) (h : Legal k d s a) (sp : Sparse k b s)
    (bd : Bounded k d b s) : Bounded k d b (next s a) := by
  intro i lo hi x hx
  obtain ⟨mx, nx⟩ := survival v hx
  have rem := degreeOutside a.p x (s.E i)
  by_cases ht : target a i
  · have before := (chooseHigh h ht).2.2.2 x mx
    have pairBound := Nat.le_trans
      (termLe (fun j => pair a.p x (s.E j)) (i := i+1) (by omega) hi)
      (sp a.p h.1 x mx (Ne.symm nx))
    simp only [next, ht, ↓reduceIte, degreeAppend, degreeLinks nx, cap]
    omega
  · simp only [next, ht, ↓reduceIte, List.append_nil]
    exact Nat.le_trans rem (bd i lo hi x mx)

/-- Every remaining nonempty edge is charged at least once by the vertices
of the residual set. -/
theorem residual {V : Sites} {A : Edges} {c : Nat}
    (supp : ∀ e ∈ A, e ≠ [] ∧ e ⊆ V)
    (bd : ∀ x ∈ V, degree x A ≤ c) : A.length ≤ V.length * c := by
  induction V generalizing A with
  | nil =>
    cases A with
    | nil => exact Nat.zero_le _
    | cons e es =>
      obtain ⟨ne, sub⟩ := supp e (by simp)
      cases e with
      | nil => exact (ne rfl).elim
      | cons x xs => exact (List.not_mem_nil (sub (by simp : x ∈ x :: xs))).elim
  | cons p V ih =>
    have sub : ∀ e ∈ outside p A, e ≠ [] ∧ e ⊆ V := by
      intro e he
      obtain ⟨mem, np⟩ := outsideMem he
      obtain ⟨ne, sub⟩ := supp e mem
      refine ⟨ne, ?_⟩
      intro x hx
      rcases List.mem_cons.mp (sub hx) with rfl | mem
      · exact (np hx).elim
      · exact mem
    have r := ih sub (fun x hx =>
      Nat.le_trans (degreeOutside p x A) (bd x (by simp [hx])))
    have cost := bd p (by simp)
    have eq := lost p A
    rw [List.length_cons, Nat.succ_mul]
    omega

theorem levelBalance (s : State) (a : Action) (j : Nat) :
    ((next s a).E j).length + degree a.p (s.E j) =
      (s.E j).length + if target a j then degree a.p (s.E (j+1)) else 0 := by
  have eq := lost a.p (s.E j)
  by_cases ht : target a j <;>
    simp only [next, List.length_append, ht, ↓reduceIte, gained, List.length_nil] <;> omega

def atLevel (j : Nat) : List Action → Nat
  | [] => 0
  | a :: rest => atLevel j rest + if target a j then 1 else 0

theorem vertexBalance (h : Legal k d s a) :
    s.V.length = (next s a).V.length + 1 := by
  have m := h.1
  have pos := List.length_pos_of_mem m
  simp only [next, List.length_erase_of_mem m]
  omega

/-- The initial residual and all link insertions are paid for by deletions
and by the final residual. This proof is by induction on the trace. -/
theorem rawCharge (r : Run k d s w t) (v : Valid k s) (sp : Sparse k b s)
    (bd : Bounded k d b s) (lo : 1 ≤ j) (hi : j < k) :
    atLevel j w * d^j + (s.E j).length ≤ s.V.length * cap d b j := by
  induction r with
  | nil s =>
    simp only [atLevel, Nat.zero_mul, Nat.zero_add]
    apply residual _ (bd j lo hi)
    intro e he
    obtain ⟨_, sub, len⟩ := v.2 j lo (by omega) e he
    exact ⟨by intro eq; subst e; simp at len; omega, sub⟩
  | @cons s t a rest h _ ih =>
    have tail := ih (validNext v h) (sparseNext v h sp) (boundedNext v h sp bd)
    have balance := levelBalance s a j
    have cost := bd j lo hi a.p h.1
    rw [vertexBalance h, Nat.succ_mul, atLevel, Nat.add_mul]
    by_cases ht : target a j
    · have gain := (chooseHigh h ht).2.2.1
      simp only [ht, ↓reduceIte, Nat.one_mul] at balance ⊢
      omega
    · simp only [ht, ↓reduceIte, Nat.zero_mul] at balance ⊢
      omega

theorem levelCharge (r : Run k d s w t) (v : Valid k s) (sp : Sparse k b s)
    (bd : Bounded k d b s) (hd : 0 < d) (lo : 1 ≤ j) (hi : j < k) :
    d * atLevel j w ≤ (b+1) * s.V.length := by
  have raw := rawCharge r v sp bd lo hi
  cases j with
  | zero => omega
  | succ n =>
    have hp : 0 < d^n := Nat.pow_pos hd
    have upper : cap d b (n+1) ≤ (b+1) * d^n := by
      have aux := Nat.mul_le_mul_left b hp
      simp only [cap, Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]
      simp only [Nat.mul_one] at aux
      omega
    have right := Nat.mul_le_mul_left s.V.length upper
    apply Nat.le_of_mul_le_mul_left _ hp
    calc
      d^n * (d * atLevel (n+1) w) = atLevel (n+1) w * d^(n+1) := by
        rw [Nat.pow_succ]
        ac_rfl
      _ ≤ s.V.length * ((b+1) * d^n) := by omega
      _ = d^n * ((b+1) * s.V.length) := by ac_rfl

def accepted : List Action → Nat
  | [] => 0
  | a :: rest => accepted rest + if a.accept then 1 else 0

private theorem uptoCons (a : Action) (w : List Action) (n : Nat) :
    upto (fun j => atLevel j (a :: w)) n = upto (fun j => atLevel j w) n +
      if a.accept = true ∧ 2 ≤ a.level ∧ a.level ≤ n+1 then 1 else 0 := by
  induction n with
  | zero =>
    simp only [upto]
    split <;> omega
  | succ n ih =>
    rw [upto, upto, ih, atLevel]
    unfold target
    split <;> split <;> split <;> grind

theorem tally (r : Run k d s w t) :
    upto (fun j => atLevel j w) (k-1) = accepted w := by
  induction r with
  | nil =>
    generalize k-1 = n
    induction n with
    | zero => rfl
    | succ n ih => rw [upto, ih, atLevel, Nat.add_zero]
  | @cons s t a rest h _ ih =>
    rw [uptoCons, ih, accepted]
    rcases h.2 with ⟨_, no, _⟩ | ⟨lo, hi, _⟩
    · simp [no]
    · have hle : a.level ≤ k-1+1 := by omega
      simp [lo, hle]

private theorem uptoBound (f : Nat → Nat) (n d C : Nat)
    (bd : ∀ j, 1 ≤ j → j ≤ n → d * f j ≤ C) :
    d * upto f n ≤ n * C := by
  induction n with
  | zero => simp [upto]
  | succ n ih =>
    have prev := ih (fun j lo hi => bd j lo (by omega))
    have last := bd (n+1) (by omega) (by omega)
    rw [upto, Nat.mul_add, Nat.succ_mul]
    omega

theorem fingerprint (r : Run k d s w t) (v : Valid k s) (sp : Sparse k b s)
    (bd : Bounded k d b s) (hd : 0 < d) :
    d * accepted w ≤ (k-1) * (b+1) * s.V.length := by
  rw [← tally r, Nat.mul_assoc]
  apply uptoBound
  intro i lo hi
  exact levelCharge r v sp bd hd lo (by omega)

def initial (k : Nat) (V : Sites) (A : Edges) : State where
  V := V
  E j := if j = k then A else []

def Uniform (k : Nat) (V : Sites) (A : Edges) : Prop :=
  V.Nodup ∧ ∀ e ∈ A, e.Nodup ∧ e ⊆ V ∧ e.length = k

def Codegree (V : Sites) (A : Edges) (b : Nat) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, x ≠ y → pair x y A ≤ b

theorem initialValid {V : Sites} {A : Edges} (u : Uniform k V A) :
    Valid k (initial k V A) := by
  refine ⟨u.1, ?_⟩
  intro i lo hi e he
  by_cases eq : i = k
  · subst i
    exact u.2 e (by simpa [initial] using he)
  · simp [initial, eq] at he

theorem initialBounded (k d b : Nat) (V : Sites) (A : Edges) :
    Bounded k d b (initial k V A) := by
  intro j lo hi x hx
  simp [initial, Nat.ne_of_lt hi, degree]

theorem initialSparse {V : Sites} {A : Edges} (cb : Codegree V A b) (k : Nat) :
    Sparse k b (initial k V A) := by
  intro x hx y hy ne
  cases k with
  | zero => exact Nat.zero_le _
  | succ n =>
    have prev : ∀ m ≤ n, upto (fun j => pair x y ((initial (n+1) V A).E j)) m = 0 := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [upto, ih (by omega)]
        simp [initial, show m ≠ n by omega, pair]
    rw [upto, prev n (Nat.le_refl _)]
    simpa [initial] using cb x hx y hy ne

/-- Main charge from a k-uniform hypergraph. All dynamic degree bounds
and sparsity hypotheses are established inductively from the input. -/
theorem uniformCharge {V : Sites} {A : Edges}
    (u : Uniform k V A) (cb : Codegree V A b) (hd : 0 < d)
    (r : Run k d (initial k V A) w t) :
    d * accepted w ≤ (k-1) * (b+1) * V.length :=
  fingerprint r (initialValid u) (initialSparse cb k) (initialBounded k d b V A) hd

namespace Example

def V : Sites := [0,1,2,3,4]
def A : Edges := [[0,1,2], [0,3,4]]
def pivot : Action := ⟨0,3,true⟩
def start := initial 3 V A
def finish := next start pivot

theorem input : Uniform 3 V A ∧ Codegree V A 1 := by
  unfold Uniform Codegree V A
  decide

theorem trace : Run 3 1 start [pivot] finish := by
  refine Run.cons ?_ (Run.nil _)
  refine ⟨by decide, .inr ⟨by decide, by decide, by decide, ?_, by decide, by decide⟩⟩
  intro j lo hi
  have eq : j = 2 := by change j < 3 at hi; omega
  subst j
  decide

theorem nontrivial :
    accepted [pivot] = 1 ∧ finish.V = [1,2,3,4] ∧
    finish.E 2 = [[1,2],[3,4]] ∧ finish.E 1 = [] ∧ finish.E 3 = [] ∧
    (∀ x ∈ finish.V, degree x (finish.E 2) ≤ 1) := by decide

theorem exampleCharge : 1 * accepted [pivot] ≤ (3-1) * (1+1) * V.length :=
  uniformCharge input.1 input.2 (by decide) trace

end Example

#print axioms uniformCharge
#print axioms Example.trace
#print axioms Example.exampleCharge
end Peeling
