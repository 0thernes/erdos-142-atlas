set_option autoImplicit false
set_option warningAsError true
namespace CarryInvariant
universe u

/-- A labelled or nonseparable state graph may use any state type.
    A path records exact edge composition, not just rank. -/
def Path {α : Type u} (E : α → α → Prop) : α → α → Nat → Prop
  | a,b,0 => a=b
  | a,b,n+1 => ∃ c : α, E a c ∧ Path E c b n

/-- A local closure certificate proves all-depth safety. -/
theorem invariant_reachable {α : Type u} (E : α → α → Prop)
    (P : α → Prop) (closed : ∀ a b, P a → E a b → P b)
    (a b : α) (n : Nat) (ha : P a) (h : Path E a b n) : P b := by
  induction n generalizing a b with
  | zero =>
    have hab : a=b := h
    exact hab ▸ ha
  | succ n ih =>
    obtain ⟨c,hac,hcb⟩ := h
    exact ih c b (closed a c ha hac) hcb

theorem invariant_blocks_all_lengths {α : Type u} (E : α → α → Prop)
    (P : α → Prop) (closed : ∀ a b, P a → E a b → P b)
    (a b : α) (ha : P a) (hb : ¬P b) (n : Nat) :
    ¬Path E a b n := by
  intro h
  exact hb (invariant_reachable E P closed a b n ha h)

/-- Flagged lift of any labelled edge relation. A true flag is a
    nontrivial event; Boolean OR is not a claim of reversible computing. -/
def FlagEdge {α : Type u} (E : α → α → Bool → Prop)
    (a b : α × Bool) : Prop :=
  ∃ e : Bool, E a.1 b.1 e ∧ b.2 = (a.2 || e)

theorem flag_never_clears {α : Type u} (E : α → α → Bool → Prop)
    (a b : α × Bool) (ha : a.2 = true) (h : FlagEdge E a b) :
    b.2 = true := by
  obtain ⟨e,_,hb⟩ := h
  simp [ha] at hb
  exact hb

theorem flagged_terminal_certificate {α : Type u} (E : α → α → Bool → Prop)
    (P : α × Bool → Prop)
    (closed : ∀ a b, P a → FlagEdge E a b → P b)
    (s t : α) (hs : P (s,false)) (ht : ¬P (t,true)) (n : Nat) :
    ¬Path (FlagEdge E) (s,false) (t,true) n :=
  invariant_blocks_all_lengths (FlagEdge E) P closed (s,false) (t,true) hs ht n

#print axioms invariant_reachable
#print axioms invariant_blocks_all_lengths
#print axioms flag_never_clears
#print axioms flagged_terminal_certificate
end CarryInvariant

