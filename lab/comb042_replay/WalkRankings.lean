import Lean

/-! Exact finite rankings of the COMB-042 observables on the deposited supports. -/

namespace Comb042

structure Row where
  sites : List Nat
  originReturn : Rat
  participation : Rat
  secondMoment : Rat
  massWithinFive : Rat
  norm : Rat

open Lean Elab Term

private def fractionExpr (cell : String) : Option Expr := do
  let (num, den) ← match cell.splitOn "/" with
    | [n] => pure (← n.toNat?, 1)
    | [n, d] => pure (← n.toNat?, ← d.toNat?)
    | _ => none
  guard (den > 0)
  return mkApp2 (mkConst ``mkRat) (toExpr (Int.ofNat num)) (toExpr den)

/-- Elaborate the actual UTF-8 TSV into a list of numerals and rational constructors.
Malformed rows, non-numeric cells and zero denominators are errors. -/
elab "readWalkTable " source:term : term => do
  let .lit (.strVal contents) ← elabTerm source (some (mkConst ``String))
    | throwError "the walk table must be a string literal"
  let header := "sites\treturn_prob\tparticipation\tsecond_moment\tmass_within_5\tnorm"
  let first :: lines := (contents.dropEnd 1).toString.splitOn "\n"
    | throwError "empty walk table"
  unless contents.endsWith "\n" && first == header do throwError "unexpected walk table header or ending"
  let entries ← lines.mapM fun line => do
    let sites :: cells := line.splitOn "\t" | throwError "empty row"
    let some support := (sites.splitOn ",").mapM String.toNat? | throwError "bad support in {line}"
    let some [p, q, m, near, norm] := cells.mapM fractionExpr | throwError "bad observables in {line}"
    return mkApp6 (mkConst ``Row.mk) (toExpr support) p q m near norm
  Meta.mkListLit (mkConst ``Row) entries

def rows : List Row := readWalkTable (include_str "extremal_supports.tsv")

def cantor : List Nat := [1,3,4,9,10,12,13,27,28,30,31,36,37,39,40]
def leastParticipation : List Nat := [1,2,4,9,10,12,13,27,28,30,31,36,37,39,40]
def leastSecondMoment : List Nat := [1,2,4,5,10,12,13,27,28,30,31,36,37,39,40]
def cantorReturn : Rat := mkRat 61024094993 137438953472
def cantorParticipation : Rat := mkRat 9444732965739290427392 1776238776027333992179
def cantorSecondMoment : Rat := mkRat 1639363841935 17179869184

/-- The tabulation uses twenty distinct supports, each an increasing triple-free
list of fifteen positive integers at most forty. -/
theorem supportRows :
    rows.length = 20 ∧ (rows.map Row.sites).eraseDups.length = 20 ∧
    rows.all (fun r =>
      r.sites.length == 15 && decide (r.sites.Pairwise (· < ·)) &&
      r.sites.all (fun a => 1 ≤ a && a ≤ 40 &&
        r.sites.all (fun b => b ≤ a || !(r.sites.contains (2*b-a))))) = true := by decide +kernel

theorem cantorObservables :
    (rows.filter (fun r => r.sites == cantor)).map
      (fun r => (r.originReturn, r.participation, r.secondMoment)) =
    [(cantorReturn, cantorParticipation, cantorSecondMoment)] := by decide +kernel

/-- The only support attaining or exceeding the Cantor return is Cantor itself. -/
theorem uniqueMaxReturn :
    (rows.filter (fun r => cantorReturn ≤ r.originReturn)).map Row.sites = [cantor] := by decide +kernel

theorem participationRank :
    rows.countP (fun r => r.participation < cantorParticipation) = 15 ∧
    rows.countP (fun r => cantorParticipation < r.participation) = 4 := by decide +kernel

theorem secondMomentRank :
    rows.countP (fun r => r.secondMoment < cantorSecondMoment) = 12 ∧
    rows.countP (fun r => cantorSecondMoment < r.secondMoment) = 7 := by decide +kernel

def minParticipation : Rat := mkRat 2361183241434822606848 935023827603429821479
def minSecondMoment : Rat := mkRat 3131033330899 34359738368

theorem uniqueMinima :
    (rows.filter (fun r => r.participation ≤ minParticipation)).map
      (fun r => (r.sites, r.participation)) = [(leastParticipation, minParticipation)] ∧
    (rows.filter (fun r => r.secondMoment ≤ minSecondMoment)).map
      (fun r => (r.sites, r.secondMoment)) = [(leastSecondMoment, minSecondMoment)] := by decide +kernel

#print axioms supportRows
#print axioms cantorObservables
#print axioms uniqueMaxReturn
#print axioms participationRank
#print axioms secondMomentRank
#print axioms uniqueMinima

/-- A parity slice lists signed amplitudes from its leftmost reachable site. -/
private def advance (sites : List Nat) (x carry : Int) : List (Int × Int) → List (Int × Int)
  | [] => [(0, carry)]
  | (l,r) :: tail =>
      let outgoing := if 0 < x && sites.contains x.toNat then r - l else l - r
      (outgoing, carry) :: advance sites (x+2) (l+r) tail

private def amplitudes (sites : List Nat) : Nat → List (Int × Int)
  | 0 => [(1,1)]
  | t+1 => advance sites (-(t : Int)) 0 (amplitudes sites t)

private structure Sums where
  origin : Nat := 0
  fourth : Nat := 0
  second : Nat := 0
  near : Nat := 0
  total : Nat := 0

private def sumProbabilities (x : Int) (acc : Sums) : List (Int × Int) → Sums
  | [] => acc
  | (l,r) :: tail =>
      let p := l.natAbs^2
      let q := r.natAbs^2
      let m := p+q
      sumProbabilities (x+2) {
        origin := acc.origin + (if x = 0 then m else 0)
        fourth := acc.fourth + p^2 + q^2
        second := acc.second + x.natAbs^2 * m
        near := acc.near + (if x.natAbs ≤ 5 then m else 0)
        total := acc.total + m
      } tail

private def matchesRatio (value : Rat) (num den : Nat) : Bool :=
  den > 0 && decide (value.num * (den : Int) = (num : Int) * (value.den : Int))

/-- Integer amplitudes start at (1,1), use the signed Hadamard update, and
have common probability denominator 2^41 after forty steps. The reachable
sites are [-40,40], inside the original absorbing interval [-60,60]. -/
def scoresMatch (row : Row) : Bool :=
  let s := sumProbabilities (-40) {} (amplitudes row.sites 40)
  let d := 2^41
  matchesRatio row.originReturn s.origin d &&
    matchesRatio row.participation (d*d) s.fourth &&
    matchesRatio row.secondMoment s.second d &&
    matchesRatio row.massWithinFive s.near d &&
    matchesRatio row.norm s.total d

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem checkedWalk : rows.all scoresMatch = true := by decide +kernel

#print axioms checkedWalk

end Comb042
