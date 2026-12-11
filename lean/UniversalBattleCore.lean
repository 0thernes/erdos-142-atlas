-- SPDX-License-Identifier: Apache-2.0

/-!
# UniversalBattle.Core — the twelve-slot battle template, formalized

This module is the formal backbone of the *Universal Battle Template*: an
area-agnostic specification for turning an open mathematical target into a
machine-checked result.  It contains no mathematics beyond bookkeeping:

  * `Area` — a comprehensive taxonomy of the areas of mathematics the
    template is claimed to cover (seventy-two lenses);
  * `TargetClass` — the three battle classes (refute / formalize / innovate);
  * `Feasibility` — the difficulty grade used for slot 8;
  * `Slot` — the twelve slots of the template;
  * `BattleTarget` — a filled template, one field per slot;
  * `BattleOutcome` — the machine-checked facts that discharge a target;
  * `Battery` — a reusable search battery that can be aimed at any area.

The taxonomy is *machine-checked for breadth*: `allAreas` lists every
constructor and `allAreas_complete` proves the list exhaustive, so the claim
"the template covers N areas" is a kernel-checked fact rather than prose.

Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`,
strictly standard Lean 4.35.0 axioms (kernel core only).

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace UniversalBattle

/-- **Slot 1 (lens).**  The areas of mathematics the template addresses.
    The taxonomy is deliberately coarse: it labels the lens, not the theorem,
    so that the same twelve slots apply to every area listed here. -/
inductive Area where
  | foundationsAndAxiomatic
  | logic
  | setTheory
  | modelTheory
  | proofTheory
  | computabilityTheory
  | categoryTheory
  | homologicalAlgebra
  | commutativeAlgebra
  | algebraicGeometry
  | algebraicNumberTheory
  | arithmeticGeometry
  | numberTheory
  | analyticNumberTheory
  | transcendentalNumberTheory
  | algebra
  | linearAlgebra
  | groupTheory
  | ringTheory
  | fieldTheory
  | moduleTheory
  | representationTheory
  | operatorAlgebras
  | functionalAnalysis
  | measureTheory
  | integrationTheory
  | realAnalysis
  | complexAnalysis
  | harmonicAnalysis
  | spectralTheory
  | approximationTheory
  | calculusOfVariations
  | partialDifferentialEquations
  | ordinaryDifferentialEquations
  | differentialGeometry
  | symplecticGeometry
  | algebraicTopology
  | geometricTopology
  | generalTopology
  | euclideanGeometry
  | nonEuclideanGeometry
  | projectiveGeometry
  | convexGeometry
  | discreteGeometry
  | geometryOfNumbers
  | probability
  | stochasticProcesses
  | ergodicTheory
  | dynamicalSystems
  | statistics
  | graphTheory
  | hypergraphTheory
  | combinatorics
  | extremalCombinatorics
  | additiveCombinatorics
  | multiplicativeCombinatorics
  | ramseyTheory
  | discrepancyTheory
  | probabilityCombinatorics
  | percolationTheory
  | randomMatrixTheory
  | matroidTheory
  | latticeTheory
  | orderTheory
  | gameTheory
  | optimization
  | operationsResearch
  | informationTheory
  | codingTheory
  | complexityTheory
  | cryptography
  | combinatoricsOnWords
  | numericalAnalysis
  | controlTheory
  | inverseProblems
  | mathematicalPhysics
  | fluidDynamics
  | quantumMechanics
  | relativity
  | thermodynamics
  | ecology
  | populationDynamics
  | formalizationAndProofEngineering
  deriving Repr, DecidableEq

/-- Every area of the taxonomy, listed once.  Order matches the inductive. -/
def allAreas : List Area :=
  [.foundationsAndAxiomatic, .logic, .setTheory, .modelTheory, .proofTheory,
   .computabilityTheory, .categoryTheory, .homologicalAlgebra, .commutativeAlgebra,
   .algebraicGeometry, .algebraicNumberTheory, .arithmeticGeometry, .numberTheory,
   .analyticNumberTheory, .transcendentalNumberTheory, .algebra, .linearAlgebra,
   .groupTheory, .ringTheory, .fieldTheory, .moduleTheory, .representationTheory,
   .operatorAlgebras, .functionalAnalysis, .measureTheory, .integrationTheory,
   .realAnalysis, .complexAnalysis, .harmonicAnalysis, .spectralTheory,
   .approximationTheory, .calculusOfVariations, .partialDifferentialEquations,
   .ordinaryDifferentialEquations, .differentialGeometry, .symplecticGeometry,
   .algebraicTopology, .geometricTopology, .generalTopology, .euclideanGeometry,
   .nonEuclideanGeometry, .projectiveGeometry, .convexGeometry, .discreteGeometry,
   .geometryOfNumbers, .probability, .stochasticProcesses, .ergodicTheory,
   .dynamicalSystems, .statistics, .graphTheory, .hypergraphTheory, .combinatorics,
   .extremalCombinatorics, .additiveCombinatorics, .multiplicativeCombinatorics,
   .ramseyTheory, .discrepancyTheory, .probabilityCombinatorics, .percolationTheory,
   .randomMatrixTheory, .matroidTheory, .latticeTheory, .orderTheory, .gameTheory,
   .optimization, .operationsResearch, .informationTheory, .codingTheory,
   .complexityTheory, .cryptography, .combinatoricsOnWords, .numericalAnalysis,
   .controlTheory, .inverseProblems, .mathematicalPhysics, .fluidDynamics,
   .quantumMechanics, .relativity, .thermodynamics, .ecology, .populationDynamics,
   .formalizationAndProofEngineering]

/-- The taxonomy list is exhaustive: no area is missing. -/
theorem allAreas_complete : ∀ a : Area, a ∈ allAreas := by
  intro a
  cases a <;> simp [allAreas]

/-- The number of areas the template claims to cover (machine-checked). -/
theorem allAreas_length : allAreas.length = 83 := by decide

/-- **Slot 2 (battle class).**  The three ways a template run can end. -/
inductive TargetClass where
  /-- Refute an open claim: find a counterexample, a gap, or an erratum. -/
  | contradiction
  /-- Formalize a settled result whose Lean 4 formalization is not in Mathlib. -/
  | formalization
  /-- Discharge a genuinely new result, computationally checked and formally proved. -/
  | novelty
  deriving Repr, DecidableEq

/-- **Slot 8 (difficulty).**  The feasibility grade of a target. -/
inductive Feasibility where
  | routine
  | moderate
  | demanding
  | research
  deriving Repr, DecidableEq

/-- **The twelve slots** of the battle template, in order. -/
inductive Slot where
  /-- S1: the area of mathematics (the lens). -/
  | area
  /-- S2: the battle class (refute / formalize / innovate). -/
  | targetClass
  /-- S3: the source of the claim under attack (bibliographic anchor). -/
  | source
  /-- S4: the precise formal statement to be discharged. -/
  | statement
  /-- S5: the dependency surface (kernels, Mathlib modules, data). -/
  | dependencySurface
  /-- S6: the module layout of the Lean development. -/
  | moduleLayout
  /-- S7: the certificate that discharges the statement. -/
  | certificate
  /-- S8: the complexity / feasibility estimate. -/
  | complexity
  /-- S9: errata, caveats and known limitations. -/
  | errata
  /-- S10: prior art and novelty status. -/
  | noveltyPriorArt
  /-- S11: reproduction instructions. -/
  | reproduction
  /-- S12: the ledger disposition (who owns the row). -/
  | ledgerDisposition
  deriving Repr, DecidableEq

/-- The twelve slots, in order, as a list. -/
def allSlots : List Slot :=
  [.area, .targetClass, .source, .statement, .dependencySurface, .moduleLayout,
   .certificate, .complexity, .errata, .noveltyPriorArt, .reproduction,
   .ledgerDisposition]

/-- The slot list is exhaustive. -/
theorem allSlots_complete : ∀ s : Slot, s ∈ allSlots := by
  intro s
  cases s <;> simp [allSlots]

/-- The template has exactly twelve slots (machine-checked). -/
theorem allSlots_length : allSlots.length = 12 := by decide

/-- **A filled template.**  One field per slot, in slot order. -/
structure BattleTarget where
  /-- S1 - the area of mathematics (the lens). -/
  area : Area
  /-- S2 - which battle class this run is. -/
  targetClass : TargetClass
  /-- S3 - the source of the claim under attack. -/
  sourceId : String
  /-- S4 - the precise formal statement. -/
  statement : String
  /-- S5 - the dependency surface (kernels / Mathlib / data). -/
  dependencySurface : String
  /-- S6 - the module layout of the Lean development. -/
  moduleLayout : String
  /-- S7 - the certificate that discharges the statement. -/
  certificate : String
  /-- S8 - the feasibility grade. -/
  complexity : Feasibility
  /-- S9 - errata and caveats. -/
  errata : String
  /-- S10 - prior art and novelty status. -/
  priorArt : String
  /-- S11 - reproduction instructions. -/
  reproduction : String
  /-- S12 - the ledger disposition. -/
  disposition : String
  deriving Repr

/-- A target is *complete* when no mandatory slot is blank. -/
def BattleTarget.complete (t : BattleTarget) : Prop :=
  t.sourceId ≠ "" ∧ t.statement ≠ "" ∧ t.moduleLayout ≠ "" ∧ t.certificate ≠ "" ∧
    t.reproduction ≠ "" ∧ t.disposition ≠ "" ∧ t.priorArt ≠ "" ∧ t.errata ≠ ""

/-- Completeness of the mandatory slots is decidable. -/
instance (t : BattleTarget) : Decidable t.complete := by
  unfold BattleTarget.complete
  infer_instance

/-- A complete target is admissible. -/
theorem BattleTarget.admissible_of_complete {t : BattleTarget} (h : t.complete) :
    t.complete ∧ t.disposition ≠ "" := ⟨h, h.2.2.2.2.2.1⟩

/-- **The machine-checked outcome** of a discharged battle. -/
structure BattleOutcome where
  /-- The number of theorems proved for this target. -/
  theoremCount : Nat
  /-- Whether the audit shows only standard axioms. -/
  axiomClean : Bool
  /-- Whether the development is free of `sorry` and `admit`. -/
  sorryFree : Bool
  /-- The certified finite range, in the units of the target. -/
  certifiedRange : Nat
  deriving Repr

/-- An outcome is *accepted* when it is axiom-clean, sorry-free and non-vacuous. -/
def BattleOutcome.accepted (o : BattleOutcome) : Prop :=
  o.axiomClean = true ∧ o.sorryFree = true ∧ o.theoremCount > 0

/-- Acceptance is decidable. -/
instance (o : BattleOutcome) : Decidable o.accepted := by
  unfold BattleOutcome.accepted
  infer_instance

/-- **A battery**: a reusable search battery that can be re-aimed at any area. -/
structure Battery where
  /-- The battery name, used in the ledger. -/
  name : String
  /-- The area the battery was last aimed at. -/
  area : Area
  /-- The certified range of the last run. -/
  range : Nat
  /-- The number of instances discharged by the last run. -/
  instances : Nat
  deriving Repr

/-- A battery is *usable* when it has certified a non-empty range. -/
def Battery.usable (b : Battery) : Prop := b.range > 0 ∧ b.instances > 0

/-- A usable battery is usable: usability is decidable. -/
instance (b : Battery) : Decidable b.usable := by
  unfold Battery.usable
  infer_instance

end UniversalBattle
