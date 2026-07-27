/-
SPDX-FileCopyrightText: 2026 Sanjit Singh Mehat
SPDX-License-Identifier: Apache-2.0

Core finite-trace step-bisimulation and prefix-coverage definitions.
-/

import Mathlib.Data.Set.Basic
import Mathlib.Data.List.Basic
import Mathlib.Logic.Relation
import Mathlib.Order.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Fin.Basic

namespace ReplayObstruction

open scoped Classical

/--
A transition system whose states expose values in one explicit observation
type. Comparing two systems requires the same `Observation` parameter, so the
observation-preservation obligation cannot disappear through a type mismatch.
-/
structure TraceStructure (Observation : Type) where
  State : Type
  next : State → Set State
  initial : Set State
  observe : State → Observation

abbrev Trace {Observation : Type} (system : TraceStructure Observation) :=
  List system.State

structure StepSimulation
    {Observation : Type}
    (process verifier : TraceStructure Observation) where
  relates : process.State → verifier.State → Prop
  preservesObservation :
    ∀ processState verifierState,
      relates processState verifierState →
      process.observe processState = verifier.observe verifierState
  simulatesStep :
    ∀ processState verifierState processNext,
      relates processState verifierState →
      processNext ∈ process.next processState →
      ∃ verifierNext,
        verifierNext ∈ verifier.next verifierState ∧
        relates processNext verifierNext

/--
Strong, step-for-step bisimulation. No silent-transition closure is modeled,
so this is intentionally not called weak bisimulation.
-/
structure StepBisimulation
    {Observation : Type}
    (process verifier : TraceStructure Observation)
    extends StepSimulation process verifier where
  simulatesStepReverse :
    ∀ processState verifierState verifierNext,
      relates processState verifierState →
      verifierNext ∈ verifier.next verifierState →
      ∃ processNext,
        processNext ∈ process.next processState ∧
        relates processNext verifierNext

theorem observation_mismatch_prevents_step_relation
    {Observation : Type}
    {process verifier : TraceStructure Observation}
    (relation : StepBisimulation process verifier)
    (processState : process.State)
    (verifierState : verifier.State)
    (mismatch :
      process.observe processState ≠ verifier.observe verifierState) :
    ¬ relation.relates processState verifierState := by
  intro related
  exact mismatch
    (relation.preservesObservation processState verifierState related)

/--
The verifier step-replays the process when one step-bisimulation covers every
process initial state by a verifier initial state.
-/
def InitiallyCoveredBisimulation
    {Observation : Type}
    (process verifier : TraceStructure Observation) : Prop :=
  ∃ relation : StepBisimulation process verifier,
    ∀ processInitial ∈ process.initial,
      ∃ verifierInitial ∈ verifier.initial,
        relation.relates processInitial verifierInitial

def ValidTrace
    {Observation : Type}
    (system : TraceStructure Observation)
    (trace : Trace system) : Prop :=
  ∀ index : Nat, ∀ nextInBounds : index + 1 < trace.length,
    trace.get ⟨index + 1, nextInBounds⟩ ∈
      system.next (trace.get ⟨index, Nat.lt_of_succ_lt nextInBounds⟩)

def TraceFromInitial
    {Observation : Type}
    (system : TraceStructure Observation)
    (trace : Trace system) : Prop :=
  ∀ nonempty : trace ≠ [],
    trace.get ⟨0, by cases trace; contradiction; exact Nat.zero_lt_succ _⟩ ∈
      system.initial

structure ValidatedTrace
    {Observation : Type}
    (system : TraceStructure Observation) where
  trace : Trace system
  valid : ValidTrace system trace
  fromInitial : TraceFromInitial system trace

def BisimulationCoversPrefix
    {Observation : Type}
    (process verifier : TraceStructure Observation)
    (trace : Trace process)
    (depth : Nat) : Prop :=
  ∃ withinTrace : depth ≤ trace.length,
  ∃ relation : StepBisimulation process verifier,
    ∀ index : Nat, ∀ indexInDepth : index < depth,
      ∃ verifierState,
        relation.relates
          (trace.get ⟨index, Nat.lt_of_lt_of_le indexInDepth withinTrace⟩)
          verifierState

noncomputable def maxCoveredPrefixDepth
    {Observation : Type}
    (process verifier : TraceStructure Observation)
    (trace : Trace process) : Nat :=
  Nat.findGreatest
    (fun depth => BisimulationCoversPrefix process verifier trace depth)
    trace.length

lemma initially_covered_bisimulation_relates_every_trace_position
    {Observation : Type}
    (process verifier : TraceStructure Observation)
    (relation : StepBisimulation process verifier)
    (trace : Trace process)
    (valid : ValidTrace process trace)
    (fromInitial : TraceFromInitial process trace)
    (initialCoverage :
      ∀ processInitial ∈ process.initial,
        ∃ verifierInitial ∈ verifier.initial,
          relation.relates processInitial verifierInitial)
    (nonempty : trace ≠ []) :
    ∀ index : Nat, ∀ inBounds : index < trace.length,
      ∃ verifierState,
        relation.relates (trace.get ⟨index, inBounds⟩) verifierState := by
  intro index inBounds
  induction index with
  | zero =>
      have headInitial : trace.get ⟨0, inBounds⟩ ∈ process.initial := by
        exact fromInitial nonempty
      obtain ⟨verifierInitial, _, related⟩ :=
        initialCoverage (trace.get ⟨0, inBounds⟩) headInitial
      exact ⟨verifierInitial, related⟩
  | succ prior inductionHypothesis =>
      have priorInBounds : prior < trace.length :=
        Nat.lt_of_succ_lt inBounds
      obtain ⟨verifierPrior, priorRelated⟩ :=
        inductionHypothesis priorInBounds
      have processStep :
          trace.get ⟨prior + 1, inBounds⟩ ∈
            process.next (trace.get ⟨prior, priorInBounds⟩) := by
        exact valid prior inBounds
      obtain ⟨verifierNext, _, nextRelated⟩ :=
        relation.simulatesStep
          (trace.get ⟨prior, priorInBounds⟩)
          verifierPrior
          (trace.get ⟨prior + 1, inBounds⟩)
          priorRelated
          processStep
      exact ⟨verifierNext, nextRelated⟩

theorem initially_covered_bisimulation_has_full_prefix_depth
    {Observation : Type}
    (process verifier : TraceStructure Observation)
    (trace : Trace process)
    (replay : InitiallyCoveredBisimulation process verifier)
    (valid : ValidTrace process trace)
    (fromInitial : TraceFromInitial process trace) :
    maxCoveredPrefixDepth process verifier trace = trace.length := by
  by_cases empty : trace = []
  · simp [maxCoveredPrefixDepth, empty]
  · obtain ⟨relation, initialCoverage⟩ := replay
    have fullDepth :
        BisimulationCoversPrefix process verifier trace trace.length := by
      refine ⟨Nat.le_refl _, relation, ?_⟩
      intro index inBounds
      exact initially_covered_bisimulation_relates_every_trace_position
        process verifier relation trace valid fromInitial
        initialCoverage empty index inBounds
    apply Nat.le_antisymm
    · exact Nat.findGreatest_le trace.length
    · exact Nat.le_findGreatest (Nat.le_refl _) fullDepth

theorem validated_prefix_depth_gap_refutes_initially_covered_bisimulation
    {Observation : Type}
    (process verifier : TraceStructure Observation)
    (trace : ValidatedTrace process)
    (gap :
      maxCoveredPrefixDepth process verifier trace.trace < trace.trace.length) :
    ¬ InitiallyCoveredBisimulation process verifier := by
  intro replay
  have fullDepth :=
    initially_covered_bisimulation_has_full_prefix_depth
      process verifier trace.trace replay trace.valid trace.fromInitial
  rw [fullDepth] at gap
  exact Nat.lt_irrefl _ gap

def PrefixDepthGap
    {Observation : Type}
    (process verifier : TraceStructure Observation) : Prop :=
  ∃ witness : ValidatedTrace process,
    maxCoveredPrefixDepth process verifier witness.trace <
      witness.trace.length

theorem prefix_depth_gap_refutes_initially_covered_bisimulation
    {Observation : Type}
    {process verifier : TraceStructure Observation}
    (certificate : PrefixDepthGap process verifier) :
    ¬ InitiallyCoveredBisimulation process verifier := by
  obtain ⟨witness, gap⟩ := certificate
  exact validated_prefix_depth_gap_refutes_initially_covered_bisimulation
    process verifier witness gap

end ReplayObstruction
