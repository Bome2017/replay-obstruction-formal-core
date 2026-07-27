/-
SPDX-FileCopyrightText: 2026 Sanjit Singh Mehat
SPDX-License-Identifier: Apache-2.0

Finite examples for the exported obstruction theorems.
-/

import ObservationObstruction
import UniversalBarrier
import Lean.Elab.Tactic.Omega

namespace ReplayObstruction.Examples

inductive ProcessState where
  | start
  | finish
  deriving DecidableEq

inductive VerifierState where
  | only
  deriving DecidableEq

def process : TraceStructure Bool where
  State := ProcessState
  next := fun state =>
    match state with
    | ProcessState.start => {ProcessState.finish}
    | ProcessState.finish => ∅
  initial := {ProcessState.start}
  observe := fun state =>
    match state with
    | ProcessState.start => false
    | ProcessState.finish => true

def verifier : TraceStructure Bool where
  State := VerifierState
  next := fun _ => {VerifierState.only}
  initial := {VerifierState.only}
  observe := fun _ => false

def obstruction :
    NoObservationMatchingSuccessor
      process verifier [ProcessState.start, ProcessState.finish] := {
  position := 0
  successorInBounds := by simp
  noMatchingSuccessor := by
    rintro verifierState _currentObservation
      ⟨verifierNext, _verifierStep, nextObservation⟩
    cases verifierState
    cases verifierNext
    simp [process, verifier] at nextObservation
}

theorem toy_trace_has_no_initially_covered_bisimulation :
    ¬ InitiallyCoveredBisimulation process verifier := by
  refine no_matching_observation_successor_refutes_initially_covered_bisimulation
    process verifier [ProcessState.start, ProcessState.finish]
    ?_ ?_ obstruction
  · intro index nextInBounds
    simp only [List.length_cons, List.length_nil] at nextInBounds
    have indexZero : index = 0 := by omega
    subst indexZero
    show ProcessState.finish ∈ process.next ProcessState.start
    show ProcessState.finish ∈ ({ProcessState.finish} : Set ProcessState)
    rfl
  · intro _
    show ProcessState.start ∈ process.initial
    show ProcessState.start ∈ ({ProcessState.start} : Set ProcessState)
    rfl

theorem toy_initial_is_unmatched :
    ∀ relation : StepBisimulation process verifier,
    ∀ verifierState,
      ¬ relation.relates ProcessState.start verifierState := by
  intro relation verifierState related
  have processStep :
      ProcessState.finish ∈ process.next ProcessState.start := by
    rfl
  have nextRelated :=
    (relation.simulatesStep
      ProcessState.start verifierState ProcessState.finish
      related processStep)
  obtain ⟨verifierNext, _verifierStep, finishRelated⟩ := nextRelated
  have observationEquality :=
    relation.preservesObservation
      ProcessState.finish verifierNext finishRelated
  cases verifierNext
  simp [process, verifier] at observationEquality

theorem toy_prefix_depth_gap :
    PrefixDepthGap process verifier :=
  unmatched_initial_state_yields_depth_one_gap
    process verifier ProcessState.start (by rfl)
    toy_initial_is_unmatched

end ReplayObstruction.Examples
