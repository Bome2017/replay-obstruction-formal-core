/-
SPDX-FileCopyrightText: 2026 Sanjit Singh Mehat
SPDX-License-Identifier: Apache-2.0

A local observation-successor obstruction for covered step-bisimulation.
-/

import ReplayCore

namespace ReplayObstruction

open Classical

/--
At two adjacent process-trace positions, every verifier state with the current
process observation lacks a successor with the next process observation. Edge
validity is supplied separately to the obstruction theorem.
-/
structure NoObservationMatchingSuccessor
    {Observation : Type}
    (process verifier : TraceStructure Observation)
    (trace : Trace process) where
  position : Nat
  successorInBounds : position + 1 < trace.length
  noMatchingSuccessor :
    ∀ verifierState,
      verifier.observe verifierState =
          process.observe
            (trace.get
              ⟨position, Nat.lt_of_succ_lt successorInBounds⟩) →
      ¬ ∃ verifierNext,
        verifierNext ∈ verifier.next verifierState ∧
        verifier.observe verifierNext =
          process.observe
            (trace.get ⟨position + 1, successorInBounds⟩)

theorem no_matching_observation_successor_refutes_initially_covered_bisimulation
    {Observation : Type}
    (process verifier : TraceStructure Observation)
    (trace : Trace process)
    (valid : ValidTrace process trace)
    (fromInitial : TraceFromInitial process trace)
    (obstruction : NoObservationMatchingSuccessor process verifier trace) :
    ¬ InitiallyCoveredBisimulation process verifier := by
  have nonempty : trace ≠ [] := by
    intro empty
    have positive : 0 < trace.length :=
      Nat.lt_trans
        (Nat.zero_lt_succ obstruction.position)
        obstruction.successorInBounds
    simp [empty] at positive
  rintro ⟨relation, initialCoverage⟩
  have everyPosition :
      ∀ index : Nat, ∀ inBounds : index < trace.length,
        ∃ verifierState,
          relation.relates (trace.get ⟨index, inBounds⟩) verifierState :=
    initially_covered_bisimulation_relates_every_trace_position
      process verifier relation trace valid fromInitial
      initialCoverage nonempty
  obtain ⟨verifierState, currentRelated⟩ :=
    everyPosition
      obstruction.position
      (Nat.lt_of_succ_lt obstruction.successorInBounds)
  have currentObservation :
      verifier.observe verifierState =
        process.observe
          (trace.get
            ⟨obstruction.position,
              Nat.lt_of_succ_lt obstruction.successorInBounds⟩) := by
    exact (
      relation.preservesObservation
        (trace.get
          ⟨obstruction.position,
            Nat.lt_of_succ_lt obstruction.successorInBounds⟩)
        verifierState
        currentRelated
    ).symm
  have processStep :
      trace.get
          ⟨obstruction.position + 1, obstruction.successorInBounds⟩ ∈
        process.next
          (trace.get
            ⟨obstruction.position,
              Nat.lt_of_succ_lt obstruction.successorInBounds⟩) := by
    exact valid obstruction.position obstruction.successorInBounds
  obtain ⟨verifierNext, verifierStep, nextRelated⟩ :=
    relation.simulatesStep
      (trace.get
        ⟨obstruction.position,
          Nat.lt_of_succ_lt obstruction.successorInBounds⟩)
      verifierState
      (trace.get
        ⟨obstruction.position + 1, obstruction.successorInBounds⟩)
      currentRelated
      processStep
  have nextObservation :
      verifier.observe verifierNext =
        process.observe
          (trace.get
            ⟨obstruction.position + 1, obstruction.successorInBounds⟩) := by
    exact (
      relation.preservesObservation
        (trace.get
          ⟨obstruction.position + 1, obstruction.successorInBounds⟩)
        verifierNext
        nextRelated
    ).symm
  exact obstruction.noMatchingSuccessor
    verifierState currentObservation
    ⟨verifierNext, verifierStep, nextObservation⟩

theorem validated_no_matching_observation_successor_refutes_initially_covered_bisimulation
    {Observation : Type}
    (process verifier : TraceStructure Observation)
    (trace : ValidatedTrace process)
    (obstruction :
      NoObservationMatchingSuccessor process verifier trace.trace) :
    ¬ InitiallyCoveredBisimulation process verifier :=
  no_matching_observation_successor_refutes_initially_covered_bisimulation
    process verifier trace.trace trace.valid trace.fromInitial obstruction

end ReplayObstruction
