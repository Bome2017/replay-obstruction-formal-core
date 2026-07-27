/-
SPDX-FileCopyrightText: 2026 Sanjit Singh Mehat
SPDX-License-Identifier: Apache-2.0

Strong embedding replay implies step-bisimulation replay.
-/

import ReplayCore

namespace ReplayObstruction

def StrongReplay
    {Observation : Type}
    (process verifier : TraceStructure Observation) : Prop :=
  ∃ embedding : process.State → verifier.State,
    Function.Injective embedding ∧
    (∀ state, embedding state ∈ verifier.initial ↔ state ∈ process.initial) ∧
    (∀ state nextState,
      nextState ∈ process.next state ↔
        embedding nextState ∈ verifier.next (embedding state)) ∧
    (∀ state verifierNext,
      verifierNext ∈ verifier.next (embedding state) →
        ∃ processNext,
          processNext ∈ process.next state ∧
          embedding processNext = verifierNext) ∧
    (∀ state,
      process.observe state = verifier.observe (embedding state))

theorem strong_replay_implies_initially_covered_bisimulation
    {Observation : Type}
    (process verifier : TraceStructure Observation)
    (strong : StrongReplay process verifier) :
    InitiallyCoveredBisimulation process verifier := by
  obtain ⟨embedding, _injective, initial, forward, reverse, observation⟩ :=
    strong
  refine ⟨{
    relates := fun processState verifierState =>
      embedding processState = verifierState
    preservesObservation := by
      intro processState verifierState related
      subst related
      exact observation processState
    simulatesStep := by
      intro processState verifierState processNext related processStep
      refine ⟨embedding processNext, ?_, rfl⟩
      rw [← related]
      exact (forward processState processNext).mp processStep
    simulatesStepReverse := by
      intro processState verifierState verifierNext related verifierStep
      rw [← related] at verifierStep
      obtain ⟨processNext, processStep, mapped⟩ :=
        reverse processState verifierNext verifierStep
      exact ⟨processNext, processStep, mapped⟩
  }, ?_⟩
  intro processInitial processInitialMember
  refine ⟨embedding processInitial, ?_, rfl⟩
  exact (initial processInitial).mpr processInitialMember

abbrev Language (input : Type) := Set input

def InInitiallyCoveredBisimulation
    {input Observation : Type}
    (language : Language input)
    (process verifier : input → TraceStructure Observation) : Prop :=
  ∀ item ∈ language,
    InitiallyCoveredBisimulation (process item) (verifier item)

def InStrongReplay
    {input Observation : Type}
    (language : Language input)
    (process verifier : input → TraceStructure Observation) : Prop :=
  ∀ item ∈ language, StrongReplay (process item) (verifier item)

theorem strong_replay_language_included_in_initially_covered_bisimulation
    {input Observation : Type}
    (language : Language input)
    (process verifier : input → TraceStructure Observation)
    (strong : InStrongReplay language process verifier) :
    InInitiallyCoveredBisimulation language process verifier := by
  intro item member
  exact strong_replay_implies_initially_covered_bisimulation
    (process item) (verifier item) (strong item member)

end ReplayObstruction
