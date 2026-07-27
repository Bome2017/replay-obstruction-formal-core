/-
SPDX-FileCopyrightText: 2026 Sanjit Singh Mehat
SPDX-License-Identifier: Apache-2.0

Depth-one gap from a fixed initial state that no step-bisimulation can relate.
-/

import ReplayCore
import Lean.Elab.Tactic.Omega

namespace ReplayObstruction

open Classical

theorem unmatched_initial_state_yields_depth_one_gap
    {Observation : Type}
    (process verifier : TraceStructure Observation)
    (initialState : process.State)
    (isInitial : initialState ∈ process.initial)
    (unmatched :
      ∀ relation : StepBisimulation process verifier,
      ∀ verifierState,
        ¬ relation.relates initialState verifierState) :
    PrefixDepthGap process verifier := by
  let witness : ValidatedTrace process := {
    trace := [initialState]
    valid := by
      intro index nextInBounds
      simp [List.length] at nextInBounds
    fromInitial := by
      intro _
      show initialState ∈ process.initial
      exact isInitial
  }
  refine ⟨witness, ?_⟩
  show maxCoveredPrefixDepth process verifier [initialState] < 1
  have depthOneImpossible :
      ¬ BisimulationCoversPrefix process verifier [initialState] 1 := by
    rintro ⟨_withinTrace, relation, coverage⟩
    obtain ⟨verifierState, related⟩ := coverage 0 (by omega)
    exact unmatched relation verifierState related
  have depthZero :
      maxCoveredPrefixDepth process verifier [initialState] = 0 := by
    unfold maxCoveredPrefixDepth
    simp [Nat.findGreatest, depthOneImpossible]
  omega

end ReplayObstruction
