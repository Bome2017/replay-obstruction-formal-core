# Claim boundaries

## Exact formal scope

`TraceStructure Observation` gives each system a state type, transition
relation, initial-state set, and observation function into one shared
`Observation` type.

`StepBisimulation process verifier` is a strong, one-transition-for-one-
transition bisimulation that preserves observations. It is not weak,
stuttering, branching, probabilistic, or approximate bisimulation.

`InitiallyCoveredBisimulation process verifier` requires one such relation and
requires every process initial state to have a related verifier initial state.
It does not require every verifier initial state to be related.

`BisimulationCoversPrefix` says that one bisimulation relation relates each
process state in the selected finite prefix to some verifier state. It does not
store an explicit verifier trace, require the selected verifier states to form
one coherent execution, or require those selected states to be reachable from
a verifier initial state. Consequently, `maxCoveredPrefixDepth` is a finite
relation-coverage measure, not a maximum replay-run length.

`NoObservationMatchingSuccessor` is a deliberately strong local premise: for
every verifier state with the current process observation, no immediate
verifier successor has the next process observation.

## Empty and vacuous cases

The definitions retain their standard logical empty cases:

- `InitiallyCoveredBisimulation` imposes no initial-coverage obligation when
  the process initial set is empty;
- `ValidTrace` has no transition obligation for traces of length zero or one;
- `TraceFromInitial` is vacuous for the empty trace;
- the pointwise language predicates are vacuous for an empty language; and
- `NoObservationMatchingSuccessor.noMatchingSuccessor` can hold vacuously when
  no verifier state has the current process observation.

The finite Boolean example is nonempty and nonvacuous: its process trace has
two positions, its head is initial, it contains a concrete process step, and
the verifier has a state with the current observation.

## What the theorems do not establish

This package does not prove:

- correspondence to TrackB, ReplayGuard, Evidence-to-Action, or any Python,
  JSON, SAT, SMT, or agent runtime;
- that a real evaluator accepts unsupported conclusions;
- deception, brittleness, safety, compliance, or evidentiary sufficiency in
  any deployed system;
- global trace-language inequivalence from arbitrary empirical data;
- decidability or executable checking of the abstract predicates;
- a complexity-class result;
- compiler, kernel, Mathlib, operating-system, or hardware correctness; or
- production certification.

Any empirical or runtime application needs a separately reviewed
correspondence layer connecting concrete inputs and transitions to these
abstract definitions.

## Trusted boundary

The trusted boundary includes Lean 4, its kernel/compiler/runtime, Mathlib and
its dependency closure, the pinned source retrieval mechanism, and the
operating system. `AxiomCheck.lean` reports theorem dependencies; absence of
unexpected axioms is not a proof that the trusted implementation stack is
error-free.
