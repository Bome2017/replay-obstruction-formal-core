# Replay Obstruction Formal Core

Local obstruction lemmas for observation-preserving, step-for-step
bisimulation and bounded trace-prefix coverage.

Copyright 2026 Sanjit Singh Mehat. Licensed under Apache License 2.0.

## What is proved

The package formalizes transition systems with a shared observation type and
proves:

- a relation preserving observations cannot relate states with different
  observations;
- an initially covered step-bisimulation relates every position of a nonempty
  valid finite process trace whose head is initial;
- therefore such a bisimulation gives full prefix coverage;
- a strict prefix-depth gap refutes initially covered step-bisimulation;
- a concrete edge with no observation-matching verifier successor is a local
  obstruction to initially covered step-bisimulation;
- a strong embedding satisfying the stated forward, reverse, initial, and
  observation conditions implies initially covered step-bisimulation; and
- a finite Boolean-observation example satisfies both obstruction routes.

The exact definitions matter. `StepBisimulation` is strong and step-for-step:
this package has no silent transitions and makes no weak-bisimulation claim.
`BisimulationCoversPrefix` records related states, not an explicit coherent
verifier execution. See [CLAIM_BOUNDARIES.md](CLAIM_BOUNDARIES.md).

## Source map

| File | Role |
|---|---|
| `ReplayCore.lean` | Transition systems, step-bisimulation, validated traces, prefix coverage, and gap theorems |
| `StrongReplay.lean` | Strong embedding implication and pointwise language corollary |
| `ObservationObstruction.lean` | Observation-successor obstruction |
| `UniversalBarrier.lean` | Depth-one gap from a uniformly unmatched initial process state |
| `Examples.lean` | Finite worked example |
| `AxiomCheck.lean` | Exported-theorem axiom report |

All six Lean files are registered default Lake targets.

## Reproduce

Prerequisites are Git and `elan`. The pinned toolchain is
`leanprover/lean4:v4.30.0-rc2`.

From a source-only checkout:

```sh
lake update
python3 scripts/verify_release.py
```

`lake update` obtains the exact dependency revisions recorded in
`lake-manifest.json`. The release verifier checks the manifest, source
boundary, theorem set, proof-trust report, and a warning-as-error build.

The independent clean-build procedure and observed theorem dependencies are in
[VALIDATION_REPORT.md](VALIDATION_REPORT.md).

## Authorship and provenance

The system ideas, release direction, and authored materials are attributed to
Sanjit Singh Mehat. Claude, Codex, and other LLM systems assisted as tools.
The release record is in
[RIGHTS_AND_PROVENANCE.md](RIGHTS_AND_PROVENANCE.md).
