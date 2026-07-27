# Validation report

Date: 2026-07-27

## Release result

The exact six-module release passed a source-only, warning-as-error build and
its fail-closed theorem-trust gate.

| Gate | Result |
|---|---|
| Exact release Lean bytes copied into a fresh build root | PASS |
| Pre-build `.olean`, `.ilean`, `.o`, `.a`, `.so`, `.pyc`, and `.lake/build` count | 0 |
| Pinned toolchain | Lean 4.30.0-rc2, commit `3dc1a088b6d2d8eafe25a7cd7ec7b58d731bd7cc` |
| Manifest dependency closure | 9 Git repositories at exact commits |
| Mathlib binary cache used | No |
| Warning-as-error build from source | PASS, 514 jobs |
| Registered/default release modules | 6 of 6 |
| Fail-closed release verifier | PASS, 520 jobs after the clean build |
| Exported theorem declarations checked | 13 of 13 |
| Active `sorry`, `admit`, source `axiom`, or `unsafe` tokens in release Lean source | None |
| Unexpected theorem axioms | None |
| Release-source symlinks or local absolute dependency paths | None |

The clean build started at Unix epoch `1785177304`. Every release `.olean`
listed below has a later modification epoch, from `1785177417` through
`1785177423`.

## Exact Lean source bytes

| Source | SHA-256 |
|---|---|
| `AxiomCheck.lean` | `83d30c041b103143ef7524650dbfbccce47bf460f77d25f85d26c215d5694d90` |
| `Examples.lean` | `b7b063fababf915851a4e8c1629fcd93448c478ec42066e46c0a4655fe3e5289` |
| `ObservationObstruction.lean` | `87db3d0537f9d17ce0caa3b1a08b2d93fa88705cf4cd5d82c4d592074a0a689d` |
| `ReplayCore.lean` | `7335d928ea286415d12d7a48fb763bc8302864c9455019e90c22a274995da54f` |
| `StrongReplay.lean` | `44de63c668cab0aa6ed6e0ed16cfbea637c2785bc177870efc6ce610374d886e` |
| `UniversalBarrier.lean` | `49febb7c26151c2ed82ac67acb34ff7f3803c0d7fa77d8c08e231ae5f511e5a2` |

The bytes in the release root and the fresh build root matched before the
build.

## Observed compiled artifacts

These hashes identify the artifacts observed on the validation host; they are
not portability claims.

| Artifact | Modification epoch | SHA-256 |
|---|---:|---|
| `ReplayCore.olean` | 1785177417 | `e05555a57e5f098790b4df5016b274fc712c285b9f99d5d91c50e1c5be22877d` |
| `StrongReplay.olean` | 1785177419 | `0d39f93b64eeb63f6fe444ebfb64a124261ca1d5e57dec8bd67ca98e35079b1c` |
| `ObservationObstruction.olean` | 1785177419 | `5895cfb6a6030a9a8a80a485f4b0902f6b8eb2dfd9898aaddfc7f4dbcd94af45` |
| `UniversalBarrier.olean` | 1785177419 | `1d215a275a42836a5ea9952369ab4e401714a87703967e34631801a4c504eb4c` |
| `Examples.olean` | 1785177421 | `71ca7488eccb02845922bd34bd65b86772f0acab8345015452d1f48d426ffb30` |
| `AxiomCheck.olean` | 1785177423 | `34cec707456a00495c72767ebff80d957d7da61c92fe9c3dfab0a02188b90ad4` |

## Theorem-trust report

Four declarations do not depend on any axioms:

- `observation_mismatch_prevents_step_relation`
- `initially_covered_bisimulation_relates_every_trace_position`
- `strong_replay_implies_initially_covered_bisimulation`
- `strong_replay_language_included_in_initially_covered_bisimulation`

The exact observed matrix is recorded in
`validation/release_receipt.json`. Across all thirteen declarations, the only
reported axioms are:

- `propext`;
- `Classical.choice`; and
- `Quot.sound`.

No declaration depends on `sorryAx` or an authored axiom.

## Clean-build method

The release source was copied without `.lake` or Python caches. Each dependency
was then cloned with no checkout and no hardlinks from an existing local Git
object store, checked out detached at the exact manifest commit, verified
clean, and assigned its official upstream origin. This avoided reusing compiled
dependency output while also avoiding a network-download claim. No Mathlib
binary cache was downloaded or copied.

The primary build command was:

```sh
lake --no-cache --rehash --reconfigure --wfail build \
  +ReplayCore:olean \
  +StrongReplay:olean \
  +ObservationObstruction:olean \
  +UniversalBarrier:olean \
  +Examples:olean \
  +AxiomCheck:olean
```

Then:

```sh
lake env lean AxiomCheck.lean
PYTHONDONTWRITEBYTECODE=1 python3 scripts/verify_release.py
```

The release verifier independently checks the exact module and default-target
sets, toolchain, Lake requirement, manifest root and dependency commits,
absence of nested unregistered Lean sources, proof-hole tokens, symlinks, and
local path leakage. It parses the complete multiline axiom report and fails if
the theorem set or allowed axiom set changes.

## Failed pre-final probes

Two pre-final probes were rejected rather than counted as evidence:

1. a narrowed tactic import named a nonexistent module in the pinned
   toolchain; and
2. removing the broad tactic umbrella exposed an undeclared direct dependency
   on `Mathlib.Data.Nat.Find`.

The final source imports the Lean omega tactic and `Mathlib.Data.Nat.Find`
directly. The clean result above was produced only after those fixes, from
another zero-artifact build root.

This report validates this formal package only. It does not assert runtime
correspondence or validate the historical Lean corpus.
