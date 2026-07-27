# Rights and provenance

## Authorship and release authorization

Sanjit Singh Mehat states that the system ideas and authored project materials
are his work, developed under his direction through his prompting and design
process with LLM assistance. He authorized this release and is named as its
copyright holder.

LLM systems, including Claude and Codex, assisted with drafting,
implementation, proof repair, and audit work. They are acknowledged as tools,
not authors or rights holders. Sanjit Singh Mehat selected the problem,
provided and directed the source material, set the release scope, reviewed the
claims, and authorized the Apache-2.0 license.

## Release construction

This package is a curated and substantially rewritten formal core. It was
informed by these author-controlled local source snapshots:

| Historical source | SHA-256 |
|---|---|
| `proposed_extensions/RsvtCore.lean` | `a6a6be515ed0fc747983066b9e01b8fc3609afc2d12c39ae5e754670eb1a651f` |
| `proposed_extensions/DeceptiveBridge.lean` | `a5941ca14acf6c8364e0e5808d8585ef5795e44aa5a0fa357866526828b630b0` |
| `proposed_extensions/ArchitecturalBarrierConstructive.lean` | `0f0a46c965db2545f3b1ddfd6cd962795be2ab7e6fa9471e66ace89a99066448` |

The table identifies reviewed inputs; it does not import, vendor, or relicense
those historical files. The release changes the model and theorem surface,
including use of a shared observation type, strong step-bisimulation naming,
finite relation-coverage terminology, and corrected obstruction premises.

## Excluded material

This release does not include:

- historical `.lake` output, package caches, or absolute package symlinks;
- loose or unregistered Lean files from archival trees;
- archival files containing proof holes or author-declared axioms;
- SAT, CNF, RCV, complexity, or runtime-correspondence theorem families; or
- theorem statements rejected during semantic review as vacuous,
  inconsistent, mislabeled, or insufficiently connected to their conclusions.

## License scope

Unless a file says otherwise, the authored Lean source, validation code, and
documentation in this package are licensed under Apache License 2.0.
Third-party dependencies are not included in the source package and retain
their upstream licenses.
