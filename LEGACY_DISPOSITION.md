# Legacy corpus disposition

This release repairs the externally relevant issues by defining a narrow,
reviewable package. It does not assert that every theorem in the larger
historical corpus has been repaired.

During semantic triage, the following shapes were not carried into the
release:

- observation preservation that could become vacuous because compared systems
  used unrelated observation types;
- a relation named “weak bisimulation” despite having only direct,
  step-for-step transitions;
- a trace-projection-collapse statement whose assumptions made the intended
  application inconsistent or vacuous;
- “deceptive mismatch” examples whose observation type could not exhibit an
  observable mismatch;
- a bare architectural converse with an invalid quantifier move; and
- decorative certificate records that did not connect their fields to a
  substantive conclusion.

The release substitutes directly checkable premises and correspondingly
bounded conclusions. Archival proof holes, author-declared axioms,
unregistered targets, manifest-name mismatches, and package symlinks remain
properties of their archival trees; they are outside this package and are not
cited as release evidence.
