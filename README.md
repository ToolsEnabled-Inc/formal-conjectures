# A sharpness construction for Erdős problem 83

The theorem constructs a family of subsets of size 2n of a set of size 4n.
Each pair has at least two common elements. Choose the subsets with more than
n points in a fixed half of the ground set. Complementation pairs the two
strict sides, and counting the tied subsets gives the exact size.
This proves the construction asserted by the extremal variant. The general
optimal upper bound is a separate assertion.

TESI produced the Lean proof and HALO checked the original against the
[Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/83.lean).
The [original Lean source](https://github.com/ToolsEnabled-Inc/formal-conjectures/blob/9a3f51f99a23aa0ff8bfd6d96c944d47a65352cf/HaloProofs/erdos83_extremal.lean)
is preserved. This standalone project targets Lean 4.36.0.
Run `lake exe cache get` followed by `lake build Solution`.
The comparator uses the reference statement in Challenge.lean and the proof in Solution.lean.
