# Statement and verification audit

[Proof guide](NOTE.md) · [Printed statements and dependencies](verification/check.txt#L109) · [Search and comparison](PRIORITY.md)

## Conventions checked against the papers

* [`Good`](Boundary/Basic.lean#L15) requires symmetry and at least one equal pair of edge colours on every triple. Repetitions in the triple add no restrictions. Loops and values outside the finite vertex set do not enter the counts. Vertices and colours have natural-number labels. This allows arbitrarily many labels, with finite support on each complete graph. Results on orders use $n\ge1$.
* `mass c s i` counts ordered pairs of **distinct** vertices of colour $i$. Thus each undirected edge is counted twice. All comparisons are coordinatewise including unused labels. `palette` counts positive coordinates. In `nineMass` the labels $0,1,7,6,10,5,9$ have masses $34,20,6,4,4,2,2$ respectively, all others zero. Their order in the paper presentation is immaterial.
* [`Binary`](Boundary/Binary.lean#L9) acts on an actual edge colouring. Every join has two nonempty disjoint children and one cross colour in both orientations. [`Model`](Boundary/Model.lean#L11) instead describes exact total counts on a binary tree. [`Run`](Boundary/Algorithm.lean#L13) describes successful searches, with a multiset of component sizes and an exact vector of unspent directed counts. Equality with the next budget plus the charge enforces affordability. In `Run true` a largest block is required. In `Run false` the choice is unrestricted. Both children are positive. Ordering them by size removes an irrelevant choice of orientation. No assumption of a fixed greedy choice of colour or cut size is made.
* [`CompleteAt`](Boundary/Witness.lean#L13) quantifies over all Gallai inputs of that order and asks for a possibly different binary colouring on the same set. `Gap n k` requires exactly $k$ used colours and forbids a matching binary colouring even on another labelled set of order $n$. [`Plan`](Boundary/Plan.lean) records substitution at homogeneous sets. Its index counts exceptional prime four-vertex pieces in the given derivation. It is used together with `Good`. No general sufficiency of `Plan` alone is claimed.
* [`load`](Boundary/Model.lean#L7) includes every internal directed mass plus the directed cross masses weighted by $w_x w_y$. All vertex weights in the repair statement are positive. An internal load must have a binary model. No disjointness of its colours from those of another load or of the quotient is assumed.
* [`Profile`](Boundary/Profile.lean) relaxes the constraints for colours other than the two distinguished ones. Only a necessary condition on binary constructions is used. [`NonFactor`](Boundary/Arithmetic.lean#L6) rules out every product $xy$ with $x+y\le n$, including zero. `MissRoot` uses equality $x+y=n$. `Avoids` only tests positive sides and uses doubled counts.

## Claim index

All names below are in namespace `Boundary`. Every row is checked by the linked proof modules. Exact quantifiers and individual axiom lists appear together in the [transcript](verification/check.txt#L198-L384). The literature comparison is separate.

| Mathematical statement | Lean declarations |
|---|---|
| Completeness exactly through eight vertices, for all colour counts | [`boundary`](Boundary.lean#L43) |
| Both exact-budget procedures have that same boundary | [`algorithm_boundary`](Boundary.lean#L71), [`schedule_iff`](Boundary/Algorithm.lean#L147) |
| A gap with $n-2$ used colours exists exactly from nine onward, and no gap has more colours at those orders | [`threshold`](Boundary.lean#L53), [`sharp_palette`](Boundary.lean#L10) |
| A single distribution forces every Gallai realization to have no monochromatic cut and to need an exceptional piece | [`forced_robust`](Boundary.lean#L25), [`no_cut`](Boundary/Root.lean), [`one_exception`](Boundary/Witness.lean#L27) |
| The explicit order-nine colouring and vector, failed searches and forced absence of a cut | [`nine_data`](Boundary/Family.lean#L214), [`nine`](Boundary/Nine.lean), [`first_witness`](Boundary/Witness.lean#L59), [`first_forces` and `first_irreducible`](Boundary.lean#L60) |
| General four-part construction, arithmetic choices for every $n\ge10$, witnesses for every $n\ge9$ | [`family`](Boundary/Family.lean#L196), [`templates`](Boundary/Arithmetic.lean#L119), [`witnesses`](Boundary/Witness.lean#L102) |
| Two-colour multiplicity count and two obstruction criteria | [`extract`](Boundary/Counting.lean), [`blocked_profile`](Boundary/Obstruction.lean), [`obstruction`](Boundary/Witness.lean#L47) |
| Weighted repair at total weight at most eight, and the unit-weight case | [`weighted_small`, `small_model`](Boundary/Small.lean) |
| Arbitrary two cross quotas with the correct sum on at least five positive blocks of total weight at most eight | [`many`](Boundary/Many.lean), [`totals`](Boundary/Totals.lean) |
| Complementary path repair on four positive blocks and the small prime case | [`repair`](Boundary/Repair.lean), [`small_prime`](Boundary/Path.lean) |
| Conservation under compression | [`sum_splice`, `load_splice`](Boundary/Weights.lean) |
| Palette bound, near-extremal substitution structure, binary maximal colourings | [`color_bound`, `structural`](Boundary/Structural.lean), [`binary_of_zero`](Boundary/Binary.lean), [`full_palette`](Boundary/Witness.lean#L22) |
| Prime components see every used colour, have at most two colours and obey the local count, with a path description at small deficit | [`prime_sees`, `prime_two`](Boundary/Gallai.lean), [`prime_density`, `noSmallPalette`, `primitive`, `primitive_p4`](Boundary/Primitive.lean) |
| Realizing a model on any correctly sized set and reading a binary colouring as a model | [`Binary.good`, `to_model`, `realize`](Boundary/Realize.lean), [`Binary.nonempty`](Boundary/Binary.lean) |
| Support, restriction and cut accounting | [`mem_palette`, `Good.restrict`](Boundary/Basic.lean), [`mem_iff_mass`, `mass_union`](Boundary/Counting.lean) |

## Verification

On 12 December 2026 the sources were copied into a fresh directory with only the external package cache reused. No local compiled module was supplied. The [record](verification/check.txt) includes the exact commands, exit codes, dependency revisions, tool versions, successful builds, statement and axiom output, kernel replay and SHA-256 digests.

* [`verify.py`](verify.py) checks all eight pinned Git revisions and rejects tracked dependency modifications, checks the Lean version, looks for bypass constructs in the project proofs and matches the public theorem list to the audit. The text scan is supplementary.
* Lake built 24 mathematical modules with warnings treated as errors. The bounded tests use kernel reduction. There is no native evaluation proof oracle. Some definitions use `noncomputable` to avoid generating executable compiler helpers. Their definition bodies and all proof terms still face kernel checks.
* [`Audit.lean`](Audit.lean) prints 45 public theorem signatures and their individual axiom lists. The transitive audit traverses all 654 distinct local declarations, including private lemmas and generated declarations. It rejects any axiom outside `propext`, `Classical.choice` and `Quot.sound`. The union is exactly those three.
* [`Replay.lean`](Replay.lean) imports the external dependencies in a fresh Lean environment and replays the local declarations. Local axioms, unsafe and partial constants cause failure. The replay saw 655 entries. Two modules requested the same generated theorem `Boundary.mass.eq_1`. Its type, proof and level metadata were compared before merging. [All 654 declarations, including 551 theorem declarations, passed](verification/check.txt#L387-L414). This count includes generated declarations and is not a count of independent research results.
* Replay uses Lean's own kernel, with trusted external dependency modules. This is not a second kernel implementation or a rebuild of all of mathlib. The statement-to-prose comparison and the priority review require human interpretation.
