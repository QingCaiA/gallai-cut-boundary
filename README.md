# Nine vertices separate Gallai distributions from binary cuts

[中文说明](README.zh-CN.md) · [Proof](NOTE.md) · [Statement audit](CLAIMS.md) · [Priority review](PRIORITY.md) · [Lean transcript](verification/check.txt)

A Gallai colouring assigns colours to the edges of a complete graph without making any triangle use three distinct colours. Keep only the number of edges of each colour. Can we always realize those numbers by repeatedly splitting a clique in two and giving all edges across the split one colour?

**Yes exactly through eight vertices.** On nine vertices a counterexample has colour class sizes

$$
17,\quad 10,\quad 3,\quad 2,\quad 2,\quad 1,\quad 1.
$$

These counts force **every Gallai realization** to have no monochromatic cut. Even a complete rearrangement of the colours that preserves the counts cannot help.

## A witness you can draw

Take four groups of sizes $1,1,4,3$. Between consecutive groups put red edges. Between other groups put blue edges. Within each group, add its vertices one at a time. Give all edges from a new vertex to earlier ones in that group a fresh colour. The two base colours contribute 17 and 10 edges. The internal stars supply the other five counts. The [short impossibility proof](NOTE.md#3-the-nine-vertex-witness) considers just the possible first cuts.

## All orders and all numbers of colours

| Result | Lean proof |
|---|---|
| For $n\ge1$, every feasible distribution is realizable by binary cuts if and only if $n\le8$. | [`boundary`](Boundary.lean#L43) |
| The exact-budget searches under both published scheduling rules have the same boundary. | [`algorithm_boundary`](Boundary.lean#L71) |
| For every $n\ge9$, the largest number of used colours in a counterexample is $n-2$. | [`sharp_palette`](Boundary.lean#L10) |
| At each such order some distribution with $n-2$ colours rules out even a first monochromatic cut in every Gallai realization. | [`forced_robust`](Boundary.lean#L25) |
| The small-order construction works with positive block weights, arbitrary binary internal loads and overlapping colour labels. | [`weighted_small`](Boundary/Small.lean#L14) |

The proof gives [two obstruction tests](Boundary/Witness.lean#L47), a [four-part construction](Boundary/Family.lean#L196) and [uniform choices of part sizes](Boundary/Arithmetic.lean#L119). The two search rules are the largest-component rule in [Feffer, Fu and Yan, Algorithm 2.2, v2](https://arxiv.org/pdf/1910.13623v2#page=4) and the unrestricted choice in [Wu and Yan, Definition 4.2](https://arxiv.org/pdf/2309.05606v1#page=6). Here quotas are exact and success means the existence of a successful branch.

This is a converse question arising from the [prescribed-distribution problem](https://arxiv.org/pdf/1903.04380v1). The general classification of all feasible distributions remains outside this result. The [prior work review](PRIORITY.md) explains why a fixed colouring without a cut, known since at least 2019, does not settle the question about its counts. We found no dated source posing this precise converse as a conjecture. No worldwide priority or first formalization is claimed.

## Reproduce

Install Git, Python 3.10 or later and [elan](https://github.com/leanprover/elan). The project pins Lean 4.19.0 and the matching mathlib revision. In a fresh checkout run

~~~sh
git clone https://github.com/QingCaiA/gallai-cut-boundary.git
cd gallai-cut-boundary
lake exe cache get Mathlib.Data.Finset.Card Mathlib.Data.Finset.Union Mathlib.Data.Finset.Max Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.Algebra.BigOperators.Group.Finset.Sigma Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum Mathlib.Tactic.Ring
python verify.py
~~~

The verifier uses only the Python standard library. Use `python verify.py --record` to write a transcript after success. Its core commands can also be run independently.

~~~sh
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true --run Replay.lean
~~~

The [clean run](verification/check.txt) built 24 modules, audited 45 public theorems and replayed 654 distinct local declarations, including 551 theorem declarations. The transitive axiom union was `propext`, `Classical.choice` and `Quot.sound`. See the [trust boundary](CLAIMS.md#verification).

AI-assisted research note prepared with OpenAI Codex, 12 December 2026. The proofs have been checked by Lean. The manuscript has not been peer reviewed.
