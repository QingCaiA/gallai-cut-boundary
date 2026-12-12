# When do monochromatic cuts realize every Gallai distribution?

[Results](README.md) · [Lean statements](CLAIMS.md) · [Sources and priority](PRIORITY.md)

## 1. The two quantifiers

Colour the edges of $K_n$, $n\ge1$, with no triangle in three distinct colours. Call the resulting vector of edge counts a Gallai distribution. Labels matter. The count of every unused label is zero.

A binary construction starts from singletons. Join two disjoint constructions of orders $x,y$ by colouring all $xy$ edges between them in one colour. A triangle that crosses the join has two edges of that colour. The construction can reuse colours. In reverse, this is a succession of monochromatic cuts.

There are two different questions. Can **this colouring** be built that way? Can **some colouring with these same counts** be built that way? The second permits moving every edge to a different colour class, subject only to the prescribed totals. This note answers the universal version of the second question at every order.

**Theorem A** ([`boundary`](Boundary.lean#L43), [`algorithm_boundary`](Boundary.lean#L71)). For $n\ge1$, every Gallai distribution on $K_n$ is realizable by binary cuts if and only if $n\le8$. The answer is the same if the algorithm must always process a largest remaining clique. Success means that at least one branch spends the exact quotas and reaches singletons.

**Theorem B** ([`sharp_palette`](Boundary.lean#L10), [`forced_robust`](Boundary.lean#L25)). For every $n\ge9$ the largest possible number of positive coordinates in an exception is $n-2$. At that number of colours one can prescribe counts for which **every Gallai realization lacks even a single monochromatic cut**. Each such realization in our construction admits a substitution description with exactly one exceptional four-vertex piece and none with zero such pieces.

For a concrete example of what fails, the nine-vertex vector is

$$
(17,10,3,2,2,1,1).
$$

It is possible to spend some of these quotas on a first cut in isolation. No first cut can extend to a Gallai realization of the whole vector. [`first_witness`](Boundary/Witness.lean#L59), [`first_forces`](Boundary.lean#L60) and [`first_irreducible`](Boundary.lean#L83) check the three assertions about existence, every realization and both searches.

## 2. Reading a search as a tree

A node with child orders $x,y$ and colour $j$ adds $xy$ to coordinate $j$. The leaf has order one and zero load. The inductive predicate [`Model`](Boundary/Model.lean) records the resulting vector, doubled to count both orientations. [`to_model` and `realize`](Boundary/Realize.lean) pass in both directions between this arithmetic description and actual edge colourings, on any vertex set of the required order.

[`Run`](Boundary/Algorithm.lean#L13) keeps a multiset of unfinished and finished clique sizes and one aggregate budget. Each move replaces $x+y$ by $x,y$ and spends the cut. To pass from a run to a tree, start with one leaf per finished component and undo the moves, combining the two selected trees. In the other direction keep a forest of pending subtrees. Choose a largest component, expose its root, and replace it by its two children. Its charge is part of the remaining sum, so the budget suffices. The number of pending cuts drops by one. Equal orders are harmless because each occurrence has its own witness. [`schedule_iff`](Boundary/Algorithm.lean#L147) proves both directions for each choice of scheduling rule.

## 3. The nine-vertex witness

Use four parts $A,B,C,D$ in order, with sizes $1,1,4,3$. Give $AB,BC,CD$ colour red and the other three pairs blue. The inter-part totals are $1+4+12=17$ and $4+3+3=10$. Within each part give the edges from each new vertex to all earlier vertices a fresh colour. This adds $1,2,3$ and $1,2$. A triangle using three parts has only the two base colours available. A triangle using two parts repeats its cross colour. A triangle inside a part repeats the colour at its last vertex.

A binary construction has eight cuts and must represent seven positive colours. Red and blue together can occupy at most three cuts. Each other colour has at most three edges, too few to split a clique of order five or larger.

* A first split of type $1+8$ spends eight. The remaining red and blue quotas are either $(9,10)$ or $(17,2)$. They are both positive and have at most two cuts left between them. Each must therefore pay for one whole cut. The order-eight clique requires one of $7,12,15,16$, which neither remaining pair supplies.
* A split of type $2+7$ spends fourteen red edges. The seven-vertex side has at most three red edges and at most ten blue. It needs a blue cut of size six or ten. The former leaves a six-vertex clique with at most four edges in any colour. The latter leaves a five-vertex clique with at most three. Both are impossible.
* The remaining splits cost eighteen or twenty. Both exceed every quota.

The proof [`nine`](Boundary/Nine.lean) works even for a relaxation that lets other colours split any component of order at most four.

## 4. Two obstructions for arbitrary order

Assume there are at least $n-2$ positive colours, two distinguished quotas $R,B$, and each other quota is at most $M-1$ with $M\ge1$. If the distinguished colours occur at $p,q$ internal nodes, counting the other colours once gives $p+q\le3$. Any other cut has order at most $M$, because a split of a clique of order $u$ costs at least $u-1$.

[`extract`](Boundary/Counting.lean) turns these observations into a [`Profile`](Boundary/Profile.lean). [`obstruction`](Boundary/Witness.lean#L47) excludes a binary realization under either condition below.

1. Neither $R$ nor $B$ is $xy$ for nonnegative integers with $x+y\le n$. Each would need at least two cuts.
2. $M<n$, both $R,B>2M^2$, and neither is $xy$ with $x+y=n$. The root must have a distinguished colour, say red. Its charge cannot exhaust red, so at least two cuts are red. Only one can be blue. Below the root the unique blue cut has at most one other distinguished cut available among its descendants. One child has order at most $M$, and the other at most $2M$. Thus blue costs at most $2M^2$, a contradiction.

The [capacity argument](Boundary/Obstruction.lean) bounds the order of any subtree by $(p+q+1)M$ using its local multiplicities. The small-size test and the large-size test do not assume any particular arrangement of the original colouring.

## 5. From ten vertices onwards

Use the same four-part construction with positive orders $a,b,c,d$. [`family`](Boundary/Family.lean#L196) proves feasibility and the required bounds with

$$
R=ab+bc+cd,\qquad B=ac+ad+bd,\qquad M=\max(a,b,c,d).
$$

For orders 10 through 23 the [finite certificates](Boundary/Arithmetic.lean#L38) give one quadruple per order satisfying the first obstruction. For example the quadruple at order ten is $(1,1,3,5)$.

For $n=4t+j$ with $t\ge6$, use the following orders. Put $F(u)=u(n-u)$. The last two columns give $u$ such that the named quota lies strictly between $F(u)$ and $F(u+1)$ on the increasing side.

| $j$ | $(a,b,c,d)$ | Red $u$ | Blue $u$ |
|---|---|---|---|
| 0 | $(t-1,t+1,t,t)$ | $t$ | $t-1$ |
| 1 | $(t+1,t+1,t,t-1)$ | $t$ | $t-1$ |
| 2 | $(t+1,t+1,t,t)$ | $t$ | $t$ |
| 3 | $(t,t,t+1,t+2)$ | $t$ | $t$ |

The [four residue proofs](Boundary/Arithmetic.lean#L85) check these strict inequalities and $2M^2<\min(R,B)$ symbolically with $t=s+6$. The gap between consecutive cut sizes rules out equality for every root split. [`templates`](Boundary/Arithmetic.lean#L119) covers every $n\ge10$.

## 6. Why every realization is forced

A homogeneous set is one in which all vertices send the same colour to any fixed outside vertex. A prime piece has no proper homogeneous set of size at least two. Compress a proper such set to a representative. Its internal palette and the quotient palette together cover the original palette, while the two orders add to $n+1$. Hence the deficit $n-1-k$, where $k$ counts positive colours, pays for both smaller deficits.

The [prime-piece argument](Boundary/Primitive.lean) gives $2k\le n$ in a prime piece. Each used colour reaches every vertex. At a vertex, at most one colour can appear on just one incident edge. Indeed, if the two unique edges go to $x,y$ in different colours, each endpoint must see the other colour. The triangle constraint forces both of these demands onto $xy$. Counting incident edges gives the bound. A prime piece of order at least three needs two colours. With deficit at most one, the only possibility is four vertices and two complementary paths of length three.

[`structural`](Boundary/Structural.lean) implements the compression. With $n-1$ colours there are no exceptional pieces, so the given colouring is binary. With $n-2$ colours one such piece suffices. For the examples binary realization is impossible, which forces equality in the palette bound for exceptions.

To exclude even a first cut, observe that none of the chosen quotas equals a root product. This includes all small colours. If there were a monochromatic cut, its colour would have to occur inside one side as well. The two internal palettes alone would cover the $n-2$ colours. As their cardinalities sum to at most $(x-1)+(y-1)=n-2$, each side would use the maximum possible number and thus be binary. Joining them contradicts the distribution obstruction. See [`no_cut`](Boundary/Root.lean).

## 7. All colours and all distributions up to order eight

[`weighted_small`](Boundary/Small.lean#L14) proves a convenient stronger induction statement. Give each vertex $x$ of a nonempty Gallai quotient a positive integer weight $w_x$ and a binary internal load of that order. Each quotient edge contributes $w_xw_y$ to its colour. If the total weight is at most eight, the combined load is binary. Labels may overlap arbitrarily. The conclusion concerns the load. It does not prescribe particular internal edges in the final graph.

Contracting a homogeneous set adds its internal edges to its internal loads and gives the representative their total weight. [`sum_splice` and `load_splice`](Boundary/Weights.lean) prove both identities. First solve the inside by induction, then solve the smaller quotient. Only prime pieces remain.

* A singleton and a pair are immediate. For a prime piece with three or four vertices the preceding argument leaves only the two complementary paths on four vertices. [`repair`](Boundary/Repair.lean) checks all positive weights of sum at most eight. After possibly exchanging the paths or reversing the order, one path quota equals one of $ac$, $b(a+c+d)$, $a(b+c)$, $(a+b)(c+d)$ or $a(c+d)$. Make that cut and use the other colour for the other two joins.
* Prime pieces have at most two colours by [`prime_two`](Boundary/Gallai.lean). For at least five vertices [`many`](Boundary/Many.lean) accepts **any** two nonnegative cross quotas whose sum equals the cross total. At five vertices it sorts the weights in decreasing order. For each admissible list and quota it checks one of the peeling orders $12345,21435,24315$ with a colour choice at each cut. For six or more vertices some weight is one. Each block has at least five vertices outside it, so twice the cross total is at least five times the total weight. One quota covers the singleton cut. Remove it and apply induction.

Unit weights and zero internal loads give [`small_model`](Boundary/Small.lean#L61). Realizing that model on the original vertex set completes Theorem A.
