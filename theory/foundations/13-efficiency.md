# 13. Efficiency

**Goal.** Cost proportional to a task's dependency structure, not to the size
of the library or to all pairs of inputs. For local, compositional tasks that
means linear in input length and constant in library size; quadratic cost
should appear only in modules whose contracts require all-pairs interaction,
and only there.

**Cost model.** Each contract costs `κ(c)` per
invocation . On
sequences of length `L`:
`cost(given t) = 0`, `cost(apply c ps) = κ(c) + Σ cost(pᵢ)`,
`cost(map a body src) = L · cost(body) + cost(src)`.
Cost is additive by definition: a composition has no interaction term between
its modules.

| Theorem | Statement |
|---|---|
| 13.1 | `cost_L(p) ≤ (L + 1)^nest(p) · cost_1(p)`: polynomial degree is the map nesting depth |
| 13.2 | plans without nested maps cost at most `(L + 1) · cost_1(p)`: linear in length |
| 13.3 | installing modules never changes the cost of an existing route |

Together with Theorem 12.2 (§12), a task's cost and memory are
independent of library size.

**Minimum-cost planning**.
`planMin` keeps, at every type and depth, the cheapest candidate: a Bellman
recursion over the AND/OR structure of plans (a type needs *one* producer; a
producer needs *all* its inputs). *Searchable* plans are the well-typed plans
whose map elements are candidate element types, the space the planner
enumerates.

| Theorem | Statement |
|---|---|
| 13.4 | the returned plan is well-typed and its cost is the reported cost |
| 13.5 | it costs at most any searchable plan of smaller depth |

With memoization the recursion visits each `(available, type, depth)` once.

Polymorphic contracts reduce to this case. At a ground type, a contract
contributes the instance the type selects (§2.1) or, if it has free
variables, each instance pattern search determines (§2.2), and the candidate
element types include those of the sequences polymorphic producers make.
These are finitely many ground contracts within the depth bound, so Theorems
13.4 to 13.6 hold over the library of the instances the planner can apply.
Minimizing total compute is polynomial; minimizing the number of *distinct*
experts (memory) is a set-cover problem and is handled as a constraint, not an
objective.

**Cost under an error target.** By the union bound
(§4) a route's error is at most the sum of its invocations' failure rates, so
error composes exactly like cost, with map bodies counted `L` times. The
planner keeps the Pareto frontier of non-dominated (cost, error) pairs at each
type; combining sub-goal frontiers and discarding dominated results yields the
exact frontier for two additive objectives, from which the cheapest route
within an error target is read off. Since error composes like cost, a plan's
error bound is `p.cost ε L` for per-invocation failure rates `ε`, and the
recursion is `planMin` with `best` replaced by dominance pruning
:

| Theorem | Statement |
|---|---|
| 13.6 | pruning dominated options loses nothing: every option is dominated by a survivor |
| 13.7 | every option is a well-typed plan with its reported cost and error bound |
| 13.8 | every searchable plan within the depth bound is dominated by a returned option |
| 13.9 | if a searchable plan meets error target `τ`, a returned option meets it at no greater cost |

**Length–accuracy coupling.** Every route's cost and error bound grow linearly
in `L`, so the cheapest expert meeting a fixed target changes with length, and
beyond some length no route meets it. The planner reports infeasibility
rather than silently degrading. Keeping error constant as inputs grow
requires per-glyph failure rates falling as `1/L`, or redundancy and
refinement (sub-goal requests) spent where uncertainty is high.

**Comparison with attention.** A transformer over `T` tokens of width `d` with
`ℓ` layers costs about `ℓ(24Td² + 4T²d)` floating-point operations; the
quadratic term dominates once `T > 6d`. At glyph granularity and moderate
lengths the linear term dominates and costs are comparable; at
image-patch granularity the quadratic term dominates and cost grows
superlinearly. The modular pipeline's cost is proved linear at every length.

**13.10. Layered minimum-cost planning.** Fix the library, nonnegative
integer invocation costs and sequence length of Theorems 13.4–13.5.
Initialize every input-context and target pair as unreachable. At each
positive depth, assign a given input cost zero. Otherwise enumerate
applications followed by maps as in 13.5. Read every premise from the
preceding depth, discarding alternatives with an unreachable premise.
Scan from left to right, replacing the current winner only for a strictly
smaller total cost. The result at depth n equals the recursive result
at fuel n, including its choice among tied plans.

For the scan, compare the first two candidates. The cheaper one, or the
first on equality, wins against the other regardless of the remaining
suffix. Induction on that suffix gives the same winner as selecting the
first minimum recursively. Now induct on depth. The initial tables are
empty. Assuming equality at the preceding depth, each application reads
the same argument plans and each map the same source and body. The ordered
candidate lists agree, so the scan gives the same result. This reasoning
requires separate read and write layers, even when all prices are zero.

For a table of width W, place the entry for context c and type v at
cW + v with 0 ≤ v < W. A declaration template lists fixed pairs (s, t)
for callable slots followed by local type indices u for ordinary inputs.
In context c the slots read sW + t and the ordinary inputs read cW + u.
Assuming the packed table represents the context table, each read returns
the same premise value in the same order, including repeated inputs.
A map has a fixed body context and a local source. This argument assumes
exact index arithmetic and a consistent context and type catalog.

**13.11. Coverage by ordinary arguments.** Let R be a set of required
input positions and Uᵢ the positions actually used by ordinary argument i.
Then R is contained in the union of Uᵢ exactly when there are pairwise
disjoint sets Pᵢ with union R and Pᵢ ⊆ Uᵢ for each i. Actual uses may overlap.

For each position in R choose one argument that uses it and put the
position in that argument's part. Conversely membership in a part supplies
a witness of use. This includes the empty family, which covers only the
empty set. A callable with local inputs contributes no outer uses.
For a finite family of *a* arguments and r positions, allowing each position
to be omitted or assigned to one argument gives (a + 1)^r assignments
across all subsets, exactly one of which omits every position.

**13.12. Threshold scan.** Suppose a list of options is ordered by
nondecreasing cost. For an error limit τ, take the first option whose
error is at most τ. If found, it has minimum cost among feasible entries.
If the scan exhausts the list, every entry has error strictly above τ.

Induct on the list. The empty list has no feasible entry. A feasible
head has cost no larger than any tail entry by order. An infeasible
head cannot improve the answer for the tail. In combination with the
coverage assumption in 13.9 this suffices for optimal selection.

For each request, restrict the allowed set to options whose required
error bounds are available for that request. Suppose its ordered frontier
contains only allowed options and covers every allowed option by one
whose cost and error are both no greater. Each feasible allowed option
then has a feasible representative of no greater cost. The first feasible
frontier entry minimizes cost over the allowed set. If none exists,
every allowed option exceeds the limit. These hypotheses are row-specific.
A bound from a different request cannot justify retaining a pruned frontier.

For a frontier with duplicates removed, increasing cost implies strictly
decreasing error. A candidate dominated by an existing point can be
discarded, keeping the earlier witness on equality. Otherwise the points
it dominates form a contiguous run starting at the first cost at least
its own and ending before the first strictly smaller error. Replacing
that run by the candidate maintains both orders, including the case
of an empty run.

**13.13. Replaying a shared plan.** Number a finite sequence of records
from zero. Every child ordinal must be smaller than its parent ordinal.
Suppose each record names a source node, retains its constructor, and
mapping its child ordinals to source nodes yields exactly the source's
ordered children, including repetitions. For any pure interpretation by
constructors, replay gives the source value at every record.

By strong induction on the ordinal, each child already has its source
value. Mapping over the ordered list therefore gives identical arguments
to the same constructor. This includes leaves with no arguments. Any
number of roots may select records from the same sequence. The conclusion
concerns values and assumes faithful records. It makes no claim about
effects or object identity.

[Theory index](../../THEORY.md)
