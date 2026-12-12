# 3. Routing stability

The add-and-freeze protocol requires that installing a module does not
change how already solved tasks are solved.

**Theorem 3.1 (instability).** The plain planner is not stable.
With `need1 : [x] → g`, `make1 : [y] → x`, input `y`, the planner routes `g`
through both modules; installing `from2 : [y] → g` introduces a shallower
route and changes the result, although the old route remains valid. The Lean
reference for the underlying depth-first search uses a different counterexample.

**Generation-layered planning** `planStable`: plan with the first `k`
installed contracts, for the smallest `k = 0, 1, …, |lib|` that succeeds.
Within that prefix, the planner selects the first successful depth bound.

**Theorem 3.2.** Layered planning is
sound and complete in the same sense as `plan`.

**Theorem 3.3 (stability).** If `planStable lib avail n t`
succeeds, then `planStable (lib ++ extra) avail n t = planStable lib avail n t`
for every `extra`.

Cost: at most `|lib| + 1` planner runs per goal; results can be cached per
installation generation.

## 3.1 First feasible depth

For a fixed graph of goals, let `S(R)` contain the givens and the
conclusions of every rule whose premises are all in `R`. Start with
`R₀ = ∅` and set `Rₙ₊₁ = Rₙ ∪ S(Rₙ)`. The first arrival `a(v)` of a
vertex is the first positive layer containing it, or zero when absent
through the search horizon. By induction, `v ∈ Rₙ` iff `0 < a(v) ≤ n`.
A layer without additions is a fixed point, so all later layers agree.

At the first feasible depth of the root, reconstruct each child with
the full remaining depth. At depth `d`, the eligible rules are exactly
those with `0 < a(u) < d` for every premise `u`. An earlier declaration
may now be eligible even if a later one first made the child reachable.

## 3.2 Computing the earliest prefix

Assign each rule its first available prefix `g`. Givens are nullary
rules with `g = 0`. A map candidate enters when its source sequence is
first supplied or declared in its scope. Having a candidate still
requires deriving its source and body before the map can fire.

Let `p₀(v) = ∞`. At each depth, retain the previous minimum for `v`
and minimize also over its rules. A rule with premises `uᵢ` requires
`max({g} ∪ {pₙ(uᵢ)})`. An absent premise therefore blocks the rule.

For every prefix `k`, `pₙ(v) ≤ k` exactly when the first `k` declarations
can derive `v` within `n` layers. Induct on depth. A minimum passes the
threshold if any alternative does, while a maximum passes precisely
when the declaration and every premise pass. The result follows from
the layer recurrence in §3.1. Prefix minimization precedes depth and
declaration order. A later shortcut cannot displace an earlier solution.

For a fixed prefix `k`, retain in declaration order the producer
occurrences whose requirement at depth `n + 1` is at most `k`.
Appending rules with generation greater than `k` leaves this list
unchanged. Each new rule fails the generation test. At every depth
the reachable set within the prefix is unchanged by induction, so
each earlier premise passes the same threshold test as before.
Consequently the first eligible producer used for the input ranks
in §2.17 must be evaluated within the prefix. A later declaration
could otherwise enable a previously ineligible earlier producer.

[Theory index](../../THEORY.md)
