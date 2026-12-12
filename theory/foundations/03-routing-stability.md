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

[Theory index](../THEORY.md)
