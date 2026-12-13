# 2. Planning

`plan lib avail n t` searches
backward from the goal with depth bound `n`:

1. If `t ∈ avail`, return `given t`.
2. Otherwise try contracts in installation order; the first `c` with
   `c.output = t` whose inputs are all plannable at depth `n - 1` wins.
3. Otherwise, if `t = seq e`, try each candidate element type `a` (elements of
   sequence types that are available or produced by some contract, in that
   order); succeed when `e` is plannable from `[a]` and `seq a` from `avail`.

**Derivability** `Derivable lib avail n t` is the specification: a composition
of depth at most `n` exists (for `map`, with `a` a candidate element type).

**Theorem 2.1 (soundness).** `plan lib avail n t = some p` implies
`WellTyped lib avail p t`.

**Theorem 2.2 (completeness).** `Derivable lib avail n t` implies
`plan lib avail n t` succeeds.

The depth-bounded search above is used at increasing bounds from `1` to `n`.
The first success has the smallest successful depth bound, with installation
order breaking ties within that bound. This changes which valid route is
selected but preserves soundness and completeness at the maximum bound.

**Type checking.** `infer lib avail p`
computes the type a plan produces: `given t` needs `t ∈ avail`; `apply c ps`
needs `c ∈ lib` and the argument types to equal `c.inputs`; `map a body src`
needs `body` to type-check under `[a]` and `src` to produce `seq a`.

**Theorem 2.3 (decidability).** `infer lib avail p = some t ↔
WellTyped lib avail p t`. Plans not produced by the planner, such as
hand-written pipelines and proposed upgrades, are admitted by checking.

## 2.1 Polymorphic contracts

With polymorphic contracts (§1.2), a library stands for the set of all
instances of its contracts, and a plan applies instances. Typing is as in
§1 with `c ∈ lib` read as "`c` is an instance of a contract in `lib`".

That set is infinite, so planning must choose instances. A contract is
**range-restricted** when every variable of its inputs (and of its slots)
also occurs in its output.

**Theorem 2.4 (instances are determined by their output).** Let `c` be
range-restricted. If `σ(c.output) = τ(c.output)`, then `σ(c) = τ(c)`.

So for a ground goal `t`, a range-restricted contract has at most one
instance producing `t`. That instance is found by **matching** `c.output`
against `t`, which binds each variable of `c.output` to the subterm at its
position, or fails. Backward chaining needs no search over instances. At
each goal it considers, for every contract, the single matching instance or
none. Planning with range-restricted contracts is planning with the finite
library of these instances, so Theorems 2.1–2.3 apply to it unchanged.

Range restriction excludes contracts such as `seq(α) → length`, whose input
variables cannot be read off the goal. Instantiating those needs a choice of
type that the goal does not determine. §2.2 makes that choice.

## 2.2 Free variables and pattern goals

A variable of a contract's inputs that does not occur in its output is
**free**. After matching the output against the goal, the free variables
remain, and the inputs become **pattern goals**: types with variables, any
instance of which will do. The free variables are determined by the plans
found for the inputs, not by the goal.

A pattern goal `P` is solved by the same backward search, with
**unification** in place of matching. A unifier of two terms is a
substitution that makes them equal. The candidates for `P` are:

1. an available type `t` that `P` matches;
2. a contract `c`, its variables renamed apart from `P`'s, whose output
   unifies with `P`, with its inputs solved in turn as pattern goals; each
   input's solution extends the substitution before the next input is solved;
3. a `map` whose body solves the element pattern, when `P = seq(Q)`.

Fresh variables carry a separate scope identity, rather than relying on a
textual suffix that a user could also write. This makes a node's variables
distinct from both external variables and variables at other nodes.

The search keeps every alternative open: when a later input has no solution
under the substitution an earlier one produced, it backtracks to the earlier
input's next solution. A solution is accepted only if it determines every
variable it involves, so the type it produces is ground. A candidate that
leaves a variable undetermined is **ambiguous** and is skipped: the plan
would not say which type to produce. For example, `nothing: → seq(α)` cannot
be planned on its own, but it can be planned under a consumer whose goal
fixes `α`.

At depth one, an application with any inputs cannot succeed: its input search
has depth zero. Such candidates can be skipped before renaming their variables;
zero-input candidates and available inputs must still be considered.
Likewise, a map cannot succeed at depth one because both its source and body
would need plans at depth zero. Its candidates need not be enumerated.
For a partially instantiated contract, a ground input is unchanged by every
later substitution. If that input has no plan at the required depth, the
contract cannot apply, regardless of solutions to earlier pattern inputs.
This remains true when the input becomes ground only after an earlier input
has extended the binding; other bindings must still be explored.
For a single remaining input, each of its solutions is already a complete
input tuple; no recursive search of an empty suffix is needed.
A slot whose input and output types are already ground is also unaffected by
later bindings. If it has no filling at the required depth, the application
can be rejected before searching its polymorphic inputs. Slots that still
contain variables remain eligible for later instantiation.
The same check applies to a nested pattern candidate when the slot is ground
before that candidate is renamed and unified, or when output unification
makes every type in the slot ground.

**Map sources.** With polymorphic contracts, the candidate element types of
step 3 include the elements of the sequence types that instances produce, of
which there may be infinitely many. Every non-sequence element whose
sequence is derivable lies in the closure of Theorem 12.20, so the search
tries the elements of that closure after the enumerated candidates. When the
closure admits every type, it solves the pattern goal `seq(α)` instead and
tries the ground elements of its solutions.

Most contracts cannot be candidates for a given pattern goal, for two
reasons:

- **Head mismatch.** Terms with different constructors at their roots, or the
  same constructor with different arities, have no unifier: substitution
  never changes a root constructor (Theorem 2.6). A goal `C(…)` needs only the contracts
  whose output's root is `C` with the same arity, or a variable. Contracts
  can be indexed by the root of their output.
- **Underivable inputs.** A contract with a ground input outside the forward
  closure of the available types (§12) has no plan, since its inputs cannot
  all be derived. Only contracts that fire in that closure can be candidates,
  and the closure records which ones fire.

**Theorem 2.6 (head mismatch).** If `C ≠ D`, or `n ≠ k`, then
`σ(C(t₁, …, tₙ)) ≠ τ(D(u₁, …, u_k))` for all substitutions `σ` and `τ`.

Restricting candidates by both conditions never discards a solution. With
both, a pattern goal visits only contracts that can still contribute to it.

The answer is the plan built over types with variables, with the final
substitution applied. Write `c ≼ lib` when `c = τ(d)` for a contract `d` in
`lib` and some substitution `τ`.

**Theorem 2.5 (answers are instances).** Instances of instances are
instances: `σ(τ(d)) = (σ ∘ τ)(d)`. Hence if a plan is well-typed over
contracts `c ≼ lib` producing `t`, then with an answer substitution `σ`
applied, it is well-typed over contracts `σ(c) ≼ lib` producing `σ(t)`.

The first part is proved by induction on terms; the second combines it with
Theorem 1.2. So pattern search is sound however its unifiers are computed.
Its completeness, that a pattern goal with an instance plannable within
depth `n` is solved within depth `n`, rests on unification returning *most
general* unifiers, through which every other solution factors.

A substitution `σ` is a **most general unifier** of a finite list of
equations `E` if it unifies every equation, and every unifier `τ` of `E`
satisfies `τ = τ ∘ σ`: applying `σ` first loses nothing that `τ` needs.

**Theorem 2.7 (most general unifiers).** If a finite list of equations has a
unifier, it has a most general one.

The proof follows the unification algorithm, by induction on the number of
distinct variables in `E` and then on the total size of its terms:

- `x = x` is dropped, which reduces the size.
- `C(s₁, …, sₙ) = C(t₁, …, tₙ)` is replaced by the equations `sᵢ = tᵢ`, which
  reduces the size and keeps the variables. Different roots have no unifier
  (Theorem 2.6).
- `x = t` with `x` occurring in `t ≠ x` has no unifier: any instance of `t`
  is strictly larger than the same instance of `x`. This is the occurs check.
- Otherwise `x = t`, or `t = x`, eliminates `x`: substitute `ρ = [x ↦ t]` into
  the other equations. Their unifiers are exactly the unifiers of the original
  list, restricted through `ρ`, and `x` no longer occurs, so the number of
  variables drops. If `σ'` is most general for the rest, `σ' ∘ ρ` is most
  general for the whole.

The unification procedure follows these steps one by one, so it returns a
most general unifier whenever any unifier exists.

**Completeness of pattern search.** Fix the *skeleton* of a plan: which
contract or available type sits at each node, without the types. Rename the
variables of the contract at each node apart, by tagging them with the node.
The skeleton then produces an instance of the goal `P` exactly when one
finite list of equations has a solution: at every node, the node's output
equals the pattern its parent asks for. A `map` node asks its body for a
fresh variable and its source for the sequence of its element. A ground plan
whose skeleton is this one gives such a solution, namely its own
instantiation of every node. Variables are renamed apart by the node's path
in the skeleton, into a set disjoint from the goal's.

**Theorem 2.9 (skeleton equations).** Let `s` be a skeleton over installed
contracts and ground available types.

1. Every solution `σ` of the equations of `s` for `P` types `s`: with each
   node's contract instantiated by `σ`, `s` is a plan over instances of
   installed contracts producing `σ(P)`.
2. If a ground plan over ground instances of installed contracts produces an
   instance `θ₀(P)`, then it is the plan of its own skeleton at a solution of
   that skeleton's equations for `P`, one agreeing with `θ₀` on `P`.
3. If the equations of `s` for `P` have a solution, their most general
   unifier `θ` types `s`, and the plan of every solution `σ` is `σ` applied
   to the plan at `θ`.

Part 2 builds the solution node by node: each node's own instantiation is
placed on its renamed variables, which no other node uses. Part 3 combines
part 1 with Theorem 2.7 and the defining property `σ = σ ∘ θ`.

Pattern search does not solve that list at once. It solves the equations
node by node, in search order, applying each node's most general unifier to
the equations that follow.

**Theorem 2.8 (sequential unification).** Let `θ₁` be a most general unifier
of `E₁`.

1. If `E₁ ++ E₂` has a unifier `τ`, then `τ` unifies `θ₁(E₂)`.
2. If `θ₂` is a most general unifier of `θ₁(E₂)`, then `θ₂ ∘ θ₁` is a most
   general unifier of `E₁ ++ E₂`.

**Theorem 2.10 (solving block by block).** Split a list of equations into
blocks, and solve them in order, each with the substitution found so far
applied, most generally, composing the results. If the whole list has a
solution, this never fails, and it ends with a most general unifier of the
whole list.

This is Theorem 2.8 by induction over the blocks, with Theorem 2.7 for each
block. With one block per node, the sequential solution never fails while
the equations still have a solution. When it finishes, it is a most general
unifier of the whole list, which exists by Theorem 2.7. So for every skeleton
of depth at most `n`, pattern search finds the most general typing of that
skeleton, and every ground instance of the skeleton's result factors through
it. Pattern search backtracks over every skeleton within the depth bound, so
it solves every pattern goal that has a plannable instance. The answer it
returns is most general for the skeleton it settles on, though not
necessarily over all skeletons. If that typing leaves a variable
undetermined, the skeleton is ambiguous and the search goes on to the next.

## 2.11 Stable assignment buckets

Assign each candidate a nonnegative peak-load score. Every candidate whose
score is below a declared bound belongs to its score bucket, and cannot belong
to two different buckets (`assignment_bucket_complete`,
`assignment_bucket_unique`). Visiting buckets in ascending score and retaining
the original order within each bucket gives the same order as a stable sort by
score. Finite enumeration, exact score computation, stable bucket placement and
resource-safe fallback are implementation obligations, not consequences of
the two membership lemmas. Reusing an immutable completed table changes neither
its contents nor the routes obtained from it.

For declaration-ordered search, let `R` be the inherited requirements.
For each ordinary argument type occurring `m > 1` times, include the
first `m` matching supplied positions, or all such positions if fewer
are available. Write `I` for the union of these local requirements.
The argument list reads every member of both sets iff there is a function
from `R ∪ I` to argument indices assigning each position to an argument
that reads it. For the forward implication choose one such reader per
position. Conversely each assigned reader witnesses that position's use.
An argument can still read other positions. An empty domain needs no
readers. A slot uses its own scope, and a map passes inherited positions
only to the source.

## 2.12 Finite route proposals from examples

Fix a finite type universe, installed experts and a node budget. Enumerate
well-typed `Given` and `Apply` trees by nondecreasing node count, including each
positional input and each admissible higher-order slot filling. Test every
candidate against the endpoint examples until the first consistent one. If the
finite traversal reaches that candidate without exhausting its work budget,
then no earlier enumerated consistent candidate has fewer nodes. The Lean lemma
`first_consistent_minimal` proves this ordering claim for a supplied ordered
list; completeness of the implementation's enumeration, its execution, and the
relationship between finite-universe search and arbitrary programs are not
formalized. A work-budget interruption is not evidence of impossibility. An expert whose
output cannot match the ground goal may be skipped; otherwise output matching
fixes every variable occurring in that output (Theorem 2.4), and the remaining
variables range over the declared universe. A fixed value outside that universe
is excluded because it is outside the search space, not because it is invalid.

A resumable typed-route frontier may instead prioritize the bits already
chosen plus one bit for each unfinished hole. If every remaining production
has positive length, `frontier_lower_bound` proves that this value is a lower
bound on every completion's length. The experimental frontier also queues
witness decompositions and ordinary expansions together, charging extra
prefix-coded derivation bits for witness choices and checking their proposed
subgoals. This does not prove implementation completeness or a Levin scheduling
guarantee: production-table construction, opaque oracle calls and arbitrary
non-cooperative witness providers can perform unbounded work in one queue step.
Cooperative progress checkpoints and reserved query batches let this frontier
charge each issued proposal query separately, at most one per queue step.

A tighter potential assigns a length to each ordered input scope and output
type. If its value is no greater than each applicable production's code length
plus the potentials of its ordinary arguments and slot bodies, induction on
finite route trees proves it is a lower bound on every completion
(`TypedCompletion.lower`). The implemented experimental fixpoint computes
capped values for a finite grounded grammar, but the proof assumes faithful
production tables and a Bellman-admissible potential; it does not yet establish
that the Python fixpoint terminates within a given budget or faithfully meets
those hypotheses. Full-library eager discovery exceeded 100,000 steps, so this
bound is not yet used by the active frontier.
If each concrete production has a relaxed production with the same child
contexts and no greater cost, every concrete completion has a relaxed completion
of no greater length (`TypedCompletion.relax`). This covers added productions
and reduced costs, but applies only when the cost inequality holds for the
actual scope-dependent code. Making every type available as a one-bit input
produces the constant one-bit bound and cannot improve the current frontier.

An alternative application representation keeps a fresh type variable for
each expert variable and incrementally unifies its output, ordinary child types
and slot signatures. Only when a complete ground binding is needed does it
enumerate the remaining variables over the caller's finite type universe.
Renaming apart prevents unrelated applications from sharing variables; the
existing `answer_sound` theorem addresses a related typed planning model. It
does not prove the Python substitution code or that the active frontier uses
this representation, and a bounded-universe search remains incomplete outside
that universe.

A tuple-field path is modeled as a sequence of partial projections. For any
field operation, following a concatenated path equals following its first part
and then its second, including failure (`followPath_append`). This supports
expressing a copy path as a sequence of ordinary expert applications; it does
not prove Python runtime equivalence, nominal representation compatibility, or
that a dynamically supplied field has the caller's asserted type.

For pure Boolean predicates, sequential filtering equals filtering with their
short-circuiting conjunction (`filter_sequential`). A higher-order selection
route can therefore combine predicate slots before applying an extremum and an
output slot. This identity assumes predicates are total on the inputs being
compared; effects, exceptions, key ordering and Python execution fidelity are
not proved by it. Empty-input behavior must be specified separately.

For a Boolean guard, a conditional composition agrees pointwise with a target
if each branch agrees with the target wherever its guard selects it
(`conditional_agree`). This conditional statement neither proves that learned
branches are correct nor bounds their generalization error. Certification tests
the complete fixed route on fresh cases, using the existing confidence allocation;
the split, guard, literals and branch proposals must not depend on those cases.

Adding a route to an admitted list preserves every prior member
(`append_preserves_admitted`). When an admitted unary route's input and output
types match a sequence contract's element types, it may be proposed as a map
slot; type agreement alone does not establish the new task's semantics. The
implementation therefore certifies the complete lifted route using fresh cases.
This append-only model does not prove persistence, content-addressed abstraction,
or a reduction in search depth.

A ground, pure, slot-free contract may also name a fixed typed route. The
ordinary runtime evaluates that route in the caller's execution context, so
its member invocations use the same remaining invocation and cost budgets and
the same risk ledger. Constructing the wrapper is not admission: a fresh gate
is still required, and the member implementations must remain immutable. The
wrapper evaluates its supplied arguments before entering the route; this is not
a claim of observational equivalence to arbitrary syntactic substitution in
the presence of pending requests or demand-sensitive argument evaluation. The
batch compiler rejects such wrappers. These runtime properties are tested but
are not yet proved by the Lean execution model.

For a fixed corpus, a compression proposal records each original and rewritten
code length and the definition length. If every rewritten length is no larger
and the rewritten total plus the definition is strictly smaller, then the
corpus does not grow. Under a monotone extension of the expert library, old
well-typed higher-order plans remain well typed; positive weighted production
lengths retain Kraft's bound. `mdl_extension_sound` combines these facts. It
assumes the reported lengths and rewrites faithfully represent the concrete
implementation; it does not prove the Python matcher or establish a new
expert's correctness. The expert must still pass a fresh gate.

On a fixed finite example set, replacing either argument of a pure binary
context by another function with the same observed outputs preserves that
context's observed output (`observed_pair_congruent`). A bottom-up search may
therefore retain one representative per type and observed output vector under
pure, deterministic, extensional execution. This is an empirical quotient:
it can remove routes that differ on future inputs, and it does not justify
pruning higher-order slot bodies evaluated on other inputs or partial/effectful
operations. Fresh certification remains necessary.

A higher-order slot may be called on values different from the enclosing
route's training inputs. Two slot bodies give equal mapped outputs when they
agree on every actual call argument (`map_agree_on_calls`); agreement only on
the outer examples does not establish this premise. The direct search therefore
enumerates slot bodies in their own scope without observational pruning, and
only quotients complete outer routes on the examples. General higher-order
extensionality, termination and completeness within a resource budget remain
implementation assumptions or open obligations.

A witness proposes typed input and slot specifications for a requested
expert result. The host checks scopes and evaluates each assembled route on
the original examples; neither step establishes witness completeness or
generalization. Independent fresh-case certification remains the admission
criterion. The bounded witness search memoizes successful identical
specifications when their values have safe keys, and delegates remaining
goals to a caller-supplied fallback. `witness_derivation_sound` proves by
induction that checked leaves imply a satisfied root when every decomposition
preserves satisfaction; it does not prove that any particular Python witness
has that property or that the search is complete within its budget.

For a fold, `fold_agree_on_elements` proves equality of folded outputs when
two step functions agree for every state and every element in the input. The
fold witness derives step examples from singleton inputs and pairs of observed
prefixes, so those finite examples do not establish this hypothesis; the
assembled route is checked on all training cases and still needs fresh
certification. Task specifications may require input positions, and their
observational classes distinguish which required positions a route uses;
slot specifications cannot impose such a requirement.

For tree-fold, the package witness may query the task's final answer on child
inputs, holding the remaining inputs fixed, and derives a step example only
when every immediate child answer is available. `observed_tree_fold_sound`
proves the resulting fold agrees on a finite queried tree if the queried set
is closed under children and the step satisfies the fold equation at each
queried node. The final-answer oracle and its labels are proposal data, not a
fresh IID certification stream; budgeted, denied or missing queries make the
step specification incomplete. Concat witnesses propose possible output
splits, subject to search budgets.

Search may assign positive integer costs to expert applications and enumerate
routes by their total cost, counting each input reference once. Costs can be
snapshotted from smoothed counts of experts in previously certified routes;
this changes priority, not the fresh-certification requirement. The costs are
ranking scores, not yet a uniquely decodable description code. A node of cost
c with k positive-cost children needs at least c+k units
(`positive_children_arity_bound`), so smaller budgets cannot contain it.

Consistency with training examples is not a certificate. A selected route
must pass an independent fresh-case gate under its stated sampling assumptions;
no representation-learning rate is asserted.

## 2.13 Proposal-only libraries and retained certificates

A learned route abbreviation may be installed as a proposal-only library entry
following exact MDL rewriting and training-behaviour checks. It has no separate
statistical certificate and does not establish correctness of any task. Whole
routes using the abbreviation must pass the same fresh-case acquisition gate
as other proposals: `acquisition_sound` and `occam_adaptive_fresh` quantify over
candidate routes independently of their proposal source. Their freshness and
confidence-allocation assumptions still apply; the proposal corpus and MDL
selection data cannot be reused as certification cases. A code-length admission
gate additionally needs the actual expanded library's Kraft-valid codebook.

Transporting a completed acquisition history across process boundaries does not
create another statistical trial. Retaining its certificate requires the same
contract, executable route and task distribution; restarting the process does
not reset the confidence allocation in `acquisition_sound` or
`occam_adaptive_fresh`. New routes still require fresh cases. A checkpoint is
only a representation of trusted prior evidence, not a new attestation; source
and codebook identity and preservation of case value types are implementation
obligations. Interrupted acquisition costs cannot be silently erased from later
accounting.

## 2.14 Bounded specialization

Consider a library of ground instances and a retained sublibrary. Let
A(n, t) mean that type t is covered at remaining fuel n. Assume that
whenever A(n + 1, t) holds, every original producer of t is retained and
every input u of such a producer satisfies A(n, u). For sequence goals,
assume every original candidate element remains a candidate in the same
input context and both its source and the body goal are covered at n.

**Theorem 2.14.** Every derivation at a covered goal and fuel remains a
derivation over the retained library. Induct on the derivation. Givens
are independent of the library. Applications use the retained producer
and the induction hypothesis at each input. Maps use candidate preservation
and the hypotheses for the body and source.

For a range-restricted declaration, Theorem 2.4 permits at most one
instance for each output goal. Starting from fuel F, a breadth-first
exploration first encounters each dependency at its greatest remaining
fuel. Processing a type once therefore suffices for all smaller depths
when its producers are independent of context and depth. Sequence
candidate preservation is a separate premise. The theorem concerns
derivability and makes no assertion about tie order or numerical prices.

## 2.15 Finite input candidates

**Theorem 2.15.** In a fixed scope with no map candidates, let P contain
the available types and the outputs of every ground rule in a library.
Retain every rule whose inputs all belong to P. Every derivable target
belongs to P and remains derivable at the same fuel.

Induct on the derivation. A given belongs to P by hypothesis and remains
available. For an application the induction hypotheses put every argument
in P, so the rule is retained, and give all its argument derivations.
Its output belongs to P by construction. A map would require a candidate.

In particular, when declarations have ground outputs and all variables
occur in ordinary inputs, matching input patterns against P suffices to
enumerate all usable instances. Membership alone need not imply a plan.
For example, a cycle may have no available starting point.

## 2.16 Early input tests

**Theorem 2.16.** Let S be a list of selected input patterns. Suppose
every variable of an input t occurs in S. If a substitution σ maps t
outside the candidate pool P, every substitution τ with the same images
on S also maps t outside P.

For each variable in t choose a pattern in S containing it. Equality of
the two images of that pattern gives equality at the occurrence of the
variable. Substitution in t therefore yields the same term.

Number variables from one in first-occurrence order. Sort inputs stably
by their largest variable number, using zero for a ground input. Inputs
introducing variables have strictly increasing keys. Every other input
follows the pattern introducing its last needed variable, even at an
equal key. It is then a test with at most one matching term in a pool
of distinct terms. Moving this test earlier can only discard branches
that were already impossible, preserving the order of surviving bindings.

## 2.17 Depth-dependent producer order

In the setting of §2.15, let R₀ be empty. Rₙ₊₁ contains the givens
and the outputs of rules whose inputs belong to Rₙ. Rank each member
of Rₙ₊₁ by its first occurrence among the givens, followed by the
eligible rules in declaration order. A later rule may become eligible
at a smaller depth than an earlier rule for the same output. Membership
is monotone, but the identity of the first producer can change.

**Theorem 2.17.** In a universe of V vertices the ranks at depth V + 1
remain fixed at all greater depths. Indeed the recurrence is monotone,
starting at the empty set. Every strict inclusion adds at least one
vertex, so Rₖ = Rₖ₊₁ for some k ≤ V. All subsequent reachable sets
are equal by the recurrence. Ranks depend only on the preceding set.

For a rule applied at depth n + 1, order its feasible bindings
lexicographically by the depth-n ranks of their instantiated inputs.
At the first differing input the earlier inputs have fixed the same
variables. That input must therefore bind a new variable. The first
successful solution for each possible type appears in rank order, and
every solution of that type fixes the same new variables. This yields
the same order as searching the inputs from left to right and retaining
each complete binding once. Screening for required positions and
available error bounds happens after this enumeration.

## 2.18 Input-determined output types

In one scope without maps or callable slots, suppose every variable
in a declaration occurs in an input. Outputs may contain variables.
Start with an empty set P₀. Form Pₙ₊₁ from the givens and the outputs
of all instances whose inputs are in Pₙ. Every layer is finite for a
finite library and finite givens. Each tuple of input terms determines
at most one binding per declaration by matching at the variable
occurrences. No bound on the size of the universe of types is required.

**Theorem 2.18.** Suppose the retained library contains every instance
enabled by Pₙ for n below the fuel limit. Every derivation within the
limit has its output in the corresponding layer and remains a derivation
in the retained library.

Induct on the derivation. Givens belong to every positive layer. For an
application, the induction hypotheses place all inputs in the preceding
layer and preserve their derivations. The enabled instance is retained
and its output enters the next layer. This argument applies to every
finite ground library under the stated inclusion assumption. It does
not establish any tie order.

The same conclusion holds when map candidates exist but no candidate
source sequence belongs to any Pₙ strictly below the fuel limit. In a
putative map derivation of depth n + 1, apply the induction hypothesis
to its source in the original scope. This gives a sequence in Pₙ,
contradicting the assumption. No hypothesis about the body scope is
needed. In particular, a sequence first produced at the final layer
can answer a query but cannot supply a map within the bound.

**First map layer.** Suppose the earliest candidate sequence in the
root layers appears at depth d and has a unique element type a.
Every map derivation within depth d + 1 must use this sequence.
Indeed, its source subderivation has depth at most d. The preceding
argument puts the source in its corresponding root layer, forcing
depth d and element a. The body therefore has only a as its given.
If this second scope has no candidate sequence below d, apply the
same retention argument there. Keeping every enabled instance through
depth d in both scopes and retaining a as a map candidate preserves
the map derivation. This gives no guarantee for deeper maps or
ordering between competing source types.

**Scoped closure.** For each context Γ let R₀(Γ) be empty. Build
Rₙ₊₁(Γ) from the givens and ordinary applications as for Pₙ₊₁, and
include seq(e) whenever seq(a) belongs to Rₙ(Γ) and e belongs to
Rₙ([a]). In particular the body cannot combine givens from two
different sources. This rule may include more sources than a particular
planner can enumerate. It ignores required positions and charges.

Every derivation of depth at most n has its result in Rₙ in the same
context. Induct on the derivation. The map case uses the source and
body induction hypotheses in their respective contexts. Consequently
absence excludes a witness, including at smaller depths by monotonicity.
Presence alone cannot determine the preferred plan. An unchanged layer
is a fixed point if all its source body closures have also stabilized.
Otherwise a later body may still add a result.

More generally, suppose that every candidate sequence reachable below
the bound has the same element a in the root context. Suppose also that
the singleton context [a] has no candidate source below the bound
minus one. The first-map retention argument applies to every map in
the root derivation. Induct on the root derivation, applying the
no-source argument to each body. Under the same closure and retention
conditions, one element scope suffices for the entire bound, even if
the same source occurs repeatedly.

For a single goal seq e at depth n + 1, restrict attention to sources
seq a in Rₙ at the root with e in Rₙ([a]). If this test admits exactly
one a, every successful final map must use it. Its position in the
candidate order is immaterial provided it occurs there. An ordinary
derivation of the source suffices for enumeration under complete
pattern matching on the ordinary rules. Reachability alone does not
establish that premise. When ordinary rules precede maps, an ordinary
body success at depth n needs complete children through n − 1.
A body miss cannot exclude a map at depth n.

**Order-independent scoped witnesses.** Suppose a finite decision graph
retains all derivations through the depth limit and checks ordinary rules
in their specified order before maps. Reverse the order of map alternatives
at each vertex and compare the two shallow witnesses at the same depth.
Reachability is independent of rule order. If the witnesses select
the same rule identifiers, each selected map has just one feasible rule
at its vertex and remaining depth. In a list of distinct feasible
identifiers, agreement between the first element and the first element
of the reverse implies a singleton list
(`NCA.unique_feasible_of_reverse_agreement`). This argument still
requires a separate check that the selected sources are enumerable.
With that check, the witness also wins in any permitted map order.
The result gives no order guarantee when the two witnesses differ.

**Source rank bounds.** In a singleton or root context, supplied
sequences precede ground sequence outputs in declaration order.
If the source oracle admits every type, further sequences are
enumerated by the open pattern search. Solutions rooted at ordinary
applications are visited in declaration order before solutions
rooted at maps. An ordinary derivation supplies an upper bound on
the first declaration that can enumerate the source. Permissive
reachability gives a lower bound by considering every eligible
application, even when its inputs were reached through maps that
the open search might not enumerate. If no such application is
reachable, the lower bound is the map tier. Relative order within a
declaration or within the map tier can remain unresolved.

For a feasible winner, if its upper rank is strictly below the
lower rank of every other possibly feasible source, its true rank
is strictly earlier than every competitor
(`NCA.precedes_of_disjoint_rank_bounds`). For a finite source oracle
the discovered types are ordered by identifier, so declaration rank
bounds apply only after establishing the open case. Enumeration of
the selected source is checked separately.

For binding order, rank distinct outputs by the first applicable
instance, ordering instances of one declaration by the previous layer's
input ranks as in §2.17. The order can keep changing after the set of
types stabilizes. For example, let the first declaration swap the two
parameters of a binary constructor, followed by two nullary declarations
giving the two orientations. Once both orientations are reachable the
first declaration reverses their order at every layer. The fixed-set
rank argument of Theorem 2.17 requires ranks determined by membership
alone.

## 2.19 Scoped forward grounding

Let every variable of every declaration, the types of its callable slots
included, occur in one of its inputs. A scope is a context Γ of givens
together with a fuel f. The root scope is the request's givens at the
requested fuel F. An instance in scope (Γ, f) whose slot asks for t from
the givens Δ opens the scope (Δ, f − 1). A sequence seq(a) derived in
(Γ, f) opens the element scope ([a], f − 1), where a map body over it is
planned. Contexts are compared as tuples, so equal tuples share one scope.
Breadth-first discovery meets each scope first at its greatest fuel, and
a scope met again at a smaller fuel adds nothing.

Each scope is grounded forward as in §2.18: the layers start from its
givens and add the outputs of all instances enabled by the preceding
layer. A map result is the extra rule of the scoped closure in §2.18:
seq(e) belongs to Γ when seq(a) does and e belongs to [a]. Since a map
result can enable further instances in Γ, and those can open further
scopes, the scopes are grounded in rounds. Round r grounds every scope
with the map results found before round r as additional givens. A result
whose derivation nests k maps is found by round k. Nesting is bounded by
the fuel, so F + 1 rounds find every result a derivation within F can
use. Adding a result as a given of every depth over-approximates the
layers, which only enlarges the retained set.

**Theorem 2.19 (scoped forward retention).** Let a pool assign to each
context and depth below the fuel bound a set of types. Suppose it
contains the givens, the output of every instance whose inputs it
contains at the preceding depth, and seq(e) whenever it contains seq(a)
in the context and e in [a] at the same depth. Suppose every instance it
so enables is retained, and every map candidate a whose sequence it
contains remains a candidate of the retained library. Then every
derivation within the bound has its result in the pool and remains a
derivation over the retained library.

Induct on the derivation. Givens are in the pool. An application's
inputs are in the pool at the preceding depth by the induction
hypothesis, so the instance is enabled, retained, and its output enters
the pool. For a map, the hypotheses place the source in the context's
pool and the body's result in the element scope's pool at the same
depth. The lift rule adds the map's result, and the candidate premise
keeps the element a candidate (`NCA.Derivable.forwardScoped`).

The theorem holds with callable slots too. Extend the model of §2.1: a
contract may declare slots, each a list of givens Δ and an output t, and
an application at depth n + 1 needs, besides its inputs, a derivation of
each t from its Δ at depth n, just as a map needs its body. Add to the
pool's hypotheses that an instance is enabled only when the pool holds
each slot's output in the slot's own givens at the preceding depth. The
induction step for an application then uses the slot scopes' pools as the
map step uses the element scope's (`NCA.SlotDerivable.forwardScoped`). A
library whose contracts have no slots derives exactly what the model of
§2.1 derives (`NCA.SlotDerivable.iff_derivable`).

**Proposition 2.19a (rounds).** Let round r derive without maps, taking as
extra givens of each context the map results of round r − 1: seq(e) in Γ
whenever round r − 1 derived a candidate's sequence seq(a) in Γ and e in
[a]. Every derivation within depth n is found by round n, so rounds 0 to F
find every result a derivation within the fuel F can use; and every
result of every round is a derivation at some depth.

A map at depth n + 1 has its source and body within depth n, so by
induction round n derived both and round n + 1 knows the map's result;
applications and slots need only the rounds' monotonicity, since a later
round knows every result an earlier one knew
(`NCA.SlotDerivable.rounds`). Conversely, an extra given of round r + 1
comes from a source and a body of round r, which by induction are
derivations, at depths that a common greater depth covers
(`NCA.RoundDerivable.sound`). The extra givens hold at every depth, which
only enlarges the retained set.

The candidate premise holds when a sequence that only a map produces is
not a candidate of a declaration left out of the retained set.
Differential tests compare the retained library against the reference
search on that point. The theorems say nothing about tie order or
prices. A planner that orders the retained instances as the reference
orders declarations keeps its choices. A pool that exceeds the memory
allowed is reported as a resource limit, not as a missing route. That
the native grounding computes such a pool, and the rounds as defined
here, rests on `tests/planner/test_slot_grounding.py`, which compares its
plans with the reference searches; the proofs concern the model, not the
kernel.

[Theory index](../../THEORY.md)
