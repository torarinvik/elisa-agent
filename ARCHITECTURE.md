# Architecture

Maps the theory indexed in [THEORY.md](THEORY.md) to Lean declarations and core
interfaces. The proof-debt table distinguishes conditional mathematical models
from verified implementation behavior. Mathematical arguments belong in the
topic chapters; predictions and measurements belong in the research diary.

The design the system is being built toward is pictured in
[README.md](README.md); the parts of it not yet implemented are listed there.

Build and check the proofs with `cd lean && lake exe cache get && lake build`;
run the Python tests with `uv run pytest`.

The bounded dynamics planner can retain the source state key of each action
in a shortest path (`planner.dynamics.PlanFollower`). The external structural
library’s `TransitionConcept` holds this path in working memory and offers its
next action to the thinking loop with a caller-supplied confidence estimate.
Its continuation concept checks the current observation under a separate cost
allowance. The suffix-validity assumption is formalized by `NCA.plan_taken_up`
in §73.12.

`Kernel.install` appends providers between decisions. `Kernel.templates.candidates`
binds typed observation messages to manifest signatures and groups providers of the
same signature. `Request.provider` selects a versioned provider with positional
operands. The resolver checks its signature and plans any callable slots.
`Kernel.plan` checks a proposal without acquiring or executing an expert.
An interpreter request marks its incoming answer as a required operand, so an
earlier constant cannot mask a compatible interpreter. Unqualified requests
follow the existing stable planner. The external structural
package supplies the learned request-value concept and durable provider evidence.

`choosing.Chooser` orders the concepts the thinking loop asks by how well each
suits the situation (§83). A host gives it a description of the working memory;
`choosing.Keys` compares it with the key each expert was installed with, and
`choosing.fitting` keeps those whose contracts the messages meet. An expert with a
`route` method leads to further experts and the situation they are to look at
(§84); the highest chance per cost among waiting branch heads
comes first. Exploration can promote one offer per branch. It spends only
when the offer executes. Credit follows the selected response through its
actual router invocations across repeated passes. The external
`nca-recogniser` package learns the description from the cases experts came with.

`choosing.NativeChooser` (`src/nca/choosing/native.py`) runs the same choice
for native experts in Elisa, a batch of observations per call (`run_routed`
in the episodes kernel, `src/nca/native/choosing/`). Experts belong to numbered groups, and
each observation starts in group 0. The chooser validates the initial key,
type names, cost, group numbers and signal values before assigning an expert
slot. A native describer writes the
description of each situation as little-endian doubles. Learn's
`estimation/similarity.elisa` computes cosine similarity, rescaling the
vectors when their squared norms overflow or underflow. A zero vector
has similarity zero. Agent caches the key norm hints for the batch and weighs the keys
of a group's experts that fit the situation's type, normalizes their chances,
ranks them by chance per cost with the earlier installed first among equals,
and lets the first `offered` wait as a branch. For sharpness above 350,
the chooser centers Learn's softmax weights on the best eligible cosine
before scaling. An expert without keys contributes one score of −1.
This keeps at least one nonzero contribution whenever an expert fits.
A router is a native expert
that writes the situation for the group it leads to; that group's branch
waits at the router's chance times its own. Branch heads share one heap by
urgency, ties going to the earlier turn, as in `Choice`. Experts are asked
until one confirms with its belief times its confidence at the threshold,
none waits, or the next would pass the batch or step budget. Records of what
accepted answers were paid are published only when the whole batch succeeds.

A `NativeChooser` snapshot records which routing configuration owns the
learned columns. Restore checks layout and configuration before copying.
Native registrations can share snapshots when the ordered library paths, file digests,
type names, costs, groups, keys, description settings and exploration
parameters match. Hosted callbacks bind a snapshot to its original chooser.
Snapshots without this information cannot be restored. Equality still
compares learned values so independent implementations can be compared.
Registration reads each distinct native path once per chooser. Missing or
unreadable files fail registration. Snapshot and restore reuse the recorded
digests. Keep registered files immutable because a loaded handle can outlive
a path replacement. For self-contained libraries, `agents.blob(agents.admit_blob(path))`
provides a path named by content. Version external weights and dependencies
separately. Older snapshots without library digests cannot establish compatibility.

Native callers can supply an expert for an empty library path by installing
a static `Native::HostStep` handler around `Native::run_routed_controlled`.
The handler receives the expert index, message, previous answer, output
buffer and one confidence slot. Return `null` for an unavailable expert,
zero to abstain, or the number of output bytes written. Negative lengths,
lengths beyond capacity and confidence outside [0, 1] fail the batch.
The search owns the budget and publishes evidence only on success.
`Native::run_routed` installs the library-only handler. The standalone
[chooser test](tests/native/choosing.elisa) checks that a static host and
the corresponding library produce the same answers, costs and exploration state.

An installed `episodes.HostedExpert` is a Python expert with an empty path
(§93.5): `run_routed_hosted` gives Elisa the chooser's `_host`, a callable
through which Elisa calls the expert's step with its index, its views lent as
copies by the compiler's callable parameters. It is chosen, asked and charged
its cost in Elisa as a library is; a step that raises or returns no length
answers -1, so the batch fails, nothing is published, and the run raises what
the step raised.
A group given an exploring with `explore` asks one expert out of its turn as
`Chooser(exploring=)` would (§87.5): Elisa ranks the whole order, weighs each
expert's gap against the trusted bonus of the signals (a value given with
each expert, or how seldom or how long ago it was asked, counting every
asking), proposes within the allowance, admits a waiting proposal only while
the allowance still covers it, commits it when its expert is asked, credits
the way to the accepted answer and pays each explored expert by the
observation's feedback. The allowances, trusts and asking counts live in
host arrays and, like the records, are published only when the batch
succeeds; `snapshot` and `restore` copy them. `tests/native/test_native_choosing.py`
compares it with `Chooser`, `Keys`, `Records`, `Router`, `Exploring`,
`Counts` and `thinking.think` over random libraries, including routers that
lead back into their own groups and explorings shared by several groups;
choices, outputs and accounting agree exactly, allowances and trusts to
within the single-precision key weights of `Keys`. `tests/native/choosing.elisa`
runs an exploring batch without CPython and checks the outcome, records and
exploring state against the values Python gives. Expert libraries are
opened for each call and closed after it; most of a native batch's time goes
to the system loader.

The [selective inquiry diagram](docs/selective-inquiry-architecture.png) shows
the two decisions in the deferred-cue deployments. The structural expert
package exposes save and exact-key lookup through separate manifests, backed
by a host-provisioned [durable store](src/nca/memory/channels.py).
Saving admits a typed observation before working memory expires. At a later
query the chooser can act, recall the admitted value, or consult a fresh expert.
A lookup returns a typed result, including an explicit miss. A returned reading
can change the next decision. The store holds records under a byte budget.
The legacy SQLite schema 4 binds each channel to either records or pages. It imports schemas
1 and 2 with their append cursors and infers the kind of each nonempty
schema 3 channel, rejecting mixed channels. Empty channels retain their
high-water marks. The single-channel `MemoryStore` API remains available.

A working-memory advance expires pages, admits the pending batch and moves
the clock in one native checkpoint. A rejected write leaves the previous clock,
scratchpad and pending writes intact. Pinned pages survive reopening. The
resident budget covers cached encodings, excluding pending writes, returned
values, transient query results and policy metadata. Each read decodes a
fresh snapshot under the host codec's round-trip and isolation assumptions.
The chooser's checkpoint separately retains estimates of subsequent demand
and realized returns. The two SQLite symbols in the diagram refer to the same
store before and after the delay.

The shared next-action model exposes the complete scored menu with
`InquiryPolicy.predictions(state, prices)`. The structural package's
`priced_actions` builds that menu from primitives and bound kernel requests.
Each request identifies the provider, result type and working-memory operand
slots. A host can publish short-term scratch and durable memory reads and writes
with `keyed_memory_providers`; other installed operations enter through their
own manifests. A new result can bind the next operation after the menu is
rebuilt. The manifest index proposes ground calls and the kernel checks their
execution requirements. Hosts can bound search work and the number of requests.
Scores express estimated action values and can be inspected before execution.

A host can record executed operations as structural `Event` values with a
decision tick and observable input and output identities. The optional
structural expert library's `ProcedureEvidence` mines triples whose later
operation feeds its successor across a delay from the first operation.
It ranks candidates by realized episode return and counts each candidate once
per episode. The experimental host tests incremental value on fresh placements
before installing a `ProcedureExpert`. Its manifest binds a current item and
returns a serializable `Pending` cursor. The chooser keeps acting while the
cursor waits. When a compatible binding reappears, `Pending.continuations`
can propose the later operation, a successor bound from the paid reply, or an
affordable manifest-compatible conversion. The host scores concrete proposals,
executes their constituent calls, and owns the checkpoint and accounting.

The same library's `ObservedTransition` represents public inventory and
legal-menu differences, including newly enabled choices. `EffectEstimates`
estimates their frequencies from executed operations. For a compatible
signature, `ranked_product` retrieves a bounded prefix from separately ranked
provider and operand lists. Its ranking assumes additive axis scores. Building
those lists, obtaining provider examples and maintaining the working-memory
index have separate costs. The Concentration and record-resolution packages
own their environments and payload semantics.

For concurrent work, the external structural library's `substitutions`
groups live choices by an observable binding and recursively replaces
supported adjacent pairs. Each `Composition` can contain earlier compositions.
`select_projection` compares candidate bindings using the contents of
subsequent paid lookups. `ConditionalSuccessors` counts which choices followed
a public result class. In the host these proposals compete with the primitive
and memory menus. An `Activations` frame holds a stack and an instance binding.
The host can suspend one instance while others advance, then resume or abandon
the selected instance. It can expand several levels within a traversal budget,
or use `pending` and `enter` to offer and price each child independently.

`BoundedChoices` interleaves the operand lists of compatible ground signatures
and refreshes its index on kernel installation. Mixed or higher-order libraries
use the kernel template matcher. The kernel type-checks a request naming a
particular provider and its operands. It builds the general producer index
when it needs to plan an unbound request or fill a module slot. This keeps
the cold cost of explicitly bound slotless calls independent of constructing
the general planning index.

`OpportunityModel` estimates both realized remaining return and the outcomes
of an action followed by a bounded search over observed successor menus.
The host supplies public context, quoted costs, outcomes and feasible actions.
`ServiceDirectory` retains bounded outcome evidence and residency separately.
A host can amortize a cold load across expected uses, update evidence from a
paid example or terminal result, and release a chosen resident while retaining
its past outcomes. Experimental deployments supply the change process,
publication formats, deadlines and domain experts.

In changing-service deployments, the external structural package's
`DelayedBelief` updates a two-condition model using purchased readings and
delayed outcomes of executed actions. A bounded suffix lets a delayed
observation update the decision at which it originated. `checking_values`
scores each legal option by current expected utility, quoted cost and the
estimated value of its evidence over the remaining service horizon. Setting
the information horizon to zero gives the myopic comparison. The host supplies
the learned likelihoods and service values. The continuation estimate
approximates the benefit before other observations arrive.

## Map

| THEORY.md | Lean (`lean/NCA/`) | Python (`src/nca/`) |
|---|---|---|
| [§1 Types and contracts](theory/foundations/01-types-and-contracts.md) | `Contract`, `Terms` | `abi`, `registry` |
| [§2 Planning](theory/foundations/02-planning.md) | `Planner`, `Check`, `Terms`, `Unification`, `PatternSearch` | `planner.plan`, `router.infer` |
| [§2.13 Proposal-only libraries and retained certificates](theory/foundations/02-planning.md#213-proposal-only-libraries-and-retained-certificates) | `Reliability/SampledGate`, `Reliability/Occam` | `retention.ensembles.EnsembleSearch`; external `nca_structural_experts.reuse` and `nca-procedural-families: benchmarks.curriculum_checkpoint` |
| [§3 Routing stability](theory/foundations/03-routing-stability.md) | `Routing` | `planner.plan_stable` |
| [§4 Compositional reliability](theory/reliability/04-compositional-reliability.md) | `Reliability` | |
| [§5 Reliability under distribution shift](theory/reliability/05-reliability-under-distribution-shift.md) | `Shift` | `nca_arithmetic.pipeline` |
| [§6 Handwritten-arithmetic pipeline](theory/studies/06-algorithms-of-the-handwritten-arithmetic-pipeline.md) | | `nca_arithmetic.segmenter`, `nca_arithmetic.symbols`, `nca_arithmetic.digit_recognizer`, `nca_arithmetic.operator_recognizer` |
| [§7 Measuring accumulation](theory/studies/07-measuring-accumulation.md) | `Routing` | `nca_arithmetic.accumulation` |
| [§8 Explicit route upgrades](theory/evidence/08-explicit-route-upgrades.md) | `Upgrade` | `router.Router`, `router.sign_test` |
| [§9 Module substitution](theory/evidence/09-module-substitution.md) | `Substitution` | `nca_arithmetic.substitution` |
| [§10 Complementarity](theory/studies/10-complementarity.md) | | `nca_arithmetic.complementarity` |
| [§11 Evaluation methodology](theory/studies/11-evaluation-methodology.md) | | `nca_arithmetic.expressions`, `stats` |
| [§12 Lazy loading and discovery](theory/foundations/12-lazy-loading-and-scalable-discovery.md) | `Loading`, `Pruning`, `Eliminators`, `Eviction` | `loader`, `index`, `planner.plan_stable_indexed`, `registry`, `kernel`, `nca_arithmetic.scaling` |
| [§13 Efficiency](theory/foundations/13-efficiency.md) | `Cost`, `MinCost`, `Pareto` | `optimize`, `nca_arithmetic.efficiency`, `workspace` |
| [§14 Kernel-mediated requests](theory/foundations/14-kernel-mediated-requests-and-refinement.md) | `Request`, `Cascade`, `Demand`, `Continuation`, `Exchange` | `kernel`, `runtime`, `modules.refinement`, `nca_arithmetic.cascade` |
| [§15 Normalization against shift](theory/reliability/15-normalization-against-shift.md) | `Normalize` | `nca_arithmetic.normalizer`, `nca_arithmetic.baseline` |
| [§16 Knowing when to be unsure](theory/reliability/16-knowing-when-to-be-unsure.md) | `Selective`, `Demand`, `Practice` | `ladder`, `selective`, `nca_arithmetic.practice` |
| [§17 Calibration under shift](theory/reliability/17-calibration-under-distribution-shift.md) | `Calibration` | `nca_arithmetic.certify` |
| [§18 Noisy Boolean formulas](theory/studies/18-a-second-domain-noisy-boolean-formulas.md) | `Certificate` | `prefix`, `modules.edit`, `nca_boolean.logic`, `nca_boolean.formulas`, `nca_boolean.words` |
| [§19 Error detection by the format](theory/decoding/19-error-detection-by-the-format.md) | `Detection` | `prefix`, `shares`, `nca_boolean.logic`, `nca_boolean.formulas` |
| [§20 Higher-order experts, budgets](theory/foundations/20-higher-order-experts-and-budgeted-requests.md) | `Slots`, `Continuation`, `Relevance` | `modules.combinators`, `optimize`, `kernel`, `runtime` |
| [§21 Decoding by the format](theory/decoding/21-decoding-by-the-format.md) | `Decoding` | `decoding.decode`, `prefix.PrefixEvaluator` (`decode`), `native.decoding` |
| [§22 Abstaining early](theory/reliability/22-abstaining-early.md) | `Detection` | `selective` (`floors`), `prefix.PrefixEvaluator.floor`, `ladder` |
| [§23 Efficient decoding](theory/decoding/23-efficient-decoding.md) | `Banding` | `decoding.decode_banded`, `decoding.Split` (references), `native.decoding` (exact passes) |
| [§24 When the prior is wrong](theory/decoding/24-when-the-prior-is-wrong.md) | `Misspecification` | not implemented |
| [§25 Climbing order and stopping](theory/reliability/25-which-word-to-climb-and-when-to-stop.md) | `Stopping` | `ladder.stopping_rule` |
| [§26 Composing cascades](theory/reliability/26-composing-cascades.md) | `Composition` | not implemented |
| [§27 Priors as experts](theory/decoding/27-priors-as-experts.md) | `Product`, `Decoding` | `priors.ArityPrior`, `priors.select_prior`, `nca_boolean.words`, `nca_boolean.logic` |
| [§28 Packages as experts](theory/foundations/28-packages-as-experts.md) | `Package`, `Loaders` | `objects`, `objects.loaders`, `packages`, `cache` |
| [§29 Types as objects](theory/foundations/29-types-as-objects.md) | `Refinement` | `objects.Constructor`, `packages.Upcast`, `domains.*.types` |
| [§30 Selection by evidence](theory/evidence/30-selection-by-evidence.md) | `Selection`, `Calibration` | `evidence` |
| [§31 Composing uncertainty](theory/reliability/31-composing-uncertainty.md) | `Risk`, `Pareto` | `evidence.route_risk`, `evidence.error_bound`, `evidence.rates`, `evidence.route_bound`, `packages.charge`, `optimize.plan_pareto` |
| [§32 Trust](theory/evidence/32-trust.md) | `Trust`, `Spot` | `evidence.trust`, `objects.Attestation.signature`, `evidence.Issuers`, `cache.ResultCache` (checks), `evidence.purity` |
| [§33 Per-input risk on any route](theory/reliability/33-per-input-risk.md) | `Selective`, `Risk` | `runtime.RiskLedger`, `ladder.Calibrated`, `evidence.answer_within`, `evidence.exact_by`, `evidence.refine_within`, `modules.refinement.Escalating` |
| [§34 Compiled routes](theory/foundations/34-compiled-routes.md) | `Batch` | `compile.compile_route`, `compile.NotCompilable`, `evidence.refine_batch`, `loader.LazyExpert.invoke_batch` |
| [§35 Calibration audits](theory/reliability/35-calibration-audits.md) | `Audit` | `evidence.Audit`, `evidence.audit`, `evidence.recalibrate` |
| [§36 Acquiring experts](theory/evidence/36-acquisition.md) | `Acquire` | `evidence.hotspots`, `evidence.acquire`, `evidence.Acquisition` |
| [§37 Calibration by groups of inputs](theory/reliability/37-grouped-calibration.md) | `Grouped` | `evidence.grouped.Grouped`, `evidence.grouped.fit_groups` |
| [§38 In-situ audits](theory/reliability/38-in-situ-audits.md) | `Sampling` | `runtime.Invocation`, `RiskLedger.invocations`, `evidence.sample_invocations`, `evidence.audit_invocations`, `Escalating.answering` |
| [§39 Answering over alternatives](theory/reliability/39-alternatives.md) | `Alternatives` | `evidence.alternatives.answer_over_alternatives`, `evidence.alternatives.Choice`, `evidence.alternatives.Tabled`, `evidence.alternatives.fit_table` |
| [§40 Audits by agreement](theory/reliability/40-agreement-audits.md) | `Agreement` | `evidence.cross_audit` |
| [§41 Verification](theory/reliability/41-verification.md) | `Verification` | `evidence.verification.answer_verified`, `evidence.verification.verified_bound`, `evidence.verification.verifier_rates` |

`prefix.PrefixEvaluator` reads per-position distributions over any
`RankedVocabulary` as a prefix term and evaluates it with semantics the domain
supplies; it carries the certificate, detection, correction and prior accounts
and their floors, so any domain whose answers are terms over a ranked alphabet
gets them by supplying its vocabulary, its semantics and, optionally, its
short-circuit rule. `nca_boolean.words.FormulaEvaluator` is the Boolean
instance. `nca_standard_experts.edit.EditDistanceReader` reads noisy strings against any
vocabulary. Formula data generation lives in `nca_boolean.formulas`; counter
decoding and incremental bands live in `decoding`; weighted automata and prior
selection live in `priors`. Agent owns the path recurrences and posterior
normalization tolerance. Full decoding and incremental partitions share
that tolerance through `native/decoding_parts/log_weights.elisa.inc`.
Learn's `LogWeights::valid` checks the weights for both the exported
validator and batch decoding. Agent decides whether to retry an individual
sequence. Learn's `estimation/log_weights.elisa` supplies stable log addition, also
used for causal inference, and checks rounding in path sums and products.
Agent supplies the tolerance, distinguishes tilt overflow from lost precision
and gives a zero-mass edge precedence over an earlier arithmetic failure.
For full and incremental tail estimates, Agent selects the reference entry and
maintains the block cache. Learn's `LogWeights::excluding` computes each
row's remaining log mass without subtracting nearly equal totals.
Both native summaries return an empty result for malformed row shapes or
out-of-range references in the requested span. A block refresh validates
that span before changing any cache entry.
Python reference implementations support validation and fallback.

`decoding.cursors` implements the incremental `Split` and `CertifiedSplit`
tables; the `decoding` package retains whole-sequence passes, band selection,
shared backend selection and the public cursor exports. `prefix.vocabulary`
owns ranked vocabulary declarations and readout helpers; the `prefix` package
retains correction state, evaluation and its public vocabulary exports. Each
package initializes shared definitions before loading its implementation module.

## Native episodes

[Native::run](src/nca/native/experts.elisa.inc) executes a sequence of nonempty
byte messages for one pair of caller-defined type identifiers. Register an
ordered array of experts with library paths, exact type identifiers and
positive integer costs. Use trusted libraries only. The runtime uses the
process dynamic loader on macOS or Linux. It provides no sandbox and trusts
the declared cost, types and memory safety of each library.

A library exports the following synchronous Elisa function under the C ABI.
Each view crosses as a pointer followed by a native-size length. The expert
borrows all storage for one call, writes up to the supplied capacity and
sets confidence in [0, 1]. Return the byte count, zero for abstention or a
negative value for failure. The previous output is empty on the first call.

```elisa
export fn nca_step_v1(input: view[u8], previous: view[u8], output: mutable view[u8], confidence: mutable f64&) -> i64 = apply
```

Among affordable matching experts, the first maximum of reliability divided
by cost wins. Reliability is (1 + reward sum) / (1 + reward count).
An invocation consumes its cost even on abstention. A nonempty answer becomes
working memory if reliability times reported confidence meets the threshold.
Only accepted answers with observed feedback update evidence. Feedback is
in [0, 1] or -1 for missing. This heuristic has no calibration guarantee.
[§20.24](theory/foundations/20-higher-order-experts-and-budgeted-requests.md#2024-accounting-for-budgeted-episodes)
models the counters in `Native::run`. The Lean ledger counts each accepted
non-missing reward as one update across all experts. It treats selection
and acceptance as inputs. [The differential tests](tests/native/test_episodes.py)
check the concrete selection, working memory, feedback and signed budget
boundary. The proof does not verify the loader, floating-point scores or
generated code.

Libraries open on demand and close at episode end. A failed batch leaves
evidence unchanged. Discard scratch outputs on error. External side effects
cannot be rolled back. Supply disjoint buffers and one capacity-sized output
slot per observation.

[`PlannedSession`](src/nca/episodes.py) installs the same ordered catalog
in the planner and executor. A successful planner batch can supply a
packed row directly to `Native::advance_witness`. With the synchronous
unary ABI, the row is either a miss, a given, or a given followed by
ground unary registrations. Elisa validates the given tokens, child
ordinals, registration indices and the full type chain before opening a
library. A chain that exceeds the budget makes no calls. If an expert
abstains, only invocations already made consume budget. A given-only
row forwards the observation as a zero-cost result with no feedback.
Maps, polymorphic calls and joins use the graph or sequence interfaces.

[`GraphSession`](src/nca/episodes.py) consumes packed witnesses
with multiple input ports. It compiles a child-first witness into an
ordered invocation tape in Elisa. A repeated child ordinal is expanded
at every occurrence, preserving evaluation order, calls and prices.
The full plan price and workspace requirements are checked before any
expert library is opened. Caller-supplied scratch holds an observation
and a capacity-sized slot per intermediate application occurrence.
The operation limit bounds tape expansion independently of byte capacity.
For polymorphic registrations it also bounds the total retained type
tokens. Elisa reads each binding as a complete ground prefix term,
compares the substituted input patterns with the children's types, and
checks the substituted root against the requested result. The checked
tape keeps the original registration indices and uses the same ABI and
executor as a ground tape. Use `prepare` to amortize instantiation over
recurring batches. The current planner requires variables determined
by both inputs and output, with no callable slots.
[`instanceMatches_iff`](lean/NCA/Execution/Episode.lean) proves the
comparison law for already parsed token blocks. Executable tests
cover actual parsing, mismatched bindings and execution.

`GraphSession.prepare` snapshots a validated witness and its budget
into an invocation tape. `PreparedGraph.run` accepts new observations
with the same row and port shape. It reuses scratch and output buffers
and returns the ordinary packed results. The Python bridge passes
numeric columns and a byte buffer of terminated library paths.
Elisa checks path bounds, stack shape and prices on every call.
Pair low-level prepared tapes with their original typed catalogs.
Use separate instances and disjoint buffers for concurrent batches.

ABI v2 receives the initialized value arena and two parallel arrays of
start and exclusive end offsets in contract port order. Offsets can
repeat and need not be increasing. A zero-input expert receives empty
offset arrays. The previous accepted goal value is supplied only at the
root within the current batch. Ordered spans and the output storage are
borrowed for the call. Unary ABI v1 registrations can run beside v2
registrations. A runner binds each expert's step once, when its library
loads, as one of three forms: one message, ordered ports, or ports with
slot calls (`BoundStep` in `src/nca/native/experts.elisa.inc`). Graph,
mapped-graph and slotted execution and witness search call through that
bound form. The planner and runner share a local type catalog, and
input types in a graph observation must be distinct because this witness
format names givens by type. Graph execution does not assign per-expert
reward from the final answer. Sequence maps use their own entry points.
Callable slots remain outside this execution path.

```elisa
export fn nca_step_v2(storage: view[u8], starts: view[i64], stops: view[i64], previous: view[u8], output: mutable view[u8], confidence: mutable f64&) -> i64 = apply
```

[`GraphSession.prepare_sequence_map`](src/nca/episodes.py) accepts a root
`Map` witness whose source is the supplied sequence and whose body is an
ordinary graph. Elisa removes the source record and checks the body against
the singleton element context before compiling its tape. Each element
starts with fresh execution state. Prior answers from other elements are
unavailable. The whole map must fit the budget before dispatch. A rejected
element suppresses publication of the sequence. Completed calls still
consume their declared costs.

The byte format begins with an eight-byte little-endian element count.
Each element has an eight-byte little-endian length followed by that
many bytes. Lengths are positive and all words fit in signed 64-bit
integers. An empty sequence has only the count word. A nested sequence
can be carried in an element span.

A package declares native implementations of its own modules with
[`nca.registration.implements`](src/nca/registration.py), a mapping from
module reference (`id@version`) to `PortExpert`, attached to its installer.
`nca.registration.ports` finds them by package without importing the
libraries or checking that they exist, so a graph session can pair each
planning module with its library. `python -m nca.native --package NAME`
builds every source of a package that exports a pymodule as a Python
extension and every source that exports `nca_step_v1`, `nca_step_v2`,
`nca_step_v3` or the learner entry `nca_fit_v1` as a standalone library
beside it; sources exporting none are parts that others include. `tests/native/test_native_build.py` and
`tests/native/test_episodes.py` cover both.

An expert that asks for sub-results while it works (§14, continuation
requests) performs the effect `Requests.ask` of
[`native/abi/expert_requests.elisa`](src/nca/native/abi/expert_requests.elisa)
and goes on with the reply. Its handler suspends the computation inside the
expert's own library and gives the caller a one-shot ticket, so nothing is
ever suspended through another library's frames. Such a library exports
`nca_request_begin_v1`, `nca_request_resume_v1` and
`nca_request_cancel_v1`. The host decodes the integer status into
`TurnState` at the library boundary. Only a question carries a pending
ticket. It binds the cell and generation to the originating library's
resume and cancel entries. Neither operation accepts a second library.
The host gives begin, resume and cancel addresses distinct nominal types.
This prevents mixing entry roles after lookup. The loader still trusts
the signatures exported under the versioned symbol names.
A provider accepts an answer with confidence in [0, 1] or an abstention
with zero confidence and no bytes. Any other reply consumes the ticket,
cancels the continuation and returns `Failed` without delivering the reply
to the expert. The provider checks the generation and claims the continuation once,
including when a caller retries a stale ticket. The host must keep the
library loaded until all its tickets are settled. It requires one delivery whose port
ends partition all supplied bytes in order. An answer has exactly one
port and confidence in [0, 1]. A malformed question is cancelled before
routing, so its suspended invocation can release its resources.
The host checks the number of input ports against the root signature
before charging an invocation. An undeclared question or a question with
the wrong number of ports cancels the asking invocation. Its charge and
earlier exchanges remain in the ledger. The invalid question never reaches
another expert or the outside handler. Port contents are opaque to the host.
[`native/requests/nested_requests.elisa.inc`](src/nca/native/requests/nested_requests.elisa.inc)
serves the questions from the installed experts, to any depth, within a
budget and a limit on how often one expert may wait in a chain (Theorem
14.21). Only positive prices are eligible. The cheapest affordable
matching registration wins, with ties settled by registration order.
The host refuses an inquiry without dispatch if the inherited spending
is negative or above budget, the occurrence limit is negative, or the
waiting chain names an unknown registration or exceeds that limit.
Checking prices against the remaining budget before addition keeps
the cumulative charge representable even at the maximum signed budget.

Each inquiry counts the waiting invocations of each registered
expert once on entry and updates that count on descent and return. A
suspended inquiry retains its own counters. Sibling calls can reuse an
expert once it returns. Checking the limit takes constant time per candidate,
with one counter per registered expert and a continuation frame per level.
What no expert may answer goes to the effect `Outside`, which the
caller handles at once or suspends with every expert that waits. The
request loop carries the cumulative cost and exchange array forward from
each child before appending the parent's exchange. Continuing with a
previous ledger preserves its entries and charges against the same budget.
The recorded exchanges run an expert again without the others (Theorem 14.19).
Replay checks the request number and port contents for every exchange at
the selected depth. A faithful replay must finish with an answer or an
abstention after exactly those exchanges. On divergence or provider failure,
the host releases any pending request and withholds partial answers.

Use `NestedRequests::replayed_result` with the original catalog, completed
result and original input ports. The result records the root registration,
depth and exchange bounds, even when the ledger already contains earlier
calls. Replay checks all three entry addresses at that registration before
dispatching through the live catalog. It compares the final answer or
abstention, confidence and every output byte with the recorded reply,
even for a call that asked no questions. A discrepancy returns an
unfaithful replay with no answer. Keep the libraries loaded and the
catalog and ledger unchanged. Address comparisons cannot distinguish
instances sharing entry points or detect address reuse after reload.
A suspended inquiry or a root handled entirely by `Outside` has no expert
invocation to replay.

For manual replay of a single invocation, pass `NestedRequests::replayed_by`
the original catalog, the registration index and a borrowed slice covering
one invocation. Save the ledger length before and after the call as slice
bounds. Child exchanges precede the parent exchange that records their
answer. Before dispatch, the host checks that the slice ends at the
requested depth, contains no ancestors, and names the selected registration
at that depth. It also checks the registration's input count and the
request numbers and port counts at that depth. The lower-level
`replayed` entry has no catalog and checks only the recorded conversation.
An invocation with no questions has an empty slice. The
caller remains responsible for the original catalog order and slice
boundaries. Depth alone cannot distinguish siblings or successive roots.
The theorems are of the `Prog` model; `tests/native/requests` checks the
implementation with two libraries that ask each other, without CPython.
The host runs at `-O0` and `-O2` with both compilers. At `-O0`, Stage0
retains formatter references alongside its embedded arena. The test links
a shared library built from `ELISA_RUNTIME_OBJ` to supply these symbols.
At `-O2` it needs only `runtime/profile_hooks.c` from `ELISA_STAGE0_SOURCE_ROOT`.

An expert whose contract has slots (§20.2) implements ABI version 3:
version 2 with a `SlotCalls` table, declared with `Slots::call` in
[`native/abi/expert_abi.elisa`](src/nca/native/abi/expert_abi.elisa),
which every kernel and expert build finds through `-I`.
[`nca.runtime.slots.SlotRoute`](src/nca/runtime/slots.py) compiles a
ground plan, maps excepted, once into bodies as §20.27 lays them out, and
`run_slotted_graph` ([`native/graphs/slots.elisa.inc`](src/nca/native/graphs/slots.elisa.inc))
runs a batch in one call. A slot call runs its filling's body in Elisa,
charging each application before its expert runs; a call the runtime
refuses, or a budget run out, stops the batch, and the expert should
then abstain. Proposition 20.27 is proved of the ledger model, not of
the kernel: `tests/runtime/test_native_slots.py` compares the kernel
with a reference evaluation on 40 random plans, budgets that run out
included, and checks refused programs.

Validation computes each body's peak operand count. A single application
that forwards all inputs once in order borrows the caller's input spans
and writes directly to its output. Other bodies use span tables sized to
the validated peak. Both paths charge the same ledger and restore the
enclosing call site on return. A reusable Python workspace also retains
the three result counters. In five samples, `execution.slots:choosing`
reported 0.75–0.95% outside Elisa at 0.121–0.131 ms per batch of 4,096
observations and 10,240 applications, with one crossing per batch.

Both compilers use explicit worklists. The Python adapter opens slot
fillings depth first. Elisa delays each application until its arguments
have been emitted and requires every child to precede its parent in the
encoded plan. Compilation depth therefore depends on available storage.
During execution, nested ABI 3 callbacks still consume native stack.

Planned batches reach the runtime without decoding a plan.
[ScopedBatch::slotted](src/nca/native/planning_parts/slotted_programs.elisa.inc)
compiles every encoded plan of a batch into a program in one call: given
nodes become argument codes, an application its arguments' codes and its
call, and each slot a later body over the slot's input patterns grounded
under the application's binding. A map, or a module without a call, gives
the request the status `unsupported`. `SlotCalls` builds the call columns of
a library and its implementations once, `SlotObservations` packs a batch of
observations for each request once, and `SlotPrograms.run_all` runs every
program in one call of `run_slotted_programs`, which checks every program
and its observations before any expert runs, gives each program its own
budget, and loads each expert once for the batch.
`tests/runtime/test_native_slots.py` compares the compiled programs with
`SlotRoute` on the decoded plans, generic slots grounded under their
bindings and budgets that run out included, and the batch call with the
programs run one by one.

`GraphSession.prepare_computed_map` splits a root map witness with an
ordinary source graph into two typed tapes. The source sees the original
input ports and writes the sequence into caller-provided storage. The
body receives one element at a time. Both tapes are checked before the
source can run. The source is charged first, then the executor checks
the body against the remaining budget and the produced element count.
An unaffordable body leaves the source charge in the result. The
confidence threshold is applied separately to the source and each
element's body. As with other native episodes, a batch error discards
scratch results and cannot undo external effects.

With `nested=True`, the computed root source produces a nested frame.
The inner maps must each use the sequence supplied by their scope.
Elisa scans the produced frame and reserves the combined leaf price
from the remaining budget before any leaf runs. Set `element_capacity`
to the final leaf capacity. The source and output buffers bound their
respective complete frames.
[`computed_branch_reservation`](lean/NCA/Execution/Episode.lean) applies
the flattened branch price law to the remaining-budget test.

Both map entry points support ground instances of polymorphic expert
contracts. The splitter reads the number of binding fields from the
registered patterns. It copies those fields intact and remaps child
ordinals. The graph tape compiler checks each resulting branch with
its own input context before execution. The same runtime and byte
framing serve both ground and polymorphic tapes.
[`remap_preserves_witness_fields`](lean/NCA/Execution/Episode.lean)
gives the row-level preservation property once the boundary is known.

`GraphSession.prepare_nested_map` accepts a root map whose body can
contain further maps directly, with each source supplied by its local
scope. Each level checks the supplied type and the map's element type.
The final body is a checked graph and can contain polymorphic calls.
Elisa scans the entire input with an explicit stack, counts the leaves,
and reserves their combined price and framed output capacity before
opening a library. It executes the leaves as one batch in sequence
order, with independent confidence and prior-answer state. The packer
preserves branch order and empty branches, and rewrites byte lengths
after mapping. Nesting is bounded by the supplied witness and storage
budgets.
[`flattened_branch_price`](lean/NCA/Execution/Episode.lean) proves the
price identity at each level. The framing and scope checks have
standalone and Python API tests.

`GraphSession.prepare_inner_computed_map` accepts a supplied outer
sequence with a computed source in its body map. It checks both inner
tapes and the entire outer frame before dispatch. Elisa runs sources
in outer order, charging each source against the shared budget before
checking that its produced leaf batch fits. An abstention or an
unaffordable body suppresses publication of the outer result. Later
sources may run while their prices fit. A source whose price exceeds
the remainder ends traversal. The source buffer is reused for each
item. `inner_capacity` bounds each mapped frame, and the output buffer
must accommodate the sum of these capacities and outer framing.
Libraries load on first use and are released once per outer call,
including on an execution error. Expert inputs and confidence
state are initialized separately for each source and leaf.
Read a result through `value()` or its reported length. The rest of
the output buffer is scratch.
With `nested=True`, supplied maps can follow the inner source.
Multiple levels of computed sources still require additional
execution support.
[`inner_map_reservation`](lean/NCA/Execution/Episode.lean) proves the
budget invariant for a new branch after an already charged prefix.

`GraphSession.prepare_graph_maps` accepts a graph whose expert
arguments may be the results of maps over supplied or computed
sequences. Elisa infers the witness's types, checks each map's
source and result against its port and compiles every map subtree
into its own stage. The graph's own applications are reserved before
each observation; a map runs only within what is left after that
reservation, and a map that occurs twice runs twice. Mapped values
occupy one `map_capacity` slot each in the graph arena, after the
observation. The separate `map_scratch` buffer serves each map's
source and body graphs, so it must hold a whole observation row.
[`graph_map_reservation`](lean/NCA/Execution/Episode.lean) proves that
paying a reserved application keeps the reservation within budget.

[Standalone integration test](tests/native/standalone.elisa) shows the Elisa
entry point. To exercise it and the Python binding, set `ELISA_STAGE1` to an
Elisa compiler supporting record returns with error unions and
`ELISA_RUNTIME_OBJ` to its matching runtime object. Run
`uv run python -m nca.native episodes` and
`uv run pytest tests/native/test_episodes.py`.

In Python, pass a sequence of `nca.episodes.Expert` records to
`nca.episodes.Session`. Each `run` call starts with empty working memory and
retains the session's evidence. `Result.value(i)` borrows the accepted output
or returns `None`. The binding performs one native call per batch.

Use `stream = session.stream(input_type=..., output_type=..., capacity=...,
budget=..., confidence=...)` to continue an episode. Each
`stream.run(observations, feedback=..., workspace=...)` charges the same
budget. Read `stream.spent` for cumulative cost and `result.spent` for the
batch. Streams from one session share evidence but retain separate budgets
and previous answers. Serialize access to a session.

In Elisa, call `Native::advance` with two zero-initialized i64 cells
(cumulative spend and retained length) and one capacity-sized byte buffer.
Keep these disjoint from scratch outputs. Reuse them with the same episode
configuration, registrations and evidence. Only the last accepted value
is copied at a boundary. No acceptance leaves the old value intact.
Validation, invocation or release failures leave all three pieces of
committed state unchanged. Libraries open on first use and stay open
between batches (see "Keeping expert libraries open").
[§20.26](theory/foundations/20-higher-order-experts-and-budgeted-requests.md#2026-continuing-an-episode-across-batches)
establishes the abstract transition and ledger laws. The executable tests
compare partitions of a deterministic episode and exercise late failures.

For sustained execution, pass `Packed(data, ends)` in place of individual
byte strings. Use an `array("q")` of strictly increasing exclusive end
offsets covering the entire byte buffer and an `array("d")` for feedback.
Contiguous byte and signed 64-bit offset views can be read-only. Keep
their storage stable for the duration of each synchronous call.
An optional `workspace=Workspace(steps, capacity)` reuses output buffers
for batches of the same size. Reuse invalidates previous results and views
from that workspace, including after a failed attempt. Only reported lengths
indicate valid bytes. Keep the workspace and inputs disjoint.

Independent packages can attach versioned `nca.episodes.Manifest` declarations
to their existing `nca.packages` installer with `@nca.episodes.provides(...)`.
Build an expert with `python -m nca.native --expert source.elisa.inc --output
expert.so --runtime runtime.o` using the same compiler as the host.
`nca.episodes.discover(*package_names, allow=frozenset())` imports the selected
providers and returns a dictionary keyed by expert name. With no names it
imports every provider. Duplicate contributions, unknown packages and
ungranted declared effects raise errors. Import only trusted packages.
Discovery does not open libraries or verify their behavior. Pass a returned
manifest's `expert` to a session to load it on first use. A standalone Elisa
caller can register the same library and type identifiers directly without
Python entry points. The full planner and expert certification still require
the existing runtime.

### Keeping expert libraries open

The episodes kernel keeps the expert and judge libraries it runs open between
calls (`ResidentLibraries`, `src/nca/native/libraries/resident.elisa.inc`).
A library opens the first time a call needs it and is found again by its
path. A call may use any number of libraries; when it ends, the least
recently used close until at most the limit stay open, so no library closes
while a call still holds it. A failure to close is reported as a release
failure of the call that ended. `nca.native` sets the limit to
`RESIDENT_LIBRARIES` (64) when it loads the kernel, and
`nca.native.keep_libraries(limit)` changes it, closes those past it at once
and returns how many are open; with nought, each library closes when the call
that opened it ends. A file replaced at an open library's path runs only once
that library has closed. The table is a module global holding its own copy of
each path, so a caller may free a path once its call returns, and the
handles as plain values; every function that may open or close a library
carries an explicit `can Global{Read,Write}` grant at its call sites, and
the entries that use it never release the interpreter lock.

### Manifests in expert libraries

An expert library describes itself ([§93](theory/interface/93-manifests-in-expert-libraries.md)):
it builds an `ExpertManifest` from the types of
[`native/abi/manifest.elisa`](src/nca/native/abi/manifest.elisa), which
`expert_abi.elisa` includes, and exports `nca_manifest_v1`, which writes the
encoding with `Manifests::written`. `LibraryManifests::written`
([`native/libraries/manifests.elisa.inc`](src/nca/native/libraries/manifests.elisa.inc))
opens the library through the resident table, calls that entry, decodes the
bytes with `Manifests::read`, refuses a manifest `Manifests::checked` rejects
or one naming an entry the library does not export, and leaves the checked
bytes in the caller's buffer, or asks for more room. The episodes kernel's
`describe_library` settles the resident table on every exit, so reading a
manifest leaves no more libraries open than the limit. A refusal is a
`ManifestError`, whose variant Python sees by name.
[`nca.native.manifests`](src/nca/native/manifests.py) is Python's reader:
`read` decodes the checked bytes into an `nca.abi.Manifest` with the entries
and the step's ABI version. `ExpertRegistry::discovered`
([`native/libraries/registry.elisa.inc`](src/nca/native/libraries/registry.elisa.inc))
finds libraries with `Directories` and uses the standard library sort on
borrowed slices of the packed paths. It reads libraries in byte order,
settles the resident table after
each, and records a refused library's reason, a second claim of one reference
included, rather than stopping (§93.4); `discover_libraries` hands the result
to Python's `discovered`. Python decodes the format a second time, for its own
objects only; what it decodes is what the core checked.

### The live loop

[`native/live/loop.elisa.inc`](src/nca/native/live/loop.elisa.inc) is the
agent stepped by a host ([§94](theory/interface/94-live-loop.md)). A host is
a native Elisa program outside the core that includes it; no Python runs in
the loop. `Live::opened(folder, inputs, outputs, terms, memory)` takes the
host's channels as `LiveInput{name, type_name, retention}` and
`LiveOutput{name, type_name, capacity}`, finds the libraries in `folder`
with `ExpertRegistry::discovered`, and builds one `LiveRoute` for each pair
of an input and an output that an eligible expert joins. `memory` is the
path of an existing store of named channels, or nothing; the store's clock
is where the count of steps resumes. `Live::stepped(loop, sizes, entries,
lengths, answers)` takes one step: `sizes[i]` is the length of input `i`'s
entry in `entries`, or -1; the entries go to the store through
`IndexedPages::advance_channels_encoded` with each input's retention as its
limit; each ordinary route whose input has an entry is asked through
`Native::advance`; and route `r`'s answer is left at
`answers[route.offset:]` with its length in `lengths[r]`, nought where
nothing was asked and `Live::Failed` where asking failed.
`Live::answer_bytes` is the room `answers` needs. A refusal is a
`LiveError`.

An optional sixth argument to `Live::opened` specifies private bytes per
streaming route. Zero keeps the synchronous ABI. A positive size enables
`nca_stream_v1` where advertised alongside `nca_step_v1`. A streaming
route needs one unambiguous implementation. Each step grants at most one
call within the declared cost budget. A pending route can run without an
entry. Fresh input takes precedence. The expert controls interruption
semantics. Invalid lengths, flags and confidences clear pending work and
report failure. Below-threshold confidence discards output and state.
`Live::reset` clears pending work, private bytes and previous answers
while retaining the store and clock. Tests in `tests/native/live` exercise
both paths. These checks assume cooperative native libraries that honor
the buffer contract and bound their work. They do not prove timing or
preempt a running call.

An optional `nca_review_v1` entry lets a trusted controller request a
resident transition through `Live::review` between steps. Pending work
defers it. The loop checks both review flags and installs the copied state
only on the expected successor revision. The expert checks compatibility
and its current revision. The controller owns evidence, candidate identity
and session scoping. This call allocates and copies state outside normal
stepping. It has no deadline guarantee and is never an input channel.

For experts advertising both binary64 streaming entries, `Live::install`
checks the current revision and review flags, asks the expert to validate
the proposed parameters and copies an accepted vector into the inactive
slot. The single writer flips slots between steps. An empty proposal
restores the previous slot once, including the original unmodified stream
when applicable. Reset releases both vectors and starts again at revision
one. A failed inference clears the continuation but retains its installed
parameters. Approval assumes independent evaluation by the controller.
Installation cost includes a full validation and copy of the vector.

[Live.lean](lean/NCA/Interface/Live.lean) models an admitted deterministic
route with all its state explicit. `NCA.Live.refused` establishes reset on
rejection and `silent_after_reset` shows silence for any sequence of absent
entries after reset. `replacement` gives identical future output traces
if the replacing transition itself ignores prior state. That premise is
expert-specific. No proof connects compiled code to these transitions.

[WorkingChannel](src/nca/native/abi/working_channel.elisa) provides a
bounded session-local channel in a caller-owned zeroed byte span. Keep its
length and slot count fixed until reset. Each append advances its local
clock and replaces one slot. A read checks that the requested address is
still retained. Addresses expire on reset and must never cross sessions.
This volatile storage is separate from the host's persistent channels.

A separate zeroed scratchpad slot stores one derived byte sequence.
Capture a `WorkingChannel::Ticket` before computing. At commit and recall,
supply the current session, observation clock and model version from the
owner. The slot rejects stale tickets, bounds the payload and increments
its revision on replacement. Reuse requires a fresh session identity on
reset. The owner must serialize access, change versions on invalidation
and discard borrowed views before writing. The native live-loop fixture
tests these checks. The slot neither synchronizes threads nor establishes
the truth of an inference.

The loop does not yet give an expert a look back into the host channels, ask
chains of experts, or compact its store: the store's file grows by what
each step writes, and retention bounds only what can be read back.
[`tests/native/live`](tests/native/live) steps a loop over two expert
libraries and a store and reopens it.

### Memory and evidence from C and other languages

[`elisa_agent.elisa`](src/nca/native/interface/elisa_agent.elisa) offers the
core's memory and its decisions from evidence as a C library, with a header
the compiler generates. Its
opening comment states who owns what, the status numbers, the thread rules
and how versions change. A *store* is a file of named channels that survives
a restart. A *note* is a `WorkingChannel` scratchpad slot in memory the
caller owns, which expires when what it was derived from changes. The
*evidence* calls keep nothing: they take outcomes as flags and give sign tests,
promotions, audits and bounds, from
[`evidence/decisions.elisa.inc`](src/nca/native/evidence/decisions.elisa.inc),
which Python calls as well. The *loop* calls step an open set of experts over a
store, turn after turn; the *route*, *plan*, *forecast*, *causal* and *goals*
calls find routes, follow them and plan. Signatures are checked with the
standard library's Ed25519.

```sh
make -C src/nca/native/interface library ELISAC=/path/to/elisac-stage1 \
  ELISA_LEARN_SOURCES=/path/to/elisa-learn/src BUILD=/tmp/elisa-agent
```

This builds a shared library, a static one, `elisa_agent.h` and
`elisa_agent_planning.h`. Building and
using them needs no Python. The `test` target also runs the
[C caller](tests/interface/library/consumer.c), and
[`test_library.py`](tests/interface/test_library.py) reads the store that
caller wrote through `IndexedStore`. The *planner* calls keep a
library and find routes in it, as [The planner](#the-planner) describes. Pins, supersession, records, compaction
and the rest of the core have no C functions yet.
[Running without Python](docs/standalone.md) lists what runs natively here, in
Elisa Learn and in Elisa Distributed.

### Persistent routed batches

Build the [standalone runner](src/nca/native/runner/runner.elisa) with
`elisac-stage1 -Wnever-leak=strict -fstrict-fp -I src/nca/native/abi -l dl -emit exe -o runner src/nca/native/runner/runner.elisa`.
Run `runner STORE [BATCHES]` on a dedicated indexed file. A native host
calls `IndexedPages::create` with a nonzero store and transaction identity,
clock zero and sorted changes. The runner uses channels 1 through 4 for
configuration at address zero, input batches starting at zero, results at
the corresponding batch address and the learned checkpoint at the clock.
A host can append input batches with `IndexedPages::update` while preserving
the clock. Keep a single writer during execution. See the [native host
fixture](tests/interface/provision.elisa) and [integration test](tests/interface/test_runner.py).

Python hosts can build the binding with `python -m nca.native indexed_pages`.
Use `nca.memory.IndexedStore(path)` to open the same native format. For
example, given an encoded batch and the next available input address, append
it with an optimistic generation check and leave the runner clock unchanged.

```python
from nca.memory import IndexedStore

store = IndexedStore(path)
previous = store.inspect()
receipt = store.update(previous, previous["transaction"] + 1, [
    {"channel": 2, "address": address, "bytes": batch},
])
```

Create a store directly from packed pages with
`create_encoded(identity, transaction, rows, payload, clock=...)`. For
subsequent writes use `update_encoded(previous, transaction, rows, payload,
clock=...)`. Each row in the unsigned 64-bit buffer contains channel,
address, cumulative payload end and a 0/1 expiry flag. Sort strictly by
channel and address. Only the first row in a channel may request expiry
of earlier addresses. Equal ends encode empty pages. The final end must
equal the payload length. Elisa validates the complete batch and borrows
the contiguous bytes until publication returns. Hold both buffers stable.

For repeated writes of fixed dictionaries, `commit = store.bind_update(changes)`
validates order and expiry in Elisa and copies the rows and bytes once.
Call `commit(previous, transaction, clock)` for each publication. The binding
retains no receipt. Each call checks the live generation and follows the
same retry rules as `update_encoded`. Rebind after changing the source data,
or use `update` to read the dictionaries on every call.

Run `python benchmarks/episode_cpu.py --workloads 'indexed pages'` for
packed reads, writes and compaction. Each write control replaces 256 pages
in each of three channels per transaction. Dictionary writes convert every
row per call. Bound writes freeze both alternating inputs before timing.
Packed writes start with contiguous buffers.
The corresponding dictionary control (`page_journal:indexed_changes`
with `--kernel indexed_pages --entry update`) exceeds the 1% budget.

Use `read_into` for exact channel/address lookups. For repeated batches,
`read_encoded_into` accepts an unsigned 64-bit buffer of alternating
channels and addresses. Both fill a signed 64-bit buffer of cumulative ends
and a byte buffer under one shared lock. Missing pages return an end of -1.
Page checksums and output capacity are checked before copying staged results
into the caller's buffers. Keep inputs and outputs disjoint and unchanged
during the call. A stale update raises `StoreConflict`. On `UncertainCommit`,
inspect the generation and transaction identity before retrying. Raw file
access belongs to the trusted host.

Existing SQLite files require the [SQLite reference entry point](tests/interface/sqlite_runner.elisa)
with the same build flags plus `-l sqlite3`. Neither executable converts
stores or automatically switches formats.
Keep configuration and trusted libraries fixed across restarts. The runner
discovers experts by identity and version and accepts unary ABI v1 steps with
positive integral costs, no slots and an explicitly empty effect list.
The describer is supplied separately by path.

The learned record (`NCAS` version 2) stores the completed batch count,
then a length-prefixed 32-byte SHA-256 digest of the exact configuration
page, then the learned arrays. The runner hashes the configuration once
per run and checks the digest before loading experts on resume. Even a
path or policy change requires a new run. A mismatch returns status 7.
Version 1 has no binding and returns status 3 without modifying the
source. Preserve the original executable and store to resume a legacy
run. Configuration, batch and result formats are unchanged. The digest
does not authenticate the host or detect replacement of a library at
the same path with the same declared identity and version.

To upgrade an offline indexed runner store with a version 1 learned
record, first confirm independently that its configuration is the one
that produced the checkpoint. A shape check alone cannot establish this.
Build [upgrade.elisa](src/nca/native/runner/upgrade.elisa) with the
runner flags above and run `upgrade SOURCE STAGING DESTINATION`. Use
two unused names in the same private directory. The tool validates the
clock, learned arrays and configuration, copies the live pages, adds the
configuration digest and reads back the replacement before publishing
the destination exclusively. The clock stays fixed while generation and
transaction advance once. The source remains available for rollback.
Keep only one copy active. After interruption check for a published
destination before retrying with fresh names. Status 9 means publication
is uncertain. A leftover staging file is never a verified destination.
This tool does not convert SQLite files.

Each batch gets a fresh budget and previous-answer buffer. Expert evidence
and exploration state persist. One transaction writes the result at the
batch address, replaces the learned checkpoint and advances the clock.
If publication returns an uncertain outcome, the runner retries storage
once with the original snapshot, transaction, result and checkpoint bytes.
It does not dispatch experts or apply feedback again during reconciliation.
If that attempt cannot confirm the commit, the runner exits with status 9
even if the second failure alone would normally indicate a conflict or I/O
error. A restart begins at the first uncommitted batch and stops at a
missing batch.
The store retains inputs and results until the host expires them. Allow space
for both outputs and the checkpoint. The transaction cannot undo library
side effects. The runner currently executes routed observations only.

### Replaying retained cases natively

`retention.native.NativeReplay` replays retained cases through native
versions of routes in Elisa (`replay` in the episodes kernel,
`src/nca/native/retention/replay.elisa.inc`). A route is one native expert
and may name a native judge, a library exporting
`nca_judge_v1(output: view[u8], label: view[u8]) -> i64` that returns 1 for
right and 0 for wrong; without one, an answer is right when its bytes equal
the label. The `AnswerCheck` effect has two static handlers, `ExactAnswer`
and `LibraryJudge`. Evaluation and certification bind one per window.
Replay selects the handler for the route being checked. Abstentions skip
the judge, and only external judgements add a library call.
A case is a nonempty input and label with its trusted baseline
bit, retained directly or from evaluation attestations validated by
`retention.baselines`. `gate` replays every case of the routes a proposal
changes through the candidate and the current version, asked with no
previous output, and accepts the proposal when no changed route loses more
than `max_losses` cases its baseline got right, nor of those its current
version gets right, as `replay_gate` and `RouteCatalog.replace`
do together. What the current versions answer is kept between proposals,
updated only when a replay succeeds, and an accepted proposal can be
installed. This assumes versions and judges answer each case alike whenever
asked. `replay_encoded` replays a batch of proposals, encoded by `encode` as
one row of candidate libraries each, in one crossing: each writes its row of
verdicts and tallies, and with `install` an accepted proposal's candidates
become current before the next one replays. A failure stops the batch and
leaves the proposals before it in place. The batch shares one private
answer byte per case and four counters per route across proposals.
Only changed routes publish staged answers, and publication clears the
counters for the next proposal. A failed proposal never publishes these
buffers. `gate` is a batch of one.
`tests/native/test_native_replay.py` compares `gate` with `replay_gate`
over random routes, judges, confidences, proposals and installs, compares
batches with proposals replayed one at a time, and checks a failure in the
middle of a batch; `tests/native/replay.elisa` replays a batch without
CPython.

`retention.graph.PreparedGraphReplay` compares two prepared compositions
with identical input and output contracts and the same case count.
These tapes contain expert applications and given inputs. Replay takes
packed observations, nonempty packed labels and caller-verified baseline bits. Each case starts with an empty prior and gets its own
graph budget. An abstention is wrong. Elisa checks the descriptors and
workspace, executes both graphs, compares answers byte for byte, and
publishes both outcome columns and tallies after both executions succeed.
`retained_zero_losses` in [Execution/Memory.lean](lean/NCA/Execution/Memory.lean)
covers zero loss for either abstract outcome comparison. The native
execution and correspondence of its counts to those comparisons are
checked by tests. The two graphs reuse one workspace. As with single-expert
replay, experts must give repeatable answers without side effects.
`tests/native/graph_replay.elisa` runs the packed gate without CPython.

A protected route can select this gate with a `GraphReplayBinding` and
the `exact_bytes` scorer. The binding resolves trusted ABI implementations
by exact module version. The catalog encodes the affected current and
proposed plans directly, preserving argument order and repeated
applications. `GraphSession.prepare_plan` checks each expanded graph's
invocation count and price in Elisa. The tape compiler sums child occurrences
in the checked DAG before expanding the tape, so even a heavily shared
proposal can be rejected without materializing its execution. In Lean,
`applicationTape_invocations` relates the abstract tape length to unit-cost
execution. A supplied cost budget also requires the
native prices to agree with the modules' declared costs. The supported
plans use givens and eager effect-free applications with native byte
implementations. Expert hooks for host-side risk reporting belong to the
host evaluation path. Evidence validation and coverage run before any
replay. The catalog caches verified record references and outcome bits
from its immutable evidence. Each attempt checks the current issuer
policy, including signature verification for signed trust, and enforces
its own case limit. A catalog snapshot reuses its incumbent tape for the same
invocation and cost budgets. A successful proposal carries its checked
tape into the next snapshot. The Python binding returns the accepted tape
as native-endian bytes. The catalog retains a read-only 64-bit view for
later Elisa calls without rebuilding a Python integer sequence. The binding
also keeps the most recent graph registration for its immutable libraries,
exact expert objects and manifests, and ordered type tables. Changing proposals with the same registration reuse
those tables and prepare a freshly checked tape. The catalog uses its
child-first plan traversal for both dependency indexing and witness encoding.
The retained and current loss
limits apply to each complete route across all of its storage pages.

On indexed memory, a unary `ReplayPayload` projects input and label
windows in Elisa. Configured byte codecs can also supply ordered
multi-port observations from decoded records. Routes with arbitrary
Python scorers and sampled admission use the existing host evaluation
path. The guarded graph catalog benchmark measures the entire update,
including evidence validation, plan preparation, storage reads and the
publication decision. When candidate bits match the retained evidence
exactly, both public replay results share the decoded attested outcomes.

Native callers can run `IndexedPages::replay_indexed_graphs` directly on
a nonempty list of ordered retained references and trusted baseline bits. It borrows slices of
the reference list, checks and projects each bounded storage page, and reuses
one page-sized graph workspace. The result publishes candidate outcomes and
both route-wide comparisons after all pages succeed. A missing record reports
its position in the supplied order. `retained_losses_by_page` proves the
abstract addition of page loss counts. The standalone indexed test checks the
implementation against known outcomes across repeated references and multiple
pages. Native callers serialize these calls with other graph execution that
uses the process-wide library table. `IndexedPages::admit_indexed_graph`
also compiles a proposal and returns its tape on acceptance. For an exact update affecting one
indexed route, the catalog sends a fresh witness and the incumbent tape in
one call. Elisa checks and prepares the proposal before reading any cases,
then returns its tape only when both replay comparisons accept it. The catalog
uses that native type check to publish the accepted plan, updates its reverse
dependencies, and compares the checked manifests with the live experts after
the read. The catalog reuses each validated baseline's ordered references and
byte outcome bits. Every attempt checks issuer policy and its case limit.
Updates across several routes still prepare every affected tape before any replay.
A static projection handler releases the GIL
during storage reads and reacquires it before graph execution and resident
library access. The binding checks read access before handing off and again
before the catalog consumes the result. Storage and execution failures
keep their existing Python exception categories.

Use `benchmarks/episode_cpu.py --cpu-budget 10 --workloads "replay, composed graphs"`
with `NCA_BENCH_PORTS` set to the compiled `tests/native/ports.elisa` library
to compare native replay with batched native graphs scored in Python.

`NativeReplay.consolidate` is the native form of `retention.consolidation`
(§43.10) for such routes. `record` asks each chosen case of its route's
current version in one Elisa call (`record_answers`,
`src/nca/native/retention/recording.elisa.inc`) and packs the answers; nothing
is judged and no label is read. The caller's fitter is given that recording
and names the candidate's library, and the candidate is installed only if
the replay gate admits it, or, with a `NativeSampledGate`, only if a sampled
decision does and the training cases were already drawn. Elisa refuses a
training case that is not the route's. The fitter is the caller's and runs
between the two calls; the check that training cases were drawn, and the
forgetting of known answers after a sampled install, are still Python loops
over the route's cases. `tests/native/test_native_consolidation.py` compares
recordings with Python twins of the test experts; there is no differential
test against the Python `consolidate`, whose routes are plans of Python
modules. `learning.consolidation:consolidating` records, fits and installs
over 16,384 retained cases a run:
`python benchmarks/episode_cpu.py learning.consolidation:consolidating --entry record_answers --entry replay`
reports 0.86–0.93% outside Elisa at 0.27 ms a consolidation (five samples
of 256, measured twice on 13 December 2026), with test experts that answer
in about 10 ns. The margin is thin: with both kernel calls replaced by
empty Elisa functions of the same signatures a consolidation still takes
1.7 µs, about 0.6 µs of it in the two crossings and the rest in the
wrapper, the fitter's call and the results. A fitter that is itself
native, called from Elisa between recording and gating, is what would
remove them.

`NativeReplay.consolidate_selected` is that for fitting by selection: one
Elisa call (`consolidate_selected`) records the current version's answers,
takes the first of the offered registered libraries that reproduces every
one of them, abstentions included, and replays it as the route's proposal,
installed if admitted. `learning.consolidation:selecting`, which offers a
library that reproduces nothing and then a twin, over 16,384 cases, reports
0.29–0.53% outside Elisa at 0.67–0.71 ms a consolidation (five samples of
256, 13 December 2026).

`NativeReplay.consolidate_fitted` is that for a fitter that makes a new
version from the recording. A learner is a native library registered with
`NativeReplay.learner`; it exports `nca_fit_v1`, which fits parameters to
the recorded inputs and answers, and `nca_fitted_step_v1`, which answers
with them (both in `src/nca/native/abi/expert_abi.elisa`). Consolidation
and acquisition share the `ParameterFit` effect. Its static `LibraryLearner`
handler passes borrowed example and parameter buffers to the learner.
The private `ExpertStep` type binds a plain entry or a fitted entry with
its borrowed parameters. The loader chooses the symbol from the presence
of a parameter span, including an empty span. A missing fitted entry
returns `Unavailable`. Raw library symbols cannot be passed to `invoke`.
Consolidation borrows an ordered prefix directly from retained inputs.
Other selections are packed in request order, including repeated cases.
A missing fit entry raises `Unavailable`, while a learner that declines
leaves the candidate uninstalled. One Elisa call
(`consolidate_fitted`, `src/nca/native/retention/fitting.elisa.inc`)
records the current version's answers, gives them to the learner, and
replays the fitted version as the route's proposal, installed if admitted.
Every kernel that opens versions reads them as `Versions`: each library's
path and, for a fitted version, its span of one parameter arena, so
fitted versions are opened like any other. A fitted version takes a slot
named by its learner's path; a refused one leaves its slot and room free,
and a retired one returns both, so the slots grow with the fitted
versions in use, not with the consolidations. `compact_parameters` moves
the live parameters to the front of the arena in Elisa when retired ones
would make the room a fit needs; otherwise the arena doubles. A learner
asks for more room by returning more than it was given, and each learner's
last size is made free before its next fit, so a steady consolidation is one
call. `tests/native/learner.elisa` is a test learner (the one byte that
turns an input's first byte into its answer); `tests/native/test_native_consolidation.py`
checks that the fitted version answers as the route did, that slots and
parameters are reused over many consolidations, that refused and declined
fits leave the route unchanged, and that spans outside the arena are
refused. `learning.consolidation:fitting` fits and installs over 16,384
cases a run (`--entry consolidate_fitted`, with `NCA_BENCH_LEARNER`):
0.52–0.57% outside Elisa at 0.51 ms a consolidation, against 0.65–0.70%
and 0.60 ms for the Python-fitter control `consolidating` measured beside
it (five samples of 256, 13 December 2026).

`retention.native_sampled.NativeSampledGate` decides proposals over the same cases by
sampled admission (§43.7) in Elisa (`sample`,
`src/nca/native/retention/sampling.elisa.inc`). Each route's pool holds its
cases in draw order, every added batch shuffled with the gate's seed.
`Native::admit_cases` validates every index against the retained owners
before writing either buffer. It compacts fresh indices into the request
prefix in first-seen order. The gate keeps one membership bit per retained
case, including after a draw. The Python API copies the caller's request
and allocates the MT19937 state once per gate. Learn's
`Grouping::seed_shuffle` initializes it for integer seeds whose magnitude
fits in 64 bits. Wider magnitudes use `Grouping::seed_shuffle_words`
with the least significant word first. Other Python seed formats and
integer subclasses retain `Random` initialization at construction.
`Native::pool_cases` checks the stream before admission, then calls
Elisa Learn's `Grouping::shuffle` on just the fresh prefix. Duplicate
requests and rejected batches consume no draws. For newly attested cases,
`Native::pool_suffix` derives indices from the owner count and output
length. Both entries specialize the same validation and compaction loop
through static `CaseSource` handlers. An empty pool takes ownership of
the private shuffled batch. Caller arrays remain independent. A decision
borrows a single route's pool directly. For multiple routes the gate
concatenates the arrays only when a decision needs updated pools.
`NativeSampledGate.withdraw` calls `Native::withdraw_cases` with one route's
case indices. It validates ownership, membership, uniqueness and cursor
bounds before compacting the pool in draw order. Static `Withdrawal`
handlers specialize the same compaction loop for the drawn prefix and
the unused suffix. `Retired` preserves membership for draws and durable
deletions. `Reusable` clears only temporarily withdrawn unused cases,
which can then be admitted again by index. The retained draw count
becomes the new cursor. Requests shorter than the pool skip compaction
when all requested indices belong to the route and are already absent.
Durable retirement still marks those indices. A fully removed pool skips compaction once its
validated mask is empty. Withdrawal leaves the
decision counter, shuffle stream and underlying replay unchanged. Scratch
space costs one bit per retained case. These implementation properties
are checked by tests, including malformed pools and retries.
The eviction API uses `RecordSampler` for both gates. Native cases added
through `add_attested` have durable record references. Unlinked replay
indices stay outside the record guard. Each confirmed deletion retires
the matching indices on every affected route, even on partial failure
or after an earlier temporary withdrawal. The loss report uses decimal
native route indices so aliases count once. Retirement prevents reuse
in this gate. It does not erase payloads from the underlying replay.

For opaque record references, the host gate asks `episodes.sample_order`
to shuffle indices with the same Learn stream, then appends the referenced
pairs in that order. Empty and singleton additions consume no draws.
Within an attested batch, names resolving
to the same native route share one outcome per record. The sampled gate
also checks earlier admissions and charges only new pairs against remaining
replay capacity. Each incoming batch is itself bounded by the replay's
case limit before resolving aliases. Record reads and conversions finish
before any case is retained. The host handles those attestation checks.
Direct Elisa callers must keep a zero-initialized membership buffer per
gate and replay, preserving existing bits as the replay grows. Supply
only admitted indices to `sample`, which reads just the cases it draws.

A decision computes its case count `m` as `SampledGate` does: the budget
`δ/((k+1)(k+2))` of decision `k` and its share per changed route rounded
down, and the least `m` covering the outward bound on `-log(level)` divided
by `-log(1-ε)`, both decided exactly with `fma` residuals. It refuses
without drawing when a changed route has fewer than `m` unused cases;
otherwise it consumes `m` cases of each such route and counts the decision
before any is answered, and accepts only if the candidates answer rightly
every drawn case whose baseline was right. A decision reads only the cases
it draws. Divisors of the budget share above `2^53` are refused as a
resource limit. `decide_encoded` decides a batch of encoded proposals in
order in one crossing, each seeing the draws of those before it, and writes
a row of verdicts (index, cases, acceptance, calls) and of losses for each;
`decide` is a batch of one. With `commit=False` the batch is a trial:
afterwards every case is unused and every decision uncounted again, so its
verdicts admit nothing. `tests/native/test_native_replay.py` compares
`decide` decision by decision with `SampledGate` over random routes, judges,
confidences, tolerances, budgets and later additions, including the drawn
records, compares batches and trials with decisions taken one at a time,
and checks `m` against the Python bound for tolerances and budgets down to
`10^-9` and `10^-12`; `tests/native/sampling.elisa` decides without CPython.

### Minimum-cost native composition

`Session.plan(input_type, output_type, budget=...)` returns the lowest-cost
nonempty chain of exact unary matches or `None`. It never opens libraries.
`Session.run(..., minimum_cost=True)` plans once per batch, checks the full
chain's affordability before starting each observation, and charges every
invoked hop, including an abstention. `Result.choices` records the last
expert attempted on each observation or −1 when no call was made.
`attempts` counts invocations and `accepted` counts final answers. Only the
final expert receives the previous accepted answer. An intermediate
abstention or a product of reliability-adjusted scores below the threshold
stops that observation. Multi-hop routes require missing feedback (−1)
because an endpoint reward does not identify which expert earned it.

`Routes::minimum` and `Native::execute` expose planning and execution in
Elisa. The [planner](src/nca/native/routes.elisa.inc) uses quadratic time
and linear auxiliary space in registrations. Equal costs prefer the first
registration when comparing chains backwards. `intermediate_capacity`
defaults to the output capacity. One scratch span suffices for two calls,
two spans for longer paths. These spans are shared across the batch.
The default direct selector remains feedback-sensitive. General polymorphic,
multi-input and higher-order plans still use the existing planner.

[§20.25](theory/foundations/20-higher-order-experts-and-budgeted-requests.md#2025-minimum-price-chains-and-partial-execution)
gives a lower-bound certificate. Lean proves its sufficiency and exact
prefix charging. Establishing that the compiled search constructs the
certificate remains a refinement obligation. Tests compare all 729 graphs
on three distinct types with each non-loop edge absent or priced 1 or 2
against walk enumeration, and exercise longer paths and overflow separately.

## The planner

One Elisa planner answers every single request for a route. Its parts are in
[`native/planner`](src/nca/native/planner), the Python module is
[`planner.elisa`](src/nca/native/planner.elisa) and the class that calls it
`nca.planner.route_planner.RoutePlanner`. `plan`, `plan_stable_indexed`, `plan_min`,
`plan_pareto`, `gaps`, `repair` and `bound_route` use it. It searches
backward from the goal (§2.1) with pattern goals for free variables (§2.2),
over types that are numbered once, and keeps what it finds. A planner grows
with its library: a `ProducerIndex` keeps one and installs only the modules
that came since. A route of the shortest prefix that has one stays valid
under later installations (Theorem 3.3), so it is found once.

The search tries only what may lead to the goal. The closure of the inputs
bounds what can be derived, also with polymorphic producers (Theorems 12.17
to 12.20). For stable routes one pass over the modules gives the least
prefix that may reach the goal, and the prefix returned has itself been
searched. A route may need a module that it does not use: the element types
a map may run over and what a free variable may stand for can come from the
contract of a later one.

A request may take 2²⁴ steps and nest 2,000 goals deep, each of which needs
about 2 KB of stack. Beyond that the kernel raises `PlannerError.Exceeded`
and stays usable; there are no byte budgets. Stable routes and the types,
plans and modules are kept for good. What was worked out on the way to them
is dropped before a request once it passes four million words, which held
planners of 300 modules at 250 to 560 MB over 16,000 different requests.

Python's own search is the reference and runs with `NCA_NATIVE=0`. It also
answers, with a warning, where the extension is missing, where a request's
types are malformed or have variables, where a price or length is not a
number the kernel takes, and in `plan_pareto` where a module has an `assess`
method of its own.

From C the same planner is a handle, declared in `elisa_agent_planning.h` and
described in [`planner.elisa.inc`](src/nca/native/interface/planner.elisa.inc).
Contracts and requests are text, as in `image seq[text] -> label`.

| Function | Gives |
|---|---|
| `elisa_agent_planner_open`, `_close` | a planner with its limits |
| `elisa_agent_planner_add`, `_add_folder` | modules from contracts and prices, or from the described libraries of a folder; all or none |
| `elisa_agent_planner_route` | the shallowest or the stable route |
| `elisa_agent_planner_call` | the call of one named module, with routes for its slots |
| `elisa_agent_planner_price` | the cheapest route, or every one that none beats in both cost and error bound |
| `elisa_agent_planner_gaps`, `_connectors` | what the library lacks for a request |
| `elisa_agent_planner_type` | a type's name |

A refused call answers 100 for malformed text, 101 for a request with a type
variable, 102 past the limits, 103 for a module or position there is not and
104 for a price, count or length that is not a number to add; 7 means too
little room, 20 a buffer of the wrong shape and 31 a folder that cannot be
read.

The proofs concern the search as a mathematical model: Theorems 2.4 to 2.10
(instances and unification), 3.3 (stability), 12.17 to 12.20 (closures),
13.4 to 13.9 (cheapest and undominated plans), 20.11 and 20.12 (gaps and
repairs). That the Elisa code agrees with the model rests on tests: on random
libraries [`test_route_planner.py`](tests/planner/test_route_planner.py) and
[`test_gaps.py`](tests/planner/test_gaps.py) compare its routes, prefixes, prices,
frontiers, gaps and refusals with the reference, ties included, and
[`planner.c`](tests/interface/library/planner.c) runs the C functions without
Python. The least prefix that may reach a goal follows from Theorems 12.17
to 12.19 by an argument that has no Lean proof.

## Depth-bounded minimum-cost search

For ground contracts, `nca.optimize.GroundPlanner` installs a snapshot of
a library and its available inputs. A vertex pairs a type with an input
scope. A production has a target, base cost, slot fillings and arguments.
Each slot sees only its declared inputs. Map bodies see just the element
type and are priced once per element. Map alternatives follow direct
producers in the original planner order. Rebuild the snapshot after
declaration changes.

Python assigns type and scope indices and packs each declaration once.
Repeated ground registrations can reuse one type and scope layout and
its unexpanded declaration columns per process. Reuse requires the same
ordered immutable manifests, root inputs, goals and pricing mode. Each
planner owns a copy of the local input IDs before Elisa relocates them.
Required positions are expanded separately for each request.
Specialized instances and mutable charges bypass reuse. Ground registration
reads each manifest once, binds the current experts, copies the template
into private columns and runs native validation and expansion.
Ground and specialized graphs share Elisa's sequence source ordering.
Each scope considers its inputs before producer outputs, keeping only the
first occurrence of each sequence type. Static handlers for `SourceOutput`
append to an owned array during specialization or fill a caller buffer
during ground registration. The latter reports the full count even for
a short buffer. Registration passes only the written prefix to the graph
builder and rejects truncation. A depth-limited map uses only
its certified root sources. Elisa converts local input types into
ordered absolute vertices and a bitmap in the same registration call.
Duplicate inputs retain their positions while sharing one bitmap entry.
[Scopes::populate](src/nca/native/scopes.elisa.inc)
expands the templates into disjoint output columns in place. Each scope
gets all declarations followed by its maps in target then source order.
Callable ports are absolute indices. Ordinary ports start as local types
and acquire the caller's scope offset. Negative origins encode map source
elements as −1 − type index. For S scopes, D declarations, P template
ports and M maps, reserve S × D + M rules and S × P + 2M ports.
[`scopeTemplate_reads`](lean/NCA/Planning/MinCost.lean) proves the
premise lookup identity in §13.10 under the table layout assumption.
Validation and registration order are tested separately.

```python
from array import array
from nca.optimize import GroundPlanner

planner = GroundPlanner(modules, available, goals=(goal,), expected=True)
plans = planner.solve(array("q", [1, 8, 32]), fuel=12)
costs = plans.costs(goal)  # borrowed, read-only, -1 for unreachable
best = plans.result(1, goal)  # optional Python tree and cost, or None
plans.refresh(array("q", [2, 4, 16]))  # same batch size, overwrites costs
```

Pass additional target types through `goals` when absent from declarations
and inputs. Each solve or refresh crosses the boundary once. A failed
refresh invalidates results and all borrowed views until a successful
refresh. Serialize access to a batch. Catalogs with many distinct sequence
and slot scopes can be expensive to prepare. For B lengths, V vertices,
E productions, P dependency occurrences and depth F, the dense solve
takes O(B F (V + E + P)) time after validation, B V costs, B F V choices
and one scratch row of V costs. Use smaller batches to bound storage.
For one length and one goal, `planner.minimum(goal, length, fuel=12)`
solves and extracts the winning tree in a single Elisa call. It uses the
same decision ordering as the batch solver. The caller owns both scratch
buffers and only the winning tree is materialized in Python.

When only prices matter, call `planner.solve(lengths, retain_plans=False)`
or pass an empty decision buffer to Elisa. This omits the B F V choices,
so storage is independent of depth. Refresh and price access still work.
Calling `result` on a cost-only batch raises `RuntimeError`.

Rebuild the planning extension with an Elisa compiler that shares arena
state with the linked Python runtime (Elisa-compiler 3af322438 or later).
Older compilers can leave stale collection pointers across calls.

[Witness::extract](src/nca/native/witness.elisa.inc) follows selected
decisions iteratively. For a minimum it stays within the query's layers.
For a frontier it visits linked roots in order and checks that each child
precedes its parent in the node table. A sparse table gives shared nodes
one ordinal per extraction. After the first fork in a layered search,
the extractor also compares each rule with its latest emitted record.
It reuses that ordinal only when the ordered child ordinals match exactly.
Every parent port remains present, so sharing does not discount repeated
uses. Frontier roots keep their distinct identities.
Node records contain a rule, arity and ordered
child ordinals. Negative rules encode givens as −1 − vertex. A root record
contains the source index, −1 and its ordinal. Python converts these
records to public immutable terms. The theorem
[`replayWitness`](lean/NCA/Planning/MinCost.lean) (§13.13) proves value
preservation for faithful dependency-ordered records. Traversal, packing
and correspondence with the source graph are tested separately.

[Planning::solve](src/nca/native/planning.elisa.inc) accepts disjoint
buffers with zero-based vertex indices. Each cumulative split ends the
slot part of a production, each cumulative end its argument part.
The two coefficient arrays are indexed by port. For slot ports use
fixed + rate × length. Select compensated summation for the Python 3.12+
float reference. [The standalone test](tests/native/planning.elisa)
executes the same kernel without CPython. Reject malformed tables,
negative costs and nonfinite input prices. Discard scratch outputs on
numerical failure.

An installed `GroundPlanner.shallow(goal, fuel=...)` returns the first feasible
route in declaration order with
[`Shallow::plan`](src/nca/native/shallow.elisa.inc). It records first arrivals in one integer per vertex
and allocates decisions only through the successful depth. The decision
budget defaults to 64 MiB. `scoped_depths(masks, goal, fuel=...)` accepts
the same independent input masks as `scoped_prices` and returns depths
without constructing witnesses. Zero means unreachable within the bound.

[`Shallow.arrival_correct` and `Shallow.saturation`](lean/NCA/Planning/Routing.lean)
prove the abstract layer properties in §3.1 under the first-arrival
recurrence. Differential tests check the packed graph and witness order.

When a rule repeats a supplied type, [Positions::expand](src/nca/native/positions.elisa.inc)
pairs each scoped type with its ordered position requirements. Starting
from all root targets, it interns child states and distributes the union
of inherited and local requirements in stable assignment order.
[Assignments::order](src/nca/native/assignments.elisa.inc) ranks each assignment
by its busiest argument, preserving lexical order within ties. For multiple
positions it decodes each digit once. A counter per argument records the
last assignment that used it, so starting a new assignment needs no reset
pass. The counter array has at most the square root of the number of
assignments. A single position already has lexical order.

During expansion, `Assignments::decode` visits the digits of each ordered
code once, from the last obligation to the first. Its static `Placement`
handler determines where each digit goes. Position search records argument
indices and collects the matching positions in their original order using
one reusable buffer per rule. A single argument borrows the entire list
without partitioning. Requirement expansion copies each rule and
applies each assigned bit directly to the destination argument. Callable
dependencies stay outside this view. Discard partial output on error.

Slots restart with empty requirements. An unconstrained free pattern preserves
the arguments determined by pattern search. An output-determined
producer closed inside a pattern follows the ordinary repeated-position
rule. The installed graph retains
the base declaration and generation of every rule and the scope-local
position of each given. The packed columns, including temporary claims,
have their own `max_expansion_bytes` cap. Cost and risk queries still use
the explicit obligations alone. [PPlan.position_assignment](lean/NCA/Execution/Relevance.lean)
proves the reader assignment equivalence in §2.11. Tests compare ordered
witnesses, graph encoding and resource failures separately.

`GroundPlanner.stable(goal, fuel=...)` returns the earliest feasible
prefix length, the shallowest depth there and its route, or `None`.
[Elisa](src/nca/native/shallow.elisa.inc) uses two vertex arrays to propagate minimum prefixes, then runs shallow
search restricted to the selected prefix. Position variants inherit their
base rule's generation. Specializations retain original registration
numbers even when earlier declarations have no matching instances.
`scoped_prefixes` computes just the prefix lengths for independent input
masks in one call. Zero denotes a given, −1 an unreachable target.

[`WitnessBatch`](src/nca/planner/witnesses.py) installs multiple graphs
and runs shallow and stable requests in a single Elisa call. A batch can
mix fixed and depth-dependent binding orders. For the latter it retains
the base producer columns and the mapping from position variants to rules.

```python
from nca.planner.witnesses import WitnessBatch

batch = WitnessBatch([planner])
requests = batch.pack([(0, goal, 4, False), (0, goal, 4, True)])
batch.refresh(requests, fuel=6)  # Override both depths for this call.
stable = batch.result(1)
```

Omit `fuel` to use the individual depths. Each result is
`(prefix, depth, route)` or `None` for a miss. The shallow prefix is
`None`. Only inspected routes become Python trees. Packed requests and
`snapshot()` bytes use installation-local identifiers. Reinstall and
repack after changing graphs or their order. The native kernel is
required. Exceeding the batch output budget (`result_bytes`) or a
search's decision or binding schedule budget (`decision_bytes` or
`max_specialization_bytes`, respectively) raises `MemoryError`.
Any failed refresh invalidates the whole result.

[`PrefixSearch.minimum_le`](lean/NCA/Planning/Routing.lean) proves the
threshold equivalence of §3.2 for arbitrary rules and a sentinel above
every queried prefix. `PrefixSearch.eligible_append` proves that additions
beyond the prefix preserve its ordered list of eligible producers.
The native encoding of absence, generation mapping,
and witness selection are tested separately.

The proof in §13.10 covers the natural-cost recurrence for applications,
givens and maps. Slot costs, floating-point behavior, table packing and
reconstruction are tested separately.

Pass `required=frozenset({...})` to require particular zero-based input
positions, including distinct occurrences of the same type. At installation,
[Requirements::size and expand](src/nca/native/requirements.elisa.inc)
extend the packed graph. Root types occupy its first contiguous block.
Each nonempty subset of r obligations gets another such block, with the
full set last. Only singleton blocks can supply a given. An ordinary
argument can inherit any share of the obligations. A map passes them
all to its source. Callable slots and map bodies keep their own scopes.
The coverage equivalence in §13.11 concerns the partition of obligations.
Differential tests check assignment order, packing and decoding.

A root rule with *a* ordinary arguments adds (a + 1)^r − 1 rules, each
copy retaining all ports. Without branching, multiple obligations need
only one unreachable block. `max_expansion_bytes` defaults to 64 MiB
and covers extra packed flags (one byte each), rules including origins
(40 bytes each) and ports (24 bytes each). Exceeding it raises
`MemoryError` before expansion. Account separately for temporary buffers,
allocator overhead and the solve workspace calculated above using the
expanded graph.

### Price queries with changing inputs

Install the union of distinct possible input types once. For each query,
supply one byte per input in installation order. A zero removes that
given, without preventing a producer from deriving its type. For example,
with two inputs these rows enable the first, second and both, respectively.

```python
prices = planner.scoped_prices(bytes([1, 0, 0, 1, 1, 1]), array("q", [1, 2, 3]), goal)
```

[Planning::scoped](src/nca/native/planning.elisa.inc) reuses the graph
and two cost rows, returning one double per query (−1 if unreachable).
Each mask resets the optional givens and leaves distinct slot contexts
unchanged. Theorem 2.15 applies separately to each subset using the same
candidate pool. This price-only API requires nonempty inputs, no position
requirements, no sequence vertices and no slot sharing the root scope.
Changing the union requires reinstallation.

### Specializing generic contracts

If every variable occurs in the output, pass explicit ground goals and
a maximum depth to prepare instances for both search algorithms.

```python
planner = GroundPlanner(modules, available, goals=(goal,), specialization_fuel=12)
plans = planner.solve(array("q", [1, 8, 32]), fuel=12)
```

Only the declared goals are queryable. A larger fuel requires a new
catalog. [Specialize::join](src/nca/native/specialize.elisa.inc) handles
free input variables in one scope with ground outputs, no callable slots
and no sequence among givens or outputs. It visits distinct givens then
outputs in declaration order. [StableBuckets::order](src/nca/native/assignments.elisa.inc)
schedules tests immediately after their variables are bound. Backtracking
restores the binding prefix, while choices retain original port order.
[Term.failed_input](lean/NCA/Types/Terms.lean) proves the rejection
criterion in §2.16. Differential tests check the concrete order. The depth solver rejects
unreachable combinations. If competing producers can change binding order,
[Precedence::build](src/nca/native/precedence.elisa.inc) ranks givens and
feasible outputs at each depth. Stable sorting puts declarations first,
then the input ranks in port order. Position variants follow their base
rule in the same assignment order. The minimum and Pareto solvers apply
the same permutations, independently of prices and missing error rates.
A schedule uses one eight-byte index per expanded rule per layer.
For ground outputs it ends at the lesser of the requested fuel and
the base vertex count plus two.
Each schedule has its own cap equal to `max_specialization_bytes`.
For stable witnesses, `Precedence::restricted` recomputes input ranks
using only producers within the selected prefix. A later helper could
otherwise enable an earlier producer. For positional witnesses, stable
sorting by the base permutation preserves the assignment order even
when variants of a rule occupy disjoint runs.
[producerRank_stable](lean/NCA/Planning/MinCost.lean) proves the abstract
stabilization bound in §2.17. Tests check concrete winner order.

[Specialize::forward](src/nca/native/specialize.elisa.inc) handles a
mixture of free inputs and generic outputs in one scope without
slots when every variable occurs in an input. The program
numbers variables in first input occurrence order even though each
record begins with its output. Each layer matches the preceding pool,
substitutes complete bindings into outputs and retains the resulting
instances in declaration order. Expansion stops at the depth bound or
a fixed pool. Goal lookup runs afterwards so a query cannot seed a
derivation. Python retains the given names and native goal identifiers,
decoding bindings only for inspected routes.

A declaration can now produce several output types. Their ranks use the
previous layer's ordering. Price and risk schedules retain every layer
through the requested depth for this fragment. Ordered witness search
computes its successful depth before allocating the corresponding
schedule. [Derivable.forwardJoin](lean/NCA/Planning/MinCost.lean) proves
the retention implication in §2.18 for ground derivations. Tests compare
the concrete enumeration, tie order, input positions and prices with
recursive search.

When polymorphic producers can introduce additional map sources,
forward expansion checks the supplied sequence constructor identifier
(`source_head`) against the root of each new term before the final
layer. Nested occurrences and goals appended after expansion cannot
trigger the check. By default an earlier source raises
`PlanningError.RequiresScope`. For output-determined contracts the
adapter enables `probe`. A unique earliest source at depth d causes
a second scan with only its element supplied, using the unused input
column as scratch. If the body needs no earlier map, the result gives
the source offset and map depth d + 1 instead of graph columns.
When this first layer cannot settle the request,
[Specialize::coverage](src/nca/native/specialize.elisa.inc) extends
the input closure in separate singleton scopes. A stack suspends the
outer search while each source element supplies the givens for its
body. Cached results are keyed by that element and depth, with reuse
at larger depths only after stabilization. A miss for every requested
goal permits a graph with givens and no producers. A workspace error
never counts as a miss.

The traversal also bounds the depth before a competing source or a
nested map can affect search. The adapter seeds output-directed
expansion with the unique source alongside the goals. Only the root
needs a map edge for each destination. A sequence row with body scope
−1 is destination-only. `Scopes::populate` rejects it in the source
list before writing any graph columns.

Map batches use one shallow layer more. If the unique source heads the
candidate order (first supplied, or first declared without any supplied)
and its body still needs no map, a nonnegative `priority_outputs` allows
it. The first `priority_outputs` entries in `origins`
identify ground sequence producers in registration order, stopping before
any incomplete body. These precede polymorphic sources. Only success is
conclusive there. This ordering argument uses
[firstSome_congr and firstSome_append_of_isSome](lean/NCA/Planning/Routing.lean)
assuming agreement on the retained candidates. It does not certify prices
or installation prefixes. `Specialize::final_source` also examines the
preceding root layer and its cached singleton bodies for a single goal. If
exactly one source can map to it, the search checks for an ordinary
derivation of that source and excludes earlier nested body maps. Backward
expansion then seeds both the earlier source and this final candidate.
[firstSome_sole_source](lean/NCA/Planning/MinCost.lean) proves
order independence assuming enumeration, sound exclusion and agreement
on the successful candidate. It does not verify the pattern enumerator.

[`nca.planner.MapBatch`](src/nca/planner/specialize.py) packs independent
(givens, single goal, positive depth) requests against a fixed library
without slots or required positions. Both the inputs and the output
must determine every variable. `Specialize::map_batch` takes the backward
program, including the final synthetic projection, and renumbers variables
for input-order joins. Each request triple gives the exclusive input and
goal ends followed by depth. Elisa discovers sources, constructs scopes,
searches and writes a self-contained witness before reusing scratch.
When the initial source search cannot certify a result, a scoped
reachability trace supplies candidate sequence types for each singleton
map body. The bounded decision search preserves the source order of
givens and declarations in each scope. For open source search, it
bounds the first producing declaration using ordinary reachability
and reachability that includes maps. Each selected source must be
enumerable and must precede every potentially feasible alternative
whose relative order is uncertain. The rank comparison uses
`NCA.precedes_of_disjoint_rank_bounds`.
An incomplete search raises `UnsupportedContract` for the whole batch.
Inspect results only after a successful run.

The first word per request is its exclusive end in the shared result
buffer. An empty row is a miss. Nodes appear in child-first order,
with the root last. Each node begins with declaration index and arity.
An application carries its bindings in output occurrence order. A given
(−1) carries its type and a map (−2) carries its element type. Each term
is a token count followed by prefix tokens. Child ordinals follow the
payload and are local to the row. `run()` returns a read-only view valid
until the next run. `result(index)` decodes just the requested tree.
The workspace budget covers four scratch columns and the result column.
Graph temporaries and the decision table are separate, with
`decision_cells` bounding the table and graph dimensions.

[`nca.planner.MapPlanner`](src/nca/planner/specialize.py) registers a
fixed rule library and canonical ground request types. Handles are
zero-based and local to that planner. The input buffer is a stream of
given type handles. Each request triple holds its exclusive given end,
a goal type handle, and positive depth. `Specialize::map_indexed_batch`
validates the handles and expands one input row at a time, preserving
order and repeated positions. It runs the same search and produces the
same packed witness format as `map_batch`. Its workspace budget includes
a fifth scratch column for expanded input tokens. The result buffer is
valid until the next call. Use separate planners for concurrent calls.
Python inspection decodes a selected tree on demand. The corresponding
list lookup property is `NCA.registered_givens_exact`.

[`CoverageBatch`](src/nca/planner/specialize.py) packs independent
(givens, alternative goals, fuel) requests for input-determined
contracts without callable slots. Its read-only result contains pairs
of first possible depth (zero for a miss) and single-source depth.
An entry is valid until the next call. The Elisa entry point
`Specialize::coverage_batch` takes cumulative input and goal ends plus
fuel per request. Its three scratch buffers are reused between requests.
Only consume the output on success.

[Derivable.scopedReach, singleSource, forwardWithoutSources and firstMap](lean/NCA/Planning/MinCost.lean)
prove the closure and retention arguments in §2.18. They do not verify
the packed representation, caching or the backward enumerator.

[Specialize::ground](src/nca/native/planning_parts/grounding.elisa.inc)
grounds input-determined declarations scope by scope (§2.19): the root
scope, every tuple of slot inputs and every element scope a derived
sequence opens, in rounds that feed map results back as givens. Distinct
scopes and instances are interned in a
[WordTable](src/nca/native/planning_parts/word_table.elisa.inc), so the
output lists each instance once, in first-seen order.
[Specialize::install_scoped](src/nca/native/planning_parts/scoped_install.elisa.inc)
then installs that list as the scoped graph in the same call: it numbers
the types and scopes in first-seen order, packs each instance once with
its rule's price and slot charges, and has `Scopes::populate` copy it into
every scope and append the map rules. It also writes the layout Python
needs to decode a type or an instance on demand, and reports whether the
position graph is needed and whether the givens are independent.
[install_scopes](src/nca/planner/scoped.py) reuses immutable declaration
patterns and installs each request as a `ScopedGraph`. Charges are reusable
only when the active pricing mode uses immutable data. Mutable charges are
read at each installation. Type names and instances decode only when a
plan names them. The grounding words share
`max_specialization_bytes`, and each graph column holds at most that many
bytes. `GroundPlanner` uses it for free contracts with slots,
for free contracts that meet sequences, and wherever the map-source probe
of §2.18 stops short of the requested depth. A library without complete
prices still answers `shallow` and `stable` natively; `solve`, `frontiers`
and the risk and scoped prices refuse it with `UnsupportedContract`.
[Derivable.forwardScoped](lean/NCA/Planning/MinCost.lean) proves the
retention argument for givens, applications and maps;
[SlotDerivable.forwardScoped](lean/NCA/Planning/Scoped/Slots.lean) proves
it for a model with callable slots, which derives what the slotless one
does when no contract has slots, and `SlotDerivable.rounds` and
`RoundDerivable.sound` prove the round schedule complete within the fuel
and sound. These concern the model: that the kernel grounds such a pool
and such rounds, and the candidate premise, rest on
`tests/planner/test_slot_grounding.py`, which compares the native plans
with the reference searches. The installed columns matched the Python
packing they replaced on every request of the gate below at fuel 0 to 4.
[ScopedBatch::shallow](src/nca/native/planning_parts/scoped_batch.elisa.inc)
answers many shallow requests over one library in one call: for each it
installs the scoped graph, expands input positions where a scope supplies a
type an instance takes twice, runs `Shallow::plan` and writes the witness as
an encoded plan of givens, maps and applications with their grounded
bindings. Its buffers grow up to the request budgets and are reused from
request to request; a request that exhausts one gets a status of its own
and the rest are still answered.
Use [nca.planner.plan_batch](src/nca/planner/scoped_batch.py) for a sequence
of ground requests over an input-determined library. For example,
`plan_batch(modules, [(available, goal), (other_inputs, other_goal)], fuel=3)`
packs both requests. To reuse the encoding, pass `ScopedRequests(modules, requests)`
and rebuild it when a manifest changes. The planner grounds each request
and returns `ScopedPlans`, which builds a plan's terms when it is read and
raises `MemoryError` for an exhausted request, as `GroundPlanner.shallow`
does. `tests/planner/test_slot_grounding.py` compares every plan of a batch
with the reference search.
Run `python benchmarks/episode_cpu.py grounding.scopes:batched --kernel
planning --entry scoped_shallow` to time batches of 64 requests over
changing givens with every plan read back. On 13 December 2026 a request
took 2.6 ms and 0.05–0.07% of the process CPU was outside Elisa;
`grounding.scopes:installation` times the single-request planner.
`ScopedRequests` packs requests once for batches planned again.
`execution.slots:planned` plans 64 requests, compiles their plans and runs
each program on 256 observations, every batch anew in three native calls.
For repeated batches, `SlotPrograms.run_all` accepts a `SlotWorkspace` with
the same request count, step count and output capacity. It reuses row
boundaries, counters and output buffers across different plans. Read
results before reusing the workspace. Each extracted `Result` owns its
copy, and only the spans returned by `value` contain defined output.

[Specialize::expand](src/nca/native/specialize.elisa.inc) takes prefix terms.
A nonnegative token indexes a constructor and its arity. Negative tokens
−1, −2, … denote local variables in first occurrence order. Each rule
begins with its output, followed by the types to substitute. Cumulative
ends delimit rules. The term pool stores the exclusive end before each
term. Records contain the registration index, term offset, one half-open
span per bound variable and one term offset per dependency.

[Installation](src/nca/planner/specialize.py) packs names and signatures,
seeds the requested goals and ground sequence outputs, and supplies a
structural rule to reach map body goals. Elisa matches repeated variables,
substitutes dependencies and explores distinct terms in breadth-first order.
Python unpacks output-determined instances in registration order.
For free inputs, `Specialize::install` converts join records directly
to dense vertex indices, rule prices and argument lists. The vertex
order is distinct givens followed by new outputs in registration order.
Unproduced goals are appended as isolated vertices. Inspection uses the
original record offsets to recover only the selected bindings.

`max_specialization_bytes`
defaults to 64 MiB split equally between term storage (including scratch
for the next term) and records. Exhaustion raises `MemoryError`. Allow
separately for program storage, temporary allocations and the resulting
ground graph. During join installation the five graph columns can use
up to three times the record capacity in bytes before trimming. Dense
vertex indexing needs one temporary word per occupied pool word.
Theorems 2.4 and 2.14 cover uniqueness and abstract closure.
[Derivable.finiteJoin](lean/NCA/Planning/MinCost.lean) proves Theorem 2.15
for the abstract ground library. Tests check the encoding, depth restriction
and exact tree order.

### Cost and risk frontiers

For additive costs and error bounds, `plan_pareto` answers a single
request. Use one ground catalog for repeated batches.

```python
frontiers = planner.frontiers(array("q", [1, 8, 32]), goal, errors,
                              fuel=12, max_error=0.05)
prices = frontiers.prices()  # borrowed, -1 if no feasible option
options = frontiers.result(1)  # inspect all tradeoffs, even above 0.05
frontiers.refresh(array("q", [2, 4, 16]))
```

Rates must be finite, nonnegative and valid for every queried length.
Mappings default missing entries to zero. A rate function is evaluated
once per module during preparation and may return `None` to exclude it.
When rates vary by request, use `risk_prices` to select a feasible price
for each length. For example, given one mapping per request in `bounds`:

```python
rows = array("d", (row.get(m.manifest.ref, -1.) for row in bounds
                   for m in planner.risk_modules))
batch = planner.risk_prices(lengths, goal, rows, fuel=12, max_error=0.05)
prices = batch.prices()  # read-only, borrowed until the next refresh
batch.refresh(next_lengths, next_rows)  # same number of requests
```

Each row has one column per distinct active module object in first-rule
order. Use −1 to exclude a module whose rate is unknown. All other entries
must be finite and nonnegative. This example excludes missing bounds.
`Pareto::columns` assigns the same column across bindings, contexts and
required-position variants. Structural maps have zero direct error.
`Pareto::project` expands a single snapshot for tree queries.
`Pareto::profiled` reads each row directly and reuses the decision buffers
between requests. Its workspace limit covers one query at a time. It
retains prices only. Failed refreshes invalidate the batch until a
successful refresh. Rebuild planning with Stage1 supporting indexed view
iteration (Elisa-compiler a550b6b25 or later).

The native batch APIs reject custom assessments. Expected call counts price both objectives.
Only justified upper bounds on calls and rates give worst-case guarantees.

[Pareto::solve](src/nca/native/pareto.elisa.inc) takes the ground tables
plus per-rule errors (−1 for unknown), target and limit. It enumerates
products of previous-depth frontiers, including slots before arguments.
Each frontier links nodes by increasing cost. An insertion skips dominated
points, keeps the first witness on equality and unlinks points it dominates.
Rule −(vertex + 1) marks a given. Each other node records the start of
its child indices in port order. The first feasible node supplies the
price. In §13.12, [`riskRow_spec`](lean/NCA/Planning/Pareto.lean) lifts the
threshold result to all eligible options under ordering, soundness and
coverage assumptions for each row. Tests
check the concrete links, floating-point charges and reconstructed trees.

The number of combinations may be exponential. The decision buffers
retain all accepted insertions until refresh, including superseded ones.
`max_workspace_bytes` defaults to 64 MiB for five eight-byte columns
per node and a shared child pool of two indices per reserved node.
This ratio imposes no individual arity limit. On exhaustion the wrapper
grows the buffers and retries within the budget, then raises `MemoryError`
if still insufficient. Allow separately for reallocation, the graph,
per-query roots and prices, two scratch rows of vertex indices and one
index per port. Discard outputs on failure. Refresh invalidates borrowed
prices and requires the original batch size.

### Composing evidence for search

[`RiskProgram`](src/nca/evidence/risk.py) snapshots the dependencies of
fixed routes or of a planner's active modules. Supply in-situ bounds by
primitive identity. The package's own route contributes its internal
charge. A requirement has zero direct charge because the caller supplies
the filling. Use the same lengths for charging and search.

```python
from nca.evidence import RiskProgram

program = RiskProgram.for_modules(planner.risk_modules)
packed = program.pack(bounds_by_identity)
rows = program.evaluate(lengths, packed)
batch = planner.risk_prices(lengths, goal, rows, max_error=0.05)
program.evaluate(next_lengths, packed, out=rows)
batch.refresh(next_lengths, rows)
```

One row of bounds broadcasts across all lengths. To change evidence
between requests, pass a flat row per length in `program.identities`
order. Missing bounds use −1, even for a zero multiplier. Use disjoint
input and output buffers. Rebuild after changing a declaration or route.
For full plans use `RiskProgram(routes)` with one result per root and
length. A single-root program also exposes `counts(length)` for the
invocation weights used by `evidence.route_bound`. Python checks trusted
attestations and looks up audit outcomes. Before reading outcomes,
`RouteRisk::allocate` splits the confidence budget among experts whose
weights are positive and whose exactness is unattested. It rescales by
the maximum, rounds the denominator up and each share down, and refuses
allocation if a positive share rounds down to zero. A sole recipient
gets the full budget.
[`routeAllocation_budget`](lean/NCA/Reliability/Risk.lean) proves §31.5's
budget inequality under these rounding bounds. Exact-ratio tests check
the binary64 implementation independently.

[RouteRisk::evaluate](src/nca/native/route_risk.elisa.inc) walks a
dependency-ordered table in Elisa. Source codes −1, −2 and −3−i denote
structural zero, unknown and primitive column i. Nonnegative codes refer
to earlier export implementations. Slots precede ordinary arguments in
storage. The sum evaluates arguments first to match `packages.charge`.
Each row is computed once per request, with one charge per incoming port.
For V rows and P ports, scratch space is O(V) and evaluation takes
O(V + P) per request plus reading bounds and writing roots. Counting
runs one pass per primitive identity. Shared evaluation assumes fixed
rates and call counts. Demand-dependent charges, shift certificates and
arbitrary callbacks remain on the Python path.

[`routeCharge_basis`](lean/NCA/Reliability/Risk.lean) proves the
unit-column decomposition of §31.2 for exact linear charges on an ordered
graph. The packing, floating-point evaluation and availability checks
are tested separately. The numerical result follows Python summation
semantics and does not guarantee outward rounding of the route total.

## Meaningful choice

`ChoiceModel` snapshots three stationary transition models and terminal
goal values for a caller-declared finite set of states. Its `evaluate(start,
steps)` method returns the same six fields as the callback-based
`meaningful_choice` reference, using one Elisa call. Supply transition rows
for each state, available move and default move in all three worlds. Values
and transitions can be replaced by installing a new snapshot.

The native solver counts distinct positive-probability final states in the
world without other actors. It computes terminal-value policies in the
actual and believed worlds, choosing the first available action on a
believed tie. It evaluates the believed policy in both actual worlds and
the default policy in the world with other actors. Five value columns
share two rolling horizon layers. `choice_bellman_step` proves that one
real-valued accessibility update bounds the judged continuation in the
same world, given that the previous layer obeys the bound. Standalone and
differential tests check the floating-point solver.

## Finite contingent decisions

`ContingentModel` installs state transitions, observations and rewards
for a caller-declared finite set of world/state pairs. Use
`ContingentModel.stochastic` when a state and action can produce
multiple transitions. Each `Transition` names its successor,
observation, reward and conditional probability. Each transition row
must have unit mass to within 1e-12.
`decide(belief, depth)` returns the best root action, its value and
the number of transitions considered. `plan(belief, depth)` also
returns the chosen continuation for every reachable observation.
Both operations have an encoded form that takes a belief vector in
the declared state order. The model uses an additive terminal value,
one value per world/state pair.

Elisa explores the outcome-conditioned continuations with an explicit
stack and coalesces mass arriving at the same successor. The
deterministic path keeps each branch's mass unnormalized.
`linear_branch_mass` proves the
terminal identity for a branch of positive mass. Expected immediate
rewards and discounted continuations also scale with that mass, so
the action comparison can use the unnormalized quantities.
`branch_choice_normalized` proves that division by a branch's
positive mass preserves the action ordering. When a full policy is
requested, the solver retains explored branches during the search and
projects only the chosen root's descendants. The result is a
parent-before-child table of action codes, observation codes and
conditional values. Python converts that table to `Branch` objects
without recursion. The root-only path keeps no trace.

For stochastic models, the solver groups joint transition mass by
observation and normalizes the successor belief before descent.
It weights each returned value by its incoming observation mass.
Very small incoming masses stay in log form until the value is applied,
so an underflowing probability can still contribute a representable
value. `stochastic_branch_mass` proves that grouping the transitions by
observation conserves mass in the real-valued model.

The native budget charges one transition per supported state when
evaluating a deterministic action, or one per positive-probability
edge when evaluating a stochastic action. It counts repeated visits.
The Python `Branching.plan` interface retains support for arbitrary
terminal callbacks.

## Adaptive planning depth

`Horizon.prepare(contexts)` snapshots the ordered depths, their
costs, and the visit counts and learned losses for the declared
contexts. `batch.run(episode)` chooses a depth for each visit and
then applies its optional `DepthAudit`. The audit supplies the
deepest search's best value and the values it gives the actions
chosen at the audited depths. Elisa computes and smooths the
regrets. The first visits and periodic checks use the deepest
configured depth. Other visits choose the first depth that minimizes
learned loss plus cost. `batch.judge(context, audit)` supports an
audit that arrives after a separate selection.

`batch.run_encoded` accepts context codes and sparse audit positions
and writes selections to a caller-owned buffer. Elisa validates the
entire episode before changing state or output. Unknown losses remain
unknown until their first audit. The Lean theorem `horizon_loss_bounds`
proves the real-valued running loss stays within the previous loss
and new regret. Standalone and differential tests check scheduling
and the floating-point implementation.

`AdaptivePlanner` combines an installed `HorizonBatch` and
`ContingentModel`. The host supplies the context and belief for
each visit. Elisa selects the depth and searches. At a deepest
visit it retains the deep value of each root action, solves the
shallower depths, and updates their losses using the deep values
of the actions they chose. The caller supplies the reflex action
for depth zero. A single per-visit transition budget covers the
main search and its audit. State changes commit only after the
entire batch succeeds. Both deterministic and stochastic transition
tables are supported. The result gives action codes, chosen depths,
values and charged transitions for each visit.

`AdaptivePlanner.simulate` instead starts from a belief and a hidden
world/state pair in the installed model. Elisa chooses the action,
realizes its transition and reward, and conditions on the emitted
observation before the next visit. The hidden state is used to
realize transitions and is kept out of the planner's decision input.
Supply one reproducible draw per visit for stochastic transitions.
The result gives the realized observations and rewards, the final
state and the final belief. `simulate_encoded` accepts numeric
context and state codes. Budget failures leave the horizon state
unchanged. The budget applies to search and audits, while the
simulated transition and belief update are performed once per
successful visit. The standalone test runs a complete episode
without CPython.

## Forecast scoring

`Foretelling.prepare(actions, outcomes)` snapshots stationary model
forecasts and the current explanation weights. Elisa seals the
action-major score table by applying the probability floor and taking
logs once. During `batch.score(episode)`, Elisa spreads the fixed share,
scores each observed outcome against those stored forecasts, and
renormalizes beliefs in log space. Missing observations still receive
the share step and contribute no evidence. An invalid or impossible
episode leaves the installed beliefs intact.

`batch.score_encoded(rows)` takes action/outcome integer pairs in
declared domain order, using `-1` for a missing outcome. The batch
returns the sum of predictive surprises and retains only the current
beliefs. Inspect them through `batch.weights()`. The original
interactive API still supports callback-based forecasts and a detailed
record of predictions and revisions. The [standalone test](tests/native/forecasting.elisa)
seals and scores a complete episode without CPython.
`forecast_episode_surprise` proves the real-valued identity underlying
the aggregate score. Numeric equivalence is tested separately.

Elisa Learn's `estimation/log_mixture.elisa` supplies fixed-share redistribution,
normalization and loss mixing. Agent owns action and outcome codes, missing
observations, the open explanation and publication of the episode posterior.

`Forecasting::mix_losses` combines finite nonnegative log losses for one
common observation. Supply normalized log weights, one per predictor,
and a separate scratch view of equal length. The call returns the mixture
loss and updates the weights in place. Zero prior mass stays zero. Common
loss is removed before normalization to preserve relative weights even
for large values. A rejected update may alter scratch but leaves weights
unchanged. Carry the posterior to the next observation without switching.
In `Planning/Acting.lean`, `forecast_mixture_surprise` and
`forecast_mixture_retention` prove the real-valued telescoping identity
and loss bound assuming positive prefix masses and the component floor.
The caller supplies aligned predictions. The proof does not cover FP64
rounding, score calibration or rewards from a changed control policy.

## Goal inference and stochastic inverse planning

[Watching](src/nca/planner/wanting.py) offers an installed batch interface
for §92.1. Prepare it with `watcher.prepare([(state, action, steps_left), ...])`.
The model and goal values are snapshotted from the Python callbacks.
`batch.posterior()` starts at the original prior and consumes the full
observation sequence. `batch.posterior(other_events)` uses the same snapshot
with new evidence. The batch requires the native planning extension. The
interactive watcher still uses the Python reference.

`Inverse::infer_goals` accepts transition rows in the format described
below, dense state-major goal values and pairs of transition row and
remaining horizon. It computes hard Bellman values on reachable layers,
using terminal rewards or summed rewards as configured. The likelihood
table has one column per positive prior. Goal values retain their original
column indices and the output restores exact zeros for excluded goals.
The filter applies observations in chronological order. It subtracts the
previous maximum log weight before adding each new log likelihood, so
centering needs no separate pass per observation. The final softmax
centers the last update or the prior for empty evidence. `shift_says_nothing` and
`goal_update_scale` prove invariance under action-value shifts and prior
rescaling over the reals. The standalone and differential tests cover
the floating-point implementation.

[MaximumEntropy](src/nca/planner/wanting.py) fits state rewards from
observed actions (§92.2). Use `batch = learner.prepare(paths)` to snapshot
a stationary model. Then `batch.fit()` fits the original observations,
`batch.fit(other_paths)` replaces the evidence for one fit, and
`batch.evaluate(weights)` returns the original log likelihood and the
gradient with the Gaussian prior. Each fit starts at zero. Reinstall when
callbacks change or new paths require states or transitions beyond the
snapshot. A path contains one more state than action. Its final sampled
state is not a substitute for a conditional expectation.

The [adapter](src/nca/planner/inverse.py) assigns indices to hashable
states and actions. Transition rows are in state-major order, with
cumulative exclusive edge ends, destination indices and probabilities.
Each nonempty row has unit mass to within 1e-12. Terminal-only states can
have empty rows. Features are dense by state. Observations are transition
row indices in chronological order with one exclusive end per path.

[Inverse::paths](src/nca/native/inverse.elisa.inc) groups observations
by remaining horizon. `Inverse::solve` accepts those grouped observations
directly and an optional query state at the largest horizon. It discovers
the reachable state sets backwards, then evaluates soft values and their
derivatives in increasing horizon order. Two layers of value and derivative
storage are reused. Each observation contributes its conditional derivative
minus the policy expectation. A zero-round call returns log likelihood,
gradient, expected features and policy in that order. The last two fields
are meaningful only for a query. Positive rounds return fitted weights.
Include the planning definitions and the math declarations from
[the standalone test](tests/native/planning.elisa) to run without CPython.

`learner.backend` reports `elisa` or `python`. The ordinary interface retains
the Python reference for builds without native planning. The prepared
interface requires Elisa. Set `NCA_NATIVE=required` to reject missing kernels.

## Finite causal queries

Use `Causal.prepare(domains)` to install a finite structural model from
the existing mechanism callbacks. The snapshot contains one response
table per variable, indexed by its ordered parent values and local noise.
`batch.evaluate(queries)` accepts a sequence of `CausalQuery` values. The
`observed` settings describe the world in which `evidence` was seen. The
`hypothetical` settings describe the world whose outcome is requested.
Matching settings describe conditioning within one world. Different
settings replay the same compatible noise choices in the hypothetical
world. A per-query `max_cases` limits the joint noise enumeration.

The [Elisa solver](src/nca/native/causal.elisa.inc) validates the tables,
enumerates joint noise choices without building the Cartesian product in
memory, and normalizes the compatible outcome masses in log space.
Elisa Learn’s `estimation/softmax.elisa` supplies scaled weights and
log normalizers for inference, structure posteriors and intervention
scores. Agent preserves the distinction between an impossible outcome
(encoded as −1) and a supported probability that rounds to zero.
`counterfactual_mass` proves that the hypothetical bins sum to the
observed evidence mass in the real-valued specification. The
[standalone test](tests/native/causal.elisa) exercises both worlds without
CPython. The callback-driven `Causal` methods remain available in Python.

`Structures.prepare(max_cells=...)` snapshots the current structure
posterior and sufficient statistics. Its native learner assigns one
count table to each child and ordered parent family shared by the
candidate graphs. A table contains one block per parent context, with
one count per child value and one total. The optional cell budget
bounds that dense allocation. Each row is scored before its counts
can affect another row. A set variable is skipped as a child and
remains visible to its children. `fully_intervened_row` proves the
likelihood is one when all mechanisms are replaced.

`batch.learn(observations)` takes labeled rows and intervention sets,
assimilates them in order, and returns the updated posterior.
Python validates and converts each labeled row on every call. For replay,
take a snapshot with `rows = batch.encode(observations)` and reuse it
with `batch.learn_encoded(rows)`. Encoding leaves the learner unchanged.
Edits to the original observations require a new snapshot. Buffers carry
no schema, so the variable and domain orders must match. For sustained
learning from fresh data, supply encoded buffers directly from the producer.
`batch.apply_encoded(rows)` consumes an integer buffer in declared
variable order, using domain indices and `-1 - value_code` for fixed
variables. It updates the sufficient statistics and log weights in
place. The posterior is available separately through `batch.weights()`.
Use `batch.learn_encoded(rows)` to update the same state and return the
posterior in one call to Elisa.
For producers with separate row-major buffers, `batch.apply_flagged(values,
flags)` accepts nonnegative 64-bit domain indices and one unsigned byte per
value (0 observed, 1 fixed). The values and flags must have equal lengths
and contain complete rows. Both buffers are borrowed for the call.

Elisa callers use `StructureLearning::observe` for signed codes or
`StructureLearning::observe_flagged` for separate views. Both require
`StructureLearning::ObservationInput`. Static handlers validate the entire
batch before updating counts and select which children contribute evidence.
A fixed variable remains visible as a parent. Neither handler needs a
repacked observation matrix.

`batch.information(settings)` scores several interventions
or observations in one call without updating the learner. Agent
enumerates compatible outcomes, evaluates each shared family once per
outcome and tracks the largest log joint while scoring candidates.
Learn's `LogMixture::normalize` converts a copy of the weights to log
priors. `LogMixture::add_information` accumulates joint probability
times log likelihood ratio against the predictive mixture in nats. Pass `max_outcomes` to bound the
enumeration for each setting. `information_cell` proves the equivalence
between this likelihood-ratio contribution and the change in log
belief for a positive joint cell. The original single-row reference
methods still run in Python.

`structures(variables, most_parents)` uses native candidate search when
the causal extension is available. It preserves the cardinality-then-
lexicographic order of each variable's parent sets and the product order
across variables. During the search, adding a parent set that closes a
cycle eliminates the whole prefix. `cyclic_prefix_prunes` proves that
the cycle survives every extension. `StructureBatch.generate(domains,
most_parents)` generates the same candidates with uniform prior weights
and installs their shared numeric family tables directly. An Elisa
`StructureLearner` owns the generated tables, domain sizes, counts and
log weights in one region. Python keeps the label mapping and a handle
to the learner. Observations borrow it for the duration of an update.
The public `structures` function projects labeled graphs for inspection. Both
paths accept a graph count budget, and learner generation also accepts
a count cell budget. The standalone causal test feeds the generated
numeric tables into learning without CPython.

## Measuring native CPU time

Independent packages can reuse `episode_cpu.build` with a source path and
platform link flags. The package supplies the workload and checks that the
loaded extension matches the instrumented build before calling `measure`.

`python benchmarks/episode_cpu.py --workloads [NAME ...]` runs the
representative control of each workload in its own process and prints one
table row each. The default strict ceiling is 1% outside Elisa. Use
`python benchmarks/episode_cpu.py --workloads --cpu-budget 10 [NAME ...]`
for the 10% migration milestone. Use `--cpu-budget 5` for the intermediate target. The same option applies to individual
providers. All modes report the three ceilings from the same unrounded
samples. Every sample must meet the selected ceiling. The samples follow
128 untimed warmup batches, so they measure the sustained state rather than
interpreter specialization and first-use caches. Process failures,
missing native entries and requested memory limits still gate the run.

`CONVERSIONS` in `benchmarks/episode_cpu.py` pairs object-based calls with
packed calls of the same computation. An object-based call converts its
Python arguments on every invocation, so its share measures that
conversion; the packed call is the recurring form and must meet the
ceiling in every sample. Selecting an object-based control also schedules
its packed counterpart once, and the table reports both CPU ranges.

`FORMS` lists independent verification references, interactive single steps
and one-time setup. Selecting one also runs its named sustained control.
The table reports both CPU ranges and identifies the sustained control
that must meet the ceiling. Process, native entry and memory checks still
apply to both.

Add `--reports PATH` to a workload run to save the command, exit status,
standard output (including the unrounded JSON samples) and standard error
of each completed child. Choose a new directory outside the checkout.
On timeout the report records a null exit status, the deadline, captured
output and `partial_samples`. Each sample is saved after its checks and
outside the timed batches. Even a full sample set cannot pass if the child
times out before completing its memory checks and cleanup.
The suite compiles each kernel once in a temporary directory. Each child
instruments its own wrapper, links its own extension and verifies the loaded
path. Before accepting a row, the parent checks the provider, kernel,
entry points, host charges and call schedule against the requested control.
Each sample records the observed count for each entry as `calls_<entry>`.
Both processes check these counts against the schedule, including periodic
and warmup-only calls. The parent also checks their sum against the total
crossings and recomputes the CPU share from the process and native times. The next suite invocation starts with an empty
build directory.
Keep sources and toolchain fixed during a run.

For goal inference and inverse fitting, `crossings` includes the native
entries that pack changing Python inputs or install a fresh model.
The JSON report lists these under `host_charged_entries`. Their entire
CPU time stays outside the timed kernel because they convert Python
objects or invoke callbacks. The gate verifies each entry count in each
sample. Crossings count calls from Python into the extension. A callback
from the extension into Python does not increment that counter.

For a single provider with host-charged entries, add `--profile-host`
to time each entry separately. For example, run
`python benchmarks/episode_cpu.py planning:changing_watching --kernel planning --entry infer_goals_into --profile-host --cpu-budget 10`.
Each sample reports `host_ns_encode_observations` in calling-thread CPU
nanoseconds across all timed batches. These intervals include callbacks
inside the entry and exclude wrapper conversion. They remain charged to
the host. Use the default run for comparisons without extra clock reads.

Each filter must match part of a workload name or provider.
An empty or unmatched filter stops the command before any control runs.
Missing `NCA_BENCH_*` libraries and rows outside the allowance fail the
command. Five samples each on 13 December 2026 (a second run on
a quiet machine for the rows marked so):

| Workload | Control | Outside Elisa | A batch |
| --- | --- | --- | --- |
| planning | `planning:batched` | 0.20–0.36% | 0.49 ms |
| planning with slots | `grounding.scopes:batched` | 0.05–0.07% | 169 ms |
| planning and running with slots | `execution.slots:planned` | 0.54–0.60% | 3.5 ms |
| working memory, steps | `page_journal:working_steps` (quiet) | 0.37–0.52% | 3.9 ms |
| working memory, reads | `page_journal:working_points` (quiet) | 0.33–0.51% | 2.6 ms |
| residency | `residency:encoded` | 0.09–0.14% | 2.9 ms |
| training, trust | `learning.trust:fitting` | 0.70–0.86% | 0.12 ms |
| training, interfaces | `learning.acquisition:packed_fit` | 0.51–0.76% | 0.14 ms |
| replay | `retained_replay:native` | 0.30–0.42% | 0.32 ms |
| consolidation, Python fitter | `learning.consolidation:consolidating` | 0.65–0.70% | 0.60 ms |
| consolidation, native fitter | `learning.consolidation:fitting` | 0.52–0.71% | 0.51 ms |
| consolidation, selection | `learning.consolidation:selecting` | 0.29–0.53% | 0.69 ms |
| acquisition, Python fitter | `learning.testing:acquiring` | 0.89–1.56% (14 December; over budget: about 2.5 µs of Python a decision, the fitter and sampler callbacks included, around one test call and a cutoff table settled 16 decisions at a time by `DecisionPlans`) | 0.24 ms |
| acquisition, native learner | `learning.testing:acquiring_fitted` | 0.41–0.69% (14 December) | 0.25 ms |
| certification | `learning.testing:sustained_certifying` | 0.45–0.62% | 0.20 ms |
| evaluation | `learning.testing:streamed_evaluating` (14 December) | 0.20–0.26% | 0.35 ms |
| routing | `choosing:routed` | 0.54–0.66% | 0.35 ms |
| simulation | `adaptive:simulations` | 0.81–0.98% | 0.88 ms |
| causal inference | `causal:encoded_queries` (quiet) | 0.06–0.07% | 0.70 ms |
| causal learning | `causal:encoded_learning` | 0.37–0.47% | 0.10 ms |
| forecasting | `forecasting:encoded_episodes` | 0.29–0.37% | 0.15 ms |
| expert execution | `execution.streams:sequence_execution` | 0.46–0.53% | 0.17 ms |
| live judging | `learning.inquiry:judging` (18 December; `NCA_BENCH_WORLD` from `tests/learning/inquiry/inquiry_world.elisa`) | 0.30–0.52% | 2.7 ms |

Remeasured on 14 December 2026 (five samples each; `execution.slots:planned` was not run,
its slot library not being built): every row but two stays within the allowance, the
largest being simulation 0.82–0.96%, consolidation through a Python fitter 0.62–0.92% and
evaluation 0.73–0.99%. Acquisition through a Python fitter reads 1.17–1.64% and
certification 0.88–1.14%, both over. Certification's native batch now takes 0.090 ms
(0.20 ms on 13 December), so the fixed cost of a crossing, about 1 µs with the gate's
two clock reads, now weighs as much as the allowance; its three records are already
read with interned field names.

When Inquiry rebuilds its learner, it snapshots the selected numeric
readings, dense action IDs and verdicts from the shared columns. Action
names are registered once per group. For groups with equivalent images,
Elisa's `project_images` builds each comparison order once and selects
the requested probes directly from the winning image of each row.
View growth, shedding and cost computation use the same operation in
full-width mode. The current view still determines which image wins,
but all probes of the winning image are available for comparison.
Groups without alternative images retain their original orientation.
Inquiry reuses packed transformations while the ordered groups have
the same turns and pivots. Each projection reads the current probe view
and observations. The packed transformation cache is excluded from saves.
Elisa writes the projection into the new learner's appendable row buffer.
The learner copies shared action IDs and verdicts so subsequent changes
to Inquiry's columns cannot affect pending judgements.

`Inquiry.cost` resolves the action group and probe indices in Python.
Elisa's `probe_set_cost` uses the relevance class table to count minority
verdicts and distinct classes for that group. Table capacity depends on
the number of matching judgements, independent of the largest reading
code. Full keys distinguish observations even when their hashes collide.

`Inquiry.costs(subsets, action)` scores variable-length candidate sets
in input order. It reuses packed indices when the same immutable integer
tuples recur in the same order at the same probe width. Scores always
use current observations. Read-only history views are refreshed on
appends and frame changes. When actions have assigned frames, Elisa's
`apply_turns` validates the turn table and all row indices before writing
aligned readings. Appends align only new rows. A replacement frame map
recomputes the whole history. Capacity growth copies only populated rows.
For equivalent images, `image_set_costs`
selects the requested group's rows, resolves their images and scores all
candidates in one call. Other groups go directly to `probe_set_costs`.
Both paths validate every boundary before writing scores. The
`learning.inquiry:costing` control compares all twenty three-probe sets
over six probes with independent counts for 1,024 observations. Five
samples on 18 December 2026 measured 3.30–3.78% outside Elisa, within
the 5% budget, with one native call per batch.

Plain coded batches retain their numeric readings and verdicts in the
history columns, alongside the original action objects. Inspecting the
case lists, serializing the learner or making a scalar update materializes
the lists. Subsequent appends update those same lists so callers holding
a reference see new judgements. Plain coded admission validates action
IDs before extending those lists. If hashing an action fails, the
partial batch and its new IDs are discarded.

When plain view growth leaves the selected probes unchanged, Inquiry
appends the new readings, numeric action IDs and verdicts to the existing
learner. A view change requires full replay.
`learning.inquiry:appending` measures admission and voting over 32
then 1,024 coded observations. It checks both votes against independent
scalar histories. Each labeled batch numbers its actions and then updates
the view. On a plain view, voting projects the pending rows directly from
the retained history as it replays them. If pending scalar judgments already
own projected rows, the next batch joins them in the same replay.
Native view growth stops scanning successive judgment prefixes when the
view reaches its configured limit or holds every probe.

The `inquiry rebuild` controls in `benchmarks/episode_cpu.py --workloads`
measure rebuilding from retained history and casting the first vote.
They require one `project_images` and one `relevance_replay` call per batch
and compare against scalar judgement replay. Five samples on 18 December
2026 measured 35.63–45.49% outside Elisa for 64 cases and 1.07–1.44%
for 1,024 cases. Only the longer history met the 5% budget.

The separate `learning.inquiry:replaying` control starts a fresh
`ReplayedRelevance` learner with 64 coded judgements and four queries.
The companion `learning.inquiry:replaying_narrow` control uses two
components with a configured set bound of 64. Replay keys store the
set and action identifiers plus at most `min(components, largest)`
readings. The same width governs allocation, hashing, growth and lookup
for a given view. Rebuilding a wider view uses the original set bound.
Coded replay and inquiry share first-seen action numbering and reject
non-integer, negative or out-of-range readings before admitting them.
Coded replay validates the underlying readings, including masked array
entries, and snapshots them before coding actions. Both APIs pass immutable
tuples of labels and verdicts to the Elisa binding `pack_judgements`.
It converts verdicts before looking up labels, writing into unpublished
columns. Inquiry can also pass a one-dimensional NumPy boolean column to
`pack_typed_judgements`. With contiguous, aligned int64 readings, the
plain deferred-history path uses `stage_typed_judgements` to check and
copy the readings into the unpublished tail during the same call. Elisa
snapshots the readings and verdicts before it hashes action labels. If
conversion fails, newly assigned names are rolled back.
An action, verdict or observation callback cannot recursively judge or
flush the same learner during an operation. The inner call raises
`RuntimeError` before it can change the pending columns.
The CPU controls charge the entire binding to the host, including all
callbacks. Each coded replay batch crosses this boundary once, and the
two-batch append control crosses it twice. The replay kernels themselves
consume numeric views without Python objects.

The CPU gate checks each inquiry batch against its fixed size, including
warmup and the two correctness checks around each sample. Independent
histories cover 64 × 64 judgements. Sustained schedules and retained
windows cover 64 × 512, regardless of the number of native calls. Candidate
costing counts 20 subsets and live judging counts 400 world steps.

Numeric producers can install an `InquiryActionCatalog` and pass int64
action IDs and boolean verdicts to `Inquiry.judge_indexed_rows`. The
Elisa kernel stages the columns, checks the readings and action IDs, and
replays view growth in one call before the tail becomes visible.
With a stable catalog and plain view growth, Inquiry keeps the history
numeric until a caller requests the Python cases or saves the model.
Switching catalogs or using action transforms resolves the labels through
the ordinary admission path. With a plain view, relevance borrows the
pending rows from that history. At replay, Elisa maps the family of sets
to the selected probe columns and reads the original rows directly.
`Inquiry.votes_indexed_rows` takes the same action catalog and readings
already projected onto the current view. When the learner holds those
action IDs, the replay binding consumes the columns directly.

`InquiryActionCatalog.prepare` resolves a tuple of labels and publishes a
read-only action column only after every lookup succeeds. For catalogs of
up to eight exact strings, `match_text_catalog_actions` borrows the tuple
and compares object identities. It reads only the pinned pointers, runs no
Python code, and returns the length of the matched prefix. From the first
miss, `encode_catalog_actions` looks up the rest of the batch in a second
call, preserving Python's hashing, equality and exception order. Larger and
mixed catalogs use general lookup for the whole batch. The fresh-label CPU
control times the identity pass as Elisa work. A lookup call would count
against the host because dictionary lookups can invoke Python callbacks.

For a complete schedule of plain coded judgments and queries,
`replay_indexed_inquiry` submits numeric columns and paired cumulative
batch ends in one call. Query rows contain all probes, so Elisa can grow
the view before selecting the readings for each batch of votes.
`InquiryLoop::replay_judged` owns the relevance storage, updates the counts
after each batch, and rebuilds them from the retained rows when the view
grows. It returns the final view, its length after each batch, and the
vote columns. A later call starts a new schedule with an empty view.

Elisa callers that receive batches over time can instead construct an
`InquiryLoop::indexed_inquiry` and submit batches to `judge_indexed`.
The learner owns the admitted readings and retains its relevance counts
between calls. It grows and recounts through the same implementation as
the packed schedule. `indexed_votes` reads the retained state, and
`indexed_view` borrows its current view. Input and recoverable capacity
errors leave the admitted rows and votes intact. The standalone inquiry
test exercises resumption and rejection without a Python process.

For a live Elisa producer, `InquiryLoop::run_indexed` drives an
`InquiryLoop::IndexedInquiryStream` static handler. The producer fills
prefixes of reusable judgment and query buffers and can use each round's
votes to choose its next batch. It can end the stream or signal an error.
The round limit leaves the learner ready to resume. A rejected batch
does not reach the observer, and previously admitted batches remain usable.

Python producers can use `IndexedInquirySession` as a context manager.
Each `step` submits one batch of judgments and full-width queries in one
call. Elisa validates the queries before admitting the batch, and the
returned view and votes are backed by caller-owned arrays. The session
retains the learner in a private arena. `close` releases that arena through
the native `close_indexed_inquiry` call, and every later step, replay or
close of the same learner is rejected. A session that is never closed is
released when its capsule is collected.

For an immediate answer to each incoming batch, `step_packed` accepts
five flat contiguous memoryviews. Readings and queries use row-major
order at the session width. These columns and both action ID columns use
native signed 64-bit integers. Verdicts use unsigned bytes with values
zero or one. The call borrows the inputs and returns a pair of independent
NumPy arrays for the current probe order and the two votes per query.
Single steps, retained schedules and standalone indexed replay allocate
at most the configured probe limit for each reply. The retained learner
uses the same bound for selected indices. Scoring still considers every
input column. Native indexed calls accept output capacities from the
smaller of that limit and the input width through the full width. Without
a limit it requires the full width. It checks capacity before accepting
observations and writes only the selected prefix. The retained
online CPU control requires 64 separate replies for 64 batches of 512
judgements, including input slicing, output allocation and session closure.
The producer may use each reply to construct its next batch.

A producer with stable action labels can open the session with an
`InquiryActionCatalog`. The catalog's `prepare` method resolves labels into
a read-only action column that both `step` and `replay` can reuse. A prepared
column belongs to the catalog that encoded it, so a session rejects a
column from another catalog before admitting any judgments. Fresh Python
labels still require Python lookups when preparing a new column. Producers
that already generate integer IDs can pass their int64 columns directly.

When several batches are ready, `IndexedInquirySession.replay` submits a
window with paired cumulative ends. Elisa checks the entire window and stages
its rows once. It admits each batch and scores its queries over the resulting
prefix. The next window starts from that same learner. Malformed input leaves
it unchanged. On a recoverable capacity failure, the exception carries the
completed window prefix and Elisa discards the uncommitted rows.

Python reserves private record and class arrays for the first batch.
Inquiry and Python replay share the same Elisa class-table sizing rule.
It keeps the power-of-two table at most half full and checks allocation
sizes before doubling. Python caches repeated sizing requests.
When new actions appear, Elisa's `RelevanceState::expand_records`
checks that the old and new columns align and that the new records
can hold the entire prefix. It copies the published records into the
replacement columns and initializes only the new slots. Fresh replay
and growth share the same initialization rules for both voting modes.
Elisa checks capacity and query shape before initializing those arrays
in `relevance_replay`. Python publishes them only after success. When
alternatives share one immutable observation tuple, Python sends one
coded row and sets `shared` on the replay or voting call. Elisa reads
that row for each action. The default contract still requires one row
per action. Mutable observations and mixed batches retain separate rows.
`ReplayedRelevance.choose` uses the native inquiry loop's majority rule.
The earliest widest positive margin wins without a random draw. Otherwise
Elisa returns the neutral alternatives in order, or all alternatives if
every vote is negative. Replay writes those indices directly into the
caller’s buffer. Native inquiry draws an eligible rank and finds its
offer in order. Neither path allocates a temporary candidate list.
Python draws once from the replay buffer with the caller's
generator, even for a single alternative. The `learning.inquiry:replay_choice`
control measures one `relevance_replay_choice` call per batch and checks
the chosen index against the independent learner. The call reuses the
query action column for indices after successful replay. Growing the
class table or querying an existing history without pending judgements
uses a separate `relevance_options` call.

Agent owns the relevance classes, contradiction counts and voting rule.
Native replay growth checks both power-of-two table sizes, column lengths
and the old occupancy against its recorded count and half-load limit
before clearing replacement storage. The replacement remains private
scratch until replay succeeds. Ordinary lookups rely on callers preserving
the initialized table between calls and avoid recounting occupied slots.

For independent coded histories of equal length, `replay_histories`
accepts a leading history dimension. Elisa validates the complete batch
before publishing tallies, including nonnegative query readings. Negative
query action IDs still denote unknown actions. Contiguous boolean verdicts
are borrowed as bytes, with every nonzero value interpreted as true.
Elisa reuses one component enumeration and resets the records and class
counts between histories. A `RelevanceReplayWorkspace` retains one
layout across calls, serializes access to that scratch and leaves each
result independently owned. Each history may supply
one observation for all its questions. With an int64 `choice_seeds` vector,
`replay_histories` returns one question index per history. The native
`relevance_choices` entry reuses one row of tallies and writes indices
into a private copy of the seeds. Each history uses the same majority
rule and SplitMix64 fallback as the native inquiry loop. The
`choosing_histories` and `choosing_histories_narrow` controls check
these decisions against independent learners. The sustained controls measure
64 histories of 64 judgements with four questions each, including query
packing and result allocation. Single-history controls remain separate.

Elisa enumerates the component sets once for both judging and voting. The
standalone inquiry loop retains this enumeration with the counts across
votes, judgements and table growth. Rebuilding the counts creates a new
enumeration for the current view. The loop sizes each key to the smaller
of the configured set bound and the current view width. On a rebuild it
reserves space for the known history in one allocation per column.
Incremental growth uses the same half-full limit and checks the byte
capacity of the key table before doubling. The loop prepares a separate history
for shedding only when realignment can remove probes.

Five samples of the fresh replay control on 18 December 2026 measured
6.26–8.01% outside Elisa with one crossing per batch, above the 5% target.

`Examiner.test_many` (`loss_tests`) runs one loss test from each of several first cases in
one call, as successive `test` calls would. Certifying four consecutive windows of 16,384
fresh cases a call (`learning.testing:streamed_certifying`, now the certification row)
reads 0.22–0.34% at 0.35 ms a call.
`Examiner.score_windows` (`score_windows`) likewise scores four consecutive windows of 16,384
cases a call (`learning.testing:streamed_evaluating`, now the evaluation row); one window a
call read 0.80–1.02% on 14 December.

For the fixed acquisition, certification and evaluation controls, the
CPU suite checks the reported validation case total in every sample
against the scheduled windows and requires a checked batch before and
after timing. Training examples are separate from that total.

Consolidation and acquisition through a Python fitter pass with little
margin, 2–3 µs outside Elisa a decision each, and exceed the allowance when
the machine is loaded; with a native learner each decision is one call and
the share about halves. The working-memory controls read up to 2% while
another build loaded the machine.

Run `python benchmarks/episode_cpu.py module:factory` with the compiler and
runtime environment above and a trusted installed workload. The factory
performs one-time setup and returns a callable that prepares the batch,
checks the results and returns the step count. It may instead return that
run and a check of the latest batch apart: comparing with a reference is
verification, not part of the workload, so the gate checks one batch before
and one after each timed sample, outside the timed batches and before the
native calls are counted, and reports the check's CPU. The gate expects one call to
each selected entry per batch unless `--calls-per-batch` specifies another
exact count per entry. For periodic entries such as
`--with stats:decision_cutoffs:1/16`, use at least 16 batches so each
sample observes the entry. A full 32 batches must include exactly two
calls. A partial period can round the expected count up or down. Repeat `--entry` to time multiple operations.
Planning builds use `llvm-nm` and `llvm-objcopy` on PATH or the paths in
`ELISA_LLVM_NM` and `ELISA_LLVM_OBJCOPY` to match the extension linker.
Keep recurring preparation inside the callable. Use separate providers for
different input representations. The gate forces required mode and builds
an isolated binding with the calling thread's CPU clock around the emitted
Elisa call. That clock reads in 41 ns steps for about 0.1 µs on macOS, where
the process clock reads in 1 µs steps for 0.25 µs; CPU a kernel's own
threads spend counts in the process total but not as native, so the share
stays an upper bound. Figures taken before 13 December 2026 used the
process clock and timed their checks with the workload.
The object uses O2 and position-independent code to match the extension
defaults. For search, run
`python benchmarks/episode_cpu.py planning:batched --kernel planning`.
Use `planning:shallow_depths --kernel planning --entry depths` for every
subset of eight installed inputs, including comparison of all 256 depths.
Run `planning:ordered_prefixes` and `planning:stable_prefixes` with
`--kernel planning --entry prefixes` to check both declaration orders
against an exhaustive prefix scan for those scopes.
Use `planning:repeated_arguments --kernel planning --entry shallow --entry stable --calls-per-batch 8 --batches 256`
to include constructing and checking both public witnesses for every
subset of three input positions.
Use `planning:packed_arguments --kernel planning --entry witnesses --batches 256`
for the same sixteen searches with packed output comparison. Both
small workloads exceed the allowance. Their sustained form,
`planning:batched_arguments --kernel planning --entry witnesses`, checks both
witnesses for every satisfiable requirement over eight independent type
families of eight inputs, 320 searches a crossing (0.03% outside Elisa on
20 December 2026). For 64 searches across a cyclic
library, use `planning:route_catalog --kernel planning --entry witnesses`
to include packing each batch, or `planning:installed_catalog` with
the same flags to reuse requests and set depth at dispatch. Both
compare every output byte against results checked before timing.
Only the installed catalog met the allowance. These packed controls
exclude graph installation and Python tree decoding.
Use `planning:specialized` for nested output-determined types.
`planning:competing_catalog --kernel planning --entry ordered_witnesses`
alternates depths two and three for 68 packed queries with competing
producers. Use `planning:forward_catalog` with the same flags and
`--batches 8` for mixed input and output patterns at depths four and
eight. Both installed workloads met the allowance.
`planning:late_sources --kernel planning --entry ordered_witnesses --batches 256`
alternates depths three and four on a catalog that first exposes
sequence values at depth four. This sustained packed control passed.
An eight-batch sample exceeded the allowance.
`planning:first_maps --kernel planning --entry witnesses --batches 256`
alternates depths two and three for a unique source and 33 sequence
goals, including a miss. This installed control met the allowance.
It excludes installation, request packing and Python tree decoding.
`planning:nested_sources --kernel planning --entry coverage --batches 256`
checks individual packed reachability queries and exceeded the allowance.
For the public API, `planning:changing_sources --kernel planner --entry shallow --samples 3 --batches 1024`
rotates element types and includes input construction, installation,
search, tree decoding and comparison. A batch takes 28 µs, most of it
in Python, so this control exceeds the allowance.
The corresponding `planning:source_batch --kernel planning --entry map_batch --samples 5 --batches 1024 --max-growth-bytes 8388608`
control met the allowance with 32 requests per call. It compares the
full packed result each time. Request packing and Python tree inspection
occur once at setup. `planning:scoped_source_batch` uses the same
benchmark options and checks 32 packed witnesses and misses with
competing open source productions.
`planning:indexed_source_batch --kernel planning --entry map_indexed_batch`
uses the same scoped queries in changing orders. Each timed call copies
given and goal handles into reused buffers, validates and expands them
in Elisa, and compares the packed witnesses. It excludes registration,
creation of external type handles, and Python tree inspection.
`planning:witness_execution --kernel episodes --entry run_witness`
profiles a two-expert packed chain over 256 observations. Set
`NCA_BENCH_EXPERT` to a shared library built from
[`tests/native/expert.elisa`](tests/native/expert.elisa). The control times
witness validation, execution, accounting and packed byte comparison.
It prepares the witness during setup and measures one Python crossing
per execution batch. The current control exceeds the 1% allowance: on
14 December 2026, 24% outside Elisa at 256 observations and 2.2–2.3% at
4,096 (`execution.streams:witness_execution`), and 1.2–1.4% from a prepared chain,
which crosses as one packed program and plain buffers (`run_prepared_witness`,
13 arguments).
About 1 µs a call is fixed: 0.3 µs of Python and the rest converting the
binding's 18 arguments.
`planning:graph_execution --kernel episodes --entry run_graph` uses
`NCA_BENCH_PORT_EXPERT` pointing to a shared library built from
[`tests/native/ports.elisa`](tests/native/ports.elisa). It times execution
and packed result comparison for 256 observations through a two-input
join. The planner witness is prepared at setup. The current control
exceeds the 1% CPU allowance: 19% at 256 observations and 1.6% at 4,096
on 14 December 2026; the prepared graph passes at 0.73–0.85%.
`planning:prepared_graph_execution --kernel episodes --entry run_prepared_graph`
uses the same observations, experts, buffer sizes and result checks as
`planning:graph_execution`. It compiles the checked tape once at setup.
It excludes planning and installation.
`planning:polymorphic_graph_execution --kernel episodes --entry run_prepared_graph`
uses the same control with a two-variable join contract. It instantiates
the contract and checks the packed witness once during setup.
`planning:sequence_execution --kernel episodes --entry run_sequence_map`
uses the same native port test expert and profiles a prepared two-expert
body mapped over 256 elements. It times validation, unpacking, dispatch,
accounting, packing and the packed byte comparison. It excludes source
creation, planning and registration, and reuses native counters.
`planning:computed_sequence_execution --kernel episodes --entry run_computed_map`
adds a source expert to that control and times both stages in the same
crossing. Set `NCA_BENCH_SEQUENCE_SOURCE` to a shared library built
from [`tests/native/sequence_source.elisa`](tests/native/sequence_source.elisa)
alongside `NCA_BENCH_PORT_EXPERT` for the body. Planning and installation
are setup for this control.
`planning:polymorphic_sequence_execution --kernel episodes --entry run_computed_map`
uses the same control with polymorphic source and body contracts.
`planning:nested_sequence_execution --kernel episodes --entry run_nested_map`
checks 256 leaves across ragged branches, including empty branches.
Each leaf invokes two native experts. The timed call scans and
validates the shape, executes the leaves, rebuilds the frame and
compares the complete output. Witness preparation and construction
of the fixed input are setup.
`planning:nested_computed_sequence_execution --kernel episodes --entry run_computed_map`
times a polymorphic source that produces two branches with 93 and 163
leaves, followed by native validation, execution and repacking. It
checks both accounting and the complete result in one crossing.
`planning:computed_inner_sequence_execution --kernel episodes --entry run_inner_computed_map`
executes four sources producing 256 leaves in total, with two
applications per leaf. The control compares exact bytes and accounting
across one crossing. Planning, preparation and input construction are
setup.
`planning:graph_map_execution --kernel episodes --entry run_graph_maps`
runs 256 observations through a graph in which a computed polymorphic
map of four items feeds a summary that joins a second input: seven
applications per observation. The control checks accounting and the
exact output bytes; planning, preparation and input construction are
setup.
`choosing:routed --kernel episodes --entry run_routed` chooses among 32 keyed
experts for 256 observations of 16 bytes, about 2.5 askings each, paying
every accepted answer. `choosing:routers` puts the same experts in three
groups behind three routers, about 4.7 askings each. They need
`NCA_BENCH_DESCRIBER`, `NCA_BENCH_EXPERT`, `NCA_BENCH_HESITANT` and
`NCA_BENCH_ROUTER` built from the test libraries of those names. The control
checks accounting, choices, output lengths and bytes, and the learned
state against a separate snapshot after the reference batch. Those checks
run outside the timed batches. Restoring the initial state is timed.
`retained_replay:native --kernel episodes --entry replay` replays 64
proposals a crossing, each changing four of sixteen native routes with 64
retained cases each, half of them judged natively, with the current
versions' answers known. It needs `NCA_BENCH_EXPERT`, `NCA_BENCH_HESITANT`
and `NCA_BENCH_JUDGE`, the last built from `tests/native/judge.elisa`, and
checks every verdict and tally row.
`sampled_gate:native --kernel episodes --entry sample` decides 1,024
proposals a crossing as a trial, each changing two of sixteen native
routes, alternately to the versions their baselines record and to the
others. It needs the same libraries and checks every decision's index, case
count and verdict.
`choosing:exploring` lets every group of `choosing:routers` explore, and
restores the chooser's state before each batch so that batches compare
alike.
`learning.testing:certifying --kernel episodes --entry loss_test` and
`learning.testing:evaluating --kernel episodes --entry score` certify and
score one frozen native expert on packed labelled cases
([Native::loss_test, Native::score](src/nca/native/retention/testing.elisa.inc),
`nca.retention.testing.Examiner`). A loss test is the native form of
`certification.loss_test` (§20.22): it reads fresh cases in doubling batches
and stops where that reference does, which
`tests/native/test_native_testing.py` checks on drawn pools, cutoffs, batch
limits and retained prefixes. It decides a count rule; the cutoff's
statistical meaning stays with `validation_plan`, and Lean's
`lossTest_admits` and `lossTest_reads` are about the model, not this code.
On 13 December 2026, five 256-batch samples each:

| Control | Cases a call | Outside Elisa | A call |
|---|---|---|---|
| `sustained_evaluating` | 16,384 | 0.41–0.46% | 0.17 ms |
| `sustained_certifying` | 16,384 | 0.46–0.49% | 0.17 ms |
| `evaluating` | 4,096 | 1.34–1.55% | 0.044 ms |
| `certifying` | 4,096 | 1.51–1.61% | 0.044 ms |

A call costs about 0.7 µs outside Elisa whatever its size, so it meets the
allowance from about 70 µs of native work: 6,500 cases of the test expert
and judge, which answer in about 10 ns together, or fewer of any slower
expert. `CertifiedAcquirer(native=...)` tests a candidate this way when its
host supplies an `Examiner` for it and the contract's `FreshCases`: a packed
stream whose place the training draws and the tests both advance, so no case
is read twice. Validation cases stay packed unless a rejection leaves a
later training stage that can use them. Only its bounded training prefix
is decoded. `tests/native/test_native_acquisition.py` checks that it
admits, refuses and spends labels as the Python path does. Fitting,
screening and the durable history still run as Python orchestration, once a
decision.

Agent plans a fixed-size test (`validation_plan`). Its `stats.certified_cutoff`
asks Learn's `BinomialBound::lower_cutoff` for a verified error count.
Each bisection step
uses Elisa Learn's `BinomialBound::cdf_above` from
`estimation/confidence/binomial.elisa`, also exposed through
`stats.binomial_cdf_upper`. Learn owns the outward rounding and scaling
of the probability calculation. Agent owns the risk allocation and the
decision to certify. Agent chooses the audit count, stage count and
separation between observations. Learn's `ProbabilityBound` supplies the
downward-rounded quotient for each allocation, uncapped upward addition
for ledger charges, the negative log bound and pair-product reductions.
Only the unordered pair upper bound caps the result at one. The separated
pair sum uses ordinary binary64 arithmetic. Learn also computes Clopper–Pearson endpoints and
the Poisson-binomial mass and upper tail for unequal probabilities.
The Agent statistics API supplies separate conservative probability
and complement bounds to `PoissonBinomial::tail_above`, preserving the
precision of the original inputs during conversion.

For small tolerances, Learn skips the leading bisection midpoints above
Learn’s outward-rounded Markov threshold. At each skipped count the true
CDF is already at least the largest requested level, so every decision
would reject that midpoint. The remaining search follows the same intervals
as the full bisection without assuming monotonicity of numerical errors.
The scalar and batched searches compute midpoints from the interval width
to avoid adding two large counts.
`tests/native/test_stats.py`
checks the bound against exact rational sums and the cutoff against the
Python bisection; the bound's soundness rests on IEEE rounding of single
operations, not on a Lean proof.

`learning.testing:acquiring` measures four training cases, a Python fit,
the plan and a native test of 16,384 fresh cases. `DecisionPlans` refills
16 decisions per `stats.decision_cutoffs` call. The downward-rounded
`audit_share` quotients produce nonincreasing levels. Agent reserves the zero-level
suffix for exact arithmetic (−2) and passes the positive prefix to
Learn's `BinomialBound::lower_cutoffs`. For any shared bisection interval, the levels above its midpoint CDF bound form a prefix.
The prefix takes the upper half and the rest take the lower half, exactly
as separate scalar searches would. This shares evaluations without assuming
that numerical CDF bounds increase with the count. The zero-error check
and the exact-arithmetic fallback for small shares still apply individually.
`tests/native/test_stats.py` compares table entries with scalar decisions.

Measure both entries with `--kernel episodes --entry loss_test --with
stats:decision_cutoffs:1/16`. At 32 decisions this accounts for 32 tests
and two refills. The Python fitter, sampler and candidate loop still
exceed the CPU budget. The native learner control below measures a
different interface.

`retention.native_acquisition.NativeAcquirer` takes a whole decision with
a native learner (the learner ABI of `consolidate_fitted`) in one Elisa call
(`acquire_fitted`, `src/nca/native/retention/acquiring.elisa.inc`): it plans
the cutoff as `decision_cutoff` does before drawing anything, draws the
training cases from the stream, has the learner fit them, and tests the
fitted version on the fresh cases after them with the loss test's own loop.
The learner borrows the training bytes. At the start of a stream it also
borrows both offset tables. Later windows rebase only their own offsets
to the start of each borrowed byte span.
It is `CertifiedAcquirer` with one stage, a fixed-size test and the learner
as fitter, and `tests/native/test_native_acquisition.py` checks over random
streams, error rates and sizes that both admit the same decisions, draw the
same labels and fit the same parameters; it also checks that a plan that
certifies nothing draws no label and that `NativeReplay.fitted` installs an
acquired version as a route's. The bounds the plan needs are shared with the
stats kernel (`src/nca/native/learning/bounds.elisa.inc`).
`learning.testing:acquiring_fitted` decides as `acquiring` does with a test
learner: 0.38–0.46% outside Elisa at 0.27–0.29 ms a decision, against
0.76–0.86% for `acquiring` measured beside it (five samples of 256,
13 December 2026). Screening, durable history, stages and ranked candidates
are still the Python acquirer's alone.

Run `python benchmarks/episode_cpu.py --workloads "acquisition, native"`
with `NCA_BENCH_LEARNER`, `NCA_BENCH_JUDGE` and `NCA_BENCH_SOURCE` pointing
to shared libraries built from `tests/native/{learner,judge,source}.elisa`.
Each decision uses four training cases and 16,384 validation cases. The
packed control replays a fixed fixture. The native source advances across
decisions. Both check parameters, errors, calls, labels and stream position.

A stream may be made natively instead of packed in Python: `CaseSource`
names a source library exporting `nca_cases_v1`
(`src/nca/native/retention/sourcing.elisa.inc`), which writes cases
`first ..< first + count` of the stream its settings name, each depending
only on the settings and its index. The sizing loop requests cases through
the `CaseSupply` effect. Its static `LibrarySource` handler owns the ABI
call and borrows the output buffers for each attempt.
A source that names the room it needs is
called once more with it and is unavailable if it asks again
(`sourceCalls_length`, `sourceFill_made`, `sourceFill_honest`, which model the
loop in `filled`). `acquire_sourced` makes the training
cases and every case the plan's test may draw, then decides as
`acquire_fitted` does on them, so no case passes through Python, and
`NativeAcquirer.decide_many` takes consecutive decisions on one stream.
Elisa plans the decreasing confidence shares together. Static handlers
either borrow a packed stream validated once per call or generate fresh
cases from the current cursor. Each decision advances by its actual draws,
including those spent on failed fits. Python records completed decisions
even on error and retries only the unfinished suffix when the parameter
buffer grows. When a later fit requires wider rows, Python allocates a
fresh zero-filled buffer. Elisa checks both row layouts before copying
the completed parameter rows, leaving padding and the unfinished suffix
untouched. The batch exposes individual results on demand.

`NativeAcquirer.first_decisions` takes the first decision of many streams of
one source in one call, each at decision 0's share of the confidence.
`acquire_source_rows` borrows the individual settings buffers. The native
`acquire_sourced_many` entry accepts packed settings and validates all
offsets before visiting any stream. Static `StreamSettings` handlers
supply both layouts to the same decision loop. The native batch computes this common level and cutoff
once before visiting the streams. Cases, fitting, validation and evidence
remain independent per stream. `tests/native/test_native_acquisition.py` checks that a
sourced decision equals one on the same cases packed in Python and that a
batched decision equals each stream's own. With the structural expert
library's program learner and its planted-rule test source, 3,000 first
decisions in one call spend 0.44–0.51% outside Elisa (0.4–0.5 µs a stream,
about 92 µs native a decision); packing the same cases in Python had
cost 57%.

Libraries stay open between calls; while each call reopened them, most of
the native time was opening and closing libraries (140–280 µs a library).
The test experts answer in about 18 ns an application, so the fixed cost of
a crossing decides the share: the generated binding converts a record and
borrows an array in some 20 ns each (0.22 µs for `fit_trust`'s two records
and six arrays), and the Python wrapper of each operation adds the rest.
These controls check their results apart. A chooser's snapshot keeps the
layout of its arrays and lends them out. Restore checks that layout and
the cached configuration identity, then copies nine slices. The chooser
reuses its routing record while a run's terms stay the same. Five 256-batch samples
each on 13 December 2026, CPU outside Elisa, time a batch and the check's
CPU a batch; every control met the growth allowance:

| Control | Outside Elisa | A batch | Check |
| --- | --- | --- | --- |
| `sampled_gate:native` | 0.11–0.12% | 1.31 ms | 6.5 µs |
| `choosing:exploring` | 0.34–0.37% | 0.56 ms | 1 µs |
| `retained_replay:native` | 0.38–0.46% | 0.25 ms | 1 µs |
| `choosing:routers` | 0.52–0.56% | 0.50 ms | 1 µs |
| `choosing:routed` | 0.58–0.63% | 0.31 ms | 1 µs |
| `planning:graph_map_execution` | 0.92–1.01% | 0.087 ms | <0.5 µs |
| `planning:computed_inner_sequence_execution` | 3.56–4.02% | 0.018 ms | <0.5 µs |
| `planning:nested_computed_sequence_execution` | 3.67–3.93% | 0.018 ms | <0.5 µs |
| `planning:computed_sequence_execution` | 3.88–3.96% | 0.019 ms | <0.5 µs |
| `planning:polymorphic_sequence_execution` | 4.10–4.16% | 0.017 ms | <0.5 µs |
| `planning:nested_sequence_execution` | 5.09–5.42% | 0.014 ms | <0.5 µs |
| `planning:sequence_execution` | 5.26–5.97% | 0.014 ms | <0.5 µs |
| `planning:polymorphic_graph_execution` | 5.75–6.04% | 0.015 ms | <0.5 µs |
| `planning:prepared_graph_execution` | 5.99–6.16% | 0.015 ms | <0.5 µs |
| `planning:graph_execution` | 12.11–12.37% | 0.018 ms | <0.5 µs |
| `planning:witness_execution` | 22.08–22.47% | 0.010 ms | <0.5 µs |

The first five meet the allowance. Each planning control hands Elisa 10 to
90 µs of work per crossing against 0.5 to 2 µs of Python and binding, and the
binding and the gate's clock alone cost about 0.35 µs a crossing, so a
crossing needs some 35 µs of native work before any Python runs.
`execution.streams` (in `benchmarks/execution/streams.py`) runs each planning
control with sixteen times the work per crossing, 4,096 observations, items
or leaves, as a sustained caller of the same operation would batch them.
Run all witness, graph and sequence controls with
`python benchmarks/episode_cpu.py --cpu-budget 10 --workloads execution.streams:`.
Set `NCA_BENCH_EXPERT`, `NCA_BENCH_PORT_EXPERT` and `NCA_BENCH_SEQUENCE_SOURCE`
to the libraries built from `expert.elisa`, `ports.elisa` and
`sequence_source.elisa` under `tests/native/`, respectively.
For a single control, use the same entries and libraries, for example
`execution.streams:sequence_execution --kernel episodes --entry run_sequence_map`.

The separate `learning.witness:composed` control exercises search with
`--kernel episodes --entry search_witnesses`. Rebuild the ports fixture with
its unary inverse and set `NCA_BENCH_PORT_EXPERT` as above. One crossing
searches 512 packed two-example targets. Half require a two-step route
through an intermediate type. The other half contradict the route on the
second example. The timed call includes route allocation and trimming.
The gate checks every route and target boundary outside the timed batches.

The execution stream measurements below used five 256-batch samples each on 13 December 2026.

| Sustained control | Outside Elisa | A batch |
| --- | --- | --- |
| `graph_map_execution` | 0.08% | 1.41 ms |
| `computed_inner_sequence_execution` | 0.27–0.30% | 0.24 ms |
| `nested_computed_sequence_execution` | 0.32–0.34% | 0.24 ms |
| `polymorphic_sequence_execution` | 0.32–0.35% | 0.23 ms |
| `computed_sequence_execution` | 0.34–0.36% | 0.23 ms |
| `nested_sequence_execution` | 0.43–0.45% | 0.17 ms |
| `sequence_execution` | 0.46–0.49% | 0.15 ms |
| `prepared_graph_execution` | 0.47–0.51% | 0.20 ms |
| `polymorphic_graph_execution` | 0.49–0.52% | 0.20 ms |
| `graph_execution` | 0.99–1.08% | 0.20 ms |
| `witness_execution` | 2.09–2.29% | 0.090 ms |

Every prepared graph and sequence form meets the allowance. `GraphSession.run`
plans its tape on each call. The first episode kernel now takes its experts
packed, as the chooser's are: library paths laid end to end and four columns
an expert, with types as handles instead of names
([PackedExperts](src/nca/native/experts.elisa.inc)). `run` and `run_witness`
leave a batch's counters in a reused array, and `PlannedSession.prepare`
returns a `PreparedChain` that snapshots one witness and its terms.
Remeasured after that, with the binding's shared-memory check in place:

| Control | Outside Elisa | A batch |
|---|---|---|
| `prepared_witness_execution` | 0.92–1.04% | 0.089 ms |
| `witness_execution` | 1.48–1.58% | 0.090 ms |

The prepared chain sits at the allowance, not clearly under it: its batch
is 89 µs of native work, and what remains outside is about 0.9 µs of binding,
clock and one call. The chain's experts answer in about 10 ns, so this is
the least work a chain of this length can hand over.

On 14 December 2026 the same batch took 61 µs of native work, so the fixed cost weighs
more: `witness_execution` 2.2–2.3%, `prepared_witness_execution` 1.4% through
`run_witness` and 1.2–1.4% through `run_prepared_witness`, which takes the chain's fixed
terms as one packed program and no record, sequence or stream state. Neither meets the
allowance.

`PreparedChain.run_batches` (`run_prepared_witness_batches`) runs consecutive independent
batches in one call, each with its own budget and counters, as successive `run` calls
would. Pass a disjoint `array("q")` as `counters=` to reuse three slots per
batch. `Native::advance_batches` validates global payload and batch boundaries
before any expert execution. The static `ObservationSource` handlers borrow
either individual messages or slices at the original absolute offsets.
No batch needs a rebased offset array. Feedback and expert failures remain
batch-local and can follow completed batches.

Earlier measurements with 256-observation batches (`execution.streams:batched_witness_execution`, 16 a
crossing) gave 1.3–1.5%, 0.68–0.81% at 32 a crossing and 0.37–0.48% at 64. What is
outside stays near 1 µs a crossing whatever it carries, 0.26 µs of it the gate's two
thread-clock reads (128 ns each on macOS), so a crossing meets the allowance once it hands
Elisa about 0.1 ms of work.

Each generated wrapper refuses a call in which memory one argument writes
is also another argument's, whether they are the same object or two views
of one buffer, and whether they are arguments or fields of record arguments.
Elisa's own callers are held to this by call-argument exclusivity; the
wrappers extend it to Python callers. The per-call identity checks the
prepared forms made in Python are removed in its favour;
`test_batches_sharing_memory_with_outputs_or_scratch_are_refused` covers it.

`learning.trust:fitting --kernel episodes --entry fit_trust` refits trust
(§76.17) over 1,024 kept names from six sources over four answers, from where
the last fit left the weights, as an asker does after every few names: one
Newton step, 0.090 ms a batch. The fitted weights stay in the array Elisa
writes, and `Trust.weights` is made from it when first read after a fit. Five
256-batch samples used 0.63–0.68% CPU outside Elisa.
`learning.trust:fitting_cold` fits from the starting weight every time and
used 0.18–0.20% at 0.60 ms a batch. Both met the growth allowance. The asker
still packs each name in Python as it keeps it.

Agent groups observations by opaque labels, sets per-group and total
budgets, and gives the resulting partition its identity. Learn's
`Prototypes::fit` selects and refines the centers within each group.
`Prototypes::closest` compares scaled Euclidean distances in native code
and chooses the first center on ties. The separate `nearest` binding
retains the conservative interval certificate. A negative certificate
does not imply an exact tie. Agreement with the Python distance and
mean reference is tested numerically.

At the Python boundary, Stage1's `std:python_rows.elisa` copies a list or
tuple of fixed-width float tuples into a private FP64 buffer. Invalid
rows abort the fit before Learn sees the buffer. This path requires
rebuilding the prototype extension with a compiler that exports
`PythonRows::copy`. Elisa callers pass views directly to Learn.

`learning.acquisition:prototype_fit` measures one group of 1,024 rows of
eight values, four centers and up to three refinement steps.
`learning.acquisition:centroid_fit` measures the single mean. Both charge
`pack_matrix` to the host. Their `prototype_packed` and `centroid_packed`
counterparts use FP64 buffers directly. These controls measure group
fitting only. They exclude upstream measurement calls and label grouping.

`learning.acquisition:scalar_fit` and `learning.acquisition:scalar_packed`
fit the same 4,096 scalar pairs through `episodes.scalar_regression`.
Both solve again and construct a fresh adapter on every fit. For immutable
unary contracts and built-in float costs, Agent caches up to 128 canonical
contract prefixes and 128 immutable manifests. Manifest keys include the
contract and exact FP64 bytes of the slope, offset and cost to distinguish
signed zeros. Other cases use the general canonical encoder.
`learning.acquisition:scalar_changing` cycles through 256 packed target
columns with different offsets to measure the cost of new identities.
The binding retains one idle workspace for a single row count. Each fit
takes exclusive use, including during nested calls. A successful native
solve can retain validated built-in float tuples and their FP64 input
columns by identity. Strong references prevent identity reuse. The least
recently used column supplies space on eviction. The total feature budget
is 65,536 rows across at most 128 columns. With target and scratch buffers
this uses at most 1.5 MiB of numeric columns, plus tuple objects, their
floats and bookkeeping. Larger fits still run without retention.
Changing row count drops the saved columns. Lists are copied on every
fit into one reusable slot within the same budget. If full, the workspace
evicts only its least recently used tuple to obtain this slot. The next
tuple miss can reclaim it. Targets are read on every fit. Caller-owned
packed inputs are borrowed for the call and never retained. They do not
evict same-sized tuple columns, even when the targets require copying.

The CPU gate charges both copy entries to the host. After warmup,
`scalar_fit`, `scalar_feedback` (alternating target tuples) and
`scalar_replaced` (alternating both tuples) require one `pack_feedback`
and zero `pack_scalar_examples` calls per fit. `scalar_rotating` cycles
32 distinct batches, twice the 16 columns that fit at this size, and
requires a full pair copy on every call. `scalar_mixed` uses packed
inputs and copies the tuple targets every time. `scalar_interleaved`
alternates tuple and packed inputs with changing targets and requires
only the target copy on every warmed call. Each workload solves
again on 4,096 pairs. Learn owns
the centered statistics, constant-input rule and numeric checks. Agent
owns the interface contract, declared cost and persisted identity.
With native kernels disabled, `fit_affine` uses a Python reference for
verification. This path cannot satisfy the native CPU gate.

`learning.acquisition:vector_fit --kernel episodes --entry fit_affine`
acquires a vector interface (§36.19) from 256 examples of eight inputs and
four outputs, as `fit_vector_affine` is called with tuples.
`pack_affine_examples` checks exact tuple rows and finite, exact floats
and packs both columns in one call. Custom sequences and tuple subclasses
use the Python observation rules. The CPU control charges the entire packing
call to the host because it reads Python objects. `PythonRows::matrix`
checks the row count independently of the column count, including for
empty vectors. Centered regression pairs a matrix with one scalar column.
Tuple and packed fits must each pass the CPU gate independently.
Snapshot capture uses a static handler to distinguish exact tuples from
observations requiring normalization. It borrows the type through
`Py_TYPE` when available and otherwise releases the owned result of
`PyObject_Type`. It copies and checks each observation before requesting
another, preserving callback order and snapshot semantics. Reuse requires
a slot-free source with a known empty effect declaration. The host checks
the contract and effects before each measurement and after the last
one, even with unrestricted host grants. A change aborts the fit.
`learning.acquisition:polynomial_snapshots` charges both `pack_feedback`
and `capture_regression_examples` to the host. It includes every Python
measurement, unlike the separate packed-observation control.

For a deterministic unary measurement with an equivalent prepared graph,
`PolynomialRegressionFitting.fit_graph_rows` accepts a list or tuple of
argument tuples and a list or tuple of finite float targets. Each argument
tuple contains one fixed-width tuple of built-in floats. The caller declares
the input width and the graph consumes little-endian FP64 rows. Input and
output widths are independent. Agent checks the retained measurement's
contract and empty effects before packing, before execution and after fitting.
Every expert registered in the graph session must have declared empty effects,
including unused entries. These declarations do not prove determinism or
equivalence. The caller must establish both. The fitted models retain the
measurement for inference.

The `polynomial_graph_rows` control charges `pack_unary_examples` in full
to the host and requires one fused graph and fitting call. The matched
`polynomial_graph_callbacks` control runs the Python measurement on each
row. Both are gated alongside the prepacked `polynomial_graph` control.

`learning.acquisition:centered_projection --kernel episodes --entry
centered_regression` fits from 4,096 tuples of eight inputs with scalar
feedback. `learning.acquisition:packed_projection` independently checks
the same fit from packed observations.
`learning.acquisition:packed_fit` fits the same examples
packed through an `AffineFitting` reused from fit to fit, as a loop proposing
candidates does: 0.12 ms a batch, 0.51–0.60%. An adapter's manifest, whose
name digests its weights, is made when first read, so a candidate that is
never installed is never digested. `learning.acquisition:applying --entry
apply_affine` maps 4,096 packed vectors a crossing with a fitted interface:
0.071 ms a batch, 0.39–0.44%. Neither the fit nor the map uses NumPy.
`planning:nested_batch --kernel planning --entry coverage_batch --batches 16`
checks the same 256 queries grouped by 16, including result comparison.
For a sustained check use `--samples 3 --batches 1024 --max-growth-bytes 8388608`.
The packed batch met both the CPU and memory limits. It excludes packing
and witness construction. The optional growth limit checks the increase
in process peak RSS from the first warm batch through the timed samples,
before tracing Python allocations. Earlier peaks can mask small leaks.
`planning:competing --kernel planning --entry ordered_solve --entry extract` alternates
depths on a prepared graph and inspects each winning Python tree.
As one request a crossing it exceeds the allowance (78% on 20 December
2026). Its sustained form, `planning:competing_batch`, retains compact
minimum-cost decisions for lengths 1 through 32 at each depth. Two
`ordered_solve` calls refresh the decisions per batch. Independent checks
decode all 64 winners before and after each sample. The separate
`planning:competing_catalog` control tests prefix and depth search.
Measure changing input scopes separately with
`planning:binding_installation --kernel planning --entry install_joined`.
Repeated installations of the same immutable contracts reuse the
declaration checks for grounding. Input types and goals still determine
whether the request needs separate scopes. Exact type strings reuse their
canonical-form checks. Price completeness is checked once per immutable
manifest set and pricing mode. Installations share the read-only declaration
words and reuse encoded input types when their constructors belong to the
declaration catalog. Constructors introduced by one request
keep that request's numbering. Current prices and each newly grounded graph
remain independent.
Elisa grows the flat join's typed workspace within the term and record
budget, then publishes only the initialized graph columns. The Python
binding transfers them in one packed result. Ordinary solves borrow typed
views of a single writable buffer. When a request requires input-position
expansion, only the columns that grow are copied into resizable arrays.
The control includes native growth and graph construction and excludes
solving. One installation a crossing spends about half its CPU outside
Elisa (51% on 20 December 2026). Its sustained form,
`planning:batched_installation --kernel planning --entry scoped_shallow`,
grounds the same eight scopes 64 at a time, each with the budgets of its
own installation, times packing the scopes and keeps the plans packed for
a native consumer: 2.7%. Its check decodes every plan and compares it with
a planner installed for that scope. The companion control
`planning:decoded_installation` includes conversion to a Python list in
each timed batch. Within one traversal, identical encoded witnesses share
an immutable plan tree. Each request keeps its own status.
`planning:distinct_installation` shifts the seven input pairs for each
request and checks that all 64 decoded witnesses differ. This control
includes Python result construction even when no tree can be shared.
Pricing, minimum depth and earliest prefix share one traversal of input
masks. It verifies that optional vertices are distinct installed givens,
preserves fixed givens and replaces every optional bit on each row. Static
`ScopeQuery` handlers select the search once per batch. Pricing checks the
row length before reading its mask and uses `PricesOnly` for the inner search.
Only the earliest-prefix search needs a second arrival buffer.

`GroundPlanner.scoped_prices(..., packed=True)` accepts byte-aligned rows
of bits in installation order. Input zero uses the low bit of the first
byte, input eight the low bit of the second. Unused high bits must be zero.
The default remains one byte per input. Static `ScopeEncoding` handlers
write directly into the reusable givens array. Neither encoding needs a
second matrix of expanded masks. A rejected batch has no valid results.

Use `planning:changing_inputs` and `planning:all_subsets` with
`--kernel planning --entry scoped` to measure pricing on prepared masks.
These include result allocation and comparison. They exclude installation
and mask creation. Eight rows a crossing spend 25–27% outside Elisa and
256 rows 5.3–5.7%; `planning:bound_subsets` binds the 256 rows once and
spends 0.6–0.7% (20 December 2026).

For fixed-size frames, `refresh = planner.bind_scoped_prices(masks,
lengths, goal, fuel=3)` binds the graph, goal and buffers once. Update
the masks and lengths in place, then call `refresh()` to borrow a
read-only view. The next attempt invalidates the previous prices even
on failure. Copy the view before refreshing if a snapshot must survive.
Each call still validates the inputs in Elisa. The binding reuses the
output array and supports both byte and packed masks.

Compare `planning:stream_eight` with `planning:bound_eight` and
`planning:stream_subsets` with `planning:bound_subsets` using
`--kernel planning --entry scoped`. They alternate paired and disjoint
input frames at the same fixed sizes, including the input copy, native
call, serialization and comparison of every price. Upstream production
of the incoming bytes is separate. Small calls can still exceed the CPU
allowance even with bound buffers.

For feedback between decisions, [`Planning::price_frames`](src/nca/native/planning.elisa.inc)
runs a bounded stream directly in Elisa. Install a static `ScopeEncoding`
handler (`ByteMask` or `PackedMask`) and a static `ScopeFrames` handler.
The caller provides disjoint masks, lengths and result buffers for one
nonempty frame. Keep the graph and optional input indices fixed. The
planner validates them once and reuses the givens, costs and scratch
arrays throughout the stream.

- `receive` fills all masks and lengths. Returning false ends the stream
  before pricing that frame.
- `publish` borrows the complete frame of prices. It can update the next
  decision's state. Returning false stops after counting the current frame.
- The limit and return value count frames. Errors propagate immediately.
  An invalid row prevents publication of its entire frame. Prior feedback
  remains in effect. Treat the scratch buffers as invalid on error.

[The native control](benchmarks/planning_frames.elisa) generates and
checks 20,000 eight-row frames without CPython. Build it with
`elisac-stage1 -O2 -Wnever-leak=strict -fstrict-fp -emit exe -o /tmp/planning_frames benchmarks/planning_frames.elisa`
and run `/tmp/planning_frames`. A zero exit status means that every
decision matched the reference. This control consumes prices locally.
The Python controls above also measure exporting them to the caller.

For a sustained stream, compare `planning:independent_inputs --kernel planning
--entry scoped` with `planning:packed_inputs --kernel planning --entry
scoped_packed`. Both price every independent subset of 16 installed
inputs in one call, including result allocation, serialization and a
byte-for-byte comparison against the expected prices. Both start with
prepared masks and lengths. The eight-row and paired-subset controls
above measure the smaller batches separately.
Use `planning:constrained` to require all three input positions and
`planning:prices` for the same requests without decision storage.
The depth-bounded solver selects a static `Decisions` handler per query.
`KeepChoices` records an improving rule in its depth and vertex slot.
The table starts at −1, including givens and unreachable vertices.
`PricesOnly` discards the same operation during specialization, so
scoped pricing needs no decision buffer. Both paths use identical
relaxation order and keep the first rule on an exact tie.
For risk-constrained selection run
`python benchmarks/episode_cpu.py planning:pareto --kernel planning --entry pareto`.
For length-dependent bounds, `GroundPlanner.pack_risk_rates(rows)` converts
one mapping per length into an owned row-major array for `risk_prices`
or `RiskPrices.refresh`. Keys are active module references in the installed
library. Missing keys raise `KeyError`. Use `-1` for an unknown bound.
The planner caches the column references and reads fresh values on every
call. Applications with packed bounds can supply their arrays directly.

Run `python benchmarks/episode_cpu.py --cpu-budget 10 --workloads 'changing risk'`
to compare both paths against independent frontier prices. The mapped
control charges all of `pack_risk_rates` to the host, including the Elisa
table traversal, Python mapping lookups and numeric conversion.
Run `python benchmarks/episode_cpu.py --workloads 'route risk' --cpu-budget 10`
to check route charging and composite search separately. The charge control
compares all 4,096 finite, exactly representable doubles against a fixed
Python reference each batch. A bytearray compares the output buffer in
place, keeping the full check in host CPU time without boxing each charge.
The composite control counts both `route_bounds` and `risk_prices` so it
includes production of the rate rows and their consumption in search.
Use `planning:single --kernel planning --entry register_ground --entry minimum`
to include repeated registration and Python tree construction. As one
request a crossing it spends about half its CPU outside Elisa;
`planning:batched` is its sustained form. Ground templates defer repeated-argument
detection until the first position-sensitive query. Elisa checks ordinary
arguments against types supplied by any scope, resetting marks between rules.
Scoped installation shares this check while its supply bitmap is available.
Ground libraries preserve module order directly and recover slot boundaries
from the packed template. Only specialized rules need per-instance bindings.
Elisa validates packed costs and slot charges during
registration. Invalid prices leave depth queries available and disable priced
search. Generic libraries also check declarations before specialization,
since some declarations may have no instances.
Run `python benchmarks/episode_cpu.py --workloads 'inverse fit'` to check
fixed paths, replacement paths and fresh installation separately.
Use `python benchmarks/episode_cpu.py planning:changing_inverse --kernel planning --entry inverse_paths`
to alternate two sets of observations on one installed model. Substitute
`planning:installed_inverse` for fixed evidence or `planning:inverse`
to include fresh callback installation. Each batch checks all weights
after 100 training rounds. The Python binding uses three static handlers
for `ObservedPath`. Each traversal holds a read-only view of the outer
path sequence so a label callback can clear the original list without
invalidating later paths. The next call takes a fresh snapshot.
Elisa borrows exact tuple pairs from this view and snapshots list pairs
before inspecting their contents. For custom path pairs, transition
pairs and feature rows it consumes at most one field beyond the expected
width, even when the iterator disagrees with its declared length.
Installation groups decision states by remaining
depth and records cumulative path lengths in the same pass. Replacement
paths only need measurement. Encoding rechecks every boundary after
model callbacks and fills the caller's choice buffer. The standalone
`Inverse::paths` consumes the two integer views directly.
The path and observation encoders reuse the discovery IDs. Each checks
that a complete action row fits in a signed 64-bit offset before adding
the action column. No second state dictionary is needed.
During inverse installation, Elisa iterates the discovery dictionary in
ID order and fills a preallocated feature matrix. Only reached states
invoke the Python callback. Other rows are zero. Each returned sequence
is frozen before numeric conversion, which can itself run Python code.
Charging the entire conversion to time outside `inverse_paths`, median
shares were 0.09% installed (12 samples of 64 batches), 0.33% changing
and 1.67% fresh (20 samples of 96 batches each). Fresh installation
still exceeds the allowance.

For posterior move forecasts (§92.1), install the transition graph with
`Watching.prepare`. Pass state and remaining-horizon pairs to
`GoalBatch.encode_queries` once for each fixed query set. Give
`GoalBatch.expected_into` a flat double output buffer, those packed pairs
and the goal weights in installation order. Both forecasting and
`posterior_into` accept contiguous memoryview slices, so the posterior can
fill a caller-owned span and forecasting can borrow it directly.
Each query gets one row in first-occurrence action order.
The weights stay fixed across queries. Goals omitted at installation
because their prior was zero must retain zero weight.

`Inverse::expected_moves` groups queries by horizon through a static
handler and uses the same reachable-state schedule and Bellman recurrence
as goal inference. It normalizes the supplied weights and mixes the
per-goal action distributions in scratch storage before publishing the
results. Missing transitions inside a requested horizon fail the batch.
Run `python benchmarks/episode_cpu.py planning:expected_moves --kernel planning --entry expected_moves`
to check 768 installed queries against sequential predictions while
alternating two posteriors. This measures forecasting separately from
model installation, query encoding and posterior inference.
The `planning:infer_and_forecast` control includes posterior inference
and forecasting on adjacent slices of the same buffer, and checks both
against sequential inference.
Use `planning:changing_forecasts` with the same kernel and entry to reverse
query order on alternate batches and include packing. The benchmark
charges the entire `encode_queries` call to the host because iterating
pairs and hashing state labels may invoke Python.

Use `python benchmarks/episode_cpu.py planning:watching --kernel planning --entry infer_goals_into`
to check posterior weights from 768 observations on an installed model.
`GoalBatch.posterior_into` writes the weights into the caller's buffer, and
`encode` gives the moves as the native filter reads them.
Packed pairs can be passed as contiguous signed 64-bit views of existing
storage. `planning:encoded_watching` alternates two slices of one buffer,
`planning:changing_watching` encodes labeled moves on every batch, and
`planning:fresh_watching` also includes callback discovery and valuation.
Its native comparison is `planning:reachable_watching`, which discovers
reachable states and computes their values on each alternating stream.
The installed model in `planning:watching` would omit that work.
Three static handlers share the observation traversal. In addition to
grouping and encoding moves, `StoreQueries` packs list and tuple batches
of forecast queries with one state lookup per pair. The Python adapter
consumes streaming producers one row at a time before advancing them.
Observation batches and valuation labels enter as read-only Elisa object
views. Each call holds an immutable tuple of references while callbacks
run. A fresh batch shares one tuple across discovery, valuation and
encoding so callbacks can replace or remove entries in the caller's list
without changing which moves the filter receives.
The traversal borrows exact tuple fields, snapshots mutable list rows
before hashing labels, and unpacks other rows through their iterators.
It stops at the first excess field, even when a row has no end.
For Python callback models, `discover_observations` collects roots in
observation order, sorts only occupied horizons in Elisa and discovers
transitions in the same call. Static `TransitionRoots` handlers supply
sparse observation groups and ordered path groups to one traversal.
The sparse handler keeps Python labels alive in private lists while
callbacks run. Each fresh batch makes four extension calls for discovery,
valuation, encoding and filtering. Only the filter receives native CPU
credit in the benchmark. Encoding writes each state-action offset
and horizon into a contiguous request buffer. Each public `encode` result
belongs to its caller. For changing labeled moves, `posterior_into` keeps
one idle buffer for reuse when the observation count matches. A nested
call during label lookup cannot borrow an active buffer. The standalone
filter consumes that buffer without Python. Charge the entire conversion,
including Python object lookups, to time outside `infer_goals_into`.
Installed moves used 0.31% outside CPU in twenty 192-batch samples.
Fresh installation used 30.63% in twenty 96-batch samples.

For signed 64-bit labels, `GoalBatch.posterior_labels_into` accepts a flat
buffer of chronological (state label, action label, horizon) triples.
The standalone `Inverse::infer_labeled_goals` takes the same triples
and two ordered label tables. Table positions identify the states and
actions in the model. Labels must be unique within each table. Static
handlers read packed offsets or resolve integer labels during horizon
grouping. Both feed the same chronological filter. Label indexing is
included in the native call. No packed request buffer is needed.

Run `python benchmarks/episode_cpu.py --workloads 'goal inference'` to
check all seven input paths separately. The tuple and fresh controls
charge conversion and callbacks to the outside budget. To inspect
individual samples for raw integer triples, run
`python benchmarks/episode_cpu.py planning:labeled_watching --kernel planning --entry infer_labeled_goals_into`.
Across thirty interleaved 96-batch samples per input format, median
outside CPU was 0.33% for raw integer triples, 0.28% for encoded offsets
and 6.82% for Python tuples. Each control starts with data in the stated
format. Converting tuples to an integer buffer would be additional work.
Tuple input and fresh installation with Python callbacks remain over budget.

For a fresh finite model, bind a static `Inverse::GoalModel` handler
around `Inverse::infer_model`. The caller supplies unique signed state
and action labels, observation triples and priors. For every state and
action in table order, `outcomes` supplies the row length and `outcome`
returns a destination label and probability by index. A zero-length row
is legal only when planning does not need it. The handler supplies
`value(state, goal)` in state order and then prior order. These operations
can raise `PlanningError` to stop construction. The same native filter
validates the resulting graph and consumes the chronological evidence.

For a Python caller with an Elisa model, `NativeWatching` snapshots
configuration once and rebuilds the model on every evidence batch.
The application imports its own trusted extension. It exports
`reachable(moves, events, priors, sureness, along, weights)` for discovery
or `fresh(states, moves, events, priors, sureness, along, weights)` for
a given state table. Each entry binds the application handler around
`Inverse::infer_model_into`, selecting `GoalStates.Reachable` or
`GoalStates.Finite(states)`. The handler receives goal indices in the
order of the Python mapping. The output is updated only after successful
inference. The wrapper checks for a compiled entry and `PlanningError`.
The application is responsible for the extension's behavior.

```python
from array import array
from nca.planner.wanting import NativeWatching

def infer(model, goals, moves, events):
    watcher = NativeWatching(goals, moves, model, sureness=0.35, along=True)
    weights = array("d", [0.0]) * len(goals)
    watcher.posterior_into(weights, events)
    return weights
```

Reuse the watcher and output for repeated calls. Each input is an
`array("q")` of chronological state, action and positive horizon triples.
Pass `states=` with unique integer labels for a known finite state space.
`posterior(events)` additionally constructs a dictionary for inspection.

[The finite model example](benchmarks/goal_model.elisa) builds the whole
model on every call. Run `python benchmarks/episode_cpu.py planning:finite_watching --kernel goal_model`
to measure it. The model receives integer triples directly. When the reachable states are unknown, use
`Inverse::infer_reachable` with the same handler and omit the state table.
It expands states in decreasing order of remaining horizon, preserving
discovery order within a level. Terminal states need no expansion. Only
successors need valuations, and zero-prior goals are skipped. Handler
errors propagate to the caller. Run
`python benchmarks/episode_cpu.py planning:reachable_watching --kernel goal_model --entry reachable`
to include discovery in each batch starting from signed integer triples.
This measurement excludes Python tuple conversion and Python callbacks.

The standalone planner tests run branching, horizon, adaptive, causal,
delayed feedback, policy versions, rolling prefixes, goal-model and
integrated planning programs at `-O0` and `-O2` on both compilers.
For the causal fixture, both stages use `ELISA_LEARN_SOURCES` as an
include root. The test rejects missing local effect grants.
For Stage0 programs with an embedded collection runtime, set
`ELISA_STAGE0_SOURCE_ROOT` to the compiler directory for the optimized
profiler hooks and `ELISA_RUNTIME_OBJ` for debug runtime helpers.

Use `python benchmarks/episode_cpu.py planning:choice --kernel planning --entry meaningful_choice`
to alternate the initial state over three installed models and check all
six choice measures. `planning:fresh_choice` includes rebuilding the three
models and goal values from Python callbacks on every episode. Its median
outside share was 26.23% in twenty 96-batch samples.

A shared Elisa traversal calls the transition model in state and action
order. Static handlers enforce a closed state set for choice or assign
successor IDs on first encounter for inference. Inference freezes the
current frontier before adding successors, skips gaps after a frontier
closes and never queries depth zero. Each graph crosses back in three
typed buffers. Python callbacks and label lookups still require CPython
during installation. The measurements include the full buffer transfer.

Both installers fill a contiguous state-by-goal table in Elisa. Static
handlers select all pairs for choice and only reached states with positive
goal priors for inference. Callbacks run in state order, then goal order,
and stop on the first exception. The measurements charge the whole
installation, including valuation, to time outside the solver.

Use `python benchmarks/episode_cpu.py causal:queries --kernel causal` to
alternate batches of observational, interventional, and counterfactual
queries. The control packs labeled queries and builds a dictionary per
answer; its check compares them with independent callback-based
enumeration. It used 3.37–3.42% outside Elisa on 20 December 2026.
`causal:encoded_queries --kernel causal --entry infer_into` answers the same
queries packed once by `CausalBatch.encode`, with `evaluate_encoded`
writing the masses into a reused buffer (`infer_into`): 0.06–0.07% outside
Elisa at 0.70 ms a batch of 16 queries.

Use `python benchmarks/episode_cpu.py causal:learning --kernel causal --entry learn_structures`
for successive labeled batches with posterior output. The control
includes packing the rows and constructing the posterior. Its sustained
counterpart `causal:encoded_posterior --kernel causal --entry learn_structures`
receives integer codes and returns the same posterior on every batch.
Both check normalization inside the timed operation. The labeled path used
49.54–51.37% outside Elisa on 20 December 2026 and fails the 10% gate.
`causal:generated_posterior --kernel causal --entry update_learner`
checks the same sequence using a generated, region-owned learner. Use
`causal:encoded_learning --kernel causal --entry observe_structures` when
the input already arrives as integer codes and the caller needs only
assimilation during the run. That control verifies posterior extraction
against the sequential reference during setup.

Use `python benchmarks/episode_cpu.py causal:information --kernel causal --entry structure_telling`
to score batches of candidate interventions on an installed posterior.
The control includes packing each batch and checking every information
gain against the Python reference: 0.88–0.97% outside Elisa on
20 December 2026.

The inspection control `causal:graph_search --kernel causal --entry enumerate_structures`
extracts 13,956 labeled candidates. Its native counterpart
`causal:graph_installation --kernel causal --entry generate_learner --entry candidate_count`
enumerates the same candidates and installs their sufficient statistics
and prior buffers. Both check the candidate count on every call.

Use `python benchmarks/episode_cpu.py forecasting:episodes --kernel forecasting`
to score alternating labeled action/outcome episodes and verify their
aggregate surprises. `forecasting:encoded_episodes` exercises the same
episodes when records already arrive as integer pairs. For labeled input,
`pack_episode` reads the iterator once into unpublished integer pairs.
A failed conversion discards the buffer before scoring. The benchmark
charges the entire conversion call to the host, including label hashing
and pair unpacking. Use `--profile-host` to time this call separately.
The 768-row labeled control measured 7.53–7.74% outside Elisa with two
crossings per episode. Already encoded rows measured 0.26–0.29% with one.
Unsized iterators can require more conversion calls as the buffer grows.

Native callers can retain a policy from `BranchSearch::plan` or
`stochastic_plan` and call `BranchSearch::follow(&policy, parent, observed)`.
Start with parent zero. A match supplies the next index, action and
conditional worth. Action −1 denotes a leaf. An unsupported observation
or a parent without a continuation returns null. Lookup binary-searches
the projected edges by increasing parent and decreasing observation,
without allocation or additional search transitions. This assumes an
unchanged planner-produced policy. Indices are local to that policy.
Callers must revalidate dependencies before acting on a retained plan.
The standalone branching test checks the lookup against projected edges.
The full-tree Python controls below still materialize every node.

Python callers can use `policy = model.retain(belief, depth, budget=...)`.
The search charge, first action and value are in `policy.decision`. The
projection owns its storage independently of the search workspace.
`policy.actions_after(observations, ends, selected)` follows a batch of
independent histories from the root. Concatenate indices into
`policy.observations` and supply exclusive cumulative ends. For example,
ends [0, 2] request the root and the decision after two observations.
Each output is an index into `policy.actions`, −1 for a terminal node or
−2 for an unsupported history. Check negative codes before indexing.
Malformed boundaries leave the output unchanged.

The `branching:retained_search` control includes search, transfer and
checking the root value and all supported actions against normalized
search. The separate `branching:retained_pair`, `retained_medium` and
`retained_wide` controls measure reuse with 2, 16 and 128 outcomes.
Each batch follows 8,192 one-observation histories with caller-owned
buffers. Setup and whole-buffer checks are outside the lookup timing.
These batch measurements do not establish individual control deadlines.

Use `python benchmarks/episode_cpu.py branching:decisions --kernel branching`
to evaluate changing labeled beliefs under a fixed finite contingent
model. `branching:encoded_decisions` uses the same beliefs in numeric
form. Both check the root action and worth against the recursive planner.
`branching:policies --kernel branching --entry plan` includes Python
tree materialization and checks the action, value and supported
observations at every returned node. The deterministic full-tree control
measured 1.25–1.30% outside Elisa with Python verification included.

`branching:stochastic_policies --kernel branching --entry stochastic_plan`
checks stochastic policy trees against a separate Python implementation
that explicitly normalizes the observation beliefs. The control includes
Python tree construction and every-node verification. It measured
14.57–16.36% outside Elisa, above the 10% milestone. Both bounded
fixtures compare sibling counts and look up each observation in the
reference tree. Values must agree within 1e-12, including at leaves.
A NaN fails the comparison.

The controls `horizon:decisions --kernel horizon` and
`horizon:encoded_decisions --kernel horizon` replay changing contexts
and periodic deep audits. The labeled binding consumes the iterator once
into an owned episode before updating any visits or losses. Label lookup,
audit conversion, reading the episode size and allocating the output count
against the host budget. The encoded path receives arrays directly and
reuses the output buffer. Both use the same native depth selection loop.
The labeled path still exceeded the milestone at 83.89–85.11% outside
Elisa, compared with 1.49–1.68% encoded.

For recurring schedules, `replay = batch.prepare_episode(events)` snapshots
labels and audits once into native storage. Each `replay()` applies the
snapshot to the same batch's current visits and losses and returns a fresh
depth array. Reprepare after changing the schedule. The separate
`horizon:prepared_decisions` control measures repeated execution including
output allocation. It excludes one-time preparation and cannot certify
fresh labeled inputs.

Run `python benchmarks/episode_cpu.py --cpu-budget 10 --workloads branching: horizon: forecasting:`
to gate all thirteen controls independently. Each labeled control must meet
the budget even if its encoded counterpart passes.

`AdaptivePlanning` uses one episode loop for supplied beliefs and closed-loop
simulation. Static handlers for `Feedback` select a belief row and receive
the chosen action. Only the simulated handler advances the hidden state
and conditions the posterior. Both paths publish visit counts and losses
after the entire episode succeeds. The public `Interaction` permission
covers either handler.

For deterministic sequential predictions, `RollingPrefix::schedule` in
`native/planning_parts/rolling_prefix.elisa.inc` accepts a saved forecast
and the snapshot observed at the next decision. A matching stream,
publication revision, route, dependency identity and sequence permit
dropping the consumed first prediction and retaining a bounded suffix.
Zero stream or revision disables reuse. Passing `null` cancels prior work.
The extension count is capped by both remaining space and the step budget.
Use `RollingPrefix::resume` to borrow the retained predictions directly
from a typed view that starts with the consumed prediction. It returns
an empty view on cancellation, mismatch or a count larger than the supplied
storage, even when a shorter requested slice would fit. It excludes any
spare elements beyond the declared count.

`NCA.Planning.RollingPrefix` proves these bounds, matching as a necessary
condition for reuse, and suffix equivalence for a deterministic transition
when the observed state equals the first prediction. For the payload model,
`resume_sound` bounds nonempty reuse by capacity and limit. `resume_correct`
shows that spare storage cannot affect the retained predictions. The caller must
identify all relevant state, avoid reusing version identities, keep the
payload immutable and provide its true count. The proof does not verify
those obligations, the native code, or a wall-clock deadline.

The native `DelayedFeedback` window in
`native/learning/delayed_feedback.elisa.inc` assigns a stream and sequence
number to each recorded decision. Its fixed storage is allocated at
opening. A single owner can settle tickets in any order and consume them
in decision order. A full window rejects new decisions without evicting
outstanding evidence. An unresolved head can only be skipped by explicitly
expiring that ticket. Expiry returns the decision without an outcome.
A settled outcome of zero remains distinct from expiry.

For a bounded handoff, `DelayedFeedback::deliver` offers settled entries
in order to a static `Delivery` handler. It returns the count accepted,
stopping at the limit, an empty window, a pending head or a refusal.
Use `deliver_report` for the accepted count, remaining live tickets and
reason for stopping. `Drained` includes finishing exactly at the limit.
`Limit` with tickets left says nothing about the next outcome.
`AwaitingOutcome` identifies a pending head and `Refused` a settled head
declined by the receiver. Neither advances that head. The remaining count
includes unsettled decisions. It excludes work queued outside this window.
The handler must leave a refused ticket safe to retry and must neither
mutate the window nor wait on a consumer. The count bounds work only
if each handler call is bounded. The ring advances after each acceptance,
so a later error does not undo earlier deliveries. `take` remains available
for direct consumption and explicit expiry.

Use `read_ready(window, reader, limit)` to let a learner process settled
feedback ahead of retirement. Initialize its `Reader` with the stream ID
and the first sequence it needs. The static delivery handler sees the same
ordered offers as retirement. Acceptance advances only that reader, even
if a later slot is invalid. The remaining count starts at the reader's
next sequence and includes pending outcomes. A drained reader can resume
when new decisions arrive. A foreign stream, a sequence past the tail or
a reader overtaken by retirement raises `UnknownDecision` before any offer.

The serialized owner retains the window and evidence until every required
reader has advanced. Use `deliver_shared(window, expected, readers, stop, limit)`
to enforce this for a nonempty set of required cursors. It scans the supplied
readers once before any callback and caps retirement at the earliest cursor
or the exclusive stop, whichever comes first. An empty set raises
`InvalidRange`. A foreign, stale or future cursor raises `UnknownDecision`
even if another reader already blocks delivery. A stalled reader can fill
the ring, so budget the reader count and handle backpressure explicitly.
The ring does not register readers. The owner must include every required
cursor and serialize access. Plain delivery and explicit expiry do not
enforce this constraint. Lean's `shared_stop` and `shared_retirement`
prove the minimum and prefix bounds for the supplied cursor positions
under the ordering assumptions. They do not verify membership or the
compiled code.

Never reuse the retirement callback to train again on an
already accepted outcome. Keep the cursor with the corresponding learner
state. Lean's `reader_resume` proves disjoint ordered acceptance across two
calls with changing readiness and a growing tail, assuming the cursor
survives and retirement has not overtaken it. It does not cover crashes
or rollback of a learner independently of its cursor.

For a learner resuming after a pause, count only the contiguous outcomes
it can accept, ending at the first gap, refusal or range boundary.
Lean's `reader_debt` shows that each call subtracts its service limit
from this ready count, flooring at zero. `reader_catchup` gives the
remaining backlog after several calls with a fixed limit when newly
available work never exceeds that limit in any call. Under that
assumption a learner catches up once cumulative spare capacity covers
the initial backlog. Count tickets unblocked by a late predecessor as
newly available together. The formula does not bound time to settlement,
storage for pending entries, or wall-clock service time.

Use `read_range(window, reader, stop, limit)` to cap offers to an
independent learner at an exclusive sequence number. For example, use
the first review ticket as the stop for training, then switch handlers
before increasing the stop. A stop behind the reader raises
`InvalidRange` even with zero budget. At the stop, later entries still
count toward the reader's remaining work. The status is `Limit` if any
remain and `Drained` otherwise. This bounds what the handler receives.
Callers with direct access to the window can still read its contents.

Use `deliver_range(window, expected, stop, limit)` when a learner needs
a contiguous interval of decision IDs. The expected ticket must name
the stream and current head. After expiry or an intervening delivery,
a stale cursor raises `UnknownDecision` before any offer. A stop below
the expected sequence raises `InvalidRange`. The stop is exclusive and
can extend beyond the decisions recorded so far. For example, with
training on decisions 64 through 255, start at ticket 64 with stop 256.
Advance the expected sequence only by the accepted count. Delivery
stops at the smaller of the work limit and the distance to 256, even
if the next evaluation outcome is ready. The report still counts the
whole window. `Drained` can precede the end of the interval, and
`Limit` can mean the interval ended with later tickets still queued.

`NCA.Planning.DelayedFeedback` proves that distinct live tickets in a
bounded interval occupy distinct ring slots. For a fixed stream and
interval, settling one pending ticket preserves its decision, prevents a
second settlement and leaves other pending tickets available. Settling
two distinct pending tickets commutes. For a fixed acceptance trace,
`delivered_prefix` proves that delivery consumes the longest accepted
prefix within the limit. Given acceptance only for live entries,
`delivered_preserves` keeps the new head within the window and preserves
each declined or pending ticket. `delivery_accounting` proves conservation
of the live count and distinguishes missing feedback from refusal when
delivery stops short with tickets left. `delivered_range` bounds the
accepted prefix by both the exclusive stop and the work limit.
For a fixed tail, `range_independent` proves that changing readiness or
acceptance outside the requested interval preserves the accepted count
when the two traces agree inside it.
`delivered_resume` shows that splitting a budget across two deliveries
at the updated cursor preserves the accepted prefix for a fixed
acceptance trace. A refusal may be offered again. The proof does not
equate handler side effects or assume that newly arrived evidence
leaves acceptance unchanged. These are model results assuming
nonwrapping counters, serialized writes and immutable references. They
do not verify the native implementation, expiry policy or host scheduling.

For a versioned policy, include `native/learning/policy_feedback.elisa.inc`.
`PolicyFeedback::record` takes the expected stream and decision sequence,
the policy lineage and the reply sequence used at decision time. It
resolves that reply in the supplied history before recording the action.
An unexpected ticket or unavailable publication leaves the window unchanged.
The decision stores the resolved revision and bundle, so settlement works
even after the publication ring has overwritten that reply. The owner
must supply the correct history for the stream and the actual reply ID.
The Lean results `record_preserves` and `publication_attribution` assume a
live publication in an accurate history and space in the decision window.

When feedback needs the actual inputs to a past decision, use
`PolicyFeedback::record_snapshot` with a dedicated caller-owned array of
`Snapshot[T]`, one slot per window entry. Pass the same array for every
decision in the stream. Size and recording errors leave both stores
unchanged. The snapshot retains the original reply sequence even if
several replies used the same policy revision. Use immutable values for
`T`. Copying an identifier or a view does not preserve its referent.

For a single decision, use `PolicyFeedback::take_snapshot` to retrieve
the entry and its evidence together. It checks the array length and
uses `DelayedFeedback::peek` to check settlement or explicit expiry
without advancing the window. Only a matching snapshot permits retirement.
Retry a failed lookup with the original storage. This operation relies
on one serialized owner and does not synchronize concurrent writers.

When independent learners need the same evidence, use
`PolicyFeedback::take_shared_snapshot(window, storage, expected, readers)`.
Supply the exact head ticket and every required reader. As with
`deliver_shared`, an empty set is invalid. A blocked reader or an unsettled
outcome returns `Pending`. A stale ticket cannot consume the next snapshot
on retry, even after its slot is reused. This operation never expires a
decision. Lean's `shared_snapshot` relates successful lookup to advancement
of every supplied cursor, assuming a live, settled head and validated
identities. It does not prove that the caller supplied all readers.

For one paused learner, `PolicyFeedback::defer_snapshot` transfers a
settled head into a separate caller-owned ring. Pass all other required
readers to the shared retirement check. The private interval starts at
the paused reader's next ticket and ends just before the live head.
Keep the same nonempty buffer and serialized owner throughout. Use
this operation for every retirement while the reader is behind. A full
buffer raises `Full` without retiring the ticket. Never advance the live
head around that refusal or reset a cursor independently of its evidence.

`deferred_snapshot` checks the saved identities and returns a copy without
advancing. Advance the learner once after a successful update. Resume
live reads when it reaches the head. Budget the private deliveries and
their referents separately. Lean's `deferred_prefix` and `deferred_full`
model insertion and refusal for immutable deliveries under the interval
invariant. They assume valid retirement checks and do not cover crashes
between the live and private writes.

For bounded delivery, call `snapshot_for` inside the handler and refuse
delivery on lookup failure. It also works immediately after
`take` before any new record. Supply the delivered ticket and decision.
Live and deferred lookups compare the stream, sequence, lineage,
publication, revision, bundle, route, dependency ID, chosen action,
executed action and fallback flag. Direct decision constructors must
supply the publication sequence. Read the saved dependency ID through
`snapshot.action.dependencies`. The check assumes accurate identifiers
and cannot validate the contents of an arbitrary payload. A reused slot
rejects the old ticket. This is an identity check, not a liveness test.
Retirement alone does not erase the slot. A consumer retaining data past
delivery must own a copy. The owner must serialize access to both stores.

For one stream, Lean's `record_snapshot` proves that paired insertion
preserves agreement with a decision and evidence trace for all live
tickets. `recycled_snapshot` excludes reading replacement evidence via
an older ticket. Given a live head eligible for retirement, `retry_snapshot`
shows that a sequence mismatch leaves the cursor unchanged and a retry
with accurate storage consumes just that head.

For a head already eligible for retirement, Lean's `attributed_success`
requires both the sequence and the full attribution to match.
`retry_attributed` covers a conflicting identity at the same sequence.
`attributed_after_record` derives successful retrieval from paired
insertion and prior agreement with a common trace. These results assume
a valid stream and faithful field mapping. The native tests exercise
same-ticket publication mismatches in live and deferred storage,
wrong storage size, unmatched stream, pending and reordered
feedback, zero outcomes and explicit expiry. The proofs assume equal capacities, accurate prior
contents and a successful paired write. They do not prove that a caller
captured the correct inputs or that a referenced object stayed immutable.

The owner chooses a fresh stream identity for each window, serializes
access and holds the immutable decision, policy, route, dependency and
outcome references for their required lifetimes. The window preserves
the selected command and actual execution separately, including fallback.
It supplies bookkeeping only. The host determines the deadline, overload
response and when feedback has become too late to use.

For resident policy changes, the standalone Elisa interface in
`native/learning/policy_versions.elisa.inc` selects a complete immutable
bundle between decisions. `PolicyVersions::initial` fixes the model lineage
and number of manifest slots. Each slot carries its position, lineage and
bundle identity. A single owner calls `publish` with the current selection
and a review bound to its revision, baseline and candidate. A rejected
transition leaves the caller's selection intact. `rollback` requires a
new review of the immediate predecessor. It advances the revision and
preserves the highest published identifier so stale reviews and retired
identifiers cannot be reused when an earlier model becomes active again.

A bundle's identity can change while a component stays in use. For each
slot whose origin matters, call `initial_slot` on the initial selection.
Stage `advance_slot` once per approved change and install the results
together with the selection only if every check succeeds. On publication,
supply either the old origin for unchanged contents or the new bundle's
component for a replacement. On rollback, supply the saved predecessor
origin. For example, if bundle 12 reused slot 1 from bundle 11, restoring
12 after a replacement in 13 requires origin 11 for that slot. The
manifest must still stamp every member with bundle 12. Exact repeats
require no slot update. The host must retain both payloads and verify
representation compatibility. An origin alone cannot guarantee that a
router will choose the component.

`NCA.PolicyVersions.Publications.Advances` models these changes on
valid, consecutive selections. Its preservation and restoration theorems
cover slot identity and bounds. They assume truthful host declarations.
Native tests exercise the transition checks separately from the proof.

For chronological comparisons, `PolicyVersions::review_losses` turns a
`LossTrial` into a review for the original lineage, revision, baseline and
candidate. The three nonempty, half-open decision ranges must occur in
retention, fitting, fresh order. Gaps are allowed. Each evaluation range
has paired nonnegative finite losses. Fresh loss must fall strictly.
The exact increase between the supplied FP64 retained losses must stay
within the finite nonnegative allowance. Under strict IEEE arithmetic,
subtracting the larger of baseline and allowance from the candidate
keeps the comparison exact near the threshold. This guarantee covers
the supplied values only. Loss accumulation can still introduce error.
The host supplies compatibility and attests to the decision IDs, matching
exposure and correct measurements. The range check cannot detect data
leakage inside a model. Other review methods remain available.

A worker can keep a bounded `PolicyVersions::History` of the replies it
has issued. Sequence zero names the initial selection. `remember` records
each subsequent reply. An unchanged revision must repeat the full
selection. A new revision must advance by one and either promote a new
identifier from the last active bundle or restore its immediate predecessor
while preserving the highest issued identifier. The history keeps these
two identifiers once per stream, independent of ring capacity. Rejection
leaves the sequence and stored publications unchanged.
`publication` resolves the original revision and bundle for
a delayed request. Foreign lineages, future sequences and overwritten
entries are rejected. Start a new stream when replacing the history.
Use a separate history per stream and retain each referenced payload.

`NCA.PolicyVersions.Publications` proves that appending an entry preserves
the contents of the represented window. Its continuity model accepts
approved changes and exact repeats. A changed valid selection either
advances the highest identifier or restores the predecessor and clears
the rollback slot. If revisions advance by at most
one per update and never decrease, any retained entry also lies within
a revision window of equal capacity. The model assumes a serialized
owner, truthful identities and nonwrapping counters. The log does not
authorize a change or prove payload validity.

The host owns immutable storage, unique identifiers, manifest contents
and the compatibility, fresh evaluation and retention verdicts. It must
pin the selected bundle for readers and serialize selection changes.
The interface checks metadata without loading weights, evaluating models
or synchronizing threads. It does not change Python router pins or the
persistent runner format.

`Planning/PolicyVersions.lean` models successful changes. Under the
manifest and review assumptions, each transition preserves valid
selection state and covers the selected bundle in order. Across a
history of changes the revision advances once per transition and the
highest published identifier never decreases. A prior approval therefore
cannot match after rollback. The model assumes immutable identities and
truthful review results. `Panels.separate` proves temporal separation given
ordered endpoints. `Change.requires_both_panels` covers promotion and
rollback. Neither theorem proves numerical comparisons or empirical
retention. The link to Elisa is tested at both compiler
stages, without a mechanized proof of the implementation.

`adaptive:visits --kernel adaptive` includes labeled beliefs,
context selection, contingent search and deep audits in each call.
`adaptive:encoded_visits --kernel adaptive` uses context codes and
belief vectors. Both check every selected depth, action and value
against the independently composed Python reference, outside the timed run.
The labeled control used 2.05–2.10% outside Elisa and the encoded one
0.11%. Each must pass independently.

`adaptive:simulations --kernel adaptive --entry simulate` and
`adaptive:encoded_simulations --kernel adaptive --entry simulate`
also validate the realized trajectory and final posterior. Both
exercise a closed-loop model with the same initial belief and hidden
state. The labeled control includes converting the setup values at
each call.

`residency:encoded --kernel residency` checks a packed paging trace at
six byte budgets against explicit eviction simulations.
`residency:bounded --kernel residency` uses the same trace and adds a
256-entry cap across budgets. `ResidencyReplay` uses reversed last-touch
positions to sum the inclusive recency prefix. When the optional
`resident_entries` limit can bind, a second tree counts distinct pages
in that prefix, including pages of size zero. Each move updates both
Fenwick paths only below their first common ancestor. In reverse time,
the first ancestor of the new slot reaching the old slot already covers
both, so its byte and entry totals stay unchanged.
`residency:labeled --kernel residency --entry replay_compact` additionally translates the
Python `Access` objects on each call. The Elisa binding walks the log once
and dispatches to a static handler for signed 32-bit or 64-bit page codes.
It owns lookup results across callbacks and stops at the first unknown
page. Iterator errors propagate before replay starts. The CPU gate charges
the whole binding to the host, including dictionary access and attribute
lookups. The packed trace passes the gate. Per-call labeled conversion
still exceeds the allowance.

For a receipt-checked indexed read and policy comparison in one call, use
`IndexedStore.read_and_replay_into`. Its static Elisa handler runs on the
original request pairs and the staged triples before publishing rows or
payload. The ordinary reader uses an empty handler. All simulated policies
start cold with the reader's entry limit and treat pending pages as ordinary
reads. The receipt still counts actual pending hits. The
`page_journal:fused_points` control checks the same trace and two policies
as `page_journal:replayed_points` with one native crossing.

For a completed point read, pass its original request pairs and the
populated prefix of its result triples to `Residency::replay_reads`.
The Python equivalent is
`replay_reads(points, memoryview(rows)[:3 * result["rows"]], budgets)`.
Elisa checks request order, address agreement, cumulative byte ends
and consistent sizes and visibility for repeated pages. An omitted request
for a page returned elsewhere in the batch invalidates the report. Supply
one snapshot per call. A static address handler resolves collisions against
a table containing one address per distinct returned page. A static token
writer stores 32-bit slots for up to 2³¹ returned rows and 64-bit slots
above that bound. Addresses and payload offsets remain full width. The journal
handler borrows the original pairs instead. Both use the same bucket
lookup and compare the full channel and address.
The metadata cannot establish that two buffers came from the same read.
Only returned pages count. Missing requests have no row, and a returned
pending value is simulated as an ordinary page even if the original
reader bypassed the cache. The `page_journal:replayed_points` control
times both the indexed read and the policy comparison.

When a producer already supplies numeric journal points, use
`Residency::replay_points` or Python's `memory.replay_points`. Supply
unique (channel index, address) pairs and one byte count per pair in
matching order. Each access uses the same channel numbering and a
nonnegative address for a read or its bitwise complement for a write.
Elisa borrows the address pairs for the call and stores bucket heads
and one collision link per page. Each slot is the page's original row.
Lookups compare both full-width fields before packing the indices for
replay. With at most 2³¹ pages, each temporary read index and complemented
write fits in a signed 32-bit word. Larger directories use 64-bit words.
Keeping lookups separate from rank updates reduced CPU time on the journal
control. Journal and packed inputs use static handlers for `Residency::Trace`.
Native callers can supply their own handler to `Residency::replay_trace`.
It requests tokens in ascending index order, once per access, and publishes
miss counts only after the entire trace succeeds.
The `residency:points --kernel residency --entry replay_points` control
reverses the directory order on alternate calls and includes rebuilding
the index, policy setup and report creation. It starts with numeric
buffers and does not measure conversion from Python objects.

For labeled logs, the encoder reads each channel and address once. A
missing page raises `KeyError` with the observed pair before the iterator
advances. Lookup and iterator exceptions propagate unchanged.
For up to 2^31 pages, labeled logs use signed 32-bit codes when the host
has a four-byte integer array type. Larger tables retain 64-bit codes.
`ResidencyReplay.run_encoded` accepts either signed width. Static handlers
widen each token on demand, preserving complemented writes. Sizes, budgets
and miss counters stay 64-bit regardless of the trace width.

For repeated policy comparisons on one fixed log, capture it once with
`trace = ResidencyTrace(sizes, accesses)`. For a numeric journal, use
`ResidencyTrace.from_points(points, sizes, accesses)` with contiguous
signed 64-bit vectors. Elisa resolves the same directory as `replay_points`
once and copies the completed codes into snapshot storage. The native
`Residency::capture_compact` and `Residency::capture_points` entries accept
32-bit and 64-bit output respectively, one word per access. Invalid
journals leave the output untouched. Each call to
`trace.run(budgets, resident_entries=limit)` starts empty. The snapshot
owns the page sizes and corresponding codes, so reordering or editing the
original mapping cannot change the meaning of a code. Capture again when
the log or page sizes change. The `residency:captured` control alternates
entry limits and budget order, charging policy setup and report creation.
`residency:fresh` charges label conversion on every call for the same
policies. Both use `--kernel residency --entry replay_compact` and compare
against explicit eviction. The CPU gate pairs fresh logs with
`residency:points` so the native measurement includes address resolution
and index construction even when no previous capture can be reused.

`residency:lessons --kernel residency --entry lessons` checks
`memory.hindsight_into` against the iterable log on the same trace.
`residency:compact_lessons --kernel residency --entry lessons_compact`
checks the same log with signed 32-bit codes. Both widths use the same
static trace handlers as replay and validate codes and timestamps before
writing to disjoint caller storage. Reserve nine signed 64-bit cells per
touch for the writing step, read count, four newest read times, interval
start, wait and observed flag. Use only the returned row count. The gate
covers packed lesson extraction, excluding labeled input conversion and
policy training.

`residency:groups --kernel residency --entry read_groups` checks the
ordered partner rows from `Groups.replay_into` against online counting.
`ReadGroups::replay` starts empty, groups reads at equal steps and ignores
writes. It keeps the visit history for the trace and ranks one surviving
owner at a time. Reserve one row per page with one cell per partner slot.
Use these rows with `ReadTogether.prefetch_into` or directly with
`ReadGroups::prefetch`. Supply dense channel IDs and an eligibility
byte per page for served, nonresident entries. Each miss gets one row
of distinct same-channel partners in rank order, padded with -1.
`residency:prefetch --kernel residency --entry prefetch` compares the
selection with interactive reads. Both controls use fixed snapshots.
They exclude live residency updates and fetching page contents.

`residency:dependent --kernel residency --entry replay_prefetch` checks
`ReadTogether.replay_into` against an ordered cache on the same requests.
`ReadGroups::replay_prefetch` uses the indexed store's `PageResidency`
cache with page lengths and no payloads. Page codes increase with address
within each channel. On a miss, select distinct same-channel nonresidents
before any admission, admit them oldest first and promote the demand
page last. Each output cell counts fetched pages including demand, or
zero for a hit. Compare demand misses and total fetches separately.
This cold-cache simulation assumes fixed rankings and served pages.
It excludes page I/O, pending writes and changes to retention.

Independent policies can include `native/residency.elisa.inc` and run
`Hindsight::check_trace` before starting a cold cache with `start`.
Call `touch` in trace order with the ordinal and step. On overflow,
`candidates` writes seven history fields per resident in slot order.
Supply one finite score per slot to `trim`, which consumes the scores
and removes the highest first, oldest touch first on ties. Use the same
catalog and entry limit throughout. Histories occupy one record per page.
Resident slots allow one pending admission above the entry limit, capped
by catalog size. This simulation leaves storage and payloads untouched.

`Hindsight::guard` consumes the candidate's miss flags for a validated
trace. It replays recency independently and overwrites each flag with
the choice based on earlier completed steps. Replay those choices on a
third cold cache, retaining its contents across switches. The packed
model assumes durable point reads, fixed sizes, full catalog history
and no prefetch. The interactive `Guarded` also handles pending writes,
grouped trims, spare capacity, history limits and expiry. Both shadows
observe the live prefetches. A rule that mutates state during prediction
can diverge from its isolated run.

`page_journal:encoded --kernel page_journal --entry write_encoded`
advances three durable channels with a fixed retention window in batches of
256 clock steps. `page_journal:labeled --kernel page_journal --entry write_labeled`
also converts Python frames at each call. Both controls must pass independently.
The labeled path interns channel names for the batch and passes their indices
in expiry order followed by write order within each frame. Elisa groups writes
by channel, preserving expiry precedence and page order, and releases the
decoded pages after each frame. Both paths use the same transaction and
include SQLite CPU time inside the native call.

`page_journal:working_steps --kernel page_journal --entry advance_encoded`
advances a live working memory by 256 steps per call across three paged
channels. The gate includes channel and retention setup, transaction
dispatch, clock publication and scratchpad advancement. It assumes packed
inputs, an empty scratchpad and zero resident bytes.

`page_journal:working_points --kernel page_journal --entry read_working_into`
replays the point-read trace through live working memory with three
768-step channels and a 16 KiB budget. Each call includes Python channel
configuration and receipt construction. Inputs and outputs are packed.

`page_journal:shared_long_history --kernel indexed_pages --entry advance_encoded`
advances the public working memory by 32,768 steps per transaction. Each
timed call checks the clock and logical usage. Before and after each sample
a fresh reader verifies the committed clock and all 64 retained addresses
and values in each of three channels. The SQLite comparison uses the
same packed input and retention window.

`page_journal:long_history --kernel page_journal --entry advance_encoded
--batches 3 --samples 3` writes 32,768 steps per transaction while keeping
3 KiB of logical page data. The first measured increase in peak RSS is
relative to the process high-water mark after preparing the packed inputs.
An earlier allocation peak can mask later growth.

`page_journal:encoded_reads --kernel page_journal --entry read_into`
fetches 8,192 packed address ranges across three channels in one
read snapshot. A reference check compares all addresses and payload
bytes with `Store.read` before measuring CPU time. Timed calls reuse
their input and output buffers and check the snapshot clock and counts.

`page_journal:cached_points --kernel page_journal --entry read_cached_into`
replays 24,576 hot and cold point requests at a 16 KiB residency limit.
`page_journal:uncached_points --kernel page_journal --entry read_cached_into`
uses the same trace with residency disabled. Both verify the rows, payloads
and exact SQLite lookup counts before measurement.

The gate checks the crossing count and fails if **any** sample spends more than
1% outside the call. This conservative residual includes Python, binding
conversions and instrumentation. Use a dedicated process with synchronous
CPU-only experts. Native callbacks to Python, GPU work, unrelated worker
threads and child processes invalidate the attribution.

The report includes throughput, mean batch latency, process peak RSS and a
separate Python allocation peak for one additional batch. RSS includes setup
and the traced batch. Allocation tracing excludes native allocations. Each
result applies only to the named workload and its input preparation.

## Development and optional packages

Install and test the independent core with `uv sync --extra trust`,
`.venv/bin/python -m pytest -q`, and
`NCA_NATIVE=0 .venv/bin/python -m pytest -q`. Build core kernels with
`uv run python -m nca.native`. For the full comparison suite, also run
`uv run python -m nca.native page_journal` with SQLite installed.
Elisa Learn owns reusable numerical kernels. Agent supplies the observations,
chooses which evidence to retain and decides when to admit a fitted model.
For example, Agent defines the source trust objective and stopping policy,
while Learn computes the softmax weights and factors and solves the Newton
system. Agent tracks the maximum as it scores each answer and uses Learn's
scalar weight function to avoid a second scan for that maximum.
For `Trust.chances`, Agent combines source testimony with
its current trust weights. The decoding kernel sends one group per
answer to Learn at unit temperature. Without that kernel the Python API
uses a NumPy reference path, which does not count as native execution.
For sealed forecasts, Agent updates model scores and applies the fixed-share policy.
Learn computes the log normalizer after Agent checks that at least one
explanation remains possible. Native callers scoring many candidates can
reuse one separate scratch view of the same length as the log weights with
`Forecasting::score_with_workspace`. It requires no allocation permission.
Scratch may change on error. Beliefs are replaced only after the complete
episode succeeds. The allocating `score` entry uses the same evaluator.

Learn evaluates, fits and
projects a supplied polynomial basis. Agent controls the degree search, term
budget and candidate retention. Agent selects the replay prefix and Learn
shuffles it. In inverse planning, Agent computes action values and chooses
when to reuse a normalizer. Learn computes the scaled softmax weights and
log normalizers from those values. Agent reads interleaved action scores
and derivatives without repacking. Learn converts supported log scores
to weights in place. Agent maps them back to the original goal order,
keeping unsupported goals at zero.

For decoder calibration, Agent maps labels to decision groups, chooses
candidate temperatures and handles invalid evidence. Learn evaluates
the grouped negative log-likelihood for those candidates. The stable
entry point retries only overflowing means with scaled contributions.
For prediction, Agent defines the decision groups and column order and
interprets the resulting risk. Learn computes grouped probabilities and
log probabilities with reusable row storage. Contiguous detached CPU
FP32 and FP64 batches pass their original storage to Learn through the
decoder. Learn accumulates in FP64 and writes FP32 probabilities directly
for FP32 inputs. Log probabilities retain FP64 precision.
Other detached CPU layouts may require host packing. Autograd
and accelerator tensor paths remain separate from this native CPU gate.
The dependency runs from Agent to Learn.

Set `--learn` or `ELISA_LEARN_SOURCES` to the `src` folder of a Learn checkout
or source distribution. An explicit `--learn` overrides the environment for both
kernels and standalone experts, including experts discovered via `--package`.
The native builder checks the direct source interfaces
in `nca.native.LEARN_INTERFACES` and passes the folder via `-I` to kernels,
native tests and the CPU gate. Compilation checks transitive includes and
signatures. The Learn Python package is unnecessary for these kernels.
A package build compiles and links all selected experts and Python kernels
before replacing any library, extension or generated type stub. Compiler and
linker failures leave the previous installation intact. Replacement is atomic
per file. Stop consumers during a multi-file upgrade and restart them afterwards
because replacements are individually visible and loaded modules retain old code.
Numerical libraries are declared infrastructure
dependencies; task-specific dependencies belong to their own distributions.

Expert checkouts may live anywhere outside this repository. Install an optional
collection into a chosen environment with
`uv pip install --python <environment-python> -e <package-checkout>`.
Before local distributions are published, pass the core and any generic expert
library checkouts explicitly to the same command. Their READMEs describe this
setup using developer-selected variables, not prescribed checkout paths.
The entry-point boundary is sufficient for discovery. `nca.agents` and its
`elisa-agent` command lock the discovered packages as a named agent in the
per-user agent home, check a lock against the environment, and spawn
instances with separate state over one shared object store. `nca.catalog`
installs a package from an index of immutable records: code at an exact
commit, and each blob verified against its recorded size and SHA-256 before
it is admitted. A record may name a lock, a hashed requirements file in the
package; its dependencies are then installed by hash with nothing resolved,
and no version the environment holds is changed
(`tests/objects/test_catalog_lock.py`). The index copy only fast-forwards and
is not yet signed.
Fetching the packages a lock names is future work.
`benchmarks/check_packages.py --packages <directory>` installs the core and every
checkout in that directory into a throwaway environment and runs all their tests.

## Layout

`src/nca/` is the generic core: the ABI, planners, index, kernel, runtime,
loader, ladders and selective refinement, statistics, decoding over ranked
alphabets, priors, prefix-term evaluation and its accounts (`prefix`,
`shares`), measured costs (`cost`), generic model interpreters and training
mechanisms, and core native kernels. Ready-made expert implementations are outside this repository. Nothing
in it names a task, a data set, or a domain type.

Expert implementations live in independent repositories outside this checkout.
Current optional distributions are `nca-arithmetic` (`nca_arithmetic`),
`nca-boolean` (`nca_boolean`), and the reusable `nca-standard-experts`
(`nca_standard_experts`) library. Each owns its source, tests, dependencies,
entry-point contribution and any package-specific native kernels. These are
research examples, not a core catalog. Checkout locations are chosen by each
developer and are never embedded in runtime code or distribution metadata.

The core declares no expert entry points and depends on no expert distribution.
Its source and tests import only core interfaces and declared infrastructure
libraries; `tests/test_layout.py` checks this boundary. Task packages can depend
on public generic expert libraries, but task domains never import each other.
Packages share semantic types by identical constructor contents, without
importing another domain's definitions. The generic learned-model interpreter
and training mechanisms remain core infrastructure, without preinstalled tasks.

The examples below refer to optional packages and require their installation.
They are not part of the core's tests or installation requirements.

## Theorems

Numbered theorems in the theory chapters and their formal statements in `lean/NCA/`.

### Guarantee status and proof debt

The mappings below identify formal statements, not end-to-end verification of
their Python implementations. In particular, the recent execution and memory
lemmas are supporting special cases. None closes the following key obligations.
Tests provide empirical evidence; they do not discharge universal statements.

Capability measurements so far concern the synthetic families recorded in the
diary. Held-out-family generalization, final-answer-only autonomous learning
and sublinear scaling have not yet been established.

| Relied-on guarantee | Status | Evidence and remaining obligation |
|---|---|---|
| Serialized in-memory artifact identity | Model proved; empirically linked | `Artifacts.run_retains`, `admitted_read_stable` and `run_read_identity` model checked decoding and non-overwriting hash-map admission for arbitrary codecs, digests, policies and operation interleavings. Python/Lean differential tests cover 512 operations, including real and colliding digests. Immutable bytes, lock linearization and codec/runtime fidelity are trusted library boundaries; decoded views are independently tested. |
| Artifact persistence, DAG validation and runtime fidelity | Open | Per-file publication now has a complete, non-overwriting transition model (`Artifacts.publicationRun_retains`, `publicationRun_source`), linked by 512 finite traces, concurrent writers, injected failures and subprocess exit. Atomic hard-link semantics are trusted; whole-directory transactions and power-loss durability remain open. The identity model does not prove the dependency/index validation algorithm, JSON implementation correctness or loaded-expert behavior. `Execution/DependencyWalk` proves decreasing visit/emit work and absence of an infinite machine run under acyclic weights, exact per-step task accounting and preservation of dependency order when a fresh ready vertex is appended. `objects.Store.walk` and `flatten` use a shared explicit work stack; 1,024 DAGs with fixed topological order, mixed object kinds and duplicate edges match the recursive reference and decode each reached node once. The full DFS readiness/reachability argument, admission/runtime fidelity and byte-memory bounds are not mechanized. Save/reopen, collision, malformed schema and concurrent duplicate-admission tests provide empirical coverage only. |
| Native arithmetic implements the reference account | Open end-to-end | Differential tests include subnormal allocation and extreme temperatures. Builds require strict FP; compiler lowering, gradual underflow and external mathematical routines remain trusted. Exact-real lemmas and passing numerical tests do not prove arbitrary compiled floating-point execution. |
| Deterministic state threading under replay | Open | Process tests cover supplied deterministic experts. Model transitions, nested execution and replay; expert determinism and immutable payloads remain trusted assumptions. |
| Authority only narrows; every mediated operation is declared and granted | Open | Effect-scope tests cover runtime and compiled callbacks. `effects.invoke_scoped` applies each immediate learning-component invocation's own declaration, including training observations and learned model interpreters. `composed_child_allowance` proves that a composite union gives its child no sibling authority. Scalar/compiled composition tests and finite permission sets link the model to execution. Immediate invocation scopes now also cover evidence evaluation, calibration, retention recording, certification and selective consumers/fusers. Reference risk reports and evidence-demand callbacks use their owners' scopes. Selective per-solve helpers retain their originating expert's declaration without requiring a helper manifest; a supplied helper manifest further narrows that authority. `effectPath_gateway_owner` proves ownership along arbitrary finite callback paths; evaluator/candidate, calibration, reference and delegated-session tests link these paths. Other non-invocation callbacks and returned deferred objects still need audit and complete origin authority. Prove the full nested, batched, deferred and generator execution model. Cooperative gateways are trusted; arbitrary expert code is not isolated. |
| Failed transitions preserve state, memory and ledgers | Open; not currently satisfied | `Execution/Workspace` proves prior bindings survive fresh suffix writes and reverse suffix erasure restores the index; log truncation restores the prefix. `Workspace.post` rejects identifier collisions and makes exact-object reposts idempotent; runtime input admission uses the same gate. Tests exhaust 3,125 post/checkpoint/rollback traces and check input collisions before invocation. Python object identity, immutable payloads, serialized operations and container fidelity remain assumptions. Process cursors retain the committed state, but execution can retain charges and memory writes. Joint transaction semantics are required before claiming failure atomicity. |
| Exact durable recall and bounded capacity | Open | `memoryInsert_recall`, `memoryInsert_preserves` and `memory_capacity` model a functional map and arithmetic admission. Model serialization, hash validation, concurrent transactions and persistent accounting; SQLite durability and hash collision resistance are trusted backend assumptions. |
| Append cursors survive eviction and reopening | Model proved; finite-linked | `cursorAppend_valid`, `cursorErase_valid` and `cursor_after_eviction` model a retained high-water mark, independent of live records. `memory.store.Records` schema 4 updates that mark in the same transaction as admission; removal never decreases it. `tests/memory/test_memory_cursors.py` exhausts 256 four-operation append/evict/reopen/duplicate traces against the model and injects transaction failure. SQLite isolation, crash durability and serialization remain trusted, not proved. Schema-1 migration requires a caller-certified upper bound covering deleted positions; it cannot be reconstructed from surviving records. These cursors support durable enumeration; statistical allocation and refusal replay use the separate history mechanism below. |
| Pinned routes and rejected updates preserve behavior | Open | Routing and publication lemmas cover abstract snapshots. Tests exercise old snapshots and rejected updates. Prove actual graph traversal, version pinning and publication; immutable expert implementations and resettable replay callbacks remain trusted. |
| Every affected route is replayed | Open | Tests cover arguments, maps, slots and reverse-index rebuilding. Model the real dependency traversal and reverse index, including shared nodes; opaque implementations must remain pinned. |
| Zero-loss admission preserves retained successes | Open end-to-end | `retained_zero_losses` proves the finite Boolean-list special case. Link attestation merging, record decoding, actual execution, scoring, both comparisons and atomic publication to that proposition. Scorer correctness is supplied by the caller. |
| Sampled admission remains sound under adaptive updates | Proved except the sampling step; empirically checked | `zeroLoss_miss`, `decisionLevel_total`, `allocate_fresh` and `sampledGate_sound` prove the sample size, the budget over unboundedly many decisions, that no case informs two decisions and the union over decisions and routes. That fresh i.i.d. cases give miss probability `(1-ℓ)^m` given the history is the stated sampling hypothesis, not proved in Lean; whether real retained pools are i.i.d. samples of a route's operating distribution is trusted. Tests name each theorem; the Python allocator is not differentially linked to `allocate`. |
| Regional corrections preserve behavior outside their region | Open end-to-end | Existing regional tests and mathematical special cases do not verify the implementation and router error jointly for arbitrary contributed experts. |
| Stable bounded plasticity | Proved for the default regulator; empirically linked | `smooth_unit`, `smooth_step`, `hysteresis_gap` and `reopen_after_settle` prove bounds, per-step movement and no flapping; `retention.plasticity` matches `Reliability/PlasticityReplay.lean` exactly over rationals on 64 generated trajectories. Other regulators are checked only for staying in [0, 1]. `retention.signals` derives inputs from runtime ledgers, audits and dependents; `meanSignal_unit`, `dependentStability_unit` and `dependentStability_mono` prove them in range. Signal quality depends on expert calibration, which audits check. |
| Safe consolidation | Proved; empirically checked | `published_only_if_admitted` and `allocate_skips_drawn` prove that a consolidated piece is published only through the gate and that training on drawn cases keeps later gate cases fresh; `retention.consolidation.consolidate` enforces the freshness rule. Distiller quality is the caller's; the gate checks it. |
| Bounded retained evidence and safe eviction | Proved; empirically checked | `evict_keeps_protected` and `withdraw_fresh` prove that ordinary eviction keeps protected records and that withdrawal keeps later draws fresh; `MemoryStore.remove` refuses parents. SQLite deletion durability is a trusted backend assumption. Forced deletions are assumed independent of the estimated loss. |
| Safe migration | Open; not implemented | Shared-representation migration, and its composition with updates, consolidation and eviction, is not established. |
| Bounded connectors through a hub | Proved; empirically checked | `hubConnectors_card`, `hub_routes`, `direct_connectors_lower`, `hubConnectors_mono` and `hub_route_risk` prove 2N connectors, two-step routes, the N(N−1) pairwise lower bound, locality and additive route risk; `tests/planner/test_hub.py` checks planning through a hub. |
| Hub learned by attachment | Proved; empirically checked | `attached_risk` and `attachment_depth_risk` bound a type's hub risk by its fit risk plus its partner's, and by `dε` at depth `d`; `tests/learning/test_hub_learning.py` checks `learning.hub.attach`. The sampling bound for each fit is not formalized. |
| Hub migration by a bridge | Proved; empirically checked | `bridged_keeps`, `bridged_routes`, `bridged_card` and `bridged_route_risk` prove that bridging keeps both versions' routes, joins them in three steps with at most two new connectors and adds the bridge's risk; `tests/learning/test_hub_learning.py` checks a bridged plan. |
| Refined pieces in general slots | Proved; empirically checked | `slot_risk_transfer` bounds a consumer's risk on refined inputs by `c` times its measured rate under a density-ratio certificate, and `slot_risk_unbounded` shows no rate transfers without one; `route_risk(shift=…)` charges `min(1, c · rate)` and returns `None` without a certificate, checked by `tests/evidence/test_slot_risk.py`. Obtaining certificates from data is not addressed. |
| Containment and complete effect attribution | Open | Permission checks are cooperative. There is no OS-isolation guarantee or complete transactional audit of arbitrary expert effects. |
| Stored artifacts survive core reorganization | Model proved; empirically linked | `resolveLoader_relocate`, `resolveLoader_perm`, `resolveLoader_unrelated` and `resolveLoader_conflict` prove that resolution of stored identifiers is order-free, unaffected by other identifiers' registrations, refuses conflicts and follows injective code moves. `objects.loaders.location` matches `Execution/LoaderReplay.lean` on 256 generated registries; legacy import-path entries are registered aliases. Entry-point metadata parsing and each factory's fidelity to its identifier are trusted. |
| Unreachable goals become typed acquisition sub-goals | Proved; empirically checked | `gap_iff` characterizes single-connector repairs of unary routes exactly and `horn_gap_iff` single-expert repairs with any number of inputs; `planner.gaps` confirms every candidate by planning with a stand-in, and `Kernel(acquire=…)` serves an unservable request through an acquired connector, checked by `tests/planner/test_gaps.py` against the planner over every type pair. `repair_complete` and `repair_sound` characterize repairs with `k` allowed connectors; `planner.gaps.fewest_missing` is checked minimal against brute force. The 0-1 search itself is not formalized, experts with several inputs are approximated in the search and confirmed by the planner, and media (invented intermediate types) are proved not to change reachability (`founded_keeps`, `founded_medium`); whether growing one is worth its requests is measured, not proved. |
| Acquired connectors are certified before use | Proved; empirically checked | `acquisition_sound` with `zeroLoss_miss` bounds the probability of admitting any connector erring above `ε` by `δ` across all requests; `retention.acquisition.CertifiedAcquirer` implements the test and `tests/retention/test_certified_acquisition.py` checks admissions, refusals and the false-admission rate. The optional fixed-size path uses `lossTest_admits`, `tolerant_test_miss` and conservative binomial cutoffs. Fresh IID loss laws, coupling and numerical CDF bounds are assumed, not established. |
| Impossible deterministic contracts can be screened before fitting | Proved under stated semantic and sampling hypotheses; finite-linked | `contradictory_pairs_errors` proves that disjoint incompatible pairs force distinct errors; `contradiction_screen_risk` gives `binom(n,r) εʳ` under a joint-error bound on the original cases. Fresh conditional IID sampling implies that hypothesis but is not formalized here. `retention.screening.FeasibilityScreen` keeps all unmatched observations, checks disjoint pair certificates and uses exact rational thresholds. `unmatched_append`/`unmatched_remove` preserve unmatched independence; `maximal_pairs_half` bounds any endpoint-covered alternative matching by twice the returned pair count. All 1,024 ordered five-vertex graphs are checked against brute-force maximum matching. Callback purity, key bucketing, traversal fidelity and certificate validation remain executable boundaries; `CertifiedAcquirer` reuses passing prefixes for training and retains fresh final certification. `tests/retention/test_acquisition_screening.py` exhausts small samples and predictors and exactly enumerates a false-discard experiment. Key equivalence and separation soundness for the actual agreement rule are caller assumptions; passing is inconclusive, stochastic/hidden-state predictors are outside the guarantee. Optional persisted reuse is governed by the following row. The family budget uses the same telescoping union bound as `acquisition_sound`, separately from admission confidence. |
| Durable scoped acquisition refusals | Model proved; empirically linked | `durable_refusal_risk` bounds replayed false refusals by the original rejection events over any finite subset of non-reused spending indices. `retention.history.AcquisitionHistory` commits nonce-bearing reservations through `MemoryBackend.append_position` before sampling, and `CertifiedAcquirer` uses their indices for both screening and admission. Only screened impossibility is cached; keys include the full contract, caller-versioned semantic context, tolerance and both confidence budgets. The incremental index is bounded and checks retained references; misses and eviction cause fresh reservations. Tests cover restart reuse, changed scope, interrupted sampling, eviction, bounded-index misses, full storage and duplicate tickets. Conditional sampling, semantic scope identity, trusted history writers, nonce freshness and backend durability are assumptions; all tests in one confidence family must share a non-rewinding backend. Planner callback avoidance and storing learned implementations remain open. |
| Depth-independent risk by redundancy | Proved; empirically checked | `vote_correct` and `vote_risk` bound a majority over disjoint routes by `e_t` of their risks under independent failures; `evidence.redundancy` plans disjoint routes, votes and computes the bound, checked by `tests/evidence/test_redundancy.py` against exact enumeration and simulation. Independence is assumed, not established. |
| Staged training with fresh certification | Proved under the existing sampling hypothesis; finite-linked | `staged_acquisition_sound` specializes the nested confidence union bound to declared training stages and early stopping. `CertifiedAcquirer(stages=…)` splits each request level conservatively with `family_audit_alpha`, fits bounded training prefixes and tests each frozen candidate on new cases. Failed-test cases can train later candidates, never certify them; retained cases are capped by `train`. Default acquisition has one stage. `tests/retention/test_staged_acquisition.py` checks unseen-case memorizer refusal, reuse without double charging, early/later acceptance, contract matching, stage validation and exact-rational budget bounds over all subsets of up to eight stages. Conditional IID sampling, candidate immutability and the existing floating-point sample-size implementation remain trusted boundaries. No learning-rate or universal efficiency claim is made. |
| Supplied acquisition priorities preserve valid candidates | Model proved; finite-linked | `acquisition_order_valid` proves that permutation preserves candidate validity. `planner.gaps.gaps(priority=…)` stably sorts already-confirmed candidates with finite scores, and `repair(priority=…)` uses that order in its single-gap search without pruning; `Kernel(priority=…, arity=…)` exposes it to mediated acquisition requests. Multi-step fewest-missing paths retain their order. `acquisition_swap_difference` and `acquisition_swap` prove the local expected-cost exchange criterion for fixed independent success chances and costs; supplied estimates need not satisfy those assumptions. `tests/planner/test_acquisition_priority.py` checks candidate preservation, tie order, complete refusal traversal, nonfinite-score rejection, preferred repair, kernel-mediated multi-input acquisition and exact rational exchange costs. Python sorting and scorer purity remain trusted. The learned success-frequency scorer lives only in the benchmark; calibrated semantic prediction, context transfer and performance guarantees for adaptive scores remain open. |
| Majority risk without independent failures | Proved under marginal-risk and measurability hypotheses; finite-linked | `vote_omit_forces`, `dependent_vote_risk` and `dependent_majority_bound` prove that omitting r indices leaves at least t−r failures, then bound the remaining count by Markov without independence. `evidence.redundancy.dependent_vote_risk` minimizes the resulting bounds by omitting the largest marginals; exact rational evaluation and upward float conversion prevent numerical understatement. The independent `vote_risk` now uses the same conservative numerical discipline and both reject invalid probabilities. Tests enumerate dependent two-atom joint laws, all omitted-subset bounds for small risk vectors, exact independent products and subnormal underflow. Sorting, probability inputs and runtime failure semantics remain trusted; measured marginals need separate coverage guarantees outside an exactly enumerated distribution. No reliability amplification or risk-targeted acquisition is claimed from dependence alone. |
| Acquire toward a jointly certified vote target | Proved under stated fresh-case hypotheses; empirically linked | `ensemble_miss` applies the default zero-loss bound to the entire vote error, including abstention; `ensemble_search_sound` reuses the staged confidence union bound, without any route-independence hypothesis. `retention.ensembles.EnsembleSearch` asks a supplied route acquirer up to declared counts and returns the first vote passing a fresh test. `retention.certification.loss_test` is shared with `CertifiedAcquirer`; bounded retention, early stopping, insufficient draws and exception-time label accounting are tested. Exhaustive small Boolean histories link its admission to `earlyTest_admits`. Tests distinguish abstention from a unanimous None payload and cover stopping, common-mode refusal, unavailable/wrong-output routes and durable confidence continuation. Conditional IID sampling, truthful agreement, typed route/runtime fidelity, fixed expert/resolver behavior and backend durability remain assumptions; no saved-certificate restoration or learned proposal policy is proved. Refusal is not cached as impossibility. |
| Counterexamples inform later acquisition | Conditional progress proved; transport empirically linked | `EnsembleSearch(feedback=…)` emits one `VoteFailure` after a scored rejection, including the last stage; admission, insufficient data and execution/scoring exceptions emit no counterexample. The handler receives the failed vote, case and drawn count and may inform later proposals or searches. It cannot make old draws fresh; `ensemble_search_sound` still requires new conditional IID certification cases and fixed candidate behavior. `feedback_repair_progress` and `feedback_chain_bound` prove strict error-count progress only when the supplied learner removes the reported error without new errors. Tests check callback order, first-failure selection within a batch, no admission-data leakage, exception accounting, new draw identifiers and exhaustive finite-set progress. The benchmark supplies domain-specific simulator labels outside the core and audits regressions; inference of intermediate supervision, monotonicity of arbitrary fitters and persistent feedback retention remain open. |
| Whole-candidate revision from endpoint feedback | Proved conditionally; empirically linked | `EnsembleSearch.revise` requests a fresh nonempty candidate family within each declared cap and supplies earlier closed-test failures. Repeated caps support same-size revisions. Both growth and revision use one `_search` path and the existing `ensemble_search_sound` confidence allocation; no old implementation is mutated or automatically published. `keyCorrection_outside` and `endpoint_correction_errors` prove pointwise preservation for a supplied injective key and truthful endpoint label, linked to the existing `learning.discovery.Corrected` interpreter by exhaustive finite tests. These hypotheses are not inferred for arbitrary features or noisy targets. Tests cover curriculum order, candidate caps, immutable incumbents and configurable export/kernel planning depth. `install`, `install_scopes` and `Kernel` now expose planning fuel separately from execution budget. Export result-cache identities include planning/execution configuration while artifact bindings remain stable; binding-level purity refutations still disable caching. Generic `cache_identity` overrides are tested against different routes selected at different fuel values. The benchmark uses the existing correction learner through an exported public interface, with no new intermediate supervision; initial pretraining remains supervised. Unrestricted repair-feature discovery, certificate persistence and automatic publication remain open. |
| Remaining foundation guarantees | Open | Adaptive label efficiency, compression, shape-parametric refinement, semantic planning, arbitrary-policy preservation and distributed consistency require their own mechanism-level proofs and scaling curves. Existing numbered lemmas alone do not close these obligations. |


Open obligations require mechanism-level proofs, explicit assumptions and
executable links before their status changes. Separate proofs do not establish
correctness of interactions between mechanisms.

### Theorem declarations

| THEORY.md | Lean name | File |
|---|---|---|
| [1.1](theory/foundations/01-types-and-contracts.md) | `WellTyped.mono` | `Contract` |
| [1.2](theory/foundations/01-types-and-contracts.md) | `WellTyped.subst` | `Terms` |
| [2.1](theory/foundations/02-planning.md) | `plan_sound` | `Planner` |
| [2.1](theory/foundations/02-planning.md) | `planShallow_sound` | `Routing` |
| [2.2](theory/foundations/02-planning.md) | `zero_fuel_nonempty_inputs` | `Planner` |
| [2.2](theory/foundations/02-planning.md) | `traverse_singleton` | `Planner` |
| [2.2](theory/foundations/02-planning.md) | `zero_fuel_map_children` | `Planner` |
| [2.2](theory/foundations/02-planning.md) | `renVar_ne_external`, `renVar_injective` | `PatternSearch` |
| [2.2](theory/foundations/02-planning.md) | `subst_ground` | `PatternSearch` |
| [2.2](theory/foundations/02-planning.md) | `HTypedSlots.has_filling` | `Slots` |
| [2.2](theory/foundations/02-planning.md) | `plan_complete` | `Planner` |
| [2.3](theory/foundations/02-planning.md) | `infer_iff` | `Check` |
| [2.4](theory/foundations/02-planning.md) | `Contract.subst_determined` | `Terms` |
| [2.5](theory/foundations/02-planning.md) | `InstanceOf.subst`, `answer_sound` | `Terms` |
| [2.6](theory/foundations/02-planning.md) | `Term.subst_app_ne` | `Terms` |
| [2.7](theory/foundations/02-planning.md) | `mgu_exists` | `Unification` |
| [2.8](theory/foundations/02-planning.md) | `unifies_eqSubst`, `isMGU_append` | `Unification` |
| [2.9](theory/foundations/02-planning.md) | `Skel.sound`, `Skel.complete`, `Skel.most_general` | `PatternSearch` |
| [2.10](theory/foundations/02-planning.md) | `SeqMGU.isMGU`, `SeqMGU.exists` | `PatternSearch` |
| [2.11](theory/foundations/02-planning.md) | `assignment_bucket_complete`, `assignment_bucket_unique` | `Execution/Relevance` |
| [2.12](theory/foundations/02-planning.md) | `first_consistent_minimal`, `followPath_append`, `filter_sequential`, `conditional_agree`, `append_preserves_admitted`, `observed_pair_congruent`, `map_agree_on_calls`, `positive_children_arity_bound` (ordered candidates and partial path composition; enumeration completeness unproved) | `Planning/RouteSearch` |
| [2.12](theory/foundations/02-planning.md) | `frontier_lower_bound` (positive completion lengths bound a partial route's minimum size) | `Planning/RouteSearch` |
| [2.12](theory/foundations/02-planning.md) | `TypedCompletion.lower`, `TypedCompletions.lower`, `TypedCompletion.relax`, `TypedCompletions.relax` (admissible potentials and lower-cost grammar relaxations for typed completions) | `Planning/Completion` |
| [2.12](theory/foundations/02-planning.md) | `answer_sound` (typed pattern-planning model; deferred grounding implementation unproved) | `Types/Terms` |
| [2.12](theory/foundations/02-planning.md) | `WitnessDerivation`, `witness_derivation_sound` (sound decompositions and checked leaves imply a satisfied root) | `Planning/RouteSearch` |
| [2.12](theory/foundations/02-planning.md) | `fold_agree_on_elements` (fold steps agreeing on all relevant states and elements produce the same output) | `Planning/RouteSearch` |
| [2.12](theory/foundations/02-planning.md) | `ObservedTreeEval`, `observed_tree_fold_sound` (child-closed queried equations determine a tree-fold result) | `Planning/RouteSearch` |
| [2.12](theory/foundations/02-planning.md) | `mdl_extension_sound` (conditional compression, prior route typing and local Kraft bound) | `Planning/RouteSearch` |
| [2.13](theory/foundations/02-planning.md#213-proposal-only-libraries-and-retained-certificates) | `acquisition_sound`, `occam_adaptive_fresh` (existing fresh-case guarantees; trusted history/route identity required, checkpoint transport not formally proved) | `Reliability/SampledGate`, `Reliability/Occam` |
| [2.14](theory/foundations/02-planning.md) | `Derivable.specialize` | `MinCost` |
| [2.19](theory/foundations/02-planning.md#219-scoped-forward-grounding) | `Derivable.forwardScoped`; `SlotDerivable.forwardScoped`, `SlotDerivable.iff_derivable`, `SlotDerivable.rounds`, `RoundDerivable.sound` | `MinCost`, `Scoped.Slots` |
| [3.1](theory/foundations/03-routing-stability.md) | `plan_not_stable` | `Routing` |
| [3.2](theory/foundations/03-routing-stability.md) | `planStable_sound` | `Routing` |
| [3.2](theory/foundations/03-routing-stability.md) | `planStable_complete` | `Routing` |
| [3.2](theory/foundations/03-routing-stability.md) | `planShallow_complete`, `planShallowStable_sound`, `planShallowStable_complete` | `Routing` |
| [3.3](theory/foundations/03-routing-stability.md) | `planStable_append` | `Routing` |
| [3.3](theory/foundations/03-routing-stability.md) | `planShallowStable_append` | `Routing` |
| [4.1](theory/reliability/04-compositional-reliability.md) | `composition_error_le_sum` | `Reliability` |
| [4.2](theory/reliability/04-compositional-reliability.md) | `composition_success_ge_prod` | `Reliability` |
| [5.1](theory/reliability/05-reliability-under-distribution-shift.md) | `composition_error_le_shifted` | `Shift` |
| [5.2](theory/reliability/05-reliability-under-distribution-shift.md) | `offline_rate_insufficient` | `Shift` |
| [5.3](theory/reliability/05-reliability-under-distribution-shift.md) | `shift_ge_gap` | `Shift` |
| [8.1](theory/evidence/08-explicit-route-upgrades.md) | `route_sound` | `Upgrade` |
| [8.2](theory/evidence/08-explicit-route-upgrades.md) | `upgrade_valid` | `Upgrade` |
| [8.3](theory/evidence/08-explicit-route-upgrades.md) | `upgrade_target` | `Upgrade` |
| [8.4](theory/evidence/08-explicit-route-upgrades.md) | `upgrade_local` | `Upgrade` |
| [8.5](theory/evidence/08-explicit-route-upgrades.md) | `upgrade_rollback` | `Upgrade` |
| [8.6](theory/evidence/08-explicit-route-upgrades.md) | `route_append` | `Upgrade` |
| [8.7](theory/evidence/08-explicit-route-upgrades.md) | `PinsValid.append` | `Upgrade` |
| [9.1](theory/evidence/09-module-substitution.md) | `substitution_change_le` | `Substitution` |
| [9.2](theory/evidence/09-module-substitution.md) | `accuracy_transfer` | `Substitution` |
| [9.3](theory/evidence/09-module-substitution.md) | `substitution_accuracy_ge` | `Substitution` |
| [11](theory/studies/11-evaluation-methodology.md) | `paired_zip_length` | `Calibration` |
| [12.1](theory/foundations/12-lazy-loading-and-scalable-discovery.md) | `WellTyped.contracts_subset` | `Loading` |
| [12.2](theory/foundations/12-lazy-loading-and-scalable-discovery.md) | `route_contracts_append` | `Loading` |
| [12.3](theory/foundations/12-lazy-loading-and-scalable-discovery.md) | `plan_derivable` | `Loading` |
| [12.4](theory/foundations/12-lazy-loading-and-scalable-discovery.md) | `Derivable.mono` | `Loading` |
| [12.4](theory/foundations/12-lazy-loading-and-scalable-discovery.md) | `plan_mono` | `Loading` |
| [12.5](theory/foundations/12-lazy-loading-and-scalable-discovery.md) | `plan_prefix_mono` | `Loading` |
| [12.6](theory/foundations/12-lazy-loading-and-scalable-discovery.md) | `planIdx_eq` | `Loading` |
| [12.7](theory/foundations/12-lazy-loading-and-scalable-discovery.md) | `planPruned_eq` | `Pruning` |
| [12.8](theory/foundations/12-lazy-loading-and-scalable-discovery.md) | `derivable_closure` | `Pruning` |
| [12.9](theory/foundations/12-lazy-loading-and-scalable-discovery.md) | `closure_oracle_sound` | `Pruning` |
| [12.10](theory/foundations/12-lazy-loading-and-scalable-discovery.md) | `load_lower_bound` | `Eviction` |
| [12.11](theory/foundations/12-lazy-loading-and-scalable-discovery.md) | `routeAware_load` | `Eviction` |
| [12.11](theory/foundations/12-lazy-loading-and-scalable-discovery.md) | `routeAware_optimal` | `Eviction` |
| [12.12](theory/foundations/12-lazy-loading-and-scalable-discovery.md) | `routeAware_switch` | `Eviction` |
| [12.13](theory/foundations/12-lazy-loading-and-scalable-discovery.md) | `routeAware_repeat` | `Eviction` |
| [12.15](theory/foundations/12-lazy-loading-and-scalable-discovery.md) | `demanded_missing_le` | `Eviction` |
| [12.16](theory/foundations/12-lazy-loading-and-scalable-discovery.md) | `pinned_next_fits` | `Eviction` |
| [12.17](theory/foundations/12-lazy-loading-and-scalable-discovery.md) | `derivable_seq_source` | `Pruning` |
| [12.18](theory/foundations/12-lazy-loading-and-scalable-discovery.md) | `plan_prefix_append` | `Loading` |
| [12.19](theory/foundations/12-lazy-loading-and-scalable-discovery.md) | `HTyped.eclosure`, `ECl.trans` | `Eliminators` |
| [12.20](theory/foundations/12-lazy-loading-and-scalable-discovery.md) | `HTyped.seq_source` | `Eliminators` |
| [12.21](theory/foundations/12-lazy-loading-and-scalable-discovery.md) | `planDepth_eq` | `DepthPruning` |
| [12.22](theory/foundations/12-lazy-loading-and-scalable-discovery.md) | `derivable_within` | `DepthPruning` |
| [13.1](theory/foundations/13-efficiency.md) | `Plan.cost_le_pow` | `Cost` |
| [13.2](theory/foundations/13-efficiency.md) | `Plan.cost_linear` | `Cost` |
| [13.3](theory/foundations/13-efficiency.md) | `route_cost_append` | `Cost` |
| [13.4](theory/foundations/13-efficiency.md) | `planMin_sound` | `MinCost` |
| [13.5](theory/foundations/13-efficiency.md) | `planMin_optimal` | `MinCost` |
| [13.6](theory/foundations/13-efficiency.md) | `front_cover` | `Pareto` |
| [13.7](theory/foundations/13-efficiency.md) | `planPareto_sound` | `Pareto` |
| [13.8](theory/foundations/13-efficiency.md) | `planPareto_cover` | `Pareto` |
| [13.9](theory/foundations/13-efficiency.md) | `planPareto_within` | `Pareto` |
| [13.10](theory/foundations/13-efficiency.md) | `scan_best`, `minLayers_eq` | `MinCost` |
| [13.11](theory/foundations/13-efficiency.md) | `positionCoverage` | `MinCost` |
| [13.12](theory/foundations/13-efficiency.md) | `firstWithin_spec` | `Pareto` |
| [14.1](theory/foundations/14-kernel-mediated-requests-and-refinement.md) | `resolve_sound` | `Request` |
| [14.2](theory/foundations/14-kernel-mediated-requests-and-refinement.md) | `resolve_avoids` | `Request` |
| [14.3](theory/foundations/14-kernel-mediated-requests-and-refinement.md) | `RequestChain.length_le` | `Request` |
| [14.4](theory/foundations/14-kernel-mediated-requests-and-refinement.md) | `cascade_error_eq` | `Cascade` |
| [14.5](theory/foundations/14-kernel-mediated-requests-and-refinement.md) | `cascade_le_fallback` | `Cascade` |
| [14.6](theory/foundations/14-kernel-mediated-requests-and-refinement.md) | `cascade_expected_cost` | `Cascade` |
| [14.7](theory/foundations/14-kernel-mediated-requests-and-refinement.md) | `gated_error_le` | `Cascade` |
| [14.8](theory/foundations/14-kernel-mediated-requests-and-refinement.md) | `gated_error_eq_of_sound` | `Cascade` |
| [14.9](theory/foundations/14-kernel-mediated-requests-and-refinement.md) | `gated_expected_cost` | `Cascade` |
| [14.10](theory/foundations/14-kernel-mediated-requests-and-refinement.md) | `DemandSound.comp` | `Demand` |
| [14.11](theory/foundations/14-kernel-mediated-requests-and-refinement.md) | `DemandSound.pair` | `Demand` |
| [14.12](theory/foundations/14-kernel-mediated-requests-and-refinement.md) | `DemandSound.map` | `Demand` |
| [14.13](theory/foundations/14-kernel-mediated-requests-and-refinement.md) | `DemandSound.exact` | `Demand` |
| [14.14](theory/foundations/14-kernel-mediated-requests-and-refinement.md) | `Safe.run` | `Continuation` |
| [14.15](theory/foundations/14-kernel-mediated-requests-and-refinement.md) | `Safe.bind` | `Continuation` |
| [14.16](theory/foundations/14-kernel-mediated-requests-and-refinement.md) | `Depth.run_le` | `Continuation` |
| [14.17](theory/foundations/14-kernel-mediated-requests-and-refinement.md) | `Depth.bind` | `Continuation` |
| [14.18](theory/foundations/14-kernel-mediated-requests-and-refinement.md) | `positive_scale_preserves_maximum`, `zero_scale_collapses_order` | `Demand` |
| [14.19](theory/foundations/14-kernel-mediated-requests-and-refinement.md) | `Prog.feed_record` | `Exchange` |
| [14.20](theory/foundations/14-kernel-mediated-requests-and-refinement.md) | `Prog.feed_resume` | `Exchange` |
| [14.21](theory/foundations/14-kernel-mediated-requests-and-refinement.md) | `chain_length_le` | `Exchange` |
| [15.1](theory/reliability/15-normalization-against-shift.md) | `ShiftBound.map` | `Normalize` |
| [15.2](theory/reliability/15-normalization-against-shift.md) | `shift_le_of_invariant_on` | `Normalize` |
| [15.3](theory/reliability/15-normalization-against-shift.md) | `shift_zero_of_invariant` | `Normalize` |
| [16.1](theory/reliability/16-knowing-when-to-be-unsure.md) | `selective_risk_le`, `selective_risk_le_available`, `upper_fold_ge` | `Selective` |
| [16.1](theory/reliability/16-knowing-when-to-be-unsure.md) | `positive_alternative_risk` | `Selective` |
| [16.1](theory/reliability/16-knowing-when-to-be-unsure.md) | `positive_observation_floor` | `Selective` |
| [16.1](theory/reliability/16-knowing-when-to-be-unsure.md) | `observation_weight_sum_positive` | `Selective` |
| [16.1](theory/reliability/16-knowing-when-to-be-unsure.md) | `collapsed_pair_cannot_choose_both` | `Selective` |
| [16.1](theory/reliability/16-knowing-when-to-be-unsure.md) | `original_value_distinguishes` | `Selective` |
| [16.1](theory/reliability/16-knowing-when-to-be-unsure.md) | `monotone_normalized_rank`, `batched_monotone_normalized_rank`, `ranked_tie_keeps_first`, `integer_shift_preserves_order`, `rowwise_shift_order`, `exp_shift_ratio`, `ranked_restriction_ext`, `calibration_subset_membership`, `calibration_subset_empty`, `calibration_matrix_restriction_ext`, `grouped_normalization`, `batched_group_mass_ext`, `batched_group_risk_bounds`, `calibrated_difference_rescale`, `grouped_negative_log_likelihood` | `Selective` |
| [16.1](theory/reliability/16-knowing-when-to-be-unsure.md) | `asymmetric_group_risk` | `Selective` |
| [16.1](theory/reliability/16-knowing-when-to-be-unsure.md) | `grouped_selection_risk_difference` | `Selective` |
| [16.1](theory/reliability/16-knowing-when-to-be-unsure.md) | `unsigned_bitpattern_order` | `Selective` |
| [16.1](theory/reliability/16-knowing-when-to-be-unsure.md) | `average_calibrated_difference` | `Selective` |
| [16.1](theory/reliability/16-knowing-when-to-be-unsure.md) | `singleton_target_normalizer` | `Selective` |
| [16.1](theory/reliability/16-knowing-when-to-be-unsure.md) | `target_maximum_unit_weight` | `Selective` |
| [16.1](theory/reliability/16-knowing-when-to-be-unsure.md) | `calibration_relabel_normalization` | `Selective` |
| [16.1](theory/reliability/16-knowing-when-to-be-unsure.md) | `positive_target_group_nonempty` | `Selective` |
| [16.2](theory/reliability/16-knowing-when-to-be-unsure.md) | `threshold_optimal` | `Selective` |
| [16.3](theory/reliability/16-knowing-when-to-be-unsure.md) | `bound_ge_floor` | `Selective` |
| [16.3](theory/reliability/16-knowing-when-to-be-unsure.md) | `length_limit` | `Selective` |
| [16.4](theory/reliability/16-knowing-when-to-be-unsure.md) | `restricted_risk_le`, `zero_total_no_positive_entry`, `risk_scale_invariant` | `Selective` |
| [16.5](theory/reliability/16-knowing-when-to-be-unsure.md) | `queued_value` | `Practice` |
| [16.6](theory/reliability/16-knowing-when-to-be-unsure.md) | `unqueued_errors` | `Practice` |
| [16.7](theory/reliability/16-knowing-when-to-be-unsure.md) | `queued_captures` | `Practice` |
| [16.8](theory/reliability/16-knowing-when-to-be-unsure.md) | `proportional_value` | `Practice` |
| [17.1](theory/reliability/17-calibration-under-distribution-shift.md) | `selective_risk_le_excess` | `Calibration` |
| [17.2](theory/reliability/17-calibration-under-distribution-shift.md) | `shift_ratio_le` | `Calibration` |
| [17.3](theory/reliability/17-calibration-under-distribution-shift.md) | `horvitz_thompson` | `Calibration` |
| [17.4](theory/reliability/17-calibration-under-distribution-shift.md) | `inflated_answered_mono` | `Calibration` |
| [17.8](theory/reliability/17-calibration-under-distribution-shift.md) | `threshold_trace_prefix` | `Calibration` |
| [17.9](theory/reliability/17-calibration-under-distribution-shift.md) | `audit_family_le` | `Calibration` |
| [17.7](theory/reliability/17-calibration-under-distribution-shift.md) | `audit_rejection_of_completion` | `Calibration` |
| [17.6](theory/reliability/17-calibration-under-distribution-shift.md) | `audit_budget_obstruction` | `Calibration` |
| [17.6](theory/reliability/17-calibration-under-distribution-shift.md) | `audit_cdf_upper_refutes`, `audit_cdf_lower_proves` | `Calibration` |
| [17.5](theory/reliability/17-calibration-under-distribution-shift.md) | `fixed_sequence_le` | `Calibration` |
| [18.1](theory/studies/18-a-second-domain-noisy-boolean-formulas.md) | `grouped_risk_le` | `Certificate` |
| [18.1](theory/studies/18-a-second-domain-noisy-boolean-formulas.md) | `risk_as_alternative_mass` | `Selective` |
| [18.1](theory/studies/18-a-second-domain-noisy-boolean-formulas.md) | `osa_symmetric` | `Edit` |
| [18.1](theory/studies/18-a-second-domain-noisy-boolean-formulas.md) | `osa_empty_left`, `osa_empty_right` | `Edit` |
| [18.1](theory/studies/18-a-second-domain-noisy-boolean-formulas.md) | `osa_self` | `Edit` |
| [18.2](theory/studies/18-a-second-domain-noisy-boolean-formulas.md) | `certificate_error_le` | `Certificate` |
| [18.2](theory/studies/18-a-second-domain-noisy-boolean-formulas.md) | `certificate_error_le_support` | `Certificate` |
| [18.3](theory/studies/18-a-second-domain-noisy-boolean-formulas.md) | `cert_sound` | `Certificate` |
| [18.4](theory/studies/18-a-second-domain-noisy-boolean-formulas.md) | `bestCert_valid` | `Certificate` |
| [18.4](theory/studies/18-a-second-domain-noisy-boolean-formulas.md) | `bestCert_le` | `Certificate` |
| [18.5](theory/studies/18-a-second-domain-noisy-boolean-formulas.md) | `bestCert_le_full` | `Certificate` |
| [18.6](theory/studies/18-a-second-domain-noisy-boolean-formulas.md) | `code_prefix` | `Certificate` |
| [18.7](theory/studies/18-a-second-domain-noisy-boolean-formulas.md) | `alternating_cert_leaves` | `Certificate` |
| [19.1](theory/decoding/19-error-detection-by-the-format.md) | `code_sum` | `Detection` |
| [19.2](theory/decoding/19-error-detection-by-the-format.md) | `code_no_single_change` | `Detection` |
| [19.3](theory/decoding/19-error-detection-by-the-format.md) | `detected_error_le` | `Detection` |
| [19.4](theory/decoding/19-error-detection-by-the-format.md) | `joint_le_restricted` | `Detection` |
| [19.5](theory/decoding/19-error-detection-by-the-format.md) | `two_occur_le_half` | `Detection` |
| [19.6](theory/decoding/19-error-detection-by-the-format.md) | `two_occur_le_pairs` | `Detection` |
| [19.6](theory/decoding/19-error-detection-by-the-format.md) | `pair_share_prefix_suffix_upper` | `Detection` |
| [19.6](theory/decoding/19-error-detection-by-the-format.md) | `detection_share_combine_upper` | `Detection` |
| [20.1](theory/foundations/20-higher-order-experts-and-budgeted-requests.md) | `HTyped.mono` | `Slots` |
| [20.2](theory/foundations/20-higher-order-experts-and-budgeted-requests.md) | `embed_wellTyped` | `Slots` |
| [20.3](theory/foundations/20-higher-order-experts-and-budgeted-requests.md) | `HPlan.cost_le_pow` | `Slots` |
| [20.4](theory/foundations/20-higher-order-experts-and-budgeted-requests.md) | `HPlan.cost_mono` | `Slots` |
| [20.5](theory/foundations/20-higher-order-experts-and-budgeted-requests.md) | `serve_sound` | `Continuation` |
| [20.6](theory/foundations/20-higher-order-experts-and-budgeted-requests.md) | `serve_spent` | `Continuation` |
| [20.7](theory/foundations/20-higher-order-experts-and-budgeted-requests.md) | `Prog.runB_le` | `Continuation` |
| [20.23](theory/foundations/20-higher-order-experts-and-budgeted-requests.md) | `fuelWalk_finished`, `fuelWalk_completes` | `Continuation` |
| [20.24](theory/foundations/20-higher-order-experts-and-budgeted-requests.md) | `Episode.episode_bounds`, `Episode.exact_charge` | `Execution/Episode` |
| [20.25](theory/foundations/20-higher-order-experts-and-budgeted-requests.md) | `Episode.Chain.typed`, `Episode.Certificate.optimal`, `Episode.prefix_spending` | `Execution/Episode` |
| [20.26](theory/foundations/20-higher-order-experts-and-budgeted-requests.md) | `Episode.stream_append`, `Episode.stream_spending` | `Execution/Episode` |
| [20.27](theory/foundations/20-higher-order-experts-and-budgeted-requests.md) | `Episode.invocations_within_budget`, `Episode.slot_nesting_depth` | `Execution/Episode` |
| [20.8](theory/foundations/20-higher-order-experts-and-budgeted-requests.md) | `choice_cost_le` | `Slots` |
| [20.9](theory/foundations/20-higher-order-experts-and-budgeted-requests.md) | `PTyped.erase`, `WellTyped.positional` | `Relevance` |
| [20.10](theory/foundations/20-higher-order-experts-and-budgeted-requests.md) | `PPlan.uses_apply`, `PPlan.given_not_relevant`, `PTyped.uses_lt` | `Relevance` |
| [20.11](theory/foundations/20-higher-order-experts-and-budgeted-requests.md) | `gap_iff`, `gap_complete`, `gap_sound` | `Planning/Gaps` |
| [20.12](theory/foundations/20-higher-order-experts-and-budgeted-requests.md) | `repair_complete`, `repair_sound` | `Planning/Gaps` |
| [20.13](theory/foundations/20-higher-order-experts-and-budgeted-requests.md) | `founded_keeps`, `founded_medium` | `Planning/Gaps` |
| [20.14](theory/foundations/20-higher-order-experts-and-budgeted-requests.md) | `acquisition_sound` (with `zeroLoss_miss`), `earlyTest_admits`, `earlyTest_reads` | `Reliability/SampledGate` |
| [20.16](theory/foundations/20-higher-order-experts-and-budgeted-requests.md) | `contradictory_pairs_errors`, `contradiction_screen_risk` | `Reliability/Screening` |
| [20.20](theory/foundations/20-higher-order-experts-and-budgeted-requests.md) | `unmatched_append`, `unmatched_remove`, `maximal_pairs_half` | `Reliability/Screening` |
| [20.21](theory/foundations/20-higher-order-experts-and-budgeted-requests.md) | `batchedTest_admits`, `batchedTest_reads`, `batchedTest_excess` | `Reliability/BatchedTest` |
| [20.22](theory/foundations/20-higher-order-experts-and-budgeted-requests.md) | `lossTest_admits`, `lossTest_reads`, `tolerant_test_miss`, `sourceCalls_length`, `sourceFill_made`, `sourceFill_honest` | `Reliability/TolerantTest` |
| [20.17](theory/foundations/20-higher-order-experts-and-budgeted-requests.md) | `durable_refusal_risk` | `Reliability/Screening` |
| [20.18](theory/foundations/20-higher-order-experts-and-budgeted-requests.md) | `staged_acquisition_sound` | `Reliability/SampledGate` |
| [20.19](theory/foundations/20-higher-order-experts-and-budgeted-requests.md) | `acquisition_order_valid`, `acquisition_swap_difference`, `acquisition_swap` | `Planning/Acquisition` |
| [43.6](theory/foundations/43-episodic-memory.md) | `cursorAppend_valid`, `cursorErase_valid`, `cursor_after_eviction` | `Execution/Memory` |
| [43.7](theory/foundations/43-episodic-memory.md#4313-conservative-numerical-sample-sizing) | `log_upper_ceil_size`, `zeroLoss_log_upper` | `Reliability/SampledGate` |
| [43.8](theory/foundations/43-episodic-memory.md#4314-downward-confidence-allocation) | `rounded_decision_budget`, `rounded_family_budget` | `Reliability/SampledGate` |
| [20.15](theory/foundations/20-higher-order-experts-and-budgeted-requests.md) | `horn_gap_iff`, `horn_gap_complete`, `horn_gap_sound` | `Planning/Horn` |
| [21.1](theory/decoding/21-decoding-by-the-format.md) | `await_code` | `Decoding` |
| [21.2](theory/decoding/21-decoding-by-the-format.md) | `code_accepted` | `Decoding` |
| [21.3](theory/decoding/21-decoding-by-the-format.md) | `accepts_iff_codes` | `Decoding` |
| [21.3](theory/decoding/21-decoding-by-the-format.md) | `await_balance`, `accepted_arity_sum`, `accepted_arity_lt_length` | `Decoding` |
| [21.4](theory/decoding/21-decoding-by-the-format.md) | `dpSum_eq` | `Decoding` |
| [21.5](theory/decoding/21-decoding-by-the-format.md) | `dpMax_ge` | `Decoding` |
| [21.6](theory/decoding/21-decoding-by-the-format.md) | `dpMax_attained`, `tiedChoice_eq_min`, `tiedChoice_comm`, `arity_exceeds_state_bound`, `completion_transition_bound`, `counter_growth_bound`, `foldl_await_zero_nonempty` | `Decoding` |
| [21.7](theory/decoding/21-decoding-by-the-format.md) | `exact_risk_le_union` | `Decoding` |
| [21.7](theory/decoding/21-decoding-by-the-format.md) | `one_sub_prod_le_sum` | `Decoding` |
| [22.1](theory/reliability/22-abstaining-early.md) | `detection_account_mono` | `Detection` |
| [22.3](theory/reliability/22-abstaining-early.md) | `lower_fold_le` | `Selective` |
| [22.4](theory/reliability/22-abstaining-early.md) | `committed_continuation_preferred` | `Stopping` |
| [22.4](theory/reliability/22-abstaining-early.md) | `firstStoppingState_append` | `Stopping` |
| [22.4](theory/reliability/22-abstaining-early.md) | `positive_target_preserves_order` | `Stopping` |
| [23.1](theory/decoding/23-efficient-decoding.md) | `tail_le_esym` | `Banding` |
| [23.2](theory/decoding/23-efficient-decoding.md) | `factorial_mul_esym_le` | `Banding` |
| [23.3](theory/decoding/23-efficient-decoding.md) | `outside_le_tail`, `diff_le_reference_length`, `tail_above_length`, `tail_row_scale`, `row_mass_partition`, `anchored_exp_mass`, `rowFactor_normalizes`, `tail_le_row_factors`, `row_summary_append` | `Banding` |
| [23.3](theory/decoding/23-efficient-decoding.md) | `bandPolynomial_recurrence`, `bandPolynomial_threshold_suffix`, `threshold_search_step`, `threshold_search_shrinks`, `searchGap_i64`, `threshold_search_adjacent` | `BandSearch` |
| [23.4](theory/decoding/23-efficient-decoding.md) | `sum_sub_le_diff`, `sum_sub_le_diff_bounded`, `band_covers_interval`, `ragged_band_storage_covers` | `Banding` |
| [23.4](theory/decoding/23-efficient-decoding.md) | `sum_filter_support`, `max_filter_support`, `support_shift_bounds`, `split_support_intersection`, `trace_predecessor_monotone`, `trace_successor_monotone`, `ordered_arity_exceeds_envelope`, `scoredChoice_comm`, `scoredChoice_assoc` | `Decoding` |
| [23.5](theory/decoding/23-efficient-decoding.md) | `banded_risk_le` | `Banding` |
| [23.6](theory/decoding/23-efficient-decoding.md) | `banded_risk_slack` | `Banding` |
| [23.7](theory/decoding/23-efficient-decoding.md) | `dpSum_append` | `Banding` |
| [23.8](theory/decoding/23-efficient-decoding.md) | `dpMax_append` | `Banding` |
| [23.9](theory/decoding/23-efficient-decoding.md) | `sum_pair_dist` | `Banding` |
| [23.10](theory/decoding/23-efficient-decoding.md) | `stitch_attains` | `Banding` |
| [23.15](theory/decoding/23-efficient-decoding.md) | `cache_lookup_correct`, `cache_evict_sound`, `cache_store_sound` | `Selective` |
| [23.14](theory/decoding/23-efficient-decoding.md) | `sum_row_shift`, `row_shift_order` | `Selective` |
| [23.13](theory/decoding/23-efficient-decoding.md) | `selective_risk_le_approx`, `threshold_stable` | `Selective` |
| [23.12](theory/decoding/23-efficient-decoding.md) | `revision_cache_eq` | `Selective` |
| [23.11](theory/decoding/23-efficient-decoding.md) | `priority_allocation_sum`, `priority_allocation_nonneg`, `priority_allocation_cover` | `Selective` |
| [24.1](theory/decoding/24-when-the-prior-is-wrong.md) | `reweighted_odds` | `Misspecification` |
| [24.2](theory/decoding/24-when-the-prior-is-wrong.md) | `reweighted_risk_le` | `Misspecification` |
| [24.3](theory/decoding/24-when-the-prior-is-wrong.md) | `reweighted_risk_le_mul` | `Misspecification` |
| [24.4](theory/decoding/24-when-the-prior-is-wrong.md) | `dominated_risk_le` | `Misspecification` |
| [24.5](theory/decoding/24-when-the-prior-is-wrong.md) | `adversarial_prior` | `Misspecification` |
| [25.1](theory/reliability/25-which-word-to-climb-and-when-to-stop.md) | `cost_ge_of_ratio` | `Stopping` |
| [25.1](theory/reliability/25-which-word-to-climb-and-when-to-stop.md) | `fractional_ratio_bound_strict` | `Stopping` |
| [25.1](theory/reliability/25-which-word-to-climb-and-when-to-stop.md) | `selective_risk_le_selected` | `Selective` |
| [25.1](theory/reliability/25-which-word-to-climb-and-when-to-stop.md) | `charge_cost_ratio_order` | `Stopping` |
| [25.2](theory/reliability/25-which-word-to-climb-and-when-to-stop.md) | `pairs_ge_count` | `Stopping` |
| [25.3](theory/reliability/25-which-word-to-climb-and-when-to-stop.md) | `lookahead_stop_optimal` | `Stopping` |
| [25.4](theory/reliability/25-which-word-to-climb-and-when-to-stop.md) | `lookahead_continue_better` | `Stopping` |
| [25.4](theory/reliability/25-which-word-to-climb-and-when-to-stop.md) | `split_bin_gain_nonneg` | `Stopping` |
| [25.5](theory/reliability/25-which-word-to-climb-and-when-to-stop.md) | `single_climb_account` | `Stopping` |
| [26.1](theory/reliability/26-composing-cascades.md) | `fallback_cost_eq` | `Composition` |
| [26.2](theory/reliability/26-composing-cascades.md) | `fallback_cost_conditional` | `Composition` |
| [26.3](theory/reliability/26-composing-cascades.md) | `fallback_cost_sub_independent` | `Composition` |
| [26.4](theory/reliability/26-composing-cascades.md) | `fallback_cost_ge_independent` | `Composition` |
| [26.5](theory/reliability/26-composing-cascades.md) | `chain_error_eq` | `Composition` |
| [26.6](theory/reliability/26-composing-cascades.md) | `chain_cost_eq` | `Composition` |
| [26.7](theory/reliability/26-composing-cascades.md) | `split_error_eq` | `Composition` |
| [26.8](theory/reliability/26-composing-cascades.md) | `argmin_within` | `Composition` |
| [26.9](theory/reliability/26-composing-cascades.md) | `some_deviates_le` | `Composition` |
| [27.1](theory/decoding/27-priors-as-experts.md) | `pdpSum_eq` | `Product` |
| [27.2](theory/decoding/27-priors-as-experts.md) | `pdpMax_ge` | `Product` |
| [27.3](theory/decoding/27-priors-as-experts.md) | `pdpMax_attained` | `Product` |
| [27.4](theory/decoding/27-priors-as-experts.md) | `pdpSum_unit` | `Product` |
| [27.5](theory/decoding/27-priors-as-experts.md) | `complete_shape_length` | `Decoding` |
| [27.6](theory/decoding/27-priors-as-experts.md) | `prior_support_sum`, `prior_support_max`, `prior_step_zero_outside`, `prior_prune_zero_readings`, `pdpSum_zero_row`, `pdpMax_zero_row`, `partitionCompose_zero_left` | `Product` |
| [27.7](theory/decoding/27-priors-as-experts.md) | `bounded_shape_length`, `complete_shape_bounded` | `Decoding` |
| [27.8](theory/decoding/27-priors-as-experts.md) | `prior_evidence_identity` | `Product` |
| [27.9](theory/decoding/27-priors-as-experts.md) | `prior_selection_regret`, `prior_selection_half_gap` | `Product` |
| [27.10](theory/decoding/27-priors-as-experts.md) | `clipped_evidence_bounds`, `clipped_error_bound_mono` (concentration not formalized) | `Product` |
| [27.11](theory/decoding/27-priors-as-experts.md) | `selected_audit_failure_le` (conditional finite mixture) | `Product` |
| [27.12](theory/decoding/27-priors-as-experts.md) | `partial_evidence_bounds` (bounded range for optional scores) | `Product` |
| [27.15](theory/decoding/27-priors-as-experts.md) | `prior_empty`, `prior_empty_normalized` | `Product` |
| [27.16](theory/decoding/27-priors-as-experts.md) | `risk_from_other_mass`, `partition_risk_common_factor`, `prior_common_factors`, `equal_positive_mass_increases`, `two_sum_residual_identity`, `compensated_evidence_step` | `Product` |
| [27.17](theory/decoding/27-priors-as-experts.md) | `partitionCompose_assoc`, `partitionCompose_identity`, `partitionCompose_nonneg` | `Product` |
| [27.18](theory/decoding/27-priors-as-experts.md) | `partitionBoundary_total`, `partitionBoundary_nonneg`, `partitionBoundary_assoc`, `partitionBoundary_identity` | `Product` |
| [27.19](theory/decoding/27-priors-as-experts.md) | `partition_prefix_reuse` | `Product` |
| [28.1](theory/foundations/28-packages-as-experts.md) | `Pkg.flattenList_append` | `Package` |
| [28.2](theory/foundations/28-packages-as-experts.md) | `install_stable` | `Package` |
| [28.3](theory/foundations/28-packages-as-experts.md) | `WellTyped.inline` (via `WellTyped.instantiate`, `lookupArg_typed`) | `Package` |
| [28.4](theory/foundations/28-packages-as-experts.md) | `cache_lookup_correct`, `cache_store_sound`, `cache_evict_sound` | `Selective` |
| [28.5](theory/foundations/28-packages-as-experts.md) | `Artifacts.run_retains`, `Artifacts.admitted_read_stable`, `Artifacts.run_read_identity` | `Execution/Artifacts` |
| [29.4](theory/foundations/29-types-as-objects.md) | `hubConnectors_card`, `hub_routes`, `direct_connectors_lower`, `hubConnectors_mono`, `hub_route_risk` | `Types/Hub` |
| [29.5](theory/foundations/29-types-as-objects.md) | `attached_risk`, `attachment_depth_risk` | `Types/Hub` |
| [29.6](theory/foundations/29-types-as-objects.md) | `bridged_keeps`, `bridged_routes`, `bridged_card`, `bridged_route_risk` | `Types/Hub` |
| [29.7](theory/foundations/29-types-as-objects.md) | `slot_risk_transfer`, `slot_risk_unbounded` | `Types/SlotRisk` |
| [28.6](theory/foundations/28-packages-as-experts.md) | `resolveLoader_perm`, `resolveLoader_unrelated`, `resolveLoader_conflict`, `resolveLoader_relocate` | `Execution/Loaders` |
| [28.7](theory/foundations/28-packages-as-experts.md) | `dependency_expand_decreases`, `dependency_step_decreases`, `dependency_no_infinite_run`, `dependency_expand_account`, `dependency_pop_account`, `dependency_append_order` | `Execution/DependencyWalk` |
| [28.8](theory/foundations/28-packages-as-experts.md) | `scope_step_decreases`, `scope_no_infinite_run` | `Execution/DependencyWalk` |
| [28.9](theory/foundations/28-packages-as-experts.md) | `Artifacts.publicationRun_retains`, `Artifacts.publicationRun_source` | `Execution/Artifacts` |
| [29.1](theory/foundations/29-types-as-objects.md) | `WellTypedSub.coerce` | `Refinement` |
| [29.2](theory/foundations/29-types-as-objects.md) | `Plan.eval_erase` | `Refinement` |
| [29.3](theory/foundations/29-types-as-objects.md) | `planShallowStable_append` (for the stability half) | `Routing` |
| [30.1](theory/evidence/30-selection-by-evidence.md) | `audit_family_le` (the union bound; the sign test's validity is assumed) | `Calibration` |
| [30.2](theory/evidence/30-selection-by-evidence.md) | `plan_rename`, `planShallow_rename`, `planShallowStable_rename`, `WellTyped.rename` | `Selection` |
| [31.1](theory/reliability/31-composing-uncertainty.md) | `risk_le_expected_failures` | `Risk` |
| [31.2](theory/reliability/31-composing-uncertainty.md) | `expected_failures_eq`, `risk_le_charges` | `Risk` |
| [31.4](theory/reliability/31-composing-uncertainty.md) | `audit_family_le` with `risk_le_charges` | `Calibration`, `Risk` |
| [31.5](theory/reliability/31-composing-uncertainty.md) | `risk_le_charges` on relevant counts, with `DemandSound.exact` | `Risk`, `Demand` |
| [31.6](theory/reliability/31-composing-uncertainty.md) | `vote_correct`, `vote_fails_subset`, `vote_risk` | `Reliability/Vote` |
| [31.7](theory/reliability/31-composing-uncertainty.md) | `vote_omit_forces`, `dependent_vote_risk`, `dependent_majority_bound` | `Reliability/DependentVote` |
| [31.8](theory/reliability/31-composing-uncertainty.md) | `ensemble_miss`, `ensemble_search_sound` (using `staged_acquisition_sound`) | `Reliability/Ensemble` |
| [31.9](theory/reliability/31-composing-uncertainty.md) | `feedback_repair_progress`, `feedback_chain_bound` (fresh admission uses `ensemble_search_sound`) | `Reliability/RepairFeedback` |
| [31.10](theory/reliability/31-composing-uncertainty.md) | `keyCorrection_outside`, `endpoint_correction_errors` | `Reliability/RepairFeedback` |
| [31.11](theory/reliability/31-composing-uncertainty.md) | `keyCorrection_protected`, `fiber_correction_errors` | `Reliability/RepairFeedback` |
| [31.12](theory/reliability/31-composing-uncertainty.md) | `retained_feedback_account` | `Reliability/RepairFeedback` |
| [31.13](theory/reliability/31-composing-uncertainty.md) | `correction_reloaded_eq` | `Reliability/RepairFeedback` |
| [31.15](theory/reliability/31-composing-uncertainty.md) | `occam_zero_loss`, `occam_family_sound`, `occam_adaptive_sound`, `occam_adaptive_fresh` | `Reliability/Occam` |
| [31.15](theory/reliability/31-composing-uncertainty.md) | `weighted_lengths_kraft`, `productionBits_capacity`, `productionBits_kraft` | `Reliability/Occam` |
| [31.16](theory/reliability/31-composing-uncertainty.md) | `finite_service_threshold` | `Reliability/Protocol` |
| [36.59](theory/evidence/36-interface-acquisition.md) | `featureClosure_iff` | `Planning/FeatureClosure` |
| [36.60](theory/evidence/36-interface-acquisition.md) | `featureTreeClosure_iff` | `Planning/FeatureClosure` |
| [36.61](theory/evidence/36-interface-acquisition.md) | `featureApplication_reloaded_eq` | `Planning/FeatureClosure` |
| [36.62](theory/evidence/36-interface-acquisition.md) | `feature_index_filter` | `Planning/FeatureClosure` |
| [36.63](theory/evidence/36-interface-acquisition.md) | `feature_demand_index_eq`, `feature_demand_prefix_filter` | `Planning/FeatureClosure` |
| [36.64](theory/evidence/36-interface-acquisition.md) | `feature_coarse_filter` | `Planning/FeatureClosure` |
| [36.65](theory/evidence/36-interface-acquisition.md) | `feature_priority_closure` | `Planning/FeatureClosure` |
| [36.67](theory/evidence/36-interface-acquisition.md) | `feature_target_reach` | `Planning/FeatureClosure` |
| [36.68](theory/evidence/36-interface-acquisition.md) | `empiricalModalScore_counts`, `empiricalModalScore_perm`, `empirical_identifier_count` | `Reliability/Acquire` |
| [36.69](theory/evidence/36-interface-acquisition.md) | `unary_continuation_eq` | `Planning/FeatureClosure` |
| [36.70](theory/evidence/36-interface-acquisition.md) | `empiricalModalScore_le_total`, `saturated_prefix` | `Reliability/Acquire` |
| [36.71](theory/evidence/36-interface-acquisition.md) | `structural_pair_correct` | `Reliability/Acquire` |
| [36.72](theory/evidence/36-interface-acquisition.md) | `bounded_candidate_evaluations` | `Reliability/Acquire` |
| [36.73](theory/evidence/36-interface-acquisition.md) | `selected_output_correct` | `Reliability/Acquire` |
| [36.74](theory/evidence/36-interface-acquisition.md) | `witness_prefix_prune` | `Reliability/Acquire` |
| [32.1](theory/evidence/32-trust.md) | `decision_isolated` (via `filter_append_unaccepted`) | `Trust` |
| [32.2](theory/evidence/32-trust.md) | `undetected_le_exp` | `Spot` |
| [33.1](theory/reliability/33-per-input-risk.md) | `risk_le_expected_failures` on the conditional distribution | `Risk` |
| [33.2](theory/reliability/33-per-input-risk.md) | `selective_risk_le` with the ledger total as bound | `Selective` |
| [33.4](theory/reliability/33-per-input-risk.md) | `selective_risk_le` on the final execution | `Selective` |
| [33.5](theory/reliability/33-per-input-risk.md) | `inside_ledger_no_cache`, `inside_replay_charge`, `erased_accounting_underreports` | `Reliability/Selective` |
| [33.6](theory/reliability/33-per-input-risk.md) | `ledger_fold_upper` | `Reliability/Selective` |
| [34.2](theory/foundations/34-compiled-routes.md) | `batch_flatten`, `batch_sound_flatten` | `Batch` |
| [34.3](theory/foundations/34-compiled-routes.md) | `cache_lookup_correct` with Theorem 34.1's induction | `Selective` |
| [34.4](theory/foundations/34-compiled-routes.md) | `selective_risk_le` on each row's final evaluation | `Selective` |
| [35.1](theory/reliability/35-calibration-audits.md) | `count_tail_le`, `audit_tail_le` | `Audit` |
| [36.1](theory/evidence/36-acquisition.md) | `split_test_le` | `Acquire` |
| [37.1](theory/reliability/37-grouped-calibration.md) | `grouped_calibrated` | `Grouped` |
| [38.1](theory/reliability/38-in-situ-audits.md) | `sampled_calibrated` | `Sampling` |
| [39.1](theory/reliability/39-alternatives.md) | `alternatives_le`, `alternatives_lower` | `Alternatives` |
| [40.1](theory/reliability/40-agreement-audits.md) | `disagreement_le` with `audit_tail_le` | `Agreement`, `Audit` |
| [41.1](theory/reliability/41-verification.md) | `verified_le` | `Verification` |
| [42.1](theory/foundations/42-working-state.md#425-stable-message-identities-and-suffix-rollback) | `workspace_extension_retains`, `workspace_suffix_restores`, `workspace_log_restores` | `Execution/Workspace` |
| [42.2](theory/foundations/42-working-state.md#426-component-declarations-inside-learned-compositions) | `composed_child_allowance`, `sibling_cannot_authorize` | `Execution/Effects` |
| [42.3](theory/foundations/42-working-state.md#427-evaluation-authority-follows-callback-ownership) | `effectPath_subset_parent`, `effectPath_subset_owner`, `effectPath_gateway_owner` | `Execution/Effects` |
| [43.1](theory/foundations/43-episodic-memory.md) | `zeroLoss_miss`, `decisionLevel_total`, `allocate_fresh`, `sampledGate_sound` | `Reliability/SampledGate` |
| [43.2](theory/foundations/43-episodic-memory.md) | `smooth_unit`, `smooth_step`, `hysteresis_gap`, `reopen_after_settle` | `Reliability/Plasticity` |
| [43.3](theory/foundations/43-episodic-memory.md) | `meanSignal_unit`, `dependentStability_unit`, `dependentStability_mono` | `Reliability/Plasticity` |
| [43.4](theory/foundations/43-episodic-memory.md) | `published_only_if_admitted`, `allocate_skips_drawn` | `Reliability/SampledGate` |
| [43.5](theory/foundations/43-episodic-memory.md) | `evict_keeps_protected`, `withdraw_fresh` | `Reliability/SampledGate` |
| [44.1–44.4](theory/foundations/44-search-failure.md) | `searchFound_mono`, `inexpressible_never_found`, `exhaustive_failure_bounds_size`, `failure_silent_on_unreached` | `Planning/SearchFailure` |
| [44.5–44.10](theory/foundations/44-search-failure.md) | `budget_factor_buys_size`, `deepening_overhead`, `unused_entry_costs`, `reuse_pays`, `decomposition_adds`, `guidedCost_closed` | `Planning/SearchFailure` |
| [44.11–44.12](theory/foundations/44-search-failure.md) | `share_suffices`, `sharing_only_redistributes` | `Planning/SearchFailure` |
| [44.13–44.17](theory/foundations/44-search-failure.md) | `retained_behaviours_bound`, `library_tax`, `library_change_pays`, `union_keeps_found`, `checks_scale_with_size` | `Planning/SearchFailure` |
| [44.18](theory/foundations/44-search-failure.md) | `strict_maximum_unique` | `Planning/SearchFailure` |
| [45.1–45.3](theory/foundations/45-search-priors.md) | `heavy_hypotheses_bound`, `prior_cost_lower`, `prior_cost_attained` | `Planning/SearchPrior` |
| [45.4–45.7](theory/foundations/45-search-priors.md) | `mismatch_cost`, `mixture_bounds_any_goal`, `mixture_keeps_prior`, `curriculum_adds` | `Planning/SearchPrior` |
| [45.8](theory/foundations/45-search-priors.md) | `ranked_acquisition_sound` | `Reliability/SampledGate` |
| [49.1–49.3](theory/foundations/49-search-allocation.md) | `capped_work_monotone`, `uniform_cap_minimax`, `underfunded_goal_unsolved`, `doubling_rounds`, `doubling_competitive` | `Planning/SearchAllocation` |
| [49.4–49.9](theory/foundations/49-search-allocation.md) | `marginal_value`, `parallel_within_sum`, `predictor_saving`, `shared_enumeration`, `shared_search_dominates`, `labels_log_reach` | `Planning/SearchAllocation` |
| [50.1–50.3, 50.6–50.9](theory/foundations/50-shared-tables.md) | `staged_evaluation`, `identification_lower_bound`, `failure_certificate`, `narrowing_cost`, `prefixes_refine`, `product_is_parts`, `equal_steps_fold_equally` | `Planning/SharedTable` |
| [50.4–50.5](theory/foundations/50-shared-tables.md) | `zeroLoss_miss_exact`, `known_decisions_total` | `Reliability/SampledGate` |
| [51.1–51.4](theory/foundations/51-state-machines.md) | `distinguished_prefixes_need_states`, `distinct_answers_need_states`, `differences_rebuild`, `counter_differences_follow_control`, `answers_to_depth_settle` (51.5), `machines_agreeing_to_depth_agree` (51.6) | `Planning/StateMachines` |
| [52.1–52.15](theory/foundations/52-teaching-by-takeover.md) | `steps_with_change_le_changes`, `takeover_exposes_merged_histories`, `takeover_adds_a_state`, `separated_histories_bound`, `wrong_majority_halves`, `halving_corrections_bounded`, `candidates_with_helpers`, `judged_actions_are_right`, `conflicting_judgements_separate`, `popular_action_share`, `share_corrections_bounded`, `random_candidate_agreement`, `believed_mark_outweighs`, `certificate_does_not_travel` (52.16), `erring_part_is_not_the_choice` (52.17), `amended_parts_keep_the_rule` (52.18), `sequences_beginning_alike` (52.19; 52.20 follows with 51.5 and 50.4) | `Planning/Takeovers` |
| [53.1–53.11](theory/foundations/53-judgements-across-observations.md) | `sufficient_set_consistent`, `consistent_of_subset_judgements`, `consistent_of_subset`, `steps_le_potential`, `weight_le_pow`, `fewer_contradictions_weigh_more`, `fewer_contradictions_can_be_a_greater_share_wrong` (53.9), `odds_rise_and_fall` (53.10), `greater_odds_prevail` (53.11) | `Planning/Relevance` |
| [54.1–54.15](theory/foundations/54-choosing-what-to-look-at.md) | `disagreeing_probe_outside_view` (54.1; 54.2 is `sufficient_set_consistent`, 54.3 counts with `steps_le_potential`), `run_holds_multiple` (54.10 along one axis), `anchored_reading_moved`, `bearing_moved` (54.12) | `Planning/Inquiry` |
| [55.1–55.20](theory/foundations/55-relations.md) | `sameness_open_outside_shown` (55.1), `sameness_renamed`, `order_rescaled` (55.2; a step unchanged by a shift is `bearing_moved`), `same_step_fixes`, `same_step_of_steps_fixes`, `same_step_of_steps_of_steps_fixes` (55.3), `storey_below_does_not_tell` (55.4), `sameness_stands_for_a_value` (55.5), `broken_triple_holds_an_error` (55.6), `places_keep_order_and_lose_steps` (55.7), `turning_and_mirroring_keep_alike_moved` (55.8), `chain_reads_sameness` (55.9), `greater_divide_only_joins` (55.10), `covered_fixes_reach` (55.11), `same_and_order_and_steps_do_not_tell_a_sum` (55.12), `sum_is_step_that_is_value` (55.13), `agreeing_rows_tell` (55.14), `excess_agrees_wherever_nothing_is` (55.15), `wearing_takes_runs_and_leaves_parts` (55.16), `long_links_joining_many_part` (55.17), `rungs_keep_what_reaches_lose` (55.18), `sameness_does_not_tell_how_a_set_is_made` (55.19), `turned_by_one_turn_are_turned_alike` (55.20) | `Planning/Relations` |
| [56.1–56.4](theory/foundations/56-looking-ahead.md) | `Lasts`, `lasts_shorter` (56.1), `lasts_of_fewer_ruled` (56.2) | `Planning/Foresight` |
| [57.1–57.5](theory/foundations/57-wholes.md) | `whole_exchanged` (57.1), `takeover_blames_differing` (57.2), `bad_part_shows_unmet` (57.3), `differing_part_bad_where_one_is_good` (57.4); 54.13 is `both_true_needs_both` in `Planning/Inquiry` | `Planning/Wholes` |
| [58.1–58.4](theory/foundations/58-the-same-under-a-renaming.md) | `counting_joins_does_not_tell` (58.1), `renaming_keeps_descriptions`, `renamed_structures_described_alike` (58.2); 58.3 and 58.4 are tested, not in Lean | `Planning/Correspondence` |
| [59.1–59.3](theory/foundations/59-relations-found.md) | `written_relations_are_composed` (59.1), `name_paid_bounds_chance` (59.2), `moved_relation_reads_moved` (59.3) | `Planning/Relations` |
| [60.1–60.9](theory/foundations/60-completed-from-itself.md) | `right_candidate_keeps_what_the_rule_keeps` (60.1), `wrong_candidate_breaks_what_turns_on_the_last` (60.2), `two_lines_can_leave_it_open` (60.3), `what_turns_on_the_last_is_kept_by_the_right_alone` (60.4), `later_chooser_decides_only_where_earlier_is_level` (60.5), `across_the_rule_lines_need_not_agree` (60.6), `line_completed_by_completing_its_steps` and `steps_of_steps_alike_complete_the_line` (60.7), `line_alike_at_a_stride_is_completed_from_a_stride_back` and `rates_alike_at_a_stride_complete_the_line` (60.8), `lines_read_backwards_agree_where_they_agreed` and `cuts_of_nine_slots_in_threes` (60.9) | `Planning/Relations` |
| [61.1–61.3](theory/foundations/61-how-many-and-how-large.md) | `shared_expert_pays` and `expert_used_once_saves_nothing` (61.1), `larger_search_bounded_below` and `balanced_search_attains` (61.2), `tasks_told_apart_by_routes` (61.3) | `Planning/SearchPrior` |
| [62.1–62.3](theory/foundations/62-answers-composed-along-a-chain.md) | `moves_agreeing_where_visited_agree` (62.1), `answers_serve_as_states` (62.2), `side_of_a_sum_is_not_carried` (62.3) | `Planning/StateMachines` |
| [63.1–63.3](theory/foundations/63-places-of-ports-and-a-rule-read-round-a-place.md) | `three_ports_place_the_rest` (63.1), `paid_alike_where_read_alike` (63.2), `a_rule_by_port_is_open_where_unpaid` (63.3) | `Planning/Relations` |
| [64.1–64.8](theory/foundations/64-working-memory.md) | `held_iff_age` (64.1), `held_mono` (64.2), `held_together` (64.3), `kept_in_time` (64.4), `gone_when_unkept`, `kept_is_available` (64.5), `slotted_iff_few_since`, `slotted_mono` (64.6), `keptAtRandom_even` (64.7), `ranked_of_none_gone`, `ranked_refused`, `ranked_replaced`, `ranked_gone_below` (64.8) | `Execution/Memory` |
| [65.1–65.3](theory/foundations/65-experiments-that-tell-rules-apart.md) | `narrowed_keeps_truth` (65.1), `one_left_is_truth` (65.2), `tests_needed` (65.3) | `Reliability/Experiments` |
| [67.1–67.6](theory/foundations/67-sub-goals-counted-from-paid-trials.md) | `trial_gives_way`, `least_le_trial` (67.1), `reached_is_least` (67.2), `falls_iff_begins_shortest`, `marked_iff_begins_shortest` (67.3), `stays_iff_leaves_shortest` (67.4), `long_trial_holds_wasted` (67.5), `shares_halve` (67.6) | `Execution/Counted` |
| [68.1–68.4](theory/foundations/68-payment-read-off-what-a-press-is-foretold-to-change.md) | `paid_once_over_places` (68.1), `paid_alike_over_contexts` (68.2), `window_two_iff` (68.3), `wide_map_misses_none`, `wide_map_wrong_only_at_named` (68.4) | `Execution/Foretold` |
| [69.1–69.7](theory/foundations/69-looking-where-the-picture-is-unusual.md) | `most_is_usual`, `usual_is_most`, `agreeing_not_unusual`, `unusual_iff_off_ground` (69.1), `unusual_within` (69.2), `middle_between`, `window_holds`, `moved_window_holds` (69.3), `window_holds_box` (69.4), `window_points_le`, `cut_saves`, `cut_saves_unless_whole` (69.5), `still_point_missed` (69.6), `far_apart_not_both`, `long_stretch_cut` (69.7) | `Execution/Looked` |
| [69.8–69.15](theory/foundations/69-looking-where-the-picture-is-unusual.md) | `differing_nonneg`, `alike_no_weight`, `no_weight_iff_alike` (69.8), `differing_le_sq`, `portMean_between` (69.9), `weighted_mean_between`, `weighted_mean_between_two` (69.10), `round_between`, `nearestWhole_between` (69.11), `weighted_window_holds`, `differing_window_holds` (69.12), `stray_moves_little` (69.13), `mean_of_two`, `stray_weight_misses` (69.14), `two_groups_miss_both` (69.15) | `Execution/Differing` |
| [70.1–70.6](theory/foundations/70-payment-within-so-many-presses.md) | `within_succ` (70.1), `within_iff_least`, `within_mono` (70.2), `lowest_level_begins_shortest`, `lower_levels_silent` (70.3), `followed_is_paid` (70.4), `mended_is_paid` (70.5), `nearest_after_begins_shortest` (70.6) | `Execution/Levels` |
| [71.1–71.6](theory/foundations/71-choosing-between-readings-by-the-payments-they-foretold.md) | `leader_exists`, `leader_le_mix`, `leaders_le_member` (71.1), `presses_all_taught`, `learned_from_presses`, `same_presses_same_learned` (71.2), `strict_leader_chosen`, `others_chosen_le`, `others_cost_le` (71.3), `lead_can_end`, `crossing_bounded` (71.4), `chooser_always_worse`, `members_share_loss` (71.5), `wrong_chosen_le` (71.6) | `Execution/Chosen` |
| [72.1–72.6](theory/foundations/72-looking-ahead-through-states-foretold.md) | `foretold_way`, `foretold_way_always` (72.1), `foretold_within`, `stands_fewer` (72.2), `foretold_begins_shortest`, `foretold_silent_below` (72.3), `unseen_not_foretold` (72.4), `false_stops_few`, `false_stops_all` (72.5), `continuation_value_bounds`, `continuation_pruned` (72.6) | `Execution/Ahead` |
| [73.1–73.17](theory/foundations/73-what-a-memory-has-to-hold-find-and-follow.md) | `held_chooses_as_whole` (73.1), `unheld_step_errs` (73.2), `needed_is_open`, `open_carried`, `open_holds_needed`, `open_steps_serve`, `closed_never_needed` (73.3), `short_memory_errs`, `fewer_slots_err`, `enough_slots_serve` (73.4), `which_kept_tells` (73.5), `changed_is_needed`, `unchanged_may_be_needed` (73.6), `some_step_kept_rarely` (73.7), `some_steps_kept_rarely`, `allKeptAtRandom_even` (73.8), `parted_iff_found` (73.9), `found_chooses_as_whole`, `missed_key_errs` (73.10), `stale_keys_found_alike` (73.11), `plan_paid`, `plan_taken_up` (73.12), `foretold_least`, `rest_of_plan_shortest` (73.13), `unpaid_plan_erred` (73.14), `searching_again_under_twice` (73.15), `held_count_le`, `read_at_most` (73.16), `held_form_serves`, `merged_form_errs` (73.17) | `Execution/Remembered` |
| [74.1–74.3](theory/foundations/74-lessons-from-what-follows-a-judged-press.md) | `paid_leaves_one`, `unpaid_leaves_rest` (74.1), `named_pressed_le_errs`, `false_lessons` (74.2), `most_named_is_paid` (74.3) | `Execution/After` |
| [75.1–75.6](theory/foundations/75-a-read-by-the-newest-match.md) | `taken_add_left` (75.1), `left_le_of_match`, `left_between` (75.2), `read_append`, `more_held_moves_little`, `sure_match_fixes_read`, `read_within` (75.3), `newer_leave_most` (75.4), `mean_wears` (75.5), `stopped_read_within`, `reading_on_leaves_less`, `left_append` (75.6) | `Execution/Newest` |
| [76.1–76.12](theory/foundations/76-putting-out-or-thinking-on.md), [76.13–76.25](theory/foundations/76b-asking-while-unsure.md) | `rule_risks_least`, `least_risk_le`, `share_le_iff` (76.1), `read_risks_cost_little`, `threshold_costs_little` (76.2), `paid_le_best`, `out_where_best_paid`, `out_or_on` (76.3), `never_out_unpaid`, `out_more_pays` (76.4), `cost_le_all` (76.5), `share_rises`, `shares_rise_alike` (76.8), `largest_overrates` (76.9), `unsure_costs_less`, `sure_costs_little`, `settled_costs_little` (76.10), `charged_tie_puts_out`, `charge_costs_little` (76.11), `still_worth_within`, `held_to_last_puts_out` (76.12), `taking_the_larger_is_best`, `dearer_worth_no_more`, `mean_had_no_more`, `dearer_has_no_more`, `dearer_puts_out` (76.13), `try_costs_charge`, `tries_cost_at_most` (76.14), `more_askings_have_no_less`, `one_dearer_has_no_more` (76.15), `right_chance_does_not_drift`, `too_sure_falls`, `too_modest_rises` (76.16), `asked_from_the_standing_names_fairly`, `counted_where_asked_is_a_half`, `named_change_is_the_gap` (76.17), `price_takes_its_share`, `kept_by_a_price_is_best_within` (76.18), `right_promise_does_not_drift`, `best_of_counts_flatters` (76.19), `pulled_share_lies_between` (76.20), `ended_share_is_a_charge`, `thought_pays_where_gain_exceeds_hazard` (76.21), `asking_once_more_has_no_less`, `back_to_where_it_stood_ties` (76.22), `holding_to_the_plainer_loses_the_gap`, `tries_to_the_root_are_a_falling_share` (76.23), `told_apart_by_turns`, `turns_need_fewer_than_the_root`, `left_once_the_error_is_small` (76.24), `sorted_apart_has_no_less` (76.25) | `Execution/Thinking` |
| [77.1–77.4](theory/foundations/77-teaching-on-as-lessons-grow.md) | `weights_append` (77.1), `old_teachings_fade`, `weights_within`, `warm_keeps_all` (77.2), `fade_in_lessons` (77.3), `factor_on_every_layer` (77.4) | `Execution/TaughtOn` |
| [78.1–78.2](theory/foundations/78-a-reading-repeated.md) | `repeats_reach` (78.1), `stood_still_stays` (78.2) | `Execution/Repeated` |
| [79.1–79.3](theory/foundations/79-readers-given-whole-plays.md) | `untaught_keeps_reading` (79.1), `rescaled_nests_rates` (79.2), `counts_grow`, `shared_count_starves` (79.3) | `Execution/Several` |
| [80.2–80.3](theory/foundations/80-a-reading-by-which-things-recur.md) | `newness_unmoved`, `seen_before_is_not_new` (80.2), `same_place_moves` (80.3) | `Execution/Recurring` |
| [81.2](theory/foundations/81-a-skill-passed-along-a-chain.md) | `passed_on_error_bounded` (81.1), `first_shortfall_fades` (81.2), `pupil_no_worse` (81.3), `nothing_recovered_grows` (81.4) | `Planning/PassingOn` |
| [82.2–82.15](theory/foundations/82-rules-learned-by-parts-and-exchanged.md), [82.16–82.23](theory/foundations/82b-parts-believed-by-signs.md) | `parts_no_more_than_wholes` (82.1), `taken_part_right_on_held` (82.2), `challenges_bounded` (82.3), `unmet_not_mended` (82.4), `unmet_values_need_as_many_cases` (82.5), `amended_right_on_held` (82.6), `shared_rule_shown_sooner` (82.7), `belief_follows_record` (82.8), `shared_credit_is_one` and `more_believed_larger_share` (82.9), `taken_by_place_right_on_held` (82.10), `borne_out_less_believed_less` and `borne_out_as_most_unchanged` (82.11), `unseen_place_passes_belief` and `seen_place_draws_belief` (82.12), `taken_alone_no_worse` and `record_within_table_separates` (82.13), `place_votes_one`, `vote_unchanged_by_more_of_the_same`, `trust_sets_distance_from_guess`, `belief_anywhere_between` and `fitted_trust_no_worse` (82.14), `uncredited_part_keeps_start`, `credited_part_shares_more` and `part_share_floor` (82.15), `sign_apart_leaves_belief` and `sign_with_part_raises_belief` (82.16), `sign_weight_bounded` and `sign_that_decides_nothing_counts_nothing` (82.17), `held_case_multiplies`, `held_lead_overcome`, `held_part_foretold_better` and `added_credit_keeps_lead` (82.18), `sign_factor_between`, `sign_holding_nothing_leans` and `hold_chance_rises_with_evidence` (82.19), `share_found_is_a_chance` (82.20), `counted_under_context_free_of_belief` (82.21), `expert_shares_sum_to_its_belief`, `offered_for_every_answer_favours_none`, `expert_credited_by_share_on_the_answer`, `lone_part_belief_is_its_chance`, `sure_part_share_free_of_its_belief` and `belief_over_shared_part_unbounded` (82.22), `rival_shrinks_by_its_rate`, `rival_after_rounds`, `no_number_of_rounds_is_enough`, `settled_rounds_leave_little`, `rival_keeps_its_start`, `round_foretells_better` and `untold_apart_stays` (82.23) | `Planning/Exchange` |
| [83.1–83.6](theory/routing/83-which-experts-to-ask.md) | `unfitting_changes_nothing`, `installing_keeps_order`, `shortlist_gains_only_newest`, `native_order_is_asking_order` (83.1), `shortlisted_if_few_score_more` (83.2), `some_confirms_iff`, `only_confirmer_found` (83.3), `wrong_confirmations_le` (83.4), `in_turns_soon` (83.5), `mistakes_bounded` (83.6) | `Routing/Choosing` |
| [84.1–84.5](theory/routing/84-routers-that-call-routers.md) | `reaches_likelier`, `asked_before_is_likelier` (84.1), `level_below_no_more`, `likely_are_few`, `asked_over_levels` (84.2), `chain_right_at_least` (84.3), `listed_serve_no_more` (84.4), `likelier_for_its_cost_first`, `asking_gains_iff`, `unworthy_router_leads_nowhere` (84.5) | `Routing/Routers` |
| [85.1–85.5](theory/memory/85-what-to-keep-resident.md) | `first_miss_without`, `later_used_misses_later` (85.1) and `resident_prefix_iff` (85.2) in `Memory/Keeping.lean` | `memory/keeping.py`: `Keeping`, `Recent`, `Guarded`, `Ahead`, `Groups`, `ReadTogether`, `hindsight`; asked by `memory/working.py`. `memory/replay.py`: `ResidencyReplay` runs the byte-budget replay in Elisa. `Groups.replay_into` runs §85.4 association replay in Elisa with differential coverage in `tests/memory/test_residency.py`. | Lean proves the first-miss result for one eviction and the inclusive byte threshold for a recency prefix. Store differential and standalone tests check the native replay. `tests/memory/test_keeping.py` checks the learning and prefetch interfaces. |
| [86.1–86.4](theory/adapting/86-when-to-change-and-when-to-add.md) | `permission_le_need`, `need_after`, `need_passes`, `permission_stays_below` (86.1) in `Reliability/Need.lean` | `retention/plasticity.py`: `PlasticityField.need`, `asked`; `retention/reasons.py`: `reason`, `Cases`, `Due`; `choosing.Chooser.install` | 86.1 proved. 86.3's bound on noise is Hoeffding's, cited and checked by trial; the table of reasons and 86.4 are definitions |
| [87.1–87.7](theory/exploring/87-what-to-explore-and-practise.md) | `shown_never_lowers` (87.1), `given_up_bounded` (87.2), `allowance_recovers` (87.3), `returns_few` (87.4), `refuted_stays` (87.5), `out_of_turn_costs` (87.6), `seldom_doubt_bounded`, `seldom_doubt_falls`, `stale_doubt_bounded`, `stale_doubt_grows` (87.7) in `Reliability/Exploring.lean` | `exploring/worth.py`: `Offer`, `Weighing`; `exploring/allowance.py`: `Exploring`, `Counts`; `exploring/practice.py`: `Practice`, `Windows`; `exploring/hypotheses.py`: `Hypotheses`; `exploring/wondering.py`: `Wondering`; `choosing.Chooser(exploring=)`; `native/choosing/exploring.elisa.inc`: `doubt`, `stale_doubt` | 87.1–87.3 and 87.5–87.7 proved; 87.7 over the reals, while `doubt` computes in binary64 and clamps to `[0, 1]`, and its agreement with `Chooser` is checked by test. Of 87.4 the count of returns is proved; that each thing is practised within `K·m` turns is argued and checked by test |
| [88.1–88.6](theory/believing/88-competing-explanations.md) | `mixture_step`, `mixture_ge_member` (88.1), `share_sums`, `share_floor` (88.2), `odds_grow` (88.3) in `Reliability/Explanations.lean` | `evidence/explanations.py`: `Explanations`, `Explanation`, `Revision`, `OPEN` | 88.1–88.3 proved. 88.6 is the Bayes step of 88.1 applied to the explanations "all work" and "one is broken"; it is used by the external package `nca-beliefs` and checked by its tests |
| [89.1–89.8](theory/acting/89-acting-on-what-is-believed.md) | `look_never_lowers` (89.1), `look_worthless` (89.2), `branch_never_worse` (89.3), `log_score_proper` (89.4), `forecast_after_scores_most` (89.5), `legs_cost_less` (89.6), `estimates_lose_little` (89.7), `rollout_improves` (89.8), `forecast_episode_surprise`, `linear_branch_mass`, `branch_choice_normalized`, `stochastic_branch_mass`, `horizon_loss_bounds`, `depth_audit_regret`, `observation_posterior_mass` in `Planning/Acting.lean` | `planner/looking.py`: `Look`, `where_to_look`, `look_worth`; `planner/branching.py`: `Branching`, `Branch`, `ContingentModel`, `rollout`, `narrowed`; `native/branching.elisa.inc`: `BranchSearch::decide`, `BranchSearch::plan`, `BranchSearch::stochastic_plan`; `planner/foretelling.py`: `Foretelling`, `Forecast`, `ForecastBatch`; `native/forecasting.elisa.inc`: `Forecasting::score`; `planner/waypoints.py`: `Waypoints`, `plan_through`; `planner/horizon.py`: `Horizon`, `HorizonBatch`, `AdaptivePlanner`, `hindsight`; `native/horizon.elisa.inc`: `AdaptiveHorizon::run`; `native/adaptive.elisa.inc`: `AdaptivePlanning::run`, `AdaptivePlanning::simulate` | All proved. That a plan of legs finds a way where one exists through the waypoints is checked by test, not proved |
| [90.1–90.5](theory/agency/90-meaningful-choice.md) | `average_at_most_best`, `parts_ordered` (90.1), `no_choice_no_worth` (90.2), `more_choices_add_nothing` (90.3), `floored_unbeaten` (90.4), `price_chooses_same` (90.5), `choice_bellman_step` in `Agency/Choice.lean` | `native/choice.elisa.inc`: `AgencyChoice::evaluate`; `planner/agency.py`: `ChoiceModel`, `meaningful_choice`, `Choice`, `Plans`, `judged`, `reachable`, `floored`, `priced`, `least_price`, `shortfall`; exploring for choices (90.3) is `planner/looking.py` with `priced` values | All proved |
| [91.1–91.4](theory/causes/91-watching-doing-and-what-would-have-been.md) | `watching_is_doing` (91.1), `watching_cannot_tell_direction` (91.2), `unchanged_is_what_was` (91.3), `doing_does_not_settle` (91.4), `counterfactual_mass`, `fully_intervened_row`, `information_cell`, `cyclic_prefix_prunes` in `Causes/Rungs.lean` | `native/causal.elisa.inc`: `Causal::infer`; `native/structure_learning.elisa.inc`: `StructureLearning::observe`, `StructureLearning::telling`; `native/causal_graphs.elisa.inc`: `CausalGraphs::enumerate`, `CausalGraphs::compile`; `evidence/causes.py`: `Causal`, `CausalBatch`, `Mechanism`, `Structures`, `StructureBatch`, `structures` | The named results concern the mathematical model. Standalone and differential tests cover the native computations and distinguish interventional evidence from observations. |
| [92.1–92.3](theory/agency/92-what-others-want.md) | `shift_says_nothing` (92.1), `favouring_moves_raise` (92.2), `gradient_is_expectation` (92.3), `goal_update_scale`, `stochastic_action_derivative`, `log_policy_derivative` in `Agency/Wanting.lean` | `planner/wanting.py`: `Watching`, `MaximumEntropy`; `native/inverse.elisa.inc`: `Inverse::solve`; `planner/agency.py`: `Plans` with `along` | One stochastic action derivative step for fixed transitions and differentiable suffixes, and the log policy derivative for differentiable scores, proved over the reals. Floating-point recursion checked by finite differences and differential tests. |
| [93.1](theory/interface/93-manifests-in-expert-libraries.md) | `manifest_read_iff` (93.1), `manifest_lawful`, `manifest_refuses_version`, `read_eq_some_iff`, `versioned_refuses` in `Execution/Manifest.lean` | `native/abi/manifest.elisa`: `Manifests::written`, `Manifests::read`, `Manifests::checked`; `native/libraries/manifests.elisa.inc`: `LibraryManifests::written`; `native/manifests.py`: `read`, `decoded`, `discovered` | Proved of the model, whose words are unbounded; the writer checks that every text byte length and list count fits in four bytes before conversion. The reader borrows bounded slices of the input without pointer casts. The Elisa codec and the Python decoder are tested, not proved: `tests/interface/codec.elisa` round-trips manifests and checks every refusal of the reader and every condition of §93.3, and `tests/interface/test_manifests.py` reads libraries through the core. |
| [93.5](theory/interface/93-manifests-in-expert-libraries.md) | `batch_congr`, `batch_fails` (93.5) in `Execution/Manifest.lean` | `native/choosing/routing.elisa.inc`: `Native::HostStep`, `Native::run_routed_controlled`, `Native::run_routed_hosted`, `stepped`, `reply_of`; `episodes.HostedExpert`; `choosing.NativeChooser.install`, `_host` | Proved of a batch as a fold that may fail, with the experts' steps behind `next`. The kernel is tested, not proved: `tests/native/test_native_choosing.py` runs eight seeds with Python twins of the test libraries standing for some of them and checks the same choices, answers, spending and saved state, a raising or lengthless step publishing nothing, and the cost charged on each asking. |

### Additional theorem declarations

| Lean declaration | Source |
|---|---|
| `accepted_clamp_length_eq` | [Decoding/Decoding](lean/NCA/Decoding/Decoding.lean) |
| `accepted_clamp_length_iff` | [Decoding/Decoding](lean/NCA/Decoding/Decoding.lean) |
| `adapter_composition_eq` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `adapter_consumer_family_eq` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `adapter_family_contains_route` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `affine_slope_optimal` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `auxiliary_feedback_separation` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `bernoulliStep_certain_succ` | [Decoding/Decoding](lean/NCA/Decoding/Decoding.lean) |
| `bernoulliStep_certain_zero` | [Decoding/Decoding](lean/NCA/Decoding/Decoding.lean) |
| `bernoulliStep_impossible` | [Decoding/Decoding](lean/NCA/Decoding/Decoding.lean) |
| `bernoulliStep_succ` | [Decoding/Decoding](lean/NCA/Decoding/Decoding.lean) |
| `bernoulliStep_zero` | [Decoding/Decoding](lean/NCA/Decoding/Decoding.lean) |
| `bernoulli_count_le_length` | [Decoding/Decoding](lean/NCA/Decoding/Decoding.lean) |
| `bernoulli_split_mass` | [Decoding/Decoding](lean/NCA/Decoding/Decoding.lean) |
| `bernoulli_step_upper` | [Decoding/Decoding](lean/NCA/Decoding/Decoding.lean) |
| `bernoulli_tail_step_upper` | [Decoding/Decoding](lean/NCA/Decoding/Decoding.lean) |
| `binary_modal_split_le` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `bounded_leaf_binary_posterior` | [Decoding/Product](lean/NCA/Decoding/Product.lean) |
| `bounded_leaf_binary_prior` | [Decoding/Product](lean/NCA/Decoding/Product.lean) |
| `bounded_shape_leaf_binary_count` | [Decoding/Decoding](lean/NCA/Decoding/Decoding.lean) |
| `certain_success_threshold` | [Decoding/Decoding](lean/NCA/Decoding/Decoding.lean) |
| `combined_allocation_cover` | [Reliability/Selective](lean/NCA/Reliability/Selective.lean) |
| `configuredExport_reloaded_eq` | [Planning/FeatureClosure](lean/NCA/Planning/FeatureClosure.lean) |
| `decoded_reloaded_eq` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `dependency_rank_acyclic` | [Execution/Package](lean/NCA/Execution/Package.lean) |
| `export_identity_eq` | [Execution/Package](lean/NCA/Execution/Package.lean) |
| `failure_partition_covers` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `feature_admission_bound` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `feedback_group_invariance` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `gap_boundary_preserves` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `grouped_mass_nonneg` | [Reliability/Selective](lean/NCA/Reliability/Selective.lean) |
| `grouped_mass_sum` | [Reliability/Selective](lean/NCA/Reliability/Selective.lean) |
| `grouped_modal_dominates` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `guardedPrefix_correct` | [Decoding/Decoding](lean/NCA/Decoding/Decoding.lean) |
| `head_fiber_consistency` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `incremented_allowance_distinct` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `joint_decoder_simulates` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `joint_key_refines_seed` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `joint_reloaded_eq` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `log_weight_sum_bound` | [Decoding/Decoding](lean/NCA/Decoding/Decoding.lean) |
| `lookahead_score_mono` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `matrix_shape_division` | [Decoding/Decoding](lean/NCA/Decoding/Decoding.lean) |
| `measurement_prefix_bound` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `midpoint_inside_gap` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `modal_decoder_optimal` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `modal_refinement_dominates` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `modal_refinement_le` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `nested_fit_comparison` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `nested_refinement_scope` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `normalized_common_factor` | [Decoding/Product](lean/NCA/Decoding/Product.lean) |
| `ordered_lower_bound_is_first` | [Decoding/Decoding](lean/NCA/Decoding/Decoding.lean) |
| `ordered_product_fold` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `ordered_search_excludes_lower` | [Decoding/Decoding](lean/NCA/Decoding/Decoding.lean) |
| `orthogonal_residual_square` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `oversized_route_infeasible` | [Planning/Eviction](lean/NCA/Planning/Eviction.lean) |
| `pair_codec_roundtrip` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `pair_gap_sum_nonneg` | [Decoding/Detection](lean/NCA/Decoding/Detection.lean) |
| `pair_prefix_step_upper` | [Decoding/Detection](lean/NCA/Decoding/Detection.lean) |
| `prior_relabel` | [Decoding/Product](lean/NCA/Decoding/Product.lean) |
| `prior_tilt` | [Decoding/Product](lean/NCA/Decoding/Product.lean) |
| `prior_tilt_ne_zero` | [Decoding/Product](lean/NCA/Decoding/Product.lean) |
| `projection_prototype_gap` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `proposal_budget_le` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `prototype_interval_choice` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `prototype_left_of_midpoint` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `pruned_branches_eq_leaves_sub_one` | [Decoding/Decoding](lean/NCA/Decoding/Decoding.lean) |
| `publicationRun_retains` | [Execution/Artifacts](lean/NCA/Execution/Artifacts.lean) |
| `reciprocal_evidence_order` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `regional_fallback_score` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `regional_policy_missing` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `regional_preserves_complement` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `regional_reloaded_eq` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `regional_training_maxima` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `reloaded_outcomes_eq` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `residual_successes_le` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `restored_chain_eq` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `retained_root_outputs_eq` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `router_score_selection` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `search_midpoint_bounds` | [Decoding/Decoding](lean/NCA/Decoding/Decoding.lean) |
| `shared_alignment_observation_bound` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `single_allowance_increment` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `state_factorization_eq` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `sum_excluding_absent` | [Decoding/Product](lean/NCA/Decoding/Product.lean) |
| `sum_filter_zero_readings` | [Decoding/Product](lean/NCA/Decoding/Product.lean) |
| `surviving_pins_maximal` | [Planning/Eviction](lean/NCA/Planning/Eviction.lean) |
| `symmetric_interaction_gap` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `temperature_rank` | [Reliability/Selective](lean/NCA/Reliability/Selective.lean) |
| `threshold_score_le` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `training_projection_fusion` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `training_snapshot_map_eq` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `two_point_mean_minimizes` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `vector_adapter_composition_eq` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `way_succ` | [Execution/Counted](lean/NCA/Execution/Counted.lean) |
| `zero_failed_observations` | [Reliability/Acquire](lean/NCA/Reliability/Acquire.lean) |
| `zero_frontier_step` | [Decoding/Product](lean/NCA/Decoding/Product.lean) |
| `zero_frontier_suffix` | [Decoding/Product](lean/NCA/Decoding/Product.lean) |
| `horn_gap_list_iff` | [Planning/Horn](lean/NCA/Planning/Horn.lean) |

## Implementation boundaries

| Subsystem | Interfaces and wiring | Boundary |
|---|---|---|
| Types and planning | `abi`, `planner`, `index`, `optimize`, `router` | Contracts establish compatibility, not semantic usefulness. `planner.plan_task` requires every supplied input position; `planner.gaps` and single-gap `repair` accept the same explicit requirement. General reachability remains available through `planner.plan`. |
| Objects and packages | `objects.Store`, `objects.loaders`, `packages.install`, `loader.ExpertStore` | Canonical references identify immutable artifacts; contributed implementations and weights still require faithful loaders. |
| Requests and execution | `kernel.Kernel`, `runtime.execute`, `runtime.process`, `compile.compile_route` | Invocation, cost and request budgets are separate from host metadata work. Opaque callbacks can still recurse or perform unmediated effects. |
| Refinement and decoding | `refinement`, `ladder`, `selective`, `prefix`, `decoding`, `priors` | Domains supply vocabularies, arities, semantics, priors and certificates. A decoding or risk certificate depends on those supplied premises. |
| Learning | `learning.discovery`, `interfaces`, `features`, `numeric`, `projections` | Proposals use training observations and require independent selection. Supplied features and transformations are not autonomous representation discovery. |
| Learned graph retention | `learning.retention`: `acquisition_objects`, `tree_objects`, `numeric_objects`, `regional_objects`, `export_objects` | Reloaded parameters and wiring do not restore mutable state or statistical admission certificates. |
| Evidence and accounting | `evidence`, `runtime.RiskLedger`, `cache.ResultCache` | Risk premises, contributor calibration and internal-accounting declarations must be faithful; cache replay must preserve charges. |
| Memory | `memory.Store`, `memory.Records`, `memory.WorkingMemory`, `retention.history` | One store holds every channel under one byte limit: the working memory's paged channels, read by step or by key, and channels of typed records, read under host-named effects. Durability and non-rewinding confidence positions are the store's obligations. |
| Guarded updates | `retention.routes.RouteCatalog`, `router.ReplayContext`, `retention.sampled.SampledGate` | Explicit dependencies determine replay coverage. Opaque implementations remain pinned; replay must not perform irreversible actions. |
| Consolidation and eviction | `retention.consolidation`, `retention.eviction`, `retention.plasticity` | Training may reuse consumed observations, while certification requires fresh cases. Retiring a piece does not delete its protected dependents. |

Effect gateways are cooperative: `effect_scope` narrows grants and
`expert_scope` installs callback declarations. Immediate calls use
`effect_call`/`invoke_scoped`; deferred objects need their own authority
mediation. These mechanisms do not isolate arbitrary Python or native code.

`Store.save` publishes complete individual files without overwriting existing
names. This is not a whole-graph transaction or a power-loss durability claim.
Likewise, immutable route publication does not provide transactional rollback
of workspace, memory, ledgers and external effects; that obligation remains open.

Acquisition and vote revision use the same confidence allocation and fresh-test
machinery. The zero-error default and optional fixed-size binomial test have
different label costs. Scores, screens and retained counterexamples inform
training; none makes training data fresh certification evidence.

## Native kernels

`src/nca/native/` contains optional Elisa CPython extensions. Build with
`.venv/bin/python -m nca.native`; `NCA_NATIVE=0` selects the reference paths.
The default (`1`) permits absent extensions. Use `NCA_NATIVE=required` to
reject missing or non-extension modules on load. Broken dependencies raise in
both enabled modes. Loading a kernel alone does not establish that a workload
ran entirely in Elisa. The builder enables strict ownership diagnostics and
strict floating-point compilation for conservative numeric bounds.

| Kernel | Core callers |
|---|---|
| `decoding.elisa` | `decoding`, `prefix`: format, band and cursor operations |
| `partition.elisa` | `partition.PartitionCursor`: selected/alternative path mass |
| `stats.elisa` | `stats`, `retention.sampled`: count tails, confidence limits and sample sizing (its bounds, `learning/bounds.elisa.inc`, are shared with `episodes.elisa`) |
| `polynomial.elisa` | `learning.polynomial`: supplied polynomial feature evaluation |
| `prototypes.elisa` | `learning.projections`: Learn prototype fitting, nearest selection and interval certification |
| `records.elisa` | `learning.features`, `learning.categorical`: record lookup and empirical category scores |
| `residency.elisa` | `memory.ResidencyReplay`: one-pass miss counts across byte budgets. `memory.hindsight_into` extracts observed and censored waits. |
| `page_journal.elisa` | `memory.PageJournal`: atomic durable frames, snapshot range reads and bounded point residency through the system SQLite library |
| `adaptive.elisa` | `planner.horizon.AdaptivePlanner`: horizon selection, contingent search, audits and closed-loop simulation |
| `horizon.elisa` | `planner.horizon.HorizonBatch`: persistent depth selection and audit updates |
| `branching.elisa` | `planner.branching.ContingentModel`: finite contingent decisions and policy trees |
| `forecasting.elisa` | `planner.foretelling.ForecastBatch`: sealed fixed-share scoring for complete episodes |
| `causal.elisa` | `evidence.causes.CausalBatch`: finite observational, interventional and counterfactual inference |
| `planner.elisa` | `planner.route_planner.RoutePlanner`: shallow, stable, cheapest and undominated routes, gaps, connectors and calls of a named module over a growing library |
| `planning.elisa` | `planner.ground`: batches of prices, risks and routes over one installed graph; `planner.inverse`: goals and preferences from observed moves |
| `assignment.elisa` | `planner.terms`: stable position-assignment ordering for bounded cached tables |
| `episodes.elisa` (`least_squares`) | `learning.numeric.least_squares`: least squares of least norm by Elisa Learn's Jacobi decomposition, with NumPy's `lstsq` cutoff; `tests/native/test_native_least_squares.py` checks ranks and solutions against `lstsq` |
| `episodes.elisa` (`centered_regression`, `pack_regression_examples`, `pack_feedback`, `capture_regression_examples`) | Regression and polynomial projection fitting use Elisa Learn’s centered least-squares solver. It centers packed inputs and feedback under strict floating-point evaluation, preserves the least-norm cutoff, and checks finite results. `FloatRows` packs finite tuple observations and scalar feedback in one host boundary shared with affine training. When polynomial fitting reuses observations, a static handler consumes scoped measurement results and validates each row before requesting the next. Tuple subclasses use the Python normalization rules. The CPU gate charges feedback packing and callback capture to the host. The packed Python API borrows FP64 buffers, and native callers can call `LeastSquares::solve_centered` directly. |
| `learning/polynomial_fit.elisa.inc` (`grow_polynomial_projections`) | The snapshot-reusing path packs observations once. Elisa extends the complete basis in degree and coordinate order, fits its centered slopes, and decides when to stop under the tolerance and term budget. The native residual uses the same rounded products, sum and offset as the scalar path. One crossing returns the degrees and nonzero directions for proposal declaration. Standalone Elisa callers use the same growth function. The Python API `fit_polynomial_regression_packed` builds proposals and preserves the source expert for inference. `PolynomialRegressionFitting` reuses the Python declarations across fits of one measurement schema. |
| `learning/polynomial_fit.elisa.inc` (`project_polynomial_rows`) | `ProjectionEncoder.project_polynomial_packed` applies the learned direction to packed FP64 rows from its source measurement. Elisa reuses one monomial row and one compensated summation workspace. It publishes the scores only after all rows succeed. The caller supplies the observations and owns the output buffer. |
| `learning/observations.elisa.inc` (`GraphObservations`) | `learning.observations.GraphFloatRows` turns a prepared graph’s native outputs into reusable FP64 training rows. Its caller specifies the little-endian encoding for the graph’s output type. The Elisa reader checks stride, row lengths and finite values. `fit_graph_regression_projection` and `PolynomialRegressionFitting.fit_graph` check that the graph’s declared types match the inference measurement and that feedback covers the batch. For ordinary and mapped prepared tapes with an owned FP64 target array, Elisa executes the tape, decodes its rows and fits the centered or polynomial projection in a single call. Static execution handlers select the graph interpreter and share the decoder, solver and graph-result access after a decode or fit failure. |
| `learning/affine.elisa.inc` (`fit_affine`, `apply_affine`) | `learning.vector`: affine maps fitted to packed examples by the same decomposition with a column of ones, and applied a batch of vectors at a time with Elisa Learn's `Linear::multiply`; numbers that are not finite are refused in Elisa |
| Learn `estimation/partitions.elisa` via `episodes.elisa` (`fit_split`, `fit_regions`) | `learning.numeric`: the best cut of ordered, labelled measurements and their greedy refinement into intervals (§36.13, §36.14), ranked by purity where asked; a caller's own Python tie score is still asked by the Python reference, which `tests/native/test_native_partitions.py` compares with the kernel on 600 random cases. A fit of 16,384 observations into eight intervals takes 2.2 ms packed and 3.3 ms from tuples (168 ms in the reference); `learning.partitions:refining` reports 0.07–0.10% outside Elisa |
| `learning/version_space.elisa.inc` (`version_fit`, `version_predict`, `version_question`, `behaviour_classes`, `version_narrow`) | `learning.version_space.NativeVersionSpace`: a version space whose hypotheses are native experts. Fitting keeps those that answer every observation with exactly its label, a batch of cases is answered only where every kept hypothesis gives the same bytes (`NCA.unanimous_answer_correct` is the model theorem; the kernel is tested, not proved, against it), and a question is the case whose commonest answer the fewest give. `tests/native/test_native_version_space.py` compares it with the Python `VersionSpace` over Python twins of the test experts on 200 random families, call counts included. Behaviour classes group the kept hypotheses by their answers on a pool and keep each class's first member, and narrowing reads a goal's labelled cases until at most one hypothesis stays consistent, then takes the earliest of family order (Theorems 50.10 and 50.11, `NCA.narrowing_keeps_consistent` and `NCA.earliest_alike`, are about the model `narrowCases`; the kernel is tested against `BehaviourTable` on 100 random families, labels read and evaluations included). `learning.version_space:answering` reports 0.52–0.79% outside Elisa, `fitting` 0.64–0.98%, `classifying` 0.24–0.33% and `narrowing` 0.50–0.64% (16,384 cases; three hypotheses, or eight for classes and narrowing; one answering sample of ten read 1.16%) |
| `learning/witness_search.elisa.inc`, `learning/slot_witness.elisa.inc`, `learning/witness_rounds.elisa.inc`, `learning/enumeration.elisa.inc` (`search_witnesses`, `fit_witnesses`, `enumerate_routes`) | `learning.native_search`: `propose`'s witness search over ground rules ([§20](theory/foundations/20-higher-order-experts-and-budgeted-requests.md)), with argument hints (scope inputs, then constant rules' values, uncharged) and experts with one slot, which decompose through `nca_slot_witness_v1` and are checked by running the route, slots answered through a `SlotCalls` frame; a bottom-up enumeration over experts without slots is the fallback for goals no rule solves. Graph execution and witness search share the static `ExpertPorts` handlers for ABI 2 and ABI 3. Only the slot handler passes the frame. Search packs arguments and checks result lengths once for both handlers. ABI 2 accepts an empty answer, while ABI 3 requires a nonempty one. `fit_witnesses` runs `fit_witness`'s deepening rounds under one work limit a target, charging expansions, hint values (once a scope) and fallback work, and not repeating a failed fallback with no more work; unlike Python it charges nothing for a witness's progress or a route's check. Many targets go in one call; experts step and decompose through their own native libraries, values are opaque bytes. No theorem covers these kernels; they are tested, not proved: nca-standard-experts compares the witness search with `propose` (171 cases, map, map-with and fold routes with hints among them) and nca-structural-experts compares the enumeration with `fit` on routes and work counts and the combined search with `propose` plus a `fit` fallback, and the rounds with `fit_witness` where no limit binds (80 cases). Sustained batches spend 0.01% (witness), 0.067% (enumeration), 0.008% (combined), 0.010–0.24% (slot experts with hints) and 0.4% (rounds) outside Elisa. Each target's search runs in its own region, so a call's peak memory does not grow with its number of targets (241 MB for 1 or 217 depth-3 targets). A query witness (`learning/queried_witness.elisa.inc`) asks for the goal's answers while it decomposes, through `nca_query_witness_v2`; the search answers from what the oracle said before, then from the oracle within the label limit, as `QuerySession` does |

`NativeWitnessLibrary.search`, `fit` and `NativeEnumeration.search` receive an owned packed route
column and write one end per target. The `room` argument reserves output
space. Growing that space preserves completed searches and keeps each
target's oracle budget within one execution. Elisa selects a static output
handler for the owned result or for the existing fixed-buffer interface.
The fixed-buffer entry continues to report the capacity needed.
Bottom-up enumeration uses it directly when the requested capacity covers
every target's route bound. A given costs one and an application costs at
least one in addition to its children's costs. The cost limit thus bounds
the node count, and one plus the largest binding width bounds the words
per node. [`routeWords_le`](lean/NCA/Planning/Routing.lean) proves the
arithmetic bound given these encoding and cost assumptions. Differential
tests check the encoding and the execution paths.

The native storage format in `storage/roots.elisa.inc` reserves two 4 KiB
slots at offsets 0 and 4096. Each starts with eight little-endian 64-bit
words. The first holds the bytes `NCAROOT` and version 1. The remaining
words hold store identity, generation, transaction identity, manifest
offset, manifest length, manifest CRC-64/ECMA-182 and the CRC of the first
56 descriptor bytes. Even generations use slot zero. Two valid slots must
belong to the same store and describe consecutive, distinct transactions.

On Darwin and Linux, `StoreRecovery::inspect` holds a shared advisory
lock on one read-only handle. It skips absent or checksum-invalid
descriptors, rejects unknown intact formats and verifies the selected
manifest in chunks of at most 4096 bytes. A missing or damaged selected
manifest fails inspection. Checksums detect accidental damage. They cannot
authenticate content or distinguish a torn publication from later damage
to the descriptor.

`StorePublication::commit` in `storage/publication.elisa.inc` takes an
exclusive advisory lock, checks the store identity and expected generation,
appends an immutable manifest, then replaces the alternating descriptor.
Each write completes with `fflush` and `fsync` before the next step.
Each lock scope obtains the physical file end together with the root.
A new append starts after any orphan bytes. The publisher takes a fresh
measurement under its exclusive lock before accepting a staged offset.
Cooperating processes must lock the same file and keep its path stable.
An update retry against the current transaction must match both its
predecessor and its exact bytes. Stale updates conflict. A failure during
descriptor publication or close returns `Uncertain`. Reconcile it by
checking the root and retrying the same update before issuing another one.

For raw indexed writes, retry the same transaction, clock and ordered
edits with the original snapshot or its store and generation identifiers. If
the immediate successor is current, the reader checks the previous
slot and its manifest, then reconstructs the draft at the original
payload offset. This excludes any later uncommitted tail. Under the
exclusive lock the publisher compares both payload and manifest bytes
and synchronizes the matching root without appending another generation.
A different transaction or a later generation conflicts. A missing or
damaged predecessor cannot establish success. Native writers use
`CheckpointVersion.Generation(store, generation)` to verify the predecessor
manifest from disk, including after reopening. With a retained snapshot,
`CheckpointVersion.Snapshot(root)` derives both identifiers from that root.
The writer compares the complete descriptor under the shared lock and
publishes against the matched predecessor. A retry still checks the
predecessor manifest on disk.
This protocol assumes a stable store identity and a single generation
history. It does not resolve older transactions after another commit.

A null predecessor creates a new file exclusively. The caller is responsible
for durable directory publication and recovery of incomplete creation.
Unpublished extents are ignored and currently remain allocated. The tests
cover interrupted images, file-size exhaustion and cooperating processes.
Power-loss behavior depends on filesystem and device flush guarantees.
The standalone runner and `IndexedStore` use `storage/directory.elisa.inc`.
The manifest starts with the seven bytes `NCAPAGE`, a version byte and a little-endian
64-bit clock. Each entry contains five little-endian 64-bit words for
channel, address, offset, length and CRC-64. Entries are strictly ordered
by channel and address. Opening validates the directory and extent bounds.
Binary search locates individual pages, whose contents are checked on fetch.
A transaction merges sorted changes, reuses unchanged extents and appends
the new page contents and replacement directory before publishing the root.
The first change in each channel can expire all earlier addresses.
The directory merge and checkpoint writer read changes through static
`PageWrites` handlers. Structured input borrows the page records. Packed
input validates the row count, expiry flags and cumulative ends before
borrowing each payload slice on demand. No intermediate array of page
records is needed for packed writes.
Transactions check the expected generation and append offset under lock.

Version 1 stores consecutive entries. Version 2 groups them into blocks
of 100 entries with a possibly shorter final block. Each block starts with
three little-endian 64-bit words giving count, absolute offset and CRC-64.
Zero offset places the records immediately after the triple. Other offsets
point directly to immutable records in earlier manifests.

Version 3 uses the same triples and permits short interior blocks.
Full-directory writers merge old and new keys and share unchanged runs
of at least 16 entries within a verified leaf, even when insertions or
removals shifted them. Partial runs receive their own CRC. Sharing is
used only when it saves more bytes than the triples cost. Readers must
support version 3 before deploying these writers. Streaming checkpoint
updates repack short interior runs into version 1 or 2, and compaction
always emits a flat version 1 manifest. A forward scan buffers 4 KiB of
manifest bytes for nearby descriptors, independently of leaf storage.
That window belongs to one locked snapshot. Shared leaves are still
read and checked against their individual CRCs. The directory reader selects
a static retention handler once per scan. Full reads retain every extent,
sparse snapshots retain the first extent of each leaf, and exact reads
retain requested extents. All three use the same validation loop.

Run `tests/memory/test_storage_roots.py` with `ELISACORE_BIN` and
`ELISA_STAGE0_SOURCE_ROOT` (the compiler directory containing
`runtime/profile_hooks.c`) for Stage0, and `ELISA_STAGE1` and
`ELISA_RUNTIME_OBJ` for Stage1. Stage0 debug builds also use
`ELISA_RUNTIME_OBJ`. The storage inspection drivers run at `-O0` and
`-O2`, checking publication in both directions between compilers. The
tests inspect both published generations independently of the native
reader, including root and manifest checksums.

The runner limits both stored and expanded directories to 64 MiB and individual page
reads to 1 GiB. These limits exclude transient allocations and runtime
overhead. Native point reads and inspection validate every record in
order, including unrequested blocks. Inspection retains no entries. Point
reads retain only exact matches and stage requested payloads until all
checks succeed. Their index workspace scales with request count, while
scan time still scales with directory size. Receipts count all live pages.
The runner keeps the first extent, count, file position and checksum of each
block in a reusable snapshot. A predecessor lookup binary searches those
first keys, reads at most one block and verifies it against the saved CRC.
This relies on immutable appended bytes and a stable file path.
Runner checkpoints and host updates validate and merge each leaf in
one pass under a shared lock, including entries scheduled for expiry.
Host updates verify the current manifest. A runner holding a verified
snapshot checks its descriptor. Publication verifies the manifest,
generation and append position under the exclusive lock. The writer
stages changed records contiguously and adds block references only if
they save space. Otherwise it reads the shared leaves again to complete
the flat directory. The index, changes, payload and serialized drafts
still consume memory. A dense rewrite can stage
a complete manifest. Creation and the explicit full-directory API
materialize the entry array.
The source file grows monotonically. `IndexedStore.compact_to` holds a
shared lock, checks the expected receipt and admits the exact output
size before copying the latest generation. It verifies live payloads in
64 KiB chunks and writes a flat directory one leaf at a time.

Run `python benchmarks/episode_cpu.py --workloads 'indexed pages, compaction'`
to measure publication of 1,024 live pages after expiry and replacement.
Each timed batch selects a fresh destination, compacts the same immutable
generation, and checks the returned receipt. Outside the timed batches
the control reopens the copy and checks file size, page boundaries and
contents. File synchronization is part of elapsed time. The CPU budget
uses process CPU time, so blocked I/O does not dilute the host share.

Creation and compaction use static handlers for `WriteGeneration`.
Each writer synchronizes the contents of a private sibling file.
`StorePublication.create_exclusive` owns the file, closes it before linking
it exclusively and removes the temporary name. A writer failure before
the link leaves the destination unchanged, even on an uncertain flush.
A crash can leave a temporary sibling. Failed cleanup or directory sync
after publication makes the outcome uncertain. Inspect before retrying.
The copy preserves store identity and has only one recovery root. Quiesce
writers across copy and cutover, keep one authoritative copy and retain
the old path until its snapshot readers finish.
The public record store and indexed working memory use this native storage
path. The legacy store and comparison journal use SQLite.

For explicit offline conversion use
`nca.memory.legacy.import_sqlite(source, destination, workspace=private_path)`
with three separate paths. Keep writers stopped through cutover. The optional
importer verifies one read-only v4 snapshot, rejects unknown tables, and
checks accounting, record digests, supersession and parent edges. Retry
with the same paths to verify the committed prefix and continue. The owner
retains the source and private staging directory for rollback and inspection.
Publication uses exclusive compaction. Reopening an existing destination
only verifies it. Directory admission counts expanded entries. Batch size
limits page count, not bytes, so allow room for the largest batch.

For a dedicated SQLite v4 runner store, use
`nca.memory.legacy.import_sqlite_runner(source, destination, workspace=private_path, upgrade=tool)`.
Supply the trusted [native upgrade executable](src/nca/native/runner/upgrade.elisa).
Stop all writers and keep the source for rollback. This offline importer
maps configuration, batches, results and learned pages to runner channels
1–4. It rejects other channels, records, keys and pins. The raw runner
does not enforce the old SQLite capacity or maintain named append cursors.
Use the general importer to retain those semantics.

The workspace holds a resumable copy keyed by a snapshot fingerprint.
Retry with the same paths. Existing destinations are verified without
updates. The tool's `--verify STORE` mode checks configuration, checkpoint
identity, array shapes and clock without loading experts. Version 1 requires
`trust_legacy_configuration=True` after independent confirmation of the
original configuration. Only that checkpoint encoding changes. The host
checks the published pages against the SQLite snapshot before returning.
Input batches are still decoded when the runner reaches them.

The import layout uses little-endian unsigned 64-bit words. Page (0,0)
holds `NCAIMP01`, capacity, charge, clock, channel count and a SHA-256
snapshot fingerprint. Catalog page (0,n) for each one-based channel in
name order contains a kind byte (`ChannelKind`: unclaimed 0, pages 1,
records 2; any other byte is refused as corrupt), cursor, charge, count and
UTF-8 name. Channel 2n−1 holds unmodified data at the
original nonnegative addresses. Channel 2n holds a flag byte (pin bit 0,
key present bit 1) followed by key or record reference bytes. Record
payloads retain ancestry. The fingerprint identifies the import source.

`IndexedStore.read_channel` delegates inclusive range and newest-key
queries to Elisa under one shared lock. A result includes the snapshot
receipt, global charge and capacity, and ordered working pages with pin
flags. Record channels are excluded. The reader checks the selected
channel’s cursor, paired addresses, count and charge. It materializes
the directory within the directory budget and scans retention metadata
in range with a reusable buffer bounded separately by that same limit.
Key searches retain one match. Only requested payloads are read and
checksummed, up to the aggregate payload budget. Metadata-only reads
do not verify payload contents.

`IndexedStore.create_channels` provisions the same layout directly with a
zero source fingerprint. `write_channel` accepts a snapshot receipt and a
strictly increasing batch of new addresses in one named channel. Newly
claimed channels receive the next available number. Elisa validates the
global charge against extent lengths and admits payloads and key bytes
against shared capacity. A single generation publishes the updated clock,
catalog, cursor, keys and data. A stale writer must read a fresh receipt.
Native creation uses the same private sibling and exclusive publication
protocol as compaction. Raw indexed updates bypass these invariants and
must not be mixed with named operations.

A signed cutoff on `write_channel` expires unpinned addresses strictly
below it and skips incoming pages below it. Admission uses the remaining
logical bytes and directory entries. A rejected write leaves expiry
uncommitted. `pin_channel` applies its pin change before expiry, so a
released page can be reclaimed in the same generation. `forget_channel`
applies expiry alone. These operations preserve the channel cursor and
clock and return the existing receipt if nothing changes. The retention
pass verifies affected flags and keys, stages a removal bitmap and
filters both halves of each expired address. Physical bytes remain until
compaction.

`IndexedStore.write_frame` applies several named channel batches under
one predecessor receipt. Names are UTF-8 bytes and must be unique in the
frame. Each batch can insert sorted pages or change one pin and can also
set a cutoff. Elisa calculates expiry across all batches first, allowing
one channel to reuse capacity released by another in either input order.
It then admits writes, orders catalog edits by channel number, and
publishes one directory and clock. Empty frames can advance the clock.
Single-channel writes use this same path. Preparation scans the catalog
for each channel and retains one directory-wide removal bitmap.

`IndexedStore.write_frames` applies ordered frames to a private directory.
Each step sees earlier writes, pins and expiry and must satisfy capacity
and clock constraints independently. Only surviving staged extents are
published, in one generation after rechecking the predecessor receipt.
The merge skips expired extents using the removal bitmap and alternates
between two private directory buffers. The published directory stays
intact for block reuse, even when several frames share a clock.
The staging limit charges encoded data and metadata across steps, including
superseded bytes. It excludes input buffers, decoded steps, directory
workspace and the final copy of live extents.

`write_frames_encoded` accepts the packed journal layout with nonnegative
addresses strictly increasing within each group. The `channel_frames`
CPU control measures this entry with prepacked inputs.

`IndexedStore.advance_encoded` accepts the working-memory length pairs
directly. Each tick writes at the previous clock and applies retention
at the next clock, even for channels with no incoming page. A limit of
one drops the new page immediately. Zero disables expiry. The receipt
guards the starting snapshot and the full sequence commits once.
The `channel_steps` control measures this operation with prepacked inputs.
`IndexedStore.read_working_into` resolves named channels once against
the supplied snapshot receipt. Pending data at the current clock takes
precedence. Pins allow reads outside the retention window. A batch-local
LRU shares spans of staged output under byte and entry limits. Full
directory materialization, metadata scratch space and output staging
are separate costs. The reader copies rows and bytes to caller buffers
only after the entire request succeeds. The `channel_points` control
replays the working-memory point trace against this entry.

Pass an `IndexedStore` provisioned by `create_channels` to
`WorkingMemory(..., store=store, codecs=...)` to use native pages.
Reopen the same path without provisioning to resume at the committed
clock. Each working memory keeps its own receipt. A change by another
writer, including a flush at the same clock, causes subsequent storage
accesses to raise `StoreConflict`. Local hits and pending reads may
still be served without contacting storage. Reopen to observe the new
generation and reconcile pending writes explicitly. The
`indexed_working_steps` and `indexed_working_points` controls measure
the packed public API. Passing the legacy `Store` selects SQLite.
The original page journal still requires SQLite.

`IndexedStore.records(read_effect=..., write_effect=..., channel=...)`
opens an effect-checked `MemoryBackend` in the same file. Provision
channels before attaching working memory. Claiming a new channel or
editing its records advances the shared generation, even when the
working clock stays fixed. Record operations retry a stale predecessor
against a fresh snapshot. An uncertain publication requires inspection.

Elisa stores each canonical body with its SHA-256 reference at a positive
append position. The channel cursor survives deletion and migration.
`IndexedPages::append_record` encodes the typed fields and computes the
reference once. Each attempt uses one directory snapshot for duplicate
detection and admission. A duplicate must match the stored body byte for
byte and returns its original position without publication. A fresh
append publishes one transaction. A publication conflict is retried only
if the same store has advanced to a newer generation. Uncertain outcomes
propagate to the caller. Admission charges the body and reference
against the same capacity as working pages. Elisa checks the parent array of the canonical encoding against existing
references. `IndexedPages::remove_record` resolves a reference, verifies
the digest, decodes the body and checks supersession membership inside
Elisa. Only the released byte count crosses back to the caller, with zero
indicating absence. A stale receipt triggers a fresh lookup only if the
same store advanced. One shared lock covers reference lookup, target
verification and the scan for dependent records. A static handler checks
the stored body against its reference for ordinary removals. For raw edits,
a second handler compares the stored bytes with the authenticated request.
Both paths check extent checksums and reuse one scratch buffer bounded by
`payload_bytes`. Each removal still publishes separately so a failed
eviction can report its committed prefix. The same limit applies to individual
bodies on lookup and append. Static handlers select metadata scans or verified replay once per page.
Scans return bounded batches of positions and references without loading
bodies. Replay reads one append-ordered page from a single directory
snapshot. Static projection handlers select the row representation.
For acquisition history, `replay_history` uses `replay_payloads` to validate
every scanned body before filtering by exact type and decoded producer.
The scan charges skipped records against both limits. Elisa parses matching
history objects in a scratch arena reset after each row. The last occurrence
of a JSON field wins. Refusal keys are decoded from lowercase hex, including
the empty key. The adapter receives the key and reference for each refusal
and the final scanned position even on a page with no matches. Unsupported
encodings and malformed records carry the original bytes for the Python
compatibility reader, so earlier refusals stay indexed if decoding fails.
The history CPU gate rejects any batch using that reader.
Object replay decodes each verified body during the scan, avoiding a second
array of encoded rows. Packed replay stages encoded rows and validates the
whole page before writing caller buffers. The count limit and aggregate
encoded body budget both apply.
An oversized first record fails explicitly. Otherwise the caller resumes
after the last returned position. Decoded values, metadata and Python
objects take additional space. Python maintains the bounded refusal index.
On an indexed hit, `refresh_history` checks for newer rows. If none exist,
the static `VerifyRetained` handler checks the reference, body digest and
record format in the same directory snapshot. Absence invalidates the cache
entry. A damaged record or exceeded byte limit still raises an error. When
new rows advance the cursor, Python updates the index first and rechecks
the resulting reference against the store to account for eviction.
`AcquisitionHistory.refused_many` can check an ordered batch of cached
references under one snapshot. When the cursor is current, Elisa checks
each retained body and publishes the flags after the whole batch succeeds.
An empty reference represents a key missing from the cache. When new rows
are available, Elisa returns the next verified page. Python folds those
events into the index and checks the whole request against a current
snapshot. If another page is pending, the first key uses the index after
the page just read and each remaining key advances at its own turn.

Point lookup scans the channel's metadata extents in the directory
linearly. A zero flag byte leaves the CRC seed unchanged, so the
reference checksum excludes nonmatching extents without reading their
payloads. Candidates require a checked read and full reference equality.
Duplicate matches fail. A point lookup does not inspect unrelated
metadata payloads. Directory workspace is still required.

For exact and sampled retained replay, `IndexedRecords.get_many`
scans one directory per page. A single request uses direct reference
lookup. Larger batches group requests by checksum in Elisa.
Static `RecordReferenceSource` handlers share the lookup algorithm
between byte arrays and borrowed UTF-8 text. The Python adapter supplies
a tuple of strings for each page, avoiding per-reference byte objects.
Full comparisons distinguish collisions and preserve repeated requests.
The shared Elisa decoder rejects empty producers and requires a superseded
reference to occur among the parents before returning a record. The same
checks apply to replay, payload projection and column extraction.
For plain string references, `lookup_record_runs` groups consecutive
records on each page. The static `GroupedPayloads` handler compares verified
fields in place and copies metadata only at the start of each run. A run shares the type, producer, exact numeric tokens,
ordered parents and supersession reference. Each request retains its own
payload and receives a distinct frozen Python record. The Python adapter
fills named slots directly from verified projections. `vars(record)` returns
a snapshot of the public fields. Weak references, named pickle state and
canonical record bytes are preserved. Byte references use the ungrouped
projection.
Record lookups and writes recheck permissions and channel state after
encoding references, fields and channel names. A custom encoder that closes
the channel prevents the pending storage call. Ordered lookup iterators
also check access on resume.
A reference that encodes to empty bytes is missing. Scalar lookup rejects it
before the native reader can interpret it as a metadata scan.
The iterator yields decoded records in request order and raises `KeyError`
at the first missing reference. Each page has a single snapshot and a
shared encoded body budget. Subsequent pages may see newer commits.
After a short page, Elisa estimates how many records will fit using the
encoded size of the first deferred record. The next request spans at
least one more key than the page returned and at most the previous
request size. When all requested keys fit, Elisa doubles the window.
This lets record and column reads recover after a large body fills a
page. Elisa enforces the same byte limit on every request.
The request index takes space proportional to the number of requested
references. Python still constructs public records and runs the caller's
case decoder. Single-record reads continue to open the file separately.

Elisa computes references with the standard library's `Sha256::digest`.
The native entry verifies each submitted body against its reference
before editing and checks stored bytes on lookup, independently of the
extent checksum. A metadata scan alone does not verify record bodies.
During admission, Elisa resolves the superseded reference in the parent
list and loads its body within the payload budget. It checks the digest
and compares canonical type identifiers using the manifest type grammar
under the same snapshot lock. The indexed record codec in Elisa reads
and writes the canonical field layout, lowercase payload hex, escaped
producer text and SHA-256 reference lists. The native decoder checks the
entire numeric token, including finiteness and the confidence range.
It compares floating-point spellings with the shortest decimal encoding
and preserves integer digits without rounding them through binary64.
Booleans remain valid, and only confidence accepts null. The Python API
converts UTF-8 and numeric tokens and checks float spelling against Python.
For point reads, ordered lookups and replay, the private adapter populates
a fresh frozen record directly from the verified native projection. This
relies on the native codec enforcing the public constructor invariants.
Direct Python construction still validates all fields independently.
Within each page, consecutive identical type, producer,
timestamp or confidence tokens reuse their immutable Python values. Each
field is compared separately by encoded bytes, preserving signed zero
and distinguishing booleans, integers and floats. Records in the same
page can reuse the last nonempty parent tuple when all reference bytes
match in order, including duplicates. A superseded reference shares the
first matching parent string. Each request receives
an independent record. Low-level Elisa writers must supply canonical
numeric tokens, valid text and canonical types.
The raw edit interface checks identity and links but assumes a canonical
body. Differential and fault-injection tests cover the codec, digest and
supersession checks.

`IndexedRecords.replace_many` packs a sequence of (old reference, new
record) pairs before any mutation. Elisa removes then appends each pair
in order, preserving the individual publication boundaries. A missing key
stops the batch with `KeyError`. A later error does not roll back earlier
edits, including a removal whose following append fails. Concurrent readers
can observe intermediate states. The caller must apply its protection and
eviction policy before requesting removals.

Run `python benchmarks/episode_cpu.py --cpu-budget 10 --workloads 'indexed record mixed'`
to measure complete record decoding, payload pages and shared full-payload
columns separately. Each batch reads one 8192-byte payload followed by
four passes over 64 distinct 64-byte payloads. The encoded size of the
first record sets the page budget. Each control expects five native calls
for 257 requests. Timings include building the public results from a fixed
request tuple. Checks verify order, repeated values and column offsets
outside each timed sample.

Run `python benchmarks/episode_cpu.py --workloads 'indexed record turnover'`
to measure 16 replacements per batch over 32 retained records with 128-byte
payloads. Each timed batch includes request packing and checks every charge,
position and reference. Between samples the control replays the full window
and verifies the logical capacity. The equivalent scalar comparison uses
`python benchmarks/episode_cpu.py page_journal:record_turnover_scalar --kernel indexed_pages --entry remove_record --entry append_record --calls-per-batch 16`.
It crosses twice per replacement (2.40–2.71% outside Elisa, against
0.63–0.82% batched), so the budget binds the batched control in its place.
This control covers ordered replacements only. Individual reads, replay,
policy selection and other payload distributions require separate evidence.

For ordered eviction, the route catalog lazily indexes immutable record
references from the canonical attestations. Inherited snapshots share this
index. Public attestation reads still produce fresh objects. Ordinary
eviction combines the catalog references with pending and unused records.
Forced eviction validates the same evidence and skips constructing the
guard. Both deduplicate candidates in request order. Backends can provide
the `evict_ordered_into` capability.
`IndexedRecords` submits up to 128 candidates per call and carries the
remaining byte target across calls. The native wrapper holds the key sequence
alive through the call. A static `EvictionSource` handler borrows each
plain string as a read-only byte view with its own UTF-8 length. The host
does no width scan or concatenation for these keys. Elisa validates the
protection flags and count before removal. Structured candidates support
custom encoders and a packed handler accepts contiguous 71-byte keys.
All three sources share
one prefix loop. Static Elisa handlers select ordinary
protection or forced withdrawal. Both policies retain parents of live
children and use the same checked removal operation. The result covers
the processed prefix, with a zero charge for each kept record. A missing
key stops processing and raises `KeyError` after any prior commits. These
are independent publications. Elisa writes positive charges into a bounded
caller buffer only for confirmed deletions. For text references,
`evict_text_summary` returns counts of processed and removed records and
the bytes released, including any excess over the target. The total
saturates at the maximum u64. Python sums the exact charges at that
boundary. When all processed records were removed, the caller takes the
whole prefix without inspecting individual charges. The retention layer withdraws
those records from the sampler even if a later candidate fails. An uncertain
publication still requires inspection. A successful forced eviction also
reports the affected routes.
The Lean protection result describes the policy. Implementation coverage
comes from tests including pending references, parent checks and forced
withdrawal.

`IndexedRecords.append_many` admits records in order with the same
per-record publication and duplicate behavior as `append_position`.
The batch binding borrows immutable UTF-8 text and payload bytes for the
call. It preserves the numeric spelling of the scalar API and invokes
custom text encoders before any publication. Static handlers select the
borrowed or owned record source. Both use the same canonical encoder,
transaction range check and ordered publication loop. The
`append_record_columns` binding returns positions and owned reference
bytes in matching order. Python pairs them into the public receipts.
Run `python benchmarks/episode_cpu.py --workloads 'indexed record eviction'`
for the sustained cycle. From 64 live records it requests each key twice,
protects every fourth, and releases the charge of 36 candidates before
replenishing those same records. The control times both bindings, checks
the eviction result and new positions, and replays the retained window
between samples. It exercises pending protection without a route catalog
or sampled gate. The separate `indexed record forced eviction` control names
all 64 records in one retained evaluation, forces removal of the first 36,
checks the affected route and withdrawal count, then re-admits the records
and revalidates the evidence in the sampler inside the timed batch.
The `indexed record native forced eviction` control constructs an
independent native gate per batch because deletion permanently retires
indices. It includes reading the 64 attested records, converting their
payloads to replay cases, admitting them, retiring the first 36 and
restoring the durable records. It verifies the surviving indices and
the route loss report. It runs no candidate decisions or expert calls.
This measures reconstruction as well as eviction, so timings are not
directly comparable to updating a persistent host gate.

The paired `indexed record payload forced eviction` control supplies
`retention.native.PayloadCase(convert)` when only payload bytes determine
the input and label. For indexed storage, `IndexedRecords.get_payloads`
uses the same ordered lookup, page budget, digest verification and
canonical decoding as `get_many`. The static `RecordCodec::Projection`
handler selects the output type at compile time. Full reads own the
type identifier and both numeric tokens. Payload and column reads
validate those fields in the encoded body and collect only payloads
in the ordered batch. Both projections check supersession membership.
Other backends pass each record's payload to the same converter. Callers
needing any metadata pass a record converter as usual.

Encoded replay into caller buffers, removal and pre-encoded append use
`ValidateOnly`, the static `Projection[void]` handler. The codec checks
that the payload contains an even number of lowercase hex digits before
invoking any projection, including custom handlers that ignore the payload.
`ValidateOnly` allocates no decoded payload. The codec checks every parent
and supersession membership directly in the encoded body. Projections
borrow the validated parent list (including quotes and commas) and the
unquoted supersession reference (empty when absent). `FullRecord` copies
these references per record and `GroupedPayloads` once per run. The layout scan records the
length of the producer's unescaped prefix. Projection handlers borrow
decoded UTF-8 bytes from the record for plain names and from temporary
storage for escaped names. A full record owns its own copy in both cases.
Encoded replay validates the entire page before writing any caller output.

The `indexed record sliced forced eviction` control uses
`PayloadSlices(slice(None), slice(None))` for the same input and label.
More generally, `PayloadSlices(slice(None, n), slice(n, None))` selects
a prefix and the remaining bytes. Bounds are nonnegative, stop is
exclusive and clipped to the payload, and stride must be one.
For indexed records, `IndexedPages::lookup_columns` verifies a bounded
page and packs both ranges in the same call. The static `PayloadSpan`
projection checks the entire payload and decodes only the contiguous
span from the earlier start to the later stop, clipped to each record.
This includes the gap between disjoint ranges. The page budget still
counts whole encoded records. Both columns must fit before
Elisa writes either set of cumulative offsets into the caller's buffers.
Equal ranges at equal offsets share the left column. Python checks
read access again on each resume. An empty replay takes ownership of
a single prepared page directly. Native readers borrow the packed bytes
and offsets. The first subsequent append makes the byte buffers writable
and separates any shared offsets before either column grows. The sliced
eviction control measures seven native calls per batch, including this
lookup, gate creation, evidence validation, admission, withdrawal,
eviction and replenishment.
Other stores use the converter on individual records. Empty ranges fail
before any route publishes new cases. Different pages may see different
commits, as with ordered reads.

For callback converters, the host completes the callbacks before admitting
cases. For each nonempty route, Elisa packs the input and label columns
with `Native::pack_retained`. When every input and label pair shares the
same immutable bytes object and the columns start at equal offsets, a
single call supplies both independently stored columns. Otherwise each
column is packed separately. Each call validates the column
length, nonempty rows and signed 64-bit cumulative offsets before writing
any offsets. The host appends both packed results and preserves the
record-to-case mapping. The CPU controls count the actual packing calls and charge
argument conversion, result copying and callbacks to the host.

Issuing and replaying a record-backed evaluation share one validator.
The host snapshots the key sequence and checks issuer trust, route
identity, duplicate keys, conflicts and case limits. It passes plain
strings directly to `IndexedPages::valid_text_evidence`. For string
subclasses it supplies the same encoded bytes as `value_digest`.
Native callers with packed 71-byte keys can use
`IndexedPages::valid_record_evidence`. Both static handlers use the same
canonical header for 71-byte keys. The text handler selects the header
per key by UTF-8 byte length, so mixed widths need no host packing pass.
Both paths validate the outcome alphabet before reserving a `dstr` for
the framed keys. They hash the ordered bytes and compare a fixed 71-byte
reference. Verified record reads use the same fixed buffer. Only callers
requesting an owned reference allocate a separate result.
Outcomes remain separate from the benchmark identity.
The fresh forced control counts one native validation and one sample
permutation per batch in addition to eviction and admission.

The two `indexed record fixed` controls prepare immutable inputs once.
`IndexedRecords.bind_append` packs the record bodies and references in
Elisa. Each invocation checks write permission and channel state, validates
the frame before publication, then checks each digest, record, dependency
and capacity against the live store in order. A later failure can leave
an admitted prefix. `SampledGate.bind_add` snapshots the claims and validates
the baseline once. It checks current issuer trust, conflicts and freshness
on every invocation. Rebind when inputs change.

The Python sampler bounds live route/record pairs across admissions.
Withdrawal releases those slots. A rejected batch leaves the pools and
seeded shuffle unchanged. Withdrawal retires each previously drawn reference for that route for the
gate's lifetime. Re-admission cannot make it fresh. The gate retains one
identifier per such pair, without its outcome or record body. Unused cases
can return through trusted admission.

For standalone raw pages, `PageBranches` opens one immutable indexed
snapshot. Use `try PageBranches::open_tree[fresh](...)` for independent
open sites, or supply a distinct named owner type when explicit type
annotations are needed. A fresh identity belongs to a source location.
Repeated execution of one site still needs runtime scope checks.
Trees, revisions, retained branches and
tips carry this type parameter without adding fields to the file format.
Both compilers check the owner of a tip against the tree at a qualified
read before code generation. The storage tests check the diagnostic and
verify that neither compiler emits an object for a mismatched pair.
The host keeps the path stable and assigns each live tree a distinct
nonzero scope, including trees opened with the same owner type.
A copied tip shares its ancestry. Writes append a revision and its bytes
without I/O. Reads walk ancestors newest first,
then consult the base. Dropping a tip leaves its revisions charged until
compaction or tree release. At a quiescent boundary the host passes
every live tip, including pins, pending transactions and continuations,
with a fresh, increasing scope. Use `retain_as[Previous, Current]` with
distinct owner types to prevent old tips from being used on the compacted
tree. For repeated compaction in a loop, `retain` keeps the owner type
and checks the runtime scope. Both forms mark parent chains
and copy each reachable revision once in insertion order, preserving
the original snapshot. The returned tips replace the inputs in order.
Omitted tips cannot be recovered. The host is responsible for complete
root enumeration. Byte and revision limits bound logical edits. Peak
compaction memory also includes the replacement buffers, one mapping
entry per old node, returned tips and allocator slack. This does not
reclaim durable file extents.

The host can publish a strictly increasing selection of edited keys in
one checkpoint. A stale base rejects the whole selection, with no implicit
merge or rebase. Old tips retain their original view. Scopes detect caller
mistakes and confer no authority. Channel zero and managed catalogs are
excluded. This primitive does not yet isolate planner state, expert
mutations or external effects.

The public `nca.memory.Store` opens a native named store. Its interactive
page operations use current committed data. All channels share a clock
and byte limit. Packed working-memory operations check the store identity
and clock inside the same locked directory read used for processing.
A later generation at the same clock is visible, including changes to
records or pins. Writes use that observed generation as the publication
predecessor. A concurrent update during staging conflicts. A changed clock
rejects the batch before it publishes data or fills read outputs. Run
`python benchmarks/episode_cpu.py --workloads "shared working memory"`
to check public packed steps and reads. Use one
working-memory writer per store. Closing the handle closes its dependent
record channels. For operations bound to a particular snapshot, pass an
`IndexedStore` directly to `WorkingMemory`.

The public `nca.memory.MemoryStore` and `nca.memory.record_store` create or reopen the
native named store and expose its default `IndexedRecords` channel. Build
`indexed_pages` first. Reopening requires the original shared capacity.
The path suffix does not select the backend. A missing kernel fails
explicitly. Use `nca.memory.sqlite.record_store` for legacy access,
including certification of schema 1 cursors. Migrate a version 4 database
to a separate indexed file before using the native factory. Use the
`MemoryBackend` protocol for clients supporting both implementations.

The default extension build excludes the SQLite comparison journal.
Build it separately with `python -m nca.native page_journal` before
running the legacy journal tests or comparison workloads. It links the
system SQLite library. Indexed working memory and records can run without
Python's SQLite module. The legacy `nca.memory.store.Store`,
`nca.memory.sqlite.MemoryStore` and SQLite migration tools still require it. Existing files are never converted implicitly
by `IndexedStore`.

For the SQLite journal, a host
provisions a version 4 store, then submits one or more frames through
`PageJournal.write` or `write_encoded`. The native writer opens one
connection per batch. `PageJournal.read_into` fills caller-owned buffers
with ranges and byte payloads from one committed snapshot. It opens a
query-only connection so the system SQLite library can reopen a WAL
store after other connections have closed. `PageJournal.read_cached_into`
reads point addresses and reuses payload spans already staged for the same
snapshot. Its least-recently-used directory is bounded by resident bytes
and entries and discarded after the read. Row or byte overflow leaves
both output buffers intact. The journal binding releases the GIL during
execution. Keep borrowed buffers unchanged until the call returns.

`WorkingMemory.advance_encoded` commits consecutive steps in one native
transaction. Each step supplies a pair of signed 64-bit byte lengths per
paged channel in registration order. Each value precedes its key in the
payload. A length of −1 indicates absence. Elisa assigns addresses from
the starting clock, expires unpinned pages at each step and checks the
starting clock under the writer lock. The host publishes the final clock,
expires notes and trims local history after commit. Use an open store at
its provisioned path and flush pending writes before submitting a batch.
The SQLite packed writers borrow input buffers and decode one frame at a
time. Each frame owns a temporary region for its channel, page and name
tables. SQLite copies bound values before that region is released.
Batch writes bypass the resident cache and access log. Individual steps
and decoded reads use Python for interactive cache management and
codecs, with persistence handled by the selected backend.

`WorkingMemory.read_encoded_into` accepts signed 64-bit pairs of paged
channel index and step in the same registration order. It reads at the
working clock, includes pending values and checks durable pins in the
same snapshot. Visible pages use the range reader's output format.
For consecutive steps, Elisa's `PageWindow::window_points` fills the
request buffer. `PageWindow::window_sizes` checks request indices, steps,
monotone byte ends and the final byte count before callers consume the
lengths. Discard the output on error, including missing rows.
`PageWindow::finish_window` checks the steps and remaining capacity of up
to two resident rows before it appends their bytes to that buffer.
The snapshot cache shares the remaining byte and entry budgets with
the interactive cache. The per-call entry limit may restrict it further.
Set `WorkingMemory(..., resident_entries=n)` to bound the number of
cached pages even with empty encodings. By default only configured byte
limits apply. Neither cap covers pending writes, policy metadata or
temporary buffers used to materialize bulk reads. The receipt counts pending reads and cache hits together.
These reads keep their own statistics and bypass interactive policy training.

For indexed working memory, `WorkingMemory.read_and_replay_into` accepts
the same buffers plus a sequence of byte budgets. One native call returns
the actual read receipt and a cold residency report in budget order. Each
simulation uses the remaining entry limit and the requested byte budget.
Pending values participate as ordinary pages in replay. Fixed handles
require the original receipt. Shared handles can follow newer commits at
the same clock. Both reject clock drift before publishing output. Legacy
SQLite journals support separate reads and replay only.

Numerical bounds rely on compiler, ABI and IEEE behavior stated in the relevant
chapters and source docstrings. Differential tests provide implementation
coverage; exact-real Lean theorems do not prove arbitrary compiled arithmetic.
Native kernels belonging only to an expert package live in that package.

## Test organization

Tests are grouped under `tests/` by subsystem: planner, runtime, objects,
decoding, evidence, learning, retention, memory, native support and the
interface native experts describe themselves through. The root
`test_layout.py` recursively checks core and test imports. Pytest's configured
paths preserve fixture-module names across groups, including stored test loader
entries. Run individual files by their grouped paths or run the complete suite
with the commands above.

## Learned transition proposals

| Theory | Proof | Implementation and differential check |
|---|---|---|
| §46.2 supported deterministic rollout | `NCA.supported_rollout` (`Planning/Transitions.lean`) | `planner/dynamics.py`; `tests/planner/test_dynamics.py` checks every partial support of a finite model and returned-plan execution/minimality. Supported correctness is an assumption. |
| §46.6 realizable unanimous rollout | `NCA.version_rollout_sound` | `learning/version_space.py`; `tests/learning/test_version_space.py` exhausts finite tables, including a missing-truth counterexample. |
| §46.13 absorbing starts | `NCA.absorbing_rollout` | Deterministic transition model; no claim that arbitrary environments have an absorbing state. |
| §46.28 refinement preserves rollouts | `NCA.refinement_preserves_rollout` | `learning/version_space.py` and `planner/dynamics.py`; `tests/learning/test_version_space.py` checks complete-search reach over all two-state deterministic worlds. |
| §46.35 separating projection signatures | `NCA.projection_model_identified` | External structural route compilation and `tests/test_transitions.py` exhaust two-field permutations; supplied representation and realizability remain assumptions. |
| §46.42 adaptive indistinguishability | `NCA.adaptive_trace_indistinguishable`, `NCA.unvisited_transition_alternative` | `tests/learning/test_version_space.py` checks adaptive selection in all two-state worlds; alternative worlds need not belong to a restricted hypothesis family. |
| §46.43 truthful disagreement refinement | `NCA.disagreement_refinement_progress` | `VersionSpace.choose_disagreement` and `refine`; exhaustive finite-family differential checks in `tests/learning/test_version_space.py`. |
| §46.45 supported goal coverage | `NCA.refinement_preserves_goal_coverage` | `tests/learning/test_version_space.py` exhausts finite-world goal reach under refinement; unbounded route existence and bounded planner execution are distinct. |
| §§46.39–46.41, 47 product versions and outcome partitions | `NCA.training_version_eq`, `NCA.training_version_count`, `NCA.output_partition_count`, `NCA.largest_output_partition`, `NCA.assembled_partition_count` (`Planning/Factorization.lean`) | `learning/product_version_space.py`; `tests/learning/test_product_version_space.py` compares filtering, refusals, refinement and ranking with explicit enumeration. Product closure, faithful equality and adequate predictor budgets are assumptions. |
| §48.1 identifying final-answer procedures | `NCA.universally_sound_refuses_ambiguity` (`Planning/Identification.lean`) | `learning/version_space.py`; `tests/learning/test_version_space.py` exhausts finite predictor families for unanimous answers and refusals. Family completeness remains an assumption. |
| §48.5 selective context backoff | `NCA.backoff_preserves_nonempty`, `NCA.unanimous_answer_correct` | External structural package tests compare backoff against exact-context proposals and check conflicting derivations; correctness requires the true output among considered candidates. |
| §49.2–49.3 one budget in doubling rounds | `NCA.capped_work_monotone`, `NCA.uniform_cap_minimax`, `NCA.doubling_rounds` | `learning/rounds.py`; `tests/learning/test_rounds.py` checks that spending at a completed round is the capped work, that the budget is never exceeded that an attempt stopping below its limit is dropped, and that `first_of` passes an unused share to the attempts still running. Free resumption is the caller's obligation. |
| §51 state machines from queries | `NCA.distinguished_prefixes_need_states`, `NCA.distinct_answers_need_states`, `NCA.differences_rebuild`, `NCA.counter_differences_follow_control` | `learning/state_machine.py`; `tests/learning/test_state_machine.py` checks minimal state counts on finite targets, early refusal of an unbounded count, a count learned from its differences and correct on longer sequences, a count declined where the empty sequence has no answer, shared answers, the query limit and refusals by the learned experts. The polynomial query bound is cited, not proved. |
| §52 teaching by takeover | `NCA.takeover_exposes_merged_histories`, `NCA.takeover_adds_a_state`, `NCA.separated_histories_bound`, `NCA.wrong_majority_halves`, `NCA.halving_corrections_bounded`, `NCA.candidates_with_helpers`, `NCA.judged_actions_are_right`, `NCA.conflicting_judgements_separate`, `NCA.popular_action_share`, `NCA.share_corrections_bounded` | `learning/takeover.py`; `tests/learning/test_takeover.py` checks that a teacher who answers any history needs at most one takeover per state, that demonstrations alone teach a rule on the histories that occur, that merging refuses unseen histories, that a rule choosing between helpers is taught as the choice, that a refusing helper explains nothing, that a late teacher still teaches when the latest actions are left unjudged, that a teacher who chooses freely is learned from its judgements where the strict rule fails, and the limits. The counting bound of §52.3 is proved for a majority learner; state merging is not shown to attain it. |
| §52.9 a teacher sometimes later than assumed | `NCA.believed_mark_outweighs` | `learning/apprentice.py`; `tests/learning/test_apprentice.py` checks that a punctual teacher is learned with the right number of states, that with one reaction in five a step late the wrong marks are not believed and the machine stays that size, and that believing every mark splits states under the same teacher. Convergence of the repeated judging is measured, not proved. |
| §52.10 unjudged steps | (rule, no theorem) | `learning/apprentice.py` (`taken_over` takes a missing shown action as unjudged); `tests/learning/test_apprentice.py` checks that an unshown step leaves its history without an answer |
| §52.11 reading more often than deciding | `NCA.steps_with_change_le_changes` (52.13; 52.14 not in Lean) | the core learner is rate-free; a domain's trainer reads every tick and holds its action between decisions |
| §52.12 judgements of uncertain time | (52.15 by definition, not in Lean) | a domain's trainer passes shown actions only at decision ticks and `None` between them, through §52.10 |
| §53 judgements across observations | `NCA.sufficient_set_consistent`, `NCA.consistent_of_subset_judgements`, `NCA.consistent_of_subset`, `NCA.steps_le_potential`, `NCA.weight_le_pow` (53.5; the Littlestone–Warmuth bound is cited) | `learning/relevance.py`; `tests/learning/test_relevance.py` checks that a judgement carries to observations agreeing on what matters, that a correct teacher of a choice among candidates stays within the bound of 53.4 and leaves only the sets that matter voting, that a teacher reversing one judgement in ten refutes every set while weighting with `keep` still votes correctly, that contexts find their own components, that a guess avoids bad majorities, and that a component whose values never recur does not cost the sets that predict their weight. Combining with state merging is not implemented. |
| §54 choosing what to look at | `NCA.disagreeing_probe_outside_view` | `learning/inquiry.py`; `tests/learning/inquiry/` checks that a learner starting with an empty view takes up the probes a target depends on among distractors and reads far fewer probes than the pool holds, that the price of a class keeps probes from being bought to split classes under a teacher no probe explains, and the limits. Probes that matter only together (54.5) are not searched for. The bound of 54.3 is not attained in practice and is not checked. |
| §54 the learner run against a world | (implementation of 54.1–54.3 and 54.8, growing plainly, by pairs (54.14) or by the coarsest probe, joining actions under turns, giving probes up (54.9) when the frames change, taking likenesses told apart by pivots (54.10), and counting only a shortlist exactly: every `Inquiry` option; not separately in Lean) | `native/learning/inquiry_loop.elisa.inc` (`InquiryLoop::run` asks `InquiryWorld` for offers and verdicts. The static handler `InquiryLoop::LibraryWorld` adapts these operations to `nca_world_v1` inside the native `inquire` export.), `learning/inquiry.py` (`World.inquire`); `benchmarks/learning/inquiry.py` is the live-judging control of `benchmarks/episode_cpu.py --workloads`; `tests/learning/inquiry/` checks against the world in `tests/learning/inquiry/inquiry_world.elisa` that the loop run in Elisa chooses, is judged and grows its view exactly as a coded `Inquiry` stepped from Python, for 20 seeds and settings, stops where the world ends and refuses a library with no world. Equivalence is a differential test; no refinement proof covers the Elisa loop |
| §54.6 probes placed by what the situation holds | (54.4 by counting, not in Lean) | `learning/anchors.py`; `tests/learning/test_anchors.py` checks that a value forming one solid block is found and a scattered one is not, the three kinds of reading, the size of the pool, and that a learner given every value as a candidate anchor takes up the offset from the one the target follows |
| §54.7 looking within a budget | (54.5 and 54.6 by counting, not in Lean) | `learning/gaze.py`; `tests/learning/test_gaze.py` checks that a block is found by scattering and then followed for a few readings a frame through a turn, that a frame is never read beyond its budget unless studied, that a value at two corners or running past the reach is given up, and that a glimpse answers anchored probes |
| §53.8 a set for each action | (53.1 to 53.5 applied to the judgements of one action) | `learning/relevance.py` (`apart`); `tests/learning/test_relevance.py` checks that two actions depending on different components are each learned from one component when kept apart. `learning/inquiry.py` always keeps actions apart and prices a view by the sum of each action's cheapest set; `tests/learning/inquiry/` checks that three actions depending on three probes are learned with sets of one |
| §53.9 sets that predict seldom | `NCA.fewer_contradictions_can_be_a_greater_share_wrong`, `NCA.odds_rise_and_fall`, `NCA.greater_odds_prevail` (the sum over independent sets is cited, Nitzan and Paroush 1982) | `learning/relevance.py` (`odds`), passed on by `learning/inquiry.py`; `tests/learning/test_relevance.py` checks that a component often right outweighs one seldom contradicted, which the count of contradictions gets the other way, and that a set with no record has no say |
| §54.8 actions that are one action turned | (54.7 from `NCA.sufficient_set_consistent`, not separately in Lean) | `learning/inquiry.py` (`turns`, `frames`), the joining searched in `native/learning/turn_alignment.elisa.inc` (`TurnAlignment::aligned`, export `turn_alignment`), `learning/anchors.py` (`turns`); `test_native_alignment_joins_actions_as_the_numpy_search` checks it against the earlier NumPy search on 30 cases; `tests/learning/inquiry/` checks that four actions each depending on its own probe, the probes one cycle of a turn, are joined under the right turns and taught together with a quarter of the judgements, that actions with unlike targets stay apart, and that joins held steadily (`steady`, off unless asked for) change at most half as often under a teacher who reverses one judgement in five; `tests/learning/test_anchors.py` checks that the turns of a pool are its eight axis maps and carry offsets and bearings rightly |
| §54.9 giving probes up | (54.8 by definition, not in Lean) | `learning/inquiry.py` (`sheds`, off unless asked for), the search in `native/learning/probe_costs.elisa.inc` (`ProbeCosts::shed`, export `view_shed`); `test_native_shedding_keeps_what_the_numpy_search_keeps` checks it against the earlier NumPy search on 30 cases; `tests/learning/inquiry/` checks that a learner that sheds ends with the one probe its joined actions share where one that does not keeps a probe bought before they were joined |
| §52.13 a part that errs where it is used | `NCA.certificate_does_not_travel`, `NCA.erring_part_is_not_the_choice`, `NCA.amended_parts_keep_the_rule` (choosing the reading with the fewest states is a rule, not in Lean) | `learning/amending.py` (`Amendable`, `teach_amendable`); `tests/learning/test_amending.py` checks that a part taught on short episodes and used on longer ones is shown the teacher's action where it errs, so that the machine taught is the one state that delegates to it where the same part left as it is needs more, that the part as installed is unchanged, that with no amendable part the teaching is that of `takeover.teach`, and that a learner taught before is taught on with what it was shown |
| §54.10 situations that are alike turned | (54.9 from the group property and `NCA.sufficient_set_consistent`, not separately in Lean) | `learning/inquiry.py` (`alike`, `same`, `pivot`; the likeness test and the pivot search in `native/learning/turn_alignment.elisa.inc` (`TurnAlignment::likenesses`, `TurnAlignment::pivot`, exports `turn_likenesses`, `turn_pivot`), checked against the earlier Python searches on 30 cases each by `test_native_likenesses_are_those_of_the_numpy_search` and `test_native_pivots_are_those_of_the_python_search`; off unless asked for); `tests/learning/inquiry/` checks that a target reading two probes in either order is taught in at most two thirds of the takeovers once the turn that swaps them is taken for a likeness, that a situation and its image are then observed alike, that the likeness and pivot are saved, that a turn that changes the verdict is not taken, and that of two actions with opposed targets, held apart under the one test for joins and likenesses, only the one a turn preserves takes it |
| §54.11 looking for a block whose side is known | `NCA.run_holds_multiple` (one axis; the product over axes and the lower bound by counting, not in Lean) | `learning/gaze.py` (`sides`); `tests/learning/test_gaze.py` checks that a block of side three that jumps anywhere in a square of side 32 is found in the frame it jumps in within the rings, the marked positions and the walk to its corner, and that a block grown smaller than its measured side is found again once a pass over the marked positions has missed it |
| §54.12 where a block has been | (54.11 by definition and divisibility, not in Lean) | `learning/gaze.py` (`strides`); `tests/learning/test_gaze.py` checks that a block seen only at every fourth position is found, wherever it jumps among them, within the rings and the 64 positions that stride marks, and that one appearing off its stride is found in the same frame on the positions of its side, the stride then made finer |
| §54.13 a scene moved as a whole | `NCA.anchored_reading_moved`, `NCA.bearing_moved` (that a moved block is a block, by definition, not in Lean) | `learning/anchors.py`; `tests/learning/test_anchors.py` checks that every probe of a pool reads the same in a scene and in that scene moved |
| §54.14 probes taken up together | `NCA.both_true_needs_both` (that the cost does not fall, by the count of 54.4, not in Lean) | `learning/inquiry.py` (`pairs`), run with the growth loop, `coarsest` and the shortlist in `native/learning/view_growth.elisa.inc` (`ViewGrowth::grown_by`, `ViewGrowth::offered`, export `view_growth_by`), the pivot shortlist by `TurnAlignment::ranked` (export `pivot_candidates`); `test_native_growth_with_a_shortlist_is_the_python_loop` checks the shortlist against the earlier Python loop; `test_native_growth_takes_pairs_and_the_coarsest_probe_as_the_python_loop` checks the views against the Python loop on 40 cases; `tests/learning/inquiry/` checks that a target bad only where two probes both read true is not taken up one probe at a time and is with two together |
| §55 relations between what is read | `NCA.sameness_open_outside_shown`, `NCA.sameness_renamed`, `NCA.order_rescaled`, `NCA.same_step_of_steps_fixes`, `NCA.storey_below_does_not_tell` | `learning/relations.py`; `tests/learning/test_relations.py` checks the readings of values, sameness, order and steps, that the pool does not grow with the values, that sameness taught on four values holds on values never shown where a learner of values casts no vote, that order taught on small values holds on large ones, that a step that repeats is found among relations between relations, that the same step between pairs standing alike, taught on a grid of two by two, holds on one of three by three (`analogies`), and that a rule one storey above the pool is taught through the lift of a held probe and not without it (`lifted`); `melds` reads whether the last set of a line is made of its first two in each of the five ways that turn on both, and `turns` whether two pairs of sets of places are turned alike on a ring (55.19, 55.20), which the same test file checks |
| §56 looking ahead | `NCA.lasts_shorter`, `NCA.lasts_of_fewer_ruled` | `learning/foresight.py` (`lasts`, `furthest`); `tests/learning/test_foresight.py` checks that an action into a dead end lasts as long as the dead end and is set aside once the depth exceeds it, that an action ruled out does not last, and that an action whose sequel is unknown is not held back |
| §57 wholes judged by their parts | `NCA.whole_exchanged`, `NCA.takeover_blames_differing`, `NCA.bad_part_shows_unmet` (the ranking of the differing parts is a rule, not in Lean) | `learning/wholes.py` (`Whole`); `tests/learning/test_wholes.py` checks that takeovers in which only one part is ever offered wrongly teach the judgement of every part, of a part never shown and of several wrong parts at once, and that a part the proposal shares with the teacher's choice is recorded good and not bad, and one it has alone is not judged, and that where a wrong whole differs from the right one in every part only the parts showing what no good part has shown are judged bad (`Inquiry.unmet`) |
| §58 the same under a renaming | `NCA.counting_joins_does_not_tell`, `NCA.renaming_keeps_descriptions`, `NCA.renamed_structures_described_alike` | `learning/correspondence.py`; `tests/learning/test_correspondence.py` checks that a structure renamed is found the same with a pairing that keeps marks and joins, that a ring of six and two rings of three are described alike and found not the same, that the search agrees with trying every pairing on structures of six parts, and that marks keep structures apart; `readings` and `may_be_alike` say whether two structures are the same under some settling of what their reading left in doubt (58.4) |
| §59 relations found, not given | `NCA.written_relations_are_composed`, `NCA.name_paid_bounds_chance`, `NCA.moved_relation_reads_moved` | `learning/relations.py`: `found` composes relations from values and steps and keeps those that tell more of the verdicts than their names cost, dividing the judgements by each; `moved` offers each wherever the given moves say places stand alike; `tests/learning/test_relations.py` checks that a rule held by the judged cases is found, that nothing is found in verdicts dealt by chance, and that a moved relation reads the moved situation alike |
| §60 a situation completed from itself | `NCA.right_candidate_keeps_what_the_rule_keeps`, `NCA.wrong_candidate_breaks_what_turns_on_the_last`, `NCA.two_lines_can_leave_it_open`, `NCA.what_turns_on_the_last_is_kept_by_the_right_alone`, `NCA.later_chooser_decides_only_where_earlier_is_level`, `NCA.across_the_rule_lines_need_not_agree` (60.6 is applied by a caller: `kept` on the whole lines of each way), `NCA.line_completed_by_completing_its_steps`, `NCA.steps_of_steps_alike_complete_the_line`, `NCA.line_alike_at_a_stride_is_completed_from_a_stride_back`, `NCA.rates_alike_at_a_stride_complete_the_line`, `NCA.lines_read_backwards_agree_where_they_agreed`, `NCA.cuts_of_nine_slots_in_threes` | `learning/relations.py`: `cuts` gives every way a bare set of slots is cut into lines of one length with the asked slot last, for a caller to score with `kept` (60.9), and `tests/learning/test_relations.py` checks that each is given once; `continued` gives what follows one line of values by the steps of its steps, in the ways of stepping it is handed, each handed the step's place, and with the lines of steps alike at a stride up to the one it is handed; `tests/learning/test_relations.py` checks lines of the first three degrees, a line multiplied and added to, that the shallowest agreeing line decides, and lines alike at strides of two and three and by rates taken over the place. `learning/wholes.py`: `InTurn` hears choosers in turn, a later one deciding only among the candidates the earlier hold level; `tests/learning/test_wholes.py` checks that order. `learning/relations.py`: `told` gives the readings of one line of slots, grouped by how far they fix the last slot, and `kept` counts group by group those the whole lines agree on and the last line keeps, with no judgement recorded; `tests/learning/test_relations.py` checks that a line stepping as the lines above it, a line holding their values, and a set made as theirs are made are each chosen among the completions offered, for lines of two, three and four slots, and that a sum is chosen where counting every reading alike chooses otherwise |
| §61 how many experts, and how large | `NCA.shared_expert_pays`, `NCA.expert_used_once_saves_nothing`, `NCA.larger_search_bounded_below`, `NCA.balanced_search_attains`, `NCA.tasks_told_apart_by_routes` | `granularity.py`: `saved` is what one expert saves over a copy held by each user, `gathered` makes one expert of the parts with the same users and keeps those that pay at the address of the experts kept, `balanced` gives the size of expert and length of route at which finding either by trial costs alike, and `searched` the trials of a given split; `tests/test_granularity.py` checks the threshold of twice the address, the balance against every other split, the split with fewest trials, and a library gathered from parts with shared, lone and small parts |
| §62 answers composed along a chain | `NCA.moves_agreeing_where_visited_agree`, `NCA.answers_serve_as_states`, `NCA.side_of_a_sum_is_not_carried` | `learning/state_machine.py`: `composed` searches a machine whose states are the answers themselves, right on every paid sequence and on no refused one, and leaves a move no paid sequence met unknown; `tests/learning/test_state_machine.py` checks that a parity taught on sequences of one and two symbols holds on sequences of nine, that an answer which absorbs is composed and an unmet move raises, that a refused answer changes the machine, and that nothing is composed for the side of a sum. `learning/relations.py`: `between` gives the words of the statements that join two names, the fewest statements first, and `tests/learning/test_relations.py` checks them with and without a ring |
| §63 places of ports and a rule read round a place | `NCA.three_ports_place_the_rest`, `NCA.paid_alike_where_read_alike`, `NCA.a_rule_by_port_is_open_where_unpaid` | None in the core: a learner of this kind is an expert package's. The core supplies nothing a port or a place is named by |
| §64 working memory | `NCA.held_iff_age`, `NCA.held_mono`, `NCA.held_together`, `NCA.kept_in_time`, `NCA.gone_when_unkept`, `NCA.kept_is_available`, `NCA.slotted_iff_few_since`, `NCA.slotted_mono`, `NCA.keptAtRandom_even`, `NCA.ranked_refused`, `NCA.ranked_replaced`, `NCA.ranked_gone_below` | `memory/working.py` (`WorkingMemory`): channels named and sized by the host over one count of steps, read back by step or by age, pinned, and kept from into a `MemoryBackend` by a record the caller makes; `tests/memory/test_working.py` checks each proposition against the holding step by step over every capacity and age up to a bound, that a second entry at one step and a capacity below one are refused, that an age the capacity does not serve is refused before it is looked up, that a pinned entry outlives its channel's holding and a released one does not, that a channel opened at a later step (`open`, for an expert that holds something of its own) holds as one there from the first and leaves the others as they were, and that an entry kept in a store is recalled from it after the channel let it go. 64.7 and 64.8 are about which entries a reader pins, which the core leaves to the reader: no core code keeps at random or by rank, and the propositions are checked where a reader does. The Python holding is not differentially linked to `held`; what an entry is, how it is encoded and how much it costs to hold are the host's |
| §64.9 addressed history | `NCA.memory_recall_after_writes` proves preservation at a known address across any finite insert sequence | `WorkingMemory` accepts `None` for a channel that retains all of its writes in process memory, and `notes=None` removes the scratchpad note-count limit. A text sensor may write strings as opaque channel entries. The host or an expert can save the channel and step in a note and read by address without expanding its current input. The theorem models immutable address insertion. `tests/memory/test_working.py` separately checks that the Python thinking loop reads old text through the scratchpad with a one-entry request channel and a fixed thinking budget as the holding grows. |
| §65 experiments that tell rules apart | `NCA.narrowed_keeps_truth`, `NCA.one_left_is_truth`, `NCA.tests_needed` (65.4 is a remark, not in Lean) | `evidence/experiments.py`: `fitting` keeps the rules agreeing with the tests made and `splitting` chooses the test whose largest part is smallest; the rules, tests and outcomes are the caller's; `tests/evidence/test_experiments.py` checks that the true rule is kept, that one left is it, and that a rule never met leaves none |
| §53.6 comparisons | (53.6 by definition, not in Lean) | not implemented: recording takeovers as comparisons was measured on Tetris in the research diary and did not meet its preregistered bar |
| §53.7 ordered components | `NCA.fewer_contradictions_weigh_more` (53.8; 53.7 by definition) | `learning/relevance.py` (`ordered`, `prefer`, `direction`, the second step of `choose`); `tests/learning/test_relevance.py` checks that a teacher who takes the largest acceptable value is learned with a quarter of the takeovers needed when the values are symbols, and that the direction found is the teacher's |
| §66 a trunk of blocks never taught twice | `NCA.expertOutput_congr`, `NCA.added_block_preserves`, `NCA.added_blocks_preserve`, `NCA.removed_unread_preserves`, `NCA.removed_read_fails`, `NCA.chosen_not_worse`, `NCA.chosen_least` | `memory/blocks.py` (`BlockLibrary`, `choose`): blocks named by the host, written and read back by functions it supplies, loaded when read with at most a stated number held, never overwritten, and taken away only when no registered expert reads them; `tests/memory/test_blocks.py` checks that a reading is unchanged after forty additions and a reopening, that a name keeps its block, that only the blocks read are loaded, that a read block cannot be taken away and an unread one can, and that the chosen reading has the least loss. What the library records is appended to a log, so that an addition costs the same in a large library as in a small one; `most_read` gives the blocks most experts read, `KeyIndex` the names whose keys are nearest a query from a file read in place, and `PartStore` holds parts that change, written back whole, with a stated number in memory; each is tested after reopening. `shortlist` gives the blocks nearest a key and the most read, a number set by the caller and not by the library's size, and `admit` keeps a new expert's reading of least held-back loss, adds its block and records what it reads. `join` is the whole making of a new expert from teaching the host supplies: a block of its own is taught, each block offered is tried alone, the best few are read beside a second new block, and the reading kept is admitted; its test checks which teachings are asked for, that the reading of least loss is kept, and that an earlier expert's reading is unchanged. The Python library is not differentially linked to `expertOutput`; the model takes a block to be a function of its input alone, which a block with normalising layers is only once their running figures are fixed, and that is the host's to ensure |
| §67 sub-goals counted from paid trials | `NCA.trial_gives_way`, `NCA.least_le_trial`, `NCA.reached_is_least`, `NCA.falls_iff_begins_shortest`, `NCA.marked_iff_begins_shortest`, `NCA.stays_iff_leaves_shortest`, `NCA.long_trial_holds_wasted`, `NCA.shares_halve` | None in the core: a learner that counts is an expert package's. The core names no state, press or payment of any task |
| §72.7 conditional payment within two actions | `NCA.continuation_value_bounds`, `NCA.continuation_pruned` | An optional external choices expert fits terminal and continuation outcomes. After a requested finer look it expands eligible successor predictions and keeps the risk decision's timing. |
| §73.3–73.4 retaining evidence for later choices | `NCA.which_kept_tells`, `NCA.changed_is_needed` | The external choices package provides a one-slot concept for two alternatives. It learns the value of retaining a candidate from observed outcomes, then supplies a probability for each choice through `thinking.think`. The host supplies candidate and query features. An optional observation-conditioned concept proposes a kernel request for the query key. The estimated success of a sampled read determines whether to propose it. A separate external concept caches associations between discovered choices and invalidates them when observed keys change. |
| §76 putting out or thinking on | `NCA.rule_risks_least`, `NCA.least_risk_le`, `NCA.share_le_iff`, `NCA.read_risks_cost_little`, `NCA.threshold_costs_little`, `NCA.paid_le_best`, `NCA.out_where_best_paid`, `NCA.never_out_unpaid`, `NCA.out_more_pays`, `NCA.cost_le_all`, `NCA.share_rises`, `NCA.shares_rise_alike`, `NCA.largest_overrates`, `NCA.unsure_costs_less`, `NCA.sure_costs_little`, `NCA.settled_costs_little`, `NCA.charged_tie_puts_out`, `NCA.charge_costs_little`, `NCA.still_worth_within`, `NCA.held_to_last_puts_out`, `NCA.taking_the_larger_is_best`, `NCA.dearer_worth_no_more`, `NCA.mean_had_no_more`, `NCA.dearer_has_no_more`, `NCA.dearer_puts_out`, `NCA.try_costs_charge`, `NCA.tries_cost_at_most`, `NCA.more_askings_have_no_less`, `NCA.one_dearer_has_no_more`, `NCA.right_chance_does_not_drift`, `NCA.too_sure_falls`, `NCA.too_modest_rises`, `NCA.asked_from_the_standing_names_fairly`, `NCA.counted_where_asked_is_a_half`, `NCA.named_change_is_the_gap`, `NCA.price_takes_its_share`, `NCA.kept_by_a_price_is_best_within`, `NCA.right_promise_does_not_drift`, `NCA.best_of_counts_flatters`, `NCA.pulled_share_lies_between`, `NCA.ended_share_is_a_charge`, `NCA.thought_pays_where_gain_exceeds_hazard`, `NCA.asking_once_more_has_no_less`, `NCA.back_to_where_it_stood_ties`, `NCA.holding_to_the_plainer_loses_the_gap`, `NCA.tries_to_the_root_are_a_falling_share`, `NCA.told_apart_by_turns`, `NCA.turns_need_fewer_than_the_root`, `NCA.left_once_the_error_is_small`, `NCA.sorted_apart_has_no_less` (76.6 rests on `NCA.held_iff_age` and §20; 76.8 and 76.9 say what a learner outside the core should read and teach, and the frame asks only for a chance for each hypothesis; 76.10 is met in the frame by thresholds that turn on how many concepts have been asked and by a concept saying the step is settled; 76.11 is met outside the core by what a learner teaches going on to be worth; 76.12 is used by no learner at present, since one held to it pressed at once on a look taken where waiting was right; 76.24 is met outside the core, by a learner that gives whole inquiries by turns to the plain choice and to a dearer asking, while the core's `Learning` keeps the pace of 76.23; 76.25 is met outside the core, by a learner that sorts a reader's steps by taught readings of what follows an asking and the plain choice and keeps the unsorted count beneath for where a sort is still undecided; the core's places are whatever a host makes them) | `thinking.py`: `think` asks the host's concepts in turn, sums the step up after each as the best hypothesis, its chance and the two risks, and takes the hypothesis where `decides` says so under thresholds that may turn on how the step stands; a hypothesis is whatever the host makes it, and one that is an asking of the kernel is served through `through`, noted for the step and thought over again, a bounded number of times. The kernel adapter limits each request to the remaining finite thinking allowance and its own cost cap; an incomplete route charges its executed prefix. `thinking` is `think` for an expert the kernel is itself running: it yields each asking taken to whoever runs the expert and notes what is sent back. The package `asking/` (`record.py`, `readings.py`, `unsure.py`) holds what §76.13 to §76.23 add. For §76.13, `Askings` records for a place, a band of the best chance and an asking how often it led to which later place and band; `Worth` reads from the record, from the last places backwards, what each asking is worth under a charge; `Unsure` is the concept that gives an inquiry's answers and, as one more hypothesis, the open asking worth most with that worth as its chance, so the rule itself answers or asks and a dearer charge asks less. For §76.14, `Learning` holds a record that grows and a number of tries: given one in place of a worth, `Unsure` records each asking served with how the inquiry stood before it and after, and offers an asking recorded fewer than that many times at its place and band with the chance one, so it is made; the worth is that of the record as it stands. For §76.15, a `Worth` or a `Learning` takes one charge for every asking or each asking's own, so askings that different experts serve at different costs are hypotheses of the one rule and the inquiry is held by the host, outside every expert. For §76.16, `Sureness` keeps for each asking served the stated chance of the answer held before and after and gives the power nearest one under which their drift is within a stated number of its standard errors of nought, with no word on what was right; a `Learning` holding one values its record by the chances so read (`Worth(..., read=)`), and `Unsure` gives the answers at those chances while the record stays keyed by the chances as stated. For §76.17, an inquiry may say what each source said (`Standing.said`), and `Trust` makes the chances from it, each source at a weight that begins where the host says, at nought for trusting nobody; `Unsure` given one keeps the answer of the source that names what was right with the standing it was asked at, or with every standing passed where the trust's coin chose the inquiry, and the weights are fitted to those names by likelihood. `Trust` packs each name as it is kept and fits natively: the episodes kernel's `fit_trust` (`native/asking/trust.elisa.inc`) takes Newton steps on the pulled likelihood, solving each with Elisa Learn's `Linear` Cholesky factor, and `tests/native/test_native_trust.py` checks it against the dense NumPy fit it replaced. For §76.18, a `Learning` given a limit for an asking keeps a price for it, moved after each inquiry by a step times the askings made less the limit and never below nought, and each asking may have its own number of tries; `Worth(..., price=)` weighs the asking at charge and price (`of`) and reckons what is had at the charges alone along the askings so taken (`had`). For §76.19, `Promise` keeps what each inquiry was promised at its first place against what its last place held with the charges off, and gives a promise less the mean of that; `Unsure` given one keeps it, leaving out an inquiry in which an asking was tried or which the coin chose. For §76.20, `Askings.judged` keeps for a place and band how many answers given there were judged and what they were paid, `Worth.answer` is that share pulled toward the chance and is what the recursion starts from at that place, and `Unsure.judged` is how a host says what the answer given came to. For §76.21, `Unsure.over` records an inquiry that ended while an asking was being served as led to the place `OVER` with what was had, so the worth of an asking falls by the share of times it came too late. For §76.22, `Worth` no longer works backwards from last places: it starts every place at its answers' values and sweeps the step of §76.13 until nothing moves, so a record in which an asking leads back to the place it came from is valued too, at the least solution, and an asking the record values no higher than answering in its band is never worth more than the answer at the chance in hand. For §76.23, `Worth(..., told=z)` keeps the squared standard error of each asking's worth, from the scatter of what was had where it led pulled toward the widest scatter there is, and `Worth.offer` walks the answer and the open askings in the host's order, leaving the one held only for one worth more by over `z` standard errors of the difference; `Unsure` sets beside the answers what `offer` gives, and a `Learning` given `told` tries each asking on until its count at a standing is the square root of the visits there (`Askings.visits`). What a place, an asking or an inquiry stands for is the host's: an inquiry says how it stands (`Standing`) and takes what an asking gave. `think(..., passes=n)` can revisit the same input with accumulated evidence and a shared step budget. `Thresholds.ratio_bound` selects the minimum of §76.2 or the maximum printed in the diagram. The external choices learner fits early confidence and risk-ratio bounds from matched reward and fine-read counts (`concepts.fit_thresholds`). Its visual gate selects the active reader’s threshold at each step (`Thinker.calibrate_output`). `memory/working.py` (`Scratchpad`): notes by name, each held until written again, dropped or as old as its life. `tests/runtime/test_thinking.py` checks the rule against the smaller risk over a grid, the cost of misread risks and of a threshold below one, that a sure cheap concept spares a dear one, that an asking is served by a kernel and bounded, and that what is out of range is refused; `tests/runtime/test_asking.py` checks an asking's worth by hand, that a dearer charge is worth no more and answers wherever a cheaper one did, that asking by worth is paid no less than any fixed number of askings on fresh trials, that a record begun empty and kept by its own askings comes to pay what the record of every asking pays, that one asker over a further reading and a dearer close reading, each served by its own expert in one kernel, is paid no less than an asker over either alone and asks for the close reading less as its charge is raised, that an inquiry stating its chances too sure or too modest finds the power from its own askings and comes to state them right, that a trust begun at nothing is learned from the dear answers the rule itself asks for and a coin's names are kept for every standing passed, that an asking given a limit is made about that often by a price that rose from nought and is promised at its charge, that a promise from a thin record given less its own drift is what fresh inquiries are paid, and that an expert run by a kernel decides through `thinking` as `think` does with the kernel in hand; `tests/runtime/test_asking_in_time.py` checks that an asking whose answers flatter is found out by what the answers given were paid, and that one asker, charged nothing, answers at once in a world where a further reading mostly ends the inquiry and asks on in one where it never does, and that askings which lead back are worth the least amount that solves them, rising with the sweeps allowed, with one that shows nothing new never above the answer, and that of two askings worth the same the dearer is taken as a coin falls by the larger count and seldom where it must be told apart, while one worth more is found as the counts grow; `tests/memory/test_working.py` checks a note's life at every age and the pad's capacity |
| §77 teaching on as lessons grow | `NCA.weights_append`, `NCA.old_teachings_fade`, `NCA.warm_keeps_all`, `NCA.fade_in_lessons`, `NCA.factor_on_every_layer` | None in the core: a learner taught on as its lessons grow is an expert package's |
| §78 a reading repeated | `NCA.repeats_reach`, `NCA.stood_still_stays` | None in the core: a reader that repeats a reading over places is an expert package's |
| §79 readers given whole plays | `NCA.untaught_keeps_reading`, `NCA.rescaled_nests_rates`, `NCA.counts_grow`, `NCA.shared_count_starves` | None in the core: a learner of several readers and a gate is an expert package's |
| §80 a reading by which things recur | `NCA.newness_unmoved`, `NCA.seen_before_is_not_new`, `NCA.same_place_moves` | None in the core: cutting a frame into things, their likeness and the part that reads them are an expert package's; 80.4 rests on `NCA.rescaled_nests_rates` |
| §81 a skill passed along a chain | `NCA.passed_on_error_bounded`, `NCA.first_shortfall_fades`, `NCA.pupil_no_worse`, `NCA.nothing_recovered_grows` | `nca.learning.passing`: `teach_to_count` keeps the lessons of paid runs until a count is met (81.3), `Chain` teaches each learner by the one before, `Cost`, `teaching_gain` and `carry_on` keep the account of 81.4; the learner, its runs and its lessons are an expert package's |
| §82 rules learned by parts and exchanged | `NCA.parts_no_more_than_wholes`, `NCA.taken_part_right_on_held`, `NCA.challenges_bounded`, `NCA.unmet_not_mended`, `NCA.unmet_values_need_as_many_cases`, `NCA.amended_right_on_held`, `NCA.shared_rule_shown_sooner`, `NCA.belief_follows_record`, `NCA.shared_credit_is_one`, `NCA.more_believed_larger_share`, `NCA.taken_by_place_right_on_held`, `NCA.borne_out_less_believed_less`, `NCA.borne_out_as_most_unchanged`, `NCA.unseen_place_passes_belief`, `NCA.seen_place_draws_belief`, `NCA.taken_alone_no_worse`, `NCA.record_within_table_separates`, `NCA.place_votes_one`, `NCA.vote_unchanged_by_more_of_the_same`, `NCA.trust_sets_distance_from_guess`, `NCA.belief_anywhere_between`, `NCA.fitted_trust_no_worse`, `NCA.uncredited_part_keeps_start`, `NCA.credited_part_shares_more`, `NCA.part_share_floor`, `NCA.sign_apart_leaves_belief`, `NCA.sign_with_part_raises_belief`, `NCA.sign_weight_bounded`, `NCA.sign_that_decides_nothing_counts_nothing`, `NCA.held_case_multiplies`, `NCA.held_lead_overcome`, `NCA.held_part_foretold_better`, `NCA.added_credit_keeps_lead`, `NCA.sign_factor_between`, `NCA.sign_holding_nothing_leans`, `NCA.hold_chance_rises_with_evidence`, `NCA.share_found_is_a_chance`, `NCA.counted_under_context_free_of_belief`, `NCA.expert_shares_sum_to_its_belief`, `NCA.offered_for_every_answer_favours_none`, `NCA.expert_credited_by_share_on_the_answer`, `NCA.lone_part_belief_is_its_chance`, `NCA.sure_part_share_free_of_its_belief`, `NCA.belief_over_shared_part_unbounded`, `NCA.rival_shrinks_by_its_rate`, `NCA.rival_after_rounds`, `NCA.no_number_of_rounds_is_enough`, `NCA.settled_rounds_leave_little`, `NCA.rival_keeps_its_start`, `NCA.round_foretells_better`, `NCA.untold_apart_stays` | `nca.learning.exchange`: `ByParts` fits a rule for each place of an answer and one of whole answers and answers by the parts where they ask no more (82.1), `offer` takes a peer's `Part` only if it is right on all that is held, and then the one with most cases behind it, and gives back the cases it failed on (82.2), `challenged` and `exchange` send refused parts back until nothing is sent, every learner's part or, with `leading`, one part a place (82.3), `tell_apart` and `least_met` name what to ask of the world (82.5), a taken part that a later case contradicts is `Amended` (82.6), `Kept` holds rules that recur and gives the first that is right on a place's cases (82.7), `believed` and `offer` with `by` keep each peer's record and count its parts by it (82.8), `Proposed` learns how much each proposed way is believed by sharing a case's credit among the ways that wrote its value, and takes a peer's table place by place under the same check (82.9, 82.10), and with `chance` believes a way less at first for each time fewer the case at hand bore it out (82.11), and with `wider` draws belief at a place towards each wider place it lies in before anywhere (82.12), and `take` first judges a place's rows standing alone on the cases held there, and takes nothing of a table that failed at more of the judged places than it stood at (82.13), and with `trust` gives every place one vote anywhere and, given several trusts, keeps the one under which each group of places is best foretold by the others (82.14), and with `parts` believes a way at first by the credit of its parts (82.15); `nca.learning.signs.Signed` learns from cases and their answers which parts of a way go with which signs of a case, a part believed by its share times each shown sign's factor (82.16), the factor raised to how much the sign decides in the part's slot (82.17), or, where the sign holds one part of the slot in every case showing it, by the part's share times how much likelier it made each such answer in turn (82.18), the two mixed by the chance that the sign holds, with credit shared under leaning alone so that no hold is judged by beliefs it shaped (82.19), the hold chosen among several by what foretells cases set aside, the middle kept unless another is better by more than a standard error, and the first chance of holding taken on request as the share of signs found to hold (82.20), and a part given a context by `under` counted among the right ways of that context whatever the belief in them (82.21), and the ways of a case that share their leading parts believed together what those parts are, shared among them by their other parts, in sharing credit, in what a held part foretold and in answering, a part that does not lead being judged by the belief on the right ways were it sure (82.22), and a round of sharing past the first kept only where the answers of the cases held are foretold better for it (82.23); taking an answer apart, fitting a rule and counting its questions are an expert package's |
| §83 which experts to ask | `NCA.unfitting_changes_nothing`, `NCA.installing_keeps_order`, `NCA.shortlist_gains_only_newest`, `NCA.shortlisted_if_few_score_more`, `NCA.some_confirms_iff`, `NCA.only_confirmer_found`, `NCA.mistakes_bounded` | `choosing/`; `tests/runtime/test_choosing.py` checks over random keys with many ties that installing an expert moves the others one place at most and that a shortlist gains only the new one, that every order finds the only expert that confirms at a cost of its place in the order, and that an expert which always confirms is passed over once it has failed. Lean's order inserts by score; the code sorts stably, and `NCA.native_order_is_asking_order` shows that the native chooser's heap order, higher chance per cost and then the earlier installed, is the same order. `tests/native/test_native_choosing.py` checks the native chooser against the Python one. 83.4 and 83.5 have no implementation. The learned description is external (`nca-recogniser`) and meets the assumptions of 83.6 only as far as it is measured to. |
| §84 routers that call routers | `NCA.asked_before_is_likelier`, `NCA.asked_over_levels`, `NCA.likelier_for_its_cost_first` | `choosing/` (`Router`, `Choice`, `Chain`, and `NativeChooser` for native routers); `tests/native/test_native_choosing.py` checks the native search against `Choice`; `tests/runtime/test_choosing.py` checks the level bound on uniform-depth trees and a counterexample to using only target depth on uneven trees. It also checks that a wrong branch is left when something else is likelier, that routers leading to one another ask nothing twice, and that the likelier for its cost comes first. Lean's search is over a list of what waits; the code keeps a heap of branches. The stopping rule of 84.5 has no implementation: the thinking loop's budget ends a search. |
| §64.10 one address wherever an entry lies | `NCA.Paged.read_after_moving_out`, `NCA.Paged.read_after_fetching`, `NCA.Paged.read_after_paging`, `NCA.Paged.moved_out_differs_from_forgotten`, `NCA.Paged.read_after_write` (`Execution/Paged.lean`) | `memory/working.py`, `memory/store.py`; `tests/memory/test_paging.py` compares a paged channel with one held in RAM over random reads, pins and releases at every retention limit and four resident budgets, and checks the budget, reopening, keys, the shared byte limit and the access log. Lean's store is a map; SQLite's faithfulness and crash recovery are assumed. |
| §64.10 durable journal accounting | `NCA.chargePageFrame_spec`, `NCA.chargePageJournal_safe` (`Execution/Paged.lean`) | `PageJournal::write` opens an existing version 4 file and commits expiry, page writes, the shared balance and clock under one SQLite writer transaction. `tests/memory/test_page_journal.py` compares database state against the Python store and checks rollback on a late rejection. Lean covers the abstract charge and clock model. SQLite provides concurrency and durability. |
| §64.10 indexed checkpoint retries | `NCA.Checkpoint.publication_identity`, `retryStart_spec`, `retry_unique` (`Execution/Paged.lean`) | `storage/recovery.elisa.inc` and `storage/checkpoint.elisa.inc`. Both predecessor forms fix store and generation. A retained snapshot also fixes the descriptor. Given the installed successor and payload length, admissible retries agree on transaction and append position. The model assumes validated descriptors, checked arithmetic and a stable read under lock. It does not prove payload equality or filesystem durability. `tests/memory/test_indexed.py` and `test_storage_roots.py` exercise orphan tails, stale writes and recovery. |
| §64.10 private page histories | `NCA.PageEdit.lookup_append`, `lookup_retained`, `unpublished_unchanged`, `published_retained` (`Execution/Paged.lean`) | `PageBranches` in `storage/branches.elisa.inc`. Lean proves read stability for append and order-preserving copies of live ancestry, plus successful publication semantics. Complete roots, faithful copying, validated selection and atomic publication are assumptions. The standalone storage tests exercise remapping, stale handles and selected writes. |
| §64.10 snapshot range reads | `NCA.readPageRange_spec`, `NCA.readPageRange_order` (`Execution/Paged.lean`) | `PageJournal::read_into` reads inclusive ranges against one SQLite snapshot, excluding expert records. Lean proves the abstract selection and order properties. The store differential and standalone tests check the concrete reader, including output-capacity failure and visibility of committed data. |
| §64.10 working snapshot reads | `NCA.visiblePage_age`, `NCA.workingPage_pending`, `NCA.workingPage_other` (`Execution/Paged.lean`) | Lean relates the cutoff to age and confines pending overrides to the current step. Journal tests compare `PageJournal::read_working_into` with individual working-memory reads. |
| §64.10 consecutive working-memory steps | `NCA.consecutiveCharges_clock` (`Execution/Paged.lean`) | Each admitted step advances the abstract clock once. Differential tests compare live batched and individual commits, including empty steps, pins, retention, keys and late failures. |
| §85.1 multiple victims | `NCA.eviction_fits`, `NCA.eviction_minimal` (`Memory/Keeping.lean`) | For a fixed victim order Lean proves feasibility and minimal prefix length. `tests/native/residency.elisa` checks the separate slot and score updates in `Hindsight::trim`. |
| §85.2 lesson extraction | `NCA.waitRows_open`, `NCA.waitRows_bound`, `NCA.censored_wait_bound` (`Memory/Keeping.lean`) | Lean bounds the abstract per-page row count and censored wait. Differential and standalone residency tests check the concrete history, ordering and buffer writes. |
| §85.2 wait sampling | `NCA.wait_ticket_count`, `NCA.wait_ticket_elapsed`, `NCA.wait_ticket_mass` (`Memory/Keeping.lean`) | Under uniform draws the flattened and two-stage samplers give the same probability to each position. The proofs do not establish generator quality. The independent policy package checks sampled training updates against expanded intervals. |
| §85.2 point-read residency | `NCA.bounded_resident_iff`, `NCA.bounded_resident_entries`, `NCA.bounded_resident_bytes`, `NCA.bounded_resident_oversized` (`Memory/Keeping.lean`) | Lean bounds the abstract recency prefix. The native journal's directory and snapshot behavior are checked by the reference LRU and standalone tests. |
| §85.5 policy comparison | `NCA.guard_causal`, `NCA.shadow_idle` (`Memory/Keeping.lean`) | The rational recurrence depends only on completed steps and admits a closed form across idle gaps. Independent stores check the interactive shadows. `tests/native/residency.elisa` checks the switch timing and unit window. |
| §85 what to keep resident | `NCA.first_miss_without`, `NCA.later_used_misses_later` (`Memory/Keeping.lean`) | `memory/keeping.py`; `tests/memory/test_keeping.py` checks that no rule changes a read, that the fixed rule is least recently used, that a guarded rule is followed only where it misses less, groups, and the lessons of a log. Fitted rules live in packages. |
| §86 when to change and when to add | `NCA.permission_le_need`, `NCA.need_after`, `NCA.need_passes`, `NCA.permission_stays_below` (`Reliability/Need.lean`) | `retention/plasticity.py`, `retention/reasons.py`; `tests/retention/test_plasticity.py`, `tests/retention/test_reasons.py` and `test_an_expert_installed_is_given_its_place`. Making an expert, judging what is familiar and trying other experts are the host's. |
| §87 what to explore and practise | `NCA.shown_never_lowers`, `NCA.given_up_bounded`, `NCA.allowance_recovers`, `NCA.returns_few`, `NCA.refuted_stays`, `NCA.out_of_turn_costs`, `NCA.seldom_doubt_bounded`, `NCA.seldom_doubt_falls`, `NCA.stale_doubt_bounded`, `NCA.stale_doubt_grows` (`Reliability/Exploring.lean`) | `exploring/`: `Weighing` orders offers by one worth within a risk limit, `Exploring` pays gaps from an allowance and trusts signals by what they found, `Practice` follows progress and returns to what was set aside, `Hypotheses` keeps what was shown apart from what was proposed in a store channel, `Wondering` is a concept that answers from them or has the kernel make a test; `choosing.Chooser(exploring=)` asks one expert out of its turn within the allowance and credits it in `judge`, and `NativeChooser.explore` does the same in Elisa (`src/nca/native/choosing/exploring.elisa.inc`); `tests/exploring/test_exploring.py`, the two out-of-turn tests in `tests/runtime/test_choosing.py`, and the exploring seeds of `tests/native/test_native_choosing.py`. The estimates of usefulness, knowledge, cost and risk, the signals, the scores and the maker of hypotheses are the host's. |
| §88 competing explanations | `NCA.mixture_step`, `NCA.mixture_ge_member`, `NCA.share_sums`, `NCA.share_floor`, `NCA.odds_grow` (`Reliability/Explanations.lean`) | `evidence/explanations.py`: `Explanations` weighs named explanations against an open "none of these" in the log domain, shares a fixed part of the weight before each observation, takes in a newcomer at a share of the open weight and scores it only on what follows, drops the lightest past `room`, records each change of the best as a `Revision`, and reports the surprise; `tests/evidence/test_explanations.py`. What the explanations are, and the open likelihood, are the host's; `nca-beliefs` keeps beliefs about things, places and senses with it. |
| §89 acting on what is believed | `NCA.look_never_lowers`, `NCA.look_worthless`, `NCA.branch_never_worse`, `NCA.log_score_proper`, `NCA.forecast_after_scores_most`, `NCA.legs_cost_less`, `NCA.estimates_lose_little`, `NCA.rollout_improves` (`Planning/Acting.lean`) | `planner/looking.py` takes a look only where it adds to acting more than it costs, with `evidence.expected_test_gain`; `planner/branching.py` plans over a belief in worlds and states, branching on what is seen, with a discount, and values the horizon by the `rollout` of a simple policy where the host gives one; `planner/foretelling.py` seals forecasts before acting and weighs models by them as §88 explanations; `planner/waypoints.py` learns waypoints with the steps left from them and plans legs best-first, doubling a leg that finds nothing; `planner/horizon.py` learns in hindsight what each depth loses in each context; `tests/planner/test_acting.py`. Worlds, looks, values, models, contexts and costs are the host's; the external package `nca-controls` finds unfamiliar controls with them. |
| §90 meaningful choice | `NCA.average_at_most_best`, `NCA.parts_ordered`, `NCA.no_choice_no_worth`, `NCA.more_choices_add_nothing`, `NCA.floored_unbeaten`, `NCA.price_chooses_same` (`Agency/Choice.lean`) | `planner/agency.py` measures an entity's choice in five parts from three host models (the world as it is with others idle, with others acting, and as the entity believes it) by finite-horizon planning in one model judged in another, and chooses among actions by the greatest total that keeps every floor; `priced` gives the floors a price for the value of information of `planner/looking.py`; `tests/planner/test_agency.py`. Entities, goals, models, defaults and floors are the host's; the external package `nca-agency` uses them in rooms shared by several entities. |
| §91 watching, doing, and what would have been | `NCA.watching_is_doing`, `NCA.watching_cannot_tell_direction`, `NCA.unchanged_is_what_was`, `NCA.doing_does_not_settle` (`Causes/Rungs.lean`) | `evidence/causes.py` answers watching and doing (`Causal.chances`) and what would have been (`Causal.would_have`) on a finite causal model by enumerating its noises, and weighs competing structures by rows watched or made with the score-equivalent Dirichlet prior, choosing the setting that is expected to tell most with `expected_test_gain` (`Structures.telling`); `tests/evidence/test_causes.py`. Variables, values, mechanisms and candidate structures are the host's. |
| §92 what others want | `NCA.shift_says_nothing`, `NCA.favouring_moves_raise`, `NCA.gradient_is_expectation` (`Agency/Wanting.lean`) | `planner/wanting.py` weighs another's goals by its moves under nearly best acting planned with `planner/agency.Plans`, of the last state or of every state reached (`along`), starting afresh where the goal may change; and fits weights on features of states by maximum causal entropy; `tests/planner/test_wanting.py`. The other, its moves, the model, goals and features are the host's; the external package `nca-agency` watches entities in its rooms with them. |
