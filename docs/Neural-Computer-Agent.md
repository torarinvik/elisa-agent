# Neural Computer Agent

**Architecture and research specification — Draft v0.2 · 20 December 2026**

> The agent should act in real time, learn throughout its life and discover how to
> compute over an expandable working memory. It should be able to acquire an
> expert from another developer or create one from its own experience.

This document specifies the target architecture. [Implementation status](../README.md#status)
and the [architecture map](../ARCHITECTURE.md) describe what runs today, which
invariants have proofs and where the implementation relies on tests or assumptions.
The proposed [integrated experiment](#238-continual-learning-under-real-time-control)
and [memory scaling study](#239-does-extra-working-memory-improve-capability)
describe how to test the central claims.

---

## Contents

1. [Executive overview](#1-executive-overview)
2. [Problem statement and philosophy](#2-problem-statement-and-philosophy)
3. [Goals, non-goals, and architectural invariants](#3-goals-non-goals-and-architectural-invariants)
4. [Top-level architecture](#4-top-level-architecture)
5. [The cognitive microkernel](#5-the-cognitive-microkernel)
6. [Cognitive modules and their taxonomy](#6-cognitive-modules-and-their-taxonomy)
7. [Cognitive ABI and interoperability](#7-cognitive-abi-and-interoperability)
8. [Working memory and the expandable scratchpad](#8-working-memory-and-the-expandable-scratchpad)
9. [Arbitrary streams, fidelity, and progressive refinement](#9-arbitrary-streams-fidelity-and-progressive-refinement)
10. [External memory and continuity](#10-external-memory-and-continuity)
11. [Discovery, routing, and sparse execution](#11-discovery-routing-and-sparse-execution)
12. [Composition, planning, and reasoning](#12-composition-planning-and-reasoning)
13. [World modeling and prediction](#13-world-modeling-and-prediction)
14. [Continual learning and adaptation](#14-continual-learning-and-adaptation)
15. [Credit assignment across modules](#15-credit-assignment-across-modules)
16. [How the agent creates and retires experts](#16-how-the-agent-creates-and-retires-experts)
17. [Cognitive compilation and consolidation](#17-cognitive-compilation-and-consolidation)
18. [Compute, performance, and hardware scalability](#18-compute-performance-and-hardware-scalability)
19. [Community training, distribution, and governance](#19-community-training-distribution-and-governance)
20. [Security, isolation, and trustworthy operation](#20-security-isolation-and-trustworthy-operation)
21. [Experimental methodology and success metrics](#21-experimental-methodology-and-success-metrics)
22. [Composition controls with handwritten expressions](#22-composition-controls-with-handwritten-expressions)
23. [Experiments on streams, memory, and real-time control](#23-experiments-on-streams-memory-and-real-time-control)
24. [Reference implementation and APIs](#24-reference-implementation-and-apis)
25. [Phased roadmap and release gates](#25-phased-roadmap-and-release-gates)
26. [Failure modes and mitigations](#26-failure-modes-and-mitigations)
27. [Open research questions](#27-open-research-questions)
28. [Working decisions and deferred choices](#28-working-decisions-and-deferred-choices)
29. [Glossary](#29-glossary)
30. [Relevant research and precedents](#30-relevant-research-and-precedents)
31. [Final architecture statement](#31-final-architecture-statement)

---

## 1. Executive overview

The world keeps moving while the agent thinks and learns. An action may be
due before a search finishes, a forgotten observation may become important much
later, and an update that helps today may impair a skill needed tomorrow. The
architecture gives the agent three concurrent responsibilities.

- **Act on time.** A resident controller uses current observations, a small
  working set and any applicable results already available. It can act while a
  larger computation is unfinished.
- **Reason over working memory.** A learned policy selects what to read, which
  expert to apply and what result to retain. Each write can change what the
  agent does next. Computation can span many actions.
- **Learn from experience.** The agent compares predictions with outcomes,
  adapts its choices and tests new skills while the environment continues.
  Successful computations can become experts in their own right.

A developer can train an expert in isolation. The agent can also discover a
procedure, specialize a predictor or train a router for a recurring decision.
Both kinds of expert use the same contracts, face the same admission tests and
can contribute to further discoveries. Which capabilities to separate, reuse
or combine is a learning problem.

**Central hypothesis.** Under the same deadlines and resource limits, an agent
that learns to transform working memory and reuse the resulting procedures can
solve unfamiliar problems faster over its lifetime while retaining earlier skills.
A separate scaling hypothesis is that the same trained controller can solve larger
problems when given more addressable memory. Each claim needs its own test.

### 1.1 An example across several decisions

A moving object passes behind a screen. The agent retains two observations,
estimates motion and writes two plausible trajectories to its scratchpad. Its
controller keeps acting from the current estimate while a planner compares
actions under both trajectories. If the object reappears somewhere unexpected,
the agent can discard the stale plan and use the prediction error to learn.

Across repeated encounters the agent might discover that a cheaper sequence of
reads and predictions usually suffices. It can test that procedure on fresh
encounters, learn when to select it and retain the more expensive search for
ambiguous cases. The environment supplies observations and consequences. The
experiment must disclose which representations, transformations and choices
were supplied and which the agent learned.

### 1.2 What is fixed, and what may change?

The **microkernel** enforces permissions, resource limits, versioning and
provenance. The **Cognitive ABI** defines how independently developed experts
declare their contracts and exchange values and references. These boundaries
should remain stable across changes to the learning system.

Encoders, memory policies, routers, expert creation methods, world models,
planners and learning algorithms can all change behind those boundaries.
No single neural architecture, embedding width or optimizer is required.

---

## 2. Problem statement and philosophy

### 2.1 The problems with a monolithic approach

Conventional large foundation-model development has important strengths, but it is often organized around tightly coupled parameters and coordinated training runs. A community member cannot necessarily train a tiny independently useful expert, install it into a deployed model, and expect reliable behavior without compatibility work or global fine-tuning. Model width, hidden-state dimensions, context windows, and tokenization choices can become strong architectural constraints. Even sparse MoE models commonly train experts jointly around common representations.

A community-built general agent needs a different development model: **small contributions must remain individually valuable while also participating in larger cognitive structures**.

### 2.2 Computation over time

A small controller can repeatedly apply the same operation to different parts
of an expanding state. The amount of work then depends on the problem, the
available resources and the time for which the result remains useful. The
controller must learn both *which* computation to perform and *when* to stop,
suspend it or use a partial result.

An action creates a new situation for the agent to learn from. Predictions
must account for actions already in flight. Learning must account for what the
agent actually observed, chose and executed, including missed opportunities.

### 2.3 Community development is a technical requirement

Decentralized participation is not only a licensing or governance matter. It implies that modules must have **independent trainability, stable contracts, reproducible tests, substitutability, discoverability, and isolation**. If every meaningful improvement requires a synchronized global training run, the architecture has failed an essential goal.

### 2.4 Radical algorithms are welcome

Backpropagation may be excellent for training a local perception module. Evolutionary search may be effective for discovering new mechanisms. Program synthesis may create exact algorithms. Bayesian inference may track uncertain beliefs. Predictive coding or local losses may permit modular continual learning. The architecture should allow all of these to coexist. It does **not** presume that a wholly backpropagation-free approach is automatically better.

### 2.5 Scientific humility

Nothing in this specification establishes that a million independently trained modules will become AGI, that local learning will beat global training, or that a shared ABI will solve representation alignment. The architecture is a coherent set of **design requirements, interfaces, hypotheses, and experiments** intended to make these questions testable.

---

## 3. Goals, non-goals, and architectural invariants

### 3.1 Primary goals

| ID | Requirement | Interpretation |
|---|---|---|
| G-01 | Independent contribution | A contributor can train and publish a module without retraining unrelated modules. |
| G-02 | Composition | New modules can cooperate with existing modules through public contracts. |
| G-03 | Capability accumulation | Installing useful modules improves the combined system, not merely an isolated demo. |
| G-04 | Sparse execution | The entire installed library does not execute for each observation. |
| G-05 | Flexible internals | Neural, symbolic, statistical, learned, and hand-written components can coexist. |
| G-06 | Expandable representations | No mandatory fixed-size, lossy, global bottleneck for all task information. |
| G-07 | Unbounded-in-principle streams | Continuous input can be consumed incrementally over arbitrary durations if resources grow accordingly. |
| G-08 | Progressive fidelity | Important regions, events, and hypotheses can be refined selectively. |
| G-09 | Externalized memory | Knowledge and evidence can outlive processes, controllers, and module upgrades. |
| G-10 | Adaptive compute | The system chooses compute depth, breadth, and precision under explicit budgets. |
| G-11 | Local learning | Components can improve without requiring differentiation through the entire system. |
| G-12 | Empirical accountability | Gains, costs, regressions, and compositional generalization must be measurable. |
| G-13 | Long-term extensibility | Better future algorithms and hardware can be integrated without rewriting the conceptual architecture. |
| G-14 | Open development | Forking, reproducible integration, independent evaluation, and transparent governance are first-class. |
| G-15 | Trust boundaries | Untrusted models, data, and code cannot silently obtain unrestricted execution privileges. |
| G-16 | Real-time control | The controller can meet its declared action schedule under concurrent reasoning, learning and memory pressure. |
| G-17 | Continual learning | The agent learns from an ongoing stream, retains useful skills and remains able to acquire new ones after prolonged operation. |
| G-18 | Learned memory operations | The agent learns which intermediate representations to write, retrieve, transform, revise and release. |
| G-19 | Autonomous specialization | The agent can propose, evaluate, adopt and retire experts, including routers and procedures, without a fixed inventory of tasks. |

### 3.2 Non-goals

- Do not build a frontier-scale monolithic base model as the first step.
- Do not declare modular composition solved because a hard-coded pipeline works.
- Do not require one canonical global vector embedding or neural width.
- Do not require every module to be differentiable, or reject backpropagation where it works.
- Do not equate a large module count with intelligence.
- Do not promise literal infinite memory, zero-cost computation, or perfect retention on finite hardware.
- Do not treat model confidence as mathematical proof.
- Do not make externally contributed code trusted merely because it is open source.
- Do not build a complicated distributed production platform before proving the basic scientific hypotheses.

### 3.3 Architectural invariants

**INV-01 — No compulsory global finite context:** A module may have a finite context window, but the system's represented history may be addressably larger, with an expandable store and processing procedures.

**INV-02 — No compulsory global latent bottleneck:** Local compressed representations are fine; no single fixed-width summary may be the only surviving record of arbitrarily complex input.

**INV-03 — Stable, versioned contracts:** Modules communicate through declared, checked semantics; internal implementation details are not the ABI.

**INV-04 — Explicit provenance:** Outputs that assert knowledge or facts have links to their derivation, assumptions, and/or originating evidence when possible.

**INV-05 — Explicit resource accounting:** Module invocations, storage growth, refinement work, and remote calls consume tracked budgets.

**INV-06 — Isolation of trust:** A capability to propose an action does not imply permission to execute it.

**INV-07 — Inspectable decisions:** Routing, module choice, failures, and evaluation results are reproducible and logged at a suitable level.

**INV-08 — Upgrade without erasure:** Upgrading a recognizer or controller should not inherently discard persistent experiences or knowledge.

**INV-09 — Reversible integration:** An installation or training update can be disabled, rolled back, or compared with the prior version.

**INV-10 — Measured composition:** Architectural claims must be judged against held-out tasks and monolithic or pipeline baselines.

**INV-11 — Independent control.** Optional work cannot block the next required
action. The host declares the deadline, the behavior on missing information
and the response to overload. The runtime accounts for every miss.

**INV-12 — Consistent decisions.** A decision uses one coherent set of model,
routing and representation versions. Late results must pass a freshness and
applicability check before they can influence a later decision.

**INV-13 — Evidence integrity.** An inferred or simulated result keeps its
origin through copying, reuse and consolidation. It cannot serve as an
independent observation confirming its own prediction.

**INV-14 — Controlled adaptation.** New or changed experts, including routers,
remain candidates until admitted. An expert cannot grant itself execution
privileges or certify its own improvement.

---

## 4. Top-level architecture

The microkernel coordinates three activities with different timing requirements.
They exchange versioned state through the workspace and the Cognitive ABI.
Arrows show where information flows. Only the resident control path must
complete for each action.

```mermaid
flowchart TB
    World[Environment] --> Input[Timestamped observations and outcomes]
    subgraph Control[Real-time control]
        Active[Resident working set] --> Policy[Resident policy]
        Policy --> Gate[Authorized action gateway]
    end
    subgraph Reasoning[Ongoing reasoning]
        Scratch[Expandable scratchpad] --> Router[Learned routing and attention]
        Router --> Execute[Kernel dispatch and bounded search]
        Execute -->|Guarded updates| Scratch
    end
    subgraph Learning[Continual learning]
        History[(Experience and evidence)] --> Train[Prediction, replay and skill discovery]
        Train --> Test[Candidate evaluation]
    end
    Input --> Active
    Gate -->|Applied action| World
    Input --> History
    Gate --> History
    Input --> Scratch
    Scratch -->|Applicable results| Active
    Scratch -->|Selected traces| History
    History -->|Recall| Scratch
    Packages[Independent packages] --> Test
    Test -->|Admitted versions| Library[(Local expert library)]
    Library -->|Prepared controller versions| Policy
    Library --> Router
```

### 4.1 Concurrency and budgets

| Activity | Progresses when | Work that must fit its budget |
|---|---|---|
| Real-time control | An action is due or an event requires a response | Perception, bounded state updates, selection, validation and delivery |
| Ongoing reasoning | New evidence arrives or a useful computation can continue | Retrieval, expert calls, search, simulation and validation of partial results |
| Continual learning | Feedback arrives or replay and training can run | Attribution, adaptation, evaluation, consolidation and preparation of new versions |

These are scheduling responsibilities. A single processor can interleave them.
A larger machine can run them in parallel. Reserve enough execution time,
resident memory and bandwidth for control first. Give learning a measurable
share of the remaining resources so it can make progress under sustained load.
If the requested rates cannot coexist, report the shortfall and apply the
host's overload policy. Track both missed actions and the age of unprocessed
experience.

### 4.2 Meeting an action deadline

1. Record the time of the observation and the identity of the last applied
   action. Capture a consistent view of the resident state and policy.
2. Compute a timely action using that view. An available plan can improve it
   if its assumptions still hold and validation fits the remaining time.
3. Reserve time for authorization and delivery. If required inputs are missing
   or the primary path cannot finish in time, use the host's defined fallback.
   Repeating the last command is appropriate only where the host permits it.
4. Record the chosen command, what actually took effect and when. Associate
   delayed feedback with the originating decision, even across model changes.

A control period of 16.67 ms at 60 Hz, for example, includes sensing and
delivery. A search that takes 100 ms may improve subsequent decisions.
The controller must remain able to act throughout that search.

### 4.3 Reasoning and learning across actions

Reasoning can start from a snapshot, suspend with a partial answer and resume
when more evidence or time becomes available. Changes to dependencies can
invalidate one branch while others remain useful. The controller reads only
complete results that are still applicable. A late forecast can still teach
the predictor after its useful action window has closed.

Learning consumes records asynchronously. It can update estimates under an
admitted rule and prepare changes to the rule itself as separate candidates.
Publish a compatible set of admitted changes between decisions. Retain the
previous set until outstanding readers finish and rollback is possible.
Rolling back software cannot undo an action already delivered to the world.

---

## 5. The cognitive microkernel

### 5.1 Responsibilities

The microkernel should be intentionally small. Its required responsibilities are:

- **Identity and discovery:** resolve module IDs, capabilities, versions, dependencies, and resource requirements.
- **Invocation:** instantiate, call, batch, suspend, resume, cancel, and terminate modules.
- **Scheduling:** allocate time, memory, GPU/CPU work, power, priority, and attention.
- **Workspace transactions:** authorize typed reads, writes, claims, retractions, and dependency updates.
- **Communication:** deliver events, results, and streaming messages through the ABI.
- **State management:** persist checkpoints, restore module state, and isolate sessions.
- **Security:** enforce capabilities and permissions; sandbox untrusted code and data.
- **Observability:** record causal invocation traces, performance, outcomes, and failures.
- **Version compatibility:** validate contracts and negotiate adapters.
- **Failure handling:** enforce deadlines, retries, fallbacks, circuit breakers, and rollback.

The kernel is task independent. Experts describe their inputs, outputs and
effects and request additional work through the kernel. The kernel mediates
every invocation, including nested requests from routers. Domain meanings,
action policies and fallback behavior come from the host and its packages.

### 5.2 Minimality versus intelligence

In the initial prototype, the scheduler may be a deterministic rule engine. Later, learned schedulers and metacognitive modules may propose better choices. The kernel should remain a trusted resource arbiter even if routing intelligence is provided by untrusted or experimental learned modules.

Recommended separation:

- **Policy suggestion:** a learned router proposes module invocations and budgets.
- **Policy enforcement:** the microkernel checks authorization, availability, quotas, and hard safety constraints.

This prevents a self-modifying learned component from bypassing the trusted operating boundary.

### 5.3 Processes, instances, and supervision

A module *package* is not the same as a running *instance*. Multiple instances of the same neural mechanism may process different scenes, agents, or hypotheses. State can be:

- **Stateless/pure:** output determined by provided inputs and model version.
- **Ephemeral:** local state lives for one invocation or task.
- **Session-persistent:** state survives many calls within a session.
- **Durable:** explicit checkpoint and migration hooks persist state independently.

A timeout can reject a late answer while the computation still occupies a
device. Admit only work with suitable execution bounds and residency to the
control path. Isolate, subdivide or defer other work, including nonpreemptible
accelerator calls. Avoid cold loads, synchronous storage commits and waits on
training locks in the path to an action. Bound queues and record gaps when
data must be discarded. Never silently lose feedback required for admission.

A measured latency percentile is evidence for a particular workload. A hard
deadline guarantee also requires defensible worst-case bounds on scheduling,
interference, device execution and delivery across the deployment.

### 5.4 Microkernel compatibility promise

The real compatibility promise is **behavioral and contractual**, not binary forever. ABI versions may evolve. Stable interfaces must support feature negotiation, migrations, deprecation windows, and multiple versions installed concurrently.

---

## 6. Cognitive modules and their taxonomy

### 6.1 What is a module?

A **cognitive module**, or **expert**, is a callable capability with a
declared contract. A package can supply several experts, an expert can serve
many tasks and a task can use many experts. The agent can register a private
expert without publishing a package. A reusable procedure may consist of a
guarded sequence of requests to other experts through the kernel.

The source of training examples does not prescribe the boundary of a skill.
For instance, experience in several games could teach one motion predictor
and another expert that decides when a second observation is worth obtaining.
Keep tightly coupled operations together when separating them loses useful
information or costs more than reuse saves.

Each module declares at least:

- Stable identity, version, origin and integrity hashes, including parent versions for locally derived experts.
- Input and output schemas and compatible interface versions.
- Capabilities, assumptions, domains, limitations, and failure modes.
- Whether it is pure, probabilistic, stateful, trainable, or side-effecting.
- Training method and distribution artifact where applicable.
- Estimated latency, memory, energy, throughput, and accelerators.
- Security and sandboxing needs; whether remote calls are allowed.
- Evaluation results and conditions under which they were measured.
- Dependencies, optional adapters, and compatible data/representation revisions.
- Licensing, provenance, and reproducibility metadata.

### 6.2 Principal module families

| Family | Responsibilities | Possible internal implementations |
|---|---|---|
| Perception | Detect and transcribe signals; spatial/temporal segmentation | CNNs, transformers, recurrent nets, classical vision, signal processing |
| Predictive | Forecast changes and unseen states | Local recurrent learners, probabilistic models, system identification |
| Causal | Represent intervention-relevant relations | Structural causal models, simulation, search, learned dynamics |
| Algorithmic | Exact or approximate transformations | Code, theorem provers, search algorithms, learned programs |
| Behavioral | Select actions and reusable skills | RL policies, planners, control theory, heuristics |
| Memory | Store, retrieve, index, reconcile | B-trees, vector search, graphs, databases, recurrent retrieval models |
| Evaluative | Check outcomes, preferences, costs, uncertainty | Verifiers, critics, reward models, formal contracts |
| Metacognitive | Allocate attention, reasoning, and learning effort | Bandits, decision models, learned routing, search policies |
| Adapters | Convert between representations | Parsers, type-preserving mappers, embedding translators |
| Consolidators | Fuse and optimize repeated compositions | Program synthesis, distillation, partial evaluation, compilation |

### 6.3 Expert granularity

There are at least three scales of expert:

**Level A — Micro-experts:** Tiny fast mechanisms invoked frequently, potentially grouped into large indexed collections. Their execution should avoid per-expert process startup, network round trips, and tiny GPU kernels. Batching and co-location are essential.

**Level B — Independently installable modules:** Domain-capable learned or symbolic components with ABI manifests; trainable by individual contributors and reusable in many tasks.

**Level C — Higher-level services:** Large specialist models, external theorem provers, simulators, remote models, and tools. These are useful but may carry high latency and different trust or privacy boundaries.

All levels may be supported simultaneously. **A large language model is an optional module or interface, not the required foundation of the architecture.**

### 6.4 Module independence is a spectrum

A useful classification is:

- **Strictly independent:** trained without the weights or training datasets of neighboring modules; only the public ABI and task semantics are known.
- **Adapter-dependent:** independently trained internally but requires a small calibration adapter.
- **Co-adapted:** benefits from training against a published, frozen set of other modules or routing examples.
- **Jointly trained:** requires end-to-end or synchronized training; permitted as a specialized composite, but not counted as proof of independent composability.

Benchmarks should report the independence level instead of collapsing all four into "modular."

### 6.5 Functional rather than exclusively semantic specialization

We should not demand that every module be labeled "mathematics," "vision," or "language." Modules might specialize in primitives such as:

- Detect change.
- Compare two regions.
- Track identity across frames.
- Predict a state transition.
- Detect contradictions.
- Expand a subgoal.
- Compress a successful behavior sequence.
- Estimate whether further inspection is valuable.

This supports emergent compositionality instead of relying entirely on human-designed domain boundaries.

---

## 7. Cognitive ABI and interoperability

The **Cognitive Application Binary/Behavioral Interface (Cognitive ABI)** is the foundation of community compatibility. In early versions it may be an in-process typed API or serialized protocol rather than a literal traditional machine-code ABI. The term denotes stable cross-module contracts.

### 7.1 Three complementary interfaces

**Symbolic:** typed values, predicates, entities, relations, expressions, programs, constraints, proofs, causal claims, and structured events.

**Neural:** tensors, embeddings, feature maps, activations, distributions, and other learned representations, each with explicit shapes, semantic meaning where known, encoding/version IDs, and adapter requirements.

**Behavioral:** goals, observations, proposed actions, preconditions, predicted consequences, authorization requirements, and observed outcomes.

A fourth cross-cutting concern is **evidence and memory references**, which makes large data addressable without transmitting it through every module invocation.

### 7.2 Canonical envelope

Every message should carry a stable envelope, regardless of payload type:

```yaml
message_id: "msg:01ABC..."
abi_version: "0.1"
message_type: "claim.proposed"
producer:
  module_id: "org.example.digit-reader"
  module_version: "1.0.0"
  instance_id: "run:9842"
execution:
  task_id: "task:128"
  trace_id: "trace:44"
  parent_message_ids: ["msg:input:12"]
  created_at: "2026-10-29T12:00:00Z"
  deadline: null
context:
  workspace_id: "workspace:session-3"
  object_refs: ["evidence:image:22#region-4"]
  schema_id: "cognitive.symbol-hypothesis.v1"
trust:
  origin: "module-output"
  evidence_refs: ["evidence:image:22#region-4"]
  permissions_used: ["workspace.read.region"]
payload:
  hypotheses:
    - symbol: "7"
      confidence: 0.94
    - symbol: "1"
      confidence: 0.04
```

This is an **illustrative schema**, not a finalized wire specification. Numeric confidence is not automatically well-calibrated; calibration must be tested.

### 7.3 Example semantic kinds

The following are examples of contracts packages could define. The core
provides generic type construction, identity and compatibility checks.
Packages sharing a value type must agree on its identifier and definition.
The runtime carries no fixed vocabulary of domain values.

| Kind | Meaning |
|---|---|
| `EvidenceRef` | Stable reference to original or recorded information, optionally scoped to a region and time interval |
| `Observation` | A typed received measurement, including origin, timing, and metadata |
| `Entity` | Identified object, concept, agent, region, or event with a stable identity |
| `Relation` | Typed relationship between entities |
| `Hypothesis` | Uncertain proposition with confidence, scope, and provenance |
| `Fact` | Accepted claim under explicit evidence and acceptance policy, not metaphysical certainty |
| `Constraint` | Requirement, restriction, or assumption to be satisfied |
| `Goal` | Desired state or objective, possibly hierarchical |
| `Prediction` | Proposed future or hidden state with horizon and uncertainty |
| `StatePatch` | Guarded addition, update, withdrawal, or retraction of workspace claims |
| `ActionProposal` | Proposed side-effecting operation and expected effects |
| `Outcome` | Observation of what actually happened after an action |
| `RefinementRequest` | Request for increased spatial, temporal, semantic, or inferential resolution |
| `ComputeRequest` | Request for extra search, depth, instances, or memory |
| `ProofArtifact` | A checkable derivation, certificate, witness, or proof obligation when applicable |

### 7.4 Contracts

A module advertises **preconditions** (input schema, representation assumptions, resource requirements), **postconditions** (output schema and guarantees where available), and **non-guarantees** (known domain boundaries, accuracy constraints, inability to certify truth).

Two modules compose automatically only when output and input types, semantics, trust requirements, and relevant assumptions match; otherwise an explicit compatible adapter is necessary.

### 7.5 Typed neural data

Never equate two tensors solely because both have shape `[512]`. A neural message should include:

- Model family and feature-space identifier.
- Encoder version and normalization scheme.
- Tensor shape, dtype, layout, precision, and coordinate metadata.
- Whether the representation is comparable, composable, or decodable.
- Calibration and distribution-shift conditions where known.
- Available translation/adaptation modules.

For example, a `visual_object_embedding:v3` and `motor_state_embedding:v2` are different types even if their byte shapes match. A learned adapter may connect them, but that adapter is a tested module with its own version and failure conditions.

### 7.6 Cross-module request/response model

Suggested initial operations:

```text
registry.discover(goal, available_inputs, constraints) -> CandidateModules
module.describe(id, version) -> ModuleManifest
module.invoke(id, input_refs, budget, snapshot) -> ResultStream
workspace.read(ref, projection, authorization) -> Value | Stream
workspace.propose(patches, preconditions) -> ProposalId
workspace.commit(proposal_id) -> CommitResult
workspace.request_refinement(ref, detail, budget) -> NewRefs | Pending
runtime.checkpoint(instance_id) -> DurableStateRef
runtime.cancel(invocation_id) -> CancellationResult
```

A request that can outlive a decision needs a stable identity, a snapshot
reference, the producer versions, a deadline in a declared clock domain and
conditions for reuse. Record observation, submission, availability and actual
execution times separately. A consumer can ignore, cancel or revalidate late
work. A synchronous call is suitable for the control path only when its worst
relevant cost fits the available time.

### 7.7 Composition compatibility

Compatibility requires more than syntactic schemas. For example, a digit recognizer outputting a probability over `{0,…,9}` is not equivalent to a text recognizer outputting arbitrary Unicode strings. A parser consuming ordered symbols also needs layout or ordering metadata.

Therefore the ABI must support:

1. **Structural compatibility:** fields, shapes, and wire formats match.
2. **Semantic compatibility:** the meaning and units match.
3. **Behavioral compatibility:** the module operates acceptably on the intended input distribution.
4. **Security compatibility:** its required permissions and trust level are allowed.
5. **Operational compatibility:** latency, memory, and accelerator requirements fit.

### 7.8 ABI evolution

Use semantic versioning or another explicit compatibility policy, plus capability negotiation. Avoid global migrations that require every published module to be rebuilt at once. Adapters must themselves be measured, cached, and retired when redundant.

---

## 8. Working memory and the expandable scratchpad

### 8.1 Purpose

Working memory has two complementary roles. **Channels** retain time-ordered
observations, actions and events. The **scratchpad** holds what the agent
writes for itself, including latent vectors, structured values, references,
uncertain beliefs, partial plans and unfinished computations. A scratchpad
entry can refer to an observation without copying it. Its validity may expire
before the observation does.

The workspace connects these records to their sources, dependencies and
versions. The controller sees a small resident view. Reasoning can address a
much larger working set across steps. An expert can request additional detail
or suggest a transformation that produces a new entry for the next expert.

### 8.2 Data organization

A useful conceptual arrangement is:

```text
Workspace
├── Tasks and goals
├── Entities and object identities
├── Relations and causal hypotheses
├── Observations and evidence references
├── Derived representations (graphs, regions, embeddings)
├── Predictions and counterfactual branches
├── Plans and candidate action sequences
├── Intermediate computations and proof obligations
├── Unresolved questions / refinement requests
└── Invocation, learning, and provenance metadata
```

This may be implemented as several databases plus a transactional abstraction. **Do not require every payload to be stored in a single graph database or semantic format.**

### 8.3 Claims are not necessarily truths

The workspace must distinguish:

- Raw evidence (what was recorded).
- Perception output (what a module inferred from evidence).
- Uncertain belief (what may be true).
- Verified conclusion (what satisfies a specified checker or contract).
- Hypothetical state (what would be true under an assumption).
- Outdated or retracted claim.

A contradictory pair of hypotheses should not be silently overwritten; it may need to persist until disambiguated.

### 8.4 Versioning and consistency

Initially use immutable event records and versioned state snapshots. Proposed workspace updates should be checked and committed atomically where required, with optimistic concurrency or transactions for conflicting writes.

Each committed update records causal parents, the module version, time, confidence/verification status, and the evidence it depends upon. If upstream evidence is invalidated, dependent claims can be marked stale and re-evaluated.

### 8.5 Locality and working sets

A module should read the smallest relevant view:

- A subgraph concerning two objects.
- A rectangular image region at a particular resolution.
- A five-second audio segment.
- A particular event interval.
- A bounded set of candidate hypotheses.

The workspace can be very large while active computation remains small. This is central to avoiding a fixed global context window.

### 8.6 Extensible schema without unlimited ambiguity

Packages can introduce structured records, latent spaces and operations through
versioned contracts. A private representation can stay local to its producer
and compatible consumers. Sharing it requires a declared interpretation, a
compatible encoder or an evaluated adapter (§7.5).

### 8.7 Learning to compute on the scratchpad

Treat a memory decision as part of the agent's behavior. Given a goal, a
bounded view of the current state and the remaining resources, the controller
can select an operation, its operands and where to put the result.

| Choice the agent learns | What the runtime provides |
|---|---|
| Which observation to keep and in what form | A reference to the source, space for the result and a lifetime |
| What to retrieve next | Addressed reads and bounded queries with explicit misses |
| Which values to bind, compare or transform | Typed operands and kernel dispatch to a compatible expert |
| Whether to explore an alternative | A snapshot and private changes that can be discarded |
| Which inference to revise | A new version with dependencies and a check on the version being superseded |
| When to stop, resume, compress or release | A continuation, resource accounting and protection for live dependencies |

Start with operations whose effects can be checked. Allow experts to learn
new transformations, including continuous ones, behind these contracts.
The runtime validates access, shape, provenance and cost. The predictive or
decision value of a learned representation must be established empirically.

For the hidden object in §1.1, successive computations might read two source
addresses, write a velocity estimate, advance a predicted position through
several actions and revise it when the object returns. A position estimate
can change on every step without another frame of the object. A successful
read alone would leave this transformation untested.

### 8.8 Learning which writes mattered

Use subsequent observations to score predictions made before their arrival.
On matched trials, suppress a write, substitute another value of the same
type, or replay with the original input available but its transformation
disabled. Compare the later decision and outcome, charging for the work.
A record that was read may have been irrelevant. An unread record may expose
a retrieval failure. Test writing, retrieval and use separately (§15).

When delayed feedback is too sparse, start with short dependencies or
demonstrations, then increase delays and distractors. Report the curriculum
and compare against learning from the outset at the target difficulty.

---

## 9. Arbitrary streams, fidelity, and progressive refinement

This section captures one of the project's **non-negotiable differentiators**: the system should accept ongoing streams and scale represented detail without a fixed architectural ceiling.

### 9.1 Clarify the claim

**Arbitrary-length streams** means the processing protocol does not require an entire stream to fit into a model-wide context window. **Arbitrarily improvable fidelity** means more detailed representations can be allocated as input quality, storage, and compute allow. Neither statement promises literal infinity, zero loss on finite hardware, or unlimited throughput.

For a stream with sustained arrival rate `R` bytes/s and retained data duration `T`, raw storage generally grows at least with the incompressible information content of the stream, often on the order of `R × T` before compression, indexing, and replication. If ingestion exceeds sustainable processing or storage capacity, the system must buffer, throttle, spill, apply explicit retention policies, or report dropped data.

### 9.2 Separate evidence, understanding, and attention

Use three layers:

1. **Original evidence:** original text bytes, image frames or reversible deltas, audio samples, sensor records, timestamps, and source provenance, subject to explicit retention rules.
2. **Indexed understanding:** scene graphs, event graphs, extracted objects, temporal relationships, metadata, summaries, and learned embeddings.
3. **Active attention:** selected subsets in RAM or accelerator memory for present reasoning.

An old observation can be removed from active attention without being erased from persistent evidence. A new perception module can later reinterpret it more accurately.

### 9.3 Progressive refinement

Every representation should admit a mechanism for requesting more detail where meaningful:

```text
Video stream
  -> coarse event summary
      -> selected timestamp range
          -> keyframes or exact decoded frames
              -> region of interest
                  -> object boundary, text, motion, depth, etc.
```

```text
Text corpus
  -> document inventory
      -> section summaries
          -> exact paragraphs
              -> exact source bytes and offsets
```

```text
World model
  -> room
      -> objects
          -> individual object components
              -> high-resolution geometry or physical properties
```

Fidelity is multidimensional: spatial, temporal, spectral, symbolic, semantic, probabilistic, causal, and inferential. Each refinement request should declare **what is being refined** and **what additional information or computation is needed**.

### 9.4 A refinement protocol

```yaml
kind: refinement.request
subject: "evidence:video-17#t=24.10..24.60"
axis: "spatial"
requested:
  region: [120, 80, 520, 340]
  representation: "source_pixels"
  max_loss: "none"
budget:
  max_bytes: 50000000
  max_compute_ms: 500
reason: "Read the text on a moving panel"
```

If source pixels were never recorded at sufficient resolution, the system can request a new observation or estimate missing detail while labeling it as inferred. **It must never present hallucinated refinement as recovered evidence.**

### 9.5 Real-time streams

Stream adapters attach timestamps, sequence numbers and source identities.
Declare how clocks align and how gaps, duplicate events and out-of-order
arrivals are handled. A recent state estimate can sometimes replace a queue
of old estimates. A transient cue or delayed outcome may need independent
retention. The host specifies what may be coalesced, dropped or delayed.
Measure the age of the data actually used to control the environment.

### 9.6 Lossless visual-stream optimization

For a desktop computer agent, a useful optional visual encoding uses keyframes plus reversible deltas:

- **SAME:** a region is unchanged.
- **SHIFT:** a region has moved by a known offset.
- **ROWS/tiles:** changed regions are encoded directly.
- **KEYFRAME:** a full state is periodically recorded to bound replay cost.

This is a proposed encoding family rather than a required specific codec. Reversible visual compression, when valid, can reduce bandwidth while preserving exact reconstruction. The original reconstruction must be independently tested; lossy semantic summaries must not be confused with lossless records.

### 9.7 No one mandatory resolution

Modules may have fixed receptive fields or local tensor dimensions. They operate over tiles, patches, recursive regions, or addressable subgraphs. Higher fidelity means more units, more repeated operations, or specialized processors—not necessarily a wider global model.

### 9.8 Cost-aware detail allocation

The scheduler may estimate:

`expected refinement value ≈ probability(detail changes decision) × consequence − resource cost`

This is a heuristic objective, not an exact formula for intelligence. It should learn when more precision matters and when coarse information is enough. Tests must verify that it actually exploits added resources and does not merely consume them.

---

## 10. External memory and continuity

### 10.1 Separate controller from knowledge

A small controller must be able to work with a large persistent knowledge store. A module's weights should not be the only place where the agent's accumulated experiences live. This makes it possible to replace controllers, train modules locally, and extend the memory of an agent without increasing every module's parameter count.

### 10.2 A memory hierarchy

| Tier | Typical contents | Lifetime and role |
|---|---|---|
| Registers/ephemeral state | Activations, small local state, temporary tensors | Single invocation or short computation |
| Active workspace | Current entities, plans, selected evidence | Current task/session, demand-loaded |
| Episodic memory | Dated events, actions, outcomes, interactions | Across sessions, recall by time and context |
| Semantic memory | Generalized facts, abstractions, relationships | Longer-lived, versioned and revisable |
| Procedural memory | Skills, programs, compiled plans, policies | Reusable behaviors with measured conditions |
| Evidence archive | Original source material and immutable provenance | Durable within explicit retention policy |
| Module/model storage | Weights, adapters, optimizers, test metadata | Versioned and independently replaceable |

Separate an entry's logical lifetime from its physical location. A retained
observation has the same address whether it is in RAM or on disk. Evicting a
cached copy changes access time. Forgetting removes information. Compression
that discards detail requires an explicit loss policy. Keep evidence needed
for pending decisions and evaluation exact for its required lifetime.

Reserve the working set needed by the next action. Fetch other entries
asynchronously and expose misses. Compare learned eviction and prefetch
against simple recency policies, including the cost of predicting future
reads. The same principle applies to expert weights.

### 10.3 Retrieval is a cognitive operation

Memory retrieval should itself be modular. Exact indexes, vector retrieval, graph traversals, symbolic queries, temporal search, and learned retrieval policies can compete or cooperate. Each returns results with provenance, scope, confidence, and cost.

### 10.4 Remembering, correction, and forgetting

The system must support:

- Add, merge, revise, retract, and invalidate knowledge.
- Resolve conflicting evidence and beliefs.
- Delete sensitive data according to policy, including derived representations as far as practical.
- Time-to-live, compaction, retention class, and provenance-aware cleanup.
- Replay or regeneration of derived information from preserved evidence.
- Distinguish forgetting from failed retrieval.

### 10.5 Controller-transfer experiment

One useful proof-oriented experiment is to train a fixed-size controller to store and use knowledge about a procedurally generated world. Then:

1. Grow the world from dozens to thousands or more objects without enlarging the controller.
2. Save the external memory and reset the controller's transient state.
3. Restore that memory with an identical controller copy.
4. Test whether relevant accumulated knowledge persists.
5. Modify or remove facts and check whether retrieval respects those changes.
6. Repeat with a compatible but newly trained controller.

Success would support **externalized cognitive state**. It would not alone prove general reasoning or universal scale generalization.

---

## 11. Discovery, routing, and sparse execution

### 11.1 Why routing is central

An open library may contain thousands, millions, or more candidate modules. Invoking all of them is impossible or wasteful. We require a learned or learnable mechanism for selecting a tiny relevant subset, but the selection mechanism itself must not require linearly examining every heavyweight module on each step.

### 11.2 Learned routing over a graph of experts

A router is an expert that proposes further work. It can read the current
situation, request a transformation through the kernel and rank candidates
using the new result. Several routers can reach the same expert. A router
can in turn propose another router. The kernel meters every path, including
rejected proposals, and stops cycles that exhaust their allowance.

1. Filter by goal, available operands, contracts and permissions.
2. Retrieve a bounded shortlist from an index. A small resident encoder can
   describe the situation for comparison with expert keys. Version the
   encoder and keys together. New encoder blocks can coexist with earlier ones.
3. Rank candidates using relevance, measured reliability in context, expected
   benefit, elapsed time and the cost of making them resident. Check each
   candidate's applicability against its own record.
4. Keep alternatives available. Rejection can widen retrieval or return to a
   different branch while the budget allows. Use bounded exploration to give
   new candidates a chance to provide evidence.
5. Record what was retrieved, proposed, executed and ultimately used. Distinguish
   these stages when assigning credit.

Start with a flat, indexed shortlist. Test a deeper router when an intermediate
result changes which capability is useful or when indexing every possible
composition becomes too expensive. Compare at equal cost, including index
construction, missed candidates and the expense of evaluating routers.
A recurring routing failure is a reason to test a new router (§16.3).

### 11.3 Scheduler objectives

First reserve the resources required for control and filter out work that
violates a permission, a deadline or a hard resource limit. Among feasible
options, estimate the value of doing one more computation relative to the
best available course of action.

$$
V(c \mid s) =
\mathbb{E}[\Delta R_{\mathrm{now}} + \Delta R_{\mathrm{future}} \mid s,c]
- C_{\mathrm{execution}} - C_{\mathrm{delay}} - C_{\mathrm{displaced}}.
$$

The state `s` includes outstanding requests, available time and current
residency. A computation `c` may improve the current decision, a future
decision, or both. Estimate the chance that it will finish while useful.
Compare continuing, stopping, suspending and switching branches. Include
the cost of delaying other work only once, and use common units or explicit
separate resource constraints.

These estimates are fallible. Retain an absolute work limit and compare
learned stopping against fixed allowances. An uncertain decision may be
impossible to improve with the available observations.

### 11.4 Scheduling sketch

The following handlers specify ordering constraints. Each can make progress
without waiting for a whole batch of another activity to finish.

```text
on control opportunity:
    snapshot = acquire_resident_versions_and_state()
    action = resident_policy_or_fallback(snapshot, delivery_cutoff)
    apply_authorized_action(action, deadline)
    record_decision_and_actual_delivery(snapshot, action)

on reasoning allowance:
    state = snapshot_relevant_entries()
    work = choose_new_or_suspended_computation(state, available_budget)
    advance_bounded_work_or_yield(work)
    publish_complete_results_if_applicable(work, state.dependencies)

on learning allowance:
    join_available_outcomes_to_their_original_decisions()
    advance_bounded_updates_replay_or_candidate_tests()
    prepare_admitted_versions_for_a_later_decision()
```

### 11.5 Resource-aware execution

- Co-locate and batch micro-experts to avoid tiny GPU launch overhead.
- Keep the control working set resident. Fetch other weights and memory regions outside the action path.
- Prefer local fast experts for high-frequency operations.
- Use remote services primarily at coarse task boundaries, where latency is acceptable and disclosure is authorized.
- Support cancellation, timeouts, speculative parallelism, and early stopping.
- Use work-stealing or dependency-graph scheduling when parallel opportunities exist.
- Track memory movement, not just arithmetic FLOPs.
- Keep a robust fallback when learned routing fails or index coverage is incomplete.

### 11.6 Avoid pathological routing

Common issues include expert collapse, overuse of popular modules, neglected specialists, route oscillation, hidden dependency cycles, and too many cheap modules generating noisy hypotheses. Candidate strategies include diversity-aware exploration, minimum useful support, quotas, calibrated confidence, cooldown periods, dependency constraints, and empirical load balancing.

### 11.7 Sparse does not mean free

As module count rises, storage, indexing, compatibility checks, and discovery can still become expensive. The target is **sublinear or slowly growing active execution under suitable workloads**, not a universal mathematical guarantee of constant total cost regardless of library size or task complexity.

---

## 12. Composition, planning, and reasoning

### 12.1 Two forms of intelligence accumulation

**Additive:** Installing a letter recognizer beside a digit recognizer expands the set of recognized symbols.

**Compositional:** A digit recognizer, operator recognizer, layout parser, and symbolic arithmetic module solve handwritten expressions even though the modules were independently trained and no joint handwritten-arithmetic training was used.

The second is more demanding and more scientifically interesting. It must not be confused with merely wiring a manually scripted pipeline.

### 12.2 Composition as typed graph construction

A computation is a graph of module invocations and workspace transformations:

```text
ImageRegion
  -> SymbolHypothesis[]
  -> OrderedTokens
  -> ExpressionAST
  -> NumericResult
  -> Answer
```

If a module's output contract matches another's input contract, the composition engine may propose the edge. If not, it can search for a suitable adapter or request additional representation refinement.

### 12.3 Planning horizon and depth

The planner should support:

- Goal decomposition.
- Backward chaining from required outputs to available input capabilities.
- Forward execution when useful events arrive.
- Partial-order plans when independent steps can run concurrently.
- Recovery and replanning after failures.
- Counterfactual simulation with separately labeled hypothetical states.
- Verification of preconditions and postconditions.
- Tool invocation via an authorization gateway.

No one algorithm must perform all of these operations.

### 12.4 Reasoning modes

**Exact:** Arithmetic, parsing, deterministic transformations, formal proof checking, program execution. Use when an exact answer or sound guarantee is available.

**Probabilistic:** Recognition, inference under ambiguity, hidden-state estimation, uncertain causal models. Carry uncertainty forward rather than prematurely forcing a single answer.

**Heuristic:** Search ordering, approximate planning, attention allocation, selection of experiments. Evaluate against outcomes and budget.

**Reflective:** Check disagreement, request external verification, investigate unexplained failure, or allocate additional effort. Avoid infinite self-review loops through explicit stopping rules.

### 12.5 Guarded updates

An untrusted module proposes a **guarded state patch**:

```text
IF observed_source_is_current
AND symbol_probability('7') exceeds the selected acceptance threshold
THEN propose Entity(region_4).recognized_symbol = '7'
ELSE preserve alternatives or request refinement.
```

The workspace validator decides whether and how to commit the patch. More advanced symbolic contracts can support preconditions, invariants, decreases measures, and proof artifacts where suitable.

### 12.6 Composition independence tests

To test automatic composition, **separate training on atomic skills from evaluation on combinations**. Withhold some task graphs, expression layouts, operator sequences, and module combinations. A scheduler trained directly on the combined test tasks cannot be said to have demonstrated zero-shot composition on those same tasks.

Compare against an explicitly wired pipeline and account for the cost of
discovering the composition.

### 12.7 Bounded neurosymbolic search

A learned proposer can suggest which scratchpad entries to bind, which
transformation to try and which branch to expand. Symbolic search checks
contracts, tracks dependencies and executes the proposed computation.
A type-correct branch can still make a poor prediction. Use an independent
checker when one exists and record uncertainty when judging by outcomes.

- Start with the best action or answer already available. Search may improve
  it while time remains. A direct response can bypass search entirely.
- Keep a frontier of partial computations. Each carries its assumptions,
  references to intermediate results, remaining work and cost so far.
  Share unchanged state across alternatives and isolate speculative writes.
- Reuse deterministic results only while inputs, versions and assumptions
  remain valid. Simulate potential effects in a branch. Only the authorized
  gateway can perform an external action.
- Return the best validated result available at the cutoff. Save promising
  unfinished work for revalidation on the next observation. Exhausting a
  search budget leaves open whether another solution exists.

When a sequence succeeds repeatedly, propose a procedure with explicit
inputs, intermediate bindings, stopping conditions and applicability checks.
Test the procedure on new cases, then train a router to recognize when to use
it. Compare the cost and return of autonomous selection with direct invocation
and with repeating the search (§17).

---

## 13. World modeling and prediction

### 13.1 Distributed world models

The world model should not need to be one enormous network. Many modules may model specialized mechanisms: object persistence, motion, collisions, containment, text state, GUI actions, human behavior, tool preconditions, or causal consequences.

Different models can operate at different temporal and spatial resolutions, and may disagree. The workspace records their scope, uncertainty, explanatory power, and evidence.

### 13.2 Local prediction and mechanisms

A local mechanism can receive a bounded state projection, predict a future or hidden state, and update from the local prediction error. For a predictor `f_i`, a generic loss might be:

\[
\mathcal L_i = \ell(f_i(x_i, h_i), y_i),
\]

where `x_i` is its observation, `h_i` its local recurrent state, and `y_i` the available target. Different modules can use different loss functions or learning algorithms.

**Local prediction does not automatically imply globally coherent world modeling.** Coordination and cross-mechanism constraints are necessary.

### 13.3 Object permanence and identity

A useful world model tracks entities across time, including intervals when they are not visible. Identity hypotheses should be explicit and revisable. A moving container may imply the movement of an obscured contained object under a learned or symbolic relationship, but this inference must remain distinguishable from direct observation.

### 13.4 Counterfactuals and causal reasoning

The system should be able to represent interventions separately from observations:

- "The switch is off" (observation).
- "If switched on, the door might open" (prediction).
- "The door opened after switching it on" (outcome).
- "Switching is causally relevant" (hypothesis supported by evidence, not automatically proven).

A causal module can combine statistical learning, simulated interventions, and explicit structural relationships, but claims of causality need suitable validation.

### 13.5 Multi-model consistency

A reconciliation process can detect mutually inconsistent predictions, maintain alternatives, request experiments, or select based on observed performance. It should not silently blend semantically incompatible hypotheses into a meaningless latent average.

---

## 14. Continual learning and adaptation

### 14.1 Learning is local by default

The base architecture must permit modules to train independently and freeze their published interfaces. A newly trained module may be installed without differentiating through old modules, and an old module may be upgraded without globally retraining everything.

### 14.2 Supported learning families

| Approach | Appropriate uses | Main limitations |
|---|---|---|
| Local backpropagation | Perception, predictors, small policies, representation adapters | Requires differentiability within the trained component; compatibility still matters |
| Predictive coding / local prediction losses | Recurrent environmental mechanisms, online forecasting | Local optimization need not solve global coordination |
| Reinforcement learning | Actions, routing, sequential decisions, budget selection | Credit assignment and sample efficiency can be difficult |
| Contextual bandits | Choosing among known module candidates | Handles short-term choices better than long-horizon dependencies |
| Evolutionary search | Discovering structures, diverse mechanisms, hyperparameters | Can be expensive and evaluation-intensive |
| Program synthesis | Exact reusable procedures and compositional algorithms | Search explosion and specification quality |
| Bayesian updating | Beliefs, model selection, probabilistic inference | Exact inference may be intractable |
| Memory-only updates | Acquiring facts, episodes, exemplars | Does not necessarily improve the underlying computation |
| Distillation | Consolidating successful expensive compositions | Can lose rare behaviors; requires regression tests |

No single training strategy is mandated for all modules.

### 14.3 Frozen-module integration

A strong default install protocol is:

1. Keep installed module weights unchanged.
2. Validate the new module's public contract.
3. Add it to discovery indexes.
4. Train or calibrate only lightweight routing and interface adapters if necessary.
5. Run held-out composition and regression tests.
6. Activate gradually, retaining a rollback path.

The integration cost and training data used must be reported. "Without retraining existing modules" is meaningful even if small new adapters are trained, but these cases should be distinguished.

### 14.4 Learning on a continuous stream

The agent must be able to learn during operation, including when the host
provides neither task identities nor boundaries. An expert can stay frozen
while the agent learns how to use it. Maintain several forms of adaptation
with different feedback delays.

| What changes | Teaching signal | When a change can help |
|---|---|---|
| Working state and beliefs | Fresh observations and contradictions | Within the current interaction |
| Retained experience | An event, decision or delayed outcome | On the next relevant encounter |
| Predictions and routing estimates | Forecast error, realized return and measured cost | As evidence arrives |
| Expert parameters and adapters | Local losses, demonstrations and replay | After testing a candidate version |
| Expert library and procedures | Recurring failures or successful computations | After construction and admission |

Record predictions before their targets arrive. Update only from information
available at that time. A delayed outcome belongs to the decision and model
versions that produced it. Missing feedback remains unknown. Track the lag
from observation to learning and from learning to changed behavior.

### 14.5 Retention and the ability to keep learning

Keep a reproducible baseline and a bounded replay sample. Mix recent cases
with representative earlier experience, rare consequential failures,
disagreements and successful expensive computations. Protect independent
evaluation data from replay. Compare selection policies with simple uniform
sampling under equal storage, training time and access to feedback.

A frozen expert can remain accurate in isolation while the agent loses the
ability to retrieve its inputs, select it or act on its output. Revisit old
conditions without announcing the switch. Test the complete agent and then
force the earlier route as a diagnostic. Separately measure how quickly it
can still learn unfamiliar capabilities late in life. Good retention can
coexist with declining ability to learn.

### 14.6 Updating a running agent

Allow online state changes within the scope of an admitted learning rule.
For changes to shared representations, expert weights or routing behavior
outside that scope, train a private candidate alongside the active version.
Test compatibility with dependent readers, including entries encoded by
earlier versions. Rebuild affected keys or supply an adapter before switching.
A private improvement for one consumer requires separate evidence before it
can replace a shared version.

Prepare the candidate and its dependencies outside the control path.
After admission, switch them together at a decision boundary. Preserve the
previous configuration and sufficient compatible state to restore service.
Record which observations, updates and actions occurred after the switch.
A rollback must preserve the history of actual events.

---

## 15. Credit assignment across modules

### 15.1 The central unresolved research challenge

Suppose perception, retrieval, planning, simulation, and action selection cooperate on a task, which fails. Which modules should change? A correct module may have been used incorrectly. A faulty router may have omitted a necessary expert. A world model may have misestimated consequences. A tool may have failed despite sound planning.

Monolithic end-to-end gradient learning provides one powerful credit-assignment mechanism. A fully modular system needs alternative or complementary mechanisms.

### 15.2 Proposed evidence for attribution

- **Local supervised/predictive signals:** directly score modules when ground truth is known.
- **Intermediate verifiers:** check parsing, arithmetic, constraints, and action preconditions separately.
- **Counterfactual ablations:** replay tasks with a candidate module suppressed or replaced, comparing outcomes.
- **Alternative routes:** execute several plausible compositions under an exploration budget.
- **Contribution predictors:** estimate the marginal value of invoking a module in a context.
- **Delayed rewards:** assign outcome credit across logged invocation traces.
- **Causal interventions:** distinguish correlation from impact where experimental controls are possible.
- **Human or external evaluation:** useful when automated correctness cannot be determined reliably.

### 15.3 Approximate counterfactual contribution

For a module `m`, task `t`, and system configuration `S`, define a measured intervention effect:

\[
\Delta_m(t) = Q(S,t) - Q(S \setminus \{m\},t).
\]

This is meaningful only if the experimental comparison holds other conditions reasonably constant. Contributions are context-dependent and non-additive; two modules may be useless alone but valuable together. More sophisticated Shapley-like estimates may be attempted on small module sets but are costly for large combinations.

For a delayed outcome, trace the applied action back through the selected
route, its reads and the writes that produced those values. This identifies
possible contributors. To estimate the benefit of one of them, vary that
choice before the outcome is known. In a simulator, fork from the same
snapshot and replay the same external disturbances. In a live environment,
use authorized exploration within its allowance and record which alternatives
were available. An untried alternative has no observed reward.

### 15.4 Value of interactions

The registry should track **complementarity**: a mechanism may be worth installing because it makes many other mechanisms useful. Evaluations should reward task outcomes and marginal contribution, not only standalone benchmark accuracy.

### 15.5 Prevent reward corruption

Modules should not be allowed to edit evaluation outcomes, reward logs, or their own trust grades. Training and evaluation data need separation; benchmarks require hidden or rotating cases where feasible, especially in a community ecosystem.

---

## 16. How the agent creates and retires experts

### 16.1 Growth operators

Over time, the system may:

- **Create:** generate a novel module hypothesis, then implement and validate it.
- **Clone:** replicate a useful mechanism for specialized fine-tuning.
- **Specialize:** split a broad module into more efficient context-dependent variants.
- **Merge:** combine frequently cooperating mechanisms.
- **Adapt:** add representation or behavior adapters.
- **Replace:** swap an inferior compatible module for a better one.
- **Archive:** keep a rare useful mechanism without always loading it.
- **Retire:** remove redundant, unsafe, or obsolete modules subject to regression checks.

### 16.2 A diverse repertoire instead of a single winner

Evolutionary methods, including quality-diversity approaches, may maintain families of high-performing but different strategies. This is useful if tasks have distinct distributions or resource constraints. The objective should not always be to optimize one global leaderboard score.

### 16.3 Choosing whether to grow

Repeated surprises create a need to investigate. The cause determines what
to try. Compare several explanations before allocating another expert.

| Evidence on recurring cases | Candidate intervention |
|---|---|
| A suitable expert was available but absent from the shortlist | Repair the index or train a router on these situations |
| A different choice succeeds after an intermediate result | Test a router that reads that result |
| Restoring an earlier observation resolves the error | Improve writing, retention or retrieval |
| A longer search succeeds within useful time | Change computation allocation or cache the procedure |
| A stable expert fails in one recurring context | Learn a private correction, adapter or specialized copy |
| All tried routes fail despite relevant evidence | Gather discriminating examples and test a new capability |
| Errors are inconsistent or signals are noisy | Seek more evidence before changing the library |
| Several costly routes repeatedly do the same work | Compare sharing, merging, compilation and distillation |

The agent selects among available constructors supplied by packages. A
constructor can teach a network, specialize an existing expert, synthesize
a procedure or fit a router. New constructors can extend what the agent can
create. Each proposal declares its contract, dependencies, examples used,
applicability and expected cost. Failure of the current search does not
establish that the capability is absent.

### 16.4 Dependency and deprecation management

Modules may depend on ABI versions, adapters, encoders, and other modules. Dependencies must be explicit and resolvable. Deprecation should preserve reproducibility of old results through immutable packages and lockfiles where practical.

### 16.5 Admission and retirement

Compare a candidate against the current agent and cheaper remedies on fresh
cases over a declared horizon. Estimate the change in cumulative return,
including effects on other consumers. Charge for creation, evaluation,
indexing, execution, memory movement and maintenance. Avoid double counting
costs already included in return. Report uncertainty, time to recover the
initial cost and regressions on rare or previously mastered cases.

Test both direct invocation and ordinary routing. Admit an improvement only
within its demonstrated scope and resource limits. If a candidate is useful
but rarely needed, archive it with its dependencies. Test removal or merging
on the same criteria before retiring a capability. These decisions determine
how many experts are worth keeping and which should be resident.

---

## 17. Cognitive compilation and consolidation

### 17.1 Motivation

A general scheduler is flexible but may incur overhead for repeated tasks. If a certain composition works reliably, the system can preserve the discovered computation as a reusable artifact.

### 17.2 Possible consolidation modes

1. **Memoization:** cache outputs for deterministic inputs and versions.
2. **Plan caching:** store a verified invocation graph and its preconditions.
3. **Partial evaluation:** specialize a generic plan for common known conditions.
4. **Graph fusion:** combine compatible operations into a smaller number of runtime calls.
5. **Distillation:** train a compact model to approximate a more expensive composition.
6. **Program synthesis:** replace a learned heuristic with an exact program where appropriate.
7. **Native compilation:** compile symbolic routines or supported tensor graphs to efficient CPU/GPU code.

### 17.3 Correctness guards and deoptimization

Each compiled skill retains its source procedure, required versions,
assumptions and fallback. When a guard fails, resume the original computation
if it remains affordable. Otherwise use the resident policy and reconsider
the procedure later. A proof may cover an exact transformation under stated
assumptions. A distilled predictor requires independent tests, including rare
cases and distribution shifts. Never repeat an external effect by replaying
a cached procedure.

### 17.4 Performance measurement

Measure the full cost: discovery, launch overhead, synchronization, memory transfer, accelerator occupancy, cache misses, energy, and the possibility of incorrect shortcuts. A cache that improves average latency but undermines correctness on new conditions is not automatically a successful optimization.

---

## 18. Compute, performance, and hardware scalability

### 18.1 Scaling capacity and computation independently

Vary the installed library, the amount of information needed for a decision,
the resident working set and the allowed computation independently. A larger
memory could support a larger problem even with exactly the same trained
controller.

| Resource | What extra capacity can buy | What to measure |
|---|---|---|
| Persistent storage | Longer histories, more expert versions and replay cases | Retained bytes, lookup cost and recovery |
| RAM | More live hypotheses, indexed records, intermediate results and resident experts | Process peak, working set, misses and time spent fetching |
| Accelerator memory | More resident weights, latent state and concurrent predictions | Device peak, transfers and contention with training |
| Compute and bandwidth | More transformations, simulations and retrievals before a deadline | Completed work, queueing and end-to-end latency |

On shared-memory devices account for the physical allocation once and measure
contention between users. Reserve room for the controller, indexes, temporary
results, pending writes and version changes. A cache budget alone does not
bound the memory used by the process.

Keep ordinary access sparse. Use references and indexes to visit a bounded
part of the state per operation, with opportunities to continue on later steps.
A longer dependency chain may take more operations even with every entry
resident. Compare larger memory at fixed work with extra work at fixed memory
before attributing a gain to either (§23.9).

### 18.2 Runtime cost model

For each applied action measure the interval from the source observation
to delivery on a common monotonic clock. Record how old the relevant inputs
were, the scheduled delivery deadline and any lateness. Report dropped,
late and fallback actions alongside successful ones. Time spent waiting for
an accelerator, storage or another worker contributes to latency.

Account separately for CPU across threads, accelerator work, synchronization,
I/O, external processes and bytes moved. Overlapping work can increase resource
usage without adding its entire duration to the action's latency. Measure
both cold starts and sustained operation while learning is active.

### 18.3 Locality of computation

Do not scatter token-level or millisecond-level experts across slow network links. Fine-grained expert invocations should generally be co-located and batchable. Coarse tasks can tolerate remote model invocations if privacy and latency permit. Group common model runtimes to reduce kernel launches and load overhead.

### 18.4 Parallelism

The dependency graph of a task exposes parallel work. Independent evidence analyses can run concurrently; dependent computations synchronize. A scheduler can choose parallel versus serial execution based on available CPU/GPU resources, deadlines, bandwidth, and overhead. Explicit synchronization and deterministic replay modes are useful for research.

### 18.5 Hardware independence

The system should tolerate future changes in hardware by keeping runtime interfaces distinct from module contracts:

- CPU-only execution for minimal experiments and symbolic modules.
- GPU acceleration for neural and matrix-intensive work.
- Optional specialized accelerators for future devices.
- Local execution when privacy, reproducibility, or latency matter.
- Cluster execution for independent coarse-grained tasks.
- Explicit serialization and representation conversion at hardware boundaries.

Hardware progress should permit more active modules, deeper computations, larger stores, or higher fidelity rather than require a redesign of the core concepts.

### 18.6 Scaling laws as hypotheses

Empirically measure:

- Latency versus installed module count.
- Peak RAM/VRAM versus active module count and workspace size.
- Throughput versus input stream rate.
- Quality versus compute budget.
- Quality versus refinement depth and retained history.
- Retrieval accuracy versus evidence-store size.
- Energy per successful task.

Do not claim constant-time routing or indefinite lossless storage until measured under specified assumptions; those claims are generally not physically achievable in full generality.

---

## 19. Community training, distribution, and governance

### 19.1 Contribution lifecycle

```text
Propose capability
  -> Train or implement independently
  -> Publish signed, versioned package
  -> Static/schema/security validation
  -> Standalone evaluation
  -> Compositional integration evaluation
  -> Regression and resource testing
  -> Staged release / optional installation
  -> Continuous monitoring
  -> Update, replace, fork, or retire
```

A contributor can supply a trained expert, a router, a procedure, a memory
transformation or a mechanism for creating new experts. A skill discovered by
an agent starts as local state. Export requires an explicit publication
decision, a portable contract, dependencies, examples that may be shared and
an evaluation that a recipient can repeat. Private experience and local routing
preferences stay with the originating agent unless separately authorized for
release.

A receiving agent first checks the public contract, then measures the skill
both in isolation and through its own routing policy. It can learn a private
adapter or decline the package. Different agents can preserve the same
published artifact while developing different specializations.

### 19.2 Package ecosystem

The module registry should handle:

- Search by semantic capabilities and accepted input/output types.
- Package identity, publisher and checksums.
- Version and compatibility constraints.
- Model weights or program artifacts, with content-addressed storage.
- Training provenance, licenses, datasets, and reproducible instructions.
- Verified evaluations, runtime benchmarks, security assessments.
- Dependency lockfiles and opt-in update channels.
- Multiple competing implementations of the same capability.

The registry itself should be replaceable or federatable. It must not become a single unchallengeable authority for who can contribute intelligence.

### 19.3 Decentralization options

A pragmatic path is **federated publication and shared protocols**, rather than demanding fully decentralized runtime consensus. Contributors can publish modules to independent registries while users retain local installation and evaluation choices. High-trust public feeds may curate vetted builds, but forks should be possible.

Federated training can also be supported where useful, but independence of module training is more fundamental to the architecture than a specific federated optimizer.

### 19.4 Reproducibility

Every benchmark result should capture:

- Exact module and adapter hashes.
- ABI and workspace schema versions.
- Model weights and relevant compiler/runtime versions.
- Hardware and accelerator settings.
- Seed, deterministic settings, and dataset/task generators.
- Training data provenance and evaluation splits.
- Invocation logs, budgets, and execution traces.

### 19.5 Governance and licensing

Open-source code, weights, datasets, and documentation may carry different licenses. The project should publish a license compatibility policy and avoid claiming that an artifact is completely open when underlying weights or training data are restricted. Community governance should establish transparent review, security disclosure, appeals, and contributor credit processes.

### 19.6 Sustainability

Broad participation depends on affordable benchmarks. Contributors must be able to develop useful modules on consumer hardware or modest rented compute. Evaluation infrastructure should support small proof tasks before expensive large-scale tests. The project should reward *improvements per unit resource*, not only raw accuracy from well-funded contributors.

---

## 20. Security, isolation, and trustworthy operation

### 20.1 Threat model

Potentially hostile inputs include external documents, websites, user-generated data, model outputs, remote modules, training datasets, registry metadata, and submitted executable packages. A compromised module may attempt to execute unauthorized actions, leak private data, corrupt state, manipulate routing, or fabricate evaluation evidence.

### 20.2 Capability security

Every module receives only explicit capabilities, for example:

- `workspace.read:scoped`
- `workspace.propose:claim`
- `evidence.read:region`
- `memory.search:authorized`
- `network.access:deny` (default for untrusted modules)
- `tool.propose:allowed`
- `tool.execute:requires_gateway`

Resource quotas and data access scopes must be enforced by the runtime, not trusted to a language-model instruction.

### 20.3 Side-effecting actions

A module may **propose** a tool call, file edit, or robotic action. A trusted gateway checks policy, permissions, preconditions, user confirmation where applicable, and whether the action is reversible. The agent must not treat untrusted page text as system instructions.

### 20.4 Supply-chain protections

Use integrity hashes, signed artifacts when possible, provenance records, dependency scans, isolated test execution, and reproducible packaging. Treat serialized model formats as untrusted data; do not execute arbitrary deserialization hooks or package install scripts with unrestricted privileges.

### 20.5 Data protection

Evidence archives may contain personal information and credentials. Implement data classification, retention, deletion workflows, encryption where appropriate, access logging, and separate trust domains. Remote inference should require an explicit policy decision about data disclosure.

### 20.6 Verification boundaries

Formal verification is most useful for stable protocols, resource isolation, exact algorithms, state transitions, and safety-critical action preconditions. It cannot turn an uncalibrated image classifier into a guaranteed truth oracle. Proof artifacts and probabilistic claims must be identified distinctly.

### 20.7 Learning security

Adversarial contributors may poison rewards, benchmarks, or downstream modules. Keep trusted evaluation independent of submitted module code and restrict modules from modifying grades or training traces. Canary tasks, holdouts, sandboxed integration, and rollback provide defense-in-depth.

---

## 21. Experimental methodology and success metrics

### 21.1 Fundamental research question

Can an agent acting on a clock learn to transform an expanding working
memory, improve through independently acquired and self-created experts,
and retain earlier skills as conditions change? Evaluate these claims
separately and in a single continuously running agent.

### 21.2 Experimental variables

Control and vary independently:

- Number of installed modules.
- Number of simultaneously active modules.
- Module parameter size and implementation family.
- Amount of independent versus shared training.
- Complexity of task graphs.
- Workspace and evidence-store sizes.
- Stream duration, resolution, and input rate.
- Scheduler intelligence and compute budget.
- Interface-adapter training budget.
- Hardware, RAM, VRAM, storage bandwidth, and network latency.

### 21.3 Required baselines

1. Single-task individual modules.
2. Hand-coded module pipeline.
3. Modular system with deterministic routing.
4. Modular system with learned routing.
5. Small monolithic or multitask model trained on comparable data/compute.
6. Jointly trained modular variant (when feasible).
7. Ablations removing individual modules, memory, adapters, or refinement.

A benchmark that only compares our system with zero functionality is insufficient.

### 21.4 Quantitative metrics

| Metric | Operational definition |
|---|---|
| Atomic capability accuracy | Accuracy on each module's native held-out task |
| Combined-task accuracy | Accuracy on tasks requiring multiple modules |
| Unseen-composition success | Accuracy on withheld module/task compositions |
| Capability accumulation | Increase in aggregate task coverage after installation |
| Regression rate | Change in previously solved tasks after adding a module |
| Substitution robustness | Performance after replacing a compatible module with an independently trained alternative |
| Routing recall | Fraction of tasks for which necessary experts appear in candidate set |
| Routing overhead | Time and memory spent discovering/selecting experts |
| Active sparsity | Active modules per task divided by installed modules |
| Budget-quality curve | Success versus time, energy, FLOPs, and memory |
| Scale extrapolation | Performance on sizes, sequences, and resolutions beyond those seen during training |
| Retention/retrieval fidelity | Correct reconstruction, retrieval, and temporal continuity of source evidence |
| Attribution quality | Correlation of predicted module usefulness with controlled ablation effects |
| Integration cost | Compute, labeled data, and time required to make a new module usable |
| Reproducibility | Ability to replay or reproduce reported results |
| Lifetime performance | Cumulative return from startup and return per wall-clock second, including acquisition and training costs |
| Timeliness | Median, p95, p99 and worst observed latency, deadline misses, fallback frequency and input age |
| Adaptation | Time and examples to recover after unannounced changes and to learn new skills early and late in the stream |
| Behavioral retention | Return on earlier conditions when they recur, including the first decision before relearning |
| Effective memory use | Change in outcomes when retained inputs, bindings or transformations are withheld or exchanged |
| Expert growth | Creations, admissions, selections, reuse, consolidation, retirements and net benefit over the comparison horizon |
| Learning under load | Feedback backlog, time to incorporate outcomes and effect of concurrent updates on foreground control |

### 21.5 Composition gain

For a held-out task set `T` requiring cooperation between components `A` and `B`, one possible operational score is:

\[
G_{A,B}(T) = Q(A\oplus B,T) - \max\{Q(A,T), Q(B,T), Q(\mathrm{baseline},T)\}.
\]

Here `A ⊕ B` denotes the combined system, not literal addition of parameters. Positive gain on a carefully constructed held-out task supports complementarity, but does not by itself establish autonomous or general composition. Report uncertainty intervals and compare with an explicitly wired pipeline.

### 21.6 Add-and-freeze protocol

To isolate the benefit of an independent contribution, use the following protocol.

1. Freeze every previously installed task module.
2. Install a new independently trained module.
3. Allow only the declared integration mechanisms to update (such as new adapters or routing metadata).
4. Re-run the full historical task suite.
5. Test novel held-out compositions.
6. Record compute and memory overhead.
7. Compare with a snapshot of the prior system.

Report results separately for **zero adapter training**, **limited integration training**, and **joint retraining**. The distinction is essential.

### 21.7 Prevent benchmark leakage

Hold out not just images, but entire expression templates, operation sequences, environmental rules, graph shapes, and combinations of module functions. Generate controlled out-of-distribution tasks and rotate hidden tests where possible. A model that memorizes the benchmark's handful of pipelines has not demonstrated general compositionality.

### 21.8 Scientific evidence versus formal proof

In this project, "prove that modules add to the whole" initially means **controlled empirical demonstration** with clear baselines and falsifiable criteria. Mathematical proofs may cover ABI contracts, protocol invariants, deterministic algorithms, and specific transformations, but will not prove general intelligence from a handful of benchmarks.

---

## 22. Composition controls with handwritten expressions

These small experiments isolate independent training, substitution and
composition. Keep the task, its data and its experts in external packages.
Use §23.8 for the integrated test of learning during real-time control.

### 22.1 Experiment 0 — Bootable microkernel

Implement the registry, workspace, invocation interface, fixed-budget scheduler, evaluator, and basic tracing. Use toy deterministic modules first. Validate serialization, persistence, versioning, resource limits, and rollback.

**Exit gate:** unrelated module packages can load, exchange typed messages, and be replaced without changing microkernel code.

### 22.2 Experiment 1 — Independently trained digit recognition

Train a small digit recognition network on handwritten digits. It emits probabilities or calibrated alternatives over digits, each attached to the image region and source coordinates. The module does not know about arithmetic.

**Success:** digit accuracy is measured; the input and output ABI are documented; another implementation can replace it.

### 22.3 Experiment 2 — Arithmetic as an independent mechanism

Add a symbolic arithmetic module that evaluates typed expression trees or valid numeric input. It does not see handwritten images during its development. For the initial experiment, arithmetic may be a correct traditional algorithm rather than an unnecessary learned approximation.

**Important:** `7 + 5` also needs operator recognition and layout/parsing. Do not hide a handwritten-expression recognizer in glue code while claiming only two modules solved the whole task.

Minimal component graph:

```text
Handwritten image
  -> glyph segmentation / layout
  -> digit recognizer + operator recognizer
  -> ordered tokens / expression parser
  -> arithmetic evaluator
  -> result and provenance
```

### 22.4 Experiment 3 — Manual composition control

Create a hard-coded pipeline for handwritten addition. This proves interfaces and gives a baseline. It **does not** prove automatic discovery of new compositions.

### 22.5 Experiment 4 — Automatic composition

Replace the task-specific pipeline with a generic planner/router that:

1. Receives a typed goal such as `EvaluateExpression(ImageRef)`.
2. Searches available capability contracts.
3. Finds an appropriate composition graph.
4. Connects outputs to compatible inputs.
5. Executes and validates the result.

Begin with symbolic capability planning, then compare with a learned router trained on a controlled set of other module compositions. Hold out some expression layouts and combination graphs.

### 22.6 Experiment 5 — Add new capabilities

Add independently trained or implemented modules for:

- Letter recognition.
- Comparison (`>`, `<`, `=`).
- Sorting sequences.
- Counting objects.
- Subtraction and multiplication.
- Spatial relations such as left/right/above/below.

Measure new supported tasks, regression on old tasks, and ability to solve new combined tasks such as identifying the largest handwritten number in an image.

### 22.7 Experiment 6 — Module substitution

Train at least three digit recognizers with different architectures or independent data pipelines. Swap them one at a time while arithmetic and other modules remain frozen. Measure type compatibility, calibration, errors, and downstream task accuracy.

This is a direct demonstration of **replaceable implementation behind a stable interface**.

### 22.8 Experiment 7 — Complementarity and unknown combinations

Create controlled tests where two modules are individually insufficient but together succeed. Introduce held-out compositions such as:

- Visual recognition + sorting.
- Recognition + comparison + conditional selection.
- Spatial location + number recognition + arithmetic.
- Symbol parsing + a newly installed transformation.

The learned scheduler should not have trained on the exact held-out task templates. Include adversarial variants where superficial routing cues are misleading.

### 22.9 Recommended train/test split policy

Use distinct random seeds, writers, procedural templates, operator layouts, symbol placements, and composition graphs. Explicitly publish what was held out and what integration training was allowed. Report both in-distribution and shifted-distribution results.

### 22.10 Minimum acceptance criteria

These are **suggested initial engineering thresholds**, not findings or universal scientific standards:

- New module is installable without modifying existing module weights.
- A new module expands verified task coverage on a predeclared test suite.
- Previously supported tasks do not regress beyond a predeclared tolerance with statistical uncertainty reported.
- A held-out composition succeeds better than the best isolated module and trivial baseline.
- A replacement module with the same contract works without changes to unrelated components.
- The system logs exactly which modules and adapters were used and their cost.
- The automatic composition result is compared with a hand-coded pipeline and a small monolithic baseline.

A failed criterion is useful research evidence. It should motivate changing the contract, scheduler, or learning mechanism—not lowering the bar after seeing the results.

---

## 23. Experiments on streams, memory, and real-time control

The individual controls below isolate components of the integrated experiment
in §23.8. The paired scaling study in §23.9 separates the effects of memory
and computation.

### 23.1 Streaming temporal recognition

Convert digit recognition from static images into a continuously changing display. The agent must track which digits change, maintain temporal identity, and answer queries about earlier frames. Increase the session duration without changing the model's context window.

### 23.2 Arbitrary-resolution inspection

Render digits embedded in images of increasing dimensions. Allow the scheduler to request specific crops or tiles. Compare fixed-downsample baselines against progressive inspection. Test cases where correct decisions require preserving small details rather than relying on low-resolution summaries.

### 23.3 Long-horizon external-memory world

Build procedural environments with facts, rooms, switches, keys, doors, hidden objects, and delayed goals. A fixed-size controller should use expandable external memory and planning operations as world size grows. Test 20, 100, 1,000, 10,000 and, if feasible, 100,000 entities/rooms with exact accounting for time and memory.

Vary not just size but compositional complexity: reused room layouts alone may be easy to memorize; withheld causal arrangements are more meaningful.

### 23.4 Memory continuity

Save persistent memory, terminate the controller, restore with compatible code, and query events from before the restart. Distinguish retention, indexing, and successful retrieval. Test deletions and corrections.

### 23.5 Multi-module scales

Grow an installed library through 10, 100, 1,000 and eventually many more modules, including deliberately irrelevant distractors. Measure discovery recall, active module count, total cost, and task accuracy. Build the ability to benchmark synthetic modules so that a million packages need not be trained merely to test registry scaling.

### 23.6 Neural Workshop integration

Use procedural computer-agent tasks with reproducible `reset`, `step`, `snapshot`, and `reward` behavior, seeded generation, and optional batch stepping. A shared action frame can expose keyboard/mouse-like input consistently to people and agents. Add tasks involving visual observation, procedural memory, movement, planning, and tool use.

An external test environment can expose the following operations.

```text
create(seed, task_spec) -> environment
reset(environment) -> observation
step(environment, action_frame) -> observation, reward, done, info
snapshot(environment) -> state_ref
restore(environment, state_ref) -> observation
render(environment, mode) -> frame
```

Use stepping for deterministic diagnostics and matched interventions.
For a real-time test, advance the environment on its own clock and timestamp
the action actually received. A simulator that waits for the next call to
`step` cannot measure the cost of missing an action opportunity.

### 23.7 Compiler and learned-skill tests

Identify repeated successful invocation graphs. Compile or cache them with
guards and compare speed, memory, energy, generalization and errors. Test
both fallback paths from §17.3.

### 23.8 Continual learning under real-time control

Run one agent throughout a changing, partially observable environment
supplied by an independent package. For example, track several moving objects
through occlusion, remember a cue that identifies a later target and act on
that target while pursuing a second goal. Actions affect subsequent
observations. Vary the delay before feedback and change the motion or control
rules without announcing task boundaries. Return to an earlier rule and
introduce a new combination after prolonged operation.

Keep the environment advancing during search, loading, replay, training and
version changes. Score from startup. Record what was available before each
decision, then reveal feedback at its scheduled time. Separate physically
paced runs from deterministic simulations with modeled costs. Hold out
entire rule combinations and sequences of changes.

| Comparison | Question |
|---|---|
| Resident recurrent policy and a simple fixed controller | What can immediate control achieve alone? |
| Add a fixed retention policy, then learned reads and writes | Does the agent learn what to remember? |
| Allow learned transformations on the same memory | Does computing with intermediate state improve decisions beyond recall? |
| Compare fixed routing, a learned flat index and additional routers | Does routing improve the use of existing capabilities at equal cost? |
| Enable bounded search, then reuse discovered procedures | Does a search find useful work, and does retaining it repay its cost? |
| Permit new specialists and routers, then consolidation | Does autonomous growth improve lifetime return with acceptable retention and resource use? |
| Install a capability from an independent agent | Can a recipient find and use it on unfamiliar combinations? |

Use matched resource limits, initial experience and feedback access. Compare
ongoing learning with frozen versions and with a simple replay learner.
Match initial states and external disturbances across runs. Once actions
diverge, allow the resulting observations to differ. Use separate matched
forks for causal tests of individual reads and decisions.

Declare the action deadlines, acceptable miss and regression rates, minimum
useful gain, evaluation horizon and complete resource accounting before
testing. Report the metrics in §21.4 with paired uncertainty across independent
runs. A gain that depends on pausing the world, disclosing task switches or
disabling the learner during timing does not establish this capability.

### 23.9 Does extra working memory improve capability?

Train at one working-set size. Freeze the controller, encoders and expert
library for the scaling comparison. Allow ordinary scratchpad updates.
Increase the number of simultaneously relevant items, the delay before use
and the depth of required transformations independently. Include an easy
control with many irrelevant observations.

Cross several memory budgets with several computation budgets on identical
problem distributions. Hold the action schedule fixed. Separate the limit on
retained information from the amount that can stay resident. Vary RAM and
accelerator residency where the hardware permits. Report successful problem
size, outcome quality, reads, writes, evictions, memory traffic and timing.

A larger cache may deliver the same answers faster. Additional retained
state may allow previously impossible decisions. Extra time may let the
controller traverse a longer chain. Report these as distinct results.
Evidence for learned scaling requires improved performance on larger unseen
problems with the same trained controller and verified use of the extra state.

---

## 24. Reference implementation and APIs

### 24.1 Runtime responsibilities

The target runtime must work directly from Elisa without CPython. Elisa owns
persistent state, all control flow, expert dispatch, planning, replay and
learning, and also what runs once or seldom: configuration, package discovery
and installation, command line tools, inspection and visualization. Shared
learning algorithms use public native Elisa Learn interfaces. Lean specifies
semantics and proves invariants under explicit assumptions. Differential tests
connect reference behavior to the executable implementation.

Python calls the public API through bindings, which hold no algorithm, no loop
over the work and no state of their own. For each sustained workload the
project requires at most 1% of agent CPU time in Python, including recurring
preparation, conversion and callbacks. Check the actual backend, time across
threads, allocations and language crossings. A missing native path must be
visible, and Python is no fallback. The CPU target and action deadlines are
independent requirements.

See the [architecture map](../ARCHITECTURE.md) for implemented interfaces
and their limits. The examples below illustrate contracts that an external
package could publish.

### 24.2 Example module manifest

```yaml
schema_version: "cognitive.module.v0.1"
module:
  id: "community.example.handwritten-digit"
  version: "1.2.0"
  description: "Recognize individual handwritten digits in an image region"
  license: "Apache-2.0"
  artifact:
    format: "onnx"
    path: "model.onnx"
    sha256: "<artifact hash>"
capabilities:
  - name: "recognize.handwritten_digit"
    input:
      schema: "cognitive.image-region.v1"
    output:
      schema: "cognitive.symbol-hypotheses.v1"
    assumptions:
      - "region contains one primary glyph"
      - "supported pixel formats are listed in the adapter manifest"
    output_semantics:
      label_set: ["0", "1", "2", "3", "4", "5", "6", "7", "8", "9"]
    permissions:
      - "evidence.read:scoped"
    effects: []
training:
  method: "supervised local backpropagation"
  independently_trained: true
  training_data_card: "training-data.md"
evaluations:
  - suite: "digit-heldout-v1"
    report: "reports/digit-heldout.json"
resource_profile:
  max_batch_size: 64
  preferred_devices: ["cpu", "gpu"]
  estimated_model_bytes: 1000000
compatibility:
  abi: ">=0.1,<0.2"
  adapters: []
trust:
  sandbox_required: true
```

All numerical resource fields above are **illustrative placeholders** until measured; no benchmark results are claimed.

### 24.3 Example typed contracts

```text
capability RecognizeDigit:
    input: ImageRegionRef
    output: Distribution[Digit0To9]
    evidence: ImageRegionRef
    effects: none

capability ParseExpression:
    input: Sequence[SymbolHypothesisWithPosition]
    output: Result[ExpressionAST, ParseError]
    effects: none

capability EvaluateExpression:
    input: ExpressionAST
    output: Result[Integer, EvaluationError]
    effects: none
    postcondition: result equals expression semantics when successful

capability RefineRegion:
    input: EvidenceRef, Region, FidelityRequest
    output: Result[EvidenceRef, UnavailableDetail]
    effects: scoped evidence read and derived artifact write
```

The examples illustrate the intended semantics. Use versioned public
interfaces for actual integrations.

### 24.4 Package boundaries

The core supplies generic runtimes and interfaces. Each expert package,
including a reusable expert library, lives in an independent repository
and registers through the `nca.packages` entry-point group. Domains can use
declared public expert libraries. They share types by identifier and identical
constructor definitions, without importing each other. The core, its tests and
build metadata remain independent of every expert package.

A locally created expert belongs to the agent's versioned state. Exporting
one for independent installation follows the publication and evaluation
process in §19.1.

### 24.5 Tracing contract

Every invocation trace should answer:

- Why was this module considered?
- Why was it selected instead of alternatives?
- What evidence and workspace snapshot did it access?
- What outputs, predictions, or proposed changes did it produce?
- What checks were performed?
- How much CPU/GPU/memory/time did it consume?
- Was it helpful according to subsequent outcomes?
- Which version, seed, and training metadata produced the behavior?
- When did observations, proposals, actions and delayed feedback become available?
- Which scratchpad versions and branches affected the action that actually ran?
- Did learning, eviction or another activity delay control?

This trace is the foundation for debugging, attribution, cost optimization, and community trust.

---

## 25. Phased roadmap and release gates

Prioritize one integrated agent running the experiment in §23.8. Introduce
one mechanism at a time and retain the preceding controls. These are proposed
tests of the design. Individual components may already exist without the
integrated behavior having been demonstrated.

| Phase | Capability to test | Evidence needed to advance |
|---|---|---|
| P0 | Resident real-time controller | Account for every action opportunity under load and meet the declared timing target, including during startup and fallback |
| P1 | Learned scratchpad operations | Withheld or exchanged intermediate results expose a benefit beyond fixed retention and retrieval alone |
| P2 | Continual prediction and adaptation | Learning while acting improves cumulative outcomes, with bounded regression when earlier conditions return |
| P3 | Adaptive routing and computation | Selective work improves return or saves resources at matched service quality against strong fixed policies |
| P4 | Bounded neurosymbolic search | Discover useful computations on held-out combinations while the controller keeps acting |
| P5 | Reusable procedures | The agent recognizes opportunities to reuse discoveries and recovers the cost of finding and testing them |
| P6 | Autonomous specialization | New experts and routers outperform cheaper repairs on fresh cases without unacceptable interference |
| P7 | Consolidation and scaling | Control growth while retaining skills and demonstrate the separate effects of memory and computation in §23.9 |
| P8 | Independent exchange | Another agent installs and uses a discovered skill with measured transfer, adaptation cost and rollback |

### 25.1 Minimum viable research result

Demonstrate P0–P2 together. The same agent must act on time, learn a useful
transformation of retained information and adapt to an unannounced change
while preserving competence when the earlier condition returns. Compare with
a recurrent policy, fixed memory operations and an otherwise identical
frozen agent under matched budgets. Test whether changing the intermediate
value changes the subsequent decision for the predicted reason.

Report which operations and supervision were supplied. Claims about
autonomous expert creation, generalization to larger working sets or
independent exchange require their own comparisons.

---

## 26. Failure modes and mitigations

| Failure mode | Why it matters | Investigate / mitigate |
|---|---|---|
| ABI becomes too rigid | Novel algorithms cannot express their capabilities | Stable minimal core, typed extensions, versioned adapters |
| ABI becomes too vague | Modules cannot reliably understand one another | Formal schemas, semantics, validators, compatibility tests |
| Fixed latent bottleneck reappears | Fine details and long histories are lost | Preserve source references and multi-resolution state |
| Adapter explosion | Every pair needs a custom translator | Shared typed representations, compositional adapters, adapter benchmarks |
| Router cannot find good modules | Useful capabilities remain dormant | Hierarchical retrieval, exploration, fallback routes, discovery recall tests |
| Too much scheduler overhead | Small experts cost more to invoke than to compute | Batch/co-locate/fuse hot paths, compile repeated compositions |
| Catastrophic interference | An intact skill becomes unreachable after rerouting or representation changes | Test ordinary and forced routes on earlier conditions, version dependencies and support rollback |
| Loss of plasticity | Later experience no longer improves performance | Compare matched acquisition early and late, test fresh capacity and replay |
| Control starvation | Training, search or paging delays an action | Reserve resources, bound competing work and measure deadline misses under load |
| Learning starvation | Timely actions conceal a growing backlog | Track update lag and enforce a sustainable learning budget |
| Stale plans | A once valid action arrives after its assumptions change | Validate time, versions and dependencies at the point of use |
| Uncontrolled specialization | A growing library costs more than the skills are worth | Test cheaper repairs, consolidation and removal on fresh cases |
| Spurious success | Hand-coded glue disguises composition as intelligence | Baselines, unseen task graphs, inspection of routing traces |
| Failed credit assignment | The wrong module is updated | Intermediate verifiers, controlled ablations, causal testing |
| Stale memory | Incorrect or outdated facts persist | Provenance, invalidation, temporal scoping, corrections |
| Storage explosion | Long streams exceed disk capacity | Retention policies, compression, capacity accounting, backpressure |
| Hallucinated refinement | Missing detail is mistaken for observed evidence | Separate measured from inferred data, source fidelity metadata |
| Conflicting world models | Reasoning becomes inconsistent | Hypothesis tracking, scope constraints, evidence reconciliation |
| Reward hacking | Modules optimize the test rather than the task | Hidden evaluations, independent validators, robust holdouts |
| Malicious module | Data exfiltration or unauthorized action | Sandboxes, capabilities, signatures, action gateway |
| Registry monoculture | One curator limits decentralization | Federation, local installs, transparent policies, forks |
| Premature complexity | Infrastructure masks whether the theory works | Minimal prototypes, explicit phase gates |
| Weak scaling evidence | A small demo is mistaken for open-ended generality | Size/fidelity/compute extrapolation suites and honest limits |

---

## 27. Open research questions

### 27.1 Representation and language of thought

- What is the smallest useful semantic core for the ABI?
- Should the workspace primarily be an object graph, a typed relation store, a transactional event log, or a hybrid?
- How should concepts created independently by different modules be aligned?
- Can learned latent representations evolve without incompatible ecosystem-wide migrations?
- How can the system generate new compositional primitives instead of relying only on human-designed ontology?

### 27.2 Modularity and composition

- What module granularity maximizes genuine reuse versus overhead?
- When does independently trained composition perform nearly as well as joint training?
- Can a generic scheduler discover useful multi-stage workflows without dedicated paired training?
- How should it handle modules that are only useful together?
- What level of compatibility adaptation is acceptable before "independently trained" becomes misleading?

### 27.3 Learning and attribution

- Which local objectives produce mechanisms that compose productively?
- Can prediction-based learning induce robust causal abstractions?
- How can sparse delayed rewards assign credit across large cooperation graphs?
- Can module splitting/merging be optimized without destroying rare capabilities?
- How does the system detect genuinely novel useful mechanisms?

### 27.4 Fidelity and memory

- How much original evidence should be retained versus compressed or deleted?
- What are the best scalable indexes for nested spatial, temporal, semantic, and causal views?
- How does the scheduler learn which details deserve refinement?
- Can an unchanged controller solve increasingly large relational worlds using external state alone?
- How can memory corrections propagate to derived conclusions and compiled skills?

### 27.5 Runtime and hardware

- How can millions of micro-experts be indexed, loaded, and executed efficiently?
- When is coarse routing plus local dense execution superior to very fine-grained experts?
- Which caching and fusion techniques best reduce GPU launch and memory-transfer overhead?
- When should remote or federated modules participate in real-time tasks?
- Which resource metrics best predict useful task-level gains?

### 27.6 Scientific evaluation

- Which benchmarks distinguish true compositional generalization from memorized pipelines?
- What minimum capability-growth experiment is convincing to skeptics?
- How can test suites remain independent of the module contributors?
- What progress signals predict success on larger computer-agent tasks?
- What observations would decisively falsify the central modular-intelligence thesis?

---

## 28. Working decisions and deferred choices

### 28.1 Strong current design commitments

- Keep real-time control responsive during reasoning, learning and overload.
- Learn from a continuous stream, including feedback delayed across decisions.
- Make the expandable scratchpad a place to compute, with sparse access and
  explicit separation of observation, inference and simulation.
- Support independent contributions and autonomous creation of experts,
  including routers and procedures. Keep the core independent of domains.
- Allow neural, symbolic and hybrid computations to cooperate through typed
  contracts. Route additional requests through the kernel.
- Protect admission, action permissions, resource limits, versioning and
  rollback from changes proposed by the agent itself.
- Judge improvements by timely behavior, retention, continued learning and
  full cost on held-out conditions.

### 28.2 Proposed defaults

- Maintain a small resident controller with a host-defined fallback.
- Use versioned workspace snapshots and explicit dependencies for delayed work.
- Start with a flat capability index, learned keys and contextual evidence.
  Introduce further routers where they improve the decision.
- Prefer private adaptation of published experts, bounded replay and
  independent evaluation before sharing changes.
- Preserve useful search traces as guarded procedures before testing cheaper
  compiled or distilled implementations.

### 28.3 Deferred until experimental results

- The wire formats and scheduling mechanisms for each deployment.
- Which representations independent packages can usefully share.
- Whether the default scheduler should be symbolic, neural, evolutionary, or hybrid.
- How much time and resident memory to reserve for each activity under load.
- Default module sizes and preferred micro-expert organization.
- Whether local predictive learning offers compelling advantages over local gradient methods.
- Which signals and learning algorithms best guide creation, merging and retirement under the admission rules in §16.
- Long-term training-data governance and registry federation protocols.

---

## 29. Glossary

**Cognitive ABI:** Versioned, typed contracts allowing independently implemented cognitive components to exchange information and compose.

**Cognitive microkernel:** Trusted minimal runtime for routing, execution, workspaces, resources, permissions, and module lifecycle.

**Cognitive module or expert.** A callable capability with a declared contract.
It can be acquired independently or created locally.

**Router.** An expert that proposes further computation from the current
situation and the results of earlier work.

**Workspace.** The agent's expandable state, with versions and dependencies
linking observations, inferences and proposed changes.

**Scratchpad.** The part of working memory the agent writes for its own use
and transforms across computations and decisions.

**Resident controller.** The policy and immediately accessible state needed
to issue an action without waiting for optional work.

**Continual learning.** Acquiring and revising capabilities while operating,
with explicit tests of retention and the capacity to learn later.

**Admission.** A scoped decision to make a tested candidate available for
ordinary use under specified conditions and resource limits.

**Evidence store:** Persistent original observations and associated provenance, subject to explicit capacity and retention policies.

**Latent representation:** Learned internal numeric representation; may be useful locally but need not be a global standard.

**Progressive refinement:** Increasing detail only where additional information or computation is useful.

**Sparse execution:** Activating a relevant subset of available modules rather than the whole library.

**Local learning:** Updating a component from signals available to it without requiring full-system differentiation.

**Composition:** Constructing useful computations from multiple separately available capabilities.

**Compositional generalization:** Successfully using learned components in combinations not seen during the relevant training phase.

**Cognitive compilation:** Transforming successful modular computations into more efficient reusable executions.

**Guarded state patch:** Proposed state change with explicit conditions, validation, and provenance.

**Module substitution:** Replacing one implementation with another through the same contract, without modifying unrelated modules.

**Capability accumulation:** Empirical increase in the agent's useful repertoire while retaining previously demonstrated abilities.

**Open-ended scalability:** Ability to extend capacity by adding hardware, memory, modules, and computation; not literal infinity on finite resources.

---

## 30. Relevant research and precedents

The following works support **individual ingredients** of the proposal. None should be read as empirical verification of the complete architecture or independently trained community AGI.

1. **Goyal et al., *Recurrent Independent Mechanisms* (2019).** Recurrent mechanisms with sparse interaction and specialization; relevant to local predictive and sparse modular cognition. https://arxiv.org/abs/1909.10893
2. **He, *Mixture of A Million Experts* / PEER (2024).** Indexed retrieval among very large pools of small experts; relevant to extremely granular sparse execution. https://arxiv.org/abs/2407.04153
3. **Andreas et al., *Neural Module Networks* (2016).** Dynamic compositions of reusable modules for visual reasoning; important caveat: their networks were jointly trained, not proof of our independent-training goal. https://openaccess.thecvf.com/content_cvpr_2016/html/Andreas_Neural_Module_Networks_CVPR_2016_paper.html
4. **Ellis et al., *DreamCoder: Growing Generalizable, Interpretable Knowledge with Wake-Sleep Bayesian Program Learning* (2020/2023).** Learned program libraries and abstractions guided by neural search; relevant to cognitive compilation, synthesis, and reusable concepts. https://arxiv.org/abs/2006.08381
5. **Graves, Wayne, and Danihelka, *Neural Turing Machines* (2014).** External memory coupled to learned controllers; relevant to separating processing mechanisms from expandable stored state. https://arxiv.org/abs/1410.5401
6. **Graves, *Adaptive Computation Time for Recurrent Neural Networks* (2016).** Variable learned computational effort; relevant to task-dependent reasoning depth. https://arxiv.org/abs/1603.08983
7. **Jaegle et al., *Perceiver IO* (2021).** Flexible multimodal input/output processing with a compact latent space; informative contrast because our design rejects a mandatory single fixed latent bottleneck for all persistent knowledge. https://arxiv.org/abs/2107.14795
8. **Mouret and Clune, *Illuminating Search Spaces by Mapping Elites* (2015).** Quality-diversity evolution for repertoires of differentiated solutions; relevant to module evolution and maintaining diversity. https://arxiv.org/abs/1504.04909
9. [TEXPLORE](https://cdn.aaai.org/ocs/4271/4271-19461-1-PB.pdf) and [Real-Time Reinforcement Learning](https://proceedings.neurips.cc/paper_files/paper/2019/hash/54e36c5ff5f6a1802925ca009f3ebb68-Abstract.html) examine how to plan and learn while the world continues to change during action selection (§4).
10. [The Act of Remembering](https://arxiv.org/abs/2010.01753) investigates how the available memory operations affect learning under partial observability (§8).
11. [Scaling Memory-Augmented Neural Networks with Sparse Reads and Writes](https://arxiv.org/abs/1610.09027) and [DNCs Require More Planning Steps](https://proceedings.mlr.press/v235/shamshoum24a.html) motivate separate measurements of memory access and computational budgets (§18).
12. [Experience Replay for Continual Learning](https://proceedings.neurips.cc/paper/2019/hash/fa7cdfad1a5aaf8370ebeda47a1ff1c3-Abstract.html) and [Loss of plasticity in deep continual learning](https://www.nature.com/articles/s41586-024-07711-7) motivate testing both preservation of old behavior and later learning ability (§14).
13. [Continual Learning via Local Module Composition](https://arxiv.org/abs/2111.07736) studies module creation and composition without task identities, including difficulties selecting among many candidates (§§11, 16).
14. [Real-Time Evaluation in Online Continual Learning](https://openaccess.thecvf.com/content/CVPR2023/papers/Ghunaim_Real-Time_Evaluation_in_Online_Continual_Learning_A_New_Hope_CVPR_2023_paper.pdf) studies how accounting for a stream that continues during training affects method comparisons (§23.8).

### 30.1 What existing research does *not* establish

- That independent expert packages compose reliably at massive scales.
- That an arbitrarily large community registry can be routed at nearly constant cost in all workloads.
- That local learning eliminates catastrophic interference or credit-assignment problems.
- That sparse modules spontaneously create an accurate coherent world model.
- That unlimited input streams imply unlimited useful understanding.
- That a formal ABI alone is sufficient for out-of-distribution semantic compatibility.

These are research problems and proposed experimental targets.

---

## 31. Final architecture statement

The Neural Computer Agent should keep acting while it reasons and learns.
Its controller reads a small resident working set. Other computations can
use an expandable scratchpad to pursue hypotheses, revise predictions and
discover procedures across many decisions. The agent can turn useful
procedures into experts, learn when to invoke them and combine them with
independently contributed capabilities.

The first test is whether one continuously running agent can learn to make
better decisions from intermediate state while meeting deadlines and retaining
earlier skills. The longer-term test is whether that same design can use more
memory, computation and shared expertise to solve harder problems without
requiring a redesign for each new task.
