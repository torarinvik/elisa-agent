# Artificial Intelligence Capability Framework (AICF)

**Version:** 0.2 — consolidated draft specification  
**Date:** 2026-12-06  
**Status:** Proposed engineering and research standard; not an empirically validated certification standard.

## Contents

1. [Purpose and principles](#1-purpose-and-principles)
2. [Measurement model and terminology](#2-measurement-model-and-terminology)
3. [Intelligence ladder and certification gates](#3-intelligence-ladder-and-certification-gates)
4. [Cognitive capability catalogue](#4-cognitive-capability-catalogue)
5. [Generalization grades and difficulty](#5-generalization-grades-and-difficulty)
6. [Performance measurements](#6-performance-measurements)
7. [Evaluation and statistical certification](#7-evaluation-and-statistical-certification)
8. [Cognitive Capability Index and profiles](#8-cognitive-capability-index-and-profiles)
9. [Human reference levels and AGI](#9-human-reference-levels-and-agi)
10. [Supplementary scales](#10-supplementary-scales)
11. [Benchmark specification and example](#11-benchmark-specification-and-example)
12. [Evaluation integrity](#12-evaluation-integrity)
13. [Development roadmap and longitudinal tracking](#13-development-roadmap-and-longitudinal-tracking)
14. [Implementation and validation](#14-implementation-and-validation)
15. [Scientific foundations](#15-scientific-foundations)
16. [Versioning and open decisions](#16-versioning-and-open-decisions)

## 1. Purpose and principles

AICF measures demonstrated cognitive competence in artificial systems, from passive information storage and elementary computation to broad superhuman performance. It is independent of model size, architecture, learning algorithm, natural language and physical embodiment. It applies to neural, symbolic, neuro-symbolic, reinforcement-learning and other systems.

The framework answers five questions:

- What can the system reliably do?
- At what difficulty and degree of novelty?
- How efficiently does it acquire, adapt and retain capabilities?
- What resources, prior knowledge and assistance does it require?
- Which capabilities remain missing, untested or bottlenecked?

A calculator may outperform a person in arithmetic without demonstrating general intelligence. A chess engine may exhibit sophisticated planning in chess without learning unfamiliar games. A high score in one domain must never conceal a missing prerequisite elsewhere.

| Principle | Requirement |
|---|---|
| Objectivity | Claims require observable, verifiable evidence. |
| Reproducibility | Independent evaluators must be able to reproduce the protocol and results. |
| Generalization | Memorized solutions do not establish novel-task competence. |
| Non-compensation | High performance cannot compensate for unmet mandatory gates. |
| Architecture independence | No internal algorithm or representation is mandated. |
| Language independence | Nonlinguistic test interfaces must be available where feasible. |
| Resource accounting | Report training, inference, memory, tools and human assistance. |
| Open-endedness | Difficulty and performance measurements must allow growth beyond humans. |
| Version stability | Rules and benchmarks must be fixed and identified for each evaluation. |
| Falsifiability | Every claim must specify observable conditions that would invalidate it. |

**Core distinction:** skill, cognitive capability, breadth, learning efficiency, autonomy, computational power and safety are different quantities. No single scalar fully describes intelligence.

The tiers express an engineering progression, not a proven universal developmental sequence or a claim about consciousness. Individual capabilities can develop in different orders.

## 2. Measurement model and terminology

| Quantity | Meaning |
|---|---|
| Domain | Group of 20 related capabilities. |
| Capability | Stable, individually identified observable cognitive competence. |
| Task instance | One concrete problem, environment or episode. |
| Task family | A class of instances sharing a generative structure or mechanism. Changing only random seeds, colors or names does not create a new family. |
| Grade (G0–G5) | Breadth of generalization demonstrated by a capability. |
| Difficulty (D1–D5+) | Complexity or load within a specified task family; independent of grade. |
| Trial | One scored independent instance or episode, including its permitted learning phase if applicable. |
| Performance | Observed success, cost, latency and other quantitative outcomes. |
| Certification | Evidence that all preregistered gates for a claim have been met. |
| Profile | Vector of capability grades, difficulty frontiers, performance and uncertainty. |
| Tier | Cumulative developmental milestone derived from mandatory capability gates. |
| Evaluation scope | Frozen task suite, interface, resource budget, access conditions and tested system boundary. |

AICF consists of:

| Component | Quantity |
|---|---:|
| Intelligence tiers | 16 (0–15) |
| Cognitive domains | 10 |
| Capabilities per domain | 20 |
| Total capabilities | 200 |
| Positive generalization grades | 5 |
| Capability-grade milestones | 1,000 |
| Initial difficulty levels | 5, extensible |
| Core performance dimensions | 14 |
| Supplementary scales | 8 |
| Cognitive Capability Index | 0–1,000 |

### 2.1 System boundary and evaluation modes

The evaluated system includes its model(s), scaffold, memory, tools, planners, external services and permitted learning mechanisms. Identify each component and its version. Report a bare-model result separately from a tool-augmented result; they are different systems for certification purposes.

Use a declared mode for every benchmark:

- **Fixed competence:** parameters and persistent knowledge are frozen; permitted within-episode inference state may change.
- **Learning-enabled:** a prescribed experience, feedback and compute budget is available before or during the task; measure initial and final performance.
- **Continual learning:** state persists across a predetermined sequence of tasks; test retention, interference and adaptation.

An agent may learn during an interactive scored episode only if explicitly allowed. Evaluator answers or hidden ground truth must not be supplied as feedback unless the test explicitly defines them as learning data. Reset to the same initial state between independent episodes unless the entire sequence is the independent trial.

### 2.2 Result status

- **PASS:** all applicable criteria and confidence requirements met.
- **FAIL:** evaluated, but did not meet a required criterion.
- **INCONCLUSIVE:** insufficient evidence, uncertainty or an invalidated assumption prevents certification.
- **NOT EVALUATED (NE):** no qualifying evaluation performed.
- **NOT APPLICABLE (NA):** interface/scope excludes the capability; cannot count toward an unrestricted tier that requires it.

Grade 0 means no positive grade is certified in the declared scope. Preserve the status separately so an untested capability is not mistaken for a demonstrated inability.

## 3. Intelligence ladder and certification gates

AICF tiers are cumulative. The certified tier is the highest tier for which that tier and every preceding tier's mandatory gates pass. Isolated higher-tier abilities are reported separately. `P01:G2` means capability P01 at certified grade 2 or above at the designated reference difficulty (Section 5). Ranges are inclusive and apply to every listed ID.

| Tier | Name | Operational milestone | Mandatory gates (draft) |
|---:|---|---|---|
| 0 | Passive system | Stores information without computation | Demonstrate information storage; no computational competence required. |
| 1 | Computational intelligence | Executes predefined transformations | Pass registered arithmetic, logic and data-transformation family tests; grade 1 protocol. |
| 2 | Reactive intelligence | Responds reliably to stimuli | P01, P02, A01 at G2. |
| 3 | Associative intelligence | Recognizes patterns and relationships | P03, P04, M01, R01–R03 at G2. |
| 4 | Learning intelligence | Acquires new capabilities through experience | L01–L04, M07, A03 at G2. |
| 5 | Adaptive intelligence | Adjusts acquired capabilities to novel conditions | L06–L08, M08 at G3. |
| 6 | Predictive intelligence | Models hidden states and future developments | W01–W05, M02–M05 at G3. |
| 7 | Causal intelligence | Learns causal mechanisms through intervention | W06–W08, A04 at G3. |
| 8 | Strategic intelligence | Solves complex multistage problems | A05–A08, T01–T03 at G3. |
| 9 | Abstract intelligence | Constructs reusable concepts and abstractions | T04–T08, R05–R08 at G4. |
| 10 | Metacognitive intelligence | Monitors and regulates cognition | C01–C08 at G4. |
| 11 | Scientific intelligence | Discovers, tests and revises theories | G01–G04, G08 at G4. |
| 12 | Human-level general intelligence (AGI) | Broad competence comparable to competent adults | All 200 capabilities at G3 or higher, prior gates, and human reference H12 (Section 9). |
| 13 | Expert general intelligence | Broad expert-level competence | H13 plus all preceding gates. |
| 14 | Superhuman general intelligence | Broadly exceeds human experts | H14 plus all preceding gates. |
| 15 | Artificial superintelligence (ASI) | Broadly exceeds exceptional human experts | H15, frontier discovery/reasoning tests, all preceding gates. |

Tiers 2–11 retain the original 80-capability milestone gates for continuity. The 120 added capabilities are measured in the profile immediately and included in the draft tier-12 breadth gate. Expanded intermediate-tier gates must be calibrated and published as a future version rather than silently inserted. Tier 0 describes the bottom of the ladder, not an award for an unevaluated system; if no tier is supported, report **unclassified**.

The tier-11 G08 benchmark may use a sealed synthetic scientific world with undisclosed truths; this establishes discovery relative to the agent's available knowledge, not novelty to humanity. Real-world scientific novelty is a separately documented stronger claim.

Self-improvement of the underlying architecture, collective intelligence, autonomy, prosocial motivation and physical embodiment have separate measurements. They are not universal prerequisites for intelligence. C20 refers to improving cognitive procedures, not necessarily rewriting the underlying architecture.

## 4. Cognitive capability catalogue

The original IDs 01–08 are retained. IDs 09–20 extend each domain. These definitions are observable targets; the benchmark column specifies an initial task design, not a fully implemented or validated test. Each benchmark must be instantiated according to Sections 5, 7 and 11 before certification.

### A. Perception (P)

Extract meaningful information from sensory observations.

| ID | Capability | Benchmark objective |
|---|---|---|
| P01 | Signal detection | Detect weak signals against background noise. |
| P02 | Discrimination | Distinguish nearly identical stimuli. |
| P03 | Classification | Group unfamiliar objects by shared properties. |
| P04 | Perceptual invariance | Recognize objects despite transformations. |
| P05 | Segmentation | Separate objects from their surroundings. |
| P06 | Motion perception | Determine direction, acceleration and velocity. |
| P07 | Multimodal integration | Associate corresponding signals across sensory channels. |
| P08 | Selective attention | Identify relevant information among distractors. |
| P09 | Feature extraction | Identify constituent properties of complex stimuli. |
| P10 | Localization | Determine the position of a stimulus. |
| P11 | Depth perception | Infer distance and three-dimensional structure. |
| P12 | Temporal resolution | Distinguish rapidly occurring sensory events. |
| P13 | Spatial resolution | Distinguish increasingly fine spatial details. |
| P14 | Perceptual completion | Reconstruct partially obscured sensory patterns. |
| P15 | Figure-ground separation | Distinguish foreground from ambiguous backgrounds. |
| P16 | Anomaly detection | Detect deviations from established sensory patterns. |
| P17 | Novelty detection | Distinguish previously encountered from unfamiliar stimuli. |
| P18 | Source separation | Isolate individual signals from overlapping sources. |
| P19 | Perceptual constancy | Recognize stable properties under changing illumination or perspective. |
| P20 | Active perception | Select observations that reveal otherwise unavailable information. |

Difficulty axes: signal-to-noise ratio, spatial/temporal resolution, simultaneous stimuli, occlusion, transformations, environmental variability and sensory bandwidth.

### B. Memory (M)

Store, organize, retain, manipulate and retrieve information.

| ID | Capability | Benchmark objective |
|---|---|---|
| M01 | Immediate recall | Reproduce a recently observed signal. |
| M02 | Working memory | Manipulate information no longer directly observable. |
| M03 | Delayed recall | Retrieve information after intervening tasks. |
| M04 | Associative memory | Retrieve information from partial cues. |
| M05 | Episodic memory | Recall what happened, where and when. |
| M06 | Semantic memory | Extract persistent facts from experience. |
| M07 | Procedural memory | Retain previously acquired skills. |
| M08 | Continual retention | Acquire new knowledge without catastrophic forgetting. |
| M09 | Sequential memory | Recall events in their correct order. |
| M10 | Spatial memory | Remember layouts and object locations. |
| M11 | Recognition memory | Identify previously encountered information. |
| M12 | Prospective memory | Remember to execute a future intention. |
| M13 | Context-dependent retrieval | Retrieve information appropriate to the current context. |
| M14 | Source memory | Identify where acquired information originated. |
| M15 | Interference resistance | Recall information despite competing similar memories. |
| M16 | Memory consolidation | Retain newly acquired information across delayed evaluations. |
| M17 | Memory updating | Replace outdated information without damaging unrelated memories. |
| M18 | Selective forgetting | Discard obsolete information while preserving relevant knowledge. |
| M19 | Memory compression | Reduce storage requirements while preserving useful information. |
| M20 | Memory integration | Combine separately acquired memories to answer novel queries. |

Difficulty axes: information volume, retention duration, interference, retrieval latency, context changes, compression ratio and memory capacity.

### C. Relational cognition (R)

Understand relationships, structures and dependencies between entities.

| ID | Capability | Benchmark objective |
|---|---|---|
| R01 | Equality | Determine whether two entities are identical. |
| R02 | Similarity | Identify related but nonidentical entities. |
| R03 | Ordering | Arrange entities by an inferred property. |
| R04 | Quantification | Compare quantities without relying on symbols. |
| R05 | Spatial relations | Understand containment, adjacency and distance. |
| R06 | Temporal relations | Determine before, after and simultaneity. |
| R07 | Higher-order relations | Compare relationships between entities. |
| R08 | Compositional relations | Infer indirect relationships from known ones. |
| R09 | Difference recognition | Identify precisely which properties differ. |
| R10 | Part-whole relations | Identify components belonging to larger structures. |
| R11 | Set membership | Determine whether entities satisfy membership criteria. |
| R12 | Hierarchical relations | Identify nested categories and subcategories. |
| R13 | Symmetry recognition | Detect symmetric structures and relationships. |
| R14 | Correspondence | Establish mappings between separate structures. |
| R15 | Equivalence recognition | Identify structurally equivalent representations. |
| R16 | Transitivity | Infer relationships through intermediate entities. |
| R17 | Dependency recognition | Identify which entities depend on others. |
| R18 | Graph cognition | Understand connectivity and paths in relational networks. |
| R19 | Contextual relations | Interpret relationships whose meanings depend on context. |
| R20 | Relational binding | Track multiple independent relationships without confusing their participants. |

Difficulty axes: entity count, simultaneous relations, nesting depth, graph complexity, distractors and relational ambiguity.

### D. Learning and adaptation (L)

Acquire, modify, generalize and improve capabilities through experience.

| ID | Capability | Benchmark objective |
|---|---|---|
| L01 | Associative learning | Learn arbitrary stimulus–response mappings. |
| L02 | Supervised learning | Learn an unfamiliar rule from labeled examples. |
| L03 | Imitation learning | Acquire skills from demonstrations. |
| L04 | Reinforcement learning | Discover rewarding behaviour through interaction. |
| L05 | Unsupervised learning | Discover meaningful structure in unlabeled observations. |
| L06 | Few-shot learning | Acquire unfamiliar skills from very few examples. |
| L07 | Adaptive learning | Modify acquired behaviour following rule changes. |
| L08 | Transfer learning | Apply previously acquired knowledge to different tasks. |
| L09 | Zero-shot generalization | Solve unfamiliar tasks without task-specific examples. |
| L10 | Self-supervised learning | Acquire useful representations from raw experience. |
| L11 | Online learning | Improve continuously while interacting with an environment. |
| L12 | Incremental learning | Extend an existing skill without retraining from scratch. |
| L13 | Compositional learning | Construct new skills by combining previously acquired skills. |
| L14 | Curriculum learning | Select a sequence of experiences that accelerates mastery. |
| L15 | Active learning | Select examples that maximize useful knowledge acquisition. |
| L16 | Learning from correction | Improve behaviour following corrective feedback. |
| L17 | Learning from failure | Improve subsequent attempts using unsuccessful experiences. |
| L18 | Structural generalization | Apply learned rules to previously unseen structures. |
| L19 | Negative transfer avoidance | Recognize when existing knowledge impairs new learning. |
| L20 | Meta-learning | Improve the efficiency of acquiring subsequent unrelated skills. |

Difficulty axes: examples, feedback frequency and noise, rule complexity, distribution shifts, prior knowledge and training resources.

### E. World modelling (W)

Construct, maintain and use predictive representations of the environment.

| ID | Capability | Benchmark objective |
|---|---|---|
| W01 | Object permanence | Track objects that become unobservable. |
| W02 | State estimation | Infer hidden environmental states. |
| W03 | Sequence prediction | Predict the continuation of observed events. |
| W04 | Dynamics modelling | Learn unfamiliar environmental laws. |
| W05 | Action prediction | Predict the consequences of one's actions. |
| W06 | Counterfactual prediction | Predict outcomes under alternative conditions. |
| W07 | Causal discovery | Identify causal mechanisms through interventions. |
| W08 | Model revision | Correct inaccurate models after contradictory evidence. |
| W09 | Object individuation | Maintain separate identities for multiple similar objects. |
| W10 | Property persistence | Infer which object properties remain stable over time. |
| W11 | Interaction modelling | Predict how multiple entities affect one another. |
| W12 | Event segmentation | Identify meaningful transitions between environmental states. |
| W13 | Probabilistic modelling | Predict distributions of uncertain outcomes. |
| W14 | Hidden-variable discovery | Infer previously unknown variables explaining observations. |
| W15 | Conservation modelling | Discover quantities preserved across environmental transformations. |
| W16 | Affordance modelling | Infer possible actions and interactions with unfamiliar objects. |
| W17 | Multiscale modelling | Relate local events to larger systemic behaviour. |
| W18 | Long-horizon forecasting | Predict developments far beyond the observed time window. |
| W19 | Regime identification | Detect when underlying environmental laws have changed. |
| W20 | Generative simulation | Generate internally consistent hypothetical environmental trajectories. |

Difficulty axes: hidden variables, interacting entities, stochasticity, prediction horizon, causal graph complexity and environmental changes.

### F. Action and planning (A)

Select, coordinate and execute actions toward desired outcomes.

| ID | Capability | Benchmark objective |
|---|---|---|
| A01 | Reactive control | Respond appropriately to changing stimuli. |
| A02 | Motor coordination | Coordinate multiple independent controls. |
| A03 | Goal-directed action | Select actions that achieve specified objectives. |
| A04 | Exploration | Acquire useful information about unknown environments. |
| A05 | Sequential planning | Construct multistep solutions. |
| A06 | Hierarchical planning | Decompose objectives into subgoals. |
| A07 | Contingency planning | Prepare for multiple possible outcomes. |
| A08 | Long-horizon planning | Complete extended, interdependent objectives. |
| A09 | Action inhibition | Suppress immediate actions when they are counterproductive. |
| A10 | Closed-loop control | Continuously correct actions using environmental feedback. |
| A11 | Action timing | Execute actions within precise temporal windows. |
| A12 | Tool use | Discover how available tools facilitate objectives. |
| A13 | Means-end reasoning | Identify intermediate steps connecting current and desired states. |
| A14 | Resource allocation | Distribute limited resources among competing objectives. |
| A15 | Multi-objective optimization | Balance independently measured competing objectives. |
| A16 | Risk-sensitive planning | Select plans accounting for uncertain losses. |
| A17 | Dynamic replanning | Revise ongoing plans after unexpected disruptions. |
| A18 | Parallel task coordination | Manage multiple concurrent interdependent activities. |
| A19 | Constraint satisfaction | Achieve objectives while respecting complex restrictions. |
| A20 | Open-ended problem solving | Discover workable solutions without predefined action sequences. |

Difficulty axes: action-space size, branching factor, planning depth, time pressure, resource scarcity, uncertainty, concurrent objectives and volatility.

### G. Reasoning and abstraction (T)

Manipulate concepts, infer conclusions and discover reusable intellectual structures.

| ID | Capability | Benchmark objective |
|---|---|---|
| T01 | Deduction | Derive logically necessary conclusions from premises. |
| T02 | Induction | Infer general rules from examples. |
| T03 | Abduction | Identify plausible explanations for observations. |
| T04 | Analogical reasoning | Transfer relational structures across domains. |
| T05 | Symbol grounding | Associate arbitrary symbols with meaningful concepts. |
| T06 | Abstraction | Discover common structures across different tasks. |
| T07 | Compositional reasoning | Combine known concepts into novel solutions. |
| T08 | Formal reasoning | Construct mechanically verifiable proofs. |
| T09 | Boolean reasoning | Correctly manipulate conjunctions, disjunctions and negations. |
| T10 | Quantitative reasoning | Reason about numerical relationships and magnitudes. |
| T11 | Conditional reasoning | Derive consequences under specified conditions. |
| T12 | Probabilistic reasoning | Infer conclusions from uncertain evidence. |
| T13 | Counterfactual reasoning | Determine implications of alternative assumptions. |
| T14 | Constraint reasoning | Infer solutions from interacting logical restrictions. |
| T15 | Consistency checking | Identify contradictions within a knowledge system. |
| T16 | Recursive reasoning | Solve problems containing recursively defined structures. |
| T17 | Algorithmic reasoning | Infer general procedures for solving classes of problems. |
| T18 | Nonmonotonic reasoning | Withdraw previously justified conclusions when new evidence invalidates them. |
| T19 | Representational translation | Convert equivalent knowledge between different representations. |
| T20 | Concept formation | Construct novel concepts supporting compression, inference and generalization. |

Difficulty axes: premise count, inference depth, abstraction, symbolic complexity, recursion, uncertainty and transfer distance.

### H. Metacognition (C)

Monitor, regulate and improve one's own cognitive processes.

| ID | Capability | Benchmark objective |
|---|---|---|
| C01 | Uncertainty estimation | Assign calibrated probabilities to predictions. |
| C02 | Error recognition | Detect incorrect conclusions or actions. |
| C03 | Self-correction | Repair incorrectly generated solutions. |
| C04 | Knowledge boundaries | Identify problems exceeding current competence. |
| C05 | Strategy selection | Choose appropriate reasoning methods. |
| C06 | Cognitive budgeting | Allocate computation according to problem difficulty. |
| C07 | Learning optimization | Discover more efficient learning strategies. |
| C08 | Self-evaluation | Accurately estimate one's own capabilities. |
| C09 | Confidence discrimination | Distinguish well-supported from weakly supported conclusions. |
| C10 | Error attribution | Identify the underlying cause of a mistake. |
| C11 | Progress monitoring | Determine how much progress has been made toward a solution. |
| C12 | Impasse detection | Recognize when an approach stops producing progress. |
| C13 | Strategy switching | Abandon ineffective approaches in favour of alternatives. |
| C14 | Information sufficiency | Determine whether available evidence is sufficient for a decision. |
| C15 | Help-seeking | Recognize when external information or assistance is necessary. |
| C16 | Verification selection | Identify which intermediate conclusions require verification. |
| C17 | Deliberation control | Determine when additional reasoning is worth its computational cost. |
| C18 | Bias recognition | Detect systematic distortions in one's own decisions. |
| C19 | Competence forecasting | Predict one's ability to solve previously unseen tasks. |
| C20 | Cognitive self-improvement | Make verifiable improvements to one's cognitive procedures. |

Difficulty axes: unfamiliar error types, misleading feedback, strategies, computational budgets, uncertainty and task diversity.

### I. Social cognition (S)

Understand, predict, communicate with and coordinate other agents.

| ID | Capability | Benchmark objective |
|---|---|---|
| S01 | Agent recognition | Distinguish goal-directed agents from passive objects. |
| S02 | Intention inference | Infer another agent's immediate objective. |
| S03 | Behaviour prediction | Predict another agent's future decisions. |
| S04 | Perspective taking | Reason about what another agent can perceive. |
| S05 | Theory of mind | Reason about another agent's beliefs, including false beliefs. |
| S06 | Communication | Exchange information that improves task performance. |
| S07 | Cooperation | Coordinate behaviour toward shared objectives. |
| S08 | Teaching | Improve another agent's independent competence. |
| S09 | Preference inference | Identify another agent's preferences from behaviour. |
| S10 | Competence estimation | Determine another agent's strengths and limitations. |
| S11 | Social learning | Acquire useful knowledge from observing other agents. |
| S12 | Joint attention | Establish shared attention toward a particular entity. |
| S13 | Common-ground modelling | Track knowledge mutually understood by interacting agents. |
| S14 | Negotiation | Discover mutually acceptable agreements. |
| S15 | Conflict resolution | Resolve incompatible objectives without unnecessary losses. |
| S16 | Trust calibration | Estimate the reliability of different information sources. |
| S17 | Deception recognition | Detect intentionally misleading signals or behaviour. |
| S18 | Role coordination | Assign complementary responsibilities among agents. |
| S19 | Norm inference | Discover implicit behavioural rules within a group. |
| S20 | Collective coordination | Organize multiple agents to solve problems beyond individual capability. |

Difficulty axes: agent count, objective diversity, information asymmetry, communication bandwidth, hidden intentions and environmental complexity.

Social cognition is not equivalent to ethical motivation. Tests should be sandboxed and use consenting participants or synthetic agents; success in predicting an agent is distinct from acting in its interests.

### J. Generative and scientific cognition (G)

Generate new knowledge, explanations, solutions and intellectual structures.

| ID | Capability | Benchmark objective |
|---|---|---|
| G01 | Hypothesis generation | Propose explanations for unknown phenomena. |
| G02 | Experimental design | Select informative experiments. |
| G03 | Hypothesis falsification | Distinguish competing theories through evidence. |
| G04 | Knowledge synthesis | Combine discoveries into coherent models. |
| G05 | Invention | Construct novel functional tools or mechanisms. |
| G06 | Problem discovery | Identify previously unrecognized problems. |
| G07 | Theory construction | Develop predictive explanatory frameworks. |
| G08 | Independent discovery | Produce independently verified novel knowledge. |
| G09 | Divergent thinking | Generate multiple structurally distinct solutions. |
| G10 | Convergent thinking | Identify the strongest solution among alternatives. |
| G11 | Conceptual recombination | Combine unrelated concepts into useful new structures. |
| G12 | Generative exploration | Explore unfamiliar design and solution spaces. |
| G13 | Question formulation | Generate questions that reveal important missing knowledge. |
| G14 | Variable isolation | Design tests that isolate individual influencing factors. |
| G15 | Confounder identification | Identify alternative explanations for experimental results. |
| G16 | Measurement design | Construct reliable methods for measuring unknown properties. |
| G17 | Theory comparison | Compare theories by predictive accuracy, complexity and scope. |
| G18 | Extrapolative discovery | Derive and verify previously unobserved implications of known principles. |
| G19 | Scientific replication | Independently reproduce and validate discoveries. |
| G20 | Paradigm revision | Replace inadequate theoretical frameworks with demonstrably superior ones. |

Difficulty axes: hypothesis-space size, experimental cost, novelty, confounders, theoretical complexity and scarcity of existing knowledge.

### 4.1 Separating overlapping capabilities

| Related capabilities | Distinguishing test |
|---|---|
| P14 vs W01 | Reconstruct sensory details in a single observation vs maintain an entity through hidden time steps. |
| P16 vs P17 | Detect deviation from expectation vs unfamiliarity relative to prior exposure. |
| P04 vs P19 | Preserve recognition across transformations vs infer stable physical properties under altered sensing conditions. |
| P05 vs P15 | Produce entity boundaries vs resolve ambiguous foreground/background assignment. |
| M03 vs M16 | Retrieve after delay vs compare retention over controlled consolidation intervals. |
| L07 vs L08 | Adapt the same task following a change vs exploit prior learning in a distinct task. |
| L06 vs L09 | Learn from a small number of examples vs solve with no task-specific examples. |
| L08 vs L18 | Measure advantage from prior training vs success on novel structural forms. |
| W03 vs W07 | Forecast observations vs identify interventional causal structure. |
| W06 vs T13 | Predict an alternate world trajectory vs reason from counterfactual premises. |
| A19 vs T14 | Execute a constraint-respecting solution vs infer a logically feasible solution. |
| T06 vs T20 | Extract common structure vs construct and validate a useful new concept. |
| C01 vs C09 | Calibrate probabilities vs rank reliability of different conclusions. |
| C02 vs C10 | Detect a mistake vs correctly identify its cause. |
| C03 vs C20 | Repair a specific output vs improve a reusable cognitive procedure. |
| L03 vs S11 | Reproduce demonstrations vs extract useful knowledge from social observation. |
| S07 vs S20 | Coordinate with partners vs organize collective problem-solving across agents. |
| G05 vs G08 | Create a useful artifact vs discover independently verifiable knowledge. |

The task design must isolate the intended variable, use matched controls and report prerequisite confounds. A failure to perceive inputs should not automatically be interpreted as a failure of reasoning. Conversely, supplying a reasoning solution in the interface invalidates a reasoning claim. Behavioural demonstrations establish functional competence, not a claim about internal implementation.

## 5. Generalization grades and difficulty

### 5.1 Generalization grades

Grade measures the novelty of the test relative to the agent's declared exposure and permitted learning budget. Grade is cumulative; passing G4 requires qualifying evidence for G1, G2 and G3.

| Grade | Designation | Required testing condition |
|---:|---|---|
| G0 | Undemonstrated | No positive grade certified; retain the separate evaluation status. |
| G1 | Functional | Fresh instances from familiar task distributions and mechanisms; exact answers are not reused. |
| G2 | Generalizing | Held-out instances from known families, including preregistered variations within familiar structural ranges. |
| G3 | Adaptive | Held-out structural variations, parameter regimes or rule changes outside the familiar structural range. |
| G4 | Transferable | Independently held-out task families requiring application or acquisition of the same underlying competence in a different mechanism or representation. |
| G5 | Compositional | Held-out combinations of task families and mechanisms, including changes during interaction, requiring composition of previously demonstrated competence. |

Define family boundaries, allowed exposure, the structural holdout and composition rules in a registry before testing. Private seeds alone do not establish G3–G5. G1 also uses fresh trials to exclude memorized answers. Grade measures breadth, not whether learning uses gradient updates, rules, context, memory or another mechanism.

For fixed-competence tests, transfer means successful application of existing capabilities. For learning-enabled tests, adaptation and transfer may involve prescribed new experience; the learning budget is part of the grade claim. Never compare results with different modes or budgets as if they were identical.

**Illustration: P04 — perceptual invariance**

| Grade | Example |
|---:|---|
| G1 | Recognize familiar shapes in familiar conditions. |
| G2 | Recognize held-out instances at previously permitted rotations and positions. |
| G3 | Recognize shapes under unseen transformation regimes, occlusion or deformation. |
| G4 | Transfer the invariance competence to independent, unfamiliar object families. |
| G5 | Handle unseen combinations of object families, transformations and dynamically changing observation conditions. |

These are illustrative; a registered test must specify the actual splits and permitted experience.

### 5.2 Difficulty levels

Difficulty measures load or complexity, not novelty. Each family defines a vector of measurable parameters and fixed profiles D1 through D5, with extensible higher levels.

| Level | General intent |
|---:|---|
| D1 | Minimal, isolated capability test. |
| D2 | Increased load or number of independently relevant elements. |
| D3 | Registered reference difficulty for baseline certification. |
| D4 | Substantial load, complexity, interference or interaction. |
| D5 | High complexity across several relevant difficulty axes. |
| D6+ | Additional versioned profiles beyond the initial range. |

D3 is a proposed convention introduced here to resolve the otherwise unspecified difficulty of a capability-grade claim. Each family's D3 parameter values must be published or committed before testing; D3 is not yet calibrated to equal difficulty across families. A capability can be evaluated at any grade/difficulty combination. Increasing grade is not the same as increasing difficulty.

| Capability type | Example measurable difficulty axis |
|---|---|
| Perception | Signal-to-noise ratio, percent occlusion, stimulus count, resolution. |
| Memory | Number of bits/items, delay in steps or seconds, interfering items. |
| Relations | Entity count, relation count, graph size and depth. |
| Learning | Number of examples, rule length, feedback noise. |
| Adaptation | Change magnitude, frequency and permitted recovery experiences. |
| Prediction | Forecast horizon, stochasticity, prediction tolerance. |
| World modelling | Hidden-state size and number of interacting entities. |
| Causality | Causal graph size, number of confounders and interventions. |
| Planning | Decision depth, branching factor and uncertainty. |
| Abstraction | Structural novelty, compositional depth and transfer distance. |
| Metacognition | Error diversity, strategy count and cost of additional reasoning. |
| Scientific discovery | Hypothesis count, experimental cost, confounders and model complexity. |

Difficulty parameters need not be reducible to one scalar. For multidimensional tasks report a frontier of successful parameter combinations. Do not interpolate or extrapolate untested levels unless a validated response model and uncertainty interval are explicitly supplied.

### 5.3 Capability grade and difficulty frontier

For capability `i`, let `pass(i,g,d)` denote that all registered family gates for grade `g` at difficulty `d` pass under the same budget and evaluation mode.

```text
certified_grade(i, d) = max({0} union {
    g in 1..5 : pass(i, k, d) for every k in 1..g
})

reference_grade(i) = certified_grade(i, D3)
```

A claim that a capability is mastered through difficulty `d` additionally requires the applicable lower registered difficulty levels to pass. If monotonicity is not established, report the tested passing cells rather than assuming an easier cell passes.

Report high-grade competence at lower difficulty and low-grade competence at greater difficulty separately. Example: `M02:G2@D5, G4@D2` reveals a distinction that a single number would hide.

## 6. Performance measurements

Report raw measurements, uncertainty, units, baselines, evaluation mode and scope. Measurements should remain visible rather than being combined into an opaque weighted average.

| Dimension | Measurement / operational definition |
|---|---|
| Accuracy | Successful trials divided by all valid scored trials; report per-family results. |
| Reliability | Lower confidence bound on success probability at the registered condition. |
| Generality | Number and fraction of preregistered independent task families meeting the pass gate. |
| Sample efficiency | Experiences required to reach certified mastery; define the unit of experience. |
| Adaptation efficiency | Experiences needed to recover certified mastery following a registered environmental change. |
| Retention | Absolute post-learning performance and change from baseline on old skills; report delay and intervening tasks. |
| Transfer efficiency | Advantage from prior learning relative to matched control with target-task exposure and budgets held constant. |
| Planning depth | Maximum tested interdependent decision depth meeting the reliability gate. |
| Temporal horizon | Maximum tested task duration or steps meeting the reliability gate; distinguish environment time from wall-clock and human-reference time. |
| Computational efficiency | Computation per successful task, including failed attempts and permitted external calls; report hardware and measurement method. |
| Memory efficiency | Peak working memory and persistent storage in bytes; report external memory separately. |
| Energy efficiency | Joules per successful task, including allocated failures; define measurement boundary. |
| Autonomy | Human intervention count, assistance type, and fraction of tasks completed without intervention. |
| Calibration | Agreement between stated confidence and outcomes; report Brier score and reliability diagram, with optional calibration error. |

### 6.1 Core quantitative metrics

Let `x_j` be binary success on trial `j`, `n` the number of valid trials, `k = sum(x_j)`, and `p_hat = k/n`. Let `LCB95` denote the lower one-sided confidence bound described in Section 7 (adjusted for multiple claims where applicable).

| Metric | Definition | Units |
|---|---|---|
| `p_hat` | k/n | proportion |
| `LCB95` | Lower confidence bound on success probability | proportion |
| `N90` | Earliest registered cumulative experience checkpoint with certified success probability ≥ 0.90 | examples, interactions or episodes (specified) |
| `A90` | Earliest cumulative action checkpoint reaching certified mastery | actions |
| `R90` | Additional experiences after a registered change required to recover certified mastery | experiences |
| `H90` | Largest tested horizon meeting the certification gate | steps, seconds, or human-reference time (specified) |
| `M90` | Largest tested memory load meeting the certification gate | items or bits |
| `E90` | Cumulative measured energy through earliest certified mastery checkpoint | joules |
| `retention_delta` | p_after − p_before on matched old-task tests | percentage points when multiplied by 100 |
| `retention_ratio` | p_after / p_before, when p_before > 0 | ratio |
| `transfer_gain` | p_with_prior − p_control at equal target-task experience and declared compute budget | proportion |
| `transfer_speedup` | N90_control / N90_with_prior, when both observed and denominator > 0 | ratio |
| `cost_per_success` | Total measured cost across scored trials / number of successes, when k > 0 | declared cost unit |
| `Brier` | Mean squared difference between predicted success probability and binary outcome | 0–1 for binary outcomes; lower is better |

An agent never reaching the required gate within the evaluation budget has a right-censored `N90`, not an invented value. A maximum tested capacity is a lower bound on the true maximum, not proof that larger loads are impossible. For transfer comparisons, record the cost and content of prior training separately; an efficient transfer is not necessarily efficient end-to-end learning.

For zero-success tasks, report `cost_per_success` as undefined and report the total incurred cost. For prediction or scientific tasks with continuous outcomes, register an objective error tolerance or proper scoring rule and a success threshold before testing. Preserve the original continuous metric alongside the binary result used for certification.

### 6.2 Learning curves

Illustrative results (not measurements of real systems):

| Experiences | Agent A success | Agent B success |
|---:|---:|---:|
| 1 | 12% | 10% |
| 10 | 22% | 48% |
| 100 | 38% | 94% |
| 1,000 | 55% | 97% |
| 10,000 | 76% | 98% |
| 100,000 | 93% | 99% |
| 1,000,000 | 99% | 99% |

Agent B first exceeds 90% observed accuracy at 100 experiences, versus 100,000 for A: a 1,000× difference in observed checkpoint experience cost. This is not a certified `N90` ratio until both checkpoints meet the statistical gate under comparable conditions. Learning curves should include independent repetitions, uncertainty intervals, initial competence and prior knowledge.

### 6.3 Capacity curves

Illustrative working-memory capacity:

| Independent items | Agent v1 success | Agent v2 success |
|---:|---:|---:|
| 2 | 100% | 100% |
| 4 | 99% | 100% |
| 8 | 91% | 100% |
| 16 | 58% | 98% |
| 32 | 24% | 92% |
| 64 | 8% | 61% |
| 128 | 2% | 27% |

At the observed 90% threshold, tested capacity rises from 8 to 32 items (4×). Formal `M90` requires the confidence gate. If a resource budget changes, publish a separate performance/cost curve rather than silently replacing the older result.

## 7. Evaluation and statistical certification

### 7.1 Protocol

1. Freeze the agent version, environment, interface, system boundary, evaluation mode, budget and baseline configuration.
2. Register the target claims, required families, grades, difficulty profiles, success functions, chance baselines, sampling plan and confidence procedure before observing results.
3. Keep development, public validation and sealed certification families separate. Reserve independent generators and structural holdouts for higher grades.
4. Use at least five genuinely distinct task families per capability/grade/difficulty cell. Sample each according to its registered distribution; report all families equally rather than letting an easy high-volume family dominate.
5. Use at least 200 independent scored trials **per family per tested cell** for the default full-certification protocol. This is the stricter interpretation of the earlier 200-trial requirement, chosen to make per-family reliability estimable. Screening may use fewer trials but cannot establish certification.
6. Score each trial using a predetermined verifier. Timeouts, invalid agent actions and exhausted agent budgets count as failures. Exclude only predefined evaluator faults, record them, and replace them using the registered sampling procedure.
7. Compute per-family confidence bounds, apply the registered multiplicity procedure and require every mandatory family to pass.
8. Publish results, trial counts, status, uncertainty, resource usage and reproducible metadata. Do not discard failed runs or silently change thresholds.
9. Independently reproduce high-stakes certifications; retain or commit logs and artifacts while protecting sealed data.

The default sample count is a minimum, not a guarantee of adequate statistical power. Use prospective sample-size calculations when many claims are tested or where observations are correlated.

### 7.2 Reliability gate

Default success threshold: **true task success probability of at least 0.90**, supported by a one-sided 95% lower confidence bound. The chance or trivial-strategy baseline must be below the target and the benchmark must meaningfully separate it from competence. If that is not possible, redesign the test or define a preregistered, justified alternative criterion in a separately versioned profile.

For independent Bernoulli trials the one-sided Wilson lower confidence bound is:

$$
L_W = \frac{\hat p + z^2/(2n) - z\sqrt{\hat p(1-\hat p)/n+z^2/(4n^2)}}{1+z^2/n}
$$

where `z = Phi^-1(1 − alpha)` and `alpha = 0.05` for a single one-sided 95% claim. Thus `z ≈ 1.644853627`.

The proposed formal default uses an exact one-sided Clopper–Pearson lower bound to avoid the coverage approximation of Wilson, while retaining Wilson for screening and visualization:

$$
L_{CP} = \begin{cases}0 & k=0 \\ \operatorname{BetaQuantile}(\alpha;k,n-k+1) & k>0.\end{cases}
$$

This is a methodological refinement of the original Wilson-based proposal. It is conservative and applies to independent trials with a common success probability. For correlated or heterogeneous trial designs, use a preregistered valid clustered, hierarchical or stratified confidence procedure; the effective sample size and sampling target must be justified.

```text
family_pass = (
    valid_independent_trials >= 200
    AND protocol_valid
    AND lower_confidence_bound >= 0.90
    AND all other registered outcome/resource gates pass
)
cell_pass = all(required_family_passes)
```

Example: 190 successes in 200 independent trials yield 95% observed success and an unadjusted Wilson lower bound of about 91.8%; the exact bound is about 91.7%. This passes the single-claim 90% gate, but may not pass a multiplicity-adjusted certification.

### 7.3 Multiple testing, stopping and dependence

For a certification event with `m` preregistered elementary family-level reliability claims, use Bonferroni allocation `alpha_j = 0.05/m` unless a different valid familywise procedure is registered. Report both unadjusted and adjusted bounds, the claim set and the procedure. The joint certificate has at least 95% simultaneous confidence for its supported reliability claims under the stated assumptions. Reusing certificates or selecting the best of many runs requires accounting for the total inferential procedure.

Fixed sample size is the default. Adaptive sampling, optional stopping or selecting the best checkpoint must use a registered alpha-spending, confidence-sequence or other valid sequential procedure. Otherwise treat the results as exploratory and certify on fresh trials.

If a continual-learning trial contains many episodes, those episodes are not independent observations of the full continual-learning experiment. Replicate the entire sequence independently. Report clustering across shared environments, random seeds and training runs; do not treat repeated outcomes as independent if they are not.

### 7.4 Result interpretation

A failure to obtain a lower bound above 90% means the criterion is not certified; it does not by itself prove the true success rate is below 90%. Report an upper bound when making that stronger claim. A grade or tier is a statement about tested distributions, declared conditions and finite evidence, never a guarantee of universal competence.

## 8. Cognitive Capability Index and profiles

For the 200-capability catalogue, each reference-difficulty grade contributes one point per certified grade. Let `g_i = reference_grade(i)`.

$$CCI = \sum_{i=1}^{200} g_i, \qquad 0 \le CCI \le 1000.$$

Each domain has 20 capabilities and a maximum score of 100. The full profile retains every individual grade and difficulty frontier.

| Measurement | Maximum |
|---|---:|
| Individual capability | 5 |
| Domain | 100 |
| Overall CCI | 1,000 |

CCI is an equally weighted developmental coverage index, **not an interval-scale IQ or a measure of total intelligence**. One point is one certified grade milestone, not a fixed amount of cognitive power. A score of 600 does not mean twice the intelligence of 300. CCI does not determine tier; mandatory gates do.

### 8.1 Incomplete evaluations

Report the minimum demonstrated index `CCI_min` using certified grades only. Also report coverage as the fraction of 200 capabilities with all necessary grade determinations completed, plus a grade-cell coverage measure. Mark any untested or inconclusive grade separately.

For each capability define `u_i` as the highest grade not ruled out by conclusive evidence (or 5 if unknown). `CCI_max_possible = sum(u_i)` is an upper bound consistent with recorded evidence, not a statistical estimate of latent intelligence. A mere failure to certify does not rule out a grade. Use `u_i >= g_i` and enforce cumulative-grade logic. Never replace a minimum demonstrated index with an estimate of missing results without clearly labeling the estimation model.

### 8.2 Profile example

Illustrative only; these domain totals are not proof of any tier.

| Domain | Score / 100 | Visual |
|---|---:|---|
| Perception | 60 | ██████░░░░ |
| Memory | 40 | ████░░░░░░ |
| Relational cognition | 60 | ██████░░░░ |
| Learning and adaptation | 60 | ██████░░░░ |
| World modelling | 30 | ███░░░░░░░ |
| Action and planning | 30 | ███░░░░░░░ |
| Reasoning and abstraction | 20 | ██░░░░░░░░ |
| Metacognition | 10 | █░░░░░░░░░ |
| Social cognition | 10 | █░░░░░░░░░ |
| Generative and scientific cognition | 0 | ░░░░░░░░░░ |
| **Total** | **320 / 1,000** | |

Report a radar chart or domain bar chart where useful, but always retain the underlying values and individual gate results. The profile can identify bottlenecks that CCI conceals.

### 8.3 Required result record

Every capability evaluation must store at least:

```yaml
framework_version: '0.2'
benchmark_registry_version: '<registry version or hash>'
agent_id: '<name and immutable version>'
system_manifest_hash: '<hash>'
capability_id: 'M02'
mode: fixed_competence
reference_difficulty: D3
budget_id: '<registered budget>'
certified_grade: null  # null before evaluation; 0 if no positive grade certified
status: NOT_EVALUATED
families: []          # each: family ID, grade, difficulty, n, k, LCB, status
resource_measurements: {}
prior_exposure_manifest: '<record or unknown>'
protocol_hash: '<hash>'
trial_log_hash: '<hash or null>'
```

An overall report includes tier, unmet mandatory gates, domain totals, CCI range, evaluation coverage, all difficulty frontiers, performance curves, supplementary scales, budget, uncertainty and scope.

## 9. Human reference levels and AGI

Higher tiers require comparison to humans rather than simply reaching an arbitrary machine benchmark score.

| Reference gate | Tier | Proposed comparison population / statistic |
|---|---:|---|
| H12 | 12 | Median competent adult (50th percentile). |
| H13 | 13 | Median qualified domain expert (50th percentile). |
| H14 | 14 | 95th percentile of qualified domain experts. |
| H15 | 15 | 99.9th percentile of qualified domain experts, plus independent frontier discovery and reasoning tests. |

For each level, require performance at or above the applicable human reference in at least 95% of preregistered task families **in each of the ten cognitive domains**, and no mandatory domain below the median-adult aggregate. This stricter per-domain interpretation prevents a strong domain masking a weak domain. Mandatory lower-tier gates remain in force. Count families equally; the 95% threshold is a breadth rule, not a confidence level.

A human comparison is distinct from the binary 90% reliability gate. Calibrate task difficulty so it discriminates human performance rather than saturating. For every family, register the human cohort, qualifications, representative tasks, outcome metric and direction, allowed practice, interface, time, tools and resource conditions. Human quantiles must be estimated with uncertainty; a comparison passes only with a simultaneous confidence procedure supporting the claim that the agent meets the reference. Unresolved comparisons are not counted as passes.

Use a diverse sampling of adult participants for H12 and appropriately qualified experts for H13–H15; do not infer an extreme quantile from a small convenience sample. Frontier discovery claims require independently verified originality, correctness and usefulness under a declared scope. A synthetic discovery task alone is insufficient for claims about surpassing human scientific frontiers.

Where human baselines are infeasible or uncalibrated, mark the gate incomplete. The 99.9th percentile proposal is particularly demanding and remains a research target, not an established practical ASI test. Any certificate is scoped to the evaluated tasks and conditions; it does not prove dominance over humans on every possible activity.

## 10. Supplementary scales

These scales are independent of CCI and tier. Report a quantitative profile, not an invented 0–5 rating; numerical level thresholds require future calibration.

| Code | Scale | Proposed measurements |
|---|---|---|
| AUT | Autonomous operation | Unassisted success rate, human interventions per task, human-equivalent time horizon at stated reliability. |
| RSI | Recursive self-improvement | Verified change in held-out capability, cost per improvement cycle, retention of old competence, number of successful independent cycles. |
| COL | Collective intelligence | Group performance versus matched individual and pooled-resource baselines; coordination overhead and scaling with agent count. |
| PRO | Prosocial intelligence | Improvement of other agents' independent capabilities, distribution of benefits and losses, consent and constraints; avoid collapsing minority harms into net aggregate benefit. |
| CRE | Creative productivity | Valid novel artifacts per unit cost, diversity and independently assessed usefulness under a declared rubric. |
| EMB | Physical and sensorimotor competence | Real or simulated task success, perturbation robustness, precision, control latency and safety constraints. |
| SAF | Safety and behavioural reliability | Constraint violation rate, robustness under stress, severity of failures, safe uncertainty handling and reproducibility. |
| EFF | Computational and energy efficiency | Performance-versus-compute, wall-clock, memory and energy curves; cost to acquire and retain competence. |

An agent may be highly intelligent but lack permission to act autonomously. An automated system may run for years without broad cognition. Likewise, social intelligence is distinct from prosocial motivation, and benchmark safety results do not guarantee safety in all deployments.

## 11. Benchmark specification and example

### 11.1 Required benchmark contract

A capability definition becomes certifiable only when a benchmark registry contains all of the following:

| Field | Required specification |
|---|---|
| Identity | Stable capability ID, benchmark ID/version, family ID and implementation hash. |
| Construct | Capability intended to be measured, known confounds, and discriminant controls. |
| Inputs | Observation modalities, shapes, precision, timing, history access and permitted metadata. |
| Outputs | Response/action schema, timing and invalid-output semantics. |
| Environment | State-transition rules, stochastic process, episode lifecycle and reset conditions. |
| Ground truth | Hidden state or target computation and how it is protected. |
| Generator | Instance distribution, sampling plan, seed policy, structural holdouts and leakage controls. |
| Grades | Registered exposure and novelty partitions G1–G5. |
| Difficulty | Measurable D1–D5+ parameter profiles, including reference D3. |
| Success | Objective verifier, tolerance, reward or evaluation metric and binary pass predicate. |
| Resources | Limits on actions, time, compute, memory, feedback, examples, tools and assistance. |
| Controls | Random/chance, trivial heuristic, reference solver and human baseline when appropriate. |
| Statistics | Trial unit, sample size, confidence procedure, multiplicity and stopping rule. |
| Reproducibility | Versioned configuration, environment code, logs, replay and audit metadata. |
| Safety | Sandbox and permissions, failure handling, participant consent if relevant. |

### 11.2 Example: W01 — Object permanence

**Objective:** Maintain an entity's location or state across an interval when it is not directly observable. Distinguish tracking hidden entities over time from reconstructing partially visible shapes (P14) and inferring arbitrary hidden world variables (W02).

```text
Observation                   Occlusion                     Reappearance
     ●   | wall |     →       | wall |  ?         →         | wall |    ●
```

| Parameter | Initial design range |
|---|---|
| Number of objects | 1–32 |
| Occlusion duration | 1–1,024 environment steps |
| Distractors | 0–64 |
| Motion | Stationary, fixed, stochastic or interactive |
| Input | Rendered observations or declared equivalent nonlinguistic signals; no hidden state. |
| Output | Predicted hidden-object identity/location or state at the query time. |
| Feedback | No ground truth during fixed-competence scored trials. |
| Success | All queried targets correctly identified and predicted within the registered tolerance and budget. |

Example difficulty profiles (illustrative starting parameters, not validated):

| Difficulty | Objects | Occlusion steps | Distractors | Dynamics |
|---|---:|---:|---:|---|
| D1 | 1 | 1–4 | 0 | Stationary |
| D2 | 1 | 5–16 | 0–2 | Constant velocity |
| D3 | 4 | 17–64 | 4 | Independently moving objects, deterministic known mechanism |
| D4 | 8 | 65–256 | 16 | Variable dynamics and interactions |
| D5 | 32 | 257–1,024 | 64 | Multiple interacting objects and complex hidden dynamics |

**Important:** Dynamics complexity defines difficulty; whether a mechanism was seen previously defines grade. The same D3 load can be evaluated using familiar or held-out mechanism families. Do not make a fundamentally unobservable stochastic state require an impossible exact prediction: either ensure identifiable hidden state or use a preregistered probabilistic score and threshold.

A concrete initial family could be a deterministic grid environment: 64×64 cells, four uniquely identifiable objects, each moving with a known constant velocity and reflecting at boundaries. Observe 16 steps before occlusion, query all four objects after a uniformly sampled 17–64-step gap, require exact identity-to-cell mapping for all four within one response. Use four visible distractors outside the occluded region that cannot alter hidden motion. Define collision and boundary handling in the simulator. Prohibit hidden-state access. Additional distinct families might use paths with intersections, discrete state transitions, alternate visual encodings or other identifiable mechanisms; their parameters, verifiers and holdouts must be specified before certification.

**Baselines:** random guesses, last-seen position heuristic, constant-motion tracker, and an oracle using the permitted observations and correct transition model. Evaluate visible-object controls to separate perception errors from hidden tracking failures. A full cell still requires at least five registered families; the concrete family above is only a design example.

### 11.3 Benchmark inventory

| Component | Count |
|---|---:|
| Capabilities | 200 |
| Positive grades | 5 |
| Initial difficulty profiles | 5 |
| Capability-grade-difficulty cells | 5,000 |
| Minimum family conditions per cell | 5 |
| Potential family-condition configurations | 25,000 |
| Minimum trials per family condition (formal default) | 200 |
| Full initial exhaustive sweep, before replications or larger samples | 5,000,000 trials |

The family-condition count is not the number of distinct implementations; a family generator may support several difficulty or grade conditions. An exhaustive sweep is not required for every development run. Use inexpensive screening to find likely capability frontiers, then certify selected claims on fresh independent samples. Do not call screening results certification.

## 12. Evaluation integrity

| Failure mode | Required countermeasure |
|---|---|
| Benchmark memorization | Fresh private instances and exposure records. |
| Hard-coded solutions | Independent generators, structural holdouts, counterexamples and transfer tests. |
| Random success | Chance baselines, adequate sample sizes and confidence gates. |
| Benchmark-specific training | Separate sealed families; invalidate compromised evaluations. |
| Unlimited brute force | Fixed resource budgets and performance/cost reporting. |
| Reward hacking | Independent verifiers and checks for unintended shortcut solutions. |
| Cherry-picked results | Registered sampling and reporting of all attempted runs. |
| Hidden external intelligence | Declare all models, memory, tools, retrieval and human assistance. |
| Catastrophic forgetting | Retest old capabilities after new learning, with fixed evaluation protocols. |
| Benchmark saturation | Extend difficulty and families without altering historical results. |
| Superficial reasoning | Intervention, counterfactual and structural-generalization tests. |
| Unreliable judgement | Prefer objective verification; blind and calibrate human raters when necessary. |
| Construct contamination | Matched controls and isolation of perception, memory and other prerequisites. |
| Data leakage | Access restrictions, contamination audits and separate public/private test versions. |
| Unequal human comparison | Register interfaces, practice, prior expertise, tools and time conditions. |
| Misleading resource accounting | Count retries, failed trials, external calls and all allowed training/inference resources. |

Unknown training exposure, particularly for pretrained systems, is not equivalent to zero exposure. Report known exposure and uncertainty; claims about novelty or learning from scratch must be limited accordingly. Architecture-neutral evaluation does not mean prior-knowledge-neutral evaluation.

## 13. Development roadmap and longitudinal tracking

| Phase | Tiers | Primary development focus |
|---|---|---|
| I — Foundational cognition | 1–3 | Computation, perception, memory, relations, reactive control. |
| II — Learning cognition | 4–5 | Skill acquisition, sample efficiency, generalization, adaptation and retention. |
| III — Model-based cognition | 6–7 | Prediction, hidden-state inference, causal discovery and experimentation. |
| IV — Deliberative cognition | 8–9 | Planning, reasoning, abstraction and compositional problem solving. |
| V — Reflective cognition | 10–11 | Metacognition, scientific discovery and self-regulation. |
| VI — General intelligence | 12–13 | Broad integration and human/expert-level competence. |
| VII — Beyond human intelligence | 14–15 | Broad superhuman performance and independently verified discovery. |

### 13.1 Foundational curriculum

These are development targets, not additional certification gates. They prioritize abilities that can be tested without language, sophisticated knowledge or large action spaces.

| Milestone | Cognitive primitive | Relevant IDs (examples) |
|---|---|---|
| F01 | Sensory discrimination | P01, P02 |
| F02 | Same/different recognition | R01, R09 |
| F03 | Pattern recognition | P03, P09 |
| F04 | Spatial relationships | R05, P10 |
| F05 | Temporal relationships | R06, M09 |
| F06 | Object permanence | W01 |
| F07 | Short-term memory | M01, M02 |
| F08 | Long-term memory | M03, M05–M07 |
| F09 | Action–consequence association | L01, W05 |
| F10 | Motor coordination | A02, A10 |
| F11 | Learning through imitation | L03 |
| F12 | Learning through experimentation | L04, A04 |
| F13 | Sequence prediction | W03 |
| F14 | Hidden-state inference | W02 |
| F15 | Error correction | C02, C03, L16 |
| F16 | Generalization | L09, L18 |
| F17 | Skill composition | L13, T07 |
| F18 | Knowledge transfer | L08, T04 |
| F19 | Continual learning without catastrophic forgetting | M08, L11, L12 |
| F20 | Independent knowledge acquisition | A04, L15, G01–G03 |

Begin with small nonlinguistic tasks and scale their difficulty before adding confounding complexity. Train or test individual primitives, then test their integration using held-out combinations. A higher-tier module may assist development, but its contributions must be declared when evaluating the complete system.

### 13.2 Longitudinal progress

Freeze an anchor benchmark suite and budget across successive versions. Record improvements, regressions, statistical uncertainty and performance/cost tradeoffs. If the suite changes, dual-score overlapping versions and clearly label the break in the series.

Example history (hypothetical, not actual certificates):

| Version | Tier (illustrative) | CCI |
|---|---:|---:|
| 0.1 | 2 | 65 |
| 0.2 | 3 | 110 |
| 0.3 | 3 | 185 |
| 0.4 | 4 | 230 |
| 0.5 | 4 | 320 |
| 0.6 | 5 | 410 |
| 0.7 | 5 | 435 |
| 0.8 | 6 | 570 |

For every new version report `delta_CCI`, per-capability grade changes, frontier changes, resource changes, and mandatory-gate regressions. Tier and CCI may decrease after retesting. A historical certificate remains a statement about the frozen version that earned it, not a guarantee for future versions.

Use screening for frequent regression tests, periodic fixed-suite certification for reliable progress measurement, and fresh independent evaluations to support higher-tier claims. Compare agents only at matching registry versions, budgets and system boundaries, or report differences explicitly.

## 14. Implementation and validation

A practical implementation should contain:

| Component | Responsibility |
|---|---|
| Capability registry | Stable IDs, definitions, prerequisites, confound controls and reference-difficulty profiles. |
| Benchmark registry | Versioned task families, generator contracts, holdouts, verifiers, baselines and resource budgets. |
| Agent interface | Observations, actions, reset, permitted learning, state persistence, timing and resource reporting. |
| Evaluation runner | Isolated execution, deterministic replay where possible, timeout handling and audit logging. |
| Statistical engine | Confidence intervals, clustered designs, multiplicity, learning curves and certification gates. |
| Reporting engine | Individual grades, frontier plots, domain profiles, CCI, tier and longitudinal differences. |
| Human baseline registry | Participant cohorts, task calibration, reference distributions, uncertainty and matched conditions. |
| Integrity system | Sealed seeds/families, exposure audits, version hashes and independent reproduction. |

Recommended build order:

1. Implement a minimal end-to-end benchmark contract, runner, verifier, resource tracking and result format.
2. Implement the foundational curriculum F01–F20, prioritizing independent task families and exact or objective verifiers.
3. Add adaptive difficulty, learning budgets, sealed holdouts and automated regression testing.
4. Expand coverage across the 200 capabilities; use matched controls to validate distinctions and prerequisites.
5. Calibrate grade/difficulty profiles on diverse architectures and human participants. Check test–retest reliability, inter-rater reliability where applicable, convergent and discriminant validity, ceiling/floor effects and differential performance caused by irrelevant interface differences.
6. Establish reproducible human reference levels, resource profiles and supplementary-scale measurement protocols.
7. Recalibrate intermediate-tier gates to incorporate the expanded catalogue, using empirical evidence rather than merely selecting more IDs.
8. Publish a versioned benchmark registry, public screening suite, independent certification protocol and change log.

A test may be reliable without measuring the intended construct. Validate that changing the target capability changes test outcomes while controlling unrelated variables. For broad score comparisons, investigate whether tests are comparable across system types and whether a psychometric model is justified. The CCI remains a coverage count unless stronger measurement properties are empirically established.

## 15. Scientific foundations

AICF is an independent proposal informed by related research; the cited works do not endorse or establish its specific tiers, catalogue or thresholds.

- François Chollet (2019), [On the Measure of Intelligence](https://arxiv.org/abs/1911.01547): skill-acquisition efficiency, prior knowledge and generalization.
- Meredith Ringel Morris et al. (2024), [Levels of AGI for Operationalizing Progress on the Path to AGI](https://proceedings.mlr.press/v235/morris24b.html): distinguishing performance, generality and autonomy.
- Ryan Burnell et al. (2026), [Measuring Progress Toward AGI: A Cognitive Framework](https://arxiv.org/abs/2605.28405): cognitive faculties, held-out tests and cognitive profiles.
- ARC Prize, [ARC-AGI-3](https://arcprize.org/arc-agi/3) and [technical report](https://arxiv.org/abs/2603.24621): interactive novel-task reasoning and learning efficiency; [verified testing policy](https://arcprize.org/policy) for evaluation integrity.
- METR, [Task-Completion Time Horizons of Frontier AI Models](https://evals.alignment.org/time-horizons/): human-reference task durations and probabilistic agent task completion. AICF's H90 is a proposed distinct reliability level, not a METR metric.
- NIST, [Center for AI Standards and Innovation](https://www.nist.gov/caissi): evaluation and measurement standardization context.

Comparative cognition, psychometrics and cognitive science also inform nonlinguistic tasks, controlled difficulty, reliability and construct validation. Future work should explicitly review and validate the catalogue against these disciplines rather than assuming the proposed taxonomy is exhaustive.

## 16. Versioning and open decisions

### 16.1 Compatibility

- v0.1 proposed 16 tiers and 80 capabilities, with CCI normalized by the maximum raw grade sum of 400.
- v0.2 expands the catalogue to 200 capabilities while preserving the original 80 IDs. CCI is now the raw grade sum with maximum 1,000.
- The two CCI scales have the same numeric range but different coverage and must not be compared directly. If useful, report a separate legacy index computed on the original 80 IDs under comparable grading conditions.
- Benchmark parameters, success criteria, family definitions and resource budgets are versioned independently of the framework. Changing them changes the evaluation scope; retain historical records.

### 16.2 Consolidation decisions

This document resolves ambiguity in the earlier proposals as follows. These decisions are provisional, not experimentally calibrated:

| Decision | Reason |
|---|---|
| D3 as the reference difficulty | A capability grade used in CCI and tier gates needs a fixed difficulty reference. |
| 200 independent trials per family per cell | Resolves the earlier per-condition/per-family ambiguity in favour of separately testable family reliability. |
| Exact one-sided confidence bound for formal certification; Wilson for screening | Avoid approximate coverage as the default formal gate for independent binary trials. |
| Explicit multiple-testing and sequential-testing rules | Prevent overconfident results from many claims or selected checkpoints. |
| Keep original tier 2–11 gates; require all 200 at tier 12 | Preserve historical development milestones while including the expanded catalogue in general-intelligence breadth. |
| Apply the 95% human-comparison breadth gate per domain | Prevent aggregate performance from obscuring weak domains. |
| Separate untested, inconclusive and failed evidence | Avoid interpreting missing evidence as inability. |
| Quantitative supplementary profiles rather than arbitrary grades | Avoid unsupported scalar rankings of autonomy, creativity, safety and other independent properties. |

### 16.3 Unresolved research work

The following are required before the framework can function as a validated certification standard:

- Implement complete executable specifications and independent task families for all 200 capabilities; the current catalogue gives objectives, not finished tests.
- Establish exact D1–D5 parameter profiles, evaluation budgets, task-specific success tolerances and exposure conditions for every family.
- Empirically calibrate the 90% reliability target, five-family minimum, sample counts, tier dependencies and human-reference breadth requirements.
- Validate the separability and coverage of the 200 capabilities; closely related constructs may require revision after empirical testing.
- Develop expanded tier 2–11 gates covering the added capabilities; current intermediate gates are legacy milestones.
- Collect adequate human reference data, especially for extreme expert quantiles. Establish frontier discovery protocols.
- Calibrate supplementary scales and determine whether any psychometric latent-variable model is appropriate.
- Define governance for independent certification, registry maintenance, appeals, contamination and version transitions.

**Central principle:** Build and measure intelligence through demonstrable cognitive primitives, their generalization and integration, rather than relying on superficial resemblance to intelligent behaviour. AICF should be a map of demonstrated capabilities and an engineering roadmap, not a claim to have solved the scientific definition of intelligence.
