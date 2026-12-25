# Running without Python

The aim is that everything Elisa Agent, Elisa Learn and Elisa Distributed offer runs from Elisa, with C and
Python as thin callers. This page says what does so today and which check shows it. *Native* means the
algorithm, its loop and its state run in a program that never starts Python. *Kernel* means Elisa does the
arithmetic while Python still holds the loop or the state. *Python* means there is no Elisa version.

A fresh checkout holds no program yet. With `elisac-stage1` on `PATH`, or named in `ELISA_STAGE1`, one command makes the
program that builds the kernels and experts of the core and of packages, and `make -C src/nca/native/interface library
command` makes it too:

    make -C src/nca/native/building

It is `src/nca/native/elisa-agent-build`. `python -m nca.native` runs it with the same words for its own interpreter, and
Elisa programs build libraries with `LibraryBuilds` (`native/building/builds.elisa.inc`). It builds what changed since the
last build and says how many products it built and kept; `--rebuild` builds everything, as after another linker or other
headers of Python, which it does not notice. It builds as many products at once as the machine has fast cores, eight at most,
or as `--jobs` says, and puts them in place after all of them have been built.

## By capability

| Capability | State | C functions | Check |
|---|---|---|---|
| **Agent** | | | |
| Stores of named channels, retention, stale receipts | Native | yes | `make -C src/nca/native/interface test` |
| Expiring notes (`WorkingChannel`) | Native | yes | the same |
| Working memory: reading, writing and stepping channels, paging to disk, logs of records, recovery | Native; Python packs the parts of indexed records | yes | `make -C src/nca/native/interface test`, `tests/memory` |
| Trying a rule of the program's own for which pages stay beside a fixed one, and who read and wrote which pages | Native (`public/memory/working.elisa`): the rule is a handler of `PageScores` | no | `tests/native/stores/tried_rules.elisa` |
| Libraries of blocks and keys in folders | Native | yes | `make -C src/nca/native/interface test`, `tests/memory` |
| Storage roots | Native | no | `tests/native/storage_roots.elisa` |
| Stepping an open set of experts over a store, turn after turn | Native | yes | `make -C src/nca/native/interface test`, `tests/native/live` |
| Routed batches from a store | Native | yes | `make -C src/nca/native/interface test`, `tests/interface/test_runner.py` |
| Finding typed routes in a growing library: shallowest, stable, cheapest, with error bounds, calls of a named module, and what the library lacks | Native; Python installs contracts as text and builds the plans it reads | yes | `make -C src/nca/native/interface test`, `tests/planner` |
| Repairing a library step by step with experts that a host supplies | Native; Python passes on the functions that supply and rank them, and founds media | yes | `make -C src/nca/native/interface test`, `tests/native/repairs.elisa`, `tests/planner/test_gaps.py` |
| Getting the experts that a `Kernel` lacks for a goal, also over a medium that is founded for it | Native for Elisa programs (`public/planning/kernel_repairs.elisa`), which load, learn or fetch each expert in a handler | no | `tests/native/kernel` |
| What a `Kernel` can be asked with the types that a program has | Native (`public/planning/offered_goals.elisa`) | no | `tests/native/kernel` |
| A state that a plan of a `Kernel` carries on from event to event, with a saved form | Native (`public/runs/plan_processes.elisa`), for states and events in bytes | no | `tests/native/kernel` |
| Running experts and composites of them over many cases, with scope, effects and allowance | Native for Elisa and C callers, over functions of the caller and native libraries; Python cannot call it yet | yes | `make -C src/nca/native/interface test`, `tests/native/dispatching.elisa` |
| Installing a folder of expert libraries, planning a goal among types and running the plan within an allowance (`Kernel`) | Native for Elisa programs, for experts in libraries and in the program itself, on bytes or on values of the program's own types; experts in libraries may ask others in their course, on bytes. Python has it for experts in libraries, on bytes (`nca.learning.learned.LibraryKernel`); its class `Kernel`, whose experts are objects, is a loop of its own | no | `tests/native/kernel`, `tests/native/programs` |
| Plans that leave part of the work to a slot, plans as experts, and plans that a program spells out | Native for Elisa programs (`public/kernel.elisa`, `public/planning/composed_plans.elisa`): `Kernels::install_required` and `install_plan`, and libraries that call their slots, in runs on bytes. A library cannot both call slots and ask others, and a plan that is spelled out maps over no sequence | no | `tests/native/kernel`, `tests/native/composed_plans.elisa` |
| Routes whose plans change only where attested cases show no harm, all of them or ones that a gate draws | Native for Elisa callers (`public/routes`); C cannot call it yet, and Python has a table of its own | no | `tests/native/evidence/plan_routes.elisa`, `route_consolidation.elisa` |
| Selective answers by ladders of calibrated experts, for several targets or stopping policies | Native (`public/decoding/selective_answering.elisa`, and `public/decoding/ladder_climbs.elisa` for rungs of the program's own); Python passes on a caller's rungs and functions | yes | `tests/native/decoding`, `tests/decoding/test_selective.py` |
| Requests of experts that wait for the answer, and slots whose costs do not add up | Native; Python passes on the method `assess` of an expert | no | `tests/native/planning.elisa`, `tests/runtime/test_kernel.py`, `tests/planner/test_optimize.py` |
| What the messages of a run came from, and what it spent | Native; `public/runs/run_history.elisa` keeps them for many runs of a `Kernel`, also in a file; Python holds the messages of its runs, which are objects, itself | no | `tests/native/kernel`, `tests/runtime/test_workspace.py` |
| Batches of routes, and of prices over many lengths, error rates and subsets of the inputs | Native; Python writes the requests as text once and builds the plans it reads | yes | `make -C src/nca/native/interface test`, `tests/planner`, `tests/native/planning.elisa` |
| Following typed routes, contingent and adaptive plans, forecasts, causal queries, inferring goals | Native | yes | `make -C src/nca/native/interface test`, `tests/planner`, `standalone`, `planning`, `branching`, `horizon`, `adaptive`, `forecasting` and `causal` in `tests/native` |
| Watching what others want, measuring choices under floors, where to look, plans that branch on what is seen, ways through waypoints, thinking until it no longer pays | Native; Python passes on the functions of the caller's world and concepts | yes | `make -C src/nca/native/interface test`, `tests/planner`, `tests/runtime/test_thinking_kernel.py` |
| Keeping the results of pure experts within a limit, checking them again and saving them to a file, and runs that use them | Native for Elisa callers (`public/result_cache.elisa`, `public/runs/cached_kernel.elisa`), as bytes; Python holds its results, which are objects, itself | no | `tests/native/kernel`, `tests/native/saved`, `tests/runtime/test_cache.py` |
| Running a plan of a `Kernel` over many cases, using answers that the program has, asking nobody for what is not read, and telling it which case each answer belongs to and whether it matters | Native for Elisa callers (`public/runs/kernel_cases.elisa`) and for experts that are Python objects (`nca.compile`); C cannot call it yet | no | `tests/native/kernel`, `tests/runtime/test_compile.py` |
| Which experts stay in memory within a budget, and which a prepared route keeps | Native (`public/loaded_experts.elisa`): a program loads and drops its experts in a handler; Python holds its experts, which are objects, itself | no | `tests/native/kernel`, `tests/runtime/test_loader.py`, `tests/runtime/test_residents_kernel.py` |
| Digests of values | Native | no | `tests/runtime/test_cache.py` |
| How far to look ahead in each context, when to stop refining, and which policies are safe by their audits | Native (`public/planning/learned_depths.elisa`, `public/planning/adaptive_plans.elisa`, `public/decoding/stopping_rules.elisa`, `public/evidence/safe_policies.elisa`), for a search or ladder of the program's own too, and kept as bytes; Python numbers its contexts and passes on its runs | yes | `tests/native/acting`, `tests/planner`, `tests/native/test_native_policies.py` |
| The best moves in a world of the program's own, what a choice is worth among others, which goals another has by its moves and what it values by its paths, where to look, ways to a goal and through waypoints | Native for Elisa programs (`public/acting`), which give the world in a handler; Python packs what a model's callables answer for its batches of moves and paths | yes, without learning values from a world | `tests/native/acting`, `tests/planner` |
| Choosing which experts to ask | Native; Python holds the arrays that a chooser learned | yes | `make -C src/nca/native/interface test`, `tests/native/choosing` |
| Drawing cases for a decision, and replaying plans over recorded cases that need not fit into memory | Native for Elisa programs (`public/evidence/sampled_gates.elisa`, `public/routes/recorded_trials.elisa`); Python's `nca.retention` replays graphs of native ports by a kernel of its own | no | `tests/native/evidence`, `sampling` and `graph_replay` in `tests/native` |
| Learning what matters, what to look at and which parts of a whole were wrong, against a world too | Native for Elisa programs (`public/inquiring`), which give the world in a handler; Python passes on the functions that read a probe | yes | `make -C src/nca/native/interface test`, `tests/native/inquiring`, `tests/learning` |
| Relations between what is read: found from judgements, composed, moved, and lines continued or cut by them | Native for Elisa programs (`public/relations`), whose values are truth values, numbers and sets; Python and values of its own types answer the same questions through the binding | yes | `make -C src/nca/native/interface test`, `tests/native/relating`, `tests/learning/test_relations.py` |
| Learning programs from examples: found, tested on fresh cases, kept as bytes and installed as experts | Native (`public/learned/programs.elisa`) over the experts in libraries of a `Kernel`; Python holds handles on it (`nca.learning.learned`), and its searches over experts that are objects call the same kernels | yes | `make -C src/nca/native/interface test`, `tests/native/programs`, `tests/learning` |
| Teaching and taking over a task, searches that ask their caller, credit for proposals, where to look, fitting decoders | Native, for Elisa programs in `public/teaching`; the Python classes call the same kernels by interfaces of their own | yes | `make -C src/nca/native/interface test`, `tests/learning` |
| Learning signs, credit and answers by their parts, and following blocks with few looks, each also from a file | Native; Python calls it, C cannot yet | no | `tests/learning`, `tests/native/saved` |
| Learning value models from examples: tables, intervals, cuts along directions, products, prototypes, lines, affine maps and curves; found, tested, kept as bytes and installed as experts | Native (`public/learned/models.elisa`); Python learns, keeps and asks them (`nca.learning.learned`) and cannot install one in a `Kernel` yet | no | `tests/native/programs` |
| Which parts of many tasks are worth an expert of their own, and how large experts should be | Native (`public/planning/shared_parts.elisa`); Python gives numbers to the parts and users of its caller | no | `tests/native/programs`, `tests/test_granularity.py` |
| Acquiring interfaces between experts: bridges, heads, companions, composed features, trees with features proposed on the way, and merged answers | Native for Elisa programs (`public/learned`), which have the experts and what fits them; Python passes on its functions (`nca.learning.interfaces`, `features`, `discovery`) | yes | `tests/native/proposing`, `tests/learning` |
| Searching for routes by witnesses' suggestions, among hypotheses, within a shared budget and with few questions | Native for Elisa programs (`public/searching`), which have the experts, hypotheses and answers; Python passes on its functions (`nca.learning.witness`, `version_space`, `behaviour_table`, `rounds`) | yes | `tests/native/searching`, `tests/learning` |
| Learning specialists for the cases on which an expert errs | Native (`public/learned/regions.elisa`); Python passes on the functions that learn them | no | `tests/native/regional_experts.elisa`, `tests/learning` |
| Retained cases, gates, readiness and surprises | Native; Python runs plans of its own experts and records what a piece of them does | yes | `make -C src/nca/native/interface test`, `tests/interface/test_learner.py`, `tests/retention` |
| Decisions from outcomes: sign tests, promotion among challengers, audits, failure and verifier bounds | Native; Python holds the loops of promotion and of walks over risks | yes | `make -C src/nca/native/interface test`, `tests/evidence/test_native_decisions.py` |
| Calibration, trust in signed claims, ladders and asking | Native, reading trusted evaluations from a store too | yes | `make -C src/nca/native/interface test`, `tests/evidence` |
| Asking while unsure: what an asking is worth, how sure to be and whom to trust, learned over many inquiries and kept as bytes | Native (`public/thinking/unsure.elisa`); a `Kernel` serves the askings where the program wants it to (`public/thinking/kernel_askings.elisa`). Python holds the record and calls the same kernels | no | `tests/native/unsure.elisa`, `tests/native/own_worths.elisa`, `tests/native/kernel_askings.elisa`, `tests/runtime/test_asking.py` |
| Decoding symbols from readings, partitions, prefixes, priors, exact limits and tails of counts | Native (`public/decoding/decoding.elisa`, `public/decoding/term_evaluation.elisa`, whose risks and meanings are effects, and `public/decoding/prior_selection.elisa` with a saved form); Python passes on a caller's functions | yes | `make -C src/nca/native/interface test`, `tests/native/decoding`, `tests/decoding` |
| Finding, checking and opening installed packages | Native; Python calls it too | yes | `make -C src/nca/native/interface test`, `tests/objects` |
| Making, checking and keeping the objects of packages, and saving them to a folder | Native; Python describes objects by classes of its own and holds the store by a handle, C cannot make any yet | no | `tests/native/packages`, `tests/objects` |
| Writing and reading folders of packages | Native (`public/packages/package_folders.elisa`); Python hands over its list, C reads such folders and writes none yet | no | `tests/native/packages` |
| Installing packages in a `Kernel`: experts by their libraries, refinements, and the exports of composites, with slots for what these require | Native for Elisa programs (`public/packages/package_kernels.elisa`); Python has the kernel find what has to be installed and builds its own experts from that | no | `tests/native/kernel/test_installed_packages.py` |
| Named agents: their home, locks, blobs, instances and host programs | Native, also as the program `elisa-agent`; Python supplies the packages of its environment | yes | `make -C src/nca/native/interface test`, `tests/objects`, `tests/interface/test_command.py` |
| Adding a package from an index | Native, by `elisa-agent add`, which starts `git`, `curl` and `uv` or `pip`. Installing Python code needs the interpreter it is for | no, a program | `tests/objects/test_catalog.py`, `test_catalog_lock.py`, `test_downloads.py` |
| **Learn** | | | |
| Square-root ridge learner: train, predict, score, save, resume | Native | yes | `make test-library` |
| Kalman filters, beliefs, particles, noise, calibration, change detection, least squares | Native; Python's estimators are handles, its noise, calibration and change classes hold an array that they lend | yes | `make test-library` |
| Mixtures and teams of experts with a router | Native; Python steps single experts and runs fits of your own layers | yes | `make test-library`, `make test-native-experts` |
| Objectives, row training, matrices | Native for Elisa programs; kernels from Python | no | `make test-native-objectives`, `test-native-rows`, `test-native-matrices` |
| Dense networks and populations of them on the CPU: train, fit in many passes with callbacks, scores and checkpoints, predict, score, save, resume | Native | yes | `make test-library` |
| Learned feedback and time constants, plasticity, learning-rate scales on the CPU | Native | yes | `make test-library` |
| Block and Gauss–Newton training on the CPU and Metal | Native; the loops of `MultilayerGLE` and `GLEPopulation` on a GPU are Python | yes | `make test-library` |
| The same on CUDA | Native | yes | `make test-library` on a machine with such a card |
| The same on ROCm | Written, never run | yes | none |
| Policies: actor and critic for many environments or one, critics of all outcomes, learning from whole rollouts | Native, rollouts also on Metal; `OwnedPolicies::made` and `OwnedRollouts::made` give learners that hold their own memory | yes | `make test-library` |
| Predictions of what follows, contexts, corrections, goals, world models, plans and searches | Native; Python runs predictors on a GPU and plans that score with a function of the caller | yes | `make test-library` |
| Exploration: bandits, curiosity, progress | Native | yes | `make test-library` |
| Learning-rate schedules | Native | yes | `make test-library` |
| Metrics, held-out scores, choosing samples, drawing weights | Native | yes | `make test-library` |
| Tables from CSV files, labels, files | Native | yes | `make test-library` |
| Data sets, fitting histories | Native | yes | `make test-library` |
| **Distributed** | | | |
| Transport, collectives, reduction tree | Native | yes | `make test-native` |
| Ridge fits on many processes: retry, cancel, resume, merge | Native | yes | `make test-native` |
| Fits of populations shared out among processes, on the CPU | Native; Python runs the passes where a callback, score or checkpoint comes between them | yes | `make test-native` |
| One network trained by many processes, on the CPU or Metal | Native; on Metal, Python runs the blocks for a `before_step` hook or a damping floor below 0.001 | yes | `make test-native` |
| The launcher for other programs | Native | not a library | `make test-native` |
| All of the above on Windows 11 | Native, tested in a virtual machine; the Python package is untested there | yes | `make windows-folder`, run on Windows |
| **Conversation package** | | | |
| Reasoner, continual learner, their supervisor and trace | Native | no, programs | its live pressure runs |
| Paced driver, audit of its trace, session over the standard streams | Native | no, programs | its tests |
| Fitting the first decoder of the character learner | Native | no, a program | its tests |
| Fitting the other first models, teaching, `foreground.py`'s checks | Python | no | its tests |

Learn does not need Distributed. Distributed's ridge trainer compiles against Learn's sources.

## By requirement

| Requirement | State |
|---|---|
| No Python needed at run time | Met by the *Native* rows only. |
| No algorithm or lasting state held by Python | Open: every *Kernel* and *Python* row. |
| Agent's event loop without Python in each turn | Met from C and Elisa, and for the conversation's reasoner, learner and driver. |
| Learn trains, infers, scores, saves and resumes natively | Met for ridge models, dense networks, policies, predictors, exploration, estimation and experts on the CPU and, for networks trained in blocks, on Metal. Open for predictors and single steps of policies on a GPU, and for objectives, which have no C functions. CUDA and ROCm are built and have never run. |
| Distributed recovers from lost workers natively | Met for ridge models on one machine. A network's group stops when it loses a process, and resumes from a checkpoint. Tested with up to 8 containers that have an address each, and on Windows 11 in a virtual machine, not with separate computers. |
| Versioned C interface with a generated header | Met for the rows marked *yes*. `elisa_agent_abi_version`, `elisa_learn_abi_version` and `elisa_distributed_abi_version` change when a caller would break. `tests/test_published_interface.py` in each project fails when a published function or struct is lost or changed. |
| Ownership, borrowed buffers, cancelling, errors, threads and teardown are defined | Met: the comment that opens `src/nca/native/interface/elisa_agent.elisa`, Learn's `src/interface/elisa_learn.elisa` and Distributed's `src/native/group.elisa` is the contract. |
| No memory is lost, or touched outside a caller's arrays | Met on macOS as far as it is watched: the C callers of all three end without a leak under `leaks --atExit`, and without a fault with `DYLD_INSERT_LIBRARIES=/usr/lib/libgmalloc.dylib`, which ends every array from `malloc` at unreadable memory, give or take 15 bytes. Most of the Agent's callers keep their arrays on the stack, where nothing watches. |
| Thin bindings with type information | Met by the Agent and Distributed, whose functions all state their types. Partly by Learn, where a stub types the package's own names. |
| Python programs keep working | Met: every public Python name of 11 December 2026, before the move to Elisa, can still be imported. See [below](#moving-a-program-off-python). |
| The same results from Elisa, C and Python | Met for ridge models, whose checkpoints agree byte for byte, for dense networks, whose weights and losses agree bit for bit, and for reading a store written from C. |
| Builds and runs with Python blocked | Met on macOS: `make test-without-python` builds and tests the C libraries of all three while Python can neither start nor load. |
| Checks against Python creeping back | The same command also stops a child process or a loaded library that is Python, and `tests/test_python_loops.py` fails when a Python file gains loops. Workflows for hosted CI are written and have never run. |

## Writing a program in Elisa

A program includes modules of `src/nca/native/public` and is compiled with that folder and `src/nca/native/abi` as include
folders, beside the sources of Elisa Learn. The comment that opens each module shows its use.

| To | Include | Call |
|---|---|---|
| Install experts and answer goals with them | `kernel.elisa` | `Kernels::opened`, `install_folder`, `install_own`, `answer` |
| Leave part of a plan to whoever uses it | `kernel.elisa` | `Kernels::install_required`, `plan`, `install_plan` |
| Ask one certain expert, or spell out a plan | `planning/composed_plans.elisa` | `ComposedPlans::of_expert`, `plan` |
| Get the experts that a goal lacks | `planning/kernel_repairs.elisa` | `KernelRepairs::repaired`, handling `ExpertSupply` |
| See what can be asked with what there is | `planning/offered_goals.elisa` | `OfferedGoals::offered`, `plan`, `values`, `experts` |
| Carry a state on from event to event | `runs/plan_processes.elisa` | `PlanProcesses::started`, `step`, `state`, `saved`, `resumed`; `step_with`, handling `OwnExperts` |
| Plan in a world of the program's own | `acting/prospects.elisa` | `Prospecting::opened`, `chosen`, `worth`, handling `ActingWorld` |
| Tell what another wants, and what it does next | `acting/watching.elisa`, `acting/path_values.elisa` | `Watchers::opened`, `seen`, `weights`, `expected`; `PathValues::learned`, `foreseen` |
| Measure a choice, and keep floors | `acting/meaningful_choices.elisa`, `acting/floors.elisa` | `MeaningfulChoices::measured`, handling `EntityWorlds`; `Floors::weighed`, `chosen` |
| Tell whether two structures are the same but for the names of their parts | `relations/structures.elisa` | `Structures::renaming`, `may_be_alike` |
| Keep a graph of parts in order, and write a tree as a table | `learned/part_graphs.elisa` | `PartGraphs::keep`, `tree`, handling `GraphLinks`, `GraphKeeper` |
| Make a type of what a tree learned to tell apart | `learned/tree_states.elisa` | `TreeStateTypes::coded`, `meaning` |
| Choose the inputs in which most is read that was never met | `searching/unmet_inputs.elisa` | `UnmetInputs::chosen` |
| Keep a learner's cases, gate what its routes change to, screen, consolidate, evict and save it | `learned/kept_learner.elisa` | `KeptLearners::recorded`, `gated`, `consolidated`, `answered`, `saved` |
| Find the actions that can be carried on for longest | `acting/looking_ahead.elisa` | `ActionsAhead::furthest`, handling `SituationsAhead` |
| Pass a skill along a chain of learners, counting the lessons of paid runs | `teaching/passing_on.elisa` | `PassingOn::taught`, `chained`, handling `LessonRuns`, `ChainedPupils` |
| Regulate when keys may change, and learn why they surprise and when something new is due | `learned/key_regulation.elisa` | `ReadyKeys::observed`, `called`, `shares`, `KeySurprises::reason`, `due` |
| Learn a machine from the answers to sequences that it chooses, also of what one more symbol changes | `teaching/questioned_machines.elisa` | `QuestionedMachines::learned`, `of_changes`, `of_differences`, `composed`, handling `SequenceAnswers` |
| Plan an action for each outcome that may be seen, in a world of the program's own | `acting/branching_plans.elisa` | `BranchingPlans::planned`, `step`, `followed`, handling `BranchingWorld` with `BranchingHorizon` or `BranchingPolicy` |
| Find a way to a goal, and where to look first | `acting/ways.elisa`, `acting/followed_ways.elisa`, `acting/looking.elisa` | `Ways::shortest`, `through`, handling `Predictions`; `FollowedWays::next`; `Looking::chosen` |
| Look only as far ahead as it pays | `planning/adaptive_plans.elisa`, `planning/learned_depths.elisa` | `AdaptivePlans::decided`; `LearningDepths::opened`, `chosen`, `judged`, for a search of the program's own; `LearnedDepthImages` |
| Stop refining when it no longer pays | `decoding/stopping_rules.elisa` | `Stopping::fitted`, `learn`, `stops`; `RefiningOrder::chosen`; `StoppingRuleImages` |
| Let a compact expert take the place of a piece in the routes that ask it | `routes/route_consolidation.elisa` | `PieceConsolidation::recorded`, `recorded_beside`, `proposed`, `replaced`, `sampled`, handling `RouteExamples` and `RouteTrials` |
| Answer over all that an expert offers for a case | `evidence/alternative_plans.elisa` | `AlternativePlans::planned`, `answered`, handling `RankedOutputs` |
| Say which policies are safe by their audits | `evidence/safe_policies.elisa` | `Certifying::ordered`, `declared` |
| Find out what to look at, and judge by that alone | `inquiring/inquirers.elisa` | `Inquirers::opened`, `judged`, `looks`, `votes_looked`; `run`, handling `InquiryWorld`; `InquirerImages` |
| Learn which part of a whole was wrong | `inquiring/judged_wholes.elisa` | `Wholes::against`, `correct`, `study`, handling `JudgedParts` |
| Read a scene from the places its values mark | `inquiring/anchor_pools.elisa`, `inquiring/anchored_scenes.elisa` | `AnchorPools::pool`, `turns`; `AnchoredScenes::anchors`, `read` |
| Read how the parts of a situation stand to one another | `relations/probes.elisa`, `relations/probe_composing.elisa`, `relations/probe_moving.elisa`, `relations/probe_values.elisa` | `Probes::same`, `order`, `step`; `ProbeComposing::slot_values`, `pool`, `agreeing`, `moved`; `ReadingValues::of` over a `SlotValues` table |
| Find the relation that judgements turn on | `relations/relation_finding.elisa` | `Finding::relations` |
| Go on with a line, or cut slots into lines | `relations/line_continuing.elisa`, `relations/slot_cuts.elisa` | `Continuing::continued`, handling `LineSteps`; `Cuts::opened`, `next`, `slot` |
| Join names through statements, or line up two rings | `relations/name_joining.elisa`, `relations/ring_turns.elisa` | `Joining::words`; `Turning::turns` |
| Find which parts deserve an expert | `planning/shared_parts.elisa` | `SharedParts::gathered` |
| Keep pages by a rule of the program's own | `memory/working.elisa` | `WorkingMemories::guard_by` with `KeepingRule.Asked`, handling `PageScores`; `misses`, `read_as`, `accesses` |
| Match a type to a contract's, or fill in its variables | `planning/type_texts.elisa` | `TypeTexts::matched`, `instance`, `variables` |
| Say how often what is learned may be wrong | `certified_acquiring.elisa` | `CertifiedAcquirers::opened` |
| Learn a program from examples | `learned/programs.elisa` | `LearnedPrograms::learned`, `install` |
| Let what one expert says stand for what another says | `learned/bridging.elisa` | `Bridging::routes`, handling `BridgeBuilder` |
| Fit heads on features, and refine these where no head is right | `learned/heads.elisa` | `HeadSearch::searched`, handling `HeadFitter` |
| Find what tells apart the cases that a feature leaves together | `learned/companions.elisa` | `Companions::refined`, handling `CompanionObserver` |
| Compose features by the types of transformations | `learned/feature_composing.elisa` | `FeatureComposing::composed_by`; `composed`, handling `FeatureLibrary` |
| Grow a tree that thinks of features on the way, or merge answers into codes | `learned/fitting.elisa` | `LearnedFitting::grown`, handling `FeatureProposer`; `merged` |
| Search for a route by what witnesses of the program's experts suggest | `searching/route_proposals.elisa` | `RouteProposals::library`, `proposed`, `steps`, handling `RouteProposer` |
| Keep the hypotheses that agree with observations, and find the input that tells them apart | `searching/agreeing_hypotheses.elisa`, `searching/narrowing.elisa` | `Agreements::fitted`, `question`, handling `AgreementHost`; `Narrowings::narrowed`, handling `NarrowingHost` |
| Share a budget among attempts, or keep account of questions | `searching/attempt_budgets.elisa`, `searching/question_accounts.elisa` | `SharedBudgets::next`, `report`; `QuestionAccounts::begun`, `next`, `answered` |
| Learn a model of one value | `learned/models.elisa` | `LearnedModels::learned`, `install`, and run plans with `OfModels` |
| Keep either and open it again | the same | `ProgramImages::saved`, `opened`; `ModelImages::saved`, `opened` |
| Learn specialists where an expert errs | `learned/regions.elisa` | `LearnedRegions::offers`, handling `RegionLearner` |
| Install packages | `packages/package_kernels.elisa` | `InstalledPackages::install` |
| Ask while unsure, and learn from it | `thinking/unsure.elisa` | `Askers::opened`, `inquire`, `think`, handling `Inquiring`; `think_by`, handling `Worths` (`thinking/worths.elisa`), to state itself what askings are worth; `AskerImages` |

## Moving a program off Python

A Python program need not change: its imports and calls are the same, and more of the work behind them runs in
Elisa. Build the kernels first, since what has not been built falls back to slower Python or is refused.
`NCA_NATIVE=required` makes the Agent refuse every such fallback.

To leave Python, build the libraries (`make library` in Learn, `make native ridge-library population blocks` in
Distributed and `make -C src/nca/native/interface library` here), include the headers that this writes, and replace the
calls:

| In Python | In C | Header |
|---|---|---|
| `nca.memory.IndexedStore` | `elisa_agent_store_create`, `_inspect`, `_read`, `_write`, `_compact` | `elisa_agent.h` |
| Working memory and its records | `elisa_agent_memory_*`, `elisa_agent_record_*` | `elisa_agent.h` |
| `nca.planner.RoutePlanner` | `elisa_agent_planner_open`, `_add`, `_route`, `_routes`, `_close` | `elisa_agent_planning.h` |
| `nca.planner.agency`, `wanting`, `looking`, `branching` and `waypoints`, `nca.thinking` | `elisa_agent_prospects_*`, `_watching_*`, `_choice_parts`, `_floors_weigh`, `_look_*`, `_branches_*`, `_way_*`, `_waypoints_*`, `_think` | `elisa_agent_acting.h` |
| `nca.agents` | `elisa_agent_homes_create`, `_install`, `_lock`, `_run`, `_admit`, or the program `elisa-agent` | `elisa_agent_homes.h` |
| `nca.decoding` | `elisa_agent_reader_open`, `_read`, `elisa_agent_automaton_decode` and others | `elisa_agent_decoding.h` |
| Experts stepped in a loop of your own | `elisa_agent_loop_open`, `_step`, `_run`, `_reset`, `_install`, `_review`, `_fitted_revision`, `_measure` | `elisa_agent.h` |
| `elisa_learn.estimation.RidgeLearner` | `elisa_learn_ridge_begin`, `_observe`, `_solve`, `_predict` | `elisa_learn.h` |
| `elisa_learn.networks.DenseNetwork` | `elisa_learn_network_begin`, `_fit`, `_predict`, `_save` | `elisa_learn_networks.h` |
| `elisa_learn.networks.BlockLearner` | `elisa_learn_blocks_begin`, `_train`, `_save` | `elisa_learn_networks.h` |
| Policies and rollouts | `elisa_learn_actor_*`, `_policy_*`, `_rollout_*` | `elisa_learn_policies.h` |
| Distributed's `ridge.fit` | `elisa_ridge_fit` | `elisa_ridge.h` |
| Distributed's populations and shared networks | `elisa_population_fit`, `elisa_blocks_train` | `elisa_population.h`, `elisa_blocks.h` |

Files carry over: a store, a ridge learner and a dense network saved by one language are read by the others. An
Elisa program can call the same modules without the C interface. The C callers under each project's `tests` are complete
examples, and `docs/library.md` in Learn and Distributed's README describe their functions.
