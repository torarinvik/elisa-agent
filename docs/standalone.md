# Running without Python

The aim is that everything Elisa Agent, Elisa Learn and Elisa Distributed offer runs from Elisa, with C and
Python as thin callers. This page says what does so today and which check shows it. *Native* means the
algorithm, its loop and its state run in a program that never starts Python. *Kernel* means Elisa does the
arithmetic while Python still holds the loop or the state. *Python* means there is no Elisa version.

## By capability

| Capability | State | C functions | Check |
|---|---|---|---|
| **Agent** | | | |
| Stores of named channels, retention, stale receipts | Native | yes | `make -C src/nca/native/interface test` |
| Expiring notes (`WorkingChannel`) | Native | yes | the same |
| Storage roots, records and recovery | Native | no | `tests/native/storage_roots.elisa`, `tests/memory/recovery.elisa` |
| Stepping an open set of experts over a store, turn after turn | Native | yes | `make -C src/nca/native/interface test`, `tests/native/live` |
| Routed batches from a store | Native | no | `tests/interface/test_runner.py` |
| Finding typed routes in a growing library: shallowest, stable, cheapest, with error bounds, calls of a named module, and what the library lacks | Native; Python installs contracts as text and builds the plans it reads | yes | `make -C src/nca/native/interface test`, `tests/planner` |
| Batches of routes, and of prices over many lengths, error rates and subsets of the inputs | Native; Python writes the requests as text once and builds the plans it reads | yes | `make -C src/nca/native/interface test`, `tests/planner`, `tests/native/planning.elisa` |
| Following typed routes, contingent and adaptive plans, forecasts, causal queries, inferring goals | Native | yes | `make -C src/nca/native/interface test`, `tests/planner`, `standalone`, `planning`, `branching`, `horizon`, `adaptive`, `forecasting` and `causal` in `tests/native` |
| Installing Python models for goal inference and inverse planning | Kernel; Python packs what the model's callables answer | no | `tests/planner` |
| Choosing among routes, sampling, replaying recorded graphs | Native | no | `choosing`, `sampling` and `graph_replay` in `tests/native` |
| Learning by inquiry against a world | Native | yes | `make -C src/nca/native/interface test`, `tests/learning/inquiry` |
| Learning programs from examples | Native; the Python calls still hold their own loop | yes | `make -C src/nca/native/interface test`, `tests/learning` |
| Learning value models from examples | Kernel or Python | no | `tests/learning` |
| Retained cases, gates and consolidation of a learner | Native from C; the Python classes still hold their own state | yes | `make -C src/nca/native/interface test`, `tests/interface/test_learner.py`, `tests/retention` |
| Decisions from outcomes: sign tests, promotion among challengers, audits, failure and verifier bounds | Native; reading trusted evaluations from a store is Python | yes | `make -C src/nca/native/interface test`, `tests/evidence/test_native_decisions.py` |
| Calibration, trust in signed claims, ladders and asking | Native; Python keeps the evaluations it reads from its store | yes | `make -C src/nca/native/interface test`, `tests/evidence` |
| Finding, checking and opening installed packages | Native; Python calls it too, and writes packages itself | yes | `make -C src/nca/native/interface test`, `tests/objects` |
| **Learn** | | | |
| Square-root ridge learner: train, predict, score, save, resume | Native | yes | `make test-library` |
| Kalman and belief estimation, experts, objectives, row training, matrices | Kernel, with Elisa tests | no | `make test-native-*` |
| Dense networks and populations of them on the CPU: train, fit in many passes with callbacks, scores and checkpoints, predict, score, save, resume | Native | yes | `make test-library` |
| Learned feedback and time constants, plasticity, learning-rate scales on the CPU | Native | yes | `make test-library` |
| Block and Gauss–Newton training on the CPU and Metal | Native; the loops of `MultilayerGLE` and `GLEPopulation` on a GPU are Python | yes | `make test-library` |
| The same on CUDA and ROCm | Written, never run | yes | none |
| Policies, planning, prediction, exploration, plasticity, world models | Kernel | no | `make test` |
| Learning-rate schedules | Native | yes | `make test-library` |
| Metrics, held-out scores, choosing samples, drawing weights | Native | yes | `make test-library` |
| Batching, tables, fitting histories | Python | no | `make test` |
| **Distributed** | | | |
| Transport, collectives, reduction tree | Native | yes | `make test-native` |
| Ridge fits on many processes: retry, cancel, resume, merge | Native; not on Windows | yes | `make test-native` |
| Fits of populations shared out among processes, on the CPU | Native; Python runs the passes where a callback, score or checkpoint comes between them | yes | `make test-native` |
| One network trained by many processes, on Metal | Native, not yet for the CPU; Python runs the blocks for a `before_step` hook or a damping floor below 0.001 | yes | `make test-native` |
| The launcher for other programs | Native; Python on Windows | not a library | `make test` |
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
| Learn trains, infers, scores, saves and resumes natively | Met for ridge models and dense networks on the CPU and, for blocks, on Metal. Open for policies, prediction and exploration. |
| Distributed recovers from lost workers natively | Met for ridge models on one machine. A network's group stops when it loses a process, and resumes from a checkpoint. Tested with up to 8 containers that have an address each, not with separate computers. |
| Versioned C interface with a generated header | Met for the rows marked *yes*. |
| The same results from Elisa, C and Python | Met for ridge models, whose checkpoints agree byte for byte, for dense networks, whose weights and losses agree bit for bit, and for reading a store written from C. |
| Python at most 10% of CPU in each sustained workload | Met by the ridge binding for blocks of 384 features (0.07–0.4%). Missed for small ones: 13% for 16 rows of 64 features, 64% for one row of 16. Met by fits of dense networks over many passes (0.003–0.06% for 20 to 200 passes), but not by a single short pass (10–45%). Met by a network that two processes train for 2,000 steps (0.2–1.4%), but not by one process with 16 samples (20%) nor by small calls of `ridge.fit` (6–42%). Met by measures of 10,000 rows (0.4–7%), missed by those of few (20–76%). |
| Builds and runs with Python blocked | Met on macOS: `make test-without-python` builds and tests the C libraries of all three while Python can neither start nor load. |
| Checks against Python creeping back | The same command also stops a child process or a loaded library that is Python, and `tests/test_python_loops.py` fails when a Python file gains loops. Workflows for hosted CI are written and have never run. |

Fitting blocks of rows, rather than one row per call, is how a Python caller stays under the 10% limit. C and
Elisa callers have no such cost.
