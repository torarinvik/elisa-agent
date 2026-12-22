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
| Stepping an open set of experts over a store | Native | no | `tests/native/live` |
| Routed batches from a store | Native | no | `tests/interface/test_runner.py` |
| Route search, specialized contracts, contingent and adaptive plans, forecasts, causal queries | Native | no | `standalone`, `planning`, `branching`, `horizon`, `adaptive`, `forecasting` and `causal` in `tests/native` |
| Scoped and inverse planning, plans by positions | Kernel or Python | no | `tests/planner` |
| Choosing among routes, sampling, replaying recorded graphs | Native | no | `choosing`, `sampling` and `graph_replay` in `tests/native` |
| Learning by inquiry against a world | Native loop, called from Python | no | `tests/learning/inquiry` |
| Learning programs and value models from examples | Kernel or Python | no | `tests/learning` |
| Retained cases and consolidation | Kernel | no | `tests/retention` |
| Decisions from outcomes: sign tests, promotion among challengers, audits, failure and verifier bounds | Native; reading trusted evaluations from a store is Python | yes | `make -C src/nca/native/interface test`, `tests/evidence/test_native_decisions.py` |
| Calibration, trust, ladders and asking | Python, few kernels | no | `tests/evidence` |
| Package discovery, signatures and manifests | Python | no | `tests/objects` |
| **Learn** | | | |
| Square-root ridge learner: train, predict, score, save, resume | Native | yes | `make test-library` |
| Kalman and belief estimation, experts, objectives, row training, matrices | Kernel, with Elisa tests | no | `make test-native-*` |
| Dense networks and populations of them on the CPU: train, fit in many passes, predict, score, save, resume | Native; `MultilayerGLE.fit` and `GLEPopulation.fit` call it, but Python runs the passes where a callback, score or checkpoint comes between them | yes | `make test-library` |
| Learned feedback and time constants, plasticity, learning-rate scales on the CPU | Native | yes | `make test-library` |
| Block and Gauss–Newton training, GPUs | Kernel | no | `make test` |
| Policies, planning, prediction, exploration, plasticity, world models | Kernel | no | `make test` |
| Learning-rate schedules | Native | yes | `make test-library` |
| Batching, metrics, tables, fitting histories | Python | no | `make test` |
| **Distributed** | | | |
| Transport, collectives, reduction tree | Native | yes | `make test-native` |
| Coordinating ridge workers: retry, cancel, resume | Native | no, a program | `make test-native` |
| Fits of populations shared out among processes, on the CPU | Native; Python runs the passes where a callback, score or checkpoint comes between them | yes | `make test-native` |
| Data-parallel networks | Kernel | no | `make test` |
| The launcher for other programs | Native; Python on Windows | not a library | `make test` |
| **Conversation package** | | | |
| Reasoner, continual learner, their supervisor and trace | Native | no, programs | its live pressure runs |
| Fitting the first model, the paced driver, the audit | Python | no | its tests |

Learn does not need Distributed. Distributed's ridge trainer compiles against Learn's sources.

## By requirement

| Requirement | State |
|---|---|
| No Python needed at run time | Met by the *Native* rows only. |
| No algorithm or lasting state held by Python | Open: every *Kernel* and *Python* row. |
| Agent's event loop without Python in each turn | Met for the conversation's reasoner and learner. Its driver is Python. |
| Learn trains, infers, scores, saves and resumes natively | Met for ridge models and for dense networks on the CPU. Open for GPUs and the other ways to train a network. |
| Distributed recovers from lost workers natively | Met for ridge models on one machine. Several machines are untested. |
| Versioned C interface with a generated header | Met for the rows marked *yes*. |
| The same results from Elisa, C and Python | Met for ridge models, whose checkpoints agree byte for byte, for dense networks, whose weights and losses agree bit for bit, and for reading a store written from C. |
| Python at most 10% of CPU in each sustained workload | Met by the ridge binding for blocks of 384 features (0.07–0.4%). Missed for small ones: 13% for 16 rows of 64 features, 64% for one row of 16. Met by fits of dense networks over many passes (0.003–0.06% for 20 to 200 passes), but not by a single short pass (10–45%). |
| Builds and runs with Python blocked | Met for the two C libraries, `ridge_train` and their tests, on macOS. |
| Checks against Python creeping back | The `make` targets above fail on a linked Python. No hosted CI runs them. |

Fitting blocks of rows, rather than one row per call, is how a Python caller stays under the 10% limit. C and
Elisa callers have no such cost.
