# Neural Computer Agent

An experimental system that learns to reason by growing a library of small
experts instead of training one large model. The whole system can become very
large, but only the few parts needed for the task at hand are loaded into
memory and trained, so it runs on an ordinary computer.

## The goal

Most large models are a single network: to use or train any of it, all of it
must be in memory. This project asks whether a system can instead

- learn many different tasks with as little hand-written, task-specific code
  as possible,
- reuse what it learned on one task to learn the next with fewer examples,
- keep growing without forgetting what it already knows, and
- stay small in memory however much it has learned.

## The idea

![Experts are proposed by a key index over a growing trunk, confirm or reject, and only those that run are trained](docs/expert-routing.webp)

One step of the intended design:

1. **Describe.** A small shared *trunk* turns the input into a description.
   It is the only learned part that is always in memory.
2. **Propose.** A *key index* matches that description against a key stored
   for each expert and proposes a few candidates.
3. **Confirm.** Each candidate reports how well it fits, from its own record.
   A rejection widens the search.
4. **Run and train.** Only the confirmed experts run and learn. Their state
   is stored beside them on disk.

The trunk has versions. It grows by adding new parts beside the old ones, so
experts built on an earlier version keep working.

A *kernel* holds this together. Experts never call each other; they declare
what they take and give, and the kernel plans a route through them, loads
them when needed and evicts them when not. The kernel names no task: every
task-specific part lives in a separate package and is installed like any
other expert.

![Current input passes through an agent and a chain of concepts to the output; the concepts consult and update a working memory of channels and a scratchpad, and a long-term memory](docs/Cognitive%20model.png)

How the agent is meant to think:

- **Working memory.** *Channels* hold what was recently seen, heard and
  done: a frame buffer, an audio buffer and an event buffer. A *scratchpad*
  holds what the agent writes for itself.
- **Long-term memory.** The stored experts and the trunk they read.
- **Concepts.** The input is worked on in steps, one concept after another,
  each free to consult and update both memories. A concept holds hypotheses,
  each something that could be done now with the chance that it is right:
  an output, an asking of the kernel, or waiting.
- **Putting out or thinking on.** After each concept the step is summed up
  as the best hypothesis, the risk of going on and the risk of putting out
  now. The hypothesis is taken where going on is the greater risk;
  otherwise the next concept is asked, or the next step awaited. This is
  the minimum risk-ratio rule of §76.2. The diagram’s decision box uses
  an upper bound on the same ratio. Set `Thresholds(ratio_bound="maximum")`
  to select that rule. A host can set `think(..., passes=n)` to refine the
  same input over at most `n` traversals, sharing one cost budget.

## Status

The full planner and learning stack still require Python. The
[native episode runtime](ARCHITECTURE.md#native-episodes) can select and run
trusted shared libraries, remember the last accepted output and update
evidence from feedback entirely in Elisa. Python callers can use
`nca.episodes.Session`. Optional Elisa kernels accelerate selected operations.
[Architecture](ARCHITECTURE.md) maps the implementations to the theory,
Lean proofs and executable tests.

- **Execution and memory.** The kernel plans with typed contracts, loads and
  evicts experts, and admits candidates on fresh evidence. Immutable blocks
  preserve earlier experts. Working memory includes a scratchpad and can
  page channels to durable storage with replaceable eviction and prefetch rules.
- **Thinking and learning.** The agent ranks experts, follows nested routes
  and can explore within a bounded allowance. It weighs the risks of
  answering and waiting, tracks progress and distinguishes the need to adapt
  from permission to change an existing expert.
- **Planning and inference.** The agent revises competing explanations,
  reserves probability for unseen alternatives and seals forecasts before
  acting. Plans can branch on observations and use waypoints and learned
  horizons. Finite models support causal and counterfactual queries, goal
  inference from behavior and choices subject to per-entity floors.
- **Under test:** a small learner taught only by reward from the screen,
  choosing between experts by their own record, and how few judgements a
  new task needs; a learner that looks back in the working memory. External
  learners can score the next two presses with a learned successor model,
  request an episodic memory read within a step budget, and use immediate
  reward to relearn which physical control issues a proposed action.
  A frozen learner can also calibrate each visual reader’s early-output
  confidence and risk-ratio bounds from signed rewards and the cost of closer looks.
  An inference-only load can run that policy with a bounded feature window
  and load its decision weights independently of its training history.
  One such frozen learner, taught on a reflex task and a two-press planning
  task, presses at the first frame on the first with almost no closer looks.
  On the second it looks closer at most steps and searches ahead where
  pressing now and continuing compete.
  A concept can discover a request from a newly installed manifest, bind it
  to working-memory observations, and ask the kernel to interpret an unfamiliar
  result through a compatible expert. Paired outcomes can rank providers that
  share a contract and estimate when consultation improves a decision.
  With a deterministic transition model and faithful state keys, a concept
  can keep a plan in working memory and revise it when observations diverge.
- **Not built yet:** efficient plan validation from uncertain visual observations; regrouping experts by use; and a search that reaches a first reward where
  random presses do not.

Measurements, including negative results, are in the dated research diary.

## Where to look

| Path | Contents |
|---|---|
| [`src/nca/`](src/nca) | The kernel and its generic runtimes |
| [`THEORY.md`](THEORY.md) | Index of the mathematical chapters in [`theory/`](theory) |
| [`lean/`](lean) | Lean proofs of the theory |
| [`ARCHITECTURE.md`](ARCHITECTURE.md) | How theory, proofs and code correspond |
| [`diary/`](diary) | Predictions, experiments and measurements by date |
| [`docs/Neural-Computer-Agent.md`](docs/Neural-Computer-Agent.md) | The original design specification |
| [`AGENTS.md`](AGENTS.md) | Rules for contributors |

## Getting started

    uv sync
    uv run pytest

The package requires nothing but Python. NumPy and PyTorch, which `uv sync`
installs as the group `comparison`, serve its tests and benchmarks alone.
Numbers go in as any object that lends its memory, or as lists, and come out as
`memoryview`s, which both read without a copy: see [`nca.buffers`](src/nca/buffers.py).

The tests of native code need the installed Elisa compiler, `elisac-stage1` on
`PATH`, Elisa Learn's sources, and the kernels that this builds. Without one of
them they are skipped, and the end of the run says how many and why:

    export ELISA_LEARN_SOURCES=path/to/elisa-learn/src
    make -C src/nca/native/building
    uv run python -m nca.native
    uv run python -m nca.native old_stores

The `make` command compiles the program that builds native code, which the
others run. `ELISA_STAGE1` and `ELISA_RUNTIME_OBJ` name another compiler and its
run-time object.

The last kernel imports memory stores of the earlier format and needs SQLite, whose headers and library are in the package
`libsqlite3-dev` on Debian and Ubuntu.

To run several test processes side by side, name an empty folder in
`ELISA_AGENT_LIBRARY`: they then build the C library once, in it.

`tests/python_loops.txt` lists the Python that still loops, and a test fails
when it grows: recurring work belongs in Elisa. `tests/published_interface.txt`
lists the C functions that were published, and a test fails when one is lost or
changed. The C library is built and
tested where Python can neither start nor load by

    make -C src/nca/native/interface test-without-python \
        ELISA_LEARN_SOURCES=path/to/elisa-learn/src BUILD=/tmp/elisa-agent

On Debian and Ubuntu `python-free-build` does so as root in a folder that holds
no Python at all, and `python-free-run` runs there what was built outside,
without any compiler.

A released core is installed from `requirements.lock`, which pins every
dependency and the build backend by hash. It is generated from `uv.lock`, and
a test fails when the two differ. After changing a dependency, regenerate it:

    uv lock
    uv export --frozen --no-default-groups --group build --no-emit-project -o requirements.lock

Named agents are kept under `~/.elisapkg/agent` and managed with `elisa-agent`:

    uv run elisa-agent add nca-example       # install a package from the index
    uv run elisa-agent packages              # expert packages installed here
    uv run elisa-agent create demo           # lock them as the agent "demo"
    uv run elisa-agent export demo           # print the lock to share
    uv run elisa-agent install a.lock --name copy
    uv run elisa-agent spawn demo -- python host.py
    uv run elisa-agent resume demo 1 -- python host.py

The same command without Python is built by
`make -C src/nca/native/interface command` with the variables above. It finds
packages in the package folders that `ELISA_AGENT_PACKAGES` names, separated by
colons, and shares its home with the Python command. Its `add` installs for
`python3` or for the interpreter that `--python` names. `add` needs `git`, and
`curl` for weights and data.

`add` installs a package's code at the commit its index record names and
downloads its required weights and data, refusing bytes whose size or SHA-256
differ from the record. When the record names a lock, a requirements file in
the package that pins by hash what it adds to the core's dependencies, `add`
installs exactly those files and resolves nothing else; it refuses a lock
whose SHA-256 differs from the record or that would change a version the
environment already holds. Without a lock it says that the package's
dependencies are not pinned. An agent is a lock of package versions and object
references. `install` and
`spawn` refuse a lock the environment does not match. `spawn` runs a host
program with a fresh state directory named by `ELISA_AGENT_STATE`.
Host programs can call `nca.agents.instance_kernel()` to load the experts
selected by the instance’s lock. `resume` runs the host with the existing
numbered state directory, so the host can recover its checkpoint.

Memory stores of the earlier format, SQLite files, are no longer opened. A
store that is given one refuses it and changes nothing. Bring each into a file
of its own once, with the kernel `old_stores` built as above and nothing
writing to the old file:

    from nca.memory.legacy import import_sqlite
    import_sqlite("memory.sqlite", "memory")

This reads all four versions of the format, checks every record and page, and
leaves the old file as it is. A page at a negative address, which only a program that
wrote pages itself could make, has no place in the present format: a store with
one is refused as a whole. The new file appears when it is whole. Until then
the copy lies in `memory.importing`, and an import that was cut short goes on
from there. The same import again finds the new store and changes nothing.
Versions 1 and 2 held records alone, which come to the channel `records` or to
the one that `channel` names. Version 1 did not keep how many positions it had
given out, so pass the highest of them, removed records included, as
`legacy_cursor`. Then open the new file with the capacity that the old store had.
An Elisa program calls `OldStores::imported`.

The proofs build with `cd lean && lake exe cache get && lake build`. Expert
packages are separate repositories that register themselves through the
`nca.packages` entry-point group; the core does not depend on any of them.
