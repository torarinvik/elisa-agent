## General-purpose architecture

Design the system to scale and remain extensible toward performing any task at
any level of complexity. Avoid fixed architectural limits on the kinds or
combinations of capabilities it can accommodate; resource limits and actual
capabilities must still be represented honestly and tested.

Keep the core system extensible to new tasks and expert types without hard-coding
arithmetic or any other domain expert into generic planning, interfaces, or
runtime logic. Implement task-specific capabilities as replaceable modules
registered through general interfaces. Existing task-specific pipelines are
research examples, not a fixed catalog of the system's possible capabilities.

### No hard-coded or hand-coded tasks in the core

The core is everything under `src/nca/`, including its native kernels. It must work unchanged for tasks nobody has written yet.

- The core never names a task, data set, domain type, vocabulary, label set,
  opcode, symbol meaning, or the route shape of one pipeline, and it carries
  no constants, thresholds, or heuristics tuned to one domain. Examples and
  documentation in the core use neutral or clearly hypothetical types.
- Task knowledge enters only through general interfaces: experts and their
  manifests, contracts and types, and parameters such as vocabularies,
  arities, semantics, priors, or certificates supplied by a domain.
- Each expert or collection of experts lives in its own independent Git
  repository outside the core checkout, in a location chosen by the developer,
  with its data, implementations, experiments, tests and any domain-only native
  kernels. Source code, package metadata, tests and contributor instructions
  must not require a particular machine-specific checkout path. No expert
  packages live inside this core repository. Packages depend on public core
  interfaces. Task domains never import another task domain;
  they may use generic expert libraries through declared public dependencies.
  The core source, tests, build metadata and lockfile never depend on an expert
  package. Register
  optional packages through the generic `nca.packages` entry-point group; the
  core contains no fixed package catalog or package-specific import shims.
  A future package manager may use this boundary without moving implementations
  back into the kernel. `tests/test_layout.py` enforces this; extend the check
  rather than weaken it. Domains share types only by naming the same type
  identifier: each states the shared constructor object with identical
  contents, so it has one reference. The core defines no value types at all,
  not even general-purpose ones such as truth values or integers.
- Keep generic runtimes, learning and composition mechanisms in the core.
  Replaceable expert implementations, including generic expert libraries,
  belong in independent packages. Share reusable expert code through declared
  public library interfaces instead of copying it into task domains. Never
  add a reverse dependency from the core to an expert library.
- Hand-written experts, such as exact symbolic modules, are welcome as
  replaceable modules installed like any other expert. Nothing in the core may
  depend on a particular expert being present.
- When existing code violates this, fix it in the same change that touches it,
  or report it; do not build on it.

## Native computation

Everything is native Elisa, and the runtime must be usable directly from
Elisa without CPython. Elisa owns agent algorithms, persistent state and all
control flow, including expert dispatch. It also owns what runs once or
seldom: configuration, package discovery and installation, command line tools,
inspection, visualization and reading old files. That something runs rarely is
no reason to write it in Python. Reuse public native Elisa Learn interfaces for
shared learning algorithms. Keep experts independently installable. Lean
specifies semantics and proves invariants. Document which guarantees extend to
the implementation and which depend on assumptions or differential tests.

Python only calls this through the public API and its bindings. A binding may
check and convert arguments, call, build the result, hold a handle and pass on
a function that the caller wrote. It holds no algorithm, no loop over the work
and no state of its own. Without the native code it says what to build and
computes nothing itself. Python under `src` that does more is unfinished work:
replace it, and do not add to it. Tests and experiments may be Python programs
that use the API. Reference implementations in Python belong to the tests.

Elisa comes first. Design every interface for Elisa callers, with Elisa's types,
enums, error unions, views, generics and effects. The C interface wraps it, and
the Python API is a convenience on top for people who do not use Elisa. What C
or Python needs never changes the shape of the Elisa code. Code that handles
Python objects stays in the binding layer; an algorithm asks its caller through
static effect handlers. Do not copy a habit of Python, such as its random draws,
its rounding or the equality of `1` and `True`, unless it is right for Elisa
too. Comparing with an earlier Python version tests a port and does not define
the result.

Python must consume at most 1% of agent CPU time **in each** representative
sustained workload. Check reasoning, inference, routing, expert execution,
planning and search, working and long-term memory, training, representation
learning, replay and consolidation, acquisition and certification, evaluation
and simulation. Profile fixed controls before and after changes. Include
recurring packing, validation, serialization, dispatch, callbacks, conversion
and result construction. Account for CPU across threads and report GPU work,
synchronization, I/O waits and external processes separately.

Provide reproducible regression checks. Report throughput, latency, memory,
allocations and language crossings alongside CPU shares. Verify which backend
actually ran. Missing native capabilities must be visible and cannot pass a
native gate, and Python is no fallback. Native libraries may supply
primitives. Do not transfer algorithms to Python library calls, pad native
work or exclude expensive paths to meet the budget.

Exempt from this budget, though not from being native, are interactive single
steps dominated by crossing overhead, debugging, inspection, visualization,
configuration and installation. Provide an efficient native form for every
recurring operation and use it in sustained workloads.

## Elisa code

These rules apply to all Elisa source in this repository.

### Expressions and loops

- Use the expression-based style that the compiler can enforce, such as loop
  expressions and block expressions. Choose the first of these that fits:
  1. the built-in query language;
  2. a comprehension: an array, dict or other collection comprehension, or a
     fold comprehension when the result is a single value;
  3. an expression-based `for` or `while` loop that returns a value;
  4. a loop that returns void, only with a good practical reason.
- An expression-based loop declares its accumulators in its header and yields
  them as a single value or a tuple. Do not declare mutable locals before the
  loop and return them after it. They are mutable without the keyword. A fixed
  array starts as `[]`, zero-filled:

  ```elisa
  for place, value in source.enumerate() |totals: f32[COUNT] = [], total: f32 = 0.0| -> totals:
      total <- total + value
      totals[place] <- total
  ```

- Fill the elements of an array or view with one store into a slice, not with a
  loop that stores at an index, wherever the store is the better form: for
  copies, conversions, clearing, arithmetic on each element and updates in place:

  ```elisa
  output[0:places.len] <- places                            # copies
  output[0:places.len] <- [place * 2 for place in places]   # computes each element
  output[:] <- [0 for _ in output]                          # clears
  sums[:] += [value * weight for value in values]           # adds to each element
  ```

  The store needs no memory of its own. Both lengths must agree, which is
  checked once. Keep the loop where it does more or reads better: it carries a
  value from one element to the next, as above, fills several arrays in one
  pass, leaves elements out or stops early. A new array of its own is a
  comprehension, and a plain copy of one is `clone()`. Until the installed
  compiler accepts stores into slices, write the loop.

- In `for` loops, iterate over a view, sview or container directly
  (`for item in collection:`) rather than by index. Use a range-based loop only
  when the object has no iterator. Every collection that has a length should
  support iteration; if one lacks it where most languages provide it, implement
  it in the compiler.
- Use slices, ranges and iterators. Index directly only when they are
  unsuitable.
- Use block assignments to encapsulate data at all times, unless it is
  absolutely unreasonable. Never create a function to avoid creating a block
  assignment.
- Compile with `-Wnever-leak=strict` and block assignments. When a block
  evaluates to void, use a wildcard assignment instead of wrapping the code in
  a region block. Use region blocks only where ownership requires them:

  ```elisa
  _ =
      foo = 25
      print(foo)
  ```

- When every branch updates the same binding, write one assignment with an
  `if` expression on the right. Each branch yields its value or threads
  the binding through its final call. Apply this to `elif` branches too.
- Chain checks that stop at the first nonzero status using uniform call
  syntax, as in `first().and_then(second).and_then(third)`. Pass each
  subsequent check by name so it runs only after the preceding checks pass.
- Use an implicit return for the last expression in a function.

### Data and types

- Use refinement types and Dafny-style contracts on all code unless they
  obviously serve no purpose there. Prefer reusable refinement types;
  use anonymous ones only for a single use.
- Use Elisa's typestate feature wherever it can help correctness.
- Use enums, const modules and algebraic data types with payloads to make code
  safer, better organized and easier to reason about, as long as they are
  zero-overhead and do not reduce performance.
- Consider carefully whether variables or fields should be individual values,
  tuples or structs.
- Keep every struct below 20 fields, and ideally at 10 or fewer. Split larger
  ones and prefer composition. Where performance or data layout benefits from a
  larger struct, consider sensible use of tuples or struct composition.
- Use views rather than pointers unless there is a valid reason for pointers.
- Prefer zero-overhead threading of mutable data over mutable references:

  ```elisa
  def foo(an_array: mutable darray[u8]) -> darray[u8]: ...
  
  foobar: mutable darray[u8] = ...
  foobar <- foo(foobar)
  ```

### Structure and readability

- Use modules and submodules with good public/private hygiene. Do not let code
  live outside modules without a good reason.
- Keep functions reasonably sized and no larger than necessary.
- Avoid abbreviations; use explicit names, such as `matrix_expression` instead
  of `mat_expr`.
- Make code as readable as possible. It should be easy to understand for people
  who know neither the codebase nor what the code does.
- Use `#` for single-line comments and `"""` for multi-line comments.
- Follow the DRY principle. When type predicates (including Dafny-style
  contracts), code snippets or operations repeat, consider refactoring them
  into reusable building blocks.

### Errors and permissions

- Use Elisa error unions for error handling. Too much error handling is better
  than too little, unless it causes overhead and bloat.
- Consider custom permissions to track an operation at compiler level, for more
  explicitness and safety. Permissions can be cast to more specific or more
  general ones, which is occasionally useful.
- Always use Algebraic Effects with static effect handlers instead of the equivalent ad-hoc implementations.

### Compiler and standard library

- Never work around a compiler bug. Always fix the Elisa compiler first.
- Instead of an ad-hoc method or workaround, implement a new language feature
  in the Elisa compiler.
- When a language feature is half-baked, incomplete or would benefit from more
  expressiveness, work on the compiler to fix it.
- When the Elisa standard library lacks a feature, extend it.
- The compiler has built-in Protocols (traits) for basic needs. When one is
  missing, consider adding a new built-in Protocol, or a user-defined one in
  the application code.

## Repository Hygiene and Professionalism

Treat this repository as a professional, production-quality open-source project. Maintain the standards of mature projects such as the Linux kernel, SDL, and other carefully maintained systems software.

**The repository is a deliverable, not an agent workspace, scratchpad, or diary.**

### 1. Zero Repository Clutter

- Never commit temporary files, scratch scripts, debug output, experimental implementations, logs, transcripts, or intermediate artifacts.
- Never create agent diaries, progress journals, session summaries, memory files, or similar records inside the repository.
- Do not create files such as `NOTES.md`, `PROGRESS.md`, `TODO.md`, `SESSION.md`, `DEBUG.md`, or `IMPLEMENTATION_LOG.md` merely to document your own work.
- Do not create speculative documentation, redundant READMEs, or explanations of changes that belong in commit messages.
- Keep the repository root minimal. Every top-level file and directory must have a clear, lasting purpose.
- Do not leave commented-out experiments, dead code, obsolete implementations, or temporary debugging statements.

### 2. Temporary Work Stays Outside the Repository

- Perform experiments, exploratory scripts, and temporary processing in system temporary directories whenever possible.
- If temporary files must be created inside the repository, ensure they are ignored by Git and remove them when finished.
- Do not add one-off development scripts to the repository. Only retain scripts that provide clear, reusable functionality.
- Never commit generated binaries, caches, build products, benchmark outputs, coverage reports, or temporary test results unless explicitly required as versioned project assets.
- Do not modify `.gitignore` merely to conceal clutter that should have been kept outside the repository.

### 3. Every File Must Justify Its Existence

Before creating a file, ask:

1. Is this file necessary for the actual project?
2. Does it serve a permanent, well-defined purpose?
3. Is there an existing file or mechanism that should be extended instead?
4. Would an experienced maintainer consider this file appropriate for a public release?

If a file does not clearly pass these checks, do not add it.

Prefer improving existing files over introducing unnecessary new files, directories, wrappers, abstractions, or organizational layers.

### 4. Documentation Discipline

- Documentation should describe the software, its architecture, public interfaces, development procedures, and supported behavior.
- Do not document your personal reasoning process, task history, or sequence of experiments.
- Update existing documentation when behavior changes instead of creating competing documents.
- Avoid redundant documentation and information that can be trivially derived from the source code.
- Keep documentation concise, accurate, technically useful, and maintainable.
- Create new documentation files only when they serve a clear, lasting need.

The user-authorized research diary is an exception to the general prohibition on agent diaries. Record scientific predictions, experiments, and measurements in `diary/diary-DD_MM_YY.md`, using the Europe/Oslo calendar date (for example, `diary/diary-01_11_26.md`). Append to that day's file; start a new file on a new date. Keep these entries focused on research evidence, not agent progress logs or session summaries. Preserve existing historical entries when reorganizing diary files.

Write diary entries as the research happens, and keep the current day's diary changes unstaged. Once the Europe/Oslo calendar date rolls over, commit the completed day's entries together in a single diary commit. If no session is active at rollover, do this when work next resumes. Commit verified code and other project changes on their usual schedule, staging them separately from the open diary.

Maintain mathematical theory in topic chapters under `theory/<theme>/`, with `THEORY.md` as the navigation index; the Lean proofs under `lean/NCA/<Theme>/` follow the same grouping. Keep existing section and theorem numbers stable. Extend the relevant chapter instead of restoring a monolithic theory document or using dated theory files. Add new chapters to the index and update the architecture mappings when appropriate. Keep theory focused on mathematics and model assumptions; code/proof mappings belong in `ARCHITECTURE.md`, and experiments belong in the dated research diary.

### 5. Clean, Focused Changes

- Make the smallest coherent change that correctly solves the task.
- Avoid unrelated refactoring, formatting churn, renaming, and file reorganizations.
- Do not introduce unnecessary dependencies or abstractions.
- Remove debugging code and temporary instrumentation before finishing.
- Preserve established project conventions and directory structure.
- Prefer files with fewer than 600 lines. When a file grows, consider splitting it into cohesive modules or chapters that improve clarity and maintainability; avoid arbitrary fragmentation.
- Prefer folders with 35 or fewer files. When a folder grows beyond that, group its files into cohesive subfolders so the tree stays organized and scalable; avoid arbitrary fragmentation.
- Add permanent regression tests when appropriate, but never commit disposable test harnesses or exploratory experiments.
- Do not leave multiple competing implementations when only one is needed.

### Default development loop

Use targeted tests and fixed, relevant development controls for edits, with a
10–20-second budget rather than a full evaluation after each adjustment. The
external procedural package provides `python -m benchmarks.iterate` (20-second
cap), a smaller `--suite focused`, baseline comparison and an interactive
controller. Run it from that package checkout; the core has no dependency on it.
Keep controls fixed before implementation changes. Small control suites guide
development only: full core checks and preregistered D-200/two-seed comparisons
validate completed changes and capability claims. Do not weaken held-out guards
or substitute small-suite service for full development evidence.

### Evaluation compute budget

- Bound each evaluation invocation to at most five minutes of wall time, including
  setup. Preserve completed results on timeout and mark incomplete coverage and
  label accounting explicitly; a timeout is not a task failure.
- Reuse unchanged certified routes and deterministic evaluation results instead
  of repeating searches. Invalidate failed-search caches when proposal inputs,
  the installed library or search settings change.
- Profile before optimizing. Move measured computational hotspots into Elisa
  while preserving the public interfaces, reference behavior and package boundary.

### 6. Git and Commit Discipline

- Never commit files simply because they exist in the working directory.
- Review the changed-file list before committing.
- Stage files explicitly rather than blindly using `git add -A` or `git add .`.
- Verify that staged changes contain no accidental artifacts or unrelated modifications.
- Keep commits focused, meaningful, and easy to review.
- Never commit automatically unless the task or established workflow authorizes it.
- Do not discard, overwrite, or clean up pre-existing user changes or untracked files without authorization.

### 7. Mandatory Final Hygiene Check

Before completing a task:

1. Run `git status --short` and inspect every changed and untracked file.
2. Run `git diff --check` to detect whitespace errors.
3. Remove temporary artifacts created during the task.
4. Confirm that no debugging statements, experimental code, or disposable scripts remain.
5. Verify that new files are genuinely necessary and located appropriately.
6. Confirm that existing documentation was updated where necessary.
7. Ensure that only intended, task-related changes remain.

Do not delete pre-existing files or user work while performing cleanup. If suspicious files were already present, report them rather than removing them.

### 8. Default Policy

When uncertain whether something belongs in the repository, **leave it out**.

Use the conversation or final task summary to communicate progress, findings, experiments, and implementation decisions. Do not persist this information as repository files unless explicitly requested.

The final repository state should look as though it was carefully maintained by experienced human developers, not accumulated through a series of autonomous agent sessions.

**A task is not complete merely because the code works. It is complete when the code works, the changes are focused, and the repository remains clean, coherent, and publication-ready.**
