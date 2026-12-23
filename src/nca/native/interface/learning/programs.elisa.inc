"""
The C interface of learning programs from examples: compositions of expert libraries,
searched on some examples and certified on fresh ones (THEORY §20.22, §45.6).

`programs_open` keeps a copy of a space of programs. Paths are zero-ended, one after another,
each ending at its `path_ends`. Types are prefix terms over constructors, constructor c with
`arities[c]` arguments, one after another in `universe`. An expert without slots has a pattern:
its library, its cost, how many type variables and inputs it has, and then each input's and
the output's type as a length and a term, in which `-1 - k` is variable k. `scope` names the
types of a program's inputs and `target` that of its value, by their place in the universe.

`programs_learn` takes examples, each its inputs and then its label, a value ending at each
of `ends`. It searches programs up to size `largest` that answer the first `train` examples
as labelled, and tests the first it finds on those after them, of which a verdict needs up to
`cases`. `decision` numbers the decisions that share `confidence`, from 0. `counts` receives 1
where the program is certified to err no more often than `tolerance`, 0 where the test refuted
it, -1 where there were too few examples, -2 where so few cases can certify nothing and no
example was read, or -3 where no program was found in `work`; then the route's length, the
work done, the examples read, the errors and the most allowed. `level` receives the chance of
certifying a worse program in this decision. A route longer than the memory lent for it is
answered with a status, and `counts[1]` says how much it needs; ask again with the same
decision and examples.

`programs_answer` runs a route on one tuple of inputs. `size` receives the length of the
value, or -1 where an expert had no answer. Both count as calls that ask a library.
"""
include "../../learning/programs.elisa.inc"

struct ElisaAgentProgramRule layout(c):
    confidence: f64
    tolerance: f64
    decision: i64
    train: i64
    cases: i64
    # The most cases of one batch of the test, or 0 for no cap.
    batch_limit: i64
    largest: i64
    work: i64
    # The most bytes of one value.
    value_bytes: i64

module ProgramInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Small: i32 = 87
        # The decisions whose share of the confidence is settled exactly.
        const Decisions: i64 = 67108864

        def status(reason: EpisodeError) -> i32:
            match reason:
                EpisodeError.InvalidContract: Shape
                EpisodeError.InvalidObservation: Shape
                EpisodeError.Unavailable: 84
                EpisodeError.ReleaseFailed: 84
                EpisodeError.ResourceLimit: 23
                _: 85

        def at(handle: uintptr) -> mutable ProgramSpace& can[Unsafe.PointerCast]:
            requires handle != 0
            handle.cast[mutable ProgramSpace&] can Unsafe.PointerCast

        def settled(space: ProgramSpace, handle: mutable view[uintptr]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            handle[0] <-
                address = calloc(1, size_of(ProgramSpace))
                assert address != 0
                _ =
                    place: mutable ProgramSpace& = at(address)
                    place[0] <- move space
                address
            Success

        def dropped(space: ProgramSpace) -> void can[Memory.Release]:
            destroy space

        def reported(found: CertifiedProgram&, route: mutable view[i64], counts: mutable view[i64], level: mutable view[f64]) -> i32 can[Abort.Panic]:
            _ = |counts|
                row: i64[6] = [found.status, found.route.count.i64(), found.work, found.drawn, found.errors, found.cutoff]
                for index in 0..<6 |counts|:
                    counts[index] <- row[index]
            level[0] <- found.level
            return Small if found.route.count > route.len
            for index, entry in found.route.enumerate() |route|:
                route[index] <- entry
            Success

        def answered(value: darray[u8]?, output: mutable view[u8], size: mutable view[i64]) -> i32 can[Abort.Panic]:
            size[0] <- -1
            bytes: darray[u8] = get value else return Success
            size[0] <- bytes.count.i64()
            for index, byte in bytes.enumerate() |output|:
                output[index] <- byte
            Success

    public:
        def open(paths: view[u8], path_ends: view[i64], patterns: view[i64], pattern_ends: view[i64], arities: view[i64], universe: view[i64], universe_ends: view[i64], scope: view[i64], target: i64, handle: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle.len != 1
            LibraryTurns::begun() can Global{Read,Write}
            answer: i32 = catch ProgramSpaces::opened(paths, path_ends, Native::EnumerationTables{columns: patterns, ends: pattern_ends, arities: arities, universe: universe, universe_ends: universe_ends}, scope, target):
                space: settled(move space, handle)
                error reason: status(reason)
            LibraryTurns::ended() can Global{Read,Write}
            answer

        def close(handle: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            return if handle == 0
            region place_scope:
                place: mutable ProgramSpace& = at(handle)
                dropped(move place[0])
            free(handle.cast[heap void&] can Unsafe.PointerCast)

        def learn(handle: uintptr, rule: ElisaAgentProgramRule&, values: view[u8], ends: view[i64], route: mutable view[i64], counts: mutable view[i64], level: mutable view[f64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return Shape if handle == 0 or counts.len != 6 or level.len != 1 or rule.decision < 0 or rule.decision >= Decisions
            LibraryTurns::begun() can Global{Read,Write}
            answer: i32 = |route, counts, level|
                plan = DecisionPlan{confidence: rule.confidence, decisions: (rule.decision + 1) * (rule.decision + 2), stages: 1, cases: rule.cases, tolerance: rule.tolerance}
                catch Native::certified_program(at(handle), ProgramExamples{values: values, ends: ends}, ProgramBudget{largest: rule.largest, work: rule.work, value_room: rule.value_bytes}, plan, Drawing{train: rule.train, batch_limit: rule.batch_limit, first: 0}) can Global{Read,Write}:
                    found: reported(&found, route, counts, level)
                    error reason: status(reason)
            LibraryTurns::ended() can Global{Read,Write}
            answer

        def answer(handle: uintptr, route: view[i64], values: view[u8], ends: view[i64], output: mutable view[u8], size: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return Shape if handle == 0 or size.len != 1
            LibraryTurns::begun() can Global{Read,Write}
            answer: i32 = catch Native::program_answer(at(handle), route, ProgramExamples{values: values, ends: ends}, output.len.i64()) can Global{Read,Write}:
                value: answered(value, output, size)
                error reason: status(reason)
            LibraryTurns::ended() can Global{Read,Write}
            answer

export type ElisaAgentProgramRule
export fn elisa_agent_programs_open(paths: view[u8], path_ends: view[i64], patterns: view[i64], pattern_ends: view[i64], arities: view[i64], universe: view[i64], universe_ends: view[i64], scope: view[i64], target: i64, programs: mutable view[uintptr]) -> i32 = ProgramInterface::open
export fn elisa_agent_programs_close(programs: uintptr) -> void = ProgramInterface::close
export fn elisa_agent_programs_learn(programs: uintptr, rule: ElisaAgentProgramRule&, values: view[u8], ends: view[i64], route: mutable view[i64], counts: mutable view[i64], level: mutable view[f64]) -> i32 = ProgramInterface::learn
export fn elisa_agent_programs_answer(programs: uintptr, route: view[i64], values: view[u8], ends: view[i64], output: mutable view[u8], size: mutable view[i64]) -> i32 = ProgramInterface::answer
