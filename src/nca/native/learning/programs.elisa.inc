"""
Learning a program from examples in one call: a search over compositions of experts on the
first examples, then a test of what it found on fresh ones (THEORY §20.22, §45.6).

The order is the one the guarantee needs. The test is planned before any example is read, so
a plan that can certify nothing spends none. The search sees only the training examples, and
the test reads only those after them. If the fresh examples are independent draws from use,
the chance that decision k ever admits a program that errs more often than `tolerance` is at
most its share of `confidence`.
"""
include "../experts.elisa.inc"
include "./bounds.elisa.inc"
include "../graphs/slots.elisa.inc"
include "../retention/replay.elisa.inc"
include "../retention/recording.elisa.inc"
include "../retention/fitting.elisa.inc"
include "../retention/testing.elisa.inc"
include "../retention/acquiring.elisa.inc"
include "./version_space.elisa.inc"
include "./witness_search.elisa.inc"
include "./slot_witness.elisa.inc"
include "./queried_witness.elisa.inc"
include "./witness_rounds.elisa.inc"
include "./enumeration.elisa.inc"

# The experts, typed patterns and contract that programs are composed for, as
# `enumerate_routes` reads them, in memory of their own.
struct ProgramSpace:
    memory: owned region
    paths: darray[u8] @memory
    path_ends: darray[i64] @memory
    columns: darray[i64] @memory
    column_ends: darray[i64] @memory
    arities: darray[i64] @memory
    universe: darray[i64] @memory
    universe_ends: darray[i64] @memory
    scope: darray[i64] @memory
    target: i64

# What a search may spend, and the most bytes of one value.
struct ProgramBudget:
    largest: i64
    work: i64
    value_room: i64

# Examples one after another, each its inputs and then its label.
struct ProgramExamples:
    values: view[u8]
    ends: view[i64]

struct CertifiedProgram:
    # A test's verdict (Testing), or why there was none (Acquisition).
    status: i64
    # The program found, admitted or not, and the work its search took.
    route: darray[i64]
    work: i64
    # The examples charged, the test's errors, the most it allows and its level.
    drawn: i64
    errors: i64
    cutoff: i64
    level: f64

extend Native:
    private:
        # One call of a program in preorder: scope input p as `-1 - p`, or an expert with its number of inputs.
        struct ProgramCall:
            expert: i64
            inputs: usize

        # The calls of a route, refused unless it is one whole program over the scope.
        def program_calls(space: EnumerationSpace&, route: view[i64]) -> darray[ProgramCall] error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            calls, position, pending =
                while pending > 0 and position < route.len |calls: mutable darray[ProgramCall] = [], position: mutable usize = 0, pending: mutable usize = 1| -> (calls, position, pending):
                    entry = route[position]
                    if entry < 0:
                        raise EpisodeError.InvalidContract if (-1 - entry).usize() >= space.scope.count
                        calls.push(ProgramCall{expert: entry, inputs: 0})
                        position, pending <- (position + 1, pending - 1)
                    else:
                        raise EpisodeError.InvalidContract if entry.usize() >= space.patterns.count
                        bindings, inputs = (space.patterns[entry.usize()].variables.usize(), space.patterns[entry.usize()].inputs.count)
                        calls.push(ProgramCall{expert: space.patterns[entry.usize()].expert, inputs: inputs})
                        position, pending <- (position + 1 + bindings, pending - 1 + inputs)
            raise EpisodeError.InvalidContract if pending != 0 or position != route.len
            calls

        # A program's value on its inputs, or null where an expert has no answer. The last call runs first, so an
        # expert finds its inputs' values on top, its first input's uppermost.
        def program_value(space: EnumerationSpace&, calls: darray[ProgramCall]&, inputs: darray[darray[u8]]&) -> darray[u8]? can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            for back in 0..<calls.count |values: mutable darray[darray[u8]] = []| -> (values[0] if values.count == 1 else null):
                call = calls[calls.count - 1 - back]
                if call.expert < 0:
                    values.push(inputs[(-1 - call.expert).usize()])
                else:
                    arguments: darray[darray[u8]] = [values[values.count - 1 - index] for index in 0..<call.inputs]
                    value: darray[u8] = get stepped(space.experts[call.expert.usize()], arguments, space.value_room.usize()) else return null
                    values.resize(values.count - call.inputs)
                    values.push(value)

        def program_inputs(examples: ProgramExamples&, first: usize, scope: usize) -> darray[darray[u8]] can[Memory.Allocate, Abort.Panic]:
            [value_at(examples.values, examples.ends, first + input) for input in 0..<scope]

        def program_right(space: EnumerationSpace&, calls: darray[ProgramCall]&, examples: ProgramExamples&, example: usize) -> bool can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            first = example * (space.scope.count + 1)
            value: darray[u8] = get program_value(space, calls, program_inputs(examples, first, space.scope.count)) else return false
            same_bytes(value, value_at(examples.values, examples.ends, first + space.scope.count))

        # `test_cases` for a program: doubling batches of fresh examples until all are right enough, one
        # too many is wrong or they run out.
        def program_test(space: EnumerationSpace&, calls: darray[ProgramCall]&, examples: ProgramExamples&, test: LibraryTest) -> (verdict: i64, drawn: i64, errors: i64) can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            available = (examples.ends.len / (space.scope.count + 1)).i64() - test.first
            while drawn < test.cases |previous: mutable i64 = 0, drawn: mutable i64 = 0, errors: mutable i64 = 0| -> (Testing::Admitted, drawn, errors):
                previous <- batch_size(test, previous, drawn)
                return (Testing::Inconclusive, available, errors) if previous > available - drawn
                for index in drawn..<drawn + previous |errors|:
                    errors <- errors + (0 if program_right(space, calls, examples, (test.first + index).usize()) else 1)
                    break if errors > test.max_errors
                drawn <- drawn + previous
                return (Testing::Rejected, drawn, errors) if errors > test.max_errors

        def tables_of(space: ProgramSpace&) -> EnumerationTables:
            EnumerationTables{columns: space.columns[:], ends: space.column_ends[:], arities: space.arities[:], universe: space.universe[:], universe_ends: space.universe_ends[:]}

        def loaded_space(space: ProgramSpace&, value_room: i64) -> EnumerationSpace error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            try enumeration_space(space.paths[:], space.path_ends[:], tables_of(space), space.scope[:], space.target, value_room) can Global{Read,Write}

        def certified_loaded(space: EnumerationSpace&, examples: ProgramExamples&, budget: ProgramBudget, rule: AcquisitionRule, drawing: Drawing) -> CertifiedProgram error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            searched: EnumerationState = enumerated_target(space, examples.values, examples.ends, drawing.first.usize(), (drawing.first + drawing.train).usize(), budget.largest, budget.work)
            if searched.found.count == 0:
                CertifiedProgram{status: Acquisition::Declined, route: [], work: searched.work, drawn: drawing.train, errors: 0, cutoff: rule.cutoff, level: rule.level}
            else:
                tested = program_test(space, try program_calls(space, searched.found[:]), examples, LibraryTest{cases: rule.cases, max_errors: rule.cutoff, batch_limit: drawing.batch_limit, first: drawing.first + drawing.train})
                CertifiedProgram{status: tested.verdict, route: searched.found, work: searched.work, drawn: drawing.train + tested.drawn, errors: tested.errors, cutoff: rule.cutoff, level: rule.level}

        def without_program(status: i64, drawn: i64, rule: AcquisitionRule) -> CertifiedProgram:
            CertifiedProgram{status: status, route: [], work: 0, drawn: drawn, errors: 0, cutoff: rule.cutoff, level: rule.level}

        def certified_drawn(space: ProgramSpace&, examples: ProgramExamples&, budget: ProgramBudget, rule: AcquisitionRule, drawing: Drawing) -> CertifiedProgram error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            available: i64 = (examples.ends.len / (space.scope.count + 1)).i64() - drawing.first
            raise EpisodeError.InvalidContract if available < 0
            if rule.cutoff < 0:
                without_program(Acquisition::Unplanned, 0, rule)
            elif available < drawing.train:
                without_program(Testing::Inconclusive, available, rule)
            else:
                loaded: EnumerationSpace = try loaded_space(space, budget.value_room) can Global{Read,Write}
                try certified_loaded(loaded, examples, budget, rule, drawing) can Global{Read,Write}

    public:
        # The program the training examples lead to and the verdict of its test.
        def certified_program(space: ProgramSpace&, examples: ProgramExamples, budget: ProgramBudget, plan: DecisionPlan, drawing: Drawing) -> CertifiedProgram error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise EpisodeError.InvalidContract if budget.largest < 1 or budget.work < 1 or budget.value_room < 1 or examples.ends.len % (space.scope.count + 1) != 0
            try check_packed(examples.values, examples.ends)
            result: CertifiedProgram =
                rule: AcquisitionRule = try acquisition_rule(plan, drawing)
                try certified_drawn(space, examples, budget, rule, drawing) can Global{Read,Write}
            raise EpisodeError.ReleaseFailed if not (settled() can Global{Read,Write})
            result

        # A program's value on one tuple of inputs, or null where an expert has no answer.
        def program_answer(space: ProgramSpace&, route: view[i64], inputs: ProgramExamples, value_room: i64) -> darray[u8]? error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise EpisodeError.InvalidContract if value_room < 1 or inputs.ends.len != space.scope.count
            try check_packed(inputs.values, inputs.ends)
            value: darray[u8]? =
                loaded: EnumerationSpace = try loaded_space(space, value_room) can Global{Read,Write}
                program_value(loaded, try program_calls(loaded, route), program_inputs(inputs, 0, space.scope.count))
            raise EpisodeError.ReleaseFailed if not (settled() can Global{Read,Write})
            value

module ProgramSpaces:
    public:
        # Keep a copy of what the tables say, once every term, pattern and index in them is sound.
        def opened(paths: view[u8], path_ends: view[i64], tables: Native::EnumerationTables, scope: view[i64], target: i64) -> ProgramSpace error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            raise EpisodeError.InvalidContract if:
                path_ends.len == 0 or tables.universe_ends.len == 0 or not universal(target, tables) or any kind in scope where not universal(kind, tables)
                not rising(path_ends, paths.len) or not rising(tables.ends, tables.columns.len) or not rising(tables.universe_ends, tables.universe.len)
                any arity in tables.arities where arity < 0
                any kind in 0..<tables.universe_ends.len where not term(piece(tables.universe, tables.universe_ends, kind), tables.arities, 0)
                any index in 0..<tables.ends.len where not pattern(piece(tables.columns, tables.ends, index), tables.arities, path_ends.len)
            region memory(4096)
            ProgramSpace{memory: move memory, paths: paths.clone(), path_ends: path_ends.clone(), columns: tables.columns.clone(), column_ends: tables.ends.clone(), arities: tables.arities.clone(), universe: tables.universe.clone(), universe_ends: tables.universe_ends.clone(), scope: scope.clone(), target: target}

    private:
        def universal(kind: i64, tables: Native::EnumerationTables&) -> bool:
            kind >= 0 and kind.usize() < tables.universe_ends.len

        # Whether the ends rise from above 0 and the last is `total`.
        def rising(ends: view[i64], total: usize) -> bool can[Abort.Panic]:
            return total == 0 if ends.len == 0
            ends[ends.len - 1] >= 0 and ends[ends.len - 1].usize() == total and all index in 0..<ends.len where ends[index] > (ends[index - 1] if index > 0 else 0)

        def piece(values: view[i64], ends: view[i64], index: usize) -> view[i64] can[Abort.Panic]:
            values[(ends[index - 1] if index > 0 else 0).usize():ends[index].usize()]

        # Whether the tokens are exactly one prefix term over the constructors and `variables` variables.
        def term(tokens: view[i64], arities: view[i64], variables: i64) -> bool can[Abort.Panic]:
            for token in tokens |pending: mutable i64 = 1| -> pending == 0:
                return false if pending == 0 or token < -variables or token >= arities.len.i64()
                pending <- pending - 1 + (arities[token.usize()] if token >= 0 else 0)

        # Whether the columns are one pattern of a known expert: its head, then its inputs and output.
        def pattern(columns: view[i64], arities: view[i64], experts: usize) -> bool can[Abort.Panic]:
            return false if columns.len < 4 or columns[0] < 0 or columns[0].usize() >= experts or columns[1] < 1 or columns[2] < 0 or columns[3] < 0 or columns[3].usize() >= columns.len
            for _ in 0..<columns[3] + 1 |position: mutable usize = 4| -> position == columns.len:
                return false if position >= columns.len or columns[position] < 1 or columns[position].usize() > columns.len - position - 1
                return false if not term(columns[position + 1:position + 1 + columns[position].usize()], arities, columns[2])
                position <- position + 1 + columns[position].usize()
