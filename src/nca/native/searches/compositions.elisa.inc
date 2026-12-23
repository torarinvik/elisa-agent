"""
Searches for routes over native experts by the contracts they declare (THEORY §20.22): the bottom-up enumeration
(`learning/enumeration.elisa.inc`) and the search by witnesses (`learning/witness_search.elisa.inc`,
`learning/witness_rounds.elisa.inc`).

These read experts as numbers. A space holds the numbers once for many searches: a type's words, its root in the space's
own numbering and then the words of its arguments; each expert's pattern; and the ground rules of the search by
witnesses, which are what an expert does at each choice of its variables that a goal of the search can use. A goal's type
is known by its place in the universe, or after those for a type that only an expert's inputs or slots name.
"""
include "./contracts.elisa.inc"

error CompositionError:
    # A contract, the request or the universe cannot be read, or their counts do not match.
    Malformed
    # The request names a type outside the universe.
    Unlisted
    # A rule without inputs stands for a type outside the universe.
    Unbound
    # There are more ground rules than a search may have.
    Crowded

struct CompositionSpace:
    memory: owned region
    paths: darray[u8] @memory
    path_ends: darray[i64] @memory
    # How many variables, inputs and slots each expert has.
    shapes: darray[i64] @memory
    # A row for each expert without slots: its number, cost, variables and inputs, and then each input's and the output's
    # type as a count of words and these.
    patterns: NumberRows @memory
    # A row for each ground rule: its expert, goal and phase, its count of variables and the types they stand for, its
    # count of inputs and these, and its count of slots, each its count of inputs, these and its output.
    rules: NumberRows @memory
    arities: darray[i64] @memory
    # The words of each type of the universe.
    universe: NumberRows @memory
    # The request's inputs and output by their places in the universe.
    given: darray[i64] @memory
    target: i64

# Examples one after another, each its inputs and then its answer, and how many of them each search has got to its end.
struct CompositionExamples:
    values: view[u8]
    ends: view[i64]
    target_ends: view[i64]

struct CompositionFallback:
    # The largest size of an enumerated route, or 0 for no fallback, and the most work one may take.
    size: i64
    work: i64

# What a search by witnesses may use: the most bytes of a value, whether every rule is also tried with hints, and who
# answers the questions that witnesses ask about the search's own goal, at most `questions` of them.
struct CompositionAids:
    value_room: i64
    hinted: bool
    fallback: CompositionFallback
    oracle: view[u8]
    questions: i64

# How deep a search by rounds goes and what it may spend.
struct CompositionLimits:
    depth: i64
    expansions: i64
    work: i64

module Compositions:
    private:
        const Constant: i64 = 0
        const Applied: i64 = 1
        const Decomposed: i64 = 2
        # The most words that the ground rules of a space may take.
        const RuleWords: usize = 268435456

        struct Grounding:
            read: mutable ContractTable
            # Which experts have a witness.
            witnessed: view[u8]
            # The number of each type that a rule names, and the types after the universe's.
            numbers: mutable NumberMap
            extra: mutable darray[i64]
            rules: mutable NumberRows
            # The types that an expert's variables stand for in the last rule.
            chosen: mutable darray[i64]

        # The number of a type, a new one where no rule named it yet.
        def number(ground: mutable Grounding&, term: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            if NumberMaps::holds(&ground.numbers, term):
                NumberMaps::found(&ground.numbers, term, -1)
            else:
                fresh: i64 = (ground.read.universe.count + ground.extra.count).i64()
                ground.extra.push(term)
                NumberMaps::put(&ground.numbers, term, fresh)
                fresh

        # The number of an input's or a slot's type where the expert's variables stand for those chosen.
        def number_at(ground: mutable Grounding&, term: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            number(ground, TypeTerms::substituted(&ground.read.types, term, ground.chosen[:]))

        def add_word(ground: mutable Grounding&, word: i64) -> void can[Memory.Allocate]:
            ground.rules.values.push(word)

        # Adds the rule of an expert at the types chosen for its variables.
        def add_rule(ground: mutable Grounding&, expert: usize, goal: i64, phase: i64) -> void error[CompositionError] can[Memory.Allocate, Abort.Panic]:
            raise CompositionError.Crowded if ground.rules.values.count > RuleWords
            ground.rules.values.extend([expert.i64(), goal, phase, ground.chosen.count.i64()])
            for place in 0..<ground.chosen.count |ground|:
                add_word(ground, number(ground, ground.chosen[place]))
            add_word(ground, ground.read.contracts[expert].inputs.count.i64())
            for place in 0..<ground.read.contracts[expert].inputs.count |ground|:
                add_word(ground, number_at(ground, ground.read.contracts[expert].inputs[place]))
            add_word(ground, ground.read.contracts[expert].slots.targets.count.i64())
            for slot in 0..<ground.read.contracts[expert].slots.targets.count |ground|:
                add_slot(ground, expert, slot.i64())
            ground.rules.ends.push(ground.rules.values.count.i64())

        def add_slot(ground: mutable Grounding&, expert: usize, slot: i64) -> void can[Memory.Allocate, Abort.Panic]:
            add_word(ground, Rows::size(&ground.read.contracts[expert].slots.inputs, slot))
            for place in 0..<Rows::size(&ground.read.contracts[expert].slots.inputs, slot) |ground|:
                add_word(ground, number_at(ground, Rows::at(&ground.read.contracts[expert].slots.inputs, slot, place)))
            add_word(ground, number_at(ground, ground.read.contracts[expert].slots.targets[slot]))

        # The rule of an expert without inputs or slots where it makes a type. Its number is left in `blamed` where it takes
        # a type outside the universe for that.
        def add_constant(ground: mutable Grounding&, expert: usize, output: i64, goal: i64, blamed: mutable view[i64]) -> void error[CompositionError] can[Memory.Allocate, Abort.Panic]:
            return if ground.read.contracts[expert].inputs.count > 0 or ground.read.contracts[expert].slots.targets.count > 0
            _ = |ground, blamed|
                values: darray[i64] = get SearchContracts::making(&ground.read.contracts[expert], &ground.read.types, output) else return
                return if any value in values where value < 0
                if any value in values where not SearchContracts::listed(ground.read.universe[:], value):
                    blamed[0] <- expert.i64()
                    raise CompositionError.Unbound
                ground.chosen.resize(0)
                ground.chosen.extend(values[:])
            try add_rule(ground, expert, goal, Constant)

        # The rules of an expert that makes a type, for every choice of the variables that this leaves free.
        def add_choices(ground: mutable Grounding&, expert: usize, output: i64, goal: i64, phase: i64) -> void error[CompositionError] can[Memory.Allocate, Abort.Panic]:
            values: darray[i64] = get SearchContracts::making_within(ground.read.universe[:], &ground.read.contracts[expert], &ground.read.types, output) else return
            limits: darray[i64] = [ground.read.universe.count.i64() for value in values if value < 0]
            digits: mutable darray[i64] = [0 for _ in limits]
            ground.chosen.resize(values.count)
            while more |ground, digits, more: bool = true|:
                SearchContracts::fill(ground.read.universe[:], values[:], digits[:], ground.chosen[:])
                try add_rule(ground, expert, goal, phase)
                more <- SearchContracts::advanced(digits[:], limits[:])

        # Whether a phase of the search tries an expert.
        def tried(ground: Grounding&, expert: usize, phase: i64) -> bool can[Abort.Panic]:
            return ground.witnessed[expert] != 0 if phase == Decomposed
            ground.read.contracts[expert].inputs.count > 0 and ground.read.contracts[expert].slots.targets.count == 0

        # Every rule that the search by witnesses may try, for each goal and phase in the order in which it tries them.
        def add_rules(ground: mutable Grounding&, blamed: mutable view[i64]) -> void error[CompositionError] can[Memory.Allocate, Abort.Panic]:
            for goal in 0..<ground.read.universe.count |ground, blamed|:
                for expert in 0..<ground.read.contracts.count |ground, blamed|:
                    try add_constant(ground, expert, ground.read.universe[goal], goal.i64(), blamed)
                for phase in Applied..<Decomposed + 1 |ground|:
                    for expert in 0..<ground.read.contracts.count |ground|:
                        continue if not tried(ground, expert, phase)
                        try add_choices(ground, expert, ground.read.universe[goal], goal.i64(), phase)
            for place in 0..<ground.extra.count |ground, blamed|:
                for expert in 0..<ground.read.contracts.count |ground, blamed|:
                    try add_constant(ground, expert, ground.extra[place], (ground.read.universe.count + place).i64(), blamed)

        def add_term(types: TypeTable&, term: i64, words: mutable darray[i64]&) -> void can[Memory.Allocate, Abort.Panic]:
            before: usize = words.count
            words.push(0)
            TypeTerms::spell(types, term, words)
            words[before] <- (words.count - before).i64() - 1

        def patterns_of(read: ContractTable&, costs: view[i64]) -> NumberRows can[Memory.Allocate, Abort.Panic]:
            for expert, contract in read.contracts.enumerate() |rows: NumberRows = Rows::empty()| -> rows:
                continue if contract.slots.targets.count > 0
                rows.values.extend([expert.i64(), costs[expert], contract.names.count.i64(), contract.inputs.count.i64()])
                for input in contract.inputs |rows|:
                    add_term(&read.types, input, &rows.values)
                add_term(&read.types, contract.output, &rows.values)
                rows.ends.push(rows.values.count.i64())

        def shapes_of(contracts: view[Declaration]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for contract in contracts |shapes: darray[i64] = []| -> shapes:
                shapes.extend([contract.names.count.i64(), contract.inputs.count.i64(), contract.slots.targets.count.i64()])

        def words_of(types: TypeTable&, terms: view[i64]) -> NumberRows can[Memory.Allocate, Abort.Panic]:
            for term in terms |rows: NumberRows = Rows::empty()| -> rows:
                TypeTerms::spell(types, term, &rows.values)
                rows.ends.push(rows.values.count.i64())

        def grounding(contracts: view[u8], witnessed: view[u8], universe: view[u8]) -> Grounding error[CompositionError] can[Memory.Allocate, Abort.Panic]:
            read: ContractTable =
                catch SearchContracts::read(contracts, universe):
                    read: read
                    error _: raise CompositionError.Malformed
            raise CompositionError.Malformed if read.contracts.count != witnessed.len
            numbers: NumberMap =
                for place, term in read.universe.enumerate() |numbers: NumberMap = NumberMaps::empty()| -> numbers:
                    NumberMaps::put(&numbers, term, place.i64())
            Grounding{read: read, witnessed: witnessed, numbers: numbers, extra: [], rules: Rows::empty(), chosen: []}

        # The places of the request's inputs and of its output in the universe.
        def requested(read: mutable ContractTable&, request: view[u8]) -> (given: darray[i64], target: i64) error[CompositionError] can[Memory.Allocate, Abort.Panic]:
            wanted: Declaration =
                catch SearchContracts::request(&read.types, request):
                    wanted: wanted
                    error _: raise CompositionError.Malformed
            ([try place_of(read.universe[:], input) for input in wanted.inputs], try place_of(read.universe[:], wanted.output))

        def place_of(universe: view[i64], term: i64) -> i64 error[CompositionError] can[Abort.Panic]:
            for place, known in universe.enumerate():
                return place.i64() if known == term
            raise CompositionError.Unlisted

        def patterns_in(space: CompositionSpace&) -> Native::EnumerationTables:
            Native::EnumerationTables{columns: space.patterns.values[:], ends: space.patterns.ends[:], arities: space.arities[:], universe: space.universe.values[:], universe_ends: space.universe.ends[:]}

    public:
        # The space of the experts whose contracts are the lines of `contracts`, in the libraries that `paths` names, each
        # ended by a zero, for a request like `a seq[b] -> c`. An expert has a cost, and a byte that tells whether it has a
        # witness; without any the space has no rules. A failure leaves the expert it is about in `blamed`, or -1.
        def opened(contracts: view[u8], costs: view[i64], witnessed: view[u8], universe: view[u8], request: view[u8], ruled: bool, paths: view[u8], path_ends: view[i64], blamed: mutable view[i64]) -> CompositionSpace error[CompositionError] can[Memory.Allocate, Abort.Panic]:
            blamed[0] <- -1
            ground: mutable Grounding = try grounding(contracts, witnessed, universe)
            raise CompositionError.Malformed if costs.len != witnessed.len or path_ends.len != witnessed.len or any cost in costs where cost < 1
            ground <- |ground, blamed|
                if ruled:
                    try add_rules(&ground, blamed)
                ground
            given, target = try requested(&ground.read, request)
            region memory(4096)
            CompositionSpace{memory: move memory, paths: paths.clone(), path_ends: path_ends.clone(), shapes: shapes_of(ground.read.contracts[:]), patterns: patterns_of(&ground.read, costs), rules: ground.rules.clone(), arities: TypeTerms::arities(&ground.read.types), universe: words_of(&ground.read.types, ground.read.universe[:]), given: given.clone(), target: target}

        # The routes of the searches go to the effect `WitnessOutput`, one after another, and their ends to `route_ends`.
        # Every search's first route within a size and an amount of work, by size (Native::enumerate_routes).
        def enumerated(space: CompositionSpace&, examples: CompositionExamples, largest: i64, work: i64, value_room: i64, route_ends: mutable view[i64], counters: mutable view[i64]) -> usize error[EpisodeError] can[Native::WitnessOutput, Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            try Native::enumerate_routes(space.paths[:], space.path_ends[:], patterns_in(space), space.given[:], space.target, examples.values, examples.ends, examples.target_ends, largest, work, value_room, route_ends, counters) can Global{Read,Write}

        # Every search's route by what witnesses suggest, to one depth (Native::search_witnesses).
        def searched(space: CompositionSpace&, examples: CompositionExamples, aids: CompositionAids, depth: i64, expansions: i64, route_ends: mutable view[i64]) -> usize error[EpisodeError] can[Native::WitnessOutput, Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            try Native::search_witnesses(space.paths[:], space.path_ends[:], space.shapes[:], space.rules.values[:], space.rules.ends[:], patterns_in(space), aids.fallback.size, aids.fallback.work, aids.value_room, aids.hinted, space.given[:], space.target, examples.values, examples.ends, examples.target_ends, depth, expansions, aids.oracle, aids.questions, route_ends) can Global{Read,Write}

        # The same by rounds that go deeper and spend more, up to the limits (Native::fit_witnesses).
        def fitted(space: CompositionSpace&, examples: CompositionExamples, aids: CompositionAids, limits: CompositionLimits, route_ends: mutable view[i64], counters: mutable view[i64]) -> usize error[EpisodeError] can[Native::WitnessOutput, Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            try Native::fit_witnesses(space.paths[:], space.path_ends[:], space.shapes[:], space.rules.values[:], space.rules.ends[:], patterns_in(space), aids.fallback.size, aids.value_room, aids.hinted, space.given[:], space.target, examples.values, examples.ends, examples.target_ends, limits.depth, limits.expansions, limits.work, max(1, aids.fallback.work), aids.oracle, aids.questions, route_ends, counters) can Global{Read,Write}
