"""
What a search by suggestions (proposals.elisa.inc) works on: the experts, its goals, what it asks the caller, and what
each route uses.

A goal is a scope of input types, an output type, the inputs that a route must use, and examples that only the caller
sees. The caller numbers its goals, and tells two goals whose examples are the same by a key.

A route is written in preorder: `-1 - p` for its goal's input p; an expert's number, the type of each of its variables
in the order of their names and then the routes of its inputs and slots; or the number of experts and n more for the
caller's own route n, counted from 0 as they were found.
"""
include "std:collections.elisa"
include "../planner/rules.elisa.inc"

error ProposalError:
    # A contract, a type or a request that cannot be read.
    Malformed
    # Goals nest deeper than the search may.
    Nested
    # The caller ended the search, or answered what was not asked.
    Stopped

# What the caller is asked, with the numbers that `words` holds. An answer below 0 ends the search.
const enum Question of i64:
    # whether on an evaluation: may one more unit be spent? 0 for no.
    Charge = 0
    # goal, example, route: does the route answer the example? 0 for no.
    Evaluate = 1
    # goal, level, expert, types: begin the hints for an expert at these types.
    Hints = 2
    # level: take the next hint. 0 where there is none.
    Hint = 3
    # level, number of the next goal, goal, whether with the hint, expert, types: begin its witness, and take a step.
    Suggest = 4
    # level, number of the next goal, answers (0 not asked for, 1 given, 2 refused): take a step of the witness.
    Next = 5
    # level, goal: answer what the witness asked. 0 to refuse.
    Answer = 6
    # level: the witness is needed no more, though it has not ended.
    Leave = 7
    # goal, fuel: find a route of the caller's own. 0 for none.
    Fallback = 8

# What a witness did in a step.
const enum Step of i64:
    Ended = 0
    # It suggested goals, one for each input and slot. The reply has for each how many examples, its key or -1, how many
    # inputs it must use and which.
    Suggested = 1
    Progressed = 2
    Asked = 3

effect ProposalCaller:
    def ask(question: i64, words: view[i64]) -> i64
    # Number `place` of the caller's reply to what it was last asked, or less than -1 past its end.
    def told(place: usize) -> i64
    # Shows the caller a count: at 0 the expansions, at 1 the evaluations, at 2 how many experts are being asked for
    # suggestions within each other, and from 3 on which.
    def show(place: usize, count: i64) -> void
    # The names of the types numbered from `first` on, each ended by a space, before a question names one.
    def named(first: i64, text: view[u8]) -> void

# The experts to compose, fixed once read. `witnesses` has 0 for an expert without a witness, 2 for one whose witness
# may ask questions and 1 for another.
struct ProposalExperts:
    contracts: darray[Declaration]
    witnesses: darray[u8]
    universe: darray[i64]

struct ProposalTables:
    types: mutable TypeTable
    lists: mutable WordTable

# Experts read once for many searches, each of which numbers the types it meets after the library's.
struct ProposalLibrary:
    memory: owned region
    experts: ProposalExperts @memory
    tables: mutable ProposalTables @memory

struct ProposalLimits:
    fuel: i64
    expansions: i64
    # How many goals may nest.
    nested: i64
    # Whether the caller has hints, wants to be asked before anything is spent, and answers witnesses' questions.
    hinted: bool
    charged: bool
    questions: bool

# A goal by the caller's number of it, the numbers of its scope's list, its output and the list of the inputs it
# requires, how many examples it has, and its key or -1.
struct ProposalGoal:
    number: i64
    scope: i64
    output: i64
    required: i64
    examples: i64
    key: i64

# Where in the search a goal is solved: how deep suggestions may still go, within how many goals it is solved, and how
# many of the caller's numbers for goals are in use.
struct ProposalStanding:
    fuel: i64
    level: i64
    goals: i64

struct ProposalState:
    limits: ProposalLimits
    # The route being built: what is before a goal's own part belongs to the goals around it.
    trail: mutable darray[i64]
    # The goals by their numbers.
    goals: mutable darray[ProposalGoal]
    # The words of each goal solved, with its fuel, and by the same number its route.
    solved: mutable WordTable
    routes: mutable NumberRows
    # The words of the goals being solved, four for each that has a key.
    open: mutable darray[i64]
    # The inputs that each of the caller's own routes uses.
    borrowed: mutable NumberRows
    expansions: mutable i64
    evaluations: mutable i64
    # How many experts are being asked for suggestions within each other.
    asking: mutable i64
    # How many types the caller has the names of.
    named: mutable i64

module ProposalGoals:
    public:
        const Expansions: usize = 0
        const Evaluations: usize = 1
        const Depth: usize = 2
        const Path: usize = 3

        # The experts whose contracts are the lines of `contracts`, and the types on the lines of `universe`.
        def read_experts(contracts: view[u8], witnesses: view[u8], universe: view[u8]) -> (experts: ProposalExperts, tables: ProposalTables) error[ProposalError] can[Memory.Allocate, Abort.Panic]:
            tables: mutable ProposalTables = ProposalTables{types: TypeTerms::empty(), lists: WordTables::empty()}
            declared: darray[Declaration] =
                for line in lines(contracts) |tables, declared: darray[Declaration] = []| -> declared:
                    declared.push(try declaration(&tables.types, contracts[line.start:line.stop]))
            raise ProposalError.Malformed if declared.count != witnesses.len or any witness in witnesses where witness > 2
            types: darray[i64] =
                for line in lines(universe) |tables, types: darray[i64] = []| -> types:
                    term: i64 = try ground_type(&tables.types, universe[line.start:line.stop])
                    types.push(term) if not (any known in types where known == term)
            raise ProposalError.Malformed if types.count == 0
            (ProposalExperts{contracts: declared, witnesses: witnesses.clone(), universe: types}, tables)

        def library(contracts: view[u8], witnesses: view[u8], universe: view[u8]) -> ProposalLibrary error[ProposalError] can[Memory.Allocate, Abort.Panic]:
            region memory(4096)
            experts, tables = try read_experts(contracts, witnesses, universe)
            ProposalLibrary{memory: move memory, experts: experts, tables: tables}

        # The goal that a line like `a seq[b] -> c` states.
        def requested(tables: mutable ProposalTables&, request: view[u8], required: view[i64], examples: i64, key: i64) -> ProposalGoal error[ProposalError] can[Memory.Allocate, Abort.Panic]:
            wanted: Declaration = try declaration(&tables.types, request)
            raise ProposalError.Malformed if wanted.names.count > 0 or wanted.slots.targets.count > 0 or examples < 0 or key < -1
            raise ProposalError.Malformed if any place in required where place < 0 or place >= wanted.inputs.count.i64()
            ProposalGoal{number: 0, scope: WordTables::intern(&tables.lists, wanted.inputs[:]), output: wanted.output, required: WordTables::intern(&tables.lists, required), examples: examples, key: key}

        def started(limits: ProposalLimits, goal: ProposalGoal) -> ProposalState can[Memory.Allocate, Abort.Panic]:
            ProposalState{limits: limits, trail: [], goals: [goal], solved: WordTables::empty(), routes: Rows::empty(), open: [], borrowed: Rows::empty(), expansions: 0, evaluations: 0, asking: 0, named: 0}

        # The most numbers a reply takes for these experts and scopes of up to `width` inputs besides the slots'.
        def reply_room(experts: ProposalExperts&, width: usize) -> usize can[Abort.Panic]:
            widest: usize =
                for contract in experts.contracts |most: usize = width| -> most:
                    most <- (max(most, Rows::size(&contract.slots.inputs, slot.i64()).usize()) for slot in 0..<contract.slots.targets.count with most: usize = most)
            (max(most, (contract.inputs.count + contract.slots.targets.count) * (widest + 3)) for contract in experts.contracts with most: usize = widest + 2)

        def asked(question: Question, words: view[i64]) -> i64 error[ProposalError] can[ProposalCaller]:
            answer: i64 = ProposalCaller.ask(question.i64(), words)
            raise ProposalError.Stopped if answer < 0
            answer

        # Tells the caller the names of the types it does not know yet.
        def name_types(types: TypeTable&, state: mutable ProposalState&) -> void can[ProposalCaller, Memory.Allocate, Abort.Panic]:
            return if state.named == types.spans.count.i64()
            _ =
                text: darray[u8] = TypeTerms::names_from(types, state.named)
                ProposalCaller.named(state.named, text[:])
            state.named <- types.spans.count.i64()

        # Notes the goals of the suggestion that the reply holds, from number `first` on: one for each input of the expert
        # that `head` names over the goal's own scope, then one for each slot over the slot's.
        def suggested(experts: ProposalExperts&, tables: mutable ProposalTables&, state: mutable ProposalState&, first: i64, goal: ProposalGoal, head: view[i64]) -> void error[ProposalError] can[ProposalCaller, Memory.Allocate, Abort.Panic]:
            contract: Declaration& = &experts.contracts[head[0]]
            state.goals.resize(first)
            after: usize =
                for input in contract.inputs |tables, state, at: usize = 0| -> at:
                    at <- try add_goal(tables, state, at, goal.scope, TypeTerms::substituted(&tables.types, input, head[1:]))
            for slot, target in contract.slots.targets.enumerate() |tables, state, at: usize = after|:
                source: i64 = scope_of(tables, Rows::row(&contract.slots.inputs, slot.i64()), head[1:])
                at <- try add_goal(tables, state, at, source, TypeTerms::substituted(&tables.types, target, head[1:]))

        # What the expert's variables stand for where it makes the type, -1 for one that the type leaves free, or nothing
        # where it cannot make it.
        def making(contract: Declaration&, types: TypeTable&, output: i64) -> darray[i64]? can[Memory.Allocate, Abort.Panic]:
            values: mutable darray[i64] = [-1 for _ in contract.names]
            return null if not TypeTerms::matches(types, contract.output, output, values[:])
            values

        # The same where no variable stands for a type outside the universe.
        def making_within(experts: ProposalExperts&, contract: Declaration&, types: TypeTable&, output: i64) -> darray[i64]? can[Memory.Allocate, Abort.Panic]:
            values: darray[i64] = get making(contract, types, output) else return null
            return null if any value in values where value >= 0 and not (any known in experts.universe where known == value)
            values

        # Writes `values` into `chosen` with the free ones chosen from the universe.
        def fill(experts: ProposalExperts&, values: view[i64], digits: view[i64], chosen: mutable view[i64]) -> void can[Abort.Panic]:
            for place, value in values.enumerate() |chosen, free: usize = 0|:
                chosen[place] <- value if value >= 0 else experts.universe[digits[free]]
                free <- free if value >= 0 else free + 1

        # The choice after `digits`, of which the last changes fastest, or false after the last choice.
        def advanced(digits: mutable view[i64], limits: view[i64]) -> bool can[Abort.Panic]:
            for back in 0..<digits.len |digits| -> false:
                place: usize = digits.len - 1 - back
                digits[place] <- digits[place] + 1
                return true if digits[place] < limits[place]
                digits[place] <- 0

        # Whether the route uses every input that the goal requires.
        def uses_required(experts: ProposalExperts&, lists: WordTable&, borrowed: NumberRows&, required: i64, route: view[i64]) -> bool can[Memory.Allocate, Abort.Panic]:
            places: view[i64] = WordTables::entry(lists, required)
            return true if places.len == 0
            used: mutable darray[i64] = []
            _ = |used|
                marked(experts, borrowed, route, 0, &used)
            all place in places where (any other in used where other == place)

        # The places among `width` inputs that the reply lists at `at`, after how many they are.
        def places_told(at: usize, width: usize) -> darray[i64] error[ProposalError] can[ProposalCaller, Memory.Allocate, Abort.Panic]:
            places: darray[i64] =
                count: i64 = ProposalCaller.told(at)
                raise ProposalError.Stopped if count < 0 or count > width.i64()
                [ProposalCaller.told(at + 1 + place.usize()) for place in 0..<count]
            raise ProposalError.Stopped if any place in places where place < 0 or place >= width.i64()
            places

    private:
        const Newline: u8 = 10

        # The bytes from `start` up to `stop`.
        struct Line:
            start: usize
            stop: usize

        def lines(text: view[u8]) -> darray[Line] can[Memory.Allocate, Abort.Panic]:
            return [] if text.len == 0
            found: mutable darray[Line] =
                for place, byte in text.enumerate() |found: darray[Line] = [], start: usize = 0| -> found:
                    continue if byte != Newline
                    found.push(Line{start: start, stop: place})
                    start <- place + 1
            found <- found.push(Line{start: found[found.count - 1].stop + 1 if found.count > 0 else 0, stop: text.len})
            found

        def declaration(types: mutable TypeTable&, text: view[u8]) -> Declaration error[ProposalError] can[Memory.Allocate, Abort.Panic]:
            catch Rules::read(types, text):
                declared: declared
                error _: raise ProposalError.Malformed

        def ground_type(types: mutable TypeTable&, text: view[u8]) -> i64 error[ProposalError] can[Memory.Allocate, Abort.Panic]:
            catch TypeTerms::read(types, text, 0, text_names()[:]):
                read:
                    raise ProposalError.Malformed if read.next != text.len
                    read.term
                error _:
                    raise ProposalError.Malformed

        # A type of the universe has no variables.
        def text_names() -> darray[i64] can[Memory.Allocate]:
            []

        # The number of the scope that a slot takes where the expert's variables have these values.
        def scope_of(tables: mutable ProposalTables&, terms: view[i64], values: view[i64]) -> i64 can[Memory.Allocate, Abort.Panic]:
            inputs: mutable darray[i64] = [0 for _ in terms]
            for place, term in terms.enumerate() |tables, inputs|:
                inputs[place] <- TypeTerms::substituted(&tables.types, term, values)
            WordTables::intern(&tables.lists, inputs[:])

        # Notes the goal that the reply describes at `at` for a scope and an output, and tells where the next begins.
        def add_goal(tables: mutable ProposalTables&, state: mutable ProposalState&, at: usize, source: i64, output: i64) -> usize error[ProposalError] can[ProposalCaller, Memory.Allocate, Abort.Panic]:
            goal: ProposalGoal = |tables|
                examples, key = (ProposalCaller.told(at), ProposalCaller.told(at + 1))
                raise ProposalError.Stopped if examples < 0 or key < -1
                required: darray[i64] = try places_told(at + 2, WordTables::entry(&tables.lists, source).len)
                ProposalGoal{number: state.goals.count.i64(), scope: source, output: output, required: WordTables::intern(&tables.lists, required[:]), examples: examples, key: key}
            state.goals.push(goal)
            at + 3 + WordTables::entry(&tables.lists, goal.required).len

        # Adds the inputs that the route at `at` uses and tells where it ends. What fills a slot uses the slot's inputs.
        def marked(experts: ProposalExperts&, borrowed: NumberRows&, route: view[i64], at: usize, used: mutable darray[i64]&) -> usize can[Memory.Allocate, Abort.Panic]:
            if route[at] < 0:
                used.push(-1 - route[at])
                at + 1
            elif route[at].usize() >= experts.contracts.count:
                used.extend(Rows::row(borrowed, route[at] - experts.contracts.count.i64()))
                at + 1
            else:
                contract: Declaration& = &experts.contracts[route[at]]
                after: usize =
                    for _ in contract.inputs |used, next: usize = at + 1 + contract.names.count| -> next:
                        next <- marked(experts, borrowed, route, next, used)
                for _ in contract.slots.targets |next: usize = after| -> next:
                    next <-
                        inside: mutable darray[i64] = []
                        marked(experts, borrowed, route, next, &inside)
