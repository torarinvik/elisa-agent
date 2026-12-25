"""
What a search by suggestions (proposals.elisa.inc) works on: the experts, its goals, and what each route uses.

A goal is a scope of input types, an output type, the inputs that a route must use, and examples that only the caller
sees. The caller numbers its goals, and tells two goals whose examples are the same by a key.

A route is written in preorder: `-1 - p` for its goal's input p; an expert's number, the type of each of its variables
in the order of their names and then the routes of its inputs and slots; or the number of experts and n more for the
caller's own route n, counted from 0 as they were found.
"""
include "std:collections.elisa"
include "./contracts.elisa.inc"
include "../public/searching/proposing_types.elisa"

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
    # The goals that the last suggestion described.
    suggestion: mutable darray[SuggestedGoal]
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
        # The experts whose contracts are the lines of `contracts`, and the types on the lines of `universe`.
        def read_experts(contracts: view[u8], witnesses: view[u8], universe: view[u8]) -> (experts: ProposalExperts, tables: ProposalTables) error[ProposalError] can[Memory.Allocate, Abort.Panic]:
            read: ContractTable =
                catch SearchContracts::read(contracts, universe):
                    read: read
                    error _: raise ProposalError.Malformed
            raise ProposalError.Malformed if read.contracts.count != witnesses.len or read.universe.count == 0 or any witness in witnesses where witness > 2
            (ProposalExperts{contracts: read.contracts, witnesses: witnesses.clone(), universe: read.universe}, ProposalTables{types: read.types, lists: WordTables::empty()})

        def library(contracts: view[u8], witnesses: view[u8], universe: view[u8]) -> ProposalLibrary error[ProposalError] can[Memory.Allocate, Abort.Panic]:
            region memory(4096)
            experts, tables = try read_experts(contracts, witnesses, universe)
            ProposalLibrary{memory: move memory, experts: experts, tables: tables}

        # The goal that a program states.
        def requested(tables: mutable ProposalTables&, goal: RouteGoal) -> ProposalGoal error[ProposalError] can[Memory.Allocate, Abort.Panic]:
            wanted: Declaration = |tables|
                catch SearchContracts::request(&tables.types, goal.request):
                    wanted: wanted
                    error _: raise ProposalError.Malformed
            raise ProposalError.Malformed if any place in goal.required where place >= wanted.inputs.count
            required: darray[i64] = [place.i64() for place in goal.required]
            ProposalGoal{number: 0, scope: WordTables::intern(&tables.lists, wanted.inputs[:]), output: wanted.output, required: WordTables::intern(&tables.lists, required[:]), examples: goal.examples.i64(), key: key_of(goal.key)}

        def started(limits: ProposalLimits, goal: ProposalGoal) -> ProposalState can[Memory.Allocate, Abort.Panic]:
            ProposalState{limits: limits, trail: [], goals: [goal], solved: WordTables::empty(), routes: Rows::empty(), open: [], suggestion: [], borrowed: Rows::empty(), expansions: 0, evaluations: 0, asking: 0, named: 0}

        # Tells the caller the names of the types it does not know yet.
        def name_types(types: TypeTable&, state: mutable ProposalState&) -> void can[RouteProposer, Memory.Allocate, Abort.Panic]:
            return if state.named == types.spans.count.i64()
            _ =
                text: darray[u8] = TypeTerms::names_from(types, state.named)
                RouteProposer.named(state.named.usize(), text[:])
            state.named <- types.spans.count.i64()

        # Notes the goals of the last suggestion, from number `first` on: one for each input of the expert that `head` names over
        # the goal's own scope, then one for each slot over the slot's.
        def suggested(experts: ProposalExperts&, tables: mutable ProposalTables&, state: mutable ProposalState&, first: i64, goal: ProposalGoal, head: view[i64]) -> void error[ProposalError] can[Memory.Allocate, Abort.Panic]:
            contract: Declaration& = &experts.contracts[head[0]]
            raise ProposalError.Stopped if state.suggestion.count != contract.inputs.count + contract.slots.targets.count
            state.goals.resize(first)
            for place, input in contract.inputs.enumerate() |tables, state|:
                try add_goal(tables, state, place, goal.scope, TypeTerms::substituted(&tables.types, input, head[1:]))
            for slot, target in contract.slots.targets.enumerate() |tables, state|:
                source: i64 = scope_of(tables, Rows::row(&contract.slots.inputs, slot.i64()), head[1:])
                try add_goal(tables, state, contract.inputs.count + slot, source, TypeTerms::substituted(&tables.types, target, head[1:]))

        # Whether the route uses every input that the goal requires.
        def uses_required(experts: ProposalExperts&, lists: WordTable&, borrowed: NumberRows&, required: i64, route: view[i64]) -> bool can[Memory.Allocate, Abort.Panic]:
            places: view[i64] = WordTables::entry(lists, required)
            return true if places.len == 0
            used: mutable darray[i64] = []
            _ = |used|
                marked(experts, borrowed, route, 0, &used)
            all place in places where (any other in used where other == place)

        # Places that are said to be among `width` inputs.
        def places_told(places: view[usize], width: usize) -> darray[i64] error[ProposalError] can[Memory.Allocate, Abort.Panic]:
            raise ProposalError.Stopped if any place in places where place >= width
            [place.i64() for place in places]

    private:
        # The number of the scope that a slot takes where the expert's variables have these values.
        def scope_of(tables: mutable ProposalTables&, terms: view[i64], values: view[i64]) -> i64 can[Memory.Allocate, Abort.Panic]:
            inputs: mutable darray[i64] = [0 for _ in terms]
            inputs[0:terms.len] <- [TypeTerms::substituted(&tables.types, term, values) for term in terms]
            WordTables::intern(&tables.lists, inputs[:])

        # Notes the goal at a place of the suggestion, for a scope and an output.
        def add_goal(tables: mutable ProposalTables&, state: mutable ProposalState&, place: usize, source: i64, output: i64) -> void error[ProposalError] can[Memory.Allocate, Abort.Panic]:
            raise ProposalError.Nested if TypeTerms::too_large(&tables.types, output) or (any term in WordTables::entry(&tables.lists, source) where TypeTerms::too_large(&tables.types, term))
            required: darray[i64] = try places_told(state.suggestion[place].required[:], WordTables::entry(&tables.lists, source).len)
            state.goals.push(ProposalGoal{number: state.goals.count.i64(), scope: source, output: output, required: WordTables::intern(&tables.lists, required[:]), examples: state.suggestion[place].examples.i64(), key: key_of(state.suggestion[place].key)})

        # A key as goals have it, -1 for none.
        def key_of(key: usize?) -> i64:
            known: usize = get key else return -1
            known.i64()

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
