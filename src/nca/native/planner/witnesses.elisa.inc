"""
Plans, types and contracts in the words of the episodes kernel, which runs plans over native experts.

A type is written as the number of its constructor and then the words of its arguments, as many as the constructor
takes. A contract is its output and then its inputs, with -1, -2, ... for its variables in the order of their names. A
plan lists each node after those it is made of, the plan itself last: a rule, or -1 for an input or -2 for a map; how many
nodes it is made of; the types that its variables stand for, or its own type or its element, each after the count of its
words; and the places of those nodes in the list, a map's body before its source.
"""
include "./batches.elisa.inc"

# Row r is `words[ends[r - 1]:ends[r]]`.
struct WordRows:
    words: mutable darray[i64]
    ends: mutable darray[i64]

module Witnesses:
    private:
        # Adds the words of a type, which come out as its arguments are met.
        def spell(types: TypeTable&, term: i64, words: mutable darray[i64]&) -> void can[Memory.Allocate, Abort.Panic]:
            if TypeTerms::is_variable(types, term):
                words.push(-1 - TypeTerms::variable_of(types, term))
            else:
                words.push(types.root_of[term])
                for place in 0..<TypeTerms::arity(types, term) |words|:
                    spell(types, TypeTerms::argument(types, term, place), words)

        # Adds the count of a type's words and these.
        def spell_counted(types: TypeTable&, term: i64, words: mutable darray[i64]&) -> void can[Memory.Allocate, Abort.Panic]:
            own: darray[i64] = spelled(types, term)
            words.push(own.count.i64())
            words.extend(own[:])

        # Adds a node, whose parts have the places that `places` tells.
        def write(state: PlannerState&, node: view[i64], places: NumberMap&, words: mutable darray[i64]&) -> void error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            types: TypeTable& = &state.search.tables.types
            if node[0] == Planner::Given:
                # An input is known by its type alone here.
                raise PlannerError.Unsupported if node[2] > 0
                words.extend([Planner::Given, 0])
                spell_counted(types, node[1], words)
            elif node[0] == Planner::Mapped:
                words.extend([Planner::Mapped, 2])
                spell_counted(types, node[1], words)
                words.extend([NumberMaps::found(places, part, -1) for part in node[2:]])
            else:
                inputs: usize = Rows::size(&state.rules.inputs, node[0]).usize()
                first, stop = Rules::slots_of(&state.rules, node[0])
                raise PlannerError.Unsupported if first < stop
                words.extend([node[0], inputs.i64()])
                for term in node[1 + inputs:] |words|:
                    spell_counted(types, term, words)
                words.extend([NumberMaps::found(places, part, -1) for part in node[1:1 + inputs]])

        # Adds a plan to the rows.
        def add(state: PlannerState&, plan: i64, rows: mutable WordRows&) -> void error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            wanted: i64[1] = [plan]
            for place, node in RoutePlans::parts(&state.rules, &state.search.plans, wanted[:]).enumerate() |rows, places: NumberMap = NumberMaps::empty()|:
                try write(state, WordTables::entry(&state.search.plans.nodes, node), &places, &rows.words)
                NumberMaps::put(&places, node, place.i64())

    public:
        def spelled(types: TypeTable&, term: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            words: mutable darray[i64] = []
            _ = |words|
                spell(types, term, &words)
            words

        # The number of the type on each line of a text. They have no variables.
        def numbers(types: mutable TypeTable&, text: view[u8]) -> darray[i64] error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            while start < text.len |types, start: usize = 0, found: darray[i64] = []| -> found:
                read: TypeTerms::ReadTerm = try TypeTerms::read(types, text, start, types.spans[0:0])
                raise PlannerError.Malformed if read.next < text.len and text[read.next] != RoutePlans::Newline
                found.push(read.term)
                start <- read.next + 1

        def rows_of(types: TypeTable&, terms: view[i64]) -> WordRows can[Memory.Allocate, Abort.Panic]:
            for term in terms |rows: WordRows = WordRows{words: [], ends: []}| -> rows:
                spell(types, term, &rows.words)
                rows.ends.push(rows.words.count.i64())

        # How many arguments each constructor takes.
        def arities(types: TypeTable&) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            [WordTables::entry(&types.roots, root)[1] for root in 0..<WordTables::count(&types.roots)]

        def contracts(state: PlannerState&) -> WordRows can[Memory.Allocate, Abort.Panic]:
            for rule in 0..<Rules::count(&state.rules) |rows: WordRows = WordRows{words: [], ends: []}| -> rows:
                spell(&state.search.tables.types, state.rules.outputs[rule], &rows.words)
                for term in Rows::row(&state.rules.inputs, rule) |rows|:
                    spell(&state.search.tables.types, term, &rows.words)
                rows.ends.push(rows.words.count.i64())

        # The row of each plan, without words for a plan of -1.
        def written(state: PlannerState&, plans: view[i64]) -> WordRows error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            for plan in plans |rows: WordRows = WordRows{words: [], ends: []}| -> rows:
                if plan >= 0:
                    try add(state, plan, &rows)
                rows.ends.push(rows.words.count.i64())

        # The plan of each request by the numbers of types: request r starts from the types of `given` up to the end that
        # `requests` has at 3r, wants the one after it and may be as deep as the one after that. The first request
        # refused refuses all.
        def planned(planner: mutable RoutePlanner&, given: view[i64], requests: view[i64]) -> darray[i64] error[PlannerError] can[Memory.Allocate, Memory.Release, Abort.Panic]:
            raise PlannerError.Malformed if requests.len % 3 != 0
            for request in 0..<requests.len / 3 |planner, plans: darray[i64] = []| -> plans:
                RoutePlans::rested(planner)
                goal: Goal = |planner|
                    start: i64 = requests[3 * request - 3] if request > 0 else 0
                    raise PlannerError.Unknown if start > requests[3 * request] or requests[3 * request] > given.len.i64() or not known(&planner.state.search.tables.types, given[start:requests[3 * request]]) or not known(&planner.state.search.tables.types, requests[3 * request + 1:3 * request + 2])
                    Goal{list: WordTables::intern(&planner.state.search.tables.lists, given[start:requests[3 * request]]), term: requests[3 * request + 1], depth: requests[3 * request + 2], required: Planner::NoPositions}
                nothing: i64[1] = [0]
                plans.push(try RoutePlans::direct(&planner.state, nothing[0:0], goal))

        # Whether all are numbers of types without variables.
        def known(types: TypeTable&, terms: view[i64]) -> bool can[Abort.Panic]:
            all term in terms where term >= 0 and term < types.spans.count.i64() and TypeTerms::ground(types, term)
