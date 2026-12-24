"""
The search for a plan (THEORY §2): backward from the goal, within a depth, trying the rules in the
order they were installed and then maps over sequences. It finds what `NCA.plan` finds, so the first
plan at the least depth, or with the fewest rules, is the same whatever else has been asked. Every
answer is kept for its rules, types, depth and required inputs (THEORY §12), and asking again costs
one look-up.

A repeated input type takes different supplied inputs as far as there are enough, and `required`
inputs are all used (§20.8). Which argument uses which is tried most evenly first and then in the
order of the arguments (§2.11).
"""
include "./elements.elisa.inc"
include "./sharing.elisa.inc"

# A type wanted from a list of types within a depth, using every input of the list `required`.
struct Goal:
    list: i64
    term: i64
    depth: i64
    required: i64

# Plans, each distinct one once. A node's words are `Given`, a type and its position or -1; `Mapped`, an
# element's type, the node of the body and that of the source; or a rule, the nodes of its arguments,
# those of its slots and the types its variables stand for.
struct PlanTable:
    nodes: mutable WordTable
    # Goals asked, as their selection, list, type, depth and required list, and the node found for each or -1.
    asked: mutable WordTable
    answers: mutable darray[i64]

# Where a map from a list may start: the closure of the elements, or -1 where they may be of any type, and
# the row of those to try first in `listed`.
struct MapSources:
    inside: i64
    row: i64

# What a search has used and may use, in steps and in how deep they nest.
struct SearchCost:
    steps: mutable i64
    most_steps: i64
    nested: mutable i64
    most_nested: i64

struct RouteSearch:
    tables: mutable SearchTables
    elements: mutable ElementTable
    plans: mutable PlanTable
    open: mutable OpenSearch
    cost: mutable SearchCost

module Planner:
    private:
        # Where the next rule that may make a type stands in the three lists of them.
        struct RuleCursor:
            exact: mutable i64
            generic: mutable i64
            open: mutable usize

        # The plan that takes an input as it is, or -1.
        def given(search: mutable RouteSearch&, goal: Goal) -> i64 can[Memory.Allocate, Abort.Panic]:
            place: i64 = |search|
                first: i64 = first_place(WordTables::entry(&search.tables.lists, goal.list), goal.term)
                required: view[i64] = WordTables::entry(&search.tables.lists, goal.required)
                return -1 if first < 0 or required.len > 1
                return -1 if required.len == 1 and WordTables::entry(&search.tables.lists, goal.list)[required[0]] != goal.term
                -1 if required.len == 0 or required[0] == first else required[0]
            taken(search, goal.term, place)

        def taken(search: mutable RouteSearch&, term: i64, place: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            words: i64[3] = [Given, term, place]
            WordTables::intern(&search.plans.nodes, words[:])

        def mapped(search: mutable RouteSearch&, element: i64, body: i64, source: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            words: i64[4] = [Mapped, element, body, source]
            WordTables::intern(&search.plans.nodes, words[:])

        def applied(search: mutable RouteSearch&, rule: i64, arguments: view[i64], slots: view[i64], values: view[i64]) -> i64 can[Memory.Allocate, Abort.Panic]:
            words: mutable darray[i64] = [rule]
            words <- words.extend(arguments)
            words <- words.extend(slots)
            words <- words.extend(values)
            WordTables::intern(&search.plans.nodes, words[:])

        def searched(rules: RuleTable&, search: mutable RouteSearch&, chosen: RuleSelection, goal: Goal) -> i64 error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            _ = |search|
                direct: i64 = given(search, goal)
                return direct if direct >= 0
            closure: i64 = Closures::reached(rules, &search.tables, chosen, goal.list)
            return try by_rules(rules, search, chosen, goal, closure) if search.tables.types.elements[goal.term] < 0
            inside: i64 = Elements::inside(rules, &search.tables, &search.elements, chosen, closure)
            # No sequence of an element outside is derivable (Theorem 12.20).
            return -1 if not Elements::possible(&search.tables, inside, search.tables.types.elements[goal.term]) and not Closures::covers(rules, &search.tables, chosen, search.tables.types.elements[goal.term])
            _ = |search|
                made: i64 = try by_rules(rules, search, chosen, goal, closure)
                return made if made >= 0
            try by_maps(rules, search, chosen, goal, MapSources{inside: inside, row: Elements::row(rules, &search.tables, &search.elements, chosen, closure, goal.list)})

        # A type has its own rules, those generic at its root and those whose output is a bare variable.
        def cursor(rules: RuleTable&, types: TypeTable&, term: i64) -> RuleCursor can[Abort.Panic]:
            RuleCursor{exact: Chains::start(&rules.index.producers, term), generic: Chains::start(&rules.index.generic, types.root_of[term]), open: 0}

        # The first chosen rule from the cursor on, in installation order, which goes past it; or -1.
        def next_rule(rules: RuleTable&, chosen: RuleSelection, at: mutable RuleCursor&) -> i64 can[Abort.Panic]:
            while true |at| -> -1:
                rule: i64 = min(chained(&rules.index.producers, at.exact, chosen.limit), min(chained(&rules.index.generic, at.generic, chosen.limit), rules.index.open[at.open] if at.open < rules.index.open.count else chosen.limit))
                break if rule >= chosen.limit
                at.exact <- rules.index.producers.next[at.exact] if chained(&rules.index.producers, at.exact, -1) == rule else at.exact
                at.generic <- rules.index.generic.next[at.generic] if chained(&rules.index.generic, at.generic, -1) == rule else at.generic
                at.open <- at.open + 1 if at.open < rules.index.open.count and rules.index.open[at.open] == rule else at.open
                return rule if Rules::allows(chosen, rule)

        # The rule at a cell of a chain, or `otherwise` past its end.
        def chained(chain: ChainTable&, cell: i64, otherwise: i64) -> i64 can[Abort.Panic]:
            chain.items[cell] if cell >= 0 else otherwise

        # The first rule that can make the goal.
        def by_rules(rules: RuleTable&, search: mutable RouteSearch&, chosen: RuleSelection, goal: Goal, closure: i64) -> i64 error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            at: mutable RuleCursor = cursor(rules, &search.tables.types, goal.term)
            while rule >= 0 |search, at, rule: i64 = next_rule(rules, chosen, &at)| -> -1:
                _ = |search|
                    found: i64 = try by_rule(rules, search, chosen, goal, closure, rule)
                    return found if found >= 0
                rule <- next_rule(rules, chosen, &at)

        def by_rule(rules: RuleTable&, search: mutable RouteSearch&, chosen: RuleSelection, goal: Goal, closure: i64, rule: i64) -> i64 error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            values: mutable darray[i64] = [-1 for _ in 0..<Rows::size(&rules.variables, rule)]
            return -1 if not TypeTerms::matches(&search.tables.types, rules.outputs[rule], goal.term, values[:])
            inputs: darray[i64] = substituted_row(search, &rules.inputs, rule, values[:])
            return -1 if not promising(rules, search, chosen, goal, closure, rule, inputs[:])
            return try by_free_rule(rules, search, chosen, goal, rule, values[:]) if rules.free[rule]
            try instance(rules, search, chosen, goal, rule, inputs[:], values[:])

        # A rule at types that are all known, its arguments and slots planned; or -1.
        def instance(rules: RuleTable&, search: mutable RouteSearch&, chosen: RuleSelection, goal: Goal, rule: i64, inputs: view[i64], values: view[i64]) -> i64 error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            arguments: darray[i64] = get (try argument_plans(rules, search, chosen, goal, inputs)) else return -1
            slots: darray[i64] = get (try slot_plans(rules, search, chosen, rule, values, goal.depth)) else return -1
            applied(search, rule, arguments[:], slots[:], values)

        # Whether every input may be derivable, and early enough where the closure tells how early (THEORY §12).
        def promising(rules: RuleTable&, search: mutable RouteSearch&, chosen: RuleSelection, goal: Goal, closure: i64, rule: i64, inputs: view[i64]) -> bool can[Memory.Allocate, Abort.Panic]:
            return true if Closures::is_total(&search.tables, closure)
            generic: bool = Rules::generic(rules, &search.tables.types, rule)
            return false if generic and TypeTerms::is_variable(&search.tables.types, rules.outputs[rule]) and search.tables.types.elements[goal.term] < 0 and not hopeful(rules, search, chosen, closure, goal.term)
            latest: i64 = goal.depth - 2 if not generic and not Closures::has_open(rules, chosen) else search.tables.closures.members.count.i64()
            for term in inputs |search| -> true:
                continue if search.tables.types.elements[term] >= 0 or not TypeTerms::ground(&search.tables.types, term)
                level: i64 = Closures::level(&search.tables, closure, term)
                return false if level > latest or (level < 0 and not (generic and Closures::covers(rules, &search.tables, chosen, term)))

        def hopeful(rules: RuleTable&, search: mutable RouteSearch&, chosen: RuleSelection, closure: i64, term: i64) -> bool can[Memory.Allocate, Abort.Panic]:
            Closures::within(&search.tables, closure, term) or Closures::covers(rules, &search.tables, chosen, term)

        def substituted_row(search: mutable RouteSearch&, rows: NumberRows&, row: i64, values: view[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for term in Rows::row(rows, row) |search, terms: darray[i64] = []| -> terms:
                terms <- terms.push(TypeTerms::substituted(&search.tables.types, term, values))

        # A plan for each slot of a rule from the slot's own inputs, or null.
        def slot_plans(rules: RuleTable&, search: mutable RouteSearch&, chosen: RuleSelection, rule: i64, values: view[i64], depth: i64) -> darray[i64]? error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            first, stop = Rules::slots_of(rules, rule)
            for slot in first..<stop |search, found: darray[i64] = []| -> found:
                plan: i64 = try planned(rules, search, chosen, slot_goal(rules, search, slot, values, depth - 1))
                return null if plan < 0
                found.push(plan)

        # The positions the arguments must use between them: those required, and for a type that several inputs have as
        # many supplied ones as there are.
        def positions_to_use(search: RouteSearch&, goal: Goal, inputs: view[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for place, term in WordTables::entry(&search.tables.lists, goal.list).enumerate() |found: darray[i64] = []| -> found:
                wanted: i64 = (count + 1 for other in inputs if other == term with count: i64 = 0)
                earlier: i64 = (count + 1 for other in WordTables::entry(&search.tables.lists, goal.list)[0:place] if other == term with count: i64 = 0)
                if (wanted > 1 and earlier < wanted) or (any position in WordTables::entry(&search.tables.lists, goal.required) where position == place.i64()):
                    found.push(place.i64())

        # A plan for each input that together use all they must, or null.
        def argument_plans(rules: RuleTable&, search: mutable RouteSearch&, chosen: RuleSelection, goal: Goal, inputs: view[i64]) -> darray[i64]? error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            positions: darray[i64] = positions_to_use(search, goal, inputs)
            walk: mutable AssignmentWalk = Sharing::begun(positions.count, inputs.len.i64())
            while Sharing::advances(&walk) |search, walk| -> null:
                found: darray[i64]? = try shared_plans(rules, search, chosen, goal, inputs, positions[:], &walk)
                return found if found != null

        # A plan for each input that uses what the assignment gives it, or null.
        def shared_plans(rules: RuleTable&, search: mutable RouteSearch&, chosen: RuleSelection, goal: Goal, inputs: view[i64], positions: view[i64], walk: AssignmentWalk&) -> darray[i64]? error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            for argument, term in inputs.enumerate() |search, found: darray[i64] = []| -> found:
                found.push(try planned(rules, search, chosen, Goal{list: goal.list, term: term, depth: goal.depth - 1, required: shared(search, positions, walk, argument.i64())}))
                return null if found[argument] < 0

        # The list of the inputs an assignment gives an argument.
        def shared(search: mutable RouteSearch&, positions: view[i64], walk: AssignmentWalk&, argument: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            WordTables::intern(&search.tables.lists, Sharing::share(walk, positions, argument)[:]) if positions.len > 0 else NoPositions

        def map_sources(rules: RuleTable&, search: mutable RouteSearch&, chosen: RuleSelection, list: i64) -> MapSources can[Memory.Allocate, Abort.Panic]:
            closure: i64 = Closures::reached(rules, &search.tables, chosen, list)
            MapSources{inside: Elements::inside(rules, &search.tables, &search.elements, chosen, closure), row: Elements::row(rules, &search.tables, &search.elements, chosen, closure, list)}

        # The first element whose sequence can be planned from what is given, and the goal's element from it.
        def by_maps(rules: RuleTable&, search: mutable RouteSearch&, chosen: RuleSelection, goal: Goal, sources: MapSources) -> i64 error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            for place in 0..<Rows::size(&search.elements.listed, sources.row) |search|:
                found: i64 = |search|
                    candidate: i64 = Rows::at(&search.elements.listed, sources.row, place)
                    try by_map(rules, search, chosen, goal, sources.inside, candidate) if Closures::comes_from(rules, &search.tables, chosen, search.tables.types.elements[goal.term], candidate) else -1
                return found if found >= 0
            return -1 if not Elements::generic_sequences(rules, chosen)
            return try by_generic_sequences(rules, search, chosen, goal, sources.row) if sources.inside < 0
            others: i64 = Elements::others(&search.tables, &search.elements, sources.inside, sources.row)
            for place in 0..<Rows::size(&search.elements.listed, others) |search| -> -1:
                found: i64 = try by_map(rules, search, chosen, goal, sources.inside, Rows::at(&search.elements.listed, others, place))
                return found if found >= 0

        def by_map(rules: RuleTable&, search: mutable RouteSearch&, chosen: RuleSelection, goal: Goal, inside: i64, candidate: i64) -> i64 error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            body: i64 = |search|
                return -1 if not Elements::possible(&search.tables, inside, candidate)
                list: i64 = single(search, candidate)
                element: i64 = search.tables.types.elements[goal.term]
                return -1 if not Elements::derivable(rules, &search.tables, chosen, list, Pattern{term: element, base: 0})
                try planned(rules, search, chosen, Goal{list: list, term: element, depth: goal.depth - 1, required: NoPositions})
            return -1 if body < 0
            source: i64 = try planned(rules, search, chosen, Goal{list: goal.list, term: TypeTerms::sequence_of(&search.tables.types, candidate), depth: goal.depth - 1, required: goal.required})
            mapped(search, candidate, body, source) if source >= 0 else -1

        # Whether a type of the goal is larger than any may be.
        def too_large(tables: SearchTables&, goal: Goal) -> bool can[Abort.Panic]:
            TypeTerms::too_large(&tables.types, goal.term) or (any term in WordTables::entry(&tables.lists, goal.list) where TypeTerms::too_large(&tables.types, term))

        # The list of one type.
        def single(search: mutable RouteSearch&, term: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            terms: i64[1] = [term]
            WordTables::intern(&search.tables.lists, terms[:])

        # Counts a step others nest in, which gives its nesting back when it is done.
        def stepped(cost: mutable SearchCost&) -> void error[PlannerError]:
            raise PlannerError.Exceeded if cost.nested >= cost.most_nested
            try counted(cost)
            cost.nested <- cost.nested + 1

        def answered(search: mutable RouteSearch&, chosen: RuleSelection, goal: Goal, plan: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            search.cost.nested <- search.cost.nested - 1
            WordTables::append(&search.plans.asked, key_of(chosen, goal)[:])
            search.plans.answers.push(plan)
            plan

        def key_of(chosen: RuleSelection, goal: Goal) -> i64[5]:
            [chosen.number, goal.list, goal.term, goal.depth, goal.required]

    public:
        const Given: i64 = -1
        const Mapped: i64 = -2
        # The list without positions, which is also the one without types: the first interned.
        const NoPositions: i64 = 0

        # Counts a step of a request, which may take only so many.
        def counted(cost: mutable SearchCost&) -> void error[PlannerError]:
            raise PlannerError.Exceeded if cost.steps >= cost.most_steps
            cost.steps <- cost.steps + 1

        # The first place of the type in a list, or -1.
        def first_place(list: view[i64], term: i64) -> i64 can[Abort.Panic]:
            (place.i64() if found < 0 and other == term else found for place, other in list.enumerate() with found: i64 = -1)

        def empty(most_steps: i64, most_nested: i64) -> RouteSearch can[Memory.Allocate, Abort.Panic]:
            tables: mutable SearchTables = Closures::empty()
            WordTables::append(&tables.lists, tables.closures.members[0:0])
            RouteSearch{tables: tables, elements: Elements::empty(), plans: PlanTable{nodes: WordTables::empty(), asked: WordTables::empty(), answers: []}, open: OpenSearches::empty(), cost: SearchCost{steps: 0, most_steps: most_steps, nested: 0, most_nested: most_nested}}

        # What a slot asks for: its output from its inputs alone.
        def slot_goal(rules: RuleTable&, search: mutable RouteSearch&, slot: i64, values: view[i64], depth: i64) -> Goal can[Memory.Allocate, Abort.Panic]:
            Goal{list: WordTables::intern(&search.tables.lists, substituted_row(search, &rules.slots.inputs, slot, values)[:]), term: TypeTerms::substituted(&search.tables.types, rules.slots.targets[slot], values), depth: depth, required: NoPositions}

        # The types a rule's variables stand for where it takes the given types and makes the one; or null if it does
        # not, or a variable stays free.
        def called_at(rules: RuleTable&, types: TypeTable&, rule: i64, given: view[i64], term: i64) -> darray[i64]? can[Memory.Allocate, Abort.Panic]:
            return null if given.len.i64() != Rows::size(&rules.inputs, rule)
            values: mutable darray[i64] = [-1 for _ in 0..<Rows::size(&rules.variables, rule)]
            for input, pattern in Rows::row(&rules.inputs, rule).enumerate() |values|:
                return null if not TypeTerms::matches(types, pattern, given[input], values[:])
            return null if not TypeTerms::matches(types, rules.outputs[rule], term, values[:]) or (any value in values where value < 0)
            values

        # The plan that calls a rule on every input of the list in its order.
        def called(search: mutable RouteSearch&, rule: i64, list: i64, slots: view[i64], values: view[i64]) -> i64 can[Memory.Allocate, Abort.Panic]:
            arguments: darray[i64] =
                for place in 0..<WordTables::entry(&search.tables.lists, list).len |search, found: darray[i64] = []| -> found:
                    found.push(taken(search, WordTables::entry(&search.tables.lists, list)[place], place.i64()))
            applied(search, rule, arguments[:], slots, values)

        # The node of the first plan for the goal at its depth, or -1.
        def planned(rules: RuleTable&, search: mutable RouteSearch&, chosen: RuleSelection, goal: Goal) -> i64 error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            return -1 if goal.depth <= 0
            known: i64 = WordTables::find(&search.plans.asked, key_of(chosen, goal)[:])
            if known >= 0:
                search.plans.answers[known]
            else:
                raise PlannerError.Exceeded if too_large(&search.tables, goal)
                try stepped(&search.cost)
                answered(search, chosen, goal, try searched(rules, search, chosen, goal))
