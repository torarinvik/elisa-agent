"""
Goals with variables (THEORY §2.2). A rule that leaves variables free gets them from the plans for
its inputs, so its inputs are solved in turn as patterns, and each solution binds more variables
before the next input is tried. Every alternative stays open until a whole solution holds.

A solution of one goal goes to the frame that waits for it, which asks for the next goal or, at the
end, plans the rule's slots. A frame answers whether the search is over. If not, what was bound
since the last choice is taken back and the next alternative tried, so the solutions come in the
order of the search and no more of them are made than are needed.
"""
include "./search.elisa.inc"

# A rule used in a search: where the slots of its variables start, and the types and depth it was tried with.
struct OpenRule:
    rule: i64
    base: i64
    list: i64
    depth: i64

# A plan whose types may still have variables.
enum PartialPlan:
    Finished(plan: i64)
    # The link of its last argument, or -1.
    Applied(open: OpenRule, last: i64)
    Mapped(element: i64, body: i64, source: i64)

# An argument found, and the link of the one before it or -1.
struct ArgumentLink:
    plan: i64
    earlier: i64

enum Frame:
    # Waits for input `place` of a rule whose earlier inputs are solved.
    Argument(open: OpenRule, place: i64, last: i64, parent: i64)
    # Waits for the body of a map.
    Body(element: i64, source: i64, parent: i64)
    # Waits for a rule with a known output, whose bindings met before are in `seen` from `first` on.
    Instance(goal: Goal, first: usize)
    # The same, to list every binding.
    Listing(first: usize)
    # Waits for a sequence whose element, variable slot `slot`, the goal may be mapped over.
    Source(goal: Goal, slot: i64, first: usize, row: i64)
    # The same for a goal with variables.
    OpenSource(goal: Pattern, list: i64, depth: i64, slot: i64, first: usize, row: i64, parent: i64)
    # The same, to list every element.
    ListingSources(slot: i64, first: usize, row: i64)

struct OpenSearch:
    frames: mutable darray[Frame]
    partial: mutable darray[PartialPlan]
    links: mutable darray[ArgumentLink]
    # What the waiting frames have met, those of the innermost last.
    seen: mutable darray[i64]
    # The plan that ended a search.
    found: mutable i64

# How much a search held before an alternative.
struct OpenMark:
    bindings: BindingMark
    frames: usize
    partial: usize
    links: usize

module OpenSearches:
    public:
        def empty() -> OpenSearch can[Memory.Allocate]:
            OpenSearch{frames: [], partial: [], links: [], seen: [], found: -1}

        def marked(search: RouteSearch&) -> OpenMark:
            OpenMark{bindings: Unification::marked(&search.tables.bindings), frames: search.open.frames.count, partial: search.open.partial.count, links: search.open.links.count}

        # Takes back all since the mark unless the search is over.
        def settled(search: mutable RouteSearch&, mark: OpenMark, over: bool) -> bool can[Memory.Allocate, Abort.Panic]:
            if not over:
                Unification::restored(&search.tables.bindings, mark.bindings)
                search.open.frames.resize(mark.frames)
                search.open.partial.resize(mark.partial)
                search.open.links.resize(mark.links)
            over

        # Whether a waiting frame has met the value before.
        def has_met(open: OpenSearch&, first: usize, value: i64) -> bool can[Abort.Panic]:
            any known in open.seen[first:open.seen.count] where known == value

        # The same, but if not, it has now.
        def met(open: mutable OpenSearch&, first: usize, value: i64) -> bool can[Memory.Allocate, Abort.Panic]:
            return true if has_met(open, first, value)
            open.seen.push(value)
            false

extend Planner:
    private:
        def framed(search: mutable RouteSearch&, frame: Frame) -> i64 can[Memory.Allocate, Abort.Panic]:
            search.open.frames.push(frame)
            search.open.frames.count.i64() - 1

        def pending(search: mutable RouteSearch&, plan: PartialPlan) -> i64 can[Memory.Allocate, Abort.Panic]:
            search.open.partial.push(plan)
            search.open.partial.count.i64() - 1

        # Hands every solution of the pattern to the frame, until one ends the search.
        def solves(rules: RuleTable&, search: mutable RouteSearch&, chosen: RuleSelection, pattern: Pattern, list: i64, depth: i64, frame: i64) -> bool error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            return false if depth <= 0
            try stepped(&search.cost)
            over: bool = |search|
                term: i64 = try Unification::closed(&search.tables.types, &search.tables.bindings, pattern)
                if term >= 0:
                    try solved_by_plan(rules, search, chosen, Goal{list: list, term: term, depth: depth, required: NoPositions}, frame)
                else:
                    goal: Pattern = Unification::followed(&search.tables.types, &search.tables.bindings, pattern)
                    (try solved_by_given(rules, search, chosen, goal, list, frame)) or (try solved_by_rules(rules, search, chosen, goal, list, depth, frame)) or (try solved_by_maps(rules, search, chosen, goal, list, depth, frame))
            search.cost.nested <- search.cost.nested - 1
            over

        def solved_by_plan(rules: RuleTable&, search: mutable RouteSearch&, chosen: RuleSelection, goal: Goal, frame: i64) -> bool error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            plan: i64 = try planned(rules, search, chosen, goal)
            plan >= 0 and (try resumes(rules, search, chosen, frame, PartialPlan.Finished(plan)))

        def solved_by_given(rules: RuleTable&, search: mutable RouteSearch&, chosen: RuleSelection, goal: Pattern, list: i64, frame: i64) -> bool error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            terms: darray[i64] = WordTables::entry(&search.tables.lists, list).clone()
            for place, term in terms.enumerate() |search| -> false:
                continue if first_place(terms[:], term) < place.i64()
                mark: OpenMark = OpenSearches::marked(search)
                over: bool = (try Unification::unified(&search.tables.types, &search.tables.bindings, goal, Pattern{term: term, base: 0})) and (try resumes(rules, search, chosen, frame, PartialPlan.Finished(taken(search, term, -1))))
                return true if OpenSearches::settled(search, mark, over)

        def solved_by_rules(rules: RuleTable&, search: mutable RouteSearch&, chosen: RuleSelection, goal: Pattern, list: i64, depth: i64, frame: i64) -> bool error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            for rule in Elements::solvers(rules, &search.tables, chosen, Closures::reached(rules, &search.tables, chosen, list), goal) |search| -> false:
                # At depth one an input has no plan.
                continue if depth == 1 and Rows::size(&rules.inputs, rule) > 0
                mark: OpenMark = OpenSearches::marked(search)
                return true if OpenSearches::settled(search, mark, try solved_by_rule(rules, search, chosen, goal, list, depth, frame, rule))

        def solved_by_rule(rules: RuleTable&, search: mutable RouteSearch&, chosen: RuleSelection, goal: Pattern, list: i64, depth: i64, frame: i64, rule: i64) -> bool error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            open = OpenRule{rule: rule, base: Unification::fresh(&search.tables.bindings, Rows::size(&rules.variables, rule)), list: list, depth: depth}
            return false if not (try Unification::unified(&search.tables.types, &search.tables.bindings, goal, Pattern{term: rules.outputs[rule], base: open.base}))
            (try fillable(rules, search, chosen, open)) and (try inputs_solved(rules, search, chosen, open, 0, -1, frame))

        # False where a slot whose types are all known has no plan (THEORY §2.2).
        def fillable(rules: RuleTable&, search: mutable RouteSearch&, chosen: RuleSelection, open: OpenRule) -> bool error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            first, stop = Rules::slots_of(rules, open.rule)
            for slot in first..<stop |search| -> true:
                target: i64 = try Unification::closed(&search.tables.types, &search.tables.bindings, Pattern{term: rules.slots.targets[slot], base: open.base})
                inputs: darray[i64] = try closed_row(search, &rules.slots.inputs, slot, open.base)
                continue if target < 0 or (any term in inputs where term < 0)
                return false if (try planned(rules, search, chosen, Goal{list: WordTables::intern(&search.tables.lists, inputs[:]), term: target, depth: open.depth - 1, required: NoPositions})) < 0

        # The types a row of terms has become, -1 where a variable is free.
        def closed_row(search: mutable RouteSearch&, rows: NumberRows&, row: i64, base: i64) -> darray[i64] error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            for term in Rows::row(rows, row) |search, terms: darray[i64] = []| -> terms:
                terms <- terms.push(try Unification::closed(&search.tables.types, &search.tables.bindings, Pattern{term: term, base: base}))

        # Solves the rule's inputs from `place` on, then hands the rule to the frame that waits for it.
        def inputs_solved(rules: RuleTable&, search: mutable RouteSearch&, chosen: RuleSelection, open: OpenRule, place: i64, last: i64, parent: i64) -> bool error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            inputs: view[i64] = Rows::row(&rules.inputs, open.rule)
            return try resumes(rules, search, chosen, parent, PartialPlan.Applied(open, last)) if place == inputs.len.i64()
            # Solving this input cannot help a later one whose type is known.
            for term in inputs[place + 1:] |search|:
                known: i64 = try Unification::closed(&search.tables.types, &search.tables.bindings, Pattern{term: term, base: open.base})
                return false if known >= 0 and (try planned(rules, search, chosen, Goal{list: open.list, term: known, depth: open.depth - 1, required: NoPositions})) < 0
            try solves(rules, search, chosen, Pattern{term: inputs[place], base: open.base}, open.list, open.depth - 1, framed(search, Frame.Argument(open, place, last, parent)))

        def solved_by_maps(rules: RuleTable&, search: mutable RouteSearch&, chosen: RuleSelection, goal: Pattern, list: i64, depth: i64, frame: i64) -> bool error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            # At depth one neither a body nor a source has a plan.
            return false if depth <= 1 or TypeTerms::is_variable(&search.tables.types, goal.term) or not TypeTerms::is_sequence(&search.tables.types, goal.term)
            element: Pattern = Unification::argument(&search.tables.types, goal, 0)
            sources: MapSources = map_sources(rules, search, chosen, list)
            return true if try solved_by_listed_maps(rules, search, chosen, element, list, depth, frame, sources)
            return false if not Elements::generic_sequences(rules, chosen)
            return try solved_by_open_maps(rules, search, chosen, element, list, depth, frame, sources.row) if sources.inside < 0
            others: i64 = Elements::others(&search.tables, &search.elements, sources.inside, sources.row)
            for place in 0..<Rows::size(&search.elements.listed, others) |search| -> false:
                return true if try solved_by_map(rules, search, chosen, element, list, depth, frame, sources.inside, Rows::at(&search.elements.listed, others, place))

        def solved_by_listed_maps(rules: RuleTable&, search: mutable RouteSearch&, chosen: RuleSelection, element: Pattern, list: i64, depth: i64, frame: i64, sources: MapSources) -> bool error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            known: i64 = try Unification::closed(&search.tables.types, &search.tables.bindings, element)
            for place in 0..<Rows::size(&search.elements.listed, sources.row) |search| -> false:
                candidate: i64 = Rows::at(&search.elements.listed, sources.row, place)
                continue if known >= 0 and not Closures::comes_from(rules, &search.tables, chosen, known, candidate)
                return true if try solved_by_map(rules, search, chosen, element, list, depth, frame, sources.inside, candidate)

        def solved_by_open_maps(rules: RuleTable&, search: mutable RouteSearch&, chosen: RuleSelection, element: Pattern, list: i64, depth: i64, frame: i64, row: i64) -> bool error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            first: usize = search.open.seen.count
            over: bool = |search|
                slot: i64 = Unification::fresh(&search.tables.bindings, 1)
                try sources_solved(rules, search, chosen, list, depth, slot, framed(search, Frame.OpenSource(element, list, depth, slot, first, row, frame)))
            forgotten(search, first, over)

        # The answer, with what a frame had met from `first` on given up.
        def forgotten(search: mutable RouteSearch&, first: usize, over: bool) -> bool can[Memory.Allocate, Abort.Panic]:
            search.open.seen.resize(first)
            over

        # Hands the frame every sequence with a plan, its element bound to the slot.
        def sources_solved(rules: RuleTable&, search: mutable RouteSearch&, chosen: RuleSelection, list: i64, depth: i64, slot: i64, frame: i64) -> bool error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            sequence: i64 = TypeTerms::sequence_of(&search.tables.types, TypeTerms::variable(&search.tables.types, 0))
            try solves(rules, search, chosen, Pattern{term: sequence, base: slot}, list, depth - 1, frame)

        def solved_by_map(rules: RuleTable&, search: mutable RouteSearch&, chosen: RuleSelection, element: Pattern, list: i64, depth: i64, frame: i64, inside: i64, candidate: i64) -> bool error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            return false if not Elements::possible(&search.tables, inside, candidate)
            return false if not Elements::derivable(rules, &search.tables, chosen, single(search, candidate), element)
            source: i64 = try planned(rules, search, chosen, Goal{list: list, term: TypeTerms::sequence_of(&search.tables.types, candidate), depth: depth - 1, required: NoPositions})
            return false if source < 0
            mark: OpenMark = OpenSearches::marked(search)
            OpenSearches::settled(search, mark, try solves(rules, search, chosen, element, single(search, candidate), depth - 1, framed(search, Frame.Body(candidate, source, frame))))

        # Gives a solution to the frame that waited for it.
        def resumes(rules: RuleTable&, search: mutable RouteSearch&, chosen: RuleSelection, frame: i64, solution: PartialPlan) -> bool error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            match search.open.frames[frame]:
                Frame.Argument(open, place, last, parent):
                    search.open.links.push(ArgumentLink{plan: pending(search, solution), earlier: last})
                    try inputs_solved(rules, search, chosen, open, place + 1, search.open.links.count.i64() - 1, parent)
                Frame.Body(element, source, parent):
                    try resumes(rules, search, chosen, parent, PartialPlan.Mapped(element, pending(search, solution), source))
                Frame.Instance(goal, first):
                    try instance_solved(rules, search, chosen, goal, first, solution)
                Frame.Listing(first):
                    _ = try new_instance(rules, search, chosen, first, solution)
                    false
                Frame.Source(goal, slot, first, row):
                    search.open.found <- |search|
                        candidate: i64 = try new_source(search, slot, first, row)
                        return false if candidate < 0
                        try by_map(rules, search, chosen, goal, -1, candidate)
                    search.open.found >= 0
                Frame.OpenSource(goal, list, depth, slot, first, row, parent):
                    candidate: i64 = try new_source(search, slot, first, row)
                    candidate >= 0 and (try solved_by_map(rules, search, chosen, goal, list, depth, parent, -1, candidate))
                Frame.ListingSources(slot, first, row):
                    _ = try new_source(search, slot, first, row)
                    false

        # The element bound to the slot, unless a variable is free in it or it was tried before: then -1.
        def new_source(search: mutable RouteSearch&, slot: i64, first: usize, row: i64) -> i64 error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            element: i64 = try Unification::closed(&search.tables.types, &search.tables.bindings, Pattern{term: TypeTerms::variable(&search.tables.types, 0), base: slot})
            return -1 if element < 0 or (any known in Rows::row(&search.elements.listed, row) where known == element)
            -1 if OpenSearches::met(&search.open, first, element) else element

        # What a solution of a rule's inputs binds its variables to, and its arguments' plans.
        struct SolvedRule:
            rule: i64
            values: darray[i64]
            arguments: darray[i64]

        # The rule a solution applies, or null where it leaves a variable free, an argument has no plan after all or
        # an earlier solution bound the same.
        def new_instance(rules: RuleTable&, search: mutable RouteSearch&, chosen: RuleSelection, first: usize, solution: PartialPlan) -> SolvedRule? error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            match solution:
                PartialPlan.Applied(open, last):
                    values: darray[i64] = try bound_values(rules, search, open)
                    return null if any value in values where value < 0
                    return null if OpenSearches::has_met(&search.open, first, WordTables::intern(&search.tables.lists, values[:]))
                    arguments: darray[i64] = get (try closed_arguments(rules, search, chosen, last)) else return null
                    _ = OpenSearches::met(&search.open, first, WordTables::intern(&search.tables.lists, values[:]))
                    SolvedRule{rule: open.rule, values: values, arguments: arguments}
                _:
                    null

        def bound_values(rules: RuleTable&, search: mutable RouteSearch&, open: OpenRule) -> darray[i64] error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            for place in 0..<Rows::size(&rules.variables, open.rule) |search, values: darray[i64] = []| -> values:
                values <- values.push(try Unification::closed(&search.tables.types, &search.tables.bindings, Pattern{term: TypeTerms::variable(&search.tables.types, place), base: open.base}))

        # The plans of a rule's arguments in order, or null where one has none.
        def closed_arguments(rules: RuleTable&, search: mutable RouteSearch&, chosen: RuleSelection, last: i64) -> darray[i64]? error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            while link >= 0 |search, link: i64 = last, plans: darray[i64] = []| -> [plans[plans.count - 1 - index] for index in 0..<plans.count]:
                plans.push(try closed_plan(rules, search, chosen, search.open.links[link].plan))
                return null if plans[plans.count - 1] < 0
                link <- search.open.links[link].earlier

        # The plan a partial one became, its slots planned; or -1.
        def closed_plan(rules: RuleTable&, search: mutable RouteSearch&, chosen: RuleSelection, partial: i64) -> i64 error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            match search.open.partial[partial]:
                PartialPlan.Finished(plan):
                    plan
                PartialPlan.Mapped(element, body, source):
                    inner: i64 = try closed_plan(rules, search, chosen, body)
                    mapped(search, element, inner, source) if inner >= 0 else -1
                PartialPlan.Applied(open, last):
                    values: darray[i64] = try bound_values(rules, search, open)
                    return -1 if any value in values where value < 0
                    try closed_rule(rules, search, chosen, open, last, values[:])

        def closed_rule(rules: RuleTable&, search: mutable RouteSearch&, chosen: RuleSelection, open: OpenRule, last: i64, values: view[i64]) -> i64 error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            region repeated_scope:
                inputs: darray[i64] = substituted_row(search, &rules.inputs, open.rule, values)
                goal = Goal{list: open.list, term: rules.outputs[open.rule], depth: open.depth, required: NoPositions}
                # A rule its output determines has the same obligations wherever it is used.
                return try instance(rules, search, chosen, goal, open.rule, inputs[:], values) if not rules.free[open.rule] and positions_to_use(search, goal, inputs[:]).count > 0
            arguments: darray[i64] = get (try closed_arguments(rules, search, chosen, last)) else return -1
            slots: darray[i64] = get (try slot_plans(rules, search, chosen, open.rule, values, open.depth)) else return -1
            applied(search, open.rule, arguments[:], slots[:], values)

        # Ends the search with the rule applied if its slots have plans, and its arguments use what they must.
        def instance_solved(rules: RuleTable&, search: mutable RouteSearch&, chosen: RuleSelection, goal: Goal, first: usize, solution: PartialPlan) -> bool error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            search.open.found <- |search|
                solved: SolvedRule = get (try new_instance(rules, search, chosen, first, solution)) else return false
                arguments: darray[i64] = get (try instance_arguments(rules, search, chosen, goal, solved)) else return false
                slots: darray[i64] = get (try slot_plans(rules, search, chosen, solved.rule, solved.values[:], goal.depth)) else return false
                applied(search, solved.rule, arguments[:], slots[:], solved.values[:])
            true

        # The arguments' plans of a solution, planned anew where they must use required inputs, or null.
        def instance_arguments(rules: RuleTable&, search: mutable RouteSearch&, chosen: RuleSelection, goal: Goal, solved: SolvedRule) -> darray[i64]? error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            return solved.arguments if goal.required == NoPositions
            try argument_plans(rules, search, chosen, goal, substituted_row(search, &rules.inputs, solved.rule, solved.values[:])[:])

        # Solves the inputs of a rule whose output's variables have the given values, for a frame.
        def rule_solved(rules: RuleTable&, search: mutable RouteSearch&, chosen: RuleSelection, goal: Goal, rule: i64, values: view[i64], frame: Frame) -> bool error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            open = OpenRule{rule: rule, base: Unification::fresh(&search.tables.bindings, values.len.i64()), list: goal.list, depth: goal.depth}
            for place, value in values.enumerate() |search|:
                continue if value < 0
                own: Pattern = Pattern{term: TypeTerms::variable(&search.tables.types, place.i64()), base: open.base}
                _ = try Unification::unified(&search.tables.types, &search.tables.bindings, own, Pattern{term: value, base: 0})
            (try fillable(rules, search, chosen, open)) and (try inputs_solved(rules, search, chosen, open, 0, -1, framed(search, frame)))

        # The plan that ended a search begun at the mark, or -1.
        def concluded(search: mutable RouteSearch&, mark: OpenMark, first: usize, over: bool) -> i64 can[Memory.Allocate, Abort.Panic]:
            _ = OpenSearches::settled(search, mark, false)
            search.open.seen.resize(first)
            search.open.found if over else -1

        # A rule with free variables for a known goal.
        def by_free_rule(rules: RuleTable&, search: mutable RouteSearch&, chosen: RuleSelection, goal: Goal, rule: i64, values: view[i64]) -> i64 error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            mark: OpenMark = OpenSearches::marked(search)
            first: usize = search.open.seen.count
            concluded(search, mark, first, try rule_solved(rules, search, chosen, goal, rule, values, Frame.Instance(goal, first)))

        # A map over a sequence that a rule with variables in its output makes, where those may be of any type.
        def by_generic_sequences(rules: RuleTable&, search: mutable RouteSearch&, chosen: RuleSelection, goal: Goal, row: i64) -> i64 error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            mark: OpenMark = OpenSearches::marked(search)
            first: usize = search.open.seen.count
            slot: i64 = Unification::fresh(&search.tables.bindings, 1)
            concluded(search, mark, first, try sources_solved(rules, search, chosen, goal.list, goal.depth, slot, framed(search, Frame.Source(goal, slot, first, row))))
