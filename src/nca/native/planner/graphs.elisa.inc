"""
Every way to meet a request, worked out once so that it can be priced many times (THEORY §13).

A node is a goal at a depth. Each way to meet it is to take an input, to apply a rule or to map over a sequence, with a
node for every part, in the order of the search. A node comes after those its ways use, so going through them in order
once prices them all. Ways with a part that nothing makes are left out.

Some inputs may be optional, which only the list the request starts from has. A goal that such an input meets keeps its
other ways too, for when that input is missing.
"""
include "./patterns.elisa.inc"

# How a goal is met. `kind` is `Planner::Given`, `Planner::Mapped` or a rule. `detail` is the plan that takes the input, the
# element's type, or the list of the types that the rule's variables stand for. `input` is the place among the optional
# inputs of one that may be missing, or -1.
struct Way:
    kind: i64
    detail: i64
    input: i64

# Way w has the nodes of row w: a rule's slots and then its arguments, or a map's body and its source.
struct WayRows:
    ways: mutable darray[Way]
    parts: mutable NumberRows

struct WayGraph:
    # Goals asked, as their selection, list, type, depth, required list and list of optional places.
    asked: mutable WordTable
    # The ways of node n end at `ends[n]`, and `varies[n]` tells whether an optional input may change them.
    ends: mutable darray[i64]
    varies: mutable darray[bool]
    rows: mutable WayRows
    # For a node, the row of `orders` with it and all it is made of, in order.
    starts: mutable NumberMap
    orders: mutable NumberRows

module WayGraphs:
    private:
        # The parts of all ways of a node.
        def parts_of[@graph](graph: WayGraph& @graph, node: i64) -> view[i64] @graph can[Abort.Panic]:
            first, stop = ways_of(graph, node)
            graph.rows.parts.values[Rows::start(&graph.rows.parts, first):Rows::start(&graph.rows.parts, stop)]

        # The node and all it is made of.
        def reached(graph: WayGraph&, root: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            met: mutable NumberMap = NumberMaps::empty()
            NumberMaps::put(&met, root, 0)
            while next < found.count |met, found: darray[i64] = [root], next: usize = 0| -> Closures::ascending(found[:]):
                for part in parts_of(graph, found[next]) |met, found|:
                    continue if NumberMaps::holds(&met, part)
                    NumberMaps::put(&met, part, 0)
                    found.push(part)
                next <- next + 1

    public:
        def no_ways() -> WayRows can[Memory.Allocate]:
            WayRows{ways: [], parts: Rows::empty()}

        def empty() -> WayGraph can[Memory.Allocate]:
            WayGraph{asked: WordTables::empty(), ends: [], varies: [], rows: no_ways(), starts: NumberMaps::empty(), orders: Rows::empty()}

        # How many words it holds.
        def held(graph: WayGraph&) -> usize:
            graph.asked.words.count + 3 * graph.rows.ways.count + graph.rows.parts.values.count + graph.orders.values.count

        # The first of the numbers of a node's ways, and the number after its last.
        def ways_of(graph: WayGraph&, node: i64) -> (first: i64, stop: i64) can[Abort.Panic]:
            requires node >= 0
            (graph.ends[node - 1] if node > 0 else 0, graph.ends[node])

        def has_way(graph: WayGraph&, node: i64) -> bool can[Abort.Panic]:
            return false if node < 0
            first, stop = ways_of(graph, node)
            first < stop

        def add(rows: mutable WayRows&, way: Way, parts: view[i64]) -> void can[Memory.Allocate, Abort.Panic]:
            rows.ways.push(way)
            Rows::add(&rows.parts, parts)

        # Adds the node with these ways and gives its number.
        def added(graph: mutable WayGraph&, key: view[i64], found: WayRows&) -> i64 can[Memory.Allocate, Abort.Panic]:
            graph.varies.push((any way in found.ways where way.input >= 0) or (any part in found.parts.values where graph.varies[part]))
            for index, way in found.ways.enumerate() |graph|:
                add(&graph.rows, way, Rows::row(&found.parts, index.i64()))
            graph.ends.push(graph.rows.ways.count.i64())
            WordTables::append(&graph.asked, key)
            graph.ends.count.i64() - 1

        # The row of `orders` that starts from the node.
        def order(graph: mutable WayGraph&, root: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            if not NumberMaps::holds(&graph.starts, root):
                NumberMaps::put(&graph.starts, root, graph.orders.ends.count.i64())
                Rows::add(&graph.orders, reached(graph, root)[:])
            NumberMaps::found(&graph.starts, root, -1)

extend Planner:
    private:
        # The values of its variables a rule may be used at for the goal, each a list of types, in the order of the search.
        def usable_values(rules: RuleTable&, search: mutable RouteSearch&, chosen: RuleSelection, goal: Goal, rule: i64) -> darray[i64] error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            values: mutable darray[i64] = [-1 for _ in 0..<Rows::size(&rules.variables, rule)]
            return [] if not TypeTerms::matches(&search.tables.types, rules.outputs[rule], goal.term, values[:])
            return [] if not promising(rules, search, chosen, goal, Closures::reached(rules, &search.tables, chosen, goal.list), rule, substituted_row(search, &rules.inputs, rule, values[:])[:])
            return [WordTables::intern(&search.tables.lists, values[:])] if not rules.free[rule]
            mark: OpenMark = OpenSearches::marked(search)
            first: usize = search.open.seen.count
            listed(search, mark, first, try rule_solved(rules, search, chosen, goal, rule, values[:], Frame.Listing(first)))

        # What a listing frame met from `first` on, once its search is done.
        def listed(search: mutable RouteSearch&, mark: OpenMark, first: usize, over: bool) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            met: darray[i64] = search.open.seen[first:search.open.seen.count].clone()
            _ = concluded(search, mark, first, over)
            met

        # The elements of the sequences a map from the goal's list may run over.
        def map_elements(rules: RuleTable&, search: mutable RouteSearch&, chosen: RuleSelection, goal: Goal) -> darray[i64] error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            sources: MapSources = map_sources(rules, search, chosen, goal.list)
            more: darray[i64] = |search|
                if not Elements::generic_sequences(rules, chosen):
                    []
                elif sources.inside >= 0:
                    others: i64 = Elements::others(&search.tables, &search.elements, sources.inside, sources.row)
                    Rows::row(&search.elements.listed, others).clone()
                else:
                    try open_elements(rules, search, chosen, goal, sources.row)
            for element in more |found: darray[i64] = Rows::row(&search.elements.listed, sources.row).clone()| -> found:
                found <- found.push(element)

        def open_elements(rules: RuleTable&, search: mutable RouteSearch&, chosen: RuleSelection, goal: Goal, row: i64) -> darray[i64] error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            mark: OpenMark = OpenSearches::marked(search)
            first: usize = search.open.seen.count
            slot: i64 = Unification::fresh(&search.tables.bindings, 1)
            listed(search, mark, first, try sources_solved(rules, search, chosen, goal.list, goal.depth, slot, framed(search, Frame.ListingSources(slot, first, row))))

        # Adds the inputs that meet the goal: the first alone where one is always there, which this tells, or else every
        # optional one.
        def met_by_input(search: mutable RouteSearch&, goal: Goal, optional: i64, kept: mutable WayRows&) -> bool can[Memory.Allocate, Abort.Panic]:
            plan: i64 = given(search, goal)
            return false if plan < 0
            nothing: i64[1] = [0]
            places: view[i64] = WordTables::entry(&search.tables.lists, optional if goal.required == NoPositions else NoPositions)
            list: view[i64] = WordTables::entry(&search.tables.lists, goal.list)
            if places.len == 0 or (any place in 0..<list.len.i64() where list[place] == goal.term and first_place(places, place) < 0):
                WayGraphs::add(kept, Way{kind: Given, detail: plan, input: -1}, nothing[0:0])
                true
            else:
                for input, place in places.enumerate() |kept| -> false:
                    WayGraphs::add(kept, Way{kind: Given, detail: plan, input: input.i64()}, nothing[0:0]) if list[place] == goal.term

        # The nodes of a rule's slots, or null where one has no way.
        def slot_nodes(rules: RuleTable&, search: mutable RouteSearch&, graph: mutable WayGraph&, chosen: RuleSelection, rule: i64, values: view[i64], depth: i64) -> darray[i64]? error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            first, stop = Rules::slots_of(rules, rule)
            for slot in first..<stop |search, graph, nodes: darray[i64] = []| -> nodes:
                node: i64 = try node_of(rules, search, graph, chosen, slot_goal(rules, search, slot, values, depth), NoPositions)
                return null if not WayGraphs::has_way(graph, node)
                nodes.push(node)

        # `slots` with the nodes of a rule's arguments, or null where one has no way.
        def argument_nodes(rules: RuleTable&, search: mutable RouteSearch&, graph: mutable WayGraph&, chosen: RuleSelection, goal: Goal, optional: i64, inputs: view[i64], positions: view[i64], walk: AssignmentWalk&, slots: view[i64]) -> darray[i64]? error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            for argument, term in inputs.enumerate() |search, graph, nodes: darray[i64] = slots.clone()| -> nodes:
                node: i64 = try node_of(rules, search, graph, chosen, Goal{list: goal.list, term: term, depth: goal.depth - 1, required: shared(search, positions, walk, argument.i64())}, optional)
                return null if not WayGraphs::has_way(graph, node)
                nodes.push(node)

        # Adds the ways that end in the rule at the types of list `values`.
        def met_by_rule(rules: RuleTable&, search: mutable RouteSearch&, graph: mutable WayGraph&, chosen: RuleSelection, goal: Goal, optional: i64, rule: i64, values: i64, kept: mutable WayRows&) -> void error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            slots, inputs = |search, graph|
                types: darray[i64] = WordTables::entry(&search.tables.lists, values).clone()
                nodes: darray[i64] = get (try slot_nodes(rules, search, graph, chosen, rule, types[:], goal.depth - 1)) else return
                (nodes, substituted_row(search, &rules.inputs, rule, types[:]))
            positions: darray[i64] = WordTables::entry(&search.tables.lists, goal.required).clone()
            walk: mutable AssignmentWalk = Sharing::begun(positions.count, inputs.count.i64())
            while Sharing::advances(&walk) |search, graph, walk, kept|:
                try counted(&search.cost)
                parts: darray[i64] = get (try argument_nodes(rules, search, graph, chosen, goal, optional, inputs[:], positions[:], &walk, slots[:])) else continue
                WayGraphs::add(kept, Way{kind: rule, detail: values, input: -1}, parts[:])

        def met_by_rules(rules: RuleTable&, search: mutable RouteSearch&, graph: mutable WayGraph&, chosen: RuleSelection, goal: Goal, optional: i64, kept: mutable WayRows&) -> void error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            at: mutable RuleCursor = cursor(rules, &search.tables.types, goal.term)
            while rule >= 0 |search, graph, at, kept, rule: i64 = next_rule(rules, chosen, &at)|:
                for values in try usable_values(rules, search, chosen, goal, rule) |search, graph, kept|:
                    try met_by_rule(rules, search, graph, chosen, goal, optional, rule, values, kept)
                rule <- next_rule(rules, chosen, &at)

        # Adds the maps over sequences of the elements from the goal's list.
        def met_by_maps(rules: RuleTable&, search: mutable RouteSearch&, graph: mutable WayGraph&, chosen: RuleSelection, goal: Goal, optional: i64, kept: mutable WayRows&) -> void error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            for element in try map_elements(rules, search, chosen, goal) |search, graph, kept|:
                try counted(&search.cost)
                body: i64 = try node_of(rules, search, graph, chosen, Goal{list: single(search, element), term: search.tables.types.elements[goal.term], depth: goal.depth - 1, required: NoPositions}, NoPositions)
                if WayGraphs::has_way(graph, body):
                    source: i64 = try node_of(rules, search, graph, chosen, Goal{list: goal.list, term: TypeTerms::sequence_of(&search.tables.types, element), depth: goal.depth - 1, required: goal.required}, optional)
                    parts: i64[2] = [body, source]
                    WayGraphs::add(kept, Way{kind: Mapped, detail: element, input: -1}, parts[:]) if WayGraphs::has_way(graph, source)

        def meet(rules: RuleTable&, search: mutable RouteSearch&, graph: mutable WayGraph&, chosen: RuleSelection, goal: Goal, optional: i64, kept: mutable WayRows&) -> void error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            return if met_by_input(search, goal, optional, kept)
            try met_by_rules(rules, search, graph, chosen, goal, optional, kept)
            return if search.tables.types.elements[goal.term] < 0
            try met_by_maps(rules, search, graph, chosen, goal, optional, kept)

    public:
        # The node of the goal, or -1 at depth 0. `optional` is the list of the places of the inputs that may be missing.
        def node_of(rules: RuleTable&, search: mutable RouteSearch&, graph: mutable WayGraph&, chosen: RuleSelection, goal: Goal, optional: i64) -> i64 error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            return -1 if goal.depth <= 0
            key: i64[6] = [chosen.number, goal.list, goal.term, goal.depth, goal.required, optional]
            node: i64 = WordTables::find(&graph.asked, key[:])
            if node >= 0:
                node
            else:
                raise PlannerError.Exceeded if too_large(&search.tables, goal)
                try stepped(&search.cost)
                found: mutable WayRows = WayGraphs::no_ways()
                _ = |search, graph, found|
                    try meet(rules, search, graph, chosen, goal, optional, &found)
                search.cost.nested <- search.cost.nested - 1
                WayGraphs::added(graph, key[:], &found)
