"""
What type a plan makes that somebody else wrote (`NCA.infer`, `lean/NCA/Types/Check.lean`): one exactly for the well-typed
plans of a library. What fills a slot is checked from the slot's inputs alone, as in `NCA.HTyped`, and so is the body of a map
from an element.

A plan is a row of words for each of its nodes, each after those that it is made of, and the last is the plan. The words are
those of a `PlanTable`, with the places of rows where that has the numbers of nodes. A part that several others share is
checked once for each list of types that it starts from.
"""
include "./search.elisa.inc"

module PlanTypes:
    private:
        # The nodes to check, each with the number of the list it starts from, and those of each node.
        struct ScopedNodes:
            pairs: mutable WordTable
            by_node: mutable ChainTable

        # Whether the words of a row make a node: parts that come before it, a rule and types that there are.
        def reads(rules: RuleTable&, types: TypeTable&, plan: NumberRows&, node: i64) -> bool can[Abort.Panic]:
            words: view[i64] = Rows::row(plan, node)
            return false if words.len == 0
            if words[0] == Planner::Given:
                words.len == 3 and known(types, words[1])
            elif words[0] == Planner::Mapped:
                words.len == 4 and known(types, words[1]) and (all part in words[2:] where part >= 0 and part < node)
            elif words[0] < 0 or words[0] >= Rules::count(rules):
                false
            else:
                parts: usize = parts_of(rules, words[0])
                words.len == 1 + parts + Rows::size(&rules.variables, words[0]).usize() and (all part in words[1:1 + parts] where part >= 0 and part < node) and (all value in words[1 + parts:] where known(types, value))

        def known(types: TypeTable&, term: i64) -> bool can[Abort.Panic]:
            term >= 0 and term < types.spans.count.i64() and TypeTerms::ground(types, term)

        # How many arguments and slots a rule has.
        def parts_of(rules: RuleTable&, rule: i64) -> usize can[Abort.Panic]:
            first, stop = Rules::slots_of(rules, rule)
            (Rows::size(&rules.inputs, rule) + stop - first).usize()

        # Which words of a node name types.
        def typed(rules: RuleTable&, row: view[i64]) -> (first: usize, last: usize) error[PlannerError] can[Abort.Panic]:
            return (1, 2) if row[0] == Planner::Given or row[0] == Planner::Mapped
            raise PlannerError.Unknown if row[0] < 0 or row[0] >= Rules::count(rules)
            first: usize = 1 + parts_of(rules, row[0])
            (first, first + Rows::size(&rules.variables, row[0]).usize())

        # The list of one type alone.
        def alone(search: mutable RouteSearch&, term: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            words: i64[1] = [term]
            WordTables::intern(&search.tables.lists, words[:])

        def meet(scoped: mutable ScopedNodes&, node: i64, list: i64) -> void can[Memory.Allocate, Abort.Panic]:
            words: i64[2] = [node, list]
            if WordTables::find(&scoped.pairs, words[:]) < 0:
                pair: i64 = WordTables::intern(&scoped.pairs, words[:])
                Chains::add(&scoped.by_node, node, pair)

        # Meets the parts of a node, each with the list that it starts from.
        def meet_parts(rules: RuleTable&, search: mutable RouteSearch&, plan: NumberRows&, scoped: mutable ScopedNodes&, node: i64, list: i64) -> void can[Memory.Allocate, Abort.Panic]:
            words: view[i64] = Rows::row(plan, node)
            if words[0] == Planner::Mapped:
                meet(scoped, words[2], alone(search, words[1]))
                meet(scoped, words[3], list)
            elif words[0] != Planner::Given:
                inputs: usize = Rows::size(&rules.inputs, words[0]).usize()
                first, stop = Rules::slots_of(rules, words[0])
                for part in words[1:1 + inputs] |scoped|:
                    meet(scoped, part, list)
                for slot in first..<stop |search, scoped|:
                    meet(scoped, words[1 + inputs + (slot - first).usize()], Planner::slot_goal(rules, search, slot, words[1 + parts_of(rules, words[0]):], 0).list)

        # The type that was found for a node from a list.
        def found(scoped: ScopedNodes&, made: view[i64], node: i64, list: i64) -> i64 can[Abort.Panic]:
            words: i64[2] = [node, list]
            made[WordTables::find(&scoped.pairs, words[:])]

        def given_type(list: view[i64], term: i64, place: i64) -> i64 can[Abort.Panic]:
            if place < 0:
                term if (any listed in list where listed == term) else -1
            else:
                term if place < list.len.i64() and list[place] == term else -1

        # A type, or -1 for one that is larger than any may be.
        def bounded(types: TypeTable&, term: i64) -> i64 can[Abort.Panic]:
            -1 if TypeTerms::too_large(types, term) else term

        def mapped_type(search: mutable RouteSearch&, element: i64, body: i64, source: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            return -1 if body < 0 or source != TypeTerms::sequence_of(&search.tables.types, element)
            bounded(&search.tables.types, TypeTerms::sequence_of(&search.tables.types, body))

        # The output of a rule's instance, or -1 where a part has another type than it takes.
        def applied_type(rules: RuleTable&, search: mutable RouteSearch&, scoped: ScopedNodes&, made: view[i64], words: view[i64], list: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            values: view[i64] = words[1 + parts_of(rules, words[0]):]
            for place, input in Rows::row(&rules.inputs, words[0]).enumerate() |search|:
                return -1 if found(scoped, made, words[1 + place], list) != TypeTerms::substituted(&search.tables.types, input, values)
            first, stop = Rules::slots_of(rules, words[0])
            for slot in first..<stop |search|:
                goal: Goal = Planner::slot_goal(rules, search, slot, values, 0)
                filling: i64 = words[1 + (Rows::size(&rules.inputs, words[0]) + slot - first).usize()]
                return -1 if found(scoped, made, filling, goal.list) != goal.term
            bounded(&search.tables.types, TypeTerms::substituted(&search.tables.types, rules.outputs[words[0]], values))

        # The type a node makes from a list, once its parts have theirs, or -1.
        def type_of(rules: RuleTable&, search: mutable RouteSearch&, plan: NumberRows&, scoped: ScopedNodes&, made: view[i64], node: i64, list: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            words: view[i64] = Rows::row(plan, node)
            if words[0] == Planner::Given:
                given_type(WordTables::entry(&search.tables.lists, list), words[1], words[2])
            elif words[0] == Planner::Mapped:
                inside: i64 = alone(search, words[1])
                mapped_type(search, words[1], found(scoped, made, words[2], inside), found(scoped, made, words[3], list))
            else:
                applied_type(rules, search, scoped, made, words, list)

        # Every node of a plan with each list that it is used from.
        def scoped_nodes(rules: RuleTable&, search: mutable RouteSearch&, plan: NumberRows&, list: i64) -> ScopedNodes can[Memory.Allocate, Abort.Panic]:
            scoped: mutable ScopedNodes = ScopedNodes{pairs: WordTables::empty(), by_node: Chains::empty()}
            _ = |scoped|
                meet(&scoped, plan.ends.count.i64() - 1, list)
            while next < WordTables::count(&scoped.pairs) |search, scoped, next: i64 = 0| -> scoped:
                _ = |search, scoped|
                    node: i64 = WordTables::entry(&scoped.pairs, next)[0]
                    start: i64 = WordTables::entry(&scoped.pairs, next)[1]
                    meet_parts(rules, search, plan, &scoped, node, start)
                next <- next + 1

    public:
        # The rows of a plan that names types by their places in `terms`. Row r of it ends before word `ends[r]`.
        def read(rules: RuleTable&, terms: view[i64], words: view[i64], ends: view[i64]) -> NumberRows error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            for stop in ends |start: i64 = 0, plan: NumberRows = Rows::empty()| -> plan:
                raise PlannerError.Unknown if stop <= start or stop > words.len.i64()
                _ = |plan|
                    row: view[i64] = words[start:stop]
                    first, last = try typed(rules, row)
                    raise PlannerError.Unknown if last > row.len or (any place in row[first:last] where place < 0 or place >= terms.len.i64())
                    named: darray[i64] = [terms[word] if place >= first and place < last else word for place, word in row.enumerate()]
                    Rows::add(&plan, named[:])
                start <- stop

        # The type that a plan makes from the types of a list, or -1 where some part of it does not fit.
        def made_by(rules: RuleTable&, search: mutable RouteSearch&, plan: NumberRows&, list: i64) -> i64 error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            raise PlannerError.Unknown if plan.ends.count == 0 or (any node in 0..<plan.ends.count.i64() where not reads(rules, &search.tables.types, plan, node))
            made: darray[i64] = |search|
                scoped: ScopedNodes = scoped_nodes(rules, search, plan, list)
                for node in 0..<plan.ends.count.i64() |search, made: darray[i64] = [-1 for _ in 0..<WordTables::count(&scoped.pairs)]| -> made:
                    made <- |search|
                        while cell >= 0 |search, made, cell: i64 = Chains::start(&scoped.by_node, node)| -> made:
                            _ = |search, made|
                                pair: i64 = scoped.by_node.items[cell]
                                made[pair] <- type_of(rules, search, plan, &scoped, made[:], node, WordTables::entry(&scoped.pairs, pair)[1])
                            cell <- scoped.by_node.next[cell]
            made[0]
