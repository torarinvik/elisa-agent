"""What plans are made of, for those who are told of them."""
include "./search.elisa.inc"

module PlanNodes:
    private:
        # `found` with those of the nodes that are new to it. -1 is none.
        def joined(found: mutable darray[i64], met: mutable NumberMap&, nodes: view[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for node in nodes |found, met| -> found:
                continue if node < 0 or NumberMaps::holds(met, node)
                NumberMaps::put(met, node, 0)
                found.push(node)

        # The nodes a plan's node is made of.
        def inner[@plans](rules: RuleTable&, plans: PlanTable& @plans, node: i64) -> view[i64] @plans can[Abort.Panic]:
            words: view[i64] = WordTables::entry(&plans.nodes, node)
            if words[0] == Planner::Given:
                words[0:0]
            elif words[0] == Planner::Mapped:
                words[2:4]
            else:
                first, stop = Rules::slots_of(rules, words[0])
                words[1:(1 + Rows::size(&rules.inputs, words[0]) + stop - first)]

    public:
        # The nodes of the plans, each once, so that a node comes after those it is made of.
        def parts(rules: RuleTable&, plans: PlanTable&, wanted: view[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            met: mutable NumberMap = NumberMaps::empty()
            while next < found.count |met, found: darray[i64] = joined([], &met, wanted), next: usize = 0| -> Closures::ascending(found[:]):
                found <- joined(found, &met, inner(rules, plans, found[next]))
                next <- next + 1

        # The rules that a plan calls, each once.
        def called(rules: RuleTable&, plans: PlanTable&, plan: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            calls: darray[i64] =
                kinds: darray[i64] =
                    wanted: i64[1] = [plan]
                    [WordTables::entry(&plans.nodes, node)[0] for node in parts(rules, plans, wanted[:])]
                # What is no rule, `Given` or `Mapped`, is below nought.
                Closures::ascending([kind for kind in kinds if kind >= 0][:])
            [rule for place, rule in calls.enumerate() if place == 0 or calls[place - 1] != rule]

        # For each node of the plans, one after those it is made of, its number, how many words it has and these.
        def described(rules: RuleTable&, plans: PlanTable&, wanted: view[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for node in parts(rules, plans, wanted) |words: darray[i64] = []| -> words:
                own: view[i64] = WordTables::entry(&plans.nodes, node)
                words.extend([node, own.len.i64()])
                words.extend(own)
