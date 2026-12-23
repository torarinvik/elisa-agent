"""
How many of the rules installed first a type needs at least (THEORY §12). The rules join one by one in installation
order, and each type is taken to be there as soon as they may make it: a rule without variables in its output once the
types it needs are there, one with variables at once for every type of its root, and one whose output is a bare variable
for every type. Sequences count as there from the start. With fewer rules the type is outside their closure, so no
shorter run of them has a route to it (Theorems 12.17 to 12.19).
"""
include "./closures.elisa.inc"

module Arrivals:
    private:
        struct Arrival:
            # Whether each type is there, and how many needed types each rule has got.
            there: mutable darray[bool]
            met: mutable darray[i64]
            # Types that are there whose consumers have not been told yet.
            untold: mutable darray[i64]

        def comes(arrival: mutable Arrival&, term: i64) -> void can[Memory.Allocate, Abort.Panic]:
            return if arrival.there[term]
            arrival.there[term] <- true
            arrival.untold.push(term)

        # Tells the rules that need the new types. Those that have joined, the first `joined`, make their own at once.
        def told(rules: RuleTable&, arrival: mutable Arrival&, chosen: Selection, joined: i64) -> void can[Memory.Allocate, Abort.Panic]:
            while arrival.untold.count > 0 |arrival|:
                term: i64 = arrival.untold.pop()
                while cell >= 0 |arrival, cell: i64 = Chains::start(&rules.index.consumers, term)|:
                    rule: i64 = rules.index.consumers.items[cell]
                    cell <- rules.index.consumers.next[cell]
                    break if rule >= chosen.limit
                    arrival.met[rule] <- arrival.met[rule] + 1
                    comes(arrival, rules.outputs[rule]) if rule < joined and complete(rules, arrival, rule) and Rules::allows(chosen, rule)

        def complete(rules: RuleTable&, arrival: Arrival&, rule: i64) -> bool can[Abort.Panic]:
            arrival.met[rule] == Rows::size(&rules.index.needs, rule)

        # What a rule may make when it joins.
        def joins(rules: RuleTable&, types: TypeTable&, arrival: mutable Arrival&, rule: i64, goal: i64) -> void can[Memory.Allocate, Abort.Panic]:
            output: i64 = rules.outputs[rule]
            if TypeTerms::is_variable(types, output):
                comes(arrival, goal)
            elif TypeTerms::ground(types, output):
                comes(arrival, output) if complete(rules, arrival, rule)
            else:
                comes(arrival, goal) if types.root_of[goal] == types.root_of[output]
                for term in rules.index.consumed |arrival|:
                    comes(arrival, term) if types.root_of[term] == types.root_of[output]

    public:
        # The least number of rules with which the goal may be reached, or all the chosen run has.
        def least_run(rules: RuleTable&, types: TypeTable&, chosen: Selection, given: view[i64], goal: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            return 0 if types.elements[goal] >= 0 or (any term in given where term == goal)
            arrival: mutable Arrival = Arrival{there: [false for _ in 0..<types.spans.count], met: [0 for _ in 0..<Rules::count(rules)], untold: []}
            _ = |arrival|
                for term in given |arrival|:
                    comes(&arrival, term)
                told(rules, &arrival, chosen, 0)
            for rule in 0..<chosen.limit |arrival| -> chosen.limit:
                continue if not Rules::allows(chosen, rule)
                joins(rules, types, &arrival, rule, goal)
                told(rules, &arrival, chosen, rule + 1)
                return rule + 1 if arrival.there[goal]
