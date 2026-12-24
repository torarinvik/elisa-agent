"""
What a plan may map over, and which rules can solve a goal with variables (THEORY §2, §2.2). A map
needs a sequence, so it runs over the elements of the sequences at hand, then of those that rules
make, then of those that rules with variables in their output make (Theorems 12.17 and 12.20).
"""
include "./closures.elisa.inc"

struct ElementTable:
    # For a closure, the closure of the elements of its sequences, or -1 where they may be of any type.
    inside: mutable NumberMap
    # For a closure, the row of the elements to map over that need no rule with variables in its output.
    rows: mutable NumberMap
    # For such a row, the one of the other elements.
    others: mutable NumberMap
    listed: mutable NumberRows

module Elements:
    private:
        # The number of the root of every sequence type, the first one interned.
        const SequenceRoot: i64 = 0

        # The elements of the sequence types among `list` and among the outputs of the chosen rules, each once.
        def direct(rules: RuleTable&, tables: SearchTables&, chosen: RuleSelection, list: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            given: mutable darray[i64] =
                for term in WordTables::entry(&tables.lists, list) |found: darray[i64] = []| -> found:
                    found <- with_new(found, tables.types.elements[term])
            for rule in rules.index.sequences |found: darray[i64] = given| -> found:
                break if rule >= chosen.limit
                found <- with_new(found, tables.types.elements[rules.outputs[rule]]) if Rules::allows(chosen, rule)

        # `values` with one more at its end, unless it is there already or is -1.
        def with_new(values: mutable darray[i64], value: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            if value >= 0 and not (any known in values where known == value):
                values <- values.push(value)
            values

        def makes_sequences_generically(rules: RuleTable&, chosen: RuleSelection) -> bool can[Abort.Panic]:
            while cell >= 0 |cell: i64 = Chains::start(&rules.index.generic, SequenceRoot)| -> false:
                return true if Rules::allows(chosen, rules.index.generic.items[cell])
                cell <- rules.index.generic.next[cell]

        def inside_of(rules: RuleTable&, tables: mutable SearchTables&, chosen: RuleSelection, closure: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            return -1 if Closures::is_total(tables, closure) or makes_sequences_generically(rules, chosen)
            seeds: darray[i64] =
                for term in Closures::members(tables, closure) |found: darray[i64] = []| -> found:
                    found <- with_new(found, tables.types.elements[term])
            Closures::reached(rules, tables, chosen, WordTables::intern(&tables.lists, Closures::ascending(seeds[:])[:]))

        def missing(tables: SearchTables&, elements: ElementTable&, inside: i64, row: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            terms: darray[i64] = [term for term in Closures::members(tables, inside) if not (any known in Rows::row(&elements.listed, row) where known == term)]
            TypeTerms::by_name(&tables.types, terms[:])

        # Whether the pattern has a common instance with a type of the closure or an output with variables.
        def meets(rules: RuleTable&, tables: mutable SearchTables&, chosen: RuleSelection, closure: i64, pattern: Pattern) -> bool can[Memory.Allocate, Abort.Panic]:
            for place in 0..<Closures::members(tables, closure).len |tables| -> Closures::made_generically(rules, tables, chosen, pattern):
                member: Pattern = Pattern{term: Closures::members(tables, closure)[place], base: 0}
                return true if Unification::unifiable(&tables.types, &tables.bindings, pattern, member)

        # The chosen rules whose output has the root, if they fired or have variables in it.
        def rooted(rules: RuleTable&, tables: SearchTables&, chosen: RuleSelection, closure: i64, root: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            while cell >= 0 |cell: i64 = Chains::start(&rules.index.roots, root), found: darray[i64] = []| -> found:
                rule: i64 = rules.index.roots.items[cell]
                cell <- rules.index.roots.next[cell]
                break if rule >= chosen.limit
                if Rules::allows(chosen, rule) and (Closures::is_total(tables, closure) or Rules::generic(rules, &tables.types, rule) or Closures::listed(Closures::fired(tables, closure), rule)):
                    found <- found.push(rule)

        def with_open(rules: RuleTable&, chosen: RuleSelection, found: mutable darray[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for rule in rules.index.open |found| -> found:
                found <- found.push(rule) if Rules::allows(chosen, rule)

    public:
        def empty() -> ElementTable can[Memory.Allocate]:
            ElementTable{inside: NumberMaps::empty(), rows: NumberMaps::empty(), others: NumberMaps::empty(), listed: Rows::empty()}

        # Whether a chosen rule makes a sequence and has variables in its output.
        def generic_sequences(rules: RuleTable&, chosen: RuleSelection) -> bool can[Abort.Panic]:
            Closures::has_open(rules, chosen) or makes_sequences_generically(rules, chosen)

        # The closure that has the element of every sequence derivable from the closure's list, sequences aside
        # (Theorem 12.20), or -1 where that may be any type.
        def inside(rules: RuleTable&, tables: mutable SearchTables&, elements: mutable ElementTable&, chosen: RuleSelection, closure: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            if not NumberMaps::holds(&elements.inside, closure):
                NumberMaps::put(&elements.inside, closure, inside_of(rules, tables, chosen, closure))
            NumberMaps::found(&elements.inside, closure, -1)

        # The row of `listed` with the elements to try first, for the closure of `list`.
        def row(rules: RuleTable&, tables: SearchTables&, elements: mutable ElementTable&, chosen: RuleSelection, closure: i64, list: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            if not NumberMaps::holds(&elements.rows, closure):
                NumberMaps::put(&elements.rows, closure, elements.listed.ends.count.i64())
                Rows::add(&elements.listed, direct(rules, tables, chosen, list)[:])
            NumberMaps::found(&elements.rows, closure, -1)

        # The row of `listed` with the elements that `row` lacks, in the order of their names. `inside` has every one.
        def others(tables: SearchTables&, elements: mutable ElementTable&, inside: i64, row: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            if not NumberMaps::holds(&elements.others, row):
                NumberMaps::put(&elements.others, row, elements.listed.ends.count.i64())
                Rows::add(&elements.listed, missing(tables, elements, inside, row)[:])
            NumberMaps::found(&elements.others, row, -1)

        # Whether an element can be one of a sequence derivable from the list whose elements `inside` has.
        def possible(tables: SearchTables&, inside: i64, element: i64) -> bool can[Abort.Panic]:
            inside < 0 or tables.types.elements[element] >= 0 or Closures::within(tables, inside, element)

        # Whether an instance of the pattern may be derivable from the list. False only where none is.
        def derivable(rules: RuleTable&, tables: mutable SearchTables&, chosen: RuleSelection, list: i64, pattern: Pattern) -> bool can[Memory.Allocate, Abort.Panic]:
            goal: Pattern = Unification::followed(&tables.types, &tables.bindings, pattern)
            return true if TypeTerms::is_variable(&tables.types, goal.term) or TypeTerms::constructor(&tables.types, goal.term) == TypeTerms::Sequence
            closure: i64 = Closures::reached(rules, tables, chosen, list)
            return true if Closures::is_total(tables, closure)
            term: i64 = try Unification::closed(&tables.types, &tables.bindings, goal) else return true
            if term >= 0:
                Closures::within(tables, closure, term) or Closures::covers(rules, tables, chosen, term)
            else:
                meets(rules, tables, chosen, closure, goal)

        # The chosen rules, in installation order, whose output may have a common instance with the pattern, a variable
        # or a constructor's term: those with its root that are generic or fired, and those whose output is a bare
        # variable where Theorem 12.19 lets them.
        def solvers(rules: RuleTable&, tables: mutable SearchTables&, chosen: RuleSelection, closure: i64, goal: Pattern) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            return [rule for rule in 0..<chosen.limit if Rules::allows(chosen, rule)] if TypeTerms::is_variable(&tables.types, goal.term)
            found: mutable darray[i64] = rooted(rules, tables, chosen, closure, tables.types.root_of[goal.term])
            return found if not Closures::has_open(rules, chosen) or not (Closures::is_total(tables, closure) or tables.types.root_of[goal.term] == SequenceRoot or meets(rules, tables, chosen, closure, goal))
            Closures::ascending(with_open(rules, chosen, found)[:])
