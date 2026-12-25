"""
Which types a search can hope to reach (THEORY §12). The forward closure of a list of types under
the chosen rules has every type derivable from them, and may have more: a sequence counts as
reached always, a rule with variables in its output reaches every instance of it that some rule
takes, and one whose output is a bare variable what Theorem 12.19 allows. The search skips what is
outside, which changes no route. A closure is kept for its rules and its list, and stays valid when
more rules are installed (Theorem 12.18).
"""
include "std:collections.elisa"
include "./rules.elisa.inc"
include "./unify.elisa.inc"

enum ClosureStanding:
    # Still being computed further out.
    Unfinished
    Bounded
    # A rule may make any type of what the list has, so nothing is outside.
    Total

struct ClosureFacts:
    standing: ClosureStanding
    # Where its types and the rules that fired, in installation order, are.
    first: i64
    stop: i64
    fired: i64
    fired_stop: i64

struct ClosureTable:
    # A selection and a list.
    keys: mutable WordTable
    facts: mutable darray[ClosureFacts]
    members: mutable darray[i64]
    fired: mutable darray[i64]
    # For a closure and a type of it, how many rules in a row it takes at least; 0 for what is given.
    levels: mutable NumberMap
    # How many closures are being computed within each other.
    nested: mutable usize

# What follows from a selection of rules alone, computed when first asked.
struct SelectionTable:
    keys: mutable WordTable
    # For a selection and a type, 1 where a rule with variables in its output has an instance that makes it.
    covered: mutable NumberMap
    # For a selection and a type, the row of the types it can come from, or -1 where that is every type.
    source_rows: mutable NumberMap
    sources: mutable NumberRows

struct SearchTables:
    types: mutable TypeTable
    # Lists of types, and of positions among them.
    lists: mutable WordTable
    selections: mutable SelectionTable
    closures: mutable ClosureTable
    bindings: mutable BindingTable

module Closures:
    private:
        def before(left: i64, right: i64) -> bool:
            left < right

        # Beyond this many ways to bind the inputs of a rule whose output is a bare variable, its closure counts as total.
        const MostBindings: usize = 1024
        # A slot asks for the closure of its inputs, and that rule may ask again from there. The closure this deep inside
        # others counts as total, so that a rule whose slot takes larger and larger types comes to an end.
        const MostNested: usize = 32
        const PairWidth: i64 = 4294967296

        # A closure while it grows. The types from `next` on have not been handed to the rules that take them.
        struct Growth:
            number: i64
            members: mutable darray[i64]
            fired: mutable darray[i64]
            next: mutable usize
            # How many needed types each rule met so far has got.
            met: mutable NumberMap

        def pair(left: i64, right: i64) -> i64:
            requires left >= 0 and right >= 0 and right < PairWidth
            left * PairWidth + right

        def arrives(tables: mutable SearchTables&, growth: mutable Growth&, term: i64, level: i64) -> void can[Memory.Allocate, Abort.Panic]:
            return if NumberMaps::holds(&tables.closures.levels, pair(growth.number, term))
            NumberMaps::put(&tables.closures.levels, pair(growth.number, term), level)
            growth.members.push(term)

        # Fires the rules that got the last type they needed.
        def handed(rules: RuleTable&, tables: mutable SearchTables&, growth: mutable Growth&, chosen: RuleSelection, term: i64) -> void can[Memory.Allocate, Abort.Panic]:
            while cell >= 0 |tables, growth, cell: i64 = Chains::start(&rules.index.consumers, term)|:
                rule: i64 = rules.index.consumers.items[cell]
                cell <- rules.index.consumers.next[cell]
                break if rule >= chosen.limit
                continue if not Rules::allows(chosen, rule)
                met: i64 = NumberMaps::found(growth.met, rule, 0) + 1
                NumberMaps::put(growth.met, rule, met)
                if met == Rows::size(&rules.index.needs, rule):
                    growth.fired.push(rule)
                    arrives(tables, growth, rules.outputs[rule], NumberMaps::found(&tables.closures.levels, pair(growth.number, term), 0) + 1)

        def grows(rules: RuleTable&, tables: mutable SearchTables&, growth: mutable Growth&, chosen: RuleSelection) -> void can[Memory.Allocate, Abort.Panic]:
            while growth.next < growth.members.count |tables, growth|:
                growth.next <- growth.next + 1
                handed(rules, tables, growth, chosen, growth.members[growth.next - 1])

        # What is there without any rule that needs a type.
        def seeded(rules: RuleTable&, tables: mutable SearchTables&, growth: mutable Growth&, chosen: RuleSelection, list: i64) -> void can[Memory.Allocate, Abort.Panic]:
            for place in 0..<WordTables::entry(&tables.lists, list).len |tables, growth|:
                arrives(tables, growth, WordTables::entry(&tables.lists, list)[place], 0)
            for rule in rules.index.unconditional |tables, growth|:
                break if rule >= chosen.limit
                continue if not Rules::allows(chosen, rule)
                growth.fired.push(rule)
                arrives(tables, growth, rules.outputs[rule], 0)
            for term in rules.index.consumed |tables, growth|:
                break if rules.index.generic.items.count == 0
                arrives(tables, growth, term, 0) if taken(rules, chosen, term) and covers(rules, tables, chosen, term)

        # Whether a chosen rule needs the type.
        def taken(rules: RuleTable&, chosen: RuleSelection, term: i64) -> bool can[Abort.Panic]:
            while cell >= 0 |cell: i64 = Chains::start(&rules.index.consumers, term)| -> false:
                return true if Rules::allows(chosen, rules.index.consumers.items[cell])
                cell <- rules.index.consumers.next[cell]

        # The bindings of the rule's variables, a row of them each, that fit its inputs to types of the closure; or
        # null where they are too many to list or an input may be anything.
        def fitting(rules: RuleTable&, tables: mutable SearchTables&, growth: Growth&, chosen: RuleSelection, rule: i64) -> darray[i64]? can[Memory.Allocate, Abort.Panic]:
            width: usize = Rows::size(&rules.variables, rule).usize()
            for term in Rows::row(&rules.inputs, rule) |tables, rows: darray[i64] = [-1 for _ in 0..<width]| -> rows:
                if TypeTerms::is_variable(&tables.types, term) or tables.types.elements[term] >= 0:
                    continue
                elif TypeTerms::ground(&tables.types, term):
                    return [] if not within(tables, growth.number, term) and not covers(rules, tables, chosen, term)
                else:
                    return null if generically_met(rules, tables, chosen, rule, term)
                    rows <- extended(&tables.types, growth.members[:], term, rows[:], width)
                    return null if rows.count > MostBindings * width

        def generically_met(rules: RuleTable&, tables: mutable SearchTables&, chosen: RuleSelection, rule: i64, term: i64) -> bool can[Memory.Allocate, Abort.Panic]:
            mark: BindingMark = Unification::marked(&tables.bindings)
            Unification::undone(&tables.bindings, mark, made_generically(rules, tables, chosen, Pattern{term: term, base: Unification::fresh(&tables.bindings, Rows::size(&rules.variables, rule))}))

        # Each row with what it takes to match the pattern to each of the types.
        def extended(types: TypeTable&, members: view[i64], pattern: i64, rows: view[i64], width: usize) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for row in 0..<rows.len / width |found: darray[i64] = []| -> found:
                for member in members |found|:
                    continue if types.root_of[member] != types.root_of[pattern]
                    candidate: mutable darray[i64] = rows[row * width:(row + 1) * width].clone()
                    found.extend(candidate[:]) if TypeTerms::matches(types, pattern, member, candidate[:])

        # Adds what a rule whose output is a bare variable may make of the closure so far (Theorem 12.19). False where
        # that may be any type.
        def opened(rules: RuleTable&, tables: mutable SearchTables&, growth: Growth&, chosen: RuleSelection, rule: i64, found: mutable darray[i64]&) -> bool can[Memory.Allocate, Abort.Panic]:
            output: i64 = rules.outputs[rule]
            return true if any term in Rows::row(&rules.inputs, rule) where term == output
            rows: darray[i64] = get fitting(rules, tables, growth, chosen, rule) else return false
            width: usize = Rows::size(&rules.variables, rule).usize()
            first, stop = Rules::slots_of(rules, rule)
            place: usize = TypeTerms::variable_of(&tables.types, output).usize()
            for row in 0..<rows.count / width |tables, found| -> true:
                if rows[row * width + place] >= 0:
                    found.push(rows[row * width + place])
                    continue
                return false if not (any slot in first..<stop where rules.slots.targets[slot] == output)
                for slot in first..<stop |tables, found|:
                    continue if rules.slots.targets[slot] != output
                    return false if not slot_opened(rules, tables, growth, chosen, slot, rows[row * width:(row + 1) * width], found)

        # The same for one slot: what can be made of its inputs, unless that has nothing new.
        def slot_opened(rules: RuleTable&, tables: mutable SearchTables&, growth: Growth&, chosen: RuleSelection, slot: i64, binding: view[i64], found: mutable darray[i64]&) -> bool can[Memory.Allocate, Abort.Panic]:
            inner: i64 = |tables|
                inputs: darray[i64] = [TypeTerms::substituted(&tables.types, term, binding) for term in Rows::row(&rules.slots.inputs, slot)]
                return false if any term in inputs where not TypeTerms::ground(&tables.types, term) or TypeTerms::too_large(&tables.types, term)
                return true if all term in inputs where within(tables, growth.number, term)
                reached(rules, tables, chosen, WordTables::intern(&tables.lists, inputs[:]))
            found.extend(members(tables, inner))
            not is_total(tables, inner)

        # Lets the rules whose output is a bare variable add to the closure until they add nothing. True where one may
        # make any type.
        def opens(rules: RuleTable&, tables: mutable SearchTables&, growth: mutable Growth&, chosen: RuleSelection) -> bool can[Memory.Allocate, Abort.Panic]:
            while has_open(rules, chosen) |tables, growth| -> false:
                region found_scope:
                    found: mutable darray[i64] = []
                    for rule in rules.index.open |tables, found|:
                        return true if Rules::allows(chosen, rule) and not opened(rules, tables, growth, chosen, rule, &found)
                    for term in found |tables, growth|:
                        arrives(tables, growth, term, 0)
                return false if growth.next == growth.members.count
                grows(rules, tables, growth, chosen)

        # Completes a closure that has nothing yet, stores it and gives its number.
        def completed(rules: RuleTable&, tables: mutable SearchTables&, growth: mutable Growth&, chosen: RuleSelection, list: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            seeded(rules, tables, growth, chosen, list)
            grows(rules, tables, growth, chosen)
            tables.closures.facts[growth.number] <- |tables, growth|
                standing: ClosureStanding = ClosureStanding.Total if (tables.closures.nested > MostNested and has_open(rules, chosen)) or opens(rules, tables, growth, chosen) else ClosureStanding.Bounded
                ClosureFacts{standing: standing, first: tables.closures.members.count.i64(), stop: (tables.closures.members.count + growth.members.count).i64(), fired: tables.closures.fired.count.i64(), fired_stop: (tables.closures.fired.count + growth.fired.count).i64()}
            tables.closures.members.extend(growth.members[:])
            tables.closures.fired.extend(ascending(growth.fired[:])[:])
            growth.number

        # The type and all that the rules which make it take, and those that make these.
        def origins(rules: RuleTable&, chosen: RuleSelection, goal: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            while next < found.count |found: darray[i64] = [goal], next: usize = 0, met: NumberMap = NumberMaps::empty()| -> ascending(found[:]):
                while cell >= 0 |found, met, cell: i64 = Chains::start(&rules.index.producers, found[next])|:
                    for term in Rows::row(&rules.inputs, rules.index.producers.items[cell]) |found, met|:
                        continue if term == goal or NumberMaps::holds(&met, term) or not Rules::allows(chosen, rules.index.producers.items[cell])
                        NumberMaps::put(&met, term, 0)
                        found.push(term)
                    cell <- rules.index.producers.next[cell]
                next <- next + 1

        # Adds a row to `sources` with the types this one can come from (THEORY §12), or gives -1 where that is every type.
        def sourced(rules: RuleTable&, tables: mutable SearchTables&, chosen: RuleSelection, goal: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            return -1 if:
                tables.types.elements[goal] >= 0
                within(tables, reached(rules, tables, chosen, WordTables::intern(&tables.lists, rules.outputs[0:0])), goal)
                covers(rules, tables, chosen, goal)
                has_open(rules, chosen)
            Rows::add(&tables.selections.sources, origins(rules, chosen, goal)[:])
            tables.selections.sources.ends.count.i64() - 1

    public:
        def empty() -> SearchTables can[Memory.Allocate, Abort.Panic]:
            SearchTables{types: TypeTerms::empty(), lists: WordTables::empty(), selections: SelectionTable{keys: WordTables::empty(), covered: NumberMaps::empty(), source_rows: NumberMaps::empty(), sources: Rows::empty()}, closures: ClosureTable{keys: WordTables::empty(), facts: [], members: [], fired: [], levels: NumberMaps::empty(), nested: 0}, bindings: Unification::empty()}

        # `excluded` rules past the limit make no difference, so they do not count.
        def selected(tables: mutable SearchTables&, limit: i64, apart: i64, excluded: view[i64]) -> RuleSelection can[Memory.Allocate, Abort.Panic]:
            words: darray[i64] =
                words: mutable darray[i64] = [limit, apart]
                words.extend([rule for rule in ascending(excluded) if rule < limit])
                words
            RuleSelection{number: WordTables::intern(&tables.selections.keys, words[:]), limit: limit, apart: apart, excluded: excluded}

        def ascending(values: view[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            sorted: mutable darray[i64] = values.clone()
            sort[i64](sorted, before)
            sorted

        # Whether a chosen rule whose output is a bare variable is there.
        def has_open(rules: RuleTable&, chosen: RuleSelection) -> bool can[Abort.Panic]:
            any rule in rules.index.open where Rules::allows(chosen, rule)

        # Whether a chosen rule, other than one whose output is a bare variable, has variables in its output and an
        # instance that makes the type.
        def covers(rules: RuleTable&, tables: mutable SearchTables&, chosen: RuleSelection, term: i64) -> bool can[Memory.Allocate, Abort.Panic]:
            return false if Chains::start(&rules.index.generic, tables.types.root_of[term]) < 0
            if not NumberMaps::holds(&tables.selections.covered, pair(chosen.number, term)):
                NumberMaps::put(&tables.selections.covered, pair(chosen.number, term), 1 if made_generically(rules, tables, chosen, Pattern{term: term, base: 0}) else 0)
            NumberMaps::found(&tables.selections.covered, pair(chosen.number, term), 0) == 1

        # Whether an instance of the pattern is what a chosen rule, one with a constructor and variables in its output, makes.
        def made_generically(rules: RuleTable&, tables: mutable SearchTables&, chosen: RuleSelection, pattern: Pattern) -> bool can[Memory.Allocate, Abort.Panic]:
            while cell >= 0 |tables, cell: i64 = Chains::start(&rules.index.generic, tables.types.root_of[pattern.term])| -> false:
                rule: i64 = rules.index.generic.items[cell]
                cell <- rules.index.generic.next[cell]
                continue if not Rules::allows(chosen, rule)
                return true if meets_output(rules, tables, rule, pattern)

        # Whether the pattern and the rule's output have a common instance.
        def meets_output(rules: RuleTable&, tables: mutable SearchTables&, rule: i64, pattern: Pattern) -> bool can[Memory.Allocate, Abort.Panic]:
            mark: BindingMark = Unification::marked(&tables.bindings)
            own: Pattern = Pattern{term: rules.outputs[rule], base: Unification::fresh(&tables.bindings, Rows::size(&rules.variables, rule))}
            Unification::undone(&tables.bindings, mark, Unification::unifiable(&tables.types, &tables.bindings, pattern, own))

        # The number of the closure of a list of types.
        def reached(rules: RuleTable&, tables: mutable SearchTables&, chosen: RuleSelection, list: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            key: i64[2] = [chosen.number, list]
            known: i64 = WordTables::find(&tables.closures.keys, key[:])
            if known >= 0:
                known
            else:
                WordTables::append(&tables.closures.keys, key[:])
                tables.closures.facts.push(ClosureFacts{standing: ClosureStanding.Unfinished, first: 0, stop: 0, fired: 0, fired_stop: 0})
                number: i64 = tables.closures.facts.count.i64() - 1
                # Its lists would otherwise stay in the tables' memory.
                tables.closures.nested <- tables.closures.nested + 1
                region growing:
                    growth: mutable Growth = Growth{number: number, members: [], fired: [], next: 0, met: NumberMaps::empty()}
                    _ = completed(rules, tables, &growth, chosen, list)
                tables.closures.nested <- tables.closures.nested - 1
                number

        def is_total(tables: SearchTables&, closure: i64) -> bool can[Abort.Panic]:
            tables.closures.facts[closure].standing != ClosureStanding.Bounded

        def within(tables: SearchTables&, closure: i64, term: i64) -> bool can[Abort.Panic]:
            NumberMaps::holds(&tables.closures.levels, pair(closure, term))

        # How many rules in a row the type takes at least, or -1 outside the closure.
        def level(tables: SearchTables&, closure: i64, term: i64) -> i64 can[Abort.Panic]:
            NumberMaps::found(&tables.closures.levels, pair(closure, term), -1)

        def members[@tables](tables: SearchTables& @tables, closure: i64) -> view[i64] @tables can[Abort.Panic]:
            tables.closures.members[tables.closures.facts[closure].first:tables.closures.facts[closure].stop]

        def fired[@tables](tables: SearchTables& @tables, closure: i64) -> view[i64] @tables can[Abort.Panic]:
            tables.closures.fired[tables.closures.facts[closure].fired:tables.closures.facts[closure].fired_stop]

        # Whether the type can come from `source` alone.
        def comes_from(rules: RuleTable&, tables: mutable SearchTables&, chosen: RuleSelection, goal: i64, source: i64) -> bool can[Memory.Allocate, Abort.Panic]:
            if not NumberMaps::holds(&tables.selections.source_rows, pair(chosen.number, goal)):
                NumberMaps::put(&tables.selections.source_rows, pair(chosen.number, goal), sourced(rules, tables, chosen, goal))
            row: i64 = NumberMaps::found(&tables.selections.source_rows, pair(chosen.number, goal), -1)
            row < 0 or listed(Rows::row(&tables.selections.sources, row), source)

        # Whether an ascending list has the value.
        def listed(values: view[i64], value: i64) -> bool can[Abort.Panic]:
            place: usize =
                while first < stop |first: usize = 0, stop: usize = values.len| -> first:
                    middle: usize = first + (stop - first) / 2
                    first, stop <- (middle + 1, stop) if values[middle] < value else (first, middle)
            place < values.len and values[place] == value
