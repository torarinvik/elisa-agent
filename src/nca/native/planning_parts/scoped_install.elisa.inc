"""
Installs the instances Specialize::ground finds (THEORY §2.19) as the scoped graph the
planner searches, in one call. The ground instances are taken in rule order, each rule's in
the order found. Their types are numbered in first-seen order: the givens, the goals, every
instance's output, then each instance's inputs and, slot by slot, its slot inputs and
target, then the elements of every sequence among them. The scopes are numbered the same
way: the givens, each instance's slot inputs, then each sequence element alone.

Each instance is packed once, as Scopes::populate expects: its slot ports name absolute
vertices (scope times types plus target), its inputs are local to the calling scope, and its
price and slot charges come from its rule. Scopes::populate then copies it into every scope
and appends the map rules. A scope's map sources are the sequences among its givens, then
those among the outputs of rules without output variables, then among all outputs, each
once.

`layout` receives, back to back: the start of each type's words and their end, the types'
words, the type of each goal, where each instance starts in `grounded`, each instance's rule
plus one, and, for the position graph, each scope's end among its givens and the givens as
absolute vertices.
"""

# The installed graph's sizes, and two facts the planner needs about it.
struct ScopedLayout:
    types: i64
    scopes: i64
    instances: i64
    rules: i64
    ports: i64
    type_words: i64
    supplied: i64
    # Some instance takes one type twice where some scope supplies it.
    repeated_supplied: bool
    # The givens are distinct and neither a sequence nor a slot's inputs reach them.
    independent: bool

# The types and scopes numbered so far. Scope s holds the types
# `scope_types[scope_ends[s - 1]:scope_ends[s]]`, in order and with repeats.
struct ScopeCatalog:
    types: mutable WordTable
    scopes: mutable WordTable
    scope_types: mutable darray[i64]
    scope_ends: mutable darray[i64]

# Each instance's output, its inputs `inputs[input_ends[i - 1]:input_ends[i]]`, and its
# slots, each a scope and a target type, `slot_scopes[slot_ends[i - 1]:slot_ends[i]]`.
struct InstanceTypes:
    outputs: mutable darray[i64]
    input_ends: mutable darray[i64]
    inputs: mutable darray[i64]
    slot_ends: mutable darray[i64]
    slot_scopes: mutable darray[i64]
    slot_targets: mutable darray[i64]

# The graph columns the installation writes, each with room for every rule or port.
struct GraphColumns:
    origins: mutable view[i64]
    outputs: mutable view[i64]
    splits: mutable view[i64]
    ends: mutable view[i64]
    inputs: mutable view[i64]
    prices: mutable view[f64]
    fixed: mutable view[f64]
    rates: mutable view[f64]

# Every slot's input patterns and target pattern, numbered with its rule's variables: slot s
# has `inputs[input_ends[s - 1]:input_ends[s]]` and `targets[target_ends[s - 1]:target_ends[s]]`,
# and rule r owns slots `rule_slots[r - 1]..<rule_slots[r]`.
struct SlotPatterns:
    inputs: view[i64]
    input_ends: view[i64]
    targets: view[i64]
    target_ends: view[i64]
    rule_slots: view[i64]

# The catalog of an installation, the goals' types and every instance's types.
struct NumberedInstances:
    catalog: ScopeCatalog
    goals: darray[i64]
    instances: InstanceTypes
    distinct_givens: bool

# Where each part of the layout starts.
struct LayoutOffsets:
    words: i64
    goals: i64
    instances: i64
    scopes: i64
    givens: i64

# What every rule charges: a price per rule and a fixed and a per-element charge per slot,
# all empty when the library is not priced.
struct RuleCharges:
    costs: view[f64]
    fixed: view[f64]
    rates: view[f64]

extend Specialize:
    private:
        # Where each instance in `grounded` starts, by rule and then in the order found.
        def in_rule_order(grounded: view[i64], rules: i64) -> darray[i64] error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            starts: darray[i64] =
                while cursor < grounded.len.i64() |cursor: mutable i64 = 0, starts: mutable darray[i64] = []| -> starts:
                    raise PlanningError.InvalidGraph if grounded[cursor] < 1 or cursor + 1 + grounded[cursor] > grounded.len.i64()
                    raise PlanningError.InvalidGraph if grounded[cursor + 1] < 0 or grounded[cursor + 1] >= rules
                    starts.push(cursor)
                    cursor <- cursor + 1 + grounded[cursor]
            # Each rule's instances, linked newest first, so reading them back keeps the order found.
            first, next =
                for place in 0..<starts.count |first: mutable darray[i64] = [-1 for _ in 0..<rules], next: mutable darray[i64] = [-1 for _ in starts]| -> (first, next):
                    reverse: usize = starts.count - 1 - place
                    rule: i64 = grounded[starts[reverse] + 1]
                    next[reverse] <- first[rule]
                    first[rule] <- reverse.i64()
            for head in first |ordered: mutable darray[i64] = []| -> ordered:
                while member >= 0 |member: mutable i64 = head, ordered| -> ordered:
                    ordered.push(starts[member])
                    member <- next[member]

        # The spans of an instance's binding words in `grounded`, as start and stop pairs.
        def binding_spans(grounded: view[i64], start: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            spans_between(grounded, start + 2, start + 1 + grounded[start])

        # The spans, as start and stop pairs, of the word groups in `words[first:stop]`, each
        # its word count and then its words.
        def spans_between(words: view[i64], first: i64, stop: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            while cursor < stop |cursor: mutable i64 = first, spans: mutable darray[i64] = []| -> spans:
                spans.push(cursor + 1)
                spans.push(cursor + 1 + words[cursor])
                cursor <- cursor + 1 + words[cursor]


        # `values[ends[index - 1]:ends[index]]`, the first span starting at zero.
        def span_of(values: view[i64], ends: view[i64], index: i64) -> view[i64] can[Abort.Panic]:
            requires index >= 0 and index.usize() < ends.len
            values[(ends[index - 1] if index > 0 else 0):ends[index]]

        # A charge span, empty when the library is not priced.
        def charge_span(values: view[f64], ends: view[i64], index: i64) -> view[f64] can[Abort.Panic]:
            requires index >= 0 and index.usize() < ends.len
            values[(ends[index - 1] if index > 0 else 0):ends[index]] if values.len > 0 else values

        # The types scope `scope` holds.
        def members_of(catalog: ScopeCatalog&, scope: i64) -> view[i64] can[Abort.Panic]:
            span_of(catalog.scope_types[0:catalog.scope_types.count], catalog.scope_ends[0:catalog.scope_ends.count], scope)

        def empty_catalog() -> ScopeCatalog can[Memory.Allocate]:
            ScopeCatalog{types: WordTables::empty(), scopes: WordTables::empty(), scope_types: [], scope_ends: []}

        # The catalog with the terms of `patterns` under an instance's bindings numbered as
        # types; their numbers in order; and their words back to back.
        def numbered_terms(arities: view[i64], patterns: view[i64], spans: view[i64], grounded: view[i64], catalog: mutable ScopeCatalog) -> (catalog: ScopeCatalog, numbers: darray[i64], key: darray[i64]) error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            while cursor < patterns.len.i64() |cursor: mutable i64 = 0, catalog, numbers: mutable darray[i64] = [], key: mutable darray[i64] = []| -> (catalog, numbers, key):
                stop: i64 = try end_of(patterns, arities, cursor)
                _ = |catalog, numbers, key|
                    term: darray[i64] = try slot_key(patterns[cursor:stop], spans, grounded)
                    catalog.types <- WordTables::interned(catalog.types, term[0:term.count])
                    numbers.push(WordTables::find(&catalog.types, term[0:term.count]))
                    key.extend(term[0:term.count])
                cursor <- stop

        # The catalog with the one term of `pattern` numbered, and its number.
        def single_term(arities: view[i64], pattern: view[i64], spans: view[i64], grounded: view[i64], catalog: mutable ScopeCatalog) -> (catalog: ScopeCatalog, number: i64) error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            numbered, numbers, _ = try numbered_terms(arities, pattern, spans, grounded, catalog)
            raise PlanningError.InvalidGraph if numbers.count != 1
            (numbered, numbers[0])

        # The catalog with the scope `key` holding `members`, unless it has that scope.
        def with_scope(catalog: mutable ScopeCatalog, key: view[i64], members: view[i64]) -> ScopeCatalog can[Memory.Allocate, Abort.Panic]:
            if WordTables::find(&catalog.scopes, key) >= 0:
                catalog
            else:
                catalog.scopes <- WordTables::appended(catalog.scopes, key)
                catalog.scope_types.extend(members)
                catalog.scope_ends.push(catalog.scope_types.count.i64())
                catalog

        # The catalog with the scope a slot's input patterns open, and that scope's number.
        def slot_scope(arities: view[i64], patterns: view[i64], spans: view[i64], grounded: view[i64], catalog: mutable ScopeCatalog) -> (catalog: ScopeCatalog, scope: i64) error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            numbered, members, key = try numbered_terms(arities, patterns, spans, grounded, catalog)
            scoped: ScopeCatalog = with_scope(numbered, key[0:key.count], members[0:members.count])
            number: i64 = WordTables::find(&scoped.scopes, key[0:key.count])
            (scoped, number)

        # The bounds of a rule's output pattern and of its input patterns in `program`.
        def rule_bounds(arities: view[i64], program: view[i64], ends: view[i64], rule: i64) -> (start: i64, split: i64, stop: i64) error[PlanningError] can[Abort.Panic]:
            start: i64 = ends[rule - 1] if rule > 0 else 0
            (start, try end_of(program, arities, start), ends[rule])

        # The catalog with an instance's output numbered, and the output's number.
        def with_output(arities: view[i64], program: view[i64], ends: view[i64], grounded: view[i64], start: i64, catalog: mutable ScopeCatalog) -> (catalog: ScopeCatalog, output: i64) error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            spans: darray[i64] = binding_spans(grounded, start)
            start_of_rule, split, _ = try rule_bounds(arities, program, ends, grounded[start + 1])
            try single_term(arities, program[start_of_rule:split], spans[0:spans.count], grounded, catalog)

        # The instance types with one more instance's inputs.
        def with_arguments(instances: mutable InstanceTypes, arguments: view[i64]) -> InstanceTypes can[Memory.Allocate]:
            instances.inputs.extend(arguments)
            instances.input_ends.push(instances.inputs.count.i64())
            instances

        # The instance types with one more slot of the current instance.
        def with_slot(instances: mutable InstanceTypes, scope: i64, target: i64) -> InstanceTypes can[Memory.Allocate]:
            instances.slot_scopes.push(scope)
            instances.slot_targets.push(target)
            instances

        # The instance types with the current instance's slots closed.
        def with_slot_end(instances: mutable InstanceTypes) -> InstanceTypes can[Memory.Allocate]:
            instances.slot_ends.push(instances.slot_scopes.count.i64())
            instances

        # The catalog and instance types with an instance's inputs numbered.
        def with_inputs(arities: view[i64], program: view[i64], ends: view[i64], rule: i64, spans: view[i64], grounded: view[i64], catalog: mutable ScopeCatalog, instances: mutable InstanceTypes) -> (catalog: ScopeCatalog, instances: InstanceTypes) error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            _, split, stop = try rule_bounds(arities, program, ends, rule)
            numbered, arguments, _ = try numbered_terms(arities, program[split:stop], spans, grounded, catalog)
            (numbered, with_arguments(instances, arguments[0:arguments.count]))

        # The catalog and instance types with an instance's slot scopes and targets numbered.
        def with_slots(arities: view[i64], slots: SlotPatterns, rule: i64, spans: view[i64], grounded: view[i64], catalog: mutable ScopeCatalog, instances: mutable InstanceTypes) -> (catalog: ScopeCatalog, instances: InstanceTypes) error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            numbered, filled =
                first_slot: i64 = slots.rule_slots[rule - 1] if rule > 0 else 0
                for slot in first_slot..<slots.rule_slots[rule] |catalog, instances| -> (catalog, instances):
                    rebind catalog, opened: i64 =
                        try slot_scope(arities, span_of(slots.inputs, slots.input_ends, slot), spans, grounded, catalog)
                    rebind catalog, target: i64 =
                        try single_term(arities, span_of(slots.targets, slots.target_ends, slot), spans, grounded, catalog)
                    instances <- with_slot(instances, opened, target)
            (numbered, with_slot_end(filled))

        # The catalog and instance types with an instance's inputs and slots numbered.
        def with_instance(arities: view[i64], slots: SlotPatterns, program: view[i64], ends: view[i64], grounded: view[i64], start: i64, catalog: mutable ScopeCatalog, instances: mutable InstanceTypes) -> (catalog: ScopeCatalog, instances: InstanceTypes) error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            rule: i64 = grounded[start + 1]
            spans: darray[i64] = binding_spans(grounded, start)
            rebind catalog, instances =
                try with_inputs(arities, program, ends, rule, spans[0:spans.count], grounded, catalog, instances)
            try with_slots(arities, slots, rule, spans[0:spans.count], grounded, catalog, instances)

        # The catalog with the element of a sequence type numbered, and of its element's, each
        # a scope alone.
        def with_element_chain(catalog: mutable ScopeCatalog, number: i64, sequence: i64) -> ScopeCatalog can[Memory.Allocate, Abort.Panic]:
            while term.count > 0 and term[0] == sequence |term: mutable darray[i64] = [word for word in WordTables::entry(&catalog.types, number)], catalog| -> catalog:
                element: darray[i64] = [word for word in term[1:term.count]]
                catalog <- with_element_scope(catalog, element[0:element.count])
                term <- element

        # The catalog with `element` numbered as a type and as a scope holding it alone.
        def with_element_scope(catalog: mutable ScopeCatalog, element: view[i64]) -> ScopeCatalog can[Memory.Allocate, Abort.Panic]:
            catalog.types <- WordTables::interned(catalog.types, element)
            members: darray[i64] = [WordTables::find(&catalog.types, element)]
            with_scope(catalog, element, members[0:1])

        # The catalog with the elements of every sequence type numbered.
        def with_elements(catalog: mutable ScopeCatalog, sequence: i64) -> ScopeCatalog can[Memory.Allocate, Abort.Panic]:
            for number in 0..<(WordTables::count(&catalog.types) if sequence >= 0 else 0) |catalog| -> catalog:
                catalog <- with_element_chain(catalog, number, sequence)

        # The catalog with the givens' types and their scope, and whether the givens are distinct.
        def root_scoped(arities: view[i64], available: view[i64], grounded: view[i64]) -> (catalog: ScopeCatalog, distinct_givens: bool) error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            # Ground patterns bind no variables: their bindings are an empty view.
            rooted, givens, root_key = try numbered_terms(arities, available, grounded[0:0], grounded, empty_catalog())
            (with_scope(rooted, root_key[0:root_key.count], givens[0:givens.count]), distinct(givens[0:givens.count]))

        # The givens' types and scope, then the goals', every output, and each instance's
        # inputs and slots in turn, then the sequences' elements (see the start of this file).
        def numbered_instances(arities: view[i64], program: view[i64], ends: view[i64], slots: SlotPatterns, sequence: i64, available: view[i64], goals: view[i64], grounded: view[i64], order: view[i64]) -> NumberedInstances error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            rooted, distinct_givens = try root_scoped(arities, available, grounded)
            aimed, goal_types, _ = try numbered_terms(arities, goals, grounded[0:0], grounded, rooted)
            produced, outputs =
                for start in order |catalog: mutable ScopeCatalog = aimed, outputs: mutable darray[i64] = []| -> (catalog, outputs):
                    rebind catalog, output: i64 =
                        try with_output(arities, program, ends, grounded, start, catalog)
                    outputs.push(output)
            typed, instances =
                for start in order |catalog: mutable ScopeCatalog = produced, instances: mutable InstanceTypes = InstanceTypes{outputs: outputs, input_ends: [], inputs: [], slot_ends: [], slot_scopes: [], slot_targets: []}| -> (catalog, instances):
                    rebind catalog, instances =
                        try with_instance(arities, slots, program, ends, grounded, start, catalog, instances)
            NumberedInstances{catalog: with_elements(typed, sequence), goals: goal_types, instances: instances, distinct_givens: distinct_givens}

        # A row (type, element, element's scope) per sequence type, and each type's row or -1.
        def sequence_rows(catalog: ScopeCatalog&, sequence: i64) -> (rows: darray[i64], row_of: darray[i64]) can[Memory.Allocate, Abort.Panic]:
            for number in 0..<WordTables::count(&catalog.types) |rows: mutable darray[i64] = [], row_of: mutable darray[i64] = []| -> (rows, row_of):
                term: view[i64] = WordTables::entry(&catalog.types, number)
                if sequence >= 0 and term.len > 0 and term[0] == sequence:
                    row_of.push(rows.count.i64() / 3)
                    rows.extend([number, WordTables::find(&catalog.types, term[1:term.len]), WordTables::find(&catalog.scopes, term[1:term.len])])
                else:
                    row_of.push(-1)

        # The sources with the row of each sequence among `candidates` the scope lacks.
        def admitted_sources(candidates: view[i64], scope: i64, row_of: view[i64], sources: mutable darray[i64], seen: mutable darray[i64]) -> (sources: darray[i64], seen: darray[i64]) can[Memory.Allocate, Abort.Panic]:
            for candidate in candidates |sources, seen| -> (sources, seen):
                if row_of[candidate] >= 0 and seen[candidate] != scope:
                    sources.push(row_of[candidate])
                    seen[candidate] <- scope

        # The sequence rows, the map sources of every scope and each scope's end among them.
        def sequence_sources(catalog: ScopeCatalog&, sequence: i64, order: view[i64]) -> (rows: darray[i64], sources: darray[i64], limits: darray[i64]) can[Memory.Allocate, Abort.Panic]:
            rows, row_of = sequence_rows(catalog, sequence)
            scope_sources(catalog, rows, row_of[0:row_of.count], order)

        # The rows, the map sources of every scope and each scope's end among them.
        def scope_sources(catalog: ScopeCatalog&, rows: mutable darray[i64], row_of: view[i64], order: view[i64]) -> (rows: darray[i64], sources: darray[i64], limits: darray[i64]) can[Memory.Allocate, Abort.Panic]:
            for scope in 0..<WordTables::count(&catalog.scopes) |sources: mutable darray[i64] = [], limits: mutable darray[i64] = [], seen: mutable darray[i64] = [-1 for _ in row_of], rows| -> (rows, sources, limits):
                rebind sources, seen =
                    admitted_sources(members_of(catalog, scope), scope, row_of, sources, seen)
                rebind sources, seen =
                    admitted_sources(order, scope, row_of, sources, seen)
                limits.push(sources.count.i64())

        # The source order: outputs of rules without output variables, then every output.
        def source_order(arities: view[i64], program: view[i64], ends: view[i64], rules: view[i64], outputs: view[i64]) -> darray[i64] error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            joined: mutable darray[i64] =
                variable_outputs: darray[bool] =
                    for rule in 0..<ends.len.i64() |flags: mutable darray[bool] = []| -> flags:
                        start, split, _ = try rule_bounds(arities, program, ends, rule)
                        flags.push(readiness(program[start:split]) > 0)
                [outputs[index] for index in 0..<rules.len if not variable_outputs[rules[index]]]
            joined.extend(outputs)
            joined

        # The columns with a template's slot ports, and the next port.
        def slot_ports(scopes: view[i64], targets: view[i64], types: i64, fixed: view[f64], rates: view[f64], columns: mutable GraphColumns, port: mutable i64) -> (columns: GraphColumns, port: i64) error[PlanningError] can[Abort.Panic]:
            raise PlanningError.InvalidGraph if (fixed.len > 0 and fixed.len != scopes.len) or (rates.len > 0 and rates.len != scopes.len)
            for place, scope in scopes.enumerate() |columns, port| -> (columns, port):
                raise PlanningError.ResourceLimit if port.usize() >= columns.inputs.len
                columns.inputs[port] <- scope * types + targets[place]
                columns.fixed[port] <- fixed[place] if fixed.len > 0 else 0.0
                columns.rates[port] <- rates[place] if rates.len > 0 else 0.0
                port += 1

        # The columns with a template's ordinary inputs, and the next port.
        def argument_ports(arguments: view[i64], columns: mutable GraphColumns, port: mutable i64) -> (columns: GraphColumns, port: i64) error[PlanningError] can[Abort.Panic]:
            for argument in arguments |columns, port| -> (columns, port):
                raise PlanningError.ResourceLimit if port.usize() >= columns.inputs.len
                columns.inputs[port] <- argument
                columns.fixed[port] <- 0.0
                columns.rates[port] <- 0.0
                port += 1

        # Packs each instance once at the front of the columns; gives the ports used.
        def packed_templates(rules: view[i64], instances: InstanceTypes&, types: i64, charges: RuleCharges, slots: SlotPatterns, columns: mutable GraphColumns) -> (columns: GraphColumns, ports: i64) error[PlanningError] can[Abort.Panic]:
            for index, rule in rules.enumerate() |columns, port: mutable i64 = 0| -> (columns, port):
                columns.outputs[index] <- instances.outputs[index]
                columns.prices[index] <- charges.costs[rule] if charges.costs.len > 0 else 0.0
                rebind columns, port =
                    try slot_ports(span_of(instances.slot_scopes[0:instances.slot_scopes.count], instances.slot_ends[0:instances.slot_ends.count], index.i64()), span_of(instances.slot_targets[0:instances.slot_targets.count], instances.slot_ends[0:instances.slot_ends.count], index.i64()), types, charge_span(charges.fixed, slots.rule_slots, rule), charge_span(charges.rates, slots.rule_slots, rule), columns, port)
                columns.splits[index] <- port
                rebind columns, port =
                    try argument_ports(span_of(instances.inputs[0:instances.inputs.count], instances.input_ends[0:instances.input_ends.count], index.i64()), columns, port)
                columns.ends[index] <- port

        # Whether `values` holds `value`.
        def holds(values: view[i64], value: i64) -> bool:
            any candidate in values where candidate == value

        # Whether no value of `values` repeats.
        def distinct(values: view[i64]) -> bool can[Abort.Panic]:
            not (any place in 0..<values.len where holds(values[place + 1:values.len], values[place]))

        # Whether some instance takes a type twice that some scope supplies.
        def repeats_supplied(instances: InstanceTypes&, supplied: view[bool]) -> bool can[Abort.Panic]:
            any index in 0..<instances.input_ends.count where takes_supplied_twice(span_of(instances.inputs[0:instances.inputs.count], instances.input_ends[0:instances.input_ends.count], index.i64()), supplied)

        def takes_supplied_twice(arguments: view[i64], supplied: view[bool]) -> bool can[Abort.Panic]:
            any place in 0..<arguments.len where supplied[arguments[place]] and holds(arguments[place + 1:arguments.len], arguments[place])

        # The given bitmap: each scope's types, and which types some scope supplies.
        def marked_givens(catalog: ScopeCatalog&, given: mutable view[u8]) -> (given: view[u8], supplied: darray[bool]) can[Memory.Allocate, Abort.Panic]:
            types: i64 = WordTables::count(&catalog.types)
            scopes: i64 = WordTables::count(&catalog.scopes)
            # The bitmap may still hold an earlier request's marks.
            given <-
                for place in 0..<types * scopes |given| -> given:
                    given[place] <- 0
            for scope in 0..<scopes |given, supplied: mutable darray[bool] = [false for _ in 0..<types]| -> (given, supplied):
                for member in members_of(catalog, scope) |given, supplied|:
                    given[scope * types + member] <- 1
                    supplied[member] <- true

        # Where each part of the layout starts (see the start of this file).
        def layout_offsets(catalog: ScopeCatalog&, goals: i64, instances: i64, capacity: i64) -> LayoutOffsets error[PlanningError] can[Abort.Panic]:
            words: i64 = WordTables::count(&catalog.types) + 1
            goal_start: i64 = words + catalog.types.words.count.i64()
            scope_start: i64 = goal_start + goals + 2 * instances
            given_start: i64 = scope_start + WordTables::count(&catalog.scopes)
            raise PlanningError.ResourceLimit if given_start + catalog.scope_types.count.i64() > capacity
            LayoutOffsets{words: words, goals: goal_start, instances: goal_start + goals, scopes: scope_start, givens: given_start}

        # The layout with `values` written from `at` on.
        def copied(layout: mutable view[i64], at: i64, values: view[i64]) -> view[i64] can[Abort.Panic]:
            for place, value in values.enumerate() |layout| -> layout:
                layout[at + place.i64()] <- value

        # The layout with each instance's rule plus one written from `at` on.
        def with_rules(layout: mutable view[i64], at: i64, order: view[i64], grounded: view[i64]) -> view[i64] can[Abort.Panic]:
            for place, start in order.enumerate() |layout| -> layout:
                layout[at + place.i64()] <- grounded[start + 1] + 1

        # The layout with every scope's givens written from `at` on, as absolute vertices.
        def with_givens(layout: mutable view[i64], at: i64, catalog: ScopeCatalog&) -> view[i64] can[Abort.Panic]:
            types: i64 = WordTables::count(&catalog.types)
            for place, member in catalog.scope_types.enumerate() |layout, scope: mutable i64 = 0| -> layout:
                while place.i64() >= catalog.scope_ends[scope] |scope|:
                    scope += 1
                layout[at + place.i64()] <- scope * types + member

        # Writes the layout (see the start of this file).
        def written_layout(catalog: ScopeCatalog&, goals: view[i64], order: view[i64], grounded: view[i64], layout: mutable view[i64]) -> view[i64] error[PlanningError] can[Abort.Panic]:
            offsets: LayoutOffsets = try layout_offsets(catalog, goals.len.i64(), order.len.i64(), layout.len.i64())
            layout <- copied(layout, 0, catalog.types.starts[0:catalog.types.starts.count])
            layout <- copied(layout, offsets.words, catalog.types.words[0:catalog.types.words.count])
            layout <- copied(layout, offsets.goals, goals)
            layout <- copied(layout, offsets.instances, order)
            layout <- with_rules(layout, offsets.instances + order.len.i64(), order, grounded)
            layout <- copied(layout, offsets.scopes, catalog.scope_ends[0:catalog.scope_ends.count])
            with_givens(layout, offsets.givens, catalog)

        # Packs the templates and copies them into every scope; gives whether there are
        # sequences, the rules and the ports.
        def populated(types: i64, scopes: i64, rows: view[i64], sources: view[i64], limits: view[i64], rules: view[i64], instances: InstanceTypes&, charges: RuleCharges, slots: SlotPatterns, columns: mutable GraphColumns) -> (sequences: bool, rules: i64, ports: i64) error[PlanningError] can[Abort.Panic]:
            count: i64 = rules.len.i64()
            maps: i64 = rows.len.i64() / 3 * sources.len.i64()
            raise PlanningError.ResourceLimit if (scopes * count + maps).usize() > columns.outputs.len or (scopes * count + maps).usize() > columns.origins.len
            rebind columns, ports: i64 =
                try packed_templates(rules, instances, types, charges, slots, columns)
            raise PlanningError.ResourceLimit if (scopes * ports + 2 * maps).usize() > columns.inputs.len
            try populated_scopes(types, count, rows, sources, limits, (scopes * count + maps, scopes * ports + 2 * maps), columns)

        # Copies the packed templates into every scope and appends the map rules.
        def populated_scopes(types: i64, count: i64, rows: view[i64], sources: view[i64], limits: view[i64], sizes: (rules: i64, ports: i64), columns: mutable GraphColumns) -> (sequences: bool, rules: i64, ports: i64) error[PlanningError] can[Abort.Panic]:
            rule_count, port_count = sizes
            raise PlanningError.InvalidGraph if (try Scopes::populate(types, count, rows, sources, limits, columns.origins[0:rule_count], columns.outputs[0:rule_count], columns.splits[0:rule_count], columns.ends[0:rule_count], columns.inputs[0:port_count], columns.prices[0:rule_count], columns.fixed[0:port_count], columns.rates[0:port_count])) != rule_count
            (rows.len > 0, rule_count, port_count)

        # Installs numbered instances: sequences, sources, packed templates, every scope's
        # copies, the given bitmap and the layout.
        def installed(arities: view[i64], program: view[i64], ends: view[i64], slots: SlotPatterns, charges: RuleCharges, numbered: NumberedInstances&, sequence: i64, grounded: view[i64], order: view[i64], given: mutable view[u8], columns: mutable GraphColumns, layout: mutable view[i64]) -> ScopedLayout error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            types: i64 = WordTables::count(&numbered.catalog.types)
            scopes: i64 = WordTables::count(&numbered.catalog.scopes)
            raise PlanningError.ResourceLimit if types > 9223372036854775807 / scopes or (types * scopes).usize() > given.len
            sequences, rule_count, port_count =
                rules: darray[i64] = [grounded[start + 1] for start in order]
                rows, sources, limits =
                    ordered: darray[i64] = try source_order(arities, program, ends, rules[0:rules.count], numbered.instances.outputs[0:numbered.instances.outputs.count])
                    sequence_sources(&numbered.catalog, sequence, ordered[0:ordered.count])
                try populated(types, scopes, rows[0:rows.count], sources[0:sources.count], limits[0:limits.count], rules[0:rules.count], &numbered.instances, charges, slots, columns)
            rebind given, supplied: darray[bool] =
                marked_givens(&numbered.catalog, given)
            rebind layout =
                try written_layout(&numbered.catalog, numbered.goals[0:numbered.goals.count], order, grounded, layout)
            ScopedLayout{types: types, scopes: scopes, instances: order.len.i64(), rules: rule_count, ports: port_count, type_words: numbered.catalog.types.words.count.i64(), supplied: numbered.catalog.scope_types.count.i64(), repeated_supplied: repeats_supplied(&numbered.instances, supplied[0:supplied.count]), independent: numbered.distinct_givens and not sequences and not holds(numbered.instances.slot_scopes[0:numbered.instances.slot_scopes.count], 0)}

    public:
        # Grounds every scope, installs the instances as the scoped graph in `columns` and
        # `given`, and writes the layout; see the start of this file.
        def install_scoped(arities: view[i64], program: view[i64], ends: view[i64], slots: SlotPatterns, sequence: i64, available: view[i64], goals: view[i64], fuel: i64, charges: RuleCharges, pool: mutable view[i64], records: mutable view[i64], grounded: mutable view[i64], given: mutable view[u8], columns: mutable GraphColumns, layout: mutable view[i64]) -> ScopedLayout error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            raise PlanningError.InvalidGraph if slots.target_ends.len != slots.input_ends.len or slots.rule_slots.len != ends.len
            raise PlanningError.InvalidGraph if charges.costs.len > 0 and charges.costs.len != ends.len
            written: i64 = try ground(arities, program, ends, slots.inputs, slots.input_ends, slots.rule_slots, sequence, available, fuel, pool, records, grounded)
            order: darray[i64] = try in_rule_order(grounded[0:written], ends.len.i64())
            numbered: NumberedInstances = try numbered_instances(arities, program, ends, slots, sequence, available, goals, grounded[0:written], order[0:order.count])
            try installed(arities, program, ends, slots, charges, &numbered, sequence, grounded[0:written], order[0:order.count], given, columns, layout)
