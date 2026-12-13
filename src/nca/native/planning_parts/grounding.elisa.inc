"""
Ground instances of rules whose type variables all occur in their inputs, in every scope
a slot opens (THEORY §2.19). The root scope's givens come first; each instance with slots
then binds a tuple of slot inputs, and every distinct tuple is a scope of its own, derived
in first-seen order. Each scope is derived as Specialize::derive lays out one scope, into
its own regions of `pool` and `records`.

Slot bodies and map bodies are planned with one less fuel than the node that opens them,
so a scope that a scope of fuel f opens has fuel f - 1, and breadth-first discovery meets
each scope first at its largest fuel. Every sequence a scope derives opens the scope of its
element, where a map body over it is planned.

A map over `seq[e]` makes `seq[t]` of every term `t` the scope of `e` derives, so each
such result becomes a given of the scope that holds `seq[e]`, and the scopes are derived
again. A result first found in round r rests on r + 1 nested maps, so it is deeper than r;
with `fuel` + 1 rounds every result a route within `fuel` can use is a given, and the
instances are a superset of those such routes use.

The output holds each distinct instance of the last round once, in the order first met:
its word count, its rule, then each binding's length and words.

A rule's slot patterns lie in `slot_program`, numbered with the rule's own variables:
slot s of the rules is `slot_program[slot_ends[s - 1]:slot_ends[s]]`, the patterns of its
inputs back to back, and rule r owns slots `rule_slots[r - 1]..<rule_slots[r]`.
"""

# A scope in one round: its key's number among the scope keys, its fuel, and its regions of
# the pool and the records.
struct ScopeRow:
    key: i64
    fuel: i64
    pool_start: i64
    terms: i64
    records_start: i64
    records: i64

# The words one record of a rule takes after its rule and target: its binding spans, then
# one term per input.
struct RuleShape:
    bindings: i64
    inputs: i64

# What the rounds share: every scope key met, numbered in the order first met; the map
# results, each its scope's key number then the result's words; and the first map result of
# each key number and the next of each result, or -1.
struct Grounding:
    keys: mutable WordTable
    results: mutable WordTable
    first_result: mutable darray[i64]
    next_result: mutable darray[i64]

# One round's scopes in the order met, and each key number's place among them, or -1.
struct Round:
    rows: mutable darray[ScopeRow]
    positions: mutable darray[i64]

extend Specialize:
    private:
        def shapes(arities: view[i64], program: view[i64], ends: view[i64]) -> darray[RuleShape] error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            for rule, stop in ends.enumerate() |shapes: mutable darray[RuleShape] = []| -> shapes:
                start: i64 = ends[rule - 1] if rule > 0 else 0
                raise PlanningError.InvalidGraph if stop <= start or stop.usize() > program.len
                inputs: i64 =
                    while cursor < stop |cursor: mutable i64 = try end_of(program, arities, start), count: mutable i64 = 0| -> count:
                        cursor <- try end_of(program, arities, cursor)
                        count += 1
                shapes.push(RuleShape{bindings: 2 * readiness(program[start:stop]), inputs: inputs})

        # The slot's input terms back to back: its patterns with the record's bindings,
        # which are spans of `pool`.
        def slot_key(patterns: view[i64], bindings: view[i64], pool: view[i64]) -> darray[i64] error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            for token in patterns |key: mutable darray[i64] = []| -> key:
                if token >= 0:
                    key.push(token)
                else:
                    index: usize = (2 * (-1 - token)).usize()
                    raise PlanningError.InvalidGraph if index + 1 >= bindings.len
                    key.extend(pool[bindings[index]:bindings[index + 1]])

        # The scope's givens: its key, then the map results kept for it.
        def givens_of(state: Grounding&, key: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            while result >= 0 |result: mutable i64 = state.first_result[key], givens: mutable darray[i64] = [word for word in WordTables::entry(&state.keys, key)]| -> givens:
                # A result's first word is its scope's key number.
                givens.extend(state.results.words[state.results.starts[result] + 1:state.results.starts[result + 1]])
                result <- state.next_result[result]

        # Numbers the scope key `words` and, unless this round has its scope, appends the
        # scope with `fuel`.
        def meet(words: view[i64], fuel: i64, state: mutable Grounding, round: mutable Round) -> (state: Grounding, round: Round) can[Memory.Allocate, Abort.Panic]:
            known: i64 = WordTables::find(&state.keys, words)
            if known >= 0:
                (state, admitted(round, known, fuel))
            else:
                number: i64 = WordTables::count(&state.keys)
                (registered(state, words), admitted(round, number, fuel))

        # The state with the new scope key `words` numbered next.
        def registered(state: mutable Grounding, words: view[i64]) -> Grounding can[Memory.Allocate, Abort.Panic]:
            state.keys <- WordTables::appended(state.keys, words)
            state.first_result.push(-1)
            state

        # The round with the scope of key `number` and `fuel` appended unless it has it.
        def admitted(round: mutable Round, number: i64, fuel: i64) -> Round can[Memory.Allocate, Abort.Panic]:
            if number == round.positions.count.i64():
                round.positions.push(-1)
            if round.positions[number] < 0:
                round.positions[number] <- round.rows.count.i64()
                round.rows.push(ScopeRow{key: number, fuel: fuel, pool_start: 0, terms: 0, records_start: 0, records: 0})
            round

        # Meets, with `fuel`, the scope of each slot the scope's records bind.
        def open_slots(region: view[i64], derived: view[i64], shapes: view[RuleShape], slot_program: view[i64], slot_ends: view[i64], rule_slots: view[i64], fuel: i64, state: mutable Grounding, round: mutable Round) -> (state: Grounding, round: Round) error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            while cursor < derived.len.i64() |cursor: mutable i64 = 0, state, round| -> (state, round):
                shape, first_slot, last_slot =
                    rule: i64 = derived[cursor]
                    raise PlanningError.InvalidGraph if rule < 0 or rule.usize() >= shapes.len
                    (shapes[rule], rule_slots[rule - 1] if rule > 0 else 0, rule_slots[rule])
                rebind state, round =
                    bindings: view[i64] = derived[cursor + 2:cursor + 2 + shape.bindings]
                    for slot in first_slot..<last_slot |opened: mutable Grounding = state, met: mutable Round = round| -> (opened, met):
                        rebind opened, met =
                            key: darray[i64] = try slot_key(slot_program[(slot_ends[slot - 1] if slot > 0 else 0):slot_ends[slot]], bindings, region)
                            meet(key[0:key.count], fuel, opened, met)
                cursor += 2 + shape.bindings + shape.inputs

        # Meets, with `fuel`, the scope of the element of each sequence among the scope's
        # terms, `sequence` being the sequence constructor (negative when there is none).
        def open_maps(region: view[i64], sequence: i64, fuel: i64, state: mutable Grounding, round: mutable Round) -> (state: Grounding, round: Round) can[Memory.Allocate, Abort.Panic]:
            while offset < region.len.i64() |offset: mutable i64 = 0, state, round| -> (state, round):
                if sequence >= 0 and region[offset + 1] == sequence:
                    rebind state, round =
                        meet(region[offset + 2:region[offset]], fuel, state, round)
                offset <- region[offset]

        # Derives the round's scope at `index` into the pool and records from `pool_used` and
        # `records_used` on, and meets the scopes it opens.
        def derive_scope(arities: view[i64], program: view[i64], ends: view[i64], slot_program: view[i64], slot_ends: view[i64], rule_slots: view[i64], rules: view[RuleShape], sequence: i64, index: i64, pool_used: i64, records_used: i64, state: mutable Grounding, round: mutable Round, pool: mutable view[i64], records: mutable view[i64]) -> (state: Grounding, round: Round) error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            current: ScopeRow = round.rows[index]
            space: Specialization =
                givens: darray[i64] = givens_of(&state, current.key)
                try derive(arities, program, ends, givens[0:givens.count], current.fuel, pool[pool_used:pool.len], records[records_used:records.len])
            round.rows[index] <- ScopeRow{key: current.key, fuel: current.fuel, pool_start: pool_used, terms: space.terms, records_start: records_used, records: space.records}
            try opened(pool[pool_used:pool_used + space.terms], records[records_used:records_used + space.records], rules, slot_program, slot_ends, rule_slots, sequence, current.fuel - 1, state, round)

        # Meets, with `fuel`, the scopes a scope's slots and sequences open, unless `fuel` is
        # negative.
        def opened(region: view[i64], derived: view[i64], rules: view[RuleShape], slot_program: view[i64], slot_ends: view[i64], rule_slots: view[i64], sequence: i64, fuel: i64, state: mutable Grounding, round: mutable Round) -> (state: Grounding, round: Round) error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            return (state, round) if fuel < 0
            rebind state, round =
                try open_slots(region, derived, rules, slot_program, slot_ends, rule_slots, fuel, state, round)
            open_maps(region, sequence, fuel, state, round)

        # Derives each scope met from the givens `available`, in the order met.
        def derive_scopes(arities: view[i64], program: view[i64], ends: view[i64], slot_program: view[i64], slot_ends: view[i64], rule_slots: view[i64], rules: view[RuleShape], sequence: i64, available: view[i64], fuel: i64, state: mutable Grounding, pool: mutable view[i64], records: mutable view[i64]) -> (state: Grounding, round: Round) error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            rebind state, first: Round =
                meet(available, fuel, state, Round{rows: [], positions: [-1 for _ in 0..<WordTables::count(&state.keys)]})
            while index < round.rows.count.i64() |index: mutable i64 = 0, pool_used: mutable i64 = 0, records_used: mutable i64 = 0, state, round: mutable Round = first, pool, records| -> (state, round):
                rebind state, round =
                    try derive_scope(arities, program, ends, slot_program, slot_ends, rule_slots, rules, sequence, index, pool_used, records_used, state, round, pool, records)
                pool_used <- round.rows[index].pool_start + round.rows[index].terms
                records_used <- round.rows[index].records_start + round.rows[index].records
                index += 1

        # The terms of the pool region `region`, interned.
        def terms_of(region: view[i64]) -> WordTable can[Memory.Allocate, Abort.Panic]:
            while offset < region.len.i64() |offset: mutable i64 = 0, table: mutable WordTable = WordTables::empty()| -> table:
                table <- WordTables::interned(table, region[offset + 1:region[offset]])
                offset <- region[offset]

        # Keeps, for the scope with key number `parent_key` and terms `held`, the map result
        # `seq[t]` of each term `t` of the scope `child`, unless it holds or keeps it already.
        def keep_results(sequence: i64, pool: view[i64], child: ScopeRow, parent_key: i64, held: WordTable&, added: i64, state: mutable Grounding) -> (added: i64, state: Grounding) can[Memory.Allocate, Abort.Panic]:
            region: view[i64] = pool[child.pool_start:child.pool_start + child.terms]
            while offset < region.len.i64() |offset: mutable i64 = 0, added: mutable i64 = added, state| -> (added, state):
                rebind added, state =
                    entry: darray[i64] =
                        built: mutable darray[i64] = [parent_key, sequence]
                        built.extend(region[offset + 1:region[offset]])
                        built
                    if WordTables::find(held, entry[1:entry.count]) < 0 and WordTables::find(&state.results, entry[0:entry.count]) < 0:
                        (added + 1, keep(state, parent_key, entry[0:entry.count]))
                    else:
                        (added, state)
                offset <- region[offset]

        # The state with the new map result `entry` kept as the newest of the scope
        # `parent_key`.
        def keep(state: mutable Grounding, parent_key: i64, entry: view[i64]) -> Grounding can[Memory.Allocate, Abort.Panic]:
            state.next_result.push(state.first_result[parent_key])
            state.first_result[parent_key] <- WordTables::count(&state.results)
            state.results <- WordTables::appended(state.results, entry)
            state

        # Keeps the results of the maps over every sequence each scope of the round holds,
        # and gives how many are new.
        def map_results(sequence: i64, pool: view[i64], round: Round&, state: mutable Grounding) -> (added: i64, state: Grounding) can[Memory.Allocate, Abort.Panic]:
            for parent in round.rows |added: mutable i64 = 0, state| -> (added, state):
                rebind added, state =
                    region: view[i64] = pool[parent.pool_start:parent.pool_start + parent.terms]
                    held: WordTable = terms_of(region)
                    while offset < region.len.i64() |offset: mutable i64 = 0, found: mutable i64 = added, kept: mutable Grounding = state| -> (found, kept):
                        rebind found, kept =
                            child: i64 =
                                number: i64 = WordTables::find(&kept.keys, region[offset + 2:region[offset]]) if region[offset + 1] == sequence else -1
                                round.positions[number] if number >= 0 else -1
                            if child >= 0:
                                keep_results(sequence, pool, round.rows[child], parent.key, &held, found, kept)
                            else:
                                (found, kept)
                        offset <- region[offset]

        # An instance's words: its rule, then each binding's length and words.
        def instance_words(rule: i64, bindings: view[i64], region: view[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for name in 0..<(bindings.len / 2) |words: mutable darray[i64] = [rule]| -> words:
                start: i64 = bindings[2 * name]
                stop: i64 = bindings[2 * name + 1]
                words.push(stop - start)
                words.extend(region[start:stop])

        # Writes each instance among one scope's records that `instances` lacks, as its word
        # count and words, from `used` on; gives the table and the words used.
        def emit_scope(region: view[i64], derived: view[i64], rules: view[RuleShape], instances: mutable WordTable, used: i64, output: mutable view[i64]) -> (instances: WordTable, used: i64) error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            while cursor < derived.len.i64() |cursor: mutable i64 = 0, instances, used: mutable i64 = used, output| -> (instances, used):
                shape: RuleShape =
                    rule: i64 = derived[cursor]
                    raise PlanningError.InvalidGraph if rule < 0 or rule.usize() >= rules.len
                    rules[rule]
                rebind instances, used =
                    words: darray[i64] = instance_words(derived[cursor], derived[cursor + 2:cursor + 2 + shape.bindings], region)
                    if WordTables::find(&instances, words[0:words.count]) < 0:
                        raise PlanningError.ResourceLimit if used + 1 + words.count.i64() > output.len.i64()
                        output[used] <- words.count.i64()
                        for offset, word in words.enumerate() |output|:
                            output[used + 1 + offset.i64()] <- word
                        (WordTables::appended(instances, words[0:words.count]), used + 1 + words.count.i64())
                    else:
                        (instances, used)
                cursor += 2 + shape.bindings + shape.inputs

        # Writes each distinct instance among the round's records once and gives the words
        # written.
        def emit(round: Round&, pool: view[i64], records: view[i64], rules: view[RuleShape], output: mutable view[i64]) -> i64 error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            for row in round.rows |instances: mutable WordTable = WordTables::empty(), written: mutable i64 = 0, output| -> written:
                rebind instances, written =
                    try emit_scope(pool[row.pool_start:row.pool_start + row.terms], records[row.records_start:row.records_start + row.records], rules, instances, written, output)

    public:
        # Grounds every scope, in rounds until the map results settle, and writes each
        # distinct instance of the last round to `output`; gives the words written.
        def ground(arities: view[i64], program: view[i64], ends: view[i64], slot_program: view[i64], slot_ends: view[i64], rule_slots: view[i64], sequence: i64, available: view[i64], fuel: i64, pool: mutable view[i64], records: mutable view[i64], output: mutable view[i64]) -> i64 error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            raise PlanningError.InvalidGraph if fuel < 0 or rule_slots.len != ends.len or (sequence >= 0 and sequence.usize() >= arities.len)
            raise PlanningError.InvalidGraph if (rule_slots[rule_slots.len - 1] if rule_slots.len > 0 else 0) != slot_ends.len.i64()
            rules: darray[RuleShape] = try shapes(arities, program, ends)
            last: Round =
                for _ in 0..<(fuel + 1) |state: mutable Grounding = Grounding{keys: WordTables::empty(), results: WordTables::empty(), first_result: [], next_result: []}, latest: mutable Round = Round{rows: [], positions: []}, pool, records| -> latest:
                    rebind state, latest =
                        try derive_scopes(arities, program, ends, slot_program, slot_ends, rule_slots, rules[0:rules.count], sequence, available, fuel, state, pool, records)
                    # The tables count against the same budget as the pool.
                    raise PlanningError.ResourceLimit if state.keys.words.count + state.results.words.count > pool.len
                    rebind added: i64, state =
                        if sequence >= 0:
                            map_results(sequence, pool, &latest, state)
                        else:
                            (0, state)
                    break if added == 0
            try emit(&last, pool, records, rules[0:rules.count], output)
