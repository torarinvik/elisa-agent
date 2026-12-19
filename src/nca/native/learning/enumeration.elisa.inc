"""
Bottom-up enumeration of typed routes over native experts without slots. Routes are
built by size: the scope's inputs at size one, then each expert, in order, applied to routes
already kept whose sizes add up with the expert's cost. A route is kept only when its values on
the examples differ from every kept route of its type, so one route stands for each observed
class; the search stops at the first kept route of the target type whose values are the labels.
Values are computed by stepping an expert on its arguments' kept values, never by running a
route again. Every unit of work is counted as the reference enumeration counts it, and the
search stops, exhausted, when the work runs out.

Types are prefix terms over constructor identifiers with fixed arities; in an expert's
patterns `-1 - k` names its k-th variable, variables numbered in sorted name order. A kept
route is written in preorder: `-1 - p` for scope input p, or an expert's index, the universe
index of each of its variables, then the routes of its inputs.
"""
extend Native:
    public:
        # The patterns, constructor arities and type universe as a caller packs them.
        struct EnumerationTables:
            columns: view[i64]
            ends: view[i64]
            arities: view[i64]
            universe: view[i64]
            universe_ends: view[i64]

    private:
        # An expert's typed pattern and the search cost of applying it.
        struct EnumeratedPattern:
            expert: i64
            cost: i64
            variables: i64
            inputs: darray[darray[i64]]
            output: darray[i64]

        # What a search reads: experts and patterns, the type universe and the examples.
        struct EnumerationSpace:
            experts: darray[SearchExpert]
            patterns: darray[EnumeratedPattern]
            arities: darray[i64]
            universe: darray[darray[i64]]
            scope: darray[i64]
            target: i64
            # Each example's scope values, then every example's label.
            inputs: darray[darray[darray[u8]]]
            labels: darray[darray[u8]]
            value_room: i64

        struct Kept:
            kind: i64
            route: darray[i64]
            values: darray[darray[u8]]

        # Kept routes, by type and by size and type, the work done and the route found.
        struct EnumerationState:
            kept: mutable darray[Kept]
            classes: mutable darray[darray[i64]]
            layers: mutable darray[darray[darray[i64]]]
            work: mutable i64
            limit: i64
            candidates: mutable i64
            evaluations: mutable i64
            exhausted: mutable bool
            found: mutable darray[i64]

        struct Grounded:
            state: mutable EnumerationState
            bindings: darray[darray[i64]]

        # Partial bindings: each variable's matched term, empty while unbound.
        struct Matched:
            state: mutable EnumerationState
            partials: darray[darray[darray[i64]]]

        # One unit of work, or the state marked exhausted where none is left.
        def charged(state: mutable EnumerationState) -> EnumerationState:
            state.exhausted <- state.exhausted or state.work >= state.limit
            state.work <- state.work + (0 if state.exhausted else 1)
            state

        def finished_search(state: EnumerationState&) -> bool:
            state.exhausted or state.found.count > 0

        def same_term(left: darray[i64]&, right: darray[i64]&) -> bool can[Abort.Panic]:
            left.count == right.count and all index in 0..<left.count where left[index] == right[index]

        # Where the term starting at `start` ends.
        def term_end(tokens: darray[i64]&, arities: darray[i64]&, start: usize) -> usize can[Abort.Panic]:
            while pending > 0 and position < tokens.count |position: mutable usize = start, pending: mutable i64 = 1| -> position:
                pending <- pending - 1 + (arities[tokens[position].usize()] if tokens[position] >= 0 else 0)
                position <- position + 1

        # The partial binding extended so that `pattern` instantiates to the ground `term`, if
        # one does; a variable's value is the subterm it meets.
        def matching(pattern: darray[i64]&, term: darray[i64]&, arities: darray[i64]&, partial: darray[darray[i64]]&) -> darray[darray[i64]]? can[Memory.Allocate, Abort.Panic]:
            while matched and at < pattern.count |binding: mutable darray[darray[i64]] = [[token for token in value] for value in partial], at: mutable usize = 0, position: mutable usize = 0, matched: mutable bool = true| -> (binding if matched and at == pattern.count and position == term.count else null):
                if pattern[at] < 0:
                    value: darray[i64] = [token for token in term[position:term_end(term, arities, position)]]
                    matched <- binding[(-1 - pattern[at]).usize()].count == 0 or same_term(binding[(-1 - pattern[at]).usize()], value)
                    position <- position + value.count
                    binding[(-1 - pattern[at]).usize()] <- value
                else:
                    matched <- position < term.count and term[position] == pattern[at]
                    position <- position + 1
                at <- at + 1

        def universe_index(space: EnumerationSpace&, term: darray[i64]&) -> i64 can[Abort.Panic]:
            (found if found >= 0 or not same_term(kind, term) else index.i64() for index, kind in space.universe.enumerate() with found: i64 = -1)

        # The pattern with every variable replaced by its bound universe type.
        def substituted(space: EnumerationSpace&, pattern: darray[i64]&, binding: darray[i64]&) -> i64 can[Memory.Allocate, Abort.Panic]:
            instance: darray[i64] =
                for token in pattern |tokens: mutable darray[i64] = []| -> tokens:
                    if token < 0:
                        tokens.extend(space.universe[binding[(-1 - token).usize()].usize()])
                    else:
                        tokens.push(token)
            universe_index(space, instance)

        # Whether `left` orders before `right`, both universe indices in variable order.
        def before(left: darray[i64]&, right: darray[i64]&) -> bool can[Abort.Panic]:
            first: i64 = (found if found >= 0 or left[index] == right[index] else index.i64() for index in 0..<left.count with found: i64 = -1)
            first >= 0 and left[first.usize()] < right[first.usize()]

        # The bindings, sorted and without repeats, under which every input of the pattern is an
        # available type and every variable a universe type, charged as the reference charges.
        def productive(space: EnumerationSpace&, entering: EnumerationState, pattern: EnumeratedPattern&, available: darray[i64]&) -> Grounded can[Memory.Allocate, Abort.Panic]:
            matched: Matched = partials(space, entering, pattern, available)
            for partial in matched.partials |state: mutable EnumerationState = matched.state, found: mutable darray[darray[i64]] = []| -> Grounded{state: state, bindings: found}:
                break if state.exhausted
                fixed: darray[i64] = [(universe_index(space, term) if term.count > 0 else -2) for term in partial]
                continue if any index in fixed where index == -1
                free: darray[i64] = [variable.i64() for variable in 0..<fixed.count if fixed[variable] == -2]
                choices: i64 = (total * space.universe.count.i64() for _ in free with total: i64 = 1)
                for choice in 0..<choices |state, found|:
                    state <- charged(state)
                    break if state.exhausted
                    found <- inserted(found, completed(fixed, free, choice, space.universe.count.i64()))

        # Each input pattern matched against every available type in turn, one unit each.
        def partials(space: EnumerationSpace&, entering: EnumerationState, pattern: EnumeratedPattern&, available: darray[i64]&) -> Matched can[Memory.Allocate, Abort.Panic]:
            for input in pattern.inputs |state: mutable EnumerationState = entering, partial: mutable darray[darray[darray[i64]]] = [[[] for _ in 0..<pattern.variables]]| -> Matched{state: state, partials: (partial if not state.exhausted else [])}:
                partial <- for existing in partial |state, matched: mutable darray[darray[darray[i64]]] = []| -> matched:
                    for kind in available |state, matched|:
                        state <- charged(state)
                        break if state.exhausted
                        if matching(input, space.universe[kind.usize()], space.arities, existing) is binding:
                            matched.push(binding)
                break if partial.count == 0 or state.exhausted

        # The fixed variables with the free ones set by choice `choice`, the last fastest.
        def completed(fixed: darray[i64]&, free: darray[i64]&, choice: i64, size: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for slot, variable in free.enumerate() |binding: mutable darray[i64] = [index for index in fixed]| -> binding:
                binding[variable.usize()] <- (choice / (stride * size for _ in free[slot + 1:free.count] with stride: i64 = 1)) % size

        # The sorted bindings with `binding` in its place, unless it is already there.
        def inserted(sorted: darray[darray[i64]], binding: darray[i64]) -> darray[darray[i64]] can[Memory.Allocate, Abort.Panic]:
            return sorted if any existing in sorted where same_term(existing, binding)
            place: usize = (count + (1 if before(existing, binding) else 0) for existing in sorted with count: usize = 0)
            [(sorted[index] if index < place else binding if index == place else sorted[index - 1]) for index in 0..<(sorted.count + 1)]

        # The compositions of `total` into `count` positive parts, the first part slowest.
        def partitions(total: i64, count: i64) -> darray[darray[i64]] can[Memory.Allocate, Abort.Panic]:
            return ([[]] if total == 0 else []) if count == 0
            return ([[total]] if total >= 1 else []) if count == 1
            for first in 1..<(total - count + 2) |parts: mutable darray[darray[i64]] = []| -> parts:
                for rest in partitions(total - first, count - 1) |parts|:
                    parts.push([(first if index == 0 else rest[index - 1]) for index in 0..<(rest.count + 1)])

        # A candidate route: one unit, then one for each example evaluated, kept where its
        # values are new for its type, and the search's answer where they are the labels.
        def retained(space: EnumerationSpace&, entering: EnumerationState, route: darray[i64], output: i64, size: i64, pattern: i64, children: darray[i64]&) -> EnumerationState can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            started: EnumerationState = counted(charged(entering))
            return started if started.exhausted
            evaluated, results, failed_attempt =
                for example in 0..<space.labels.count |state: mutable EnumerationState = started, values: mutable darray[darray[u8]] = [], failed: mutable bool = false| -> (state, values, failed):
                    state <- charged(state)
                    break if state.exhausted
                    state.evaluations <- state.evaluations + 1
                    value: darray[u8]? =
                        arguments: darray[darray[u8]] = [state.kept[child.usize()].values[example] for child in children]
                        space.inputs[example][(-1 - route[0]).usize()] if pattern < 0 else stepped(space.experts[space.patterns[pattern.usize()].expert.usize()], arguments, space.value_room.usize())
                    if value is answer:
                        values.push(answer)
                    else:
                        failed <- true
                        break
            return evaluated if failed_attempt or evaluated.exhausted
            kept_if_new(space, evaluated, route, output, size, results)

        def counted(state: mutable EnumerationState) -> EnumerationState:
            state.candidates <- state.candidates + (0 if state.exhausted else 1)
            state

        def kept_if_new(space: EnumerationSpace&, state: mutable EnumerationState, route: darray[i64], output: i64, size: i64, values: darray[darray[u8]]) -> EnumerationState can[Memory.Allocate, Abort.Panic]:
            return state if any index in state.classes[output.usize()] where all example in 0..<values.count where same_bytes(state.kept[index.usize()].values[example], values[example])
            # Both indexes name the next slot before the candidate is appended.
            state.classes[output.usize()] <-
                members: mutable darray[i64] = state.classes[output.usize()]
                members <- members.push(state.kept.count.i64())
                members
            state.layers[size.usize()][output.usize()] <-
                members: mutable darray[i64] = state.layers[size.usize()][output.usize()]
                members <- members.push(state.kept.count.i64())
                members
            state.kept <-
                candidates: mutable darray[Kept] = state.kept
                candidates <- candidates.push(Kept{kind: output, route: route, values: values})
                candidates
            state.found <- route if output == space.target and all example in 0..<values.count where same_bytes(values[example], space.labels[example]) else []
            state

        # Every size up to `largest`: the scope's inputs at size one, then each pattern.
        def enumerated(space: EnumerationSpace&, entering: EnumerationState, largest: i64) -> EnumerationState can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            for size in 1..<(largest + 1) |state: mutable EnumerationState = entering| -> state:
                state <- for position, kind in space.scope.enumerate() |state| -> state:
                    break if size != 1 or finished_search(state)
                    state <-
                        route: darray[i64] = [-1 - position.i64()]
                        none: darray[i64] = []
                        retained(space, state, route, kind, 1, -1, none)
                break if finished_search(state)
                available: darray[i64] = [kind.i64() for kind in 0..<space.universe.count if any layer in 1..<size where state.layers[layer.usize()][kind].count > 0]
                state <- for index, pattern in space.patterns.enumerate() |state| -> state:
                    continue if size < pattern.cost + pattern.inputs.count.i64()
                    grounded: Grounded = productive(space, state, pattern, available)
                    state <- applied_all(space, grounded.state, index.i64(), pattern, grounded.bindings, size)
                    break if finished_search(state)
                break if finished_search(state)

        # Each binding's instance applied to every choice of kept routes whose sizes add up.
        def applied_all(space: EnumerationSpace&, entering: EnumerationState, index: i64, pattern: EnumeratedPattern&, bindings: darray[darray[i64]]&, size: i64) -> EnumerationState can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            for binding in bindings |state: mutable EnumerationState = entering| -> state:
                state <- applied_binding(space, state, index, pattern, binding, size)
                break if finished_search(state)

        # One ground instance applied to kept routes, every split of its size among its inputs.
        def applied_binding(space: EnumerationSpace&, entering: EnumerationState, index: i64, pattern: EnumeratedPattern&, binding: darray[i64]&, size: i64) -> EnumerationState can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            output: i64 = substituted(space, pattern.output, binding)
            inputs: darray[i64] = [substituted(space, input, binding) for input in pattern.inputs]
            return entering if output < 0 or any kind in inputs where kind < 0
            for sizes in partitions(size - pattern.cost, inputs.count.i64()) |state: mutable EnumerationState = entering| -> state:
                state <- applied_sizes(space, state, index, binding, output, inputs, sizes, size)
                break if finished_search(state)

        # The instance applied to every choice of kept routes of the sizes `sizes`, the last
        # input fastest.
        def applied_sizes(space: EnumerationSpace&, entering: EnumerationState, index: i64, binding: darray[i64]&, output: i64, inputs: darray[i64]&, sizes: darray[i64]&, size: i64) -> EnumerationState can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            candidates: darray[darray[i64]] = [[entry for entry in entering.layers[sizes[input].usize()][inputs[input].usize()]] for input in 0..<inputs.count]
            for choice in 0..<(total * options.count.i64() for options in candidates with total: i64 = 1) |state: mutable EnumerationState = entering| -> state:
                state <-
                    children: darray[i64] = chosen(candidates, choice)
                    retained(space, state, applied_entry(state, index, binding, children), output, size, index, children)
                break if finished_search(state)

        def applied_entry(state: EnumerationState&, index: i64, binding: darray[i64]&, children: darray[i64]&) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for child in children |route: mutable darray[i64] = [(index if position == 0 else binding[position - 1]) for position in 0..<(binding.count + 1)]| -> route:
                route.extend(state.kept[child.usize()].route)

        def enumerated_pattern(columns: view[i64], first: usize, experts: i64) -> EnumeratedPattern error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            raise EpisodeError.InvalidContract if first + 4 > columns.len or columns[first] < 0 or columns[first] >= experts or columns[first + 1] < 1 or columns[first + 2] < 0 or columns[first + 3] < 0
            terms: darray[darray[i64]] = try read_terms(columns, first + 4, columns[first + 3] + 1)
            EnumeratedPattern{expert: columns[first], cost: columns[first + 1], variables: columns[first + 2], inputs: [terms[index] for index in 0..<(terms.count - 1)], output: terms[terms.count - 1]}

        # `count` terms, each its length and then its tokens, starting at `first`.
        def read_terms(columns: view[i64], first: usize, count: i64) -> darray[darray[i64]] error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            for _ in 0..<count |terms: mutable darray[darray[i64]] = [], at: mutable usize = first| -> terms:
                raise EpisodeError.InvalidContract if at >= columns.len or columns[at] < 1 or at + 1 + columns[at].usize() > columns.len
                terms.push([token for token in columns[(at + 1):(at + 1 + columns[at].usize())]])
                at <- at + 1 + columns[at].usize()

    public:
        # Many searches sharing experts, patterns, universe and contract, one for each target:
        # target t's examples end at example `target_ends[t]`. Each search's first route of the
        # target type whose values are the labels is written to `routes`, ending at
        # `route_ends[t]` and empty where none was found or its work ran out. Returns the entries
        # written, or -2 minus the entries needed. Pattern p's columns, up to `pattern_ends[p]`,
        # are its expert, cost, variable count, input count, then each input pattern and the
        # output pattern as a length and tokens. Universe type t is
        # `universe[universe_ends[t - 1]:universe_ends[t]]`. Each example's values are its scope
        # values and then its label. `counters[5 t:5 t + 5]` receive search t's work, candidates,
        # evaluations, kept routes and whether its work ran out.
        def enumerate_routes(paths: view[u8], path_ends: view[i64], tables: EnumerationTables, scope: view[i64], target: i64, values: view[u8], value_ends: view[i64], target_ends: view[i64], largest: i64, work: i64, value_room: i64, routes: mutable view[i64], route_ends: mutable view[i64], counters: mutable view[i64]) -> i64 error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            can WitnessOutput with BoundedWitnesses(routes):
                written: i64 = (try enumerate_route_results(paths, path_ends, tables, scope, target, values, value_ends, target_ends, largest, work, value_room, route_ends, counters) can Global{Read,Write}).i64()
                return written if written.usize() <= routes.len else -2 - written

        def enumerate_routes_packed(paths: view[u8], path_ends: view[i64], tables: EnumerationTables, scope: view[i64], target: i64, values: view[u8], value_ends: view[i64], target_ends: view[i64], largest: i64, work: i64, value_room: i64, room: usize, route_ends: mutable view[i64], counters: mutable view[i64]) -> darray[u8] error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise EpisodeError.ResourceLimit if room > MaxWitnessWords
            output: mutable darray[u8] = []
            output <- output.reserve(room * size_of(i64))
            _ = |output, route_ends, counters|
                can WitnessOutput with PackedWitnesses(&output):
                    _ = try enumerate_route_results(paths, path_ends, tables, scope, target, values, value_ends, target_ends, largest, work, value_room, route_ends, counters) can[Global{Read,Write}, Unsafe.PointerCast]
            output

    private:
        def enumerate_route_results(paths: view[u8], path_ends: view[i64], tables: EnumerationTables, scope: view[i64], target: i64, values: view[u8], value_ends: view[i64], target_ends: view[i64], largest: i64, work: i64, value_room: i64, route_ends: mutable view[i64], counters: mutable view[i64]) -> usize error[EpisodeError] can[WitnessOutput, Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise EpisodeError.InvalidContract if:
                largest < 1 or work < 1 or value_room < 1 or tables.universe_ends.len == 0 or value_ends.len % (scope.len + 1) != 0 or route_ends.len != target_ends.len or counters.len != 5 * target_ends.len
                target < 0 or target.usize() >= tables.universe_ends.len or any kind in scope where kind < 0 or kind.usize() >= tables.universe_ends.len
                not all index in 0..<target_ends.len where target_ends[index] > (target_ends[index - 1] if index > 0 else 0) and target_ends[index].usize() <= value_ends.len / (scope.len + 1)
            try check_packed(values, value_ends)
            searched: darray[EnumerationState] =
                library: EnumerationSpace = try enumeration_space(paths, path_ends, tables, scope, target, value_room) can Global{Read,Write}
                [enumerated_target(library, values, value_ends, (target_ends[index - 1] if index > 0 else 0).usize(), target_ends[index].usize(), largest, work) for index in 0..<target_ends.len]
            raise EpisodeError.ReleaseFailed if not (settled() can Global{Read,Write})
            for index, state in searched.enumerate() |route_ends, counters, written: mutable usize = 0| -> written:
                counters[5 * index] <- state.work
                counters[5 * index + 1] <- state.candidates
                counters[5 * index + 2] <- state.evaluations
                counters[5 * index + 3] <- state.kept.count.i64()
                counters[5 * index + 4] <- 1 if state.exhausted else 0
                raise EpisodeError.ResourceLimit if state.found.count > MaxWitnessWords - written
                WitnessOutput.write(written, state.found[:])
                written <- written + state.found.count
                route_ends[index] <- written.i64()

        # The shared library with one target's examples, `first` up to `last`, searched afresh.
        def enumerated_target(library: EnumerationSpace&, values: view[u8], value_ends: view[i64], first: usize, last: usize, largest: i64, work: i64) -> EnumerationState can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            space: EnumerationSpace =
                width: usize = library.scope.count + 1
                EnumerationSpace{experts: [expert for expert in library.experts], patterns: [pattern for pattern in library.patterns], arities: [arity for arity in library.arities], universe: [kind for kind in library.universe], scope: [kind for kind in library.scope], target: library.target, inputs: [[value_at(values, value_ends, example * width + position) for position in 0..<library.scope.count] for example in first..<last], labels: [value_at(values, value_ends, example * width + library.scope.count) for example in first..<last], value_room: library.value_room}
            enumerated(space, EnumerationState{kept: [], classes: [[] for _ in space.universe], layers: [[[] for _ in space.universe] for _ in 0..<(largest + 1)], work: 0, limit: work, candidates: 0, evaluations: 0, exhausted: false, found: []}, largest)

        # Experts, patterns and the universe, with no examples yet.
        def enumeration_space(paths: view[u8], path_ends: view[i64], tables: EnumerationTables, scope: view[i64], target: i64, value_room: i64) -> EnumerationSpace error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            library: EnumerationSpace = try enumeration_library([(try search_expert(paths, path_ends, index) can Global{Read,Write}) for index in 0..<path_ends.len], tables, value_room)
            EnumerationSpace{experts: library.experts, patterns: library.patterns, arities: library.arities, universe: library.universe, scope: [kind for kind in scope], target: target, inputs: [], labels: [], value_room: value_room}

        # The experts, and the patterns and universe the tables pack, with no scope or examples;
        # empty tables give no patterns. An answer longer than `value_room` bytes is a failure.
        def enumeration_library(experts: darray[SearchExpert], tables: EnumerationTables, value_room: i64) -> EnumerationSpace error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            raise EpisodeError.InvalidContract if (tables.universe_ends[tables.universe_ends.len - 1] if tables.universe_ends.len > 0 else 0).usize() != tables.universe.len or any token in tables.universe where token < 0 or token.usize() >= tables.arities.len
            EnumerationSpace{experts: experts, patterns: [try enumerated_pattern(tables.columns, (tables.ends[index - 1] if index > 0 else 0).usize(), experts.count.i64()) for index in 0..<tables.ends.len], arities: [arity for arity in tables.arities], universe: [[token for token in tables.universe[(tables.universe_ends[kind - 1] if kind > 0 else 0).usize():tables.universe_ends[kind].usize()]] for kind in 0..<tables.universe_ends.len], scope: [], target: -1, inputs: [], labels: [], value_room: value_room}
