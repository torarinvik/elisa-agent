"""
Iterative deepening of the witness search, as `fit_witness` in nca-structural-experts runs it,
in one native call for many targets. Round r searches to depth min(largest depth, r + 2) with
`first_fallback * 4^r` expansions, its fallbacks capped at `first_fallback`, doubled each round
until the largest depth is reached and multiplied by four after; the round that reaches the
largest depth with both caps at least what is left is the last. All rounds share one work
limit, charged with every expansion, every hint value computed and every fallback's work;
hint values are computed once for a goal's scope, and a fallback that failed on a goal is not
run again there with no more work. Unlike Python, the native search charges no work for a
witness's progress or for checking a route on an example: native witnesses report no progress.
"""
extend Native:
    private:
        # What every round of one search shares.
        struct SharedWork:
            work: mutable i64
            limit: i64
            cap: mutable i64
            failed: mutable darray[FailedFallback]
            hints: mutable darray[HintColumns]
            questions: mutable Questions

        # A goal the fallback found nothing for, and the most work it was allowed then.
        struct FailedFallback:
            goal: Goal
            allowed: i64

        # The hint values of type `kind` on a goal's scope and inputs.
        struct HintColumns:
            scope: darray[i64]
            inputs: darray[darray[darray[u8]]]
            kind: i64
            columns: darray[darray[darray[u8]]]

        # The hints of every input, with the state that paid for them, and whether the work
        # lasted for all of them.
        struct Charged:
            solved: Solved
            candidates: darray[darray[darray[darray[u8]]]]
            complete: bool

        # The library with the oracle at `oracle_path`, if one is named, allowed `query_limit`
        # answers in each search.
        def asking_library(library: SearchContext, oracle_path: view[u8], query_limit: i64) -> SearchContext error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            return library if oracle_path.len == 0
            oracle: Loaded? = load(try library_path(oracle_path), "nca_oracle_v1") can Global{Read,Write}
            raise EpisodeError.Unavailable if oracle == null
            SearchContext{experts: library.experts, rules: library.rules, fallback: library.fallback, fallback_size: library.fallback_size, fallback_work: library.fallback_work, hinted: library.hinted, oracle: oracle, query_limit: query_limit}

        # No work limit, the fallback capped at `cap`: a single search for `task` without rounds.
        def unlimited(cap: i64, task: Goal&) -> SharedWork can[Memory.Allocate, Abort.Panic]:
            SharedWork{work: 0, limit: 1 << 62, cap: cap, failed: [], hints: [], questions: Questions{tasks: [task], labels: 0, answered: []}}

        # The most work a fallback may spend now: its cap or the shared work left, if less.
        def fallback_allowance(shared: SharedWork&) -> i64:
            shared.cap if shared.cap < shared.limit - shared.work else shared.limit - shared.work

        def failed_before(shared: SharedWork&, goal: Goal&, allowed: i64) -> bool can[Abort.Panic]:
            any failure in shared.failed where failure.allowed >= allowed and same_goal(failure.goal, goal)

        # The hint values of each type in `kinds`, charged one unit for each candidate on each
        # example the first time a goal's scope needs them; none past the work limit.
        def charged_hints(context: SearchContext&, entering: Solved, goal: Goal&, kinds: darray[i64]&) -> Charged can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            for kind in kinds |solved: mutable Solved = entering, candidates: mutable darray[darray[darray[darray[u8]]]] = [], complete: mutable bool = true| -> Charged{solved: solved, candidates: candidates, complete: complete}:
                fresh, columns =
                    cached: i64 = (found if found >= 0 or entry.kind != kind or not same_scope(entry, goal) else index.i64() for index, entry in solved.state.shared.hints.enumerate() with found: i64 = -1)
                    (false, [[[byte for byte in value] for value in column] for column in solved.state.shared.hints[cached].columns]) if cached >= 0 else (true, hint_columns(context, goal, kind))
                solved.state.shared.work <- solved.state.shared.work + (goal.answers.count.i64() * ((count + 1 for kind_at in goal.scope if kind_at == kind with count: i64 = 0) + (count + 1 for rule in context.rules if rule.phase == RulePhase.Constant and rule.output == kind with count: i64 = 0)) if fresh else 0)
                if solved.state.shared.work > solved.state.shared.limit:
                    solved.state.shared.work <- solved.state.shared.limit
                    complete <- false
                    break
                solved.state.shared.hints.push(HintColumns{scope: [each for each in goal.scope], inputs: [[[byte for byte in value] for value in example] for example in goal.inputs], kind: kind, columns: [[[byte for byte in value] for value in column] for column in columns]}) if fresh
                candidates.push(columns)

        def same_scope(entry: HintColumns&, goal: Goal&) -> bool can[Abort.Panic]:
            entry.scope.count == goal.scope.count and entry.inputs.count == goal.inputs.count and (all position in 0..<goal.scope.count where entry.scope[position] == goal.scope[position]) and (all example in 0..<goal.inputs.count where all position in 0..<goal.scope.count where same_bytes(entry.inputs[example][position], goal.inputs[example][position]))

        # `value` multiplied by `factor`, held at `ceiling` once it reaches it.
        def grown(value: i64, factor: i64, ceiling: i64) -> i64:
            ceiling if value >= ceiling / factor else value * factor

        # One search's route by deepening rounds, the work it spent and the expansions it used.
        def deepened(library: SearchContext&, target: Goal&, largest: i64, expansions: i64, work: i64, first_fallback: i64) -> (route: darray[i64], work: i64, expansions: i64) can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            while true |solved: mutable Solved = Solved{state: SearchState{memo: [], active: [], remaining: 0, shared: SharedWork{work: 0, limit: work, cap: first_fallback, failed: [], hints: [], questions: Questions{tasks: [target], labels: 0, answered: []}}}, route: [], stopped: false}, depth: mutable i64 = (largest if largest < 2 else 2), allowance: mutable i64 = first_fallback, used: mutable i64 = 0, offered: mutable i64 = 0, last: mutable bool = false| -> (solved.route, solved.state.shared.work, used):
                break if solved.state.shared.work >= work or used >= expansions
                last <- depth == largest and solved.state.shared.cap >= work - solved.state.shared.work and allowance >= expansions - used
                solved.state.shared.cap <- (work if solved.state.shared.cap >= work - solved.state.shared.work else solved.state.shared.cap)
                offered <- (allowance if allowance < expansions - used else expansions - used)
                solved <- solve(library, Solved{state: SearchState{memo: [], active: [], remaining: offered, shared: solved.state.shared}, route: [], stopped: false}, target, depth)
                used <- used + offered - solved.state.remaining
                break if solved.route.count > 0 or last
                solved.state.shared.cap <- grown(solved.state.shared.cap, (4 if depth == largest else 2), work)
                depth <- (largest if depth + 1 > largest else depth + 1)
                allowance <- grown(allowance, 4, expansions)

    public:
        # `search_witnesses` by deepening rounds (see above) to depth `largest` at most, with at
        # most `expansions` expansions and `work` work for each search and fallbacks first
        # capped at `first_fallback`. `counters` gets each search's work and expansions.
        def fit_witnesses(paths: view[u8], path_ends: view[i64], shapes: view[i64], rule_columns: view[i64], rule_ends: view[i64], patterns: EnumerationTables, fallback_size: i64, value_room: i64, hinted: bool, scope: view[i64], goal: i64, values: view[u8], value_ends: view[i64], target_ends: view[i64], largest: i64, expansions: i64, work: i64, first_fallback: i64, oracle_path: view[u8], query_limit: i64, routes: mutable view[i64], route_ends: mutable view[i64], counters: mutable view[i64]) -> i64 error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            can WitnessOutput with BoundedWitnesses(routes):
                written: i64 = (try fit_witness_routes(paths, path_ends, shapes, rule_columns, rule_ends, patterns, fallback_size, value_room, hinted, scope, goal, values, value_ends, target_ends, largest, expansions, work, first_fallback, oracle_path, query_limit, route_ends, counters) can Global{Read,Write}).i64()
                return written if written.usize() <= routes.len else -2 - written

        def fit_witnesses_packed(paths: view[u8], path_ends: view[i64], shapes: view[i64], rule_columns: view[i64], rule_ends: view[i64], patterns: EnumerationTables, fallback_size: i64, value_room: i64, hinted: bool, scope: view[i64], goal: i64, values: view[u8], value_ends: view[i64], target_ends: view[i64], largest: i64, expansions: i64, work: i64, first_fallback: i64, oracle_path: view[u8], query_limit: i64, room: usize, route_ends: mutable view[i64], counters: mutable view[i64]) -> darray[u8] error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise EpisodeError.ResourceLimit if room > MaxWitnessWords
            output: mutable darray[u8] = []
            output <- output.reserve(room * size_of(i64))
            _ = |output, route_ends, counters|
                can WitnessOutput with PackedWitnesses(&output):
                    _ = try fit_witness_routes(paths, path_ends, shapes, rule_columns, rule_ends, patterns, fallback_size, value_room, hinted, scope, goal, values, value_ends, target_ends, largest, expansions, work, first_fallback, oracle_path, query_limit, route_ends, counters) can[Global{Read,Write}, Unsafe.PointerCast]
            output

    private:
        def fit_witness_routes(paths: view[u8], path_ends: view[i64], shapes: view[i64], rule_columns: view[i64], rule_ends: view[i64], patterns: EnumerationTables, fallback_size: i64, value_room: i64, hinted: bool, scope: view[i64], goal: i64, values: view[u8], value_ends: view[i64], target_ends: view[i64], largest: i64, expansions: i64, work: i64, first_fallback: i64, oracle_path: view[u8], query_limit: i64, route_ends: mutable view[i64], counters: mutable view[i64]) -> usize error[EpisodeError] can[WitnessOutput, Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise EpisodeError.InvalidContract if:
                query_limit < 0
                largest < 1 or expansions < 1 or work < 1 or first_fallback < 1 or fallback_size < 0 or value_room < 1 or scope.len == 0 or value_ends.len % (scope.len + 1) != 0 or route_ends.len != target_ends.len or counters.len != 2 * target_ends.len
                not all index in 0..<target_ends.len where target_ends[index] > (target_ends[index - 1] if index > 0 else 0) and target_ends[index].usize() <= value_ends.len / (scope.len + 1)
            try check_packed(values, value_ends)
            # Each target releases its scratch after the output handler copies its route.
            written: usize =
                library: SearchContext = try asking_library(try search_library(paths, path_ends, shapes, rule_columns, rule_ends, patterns, fallback_size, first_fallback, value_room, hinted), oracle_path, query_limit) can Global{Read,Write}
                for target in 0..<target_ends.len |route_ends, counters, written: mutable usize = 0| -> written:
                    region target_scratch:
                        outcome: (route: darray[i64], work: i64, expansions: i64) = deepened(library, target_goal(scope, values, value_ends, (target_ends[target - 1] if target > 0 else 0).usize(), target_ends[target].usize(), goal), largest, expansions, work, first_fallback)
                        counters[2 * target] <- outcome.work
                        counters[2 * target + 1] <- outcome.expansions
                        raise EpisodeError.ResourceLimit if outcome.route.count > MaxWitnessWords - written
                        WitnessOutput.write(written, outcome.route[:])
                        written <- written + outcome.route.count
                        route_ends[target] <- written.i64()
            raise EpisodeError.ReleaseFailed if not (settled() can Global{Read,Write})
            written
