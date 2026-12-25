# A weighted deterministic automaton (THEORY §27.2). From state s, class j of the alphabet leads to
# `transitions[s * alphabet.len + j]`, or nowhere where that is -1, and adds its entry of `weights`. A sequence may end
# in the states whose `final` weight is not minus infinity.
struct Automaton:
    alphabet: view[i64]
    transitions: view[i64]
    weights: view[f64]
    final: view[f64]
    start: i64

# Sums, maxima and shares over the sequences an automaton accepts.
module Automata:
    private:
        # The largest magnitude among finite entries.
        def peak(values: view[f64]) -> f64 can[Abort.Panic]:
            for value in values |peak: f64 = 0.0| -> peak:
                continue if value == UNREACHABLE
                magnitude: f64 = -value if value < 0.0 else value
                peak <- magnitude if magnitude > peak else peak

        # A conservative magnitude envelope for every forward, backward and split sum. Below it no sum needs a check.
        def small_arithmetic(rows: ReadRows, automaton: Automaton, length: i64) -> bool can[Abort.Panic]:
            readings: f64 =
                for k in 0..<length |total: f64 = 0.0| -> total:
                    total += peak(rows.weights[k * SequenceRows::width(rows):(k + 1) * SequenceRows::width(rows)])
            # The extra factor of four leaves room for split subtraction and rounding.
            readings + length.f64() * (peak(automaton.weights) + log(SequenceRows::width(rows).f64())) + peak(automaton.final) < 16777216.0

        @inline(always)
        def product(a: f64, b: f64, small: bool) -> f64:
            a + b if small else partition_log_product(a, b)

        @inline(always)
        def sum(a: f64, b: f64, small: bool) -> f64:
            LogWeights::add(a, b) if small else partition_log_add(a, b)

        # The forward log masses of all STATES before every position, the edges that enter them best, and between which
        # states of each position any mass lies.
        struct AutomatonPass:
            states: i64
            # Whether no sum can lose precision.
            small: bool
            masses: mutable darray[f64]
            choices: mutable darray[i64]
            bounds: mutable darray[i64]

        def begun(states: i64, start: i64, length: i64, small: bool) -> AutomatonPass can[Memory.Allocate, Abort.Panic]:
            AutomatonPass{states: states, small: small, masses: [0.0 if state == start else UNREACHABLE for state in 0..<((length + 1) * states)], choices: [-1 for _ in 0..<((length + 1) * states)], bounds: [start if place < 2 else (states if place % 2 == 0 else -1) for place in 0..<(2 * (length + 1))]}

        # Add mass to a state before position K, or answer false where the sum loses precision.
        @inline(always)
        def adds(sweep: mutable AutomatonPass&, k: i64, state: i64, through: f64) -> bool can[Abort.Panic]:
            cell: i64 = k * sweep.states + state
            sweep.masses[cell] <- sum(sweep.masses[cell], through, sweep.small)
            sweep.bounds[2 * k] <- state if state < sweep.bounds[2 * k] else sweep.bounds[2 * k]
            sweep.bounds[2 * k + 1] <- state if state > sweep.bounds[2 * k + 1] else sweep.bounds[2 * k + 1]
            sweep.masses[cell] == sweep.masses[cell]

        # Where the best sequence ends, and the log of all accepted weight. A state of -1 is none.
        struct Ending:
            log_z: f64
            state: i64

        @inline(always)
        def mass_at(sweep: AutomatonPass&, k: i64, state: i64) -> f64 can[Abort.Panic]:
            sweep.masses[k * sweep.states + state]

        # The state where the best sequence ends, -1 where none is accepted, or null where a sum loses precision.
        def best_ending(automaton: Automaton, best: RollingStates&, length: i64) -> i64? can[Abort.Panic]:
            for state in Rolling::first(best, length)..<(Rolling::last(best, length) + 1) |top: f64 = UNREACHABLE, terminal: i64 = -1| -> terminal:
                continue if Rolling::mass(best, length, state) == UNREACHABLE or automaton.final[state] == UNREACHABLE
                candidate: f64 = partition_log_product(Rolling::mass(best, length, state), automaton.final[state])
                return null if candidate != candidate
                top, terminal <- (candidate, state) if candidate > top else (top, terminal)

        # Null where a sum loses precision.
        def ended(automaton: Automaton, sweep: AutomatonPass&, best: RollingStates&, length: i64) -> Ending? can[Abort.Panic]:
            for state in sweep.bounds[2 * length]..<(sweep.bounds[2 * length + 1] + 1) |log_z: f64 = UNREACHABLE, top: f64 = UNREACHABLE, terminal: i64 = -1| -> Ending{log_z: log_z, state: terminal}:
                continue if mass_at(sweep, length, state) == UNREACHABLE or automaton.final[state] == UNREACHABLE
                log_z <- sum(log_z, product(mass_at(sweep, length, state), automaton.final[state], sweep.small), sweep.small)
                candidate: f64 = product(Rolling::mass(best, length, state), automaton.final[state], sweep.small)
                return null if log_z != log_z or candidate != candidate
                top, terminal <- (candidate, state) if candidate > top else (top, terminal)

        # Null where a sum loses precision or nothing is accepted.
        def forward_pass(rows: ReadRows, automaton: Automaton, length: i64) -> (sweep: AutomatonPass, ending: Ending)? can[Memory.Allocate, Abort.Panic]:
            sweep, best =
                for k in 0..<length |sweep: AutomatonPass = begun(automaton.final.len.i64(), automaton.start, length, small_arithmetic(rows, automaton, length)), best: RollingStates = Rolling::begun(automaton.final.len.i64(), automaton.start), active: mutable darray[i64] = [0 for _ in automaton.alphabet]| -> (sweep, best):
                    return null if sweep.bounds[2 * k] > sweep.bounds[2 * k + 1]
                    count: i64 = SequenceRows::active_classes(rows, k, active[:])
                    return null if count == 0
                    Rolling::clear(&best, k + 1)
                    for state in sweep.bounds[2 * k]..<(sweep.bounds[2 * k + 1] + 1) |sweep, best|:
                        mass: f64 = sweep.masses[k * sweep.states + state]
                        continue if mass == UNREACHABLE
                        for position in 0..<count |sweep, best|:
                            edge: i64 = state * SequenceRows::width(rows) + active[position]
                            target: i64 = automaton.transitions[edge]
                            continue if target < 0 or automaton.weights[edge] == UNREACHABLE
                            candidate: f64 = |sweep|
                                weight: f64 = product(rows.weights[k * SequenceRows::width(rows) + active[position]], automaton.weights[edge], sweep.small)
                                return null if not adds(&sweep, k + 1, target, product(mass, weight, sweep.small))
                                product(Rolling::mass(&best, k, state), weight, sweep.small)
                            return null if candidate != candidate
                            if candidate > Rolling::mass(&best, k + 1, target):
                                Rolling::put(&best, k + 1, target, candidate)
                                sweep.choices[(k + 1) * sweep.states + target] <- edge
            ending: Ending = get ended(automaton, &sweep, &best, length) else return null
            return null if ending.state < 0
            (sweep, ending)

        def traced(automaton: Automaton, choices: view[i64], terminal: i64, length: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for back in 0..<length |symbols: darray[i64] = [0 for _ in 0..<length], state: i64 = terminal| -> symbols:
                edge: i64 = choices[(length - back) * automaton.final.len.i64() + state]
                symbols[length - back - 1] <- automaton.alphabet[edge % automaton.alphabet.len.i64()]
                state <- edge / automaton.alphabet.len.i64()

        # The log of the share of all accepted weight that goes through one edge.
        @inline(always)
        def share_through(prefix: f64, reading: f64, edge: f64, suffix: f64, log_z: f64, small: bool) -> f64:
            product(product(product(product(prefix, reading, small), edge, small), suffix, small), -log_z, small)

        # Each class's share of the weight at each position, or null where a sum loses precision.
        def shares(rows: ReadRows, automaton: Automaton, sweep: AutomatonPass&, log_z: f64, length: i64) -> darray[f64]? can[Memory.Allocate, Abort.Panic]:
            for back in 0..<length |marginals: darray[f64] = [0.0 for _ in rows.weights], backward: darray[f64] = [automaton.final[place % sweep.states] if place / sweep.states == length % 2 and mass_at(sweep, length, place % sweep.states) != UNREACHABLE else UNREACHABLE for place in 0..<(2 * sweep.states)], active: mutable darray[i64] = [0 for _ in automaton.alphabet]| -> marginals:
                k: i64 = length - 1 - back
                count: i64 = SequenceRows::active_classes(rows, k, active[:])
                here: i64 = (k % 2) * sweep.states
                # The reused row contains only support from position k + 2.
                if k + 2 <= length:
                    for state in sweep.bounds[2 * (k + 2)]..<(sweep.bounds[2 * (k + 2) + 1] + 1) |backward|:
                        backward[here + state] <- UNREACHABLE
                for state in sweep.bounds[2 * k]..<(sweep.bounds[2 * k + 1] + 1) |backward, marginals|:
                    prefix: f64 = mass_at(sweep, k, state)
                    continue if prefix == UNREACHABLE
                    for position in 0..<count |backward, marginals|:
                        cell: i64 = k * SequenceRows::width(rows) + active[position]
                        carried: (share: f64, onward: f64) =
                            edge: i64 = state * SequenceRows::width(rows) + active[position]
                            suffix: f64 = backward[((k + 1) % 2) * sweep.states + automaton.transitions[edge]] if automaton.transitions[edge] >= 0 else UNREACHABLE
                            if suffix == UNREACHABLE or automaton.weights[edge] == UNREACHABLE:
                                (UNREACHABLE, UNREACHABLE)
                            else:
                                (share_through(prefix, rows.weights[cell], automaton.weights[edge], suffix, log_z, sweep.small), product(product(rows.weights[cell], automaton.weights[edge], sweep.small), suffix, sweep.small))
                        continue if carried.onward == UNREACHABLE
                        backward[here + state] <- sum(backward[here + state], carried.onward, sweep.small)
                        return null if backward[here + state] != backward[here + state] or carried.share != carried.share
                        marginals[cell] <- marginals[cell] + exp(carried.share)

    public:
        # Whether every state an automaton leads to exists and every weight is finite or minus infinity.
        def valid(automaton: Automaton) -> bool can[Abort.Panic]:
            return false if automaton.alphabet.len == 0 or automaton.final.len == 0 or automaton.weights.len != automaton.transitions.len
            return false if automaton.transitions.len % automaton.alphabet.len != 0 or automaton.transitions.len / automaton.alphabet.len != automaton.final.len
            return false if automaton.start < 0 or automaton.start >= automaton.final.len.i64()
            return false if any target in automaton.transitions where target < -1 or target >= automaton.final.len.i64()
            LogWeights::valid(automaton.weights) and LogWeights::valid(automaton.final)

        # Whether some accepted sequence has positive weight, decided by reachability alone, without adding weights.
        def supports(rows: ReadRows, automaton: Automaton) -> bool can[Memory.Allocate, Abort.Panic]:
            states: i64 = automaton.final.len.i64()
            reached: darray[bool] =
                for k in 0..<SequenceRows::length(rows) |reached: darray[bool] = [state == automaton.start for state in 0..<(2 * states)]| -> reached:
                    for state in 0..<states |reached|:
                        reached[((k + 1) % 2) * states + state] <- false
                    for edge in 0..<automaton.transitions.len.i64() |reached|:
                        continue if automaton.transitions[edge] < 0 or automaton.weights[edge] == UNREACHABLE or not reached[(k % 2) * states + edge / SequenceRows::width(rows)]
                        if rows.weights[k * SequenceRows::width(rows) + edge % SequenceRows::width(rows)] != UNREACHABLE:
                            reached[((k + 1) % 2) * states + automaton.transitions[edge]] <- true
            any state in 0..<states where reached[(SequenceRows::length(rows) % 2) * states + state] and automaton.final[state] != UNREACHABLE

        # The log of all accepted weight, keeping two rows of states. Not a number where finite weights have no
        # finite sum.
        def normalizer(rows: ReadRows, automaton: Automaton) -> f64 can[Memory.Allocate, Abort.Panic]:
            length: i64 = SequenceRows::length(rows)
            return automaton.final[automaton.start] if length == 0
            rolling: RollingStates =
                for k in 0..<length |rolling: RollingStates = Rolling::begun(automaton.final.len.i64(), automaton.start), active: mutable darray[i64] = [0 for _ in automaton.alphabet]| -> rolling:
                    return UNREACHABLE if Rolling::first(&rolling, k) > Rolling::last(&rolling, k)
                    count: i64 = SequenceRows::active_classes(rows, k, active[:])
                    return UNREACHABLE if count == 0
                    Rolling::clear(&rolling, k + 1)
                    for state in Rolling::first(&rolling, k)..<(Rolling::last(&rolling, k) + 1) |rolling|:
                        source: f64 = Rolling::mass(&rolling, k, state)
                        continue if source == UNREACHABLE
                        for position in 0..<count |rolling|:
                            edge: i64 = state * SequenceRows::width(rows) + active[position]
                            continue if automaton.transitions[edge] < 0 or automaton.weights[edge] == UNREACHABLE
                            through: f64 =
                                weight: f64 = rows.weights[k * SequenceRows::width(rows) + active[position]] + automaton.weights[edge]
                                return log(-1.0) if not finite(weight)
                                source + weight
                            return log(-1.0) if not finite(through)
                            Rolling::put(&rolling, k + 1, automaton.transitions[edge], LogWeights::add(Rolling::mass(&rolling, k + 1, automaton.transitions[edge]), through))
            for state in Rolling::first(&rolling, length)..<(Rolling::last(&rolling, length) + 1) |total: f64 = UNREACHABLE| -> total:
                weighted: f64 = Rolling::mass(&rolling, length, state) + automaton.final[state]
                continue if Rolling::mass(&rolling, length, state) == UNREACHABLE or automaton.final[state] == UNREACHABLE
                return log(-1.0) if not finite(weighted)
                total <- LogWeights::add(total, weighted)

        # The likeliest accepted sequence, without sums or shares. Null where a sum loses precision or nothing is
        # accepted. Traversal and strict ties match `decoded`.
        def best(rows: ReadRows, automaton: Automaton) -> darray[i64]? can[Memory.Allocate, Abort.Panic]:
            terminal, choices =
                rolling, choices =
                    for k in 0..<SequenceRows::length(rows) |rolling: RollingStates = Rolling::begun(automaton.final.len.i64(), automaton.start), choices: darray[i64] = [-1 for _ in 0..<((SequenceRows::length(rows) + 1) * automaton.final.len.i64())], active: mutable darray[i64] = [0 for _ in automaton.alphabet]| -> (rolling, choices):
                        return null if Rolling::first(&rolling, k) > Rolling::last(&rolling, k)
                        count: i64 = SequenceRows::active_classes(rows, k, active[:])
                        return null if count == 0
                        Rolling::clear(&rolling, k + 1)
                        for state in Rolling::first(&rolling, k)..<(Rolling::last(&rolling, k) + 1) |rolling, choices|:
                            source: f64 = Rolling::mass(&rolling, k, state)
                            continue if source == UNREACHABLE
                            for position in 0..<count |rolling, choices|:
                                edge: i64 = state * SequenceRows::width(rows) + active[position]
                                target: i64 = automaton.transitions[edge]
                                continue if target < 0 or automaton.weights[edge] == UNREACHABLE
                                candidate: f64 = partition_log_product(source, partition_log_product(rows.weights[k * SequenceRows::width(rows) + active[position]], automaton.weights[edge]))
                                return null if candidate != candidate
                                if candidate > Rolling::mass(&rolling, k + 1, target):
                                    Rolling::put(&rolling, k + 1, target, candidate)
                                    choices[(k + 1) * automaton.final.len.i64() + target] <- edge
                terminal: i64 = get best_ending(automaton, &rolling, SequenceRows::length(rows)) else return null
                (terminal, choices)
            return null if terminal < 0
            traced(automaton, choices[:], terminal, SequenceRows::length(rows))

        # Sum, maximize and share the weight of the accepted sequences. Null where a sum loses precision or nothing is
        # accepted, which `normalizer` tells apart.
        def decoded(rows: ReadRows, automaton: Automaton) -> Decoding? can[Memory.Allocate, Abort.Panic]:
            length: i64 = SequenceRows::length(rows)
            if length == 0:
                return null if automaton.final[automaton.start] == UNREACHABLE
                return Decoding{log_z: automaton.final[automaton.start], symbols: [], marginals: []}
            found: (sweep: AutomatonPass, ending: Ending) = get forward_pass(rows, automaton, length) else return null
            marginals: darray[f64] = get shares(rows, automaton, &found.sweep, found.ending.log_z, length) else return null
            Decoding{log_z: found.ending.log_z, symbols: traced(automaton, found.sweep.choices[:], found.ending.state, length), marginals: marginals}

        # The log weight the automaton itself gives a sequence: its edges' and its last state's (THEORY §27.2). Minus
        # infinity where it accepts no such sequence, and not a number where a sum loses precision.
        def log_weight(automaton: Automaton, selected: view[i64]) -> f64 can[Memory.Allocate, Abort.Panic]:
            state, total =
                columns: SymbolColumns = SelectionColumns::prepared(automaton.alphabet, selected.len)
                for symbol in selected |state: i64 = automaton.start, total: f64 = 0.0| -> (state, total):
                    edge: i64 = state * automaton.alphabet.len.i64() + SelectionColumns::column(&columns, symbol)
                    return UNREACHABLE if edge < state * automaton.alphabet.len.i64() or automaton.transitions[edge] < 0 or automaton.weights[edge] == UNREACHABLE
                    state <- automaton.transitions[edge]
                    # What is not a number stays so through every sum.
                    total <- partition_log_product(total, automaton.weights[edge])
            UNREACHABLE if automaton.final[state] == UNREACHABLE else partition_log_product(total, automaton.final[state])

        # Write to OUTPUT every edge's weight times the factor of its class, in log space.
        def tilted_into(weights: view[f64], factors: view[f64], output: mutable view[f64]) -> void error[DecodingError] can[Abort.Panic]:
            raise DecodingError.Shape if factors.len == 0 or weights.len != output.len or weights.len % factors.len != 0
            raise DecodingError.Overflow if any edge in 0..<weights.len where weights[edge] != UNREACHABLE and not finite(weights[edge] + factors[edge % factors.len])
            for edge, weight in weights.enumerate() |output|:
                output[edge] <-
                    if weight == UNREACHABLE:
                        weight
                    else:
                        factor: f64 = factors[edge % factors.len]
                        raise DecodingError.Partition if not LogWeights::product_accurate(weight, factor, PARTITION_TOLERANCE)
                        weight + factor
