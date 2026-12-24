# The same decoding with every sum in log space, for weights whose products leave the range of numbers (THEORY §21.4).
module LogFormat:
    private:
        # Where the states before one position and after its symbol lie in the packed tables, and in the rolling rows
        # of two positions.
        struct Step:
            k: i64
            here: i64
            next: i64
            # The largest states worth following before and after the symbol.
            top: i64
            next_top: i64
            rolling_here: i64
            rolling_next: i64

        def step_at(k: i64, offsets: view[i64]) -> Step can[Abort.Panic]:
            size: i64 = offsets.len.i64()
            Step{k: k, here: offsets[k], next: offsets[k + 1], top: offsets[k + 1] - offsets[k] - 1, next_top: offsets[k + 2] - offsets[k + 1] - 1, rolling_here: (k % 2) * size, rolling_next: ((k + 1) % 2) * size}

        # The states above which ARITY leaves more awaited than there are symbols to come.
        def last_source(step: Step, arity: i64) -> i64:
            step.next_top + 1 - arity if step.next_top + 1 - arity < step.top else step.top

        # Whether some accepted sequence with weight passes through each state.
        def completable(rows: ReadRows, offsets: view[i64], length: i64) -> darray[bool] can[Memory.Allocate, Abort.Panic]:
            for back in 0..<length |completable: darray[bool] = [place == offsets[length] for place in 0..<offsets[length + 1]]| -> completable:
                step = step_at(length - 1 - back, offsets)
                for j, arity in rows.alphabet.enumerate() |completable|:
                    continue if arity > step.next_top or rows.weights[step.k.usize() * rows.alphabet.len + j] == UNREACHABLE
                    for state in 1..<(last_source(step, arity) + 1) |completable|:
                        if completable[step.next + state - 1 + arity]:
                            completable[step.here + state] <- true

        # The states' forward log masses and the classes that enter them best, packed by the offsets. Null where finite
        # weights have no finite sum.
        def forward_pass(rows: ReadRows, offsets: view[i64], open: view[bool], length: i64) -> (masses: darray[f64], choices: darray[i64])? can[Memory.Allocate, Abort.Panic]:
            for k in 0..<length |masses: darray[f64] = [0.0 if place == 1 else UNREACHABLE for place in 0..<offsets[length + 1]], best: darray[f64] = [0.0 if place == 1 else UNREACHABLE for place in 0..<(2 * offsets.len.i64())], choices: darray[i64] = [0 for _ in 0..<offsets[length + 1]]| -> (masses, choices):
                step = step_at(k, offsets)
                best[step.rolling_next:step.rolling_next + step.next_top + 1] <-
                    [UNREACHABLE for _ in 0..<step.next_top + 1]
                for j in 0..<SequenceRows::width(rows) |masses, best, choices|:
                    arity: i64 = rows.alphabet[j]
                    reading: f64 = rows.weights[k * SequenceRows::width(rows) + j]
                    continue if arity > step.next_top
                    for state in 1..<(last_source(step, arity) + 1) |masses, best, choices|:
                        target: i64 = state - 1 + arity
                        continue if not open[step.next + target]
                        _ = |masses|
                            source: f64 = masses[step.here + state]
                            return null if source != UNREACHABLE and reading != UNREACHABLE and not finite(source + reading)
                            masses[step.next + target] <- LogWeights::add(masses[step.next + target], source + reading)
                        candidate: f64 = best[step.rolling_here + state] + reading
                        return null if best[step.rolling_here + state] != UNREACHABLE and reading != UNREACHABLE and not finite(candidate)
                        if candidate > best[step.rolling_next + target]:
                            best[step.rolling_next + target] <- candidate
                            choices[step.next + target] <- j

        def traced(alphabet: view[i64], choices: view[i64], offsets: view[i64], length: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for back in 0..<length |arities: darray[i64] = [0 for _ in 0..<length], state: i64 = 0| -> arities:
                arity: i64 = alphabet[choices[offsets[length - back] + state]]
                arities[length - back - 1] <- arity
                state <- state + 1 - arity

        # Each class's share of the weight at each position, or null where finite weights have no finite sum.
        def shares(rows: ReadRows, offsets: view[i64], masses: view[f64], length: i64) -> darray[f64]? can[Memory.Allocate, Abort.Panic]:
            for back in 0..<length |marginals: darray[f64] = [0.0 for _ in rows.weights], backward: darray[f64] = [0.0 if place == (length % 2) * offsets.len.i64() else UNREACHABLE for place in 0..<(2 * offsets.len.i64())]| -> marginals:
                step = step_at(length - 1 - back, offsets)
                backward[step.rolling_here:step.rolling_here + step.top + 1] <-
                    [UNREACHABLE for _ in 0..<step.top + 1]
                for j in 0..<SequenceRows::width(rows) |marginals, backward|:
                    continue if rows.alphabet[j] > step.next_top
                    marginal: f64 = |backward|
                        reading: f64 = rows.weights[step.k * SequenceRows::width(rows) + j]
                        for state in 1..<(last_source(step, rows.alphabet[j]) + 1) |backward, total: f64 = UNREACHABLE| -> total:
                            source: f64 = masses[step.here + state]
                            continue if source == UNREACHABLE
                            through: f64 =
                                suffix: f64 = backward[step.rolling_next + state - 1 + rows.alphabet[j]]
                                return null if reading != UNREACHABLE and suffix != UNREACHABLE and not finite(reading + suffix)
                                reading + suffix
                            backward[step.rolling_here + state] <- LogWeights::add(backward[step.rolling_here + state], through)
                            return null if through != UNREACHABLE and not finite(source + through)
                            total <- LogWeights::add(total, source + through)
                    marginals[step.k * SequenceRows::width(rows) + j] <- exp(marginal - masses[offsets[length]])

    public:
        # Null where no accepted sequence has weight.
        def decoded(rows: ReadRows, length: i64) -> Decoding? error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            offsets: darray[i64] = CounterStates::offsets(length, CounterStates::largest_arity(rows.alphabet, length))
            sweep: (masses: darray[f64], choices: darray[i64]) =
                open: darray[bool] = completable(rows, offsets[:], length)
                return null if not open[1]
                get forward_pass(rows, offsets[:], open[:], length) else raise DecodingError.Overflow
            return null if sweep.masses[offsets[length]] == UNREACHABLE
            marginals: darray[f64] = get shares(rows, offsets[:], sweep.masses[:], length) else raise DecodingError.Overflow
            Decoding{log_z: sweep.masses[offsets[length]], symbols: traced(rows.alphabet, sweep.choices[:], offsets[:], length), marginals: marginals}

# The weight of one chosen sequence of arities and that of all other accepted ones, summed apart so that neither is
# lost beside the other (THEORY §21.5).
module FormatPartition:
    private:
        # Add mass to a state, or answer false where a sum loses precision.
        def adds(others: mutable RollingStates&, k: i64, state: i64, through: f64) -> bool can[Abort.Panic]:
            combined: f64 = partition_log_add(Rolling::mass(others, k, state), through)
            Rolling::put(others, k, state, combined)
            combined == combined

        # The chosen sequence's state and log weight after reading ARITY at position K.
        def followed(rows: ReadRows, k: i64, arity: i64, remaining: i64, state: i64, weight: f64) -> (state: i64, weight: f64) error[DecodingError] can[Abort.Panic]:
            reached: f64 =
                reading: f64 =
                    column: i64 = SequenceRows::column_of(rows.alphabet, arity)
                    return (state, UNREACHABLE) if column < 0 or arity < 0 or arity > remaining or state < 1
                    rows.weights[k * SequenceRows::width(rows) + column]
                return (state - 1 + arity, UNREACHABLE) if state - 1 + arity > remaining or weight == UNREACHABLE or reading == UNREACHABLE
                partition_log_product(weight, reading)
            raise DecodingError.Partition if reached != reached
            (state - 1 + arity, reached)

        # Move the other sequences' masses over position K, where the chosen one reads ARITY from state ON_PATH, or has
        # no weight at -1. Only the COUNT classes that ACTIVE names have any weight there.
        def moved(rows: ReadRows, others: mutable RollingStates&, k: i64, arity: i64, remaining: i64, on_path: i64, weight: f64, active: view[i64]) -> void error[DecodingError] can[Abort.Panic]:
            scanned: StateRun =
                live: bool = on_path >= 1 and on_path <= remaining + 1
                StateRun{first: on_path if live and on_path < Rolling::first(others, k) else Rolling::first(others, k), last: on_path if live and on_path > Rolling::last(others, k) else Rolling::last(others, k)}
            for n in (1 if scanned.first < 1 else scanned.first)..<((remaining + 1 if scanned.last > remaining + 1 else scanned.last) + 1) |others|:
                source: f64 = Rolling::mass(others, k, n)
                continue if source == UNREACHABLE and n != on_path
                for j in active |others|:
                    target: i64 = n - 1 + rows.alphabet[j]
                    continue if target > remaining
                    reading: f64 = rows.weights[k * SequenceRows::width(rows) + j]
                    raise DecodingError.Partition if source != UNREACHABLE and not adds(others, k + 1, target, partition_log_product(source, reading))
                    raise DecodingError.Partition if n == on_path and rows.alphabet[j] != arity and not adds(others, k + 1, target, partition_log_product(weight, reading))

        # Write to ACTIVE the classes with weight at position K whose arities leave room for the term to end.
        def usable_classes(rows: ReadRows, k: i64, remaining: i64, active: mutable view[i64]) -> usize can[Abort.Panic]:
            for j, arity in rows.alphabet.enumerate() |active, found: usize = 0| -> found:
                if arity <= remaining and rows.weights[k.usize() * rows.alphabet.len + j] != UNREACHABLE:
                    active[found] <- j.i64()
                    found += 1

    public:
        # The log weight of CHOSEN and that of the others.
        def summed(rows: ReadRows, chosen: view[i64]) -> PartitionWeights error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            raise DecodingError.Shape if not matrix_shape(rows.weights.len.i64(), chosen.len.i64(), SequenceRows::width(rows))
            raise DecodingError.Malformed if any arity in rows.alphabet where arity < 0
            others, state, weight =
                for index, arity in chosen.enumerate() |others: RollingStates = Rolling::empty(chosen.len.i64() + 2), state: i64 = 1, weight: f64 = 0.0, active: mutable darray[i64] = [0 for _ in rows.alphabet]| -> (others, state, weight):
                    k: i64 = index.i64()
                    remaining: i64 = chosen.len.i64() - k - 1
                    return PartitionWeights{chosen: UNREACHABLE, others: UNREACHABLE} if weight == UNREACHABLE and Rolling::first(&others, k) > Rolling::last(&others, k)
                    _ = |others, active|
                        count: usize = usable_classes(rows, k, remaining, active[:])
                        return PartitionWeights{chosen: UNREACHABLE, others: UNREACHABLE} if count == 0
                        Rolling::clear(&others, k + 1)
                        try moved(rows, &others, k, arity, remaining, state if weight != UNREACHABLE else -1, weight, active[0:count])
                    state, weight <- try followed(rows, k, arity, remaining, state, weight)
            PartitionWeights{chosen: weight if state == 0 else UNREACHABLE, others: Rolling::mass(&others, chosen.len.i64(), 0)}
