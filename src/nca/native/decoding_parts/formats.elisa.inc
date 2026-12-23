# Log weights of the classes of an alphabet at each position of a sequence, position after position. The alphabet
# names the symbol each class stands for: an arity, or what an automaton reads.
struct ReadRows:
    weights: view[f64]
    alphabet: view[i64]

# The likeliest accepted sequence, the log of the weight of all accepted ones, and at each position the share of that
# weight each class has.
struct Decoding:
    log_z: f64
    symbols: darray[i64]
    marginals: darray[f64]

module SequenceRows:
    public:
        @inline(always)
        def width(rows: ReadRows) -> i64:
            rows.alphabet.len.i64()

        # How many positions there are, or -1 where the weights fill no whole number of rows.
        def length(rows: ReadRows) -> i64 can[Abort.Panic]:
            return -1 if rows.alphabet.len == 0 or rows.weights.len % rows.alphabet.len != 0
            (rows.weights.len / rows.alphabet.len).i64()

        # Write to ACTIVE the classes that position K gives any weight, and answer how many they are.
        def active_classes(rows: ReadRows, k: i64, active: mutable view[i64]) -> i64 can[Abort.Panic]:
            for j in 0..<width(rows) |active, found: i64 = 0| -> found:
                if rows.weights[k * width(rows) + j] != UNREACHABLE:
                    active[found] <- j
                    found += 1

        # Write the first of VALUES until OUTPUT is full.
        def copied[T](values: view[T], output: mutable view[T]) -> void can[Abort.Panic]:
            for place, value in values[0:output.len].enumerate() |output|:
                output[place] <- value

        # The first class that stands for SYMBOL, or -1.
        def column_of(alphabet: view[i64], symbol: i64) -> i64 can[Abort.Panic]:
            for column, candidate in alphabet.enumerate():
                return column.i64() if candidate == symbol
            -1

# A run of neighbouring states, empty where `first` is above `last`.
struct StateRun:
    first: i64
    last: i64

# The log masses of the states before two neighbouring positions, and between which states any of it lies. Cells
# outside those bounds are empty, so a row is cleared by clearing what lies between them (THEORY §27.2, Theorem 27.6).
struct RollingStates:
    masses: mutable darray[f64]
    bounds: mutable i64[4]
    states: i64

module Rolling:
    public:
        def empty(states: i64) -> RollingStates can[Memory.Allocate, Abort.Panic]:
            RollingStates{masses: [UNREACHABLE for _ in 0..<(2 * states)], bounds: [states, -1, states, -1], states: states}

        # All mass, one, in state START before position 0.
        def begun(states: i64, start: i64) -> RollingStates can[Memory.Allocate, Abort.Panic]:
            RollingStates{masses: [0.0 if state == start else UNREACHABLE for state in 0..<(2 * states)], bounds: [start, start, states, -1], states: states}

        @inline(always)
        def first(rolling: RollingStates&, k: i64) -> i64 can[Abort.Panic]:
            rolling.bounds[(k % 2) * 2]

        @inline(always)
        def last(rolling: RollingStates&, k: i64) -> i64 can[Abort.Panic]:
            rolling.bounds[(k % 2) * 2 + 1]

        # The states before position K that may hold mass.
        @inline(always)
        def span(rolling: RollingStates&, k: i64) -> StateRun can[Abort.Panic]:
            StateRun{first: first(rolling, k), last: last(rolling, k)}

        @inline(always)
        def mass(rolling: RollingStates&, k: i64, state: i64) -> f64 can[Abort.Panic]:
            rolling.masses[(k % 2) * rolling.states + state]

        @inline(always)
        def put(rolling: mutable RollingStates&, k: i64, state: i64, mass: f64) -> void can[Abort.Panic]:
            rolling.masses[(k % 2) * rolling.states + state] <- mass
            rolling.bounds[(k % 2) * 2] <- state if state < first(rolling, k) else first(rolling, k)
            rolling.bounds[(k % 2) * 2 + 1] <- state if state > last(rolling, k) else last(rolling, k)

        def clear(rolling: mutable RollingStates&, k: i64) -> void can[Abort.Panic]:
            for state in first(rolling, k)..<(last(rolling, k) + 1) |rolling|:
                rolling.masses[(k % 2) * rolling.states + state] <- UNREACHABLE
            rolling.bounds[(k % 2) * 2] <- rolling.states
            rolling.bounds[(k % 2) * 2 + 1] <- -1

# The states of the counter automaton of prefix terms (THEORY §21.4). A state is the number of subterms still awaited,
# 1 at first; a symbol of arity a read while n >= 1 are awaited leaves n - 1 + a, and a sequence is accepted when none
# remain at its end. Before position k of m the counter is at most 1 + k * max(A - 1, 0), where A is the largest arity,
# and must be at most m - k for the term to be completed.
module CounterStates:
    public:
        # The largest arity a term of LENGTH symbols can hold.
        def largest_arity(alphabet: view[i64], length: i64) -> i64 can[Abort.Panic]:
            for arity in alphabet |largest: i64 = 0| -> largest:
                largest <- arity if arity > largest and arity < length else largest

        # The largest state worth following before position K.
        def live(k: i64, length: i64, largest: i64) -> i64:
            remaining: i64 = length - k
            return 0 if remaining == 0
            return 1 if k == 0 or largest <= 1
            remaining if largest - 1 > (remaining - 1) / k else 1 + k * (largest - 1)

        # Where each position's states begin in a packed table, and where the table ends.
        def offsets(length: i64, largest: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for k in 0..<(length + 1) |offsets: darray[i64] = [0 for _ in 0..<(length + 2)]| -> offsets:
                offsets[k + 1] <- offsets[k] + live(k, length, largest) + 1

# Decoding with sums in linear space (THEORY §23.7). Forward row k is stored unscaled and read divided by its total
# c(k), so every step works on a row of total 1 and log Z = Σ log c(k). The backward rows are divided by the same
# totals, so a marginal is F(k, n) / c(k) · q(k, a) · B(k + 1, n - 1 + a) / c(k + 1). The most probable sequence is
# found in log space, where it needs only additions.
module LinearFormat:
    private:
        const SMALLEST_NORMAL: f64 = 2.2250738585072014e-308
        # The weights out of log space, the states' forward masses and the classes that enter them best, both packed by
        # the offsets, and each row's total.
        struct ForwardPass:
            weights: darray[f64]
            masses: darray[f64]
            choices: darray[i64]
            totals: darray[f64]
            log_z: f64

        # The weights out of log space, or null where one that matters is subnormal, vanishes or has no finite value.
        def exponentials(rows: ReadRows, length: i64) -> darray[f64]? can[Memory.Allocate, Abort.Panic]:
            for k in 0..<length |weights: darray[f64] = [0.0 for _ in rows.weights]| -> weights:
                for j, arity in rows.alphabet.enumerate() |weights|:
                    # Such an arity leaves more subterms awaited than there are symbols to come.
                    continue if arity >= length - k
                    place: usize = k.usize() * rows.alphabet.len + j
                    weights[place] <-
                        weight: f64 = exp(rows.weights[place])
                        return null if (weight < SMALLEST_NORMAL and rows.weights[place] != UNREACHABLE) or weight == -UNREACHABLE
                        weight

        # Null where a product of positive masses is subnormal, or no sequence is accepted.
        def forward_pass(rows: ReadRows, offsets: view[i64], length: i64) -> ForwardPass? can[Memory.Allocate, Abort.Panic]:
            weights: darray[f64] = get exponentials(rows, length) else return null
            masses, best, choices, totals, log_z =
                for k in 0..<length |masses: darray[f64] = [1.0 if place == offsets[0] + 1 else 0.0 for place in 0..<offsets[length + 1]], best: darray[f64] = [0.0 if place == 1 else FLOOR for place in 0..<(2 * (length + 1))], choices: darray[i64] = [0 for _ in 0..<offsets[length + 1]], totals: darray[f64] = [1.0 for _ in 0..<(length + 1)], log_z: f64 = 0.0| -> (masses, best, choices, totals, log_z):
                    total: f64 = |masses, best, choices|
                        top: i64 = offsets[k + 2] - offsets[k + 1] - 1
                        _ = |masses, best, choices|
                            best_here: i64 = (k % 2) * (length + 1)
                            best_next: i64 = ((k + 1) % 2) * (length + 1)
                            best[best_here] <- FLOOR
                            for n in 1..<(offsets[k + 1] - offsets[k]) |masses, best, choices|:
                                here_best: f64 = best[best_here + n]
                                # The consumed row becomes the empty destination two steps later.
                                best[best_here + n] <- FLOOR
                                continue if here_best <= FLOOR
                                here: f64 = masses[offsets[k] + n] / totals[k]
                                for j in 0..<SequenceRows::width(rows) |masses, best, choices|:
                                    continue if rows.alphabet[j] > top
                                    target: i64 = n - 1 + rows.alphabet[j]
                                    continue if target > top or (target == 0 and k + 1 < length)
                                    candidate: f64 = here_best + rows.weights[k * SequenceRows::width(rows) + j]
                                    _ = |masses, choices|
                                        cell: i64 = offsets[k + 1] + target
                                        # Equal candidates leave the smaller class, whatever the order they come in.
                                        choices[cell] <- j if candidate > best[best_next + target] or (candidate == best[best_next + target] and j < choices[cell]) else choices[cell]
                                        contribution: f64 = here * weights[k * SequenceRows::width(rows) + j]
                                        return null if contribution < SMALLEST_NORMAL and here > 0.0 and weights[k * SequenceRows::width(rows) + j] > 0.0
                                        masses[cell] <- masses[cell] + contribution
                                    best[best_next + target] <- candidate if candidate > best[best_next + target] else best[best_next + target]
                        for n in 0..<(top + 1) |total: f64 = 0.0| -> total:
                            total += masses[offsets[k + 1] + n]
                    totals[k + 1] <- 1.0 if total <= 0.0 else total
                    log_z <- FLOOR if total <= 0.0 or log_z <= FLOOR else log_z + log(total)
            return null if log_z <= FLOOR or best[(length % 2) * (length + 1)] <= FLOOR
            ForwardPass{weights: weights, masses: masses, choices: choices, totals: totals, log_z: log_z}

        def traced(alphabet: view[i64], choices: view[i64], offsets: view[i64], length: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for step in 0..<length |arities: darray[i64] = [0 for _ in 0..<length], state: i64 = 0| -> arities:
                arity: i64 = alphabet[choices[offsets[length - step] + state]]
                arities[length - step - 1] <- arity
                state <- state + 1 - arity

        # Each class's share of the weight at each position, or null where a scaled sum is not finite.
        def shares(rows: ReadRows, offsets: view[i64], sweep: ForwardPass&, length: i64) -> darray[f64]? can[Memory.Allocate, Abort.Panic]:
            for step in 0..<length |marginals: darray[f64] = [0.0 for _ in rows.weights], backward: darray[f64] = [1.0 if place == (length % 2) * (length + 1) else 0.0 for place in 0..<(2 * (length + 1))]| -> marginals:
                k: i64 = length - 1 - step
                here: view[f64] = sweep.masses[offsets[k]:offsets[k + 1]]
                top: i64 = offsets[k + 2] - offsets[k + 1] - 1
                backward_here: i64 = (k % 2) * (length + 1)
                for n in 0..<here.len.i64() |backward|:
                    backward[backward_here + n] <- 0.0
                for j in 0..<SequenceRows::width(rows) |marginals, backward|:
                    continue if rows.alphabet[j] > top
                    through_total: f64 = |backward|
                        weight: f64 = sweep.weights[k * SequenceRows::width(rows) + j] / sweep.totals[k + 1]
                        return null if weight == -UNREACHABLE
                        for n in 1..<here.len.i64() |backward, total: f64 = 0.0| -> total:
                            continue if here[n] == 0.0
                            through: f64 =
                                target: i64 = n - 1 + rows.alphabet[j]
                                continue if target > top or (target == 0 and k + 1 < length)
                                weight * backward[((k + 1) % 2) * (length + 1) + target]
                            return null if through == -UNREACHABLE or through != through
                            backward[backward_here + n] <- backward[backward_here + n] + through
                            return null if backward[backward_here + n] == -UNREACHABLE
                            total += here[n] * through
                    marginals[k * SequenceRows::width(rows) + j] <- through_total / sweep.totals[k]

    public:
        # Null where linear space cannot tell: nothing is accepted, or a weight or a sum leaves the range of normal
        # numbers. `LogFormat::decoded` settles those.
        def decoded(rows: ReadRows, length: i64) -> Decoding? can[Memory.Allocate, Abort.Panic]:
            offsets: darray[i64] = CounterStates::offsets(length, CounterStates::largest_arity(rows.alphabet, length))
            sweep: ForwardPass = get forward_pass(rows, offsets[:], length) else return null
            marginals: darray[f64] = get shares(rows, offsets[:], &sweep, length) else return null
            Decoding{log_z: sweep.log_z, symbols: traced(rows.alphabet, sweep.choices[:], offsets[:], length), marginals: marginals}
