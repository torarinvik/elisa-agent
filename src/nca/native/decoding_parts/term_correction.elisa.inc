# The correction account of decoded arities (THEORY §21.5-21.6, §23.4): the chance that the sequence is wrong, shared
# among its positions in proportion to how unsure each one's arity is. The chance is exact at every step. Which position
# carries how much of it may be some steps old, since that only guides what is refined next (Theorem 23.11).
struct TermCorrection:
    order: darray[i64]
    # How far a band may miss, or 0 for none.
    slack: f64
    # The automaton that weighs sequences, or none for terms.
    automata: darray[OwnedAutomaton]
    # The rows as they were given last, and as they are used: in a band each sums to one.
    given: mutable darray[f64]
    rows: mutable darray[f64]
    bands: mutable darray[CertifiedCursor]
    partitions: mutable darray[PartitionCursor]
    priorities: mutable darray[f64]
    # How many positions changed since the priorities were taken.
    steps: mutable i64

module Corrections:
    private:
        # The most bytes that the sums before every position may take. Longer sequences are summed whole each time.
        const MostKept: i64 = 67108864

        def rows_of(state: TermCorrection&) -> ReadRows:
            ReadRows{weights: state.rows[:], alphabet: state.order[:]}

        def width_of(state: TermCorrection&) -> i64:
            state.order.count.i64()

        def length_of(state: TermCorrection&) -> i64:
            state.rows.count.i64() / width_of(state)

        # The row as it is used, or empty where it has no weight a band could share out.
        def used(state: TermCorrection&, row: view[f64]) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            return row.clone() if state.slack == 0.0
            total: f64 =
                for weight in row |total: f64 = UNREACHABLE| -> total:
                    total <- LogWeights::add(total, weight)
            return [] if not finite(total)
            [weight - total for weight in row]

        # Take the rows that changed, and name their positions. Null where one has no weight.
        def taken(state: mutable TermCorrection&, given: view[f64]) -> darray[i64]? can[Memory.Allocate, Abort.Panic]:
            changed: darray[i64] = [k for k in 0..<(given.len.i64() / width_of(state)) if differs(state, given, k)]
            for k in changed |state|:
                return null if not took(state, given[k * width_of(state):(k + 1) * width_of(state)], k)
            changed

        def differs(state: TermCorrection&, given: view[f64], k: i64) -> bool can[Abort.Panic]:
            any place in k * width_of(state)..<(k + 1) * width_of(state) where given[place] != state.given[place]

        # Take one row, or answer false where it has no weight.
        def took(state: mutable TermCorrection&, given: view[f64], k: i64) -> bool can[Memory.Allocate, Abort.Panic]:
            row: darray[f64] = used(state, given)
            return false if row.count == 0
            for column, weight in row.enumerate() |state| -> true:
                state.rows[k * width_of(state) + column.i64()] <- weight
                state.given[k * width_of(state) + column.i64()] <- given[column]

        # Forget everything, and take all rows. False where one has no weight.
        def begin(state: mutable TermCorrection&, given: view[f64]) -> bool error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            forget(state)
            rows: mutable darray[f64] = []
            for k in 0..<(given.len.i64() / width_of(state)) |state, rows|:
                row: darray[f64] = used(state, given[k * width_of(state):(k + 1) * width_of(state)])
                return false if row.count == 0
                rows.extend(row[:])
            state.rows <- rows
            state.partitions <- counted(state) if state.automata.count == 0 else kept_sums(PriorShapes::automaton(&state.automata[0]), length_of(state))
            if state.slack > 0.0:
                state.bands <- [try BandCursors::opened(rows_of(state), state.slack)]
            state.given <- given.clone()
            true

        # Terms over arities 0, 1 and 2 are weighed by their counter, position by position. Other arities are weighed whole.
        def counted(state: TermCorrection&) -> darray[PartitionCursor] can[Memory.Allocate, Abort.Panic]:
            shape: OwnedAutomaton = PriorShapes::counter(length_of(state))
            return [] if not Readings::equal(shape.alphabet[:], state.order[:])
            kept_sums(PriorShapes::automaton(&shape), length_of(state))

        def kept_sums(automaton: Automaton, length: i64) -> darray[PartitionCursor] can[Memory.Allocate, Abort.Panic]:
            return [] if automaton.final.len.i64() > MostKept / 8 / (length + 1)
            [PartitionCursors::opened(automaton)]

        def forget(state: mutable TermCorrection&) -> void can[Memory.Allocate, Abort.Panic]:
            state.given <- []
            state.bands <- []
            state.partitions <- []
            state.priorities <- []
            state.steps <- 0

        # The exact chance that the sequence is wrong, summed from the first position that changed. Null where no
        # sequence has any weight.
        def exact(state: mutable TermCorrection&, arities: view[i64]) -> f64? error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            catch (summed(state, arities)):
                risk: risk
                error reason:
                    raise reason if reason != DecodingError.NoMass
                    null

        def summed(state: mutable TermCorrection&, arities: view[i64]) -> f64 error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            if state.partitions.count == 0:
                try risk_among(rows_of(state), automaton_of(state), arities)
            else:
                try PartitionCursors::risk(&state.partitions[0], state.rows[:], arities)

        # A bound on that chance from the band, or the chance itself where the bound says nothing.
        def bounded(state: mutable TermCorrection&, changed: view[i64], arities: view[i64]) -> f64? error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            for k in changed |state|:
                row: darray[f64] = state.rows[k * width_of(state):(k + 1) * width_of(state)].clone()
                _: f64 = get (try BandCursors::climb_normalizer(&state.bands[0], k, row[:])) else return null
            if changed.len == 0:
                _: f64 = get (try BandCursors::normalizer(&state.bands[0], 0)) else return null
            risk: f64 = try BandCursors::sequence_risk(&state.bands[0], arities) if PrefixTerms::valid(arities) else 0.0
            if risk == 0.0:
                try exact(state, arities)
            else:
                risk

        # The chance for the rows as they are now, once the priorities are fresh enough to share it. The rows that changed
        # count towards the age of the priorities from now on, or for an automaton already here.
        def settled(state: mutable TermCorrection&, changed: view[i64], arities: view[i64]) -> f64? error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            state.steps += changed.len.i64() if state.automata.count > 0 else 0
            risk: f64 = get (try bounded(state, changed, arities) if state.bands.count > 0 else try exact(state, arities)) else return null
            return null if not try refreshed(state, arities)
            state.steps += 0 if state.automata.count > 0 else changed.len.i64()
            risk

        # The same for these rows, from what was kept where the last ones had the same length.
        def renewed(state: mutable TermCorrection&, given: view[f64], arities: view[i64]) -> f64? error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            if state.given.count != given.len:
                return null if not try begin(state, given)
                return try settled(state, arities[:0], arities)
            changed: darray[i64] = get taken(state, given) else return null
            try settled(state, changed[:], arities)

        # How unsure each position's arity is, or empty where nothing has weight.
        def doubts(rows: ReadRows, automaton: Automaton?, arities: view[i64]) -> darray[f64] error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            found: Decoding = get (try decoded(rows, automaton)) else return []
            [doubt(found.marginals[k * rows.alphabet.len + Readings::place_in(rows.alphabet, arity).usize()]) for k, arity in arities.enumerate()]

        def doubt(share: f64) -> f64:
            1.0 - share if share < 1.0 else 0.0

        def decoded(rows: ReadRows, automaton: Automaton?) -> Decoding? error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            accepting: Automaton = get automaton else return try FormatDecoder::decoded(rows.weights, rows.alphabet, SequenceRows::length(rows))
            try AutomatonDecoder::decoded(rows, accepting)

        def risk_among(rows: ReadRows, automaton: Automaton?, arities: view[i64]) -> f64 error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            accepting: Automaton = get automaton else return try SequenceRisk::of_format(rows, arities)
            try SequenceRisk::of_automaton(rows.weights, accepting, arities)

        def automaton_of(state: TermCorrection&) -> Automaton?:
            return null if state.automata.count == 0
            PriorShapes::automaton(&state.automata[0])

        def stale(state: TermCorrection&) -> bool:
            state.priorities.count == 0 or (state.steps + 1) * (state.steps + 1) > length_of(state)

        # Take the priorities anew where they are missing or as old as the root of the length. False where nothing has
        # weight.
        def refreshed(state: mutable TermCorrection&, arities: view[i64]) -> bool error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            return true if not stale(state)
            state.priorities <- try doubts(rows_of(state), automaton_of(state), arities)
            state.steps <- 0
            state.priorities.count > 0

    public:
        # ORDER holds the distinct arities. An automaton must be over them, and excludes a band.
        def opened(order: view[i64], slack: f64, automata: darray[OwnedAutomaton]) -> TermCorrection error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            raise DecodingError.Malformed if order.len == 0 or not Columns::distinct(order) or any arity in order where arity < 0
            raise DecodingError.Malformed if not (slack >= 0.0 and slack < 1.0)
            raise DecodingError.Malformed if automata.count > 0 and (slack > 0.0 or not Readings::equal(automata[0].alphabet[:], order))
            TermCorrection{order: order.clone(), slack: slack, automata: automata, given: [], rows: [], bands: [], partitions: [], priorities: [], steps: 0}

        # The chance that ARITIES are wrong when position k weighs each arity as row k says, in log weights, and each
        # position's share of it in SHARES, whose sum is no less. Null where no sequence has any weight.
        def account(state: mutable TermCorrection&, given: view[f64], arities: view[i64], shares: mutable view[f64]) -> f64? error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            raise DecodingError.Shape if arities.len == 0 or shares.len != arities.len or given.len != arities.len * state.order.count
            raise DecodingError.Malformed if not LogWeights::valid(given)
            raise DecodingError.Rejected if any arity in arities where Readings::place_in(state.order[:], arity) < 0
            risk: f64 = |state|
                attended: f64? = catch (renewed(state, given, arities)):
                    found: found
                    error reason: try refused(state, reason)
                get attended else return lost(state)
            divided: darray[f64] = RiskShares::covering(risk, state.priorities[:])
            SequenceRows::copied(divided[:], shares)
            risk

        # The same once, keeping nothing. The caller has checked the automaton.
        def once(rows: ReadRows, automaton: Automaton?, arities: view[i64], shares: mutable view[f64]) -> f64? error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            raise DecodingError.Shape if arities.len == 0 or shares.len != arities.len or rows.weights.len != arities.len * rows.alphabet.len
            raise DecodingError.Malformed if not LogWeights::valid(rows.weights)
            raise DecodingError.Rejected if any arity in arities where Readings::place_in(rows.alphabet, arity) < 0
            divided, risk =
                priorities: darray[f64] = try doubts(rows, automaton, arities)
                return null if priorities.count == 0
                risk: f64 = try risk_among(rows, automaton, arities)
                (RiskShares::covering(risk, priorities[:]), risk)
            SequenceRows::copied(divided[:], shares)
            risk

    private:
        # Rows that are refused may have changed some of what was kept already.
        def refused(state: mutable TermCorrection&, reason: DecodingError) -> f64? error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            forget(state)
            raise reason

        # No account, and nothing kept that the next one could build on.
        def lost(state: mutable TermCorrection&) -> f64? can[Memory.Allocate, Abort.Panic]:
            forget(state)
            null
