# Choosing among automata by the evidence that held-out readings give each against the base from which all were made
# (THEORY §27.5-27.9), one reading and one candidate at a time.
struct EvidenceSelection:
    # The base's log probability of each class.
    base: darray[f64]
    alphabet: darray[i64]
    rule: SelectionRule
    # Each candidate's summed log evidence, and what rounding has dropped from it.
    scores: mutable darray[f64]
    corrections: mutable darray[f64]
    # Each candidate as it is weighed at a length met before.
    models: mutable darray[EvidenceModel]
    # The reading that is being scored.
    reading: mutable darray[f64]
    count: mutable i64

# Candidates within twice TOLERANCE of the best are as good. With a clip, each log evidence is cut to [-clip, clip] and the
# error follows from ALPHA, the chance that any summed score errs by more.
struct SelectionRule:
    tolerance: f64
    clip: f64?
    alpha: f64

struct EvidenceModel:
    candidate: i64
    length: i64
    # Null where the candidate has nothing for this length.
    automaton: OwnedAutomaton?
    # The log normalizer under the base, or null until a reading asks for it.
    log_base: mutable f64?

struct SelectedCandidate:
    index: i64
    count: i64
    tolerance: f64

module LogEvidence:
    private:
        # Log normalizers beyond this cannot be subtracted reliably.
        const LargestNormalizer: f64 = 16777216.0

        def magnitude(value: f64) -> f64:
            -value if value < 0.0 else value

        def largest(values: view[f64]) -> f64 can[Abort.Panic]:
            for value in values |largest: f64 = UNREACHABLE| -> largest:
                largest <- value if value > largest else largest

        def largest_edge(automaton: Automaton) -> f64 can[Abort.Panic]:
            for edge, weight in automaton.weights.enumerate() |largest: f64 = UNREACHABLE| -> largest:
                largest <- weight if automaton.transitions[edge] >= 0 and weight > largest else largest

        # Whether log normalizers over LENGTH positions stay small enough to be subtracted.
        def moderate(automaton: Automaton, length: i64) -> bool can[Abort.Panic]:
            return true if length == 0
            edge: f64 = largest_edge(automaton)
            final: f64 = largest(automaton.final)
            finite(edge) and finite(final) and length.f64() * magnitude(edge) + magnitude(final) < LargestNormalizer

        def difference(numerator: f64, denominator: f64) -> f64 error[DecodingError]:
            return UNREACHABLE if numerator == UNREACHABLE
            raise DecodingError.Overflow if not finite(numerator)
            raise DecodingError.Incomparable if magnitude(numerator) >= LargestNormalizer or magnitude(denominator) >= LargestNormalizer
            numerator - denominator

        # The log normalizer, which must be finite and have some mass.
        def normalizer(rows: ReadRows, automaton: Automaton) -> f64 error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            log_z: f64 = Automata::normalizer(rows, automaton)
            raise DecodingError.NoMass if log_z == UNREACHABLE
            raise DecodingError.Overflow if not finite(log_z)
            log_z

    public:
        # Whether rows are log probabilities that sum to one, none positive where the base has none.
        def normalized(rows: view[f64], base: view[f64]) -> bool can[Abort.Panic]:
            return false if base.len == 0 or rows.len % base.len != 0
            return true if NormalizedRows::fast(rows, base)
            for k in 0..<(rows.len / base.len):
                total: f64 =
                    for value, column in rows[k * base.len:(k + 1) * base.len].enumerate() |total: f64 = 0.0| -> total:
                        return false if not (column <= 0.0) or (base[value] == UNREACHABLE and column != UNREACHABLE)
                        total += exp(column)
                return false if magnitude(total - 1.0) > 1.0e-12
            true

        # Whether both hold rows of WIDTH log probabilities that sum to one, none positive where the base has none.
        def matched(rows: view[f64], base: view[f64], width: usize) -> bool can[Abort.Panic]:
            requires width > 0
            rows.len == base.len and rows.len % width == 0 and all k in 0..<(rows.len / width) where normalized(base[k * width:(k + 1) * width], base[k * width:(k + 1) * width]) and normalized(rows[k * width:(k + 1) * width], base[k * width:(k + 1) * width])

        # The automaton that weighs evidence as AUTOMATON does. Common weights cancel in a ratio of fixed length, and
        # are taken off where they are large.
        def prepared(base: ReadRows, automaton: Automaton) -> OwnedAutomaton error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            return PriorShapes::owned(automaton) if moderate(automaton, SequenceRows::length(base))
            _: CentredRows = get Centring::of_rows(base.weights, SequenceRows::width(base)) else return try refused(base, automaton)
            centred: CentredAutomaton = get AutomatonCentring::of(automaton) else return try refused(base, automaton)
            PriorShapes::owned(AutomatonCentring::view_of(automaton, &centred))

        # The log of the evidence for an automaton that a reading gives, relative to the base (THEORY §27.5).
        def relative(reading: ReadRows, base: ReadRows, automaton: Automaton) -> f64 error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            weighed: OwnedAutomaton = try prepared(base, automaton)
            if same(reading.weights, base.weights):
                # The ratio is one at any magnitude; only positive mass is needed, and support decides it (§27.8).
                raise DecodingError.NoMass if not Automata::supports(base, PriorShapes::automaton(&weighed))
                return 0.0
            try against(reading, PriorShapes::automaton(&weighed), try normalizer(base, PriorShapes::automaton(&weighed)))

        # As `prepared`, refusing an automaton that accepts nothing with any weight under the base.
        def supported(base: ReadRows, automaton: Automaton) -> OwnedAutomaton error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            weighed: OwnedAutomaton = try prepared(base, automaton)
            raise DecodingError.NoMass if not Automata::supports(base, PriorShapes::automaton(&weighed))
            weighed

        def against(reading: ReadRows, automaton: Automaton, log_base: f64) -> f64 error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            try difference(Automata::normalizer(reading, automaton), log_base)

        def base_normalizer(base: ReadRows, automaton: Automaton) -> f64 error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            try normalizer(base, automaton)

        def same(left: view[f64], right: view[f64]) -> bool can[Abort.Panic]:
            left.len == right.len and all place, value in left.enumerate() where value == right[place]

    private:
        # Why weights that cannot be centred are refused.
        def refused(base: ReadRows, automaton: Automaton) -> OwnedAutomaton error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            raise DecodingError.NoMass if Automata::normalizer(base, automaton) == UNREACHABLE
            raise DecodingError.Uncentred

module EvidenceSelections:
    private:
        def reading_of(state: EvidenceSelection&) -> ReadRows:
            ReadRows{weights: state.reading[:], alphabet: state.alphabet[:]}

        def length_of(state: EvidenceSelection&) -> i64:
            (state.reading.count / state.base.count).i64()

        def base_rows(state: EvidenceSelection&) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            [state.base[place % state.base.count] for place in 0..<state.reading.count]

        def model_of(state: EvidenceSelection&, candidate: i64) -> usize? can[Abort.Panic]:
            for place, model in state.models.enumerate():
                return place if model.candidate == candidate and model.length == length_of(state)
            null

        # Weigh a candidate against the base, once for each length.
        def met(state: mutable EvidenceSelection&, candidate: i64, automaton: Automaton?) -> usize error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            place: usize = get model_of(state, candidate) else state.models.count
            return place if place < state.models.count
            state.models <- state.models.push(EvidenceModel{candidate: candidate, length: length_of(state), automaton: try weighed(state, automaton), log_base: null})
            place

        def weighed(state: EvidenceSelection&, automaton: Automaton?) -> OwnedAutomaton? error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            given: Automaton = get automaton else return null
            raise DecodingError.Shape if given.alphabet.len != state.alphabet.count or any place, symbol in given.alphabet.enumerate() where symbol != state.alphabet[place]
            weights: darray[f64] = base_rows(state)
            try LogEvidence::supported(ReadRows{weights: weights[:], alphabet: state.alphabet[:]}, given)

        # The log evidence that the reading gives the model at PLACE, or null where it has nothing for this length.
        def evidence(state: mutable EvidenceSelection&, place: usize) -> f64? error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            automaton: OwnedAutomaton = get state.models[place].automaton else return null
            log_base: f64 =
                weights: darray[f64] = base_rows(state)
                return 0.0 if LogEvidence::same(state.reading[:], weights[:])
                get state.models[place].log_base else try LogEvidence::base_normalizer(ReadRows{weights: weights[:], alphabet: state.alphabet[:]}, PriorShapes::automaton(&automaton))
            state.models[place].log_base <- log_base
            try LogEvidence::against(reading_of(state), PriorShapes::automaton(&automaton), log_base)

        # Add to a candidate's score, and keep what rounding drops (a TwoSum residual). No evidence at all rules the
        # candidate out.
        def added(state: mutable EvidenceSelection&, candidate: i64, value: f64) -> void error[DecodingError] can[Abort.Panic]:
            if value == UNREACHABLE:
                state.scores[candidate] <- UNREACHABLE
                return
            state.scores[candidate], state.corrections[candidate] <-
                residual, result =
                    total: f64 = state.scores[candidate]
                    result: f64 = total + value
                    raise DecodingError.Overflow if not finite(result)
                    virtual: f64 = result - total
                    ((total - (result - virtual)) + (value - virtual), result)
                (result, partition_log_product(state.corrections[candidate], residual))
            raise DecodingError.Partition if state.corrections[candidate] != state.corrections[candidate]

        # Null is no evidence at all.
        def clipped(evidence: f64?, clip: f64?) -> f64:
            value: f64 = get evidence else UNREACHABLE
            limit: f64 = get clip else return value
            if value > limit:
                limit
            elif value < -limit:
                -limit
            else:
                value

        # The simultaneous error of all summed scores, each step rounded outward (THEORY §27.9). The platform's
        # logarithm is assumed right within one unit in the last place.
        def derived_error(clip: f64, alpha: f64, candidates: usize, count: i64) -> f64 error[DecodingError]:
            result: f64 =
                log_ratio: f64 = above(above(log((2 * candidates).f64())) - nextafter(log(alpha), UNREACHABLE))
                above(clip * above(sqrt(above(above(2.0 * count.f64()) * log_ratio))))
            raise DecodingError.Overflow if not finite(result)
            result

        def above(value: f64) -> f64:
            nextafter(value, -UNREACHABLE)

        # Whether BEST exceeds SCORE by at most twice TOLERANCE, decided without rounding.
        def close(best: f64, score: f64, tolerance: f64) -> bool can[Abort.Panic]:
            # Scores so far apart that their difference overflows can be halved exactly.
            terms: f64[4] = [best, -score, -tolerance, -tolerance] if finite(best - score) and finite(2.0 * tolerance) else [best / 2.0, -score / 2.0, -tolerance, 0.0]
            ExactSum::of(terms[:]) <= 0.0

    public:
        def opened(base: view[f64], alphabet: view[i64], candidates: i64, rule: SelectionRule) -> EvidenceSelection error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            raise DecodingError.Malformed if not finite(rule.tolerance) or rule.tolerance < 0.0
            if rule.clip is limit:
                raise DecodingError.Malformed if not finite(limit) or limit <= 0.0 or not (rule.alpha > 0.0 and rule.alpha < 1.0) or rule.tolerance != 0.0
            raise DecodingError.Shape if candidates <= 0 or base.len == 0 or base.len != alphabet.len
            raise DecodingError.Malformed if not LogEvidence::normalized(base, base)
            EvidenceSelection{base: base.clone(), alphabet: alphabet.clone(), rule: rule, scores: [0.0 for _ in 0..<candidates], corrections: [0.0 for _ in 0..<candidates], models: [], reading: [], count: 0}

        # Take the next reading, which every candidate is then to be scored on.
        def observe(state: mutable EvidenceSelection&, reading: view[f64]) -> void error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            raise DecodingError.Shape if reading.len % state.base.count != 0
            raise DecodingError.Malformed if not LogEvidence::normalized(reading, state.base[:])
            if state.reading.count == reading.len:
                SequenceRows::copied(reading, state.reading[:])
            else:
                state.reading <- reading.clone()
            state.count += 1

        # Score one candidate on the reading. AUTOMATON is what it has for sequences of this length, or null; it is
        # read when a length is met first, and must be the same for the same length.
        def score(state: mutable EvidenceSelection&, candidate: i64, automaton: Automaton?) -> f64 error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            raise DecodingError.Shape if candidate < 0 or candidate >= state.scores.count.i64() or state.count == 0
            return UNREACHABLE if state.scores[candidate] == UNREACHABLE
            try added(state, candidate, clipped(try evidence(state, try met(state, candidate, automaton)), state.rule.clip))
            state.scores[candidate]

        # Score the candidates from FIRST on, up to the first whose automaton for this length was not yet given. How
        # many of all were scored.
        def advance(state: mutable EvidenceSelection&, first: i64) -> i64 error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            for candidate in first..<state.scores.count.i64() |state|:
                if state.scores[candidate] != UNREACHABLE:
                    return candidate if model_of(state, candidate) == null
                    _: f64 = try score(state, candidate, null)
            state.scores.count.i64()

        # The first candidate that is as good as the best, once all readings are scored. The scores then hold what
        # rounding had dropped.
        def finished(state: mutable EvidenceSelection&) -> SelectedCandidate error[DecodingError] can[Abort.Panic]:
            for candidate, score in state.scores.enumerate() |state|:
                continue if score == UNREACHABLE
                state.scores[candidate] <- partition_log_product(score, state.corrections[candidate])
                state.corrections[candidate] <- 0.0
                raise DecodingError.Partition if state.scores[candidate] != state.scores[candidate]
            raise DecodingError.NoMass if state.count == 0 or all score in state.scores where score == UNREACHABLE
            allowed: f64 =
                clip: f64 = get state.rule.clip else 0.0
                state.rule.tolerance if clip == 0.0 else try derived_error(clip, state.rule.alpha, state.scores.count, state.count)
            chosen: i64 =
                best: i64 =
                    for candidate, score in state.scores.enumerate() |best: i64 = 0| -> best:
                        best <- candidate.i64() if score > state.scores[best] else best
                for candidate, score in state.scores.enumerate() |chosen: i64 = best| -> chosen:
                    if score != UNREACHABLE and close(state.scores[best], score, allowed):
                        chosen <- candidate.i64()
                        break
            SelectedCandidate{index: chosen, count: state.count, tolerance: allowed}
