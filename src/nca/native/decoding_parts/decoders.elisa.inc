# A whole decoding of one sequence among the prefix terms (THEORY §21): in linear space, in log space where that loses
# precision, and once more with centred rows where that does too.
module FormatDecoder:
    private:
        # Arities above the sequence's length can take part in no term, so all of them may stand for the first such.
        def clamped(alphabet: view[i64], length: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            [arity if arity <= length else length for arity in alphabet]

        # The first failure stands where centring cannot help either.
        def centred(weights: view[f64], alphabet: view[i64], length: i64) -> Decoding error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            rows: CentredRows = get Centring::of_rows(weights, alphabet.len.i64()) else raise DecodingError.Marginals
            raise DecodingError.Marginals if Centring::idle(&rows)
            catch (attempted(rows.weights[:], alphabet, length)):
                result:
                    found: Decoding = get result else raise DecodingError.Marginals
                    log_z: f64 = Centring::restored(&rows, found.log_z)
                    raise DecodingError.Marginals if not finite(log_z)
                    Decoding{log_z: log_z, symbols: found.symbols, marginals: found.marginals}
                error _: raise DecodingError.Marginals

    public:
        # Decode the rows as they are. Null where no term of this length has any weight. The caller checks shapes and
        # weights.
        def attempted(weights: view[f64], alphabet: view[i64], length: i64) -> Decoding? error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            return null if length == 0
            found: Decoding =
                arities: darray[i64] = clamped(alphabet, length)
                rows: ReadRows = ReadRows{weights: weights, alphabet: arities[:]}
                get LinearFormat::decoded(rows, length) else get (try LogFormat::decoded(rows, length)) else return null
            raise DecodingError.Marginals if not NormalizedRows::posterior(found.marginals[:], alphabet.len.i64())
            found

        # Whether the rows hold log weights over an alphabet of distinct arities.
        def check(rows: ReadRows, length: i64) -> void error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            raise DecodingError.Shape if rows.alphabet.len == 0 or rows.weights.len.i64() / SequenceRows::width(rows) != length or rows.weights.len % rows.alphabet.len != 0
            raise DecodingError.Malformed if not LogWeights::valid(rows.weights) or any arity in rows.alphabet where arity < 0
            raise DecodingError.Malformed if not SelectionColumns::distinct(rows.alphabet)

        # Null where no term of this length has any weight. The caller has checked shapes and weights.
        def decoded(weights: view[f64], alphabet: view[i64], length: i64) -> Decoding? error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            catch (attempted(weights, alphabet, length)):
                found: found
                error reason:
                    raise reason if reason != DecodingError.Marginals
                    try centred(weights, alphabet, length)

# A whole decoding of one sequence under a weighted automaton (THEORY §27.2), with one more try with centred rows and
# weights where precision was lost.
module AutomatonDecoder:
    private:
        # Whether some sequence has weight after all, which a lost sum hides.
        def weighted(rows: ReadRows, automaton: Automaton) -> bool error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            log_z: f64 = Automata::normalizer(rows, automaton)
            raise DecodingError.Overflow if log_z != log_z or log_z == -UNREACHABLE
            log_z != UNREACHABLE

        # The answer where decoding found nothing, which is no answer where some sequence has weight.
        def nothing(rows: ReadRows, automaton: Automaton) -> Decoding? error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            raise DecodingError.Unavailable if try weighted(rows, automaton)
            null

        def attempted(rows: ReadRows, automaton: Automaton) -> Decoding? error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            found: Decoding = get Automata::decoded(rows, automaton) else return try nothing(rows, automaton)
            raise DecodingError.Overflow if not finite(found.log_z)
            raise DecodingError.Marginals if found.symbols.count > 0 and not NormalizedRows::posterior(found.marginals[:], automaton.alphabet.len.i64())
            found

        # What centring gives, or the first failure where it cannot help.
        def centred(rows: ReadRows, automaton: Automaton, failure: DecodingError) -> Decoding error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            weights: CentredRows = get Centring::of_rows(rows.weights, SequenceRows::width(rows)) else raise failure
            edges: CentredAutomaton = get AutomatonCentring::of(automaton) else raise failure
            raise failure if not finite(AutomatonCentring::restored(&weights, &edges, 0.0)) or (Centring::idle(&weights) and edges.edge_offset == 0.0 and edges.final_offset == 0.0)
            catch (attempted(ReadRows{weights: weights.weights[:], alphabet: rows.alphabet}, AutomatonCentring::view_of(automaton, &edges))):
                result:
                    found: Decoding = get result else raise failure
                    log_z: f64 = AutomatonCentring::restored(&weights, &edges, found.log_z)
                    raise failure if not finite(log_z)
                    Decoding{log_z: log_z, symbols: found.symbols, marginals: found.marginals}
                error _: raise failure

        # The best sequence with centred rows and weights, or null where none has any weight.
        def centred_best(rows: ReadRows, automaton: Automaton) -> darray[i64]? error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            return null if not try weighted(rows, automaton)
            found: darray[i64] =
                weights: CentredRows = get Centring::of_rows(rows.weights, SequenceRows::width(rows)) else raise DecodingError.Unavailable
                edges: CentredAutomaton = get AutomatonCentring::of(automaton) else raise DecodingError.Unavailable
                raise DecodingError.Unavailable if not finite(AutomatonCentring::restored(&weights, &edges, 0.0))
                get Automata::best(ReadRows{weights: weights.weights[:], alphabet: rows.alphabet}, AutomatonCentring::view_of(automaton, &edges)) else raise DecodingError.Unavailable
            found

    public:
        # Whether the rows and the automaton belong together and hold log weights.
        def check(rows: ReadRows, automaton: Automaton) -> void error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            raise DecodingError.Malformed if not Automata::valid(automaton) or not SelectionColumns::distinct(automaton.alphabet) or any symbol in automaton.alphabet where symbol < 0
            raise DecodingError.Shape if rows.weights.len % automaton.alphabet.len != 0
            raise DecodingError.Malformed if not LogWeights::valid(rows.weights)

        # Null where the automaton accepts no sequence with any weight. The caller has checked both.
        def decoded(rows: ReadRows, automaton: Automaton) -> Decoding? error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            catch (attempted(rows, automaton)):
                found: found
                error reason:
                    raise reason if reason != DecodingError.Marginals and reason != DecodingError.Unavailable
                    try centred(rows, automaton, reason)

        # The likeliest accepted sequence, without sums or shares.
        def best(rows: ReadRows, automaton: Automaton) -> darray[i64]? error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            if rows.weights.len == 0:
                return null if automaton.final[automaton.start] == UNREACHABLE
                return []
            found: darray[i64] = get Automata::best(rows, automaton) else return try centred_best(rows, automaton)
            found
