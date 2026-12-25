"""
Prefix terms (THEORY §21-23). The alphabet names arities. A sequence of arities is a term when each symbol is
followed by as many subterms as its arity and nothing is left over.

`terms_decode` finds the likeliest term among all of its length, by the counter of subterms still awaited. It writes the
term's arities, the log of all terms' weight, and where `shares` has room for as many numbers as `log_weights` holds,
what share of that weight each class has at each position. `terms_decode_many` decodes many sequences in one call.
Their rows follow one another, each sequence's ending at its `row_ends`. Each leaves in `statuses` 0, 1 where no
term has weight, or 2 where it was refused, for which `terms_decode` gives the reason.

`terms_decode_banded` wants rows of log probabilities and decodes only near the likeliest class at each position. The
band widens until all weight outside is at most `slack` times that inside. `numbers` receives a bound on the risk that
the term is wrong, and `counts` whether it is certainly the likeliest of all, how many changes from the reference the
band excludes, and how many states wide it is to either side.

`terms_risk` gives the chance that `selected` is not the term, given that one of its length is: the weight of all
others over that of all (Theorem 27.16). `terms_weight` gives the log weight of one term.
`terms_children` writes each symbol's first subterm's place among `children` at `offsets`, one more offset for the end, and
where each subterm begins. It answers 126 where the arities form no term.
"""
module TermInterface:
    private:
        const Success: i32 = DecodingStatus::Success
        const Shape: i32 = DecodingStatus::Shape

        def rows_of(log_weights: view[f64], alphabet: view[i64]) -> ReadRows:
            ReadRows{weights: log_weights, alphabet: alphabet}

        def written(result: Decoding?, arities: mutable view[i64], shares: mutable view[f64], log_total: mutable view[f64]) -> i32 can[Abort.Panic]:
            found: Decoding = get result else return DecodingStatus::Empty
            SequenceRows::copied(found.symbols[:], arities)
            SequenceRows::copied(found.marginals[:], shares)
            DecodingStatus::told(found.log_z, log_total)

        def checked(log_weights: view[f64], alphabet: view[i64], length: i64) -> Decoding? error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            try FormatDecoder::check(rows_of(log_weights, alphabet), length)
            try FormatDecoder::decoded(log_weights, alphabet, length)

        def certified(result: BandAnswer?, arities: mutable view[i64], numbers: mutable view[f64], counts: mutable view[i64]) -> i32 can[Abort.Panic]:
            found: BandAnswer = get result else return DecodingStatus::Empty
            SequenceRows::copied(found.arities[:], arities)
            counts[0] <- 1 if found.exact else 0
            counts[1] <- found.changes
            counts[2] <- found.half
            DecodingStatus::told(found.risk, numbers)

        def banded(rows: ReadRows, length: i64, slack: f64) -> BandAnswer? error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            try FormatDecoder::check(rows, length)
            try BandDecoder::decoded(rows, slack)

        def risk_of(rows: ReadRows, selected: view[i64]) -> f64 error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            try FormatDecoder::check(rows, selected.len.i64())
            raise DecodingError.Shape if selected.len == 0
            try SequenceRisk::of_format(rows, selected)

    public:
        def decode(log_weights: view[f64], alphabet: view[i64], arities: mutable view[i64], shares: mutable view[f64], log_total: mutable view[f64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if log_total.len != 1 or (shares.len != 0 and shares.len != log_weights.len)
            catch (checked(log_weights, alphabet, arities.len.i64())):
                found: written(found, arities, shares, log_total)
                error reason: DecodingStatus::refused(reason)

        def decode_many(log_weights: view[f64], row_ends: view[i64], alphabet: view[i64], statuses: mutable view[i64], log_totals: mutable view[f64], arities: mutable view[i64], shares: mutable view[f64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return DecodingStatus::refused(DecodingError.Malformed) if not SelectionColumns::distinct(alphabet)
            return Shape if FormatBatch::decoded(log_weights, row_ends, alphabet, statuses, log_totals, arities, shares) < 0
            Success

        def decode_banded(log_weights: view[f64], alphabet: view[i64], slack: f64, arities: mutable view[i64], numbers: mutable view[f64], counts: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if numbers.len != 1 or counts.len != 3
            catch (banded(rows_of(log_weights, alphabet), arities.len.i64(), slack)):
                found: certified(found, arities, numbers, counts)
                error reason: DecodingStatus::refused(reason)

        def risk(log_weights: view[f64], alphabet: view[i64], selected: view[i64], chance: mutable view[f64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if chance.len != 1
            catch (risk_of(rows_of(log_weights, alphabet), selected)):
                value: DecodingStatus::told(value, chance)
                error reason: DecodingStatus::refused(reason)

        def weight(log_weights: view[f64], alphabet: view[i64], selected: view[i64], log_weight: mutable view[f64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if log_weight.len != 1 or not matrix_shape(log_weights.len.i64(), selected.len.i64(), alphabet.len.i64())
            return DecodingStatus::refused(DecodingError.Malformed) if not LogWeights::valid(log_weights)
            value: f64 = get SelectedSequence::accepted(log_weights, alphabet, selected) else return DecodingStatus::refused(DecodingError.Rejected)
            return DecodingStatus::refused(DecodingError.Weight) if value != value or value == -UNREACHABLE
            DecodingStatus::told(value, log_weight)

        def children(arities: view[i64], offsets: mutable view[i64], children: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if arities.len == 0 or offsets.len != arities.len + 1 or children.len + 1 != arities.len
            slots: darray[i64] = PrefixTerms::children(arities)
            return DecodingStatus::refused(DecodingError.Rejected) if slots.count == 0
            SequenceRows::copied(slots[:], offsets)
            SequenceRows::copied(slots[offsets.len:], children)
            Success

export fn elisa_agent_terms_decode(log_weights: view[f64], alphabet: view[i64], arities: mutable view[i64], shares: mutable view[f64], log_total: mutable view[f64]) -> i32 = TermInterface::decode
export fn elisa_agent_terms_decode_many(log_weights: view[f64], row_ends: view[i64], alphabet: view[i64], statuses: mutable view[i64], log_totals: mutable view[f64], arities: mutable view[i64], shares: mutable view[f64]) -> i32 = TermInterface::decode_many
export fn elisa_agent_terms_decode_banded(log_weights: view[f64], alphabet: view[i64], slack: f64, arities: mutable view[i64], numbers: mutable view[f64], counts: mutable view[i64]) -> i32 = TermInterface::decode_banded
export fn elisa_agent_terms_risk(log_weights: view[f64], alphabet: view[i64], selected: view[i64], chance: mutable view[f64]) -> i32 = TermInterface::risk
export fn elisa_agent_terms_weight(log_weights: view[f64], alphabet: view[i64], selected: view[i64], log_weight: mutable view[f64]) -> i32 = TermInterface::weight
export fn elisa_agent_terms_children(arities: view[i64], offsets: mutable view[i64], children: mutable view[i64]) -> i32 = TermInterface::children
