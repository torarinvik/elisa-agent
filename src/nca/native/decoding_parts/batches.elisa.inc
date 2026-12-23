# A sequence decoded as far as its rows as given allow: in linear space, or in log space where that loses precision.
module FormatDecoder:
    private:
        # Arities above the sequence's length can take part in no term, so all of them may stand for the first such.
        def clamped(alphabet: view[i64], length: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            [arity if arity <= length else length for arity in alphabet]

    public:
        # Null where no term of this length has any weight. The caller checks shapes and weights.
        def attempted(weights: view[f64], alphabet: view[i64], length: i64) -> Decoding? error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            return null if length == 0
            found: Decoding =
                arities: darray[i64] = clamped(alphabet, length)
                rows: ReadRows = ReadRows{weights: weights, alphabet: arities[:]}
                get LinearFormat::decoded(rows, length) else get (try LogFormat::decoded(rows, length)) else return null
            raise DecodingError.Marginals if not NormalizedRows::posterior(found.marginals[:], alphabet.len.i64())
            found

# Many sequences decoded in one call, each as `FormatDecoder` decodes one.
#
# `weights` holds every sequence's rows end to end, one log weight per entry of the alphabet, and `row_ends` the
# cumulative row count after each sequence. Each sequence leaves a status, and where that is Decoded, its log Z, its
# arities and its marginal rows in place.
module FormatBatch:
    private:
        const enum BatchStatus of i64:
            Decoded
            # No term has positive weight.
            Unparseable
            # The caller must decode it alone, because its rows are no log weights or its marginals lost precision; a
            # single sequence can be decoded once more with centred rows.
            Alone

        def tiles(row_ends: view[i64], rows: usize) -> bool can[Abort.Panic]:
            return rows == 0 if row_ends.len == 0
            return false if row_ends[0] < 0 or any index in 1..<row_ends.len where row_ends[index] < row_ends[index - 1]
            row_ends[row_ends.len - 1].usize() == rows

        def kept(found: Decoding?, log_z: mutable view[f64], arities: mutable view[i64], marginals: mutable view[f64]) -> BatchStatus can[Abort.Panic]:
            decoding: Decoding = get found else return BatchStatus.Unparseable
            log_z[0] <- decoding.log_z
            Rows::copied(decoding.symbols[:], arities)
            Rows::copied(decoding.marginals[:], marginals)
            BatchStatus.Decoded

        def decoded_into(weights: view[f64], alphabet: view[i64], log_z: mutable view[f64], arities: mutable view[i64], marginals: mutable view[f64]) -> BatchStatus can[Memory.Allocate, Abort.Panic]:
            return BatchStatus.Unparseable if arities.len == 0
            return BatchStatus.Alone if not LogWeights::valid(weights)
            catch (FormatDecoder::attempted(weights, alphabet, arities.len.i64())):
                found: kept(found, log_z, arities, marginals)
                error _: BatchStatus.Alone

    public:
        # How many sequences were decoded, or -1 where the arrays do not belong together.
        def decoded(weights: view[f64], row_ends: view[i64], alphabet: view[i64], statuses: mutable view[i64], log_normalizers: mutable view[f64], arities: mutable view[i64], marginals: mutable view[f64]) -> i64 can[Memory.Allocate, Abort.Panic]:
            return -1 if alphabet.len == 0 or weights.len % alphabet.len != 0 or any arity in alphabet where arity < 0
            return -1 if statuses.len != row_ends.len or log_normalizers.len != row_ends.len or arities.len != weights.len / alphabet.len or marginals.len != weights.len or not tiles(row_ends, arities.len)
            for index, end in row_ends.enumerate() |statuses, log_normalizers, arities, marginals, decoded: i64 = 0, first: usize = 0| -> decoded:
                # What one sequence needed is given back before the next.
                region sequence_scratch:
                    statuses[index] <- decoded_into(weights[first * alphabet.len:end.usize() * alphabet.len], alphabet, log_normalizers[index:index + 1], arities[first:end.usize()], marginals[first * alphabet.len:end.usize() * alphabet.len]).cast[i64]
                decoded += 1 if statuses[index] == 0 else 0
                first <- end.usize()
