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
            # Its rows are no log weights or its marginals lost precision. Decoded alone, it says which.
            Refused

        def tiles(row_ends: view[i64], rows: usize) -> bool can[Abort.Panic]:
            return rows == 0 if row_ends.len == 0
            return false if row_ends[0] < 0 or any index in 1..<row_ends.len where row_ends[index] < row_ends[index - 1]
            row_ends[row_ends.len - 1].usize() == rows

        def kept(found: Decoding?, log_z: mutable view[f64], arities: mutable view[i64], marginals: mutable view[f64]) -> BatchStatus can[Abort.Panic]:
            decoding: Decoding = get found else return BatchStatus.Unparseable
            log_z[0] <- decoding.log_z
            SequenceRows::copied(decoding.symbols[:], arities)
            SequenceRows::copied(decoding.marginals[:], marginals)
            BatchStatus.Decoded

        def decoded_into(weights: view[f64], alphabet: view[i64], log_z: mutable view[f64], arities: mutable view[i64], marginals: mutable view[f64]) -> BatchStatus can[Memory.Allocate, Abort.Panic]:
            return BatchStatus.Unparseable if arities.len == 0
            return BatchStatus.Refused if not LogWeights::valid(weights)
            catch (FormatDecoder::decoded(weights, alphabet, arities.len.i64())):
                found: kept(found, log_z, arities, marginals)
                error _: BatchStatus.Refused

    public:
        # Marks the sequences that were decoded. The first that was refused, or -1.
        def marked(statuses: view[i64], found: mutable view[u8]) -> i64 can[Abort.Panic]:
            requires found.len == statuses.len
            found[:] <- [1 if status == 0 else 0 for status in statuses]
            ((place.i64() if refused < 0 and status == 2 else refused) for place, status in statuses.enumerate() with refused: i64 = -1)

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
