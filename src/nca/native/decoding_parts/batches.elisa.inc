# Many arity sequences decoded in one call, each as `decode` and `decode_log` together do
# for one: linear space first, log space when that loses precision.
#
# `log_probs` holds every sequence's rows end to end, one log-probability per entry of
# `alphabet`, and `row_ends` the cumulative row count after each sequence. Each sequence
# leaves a status: 0 decoded, with its log Z, arities and marginal rows written in place;
# 1 when no parseable sequence has positive weight; 2 when the caller must decode it
# alone, because its inputs are not log weights or its marginals lost precision (the
# single-sequence path can retry those in centred form).

const DecodeStatus_Decoded: i64 = 0
const DecodeStatus_Unparseable: i64 = 1
const DecodeStatus_Alone: i64 = 2

def decode_many(log_probs: view[f64], row_ends: view[i64], alphabet: view[i64], statuses: mutable view[i64], log_normalizers: mutable view[f64], arities: mutable view[i64], marginals: mutable view[f64]) -> i64 can[Memory.Allocate, Abort.Panic]:
    width: usize = alphabet.len
    return -1 if width == 0 or log_probs.len % width != 0 or any arity in alphabet where arity < 0
    return -1 if statuses.len != row_ends.len or log_normalizers.len != row_ends.len or arities.len != log_probs.len / width or marginals.len != log_probs.len
    return -1 if not all index in 0..<row_ends.len where row_ends[index] >= (row_ends[index - 1] if index > 0 else 0) and row_ends[index].usize() <= arities.len
    return -1 if row_ends.len > 0 and row_ends[row_ends.len - 1].usize() != arities.len
    for sequence in 0..<row_ends.len |statuses, log_normalizers, arities, marginals, decoded: mutable i64 = 0| -> decoded:
        region sequence_scratch:
            status: i64 =
                first: usize = (row_ends[sequence - 1] if sequence > 0 else 0).usize()
                last: usize = row_ends[sequence].usize()
                decoded_into(log_probs[first * width..<last * width], alphabet, last - first, log_normalizers[sequence..<sequence + 1], arities[first..<last], marginals[first * width..<last * width])
            statuses[sequence] <- status
            decoded <- decoded + (1 if status == DecodeStatus_Decoded else 0)

# One sequence of `count` rows; the status as `decode_many` gives it.
def decoded_into(log_probs: view[f64], alphabet: view[i64], count: usize, log_normalizer: mutable view[f64], arities: mutable view[i64], marginals: mutable view[f64]) -> i64 can[Memory.Allocate, Abort.Panic]:
    return DecodeStatus_Unparseable if count == 0
    return DecodeStatus_Alone if any value in log_probs where value != value or value == -log(0.0)
    found: darray[f64] =
        clamped: darray[i64] = [arity if arity <= count.i64() else count.i64() for arity in alphabet]
        linear: darray[f64] = decode(log_probs, clamped[0..<clamped.count])
        decode_log(log_probs, clamped[0..<clamped.count]) if linear[0] <= -1.0e300 else linear
    return DecodeStatus_Unparseable if found.count == 0
    return DecodeStatus_Alone if found[0] != found[0] or found.count != 1 + count + count * alphabet.len
    return DecodeStatus_Alone if not posterior_rows_valid(found[1 + count..<found.count], alphabet.len.i64(), 1.01e-8)
    log_normalizer[0] <- found[0]
    _ =
        for row in 0..<count |arities|:
            arities[row] <- found[1 + row].i64()
    for index in 0..<count * alphabet.len |marginals|:
        marginals[index] <- found[1 + count + index]
    DecodeStatus_Decoded
