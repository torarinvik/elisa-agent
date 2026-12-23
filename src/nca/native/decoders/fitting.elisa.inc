"""
Fitting a decoder to labelled data (THEORY §36.3): for each key the label that it had most often, and for keys not in the
data the one most often seen at all. Of labels seen as often it is the one that came first.
"""
include "../planner/rows.elisa.inc"

error DecoderError:
    # There is no data, or its numbers do not fit together.
    Malformed

# A key with one of its labels, by the order in which they first came together.
struct LabelCounts:
    numbers: mutable NumberMap
    keys: mutable darray[i64]
    firsts: mutable darray[i64]
    counts: mutable darray[i64]

module Decoders:
    private:
        def add(pairs: mutable LabelCounts&, key: i64, pair: i64, place: i64) -> void can[Memory.Allocate, Abort.Panic]:
            requires pair >= 0
            number: i64 = NumberMaps::found(&pairs.numbers, pair, -1)
            if number >= 0:
                pairs.counts[number] <- pairs.counts[number] + 1
            else:
                NumberMaps::put(&pairs.numbers, pair, pairs.keys.count.i64())
                pairs.keys.push(key)
                pairs.firsts.push(place)
                pairs.counts.push(1)

        # For each key the pair that came most often, the first of several, or -1.
        def commonest(pairs: LabelCounts&, keys: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for pair, key in pairs.keys.enumerate() |best: darray[i64] = [-1 for _ in 0..<keys]| -> best:
                best[key] <- pair.i64() if best[key] < 0 or pairs.counts[pair] > pairs.counts[best[key]] else best[key]

        def paired(keys: view[i64], labels: view[i64], label_count: i64) -> LabelCounts can[Memory.Allocate, Abort.Panic]:
            for place, key in keys.enumerate() |pairs: LabelCounts = LabelCounts{numbers: NumberMaps::empty(), keys: [], firsts: [], counts: []}| -> pairs:
                add(&pairs, key, key * label_count + labels[place], place.i64())

    public:
        # Whether each place of the data has a key and a label, by numbers below these counts.
        def fits(keys: view[i64], labels: view[i64], key_count: i64, label_count: i64) -> bool can[Abort.Panic]:
            return false if keys.len == 0 or keys.len != labels.len or key_count < 1 or label_count < 1 or key_count > 1 << 31 or label_count > 1 << 31
            return false if any key in keys where key < 0 or key >= key_count
            not any label in labels where label < 0 or label >= label_count

        # For each key the place in the data at which its label came first, or -1 for a key that is not there.
        def labelled(keys: view[i64], labels: view[i64], key_count: i64, label_count: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            pairs: LabelCounts = paired(keys, labels, label_count)
            [pairs.firsts[pair] if pair >= 0 else -1 for pair in commonest(&pairs, key_count)]

        # On how many places the label that each key had most often is the one there.
        def right(keys: view[i64], labels: view[i64], key_count: i64, label_count: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            pairs: LabelCounts = paired(keys, labels, label_count)
            (total + pairs.counts[pair] for pair in commonest(&pairs, key_count) if pair >= 0 with total: i64 = 0)

        # The place at which the label seen most often came first.
        def fallback(labels: view[i64], label_count: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            keys: darray[i64] = [0 for _ in labels]
            labelled(keys[:], labels, 1, label_count)[0]
