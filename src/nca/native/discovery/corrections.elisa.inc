"""
Which answers of an expert are to be corrected, by what a feature says of the case (THEORY §36.12), and which sets of
features to try together (§36.5).
"""
include "../decoders/fitting.elisa.inc"

module Corrections:
    public:
        # For each key the place at which the label came first that is right on more of its cases than the expert is, or -1.
        # `right` says on which cases the expert is. With `preserving` a key is left alone if a case that the expert is right
        # on would then be wrong (its correction would break what works).
        def fitted(keys: view[i64], labels: view[i64], right: view[u8], key_count: i64, label_count: i64, preserving: bool) -> darray[i64] error[DecoderError] can[Memory.Allocate, Abort.Panic]:
            raise DecoderError.Malformed if right.len != keys.len or not Decoders::fits(keys, labels, key_count, label_count)
            places: darray[i64] = Decoders::labelled(keys, labels, key_count, label_count)
            for case, key in keys.enumerate() |gains: darray[i64] = [0 for _ in places], broken: darray[bool] = [false for _ in places]| -> [place if place >= 0 and gains[key] > 0 and not (preserving and broken[key]) else -1 for key, place in places.enumerate()]:
                gains[key] <- gains[key] + (1 if labels[case] == labels[places[key]] else 0) - (1 if right[case] != 0 else 0)
                broken[key] <- broken[key] or (right[case] != 0 and labels[case] != labels[places[key]])

module Subsets:
    private:
        # Writes numbers that follow on each other from a place on.
        def counted_on(chosen: mutable darray[i64]&, start: usize, first: i64) -> bool can[Abort.Panic]:
            chosen[start:chosen.count] <- [first + place.i64() for place in 0..<chosen.count - start]
            true

        # Steps to the next choice of as many of `count`, in order, or says that there is none.
        def stepped(chosen: mutable darray[i64]&, count: i64) -> bool can[Abort.Panic]:
            for back in 0..<chosen.count |chosen| -> false:
                at: usize = chosen.count - 1 - back
                continue if chosen[at] + 1 + back.i64() >= count
                return counted_on(chosen, at, chosen[at] + 1)

        def add_size(rows: mutable NumberRows&, count: i64, size: i64, limit: i64) -> void can[Memory.Allocate, Abort.Panic]:
            while rows.ends.count.i64() < limit |rows, chosen: darray[i64] = [number for number in 0..<size]|:
                for number in chosen |rows|:
                    rows.values.push(number)
                rows.ends.push(rows.values.count.i64())
                break if not stepped(&chosen, count)

    public:
        # Steps from a set of `count` things to the next of its size or else to the first that is one larger, up to `most`, or
        # says that there is none. The empty set comes before the others.
        def next(chosen: mutable darray[i64]&, count: i64, most: i64) -> bool can[Memory.Allocate, Abort.Panic]:
            return true if chosen.count > 0 and stepped(chosen, count)
            return false if chosen.count.i64() >= most or chosen.count.i64() >= count
            chosen.push(0)
            counted_on(chosen, 0, 0)

        # The sets of 1 to `most` of `count` things, the smallest first and those of a size in their order, no more than
        # `limit` of them.
        def listed(count: i64, most: i64, limit: i64) -> NumberRows can[Memory.Allocate, Abort.Panic]:
            for size in 1..<(most if most < count else count) + 1 |rows: NumberRows = Rows::empty()| -> rows:
                add_size(&rows, count, size, limit)
