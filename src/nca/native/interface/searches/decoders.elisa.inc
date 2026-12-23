"""
The C interface of fitting a decoder to labelled data (THEORY §36.3, `decoders/fitting.elisa.inc`).

The caller numbers its keys below the length of `places` and its labels below `labels_met`. `decoders_fit` gives for
each key the place in the data at which the label that it had most often came first, or -1 for a key that is not there,
and in `fallback` that of the label seen most often at all, for other keys. Of labels seen as often it is the first.
"""
include "../../decoders/fitting.elisa.inc"

module DecoderInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Malformed: i32 = 200

        def write(places: view[i64], output: mutable view[i64]) -> void can[Abort.Panic]:
            for key, place in places.enumerate() |output|:
                output[key] <- place

    public:
        def fit(keys: view[i64], labels: view[i64], labels_met: i64, places: mutable view[i64], fallback: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if fallback.len != 1
            return Malformed if not Decoders::fits(keys, labels, places.len.i64(), labels_met)
            write(Decoders::labelled(keys, labels, places.len.i64(), labels_met)[:], places)
            fallback[0] <- Decoders::fallback(labels, labels_met)
            Success

export fn elisa_agent_decoders_fit(keys: view[i64], labels: view[i64], labels_met: i64, places: mutable view[i64], fallback: mutable view[i64]) -> i32 = DecoderInterface::fit
