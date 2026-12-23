"""
Quotients of what an expert says: answers that most often have the same label are one (THEORY §36.48).

A quotient is stored as canonical JSON, and its keys have their order from this: they come in the order of the bytes that
each is written as. The codes are numbered in that order, so neither depends on the order of the cases or on the labels' names.
"""
include "std:collections.elisa"
include "../decoders/fitting.elisa.inc"
include "../packages/canonical.elisa.inc"

# The code of each key, by its number, and that of a key that was not there.
struct Quotient:
    codes: darray[i64]
    fallback: i64

# Each key as canonical JSON, one after another, and where each ends.
struct WrittenKeys:
    bytes: mutable darray[u8]
    ends: mutable darray[i64]

struct WrittenKey:
    bytes: view[u8]
    number: i64

module Quotients:
    private:
        def before(left: WrittenKey, right: WrittenKey) -> bool can[Abort.Panic]:
            CanonicalJson::before(left.bytes, right.bytes)

        def bytes_of[@storage](keys: WrittenKeys& @storage, key: i64) -> view[u8] @storage can[Abort.Panic]:
            keys.bytes[(keys.ends[key - 1] if key > 0 else 0):keys.ends[key]]

        def add_number(text: mutable darray[u8]&, number: i64) -> void can[Memory.Allocate, Abort.Panic]:
            requires number >= 0
            text.extend(CanonicalJson::whole_digits(number.u64())[:])

    public:
        # The keys in the order of their bytes.
        def ordered(keys: WrittenKeys&) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            order: mutable darray[WrittenKey] = [WrittenKey{bytes: bytes_of(keys, key), number: key} for key in 0..<keys.ends.count.i64()]
            sort[WrittenKey](order, before)
            [key.number for key in order]

        # The codes of keys by the labels that they had most often. They are numbered from 0 on as the keys in `order`, which has
        # each key once, first need them. The label seen most often at all is that of any other key, and has a code of its own
        # where no key has it.
        def fitted(keys: view[i64], labels: view[i64], order: view[i64], label_count: i64) -> Quotient error[DecoderError] can[Memory.Allocate, Abort.Panic]:
            raise DecoderError.Malformed if not Decoders::fits(keys, labels, order.len.i64(), label_count)
            raise DecoderError.Malformed if any key in order where key < 0 or key >= order.len.i64()
            places: darray[i64] = Decoders::labelled(keys, labels, order.len.i64(), label_count)
            raise DecoderError.Malformed if any key in order where places[key] < 0
            commonest: i64 = labels[Decoders::fallback(labels, label_count)]
            for key in order |known: darray[i64] = [-1 for _ in 0..<label_count], codes: darray[i64] = [-1 for _ in order], count: i64 = 0| -> Quotient{codes: codes, fallback: known[commonest] if known[commonest] >= 0 else count}:
                label: i64 = labels[places[key]]
                if known[label] < 0:
                    known[label] <- count
                    count <- count + 1
                codes[key] <- known[label]

        # A quotient as it is stored: an object with the `fallback` and the `table`, a list of pairs of a key and its code.
        def written(keys: WrittenKeys&, order: view[i64], quotient: Quotient&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            text: mutable darray[u8] = "{\"fallback\":"[:].clone()
            _ = |text|
                add_number(&text, quotient.fallback)
                text.extend(",\"table\":["[:])
                for place, key in order.enumerate() |text|:
                    text.extend(",["[:] if place > 0 else "["[:])
                    text.extend(bytes_of(keys, key))
                    text.push(44)
                    add_number(&text, quotient.codes[key])
                    text.push(93)
                text.extend("]}"[:])
            text
