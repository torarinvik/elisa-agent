"""
Hypotheses and what tests showed as entries of a channel (THEORY §87.4), each canonical JSON:

    {"kind":"shown","outcome":OUTCOME,"test":TEST}
    {"kind":"proposed","name":NAME,"rule":[[TEST,OUTCOME],...]}

A name is a text, and tests and outcomes are any values that are written as canonical JSON. The pairs of a rule stand in the
order in which they were given, so the same rule given in another order is written otherwise.
"""
include "std:collections.elisa"
include "../discovery/quotients.elisa.inc"

# An entry that was read: for what a test showed the places of this test and the outcome in the document, and for a hypothesis
# that of its name, else -1, and those of the test and the outcome of each pair.
struct HypothesisEntry:
    document: JsonDocument
    name: i64
    pairs: darray[usize]

module HypothesisEntries:
    private:
        def bytes_of[@storage](written: WrittenKeys& @storage, place: i64) -> view[u8] @storage can[Abort.Panic]:
            written.bytes[(written.ends[place - 1] if place > 0 else 0):written.ends[place]]

        # An entry whose bytes a reader takes.
        def readable(entry: darray[u8]) -> darray[u8] error[CanonicalError] can[Memory.Allocate, Abort.Panic]:
            _ = try CanonicalJson::read(entry[:])
            entry

        def is_kind(document: JsonDocument&, kind: sview) -> bool can[Abort.Panic]:
            if CanonicalJson::member(document, 0, "kind") is place:
                return document.nodes[place].shape == JsonShape.Text and CanonicalJson::spelled(document, place) == kind
            false

        def under(document: JsonDocument&, key: sview) -> usize error[CanonicalError] can[Abort.Panic]:
            get CanonicalJson::member(document, 0, key) else raise CanonicalError.Malformed

        # The places of the tests and outcomes of a rule by turns.
        def pairs_of(document: JsonDocument&, rule: usize) -> darray[usize] error[CanonicalError] can[Memory.Allocate, Abort.Panic]:
            raise CanonicalError.Malformed if document.nodes[rule].shape != JsonShape.List
            for pair in CanonicalJson::held(document, rule) |pairs: darray[usize] = []| -> pairs:
                parts: darray[usize] = CanonicalJson::held(document, pair)
                raise CanonicalError.Malformed if document.nodes[pair].shape != JsonShape.List or parts.count != 2
                pairs.push(parts[0])
                pairs.push(parts[1])

    public:
        # What a test showed.
        def shown(test: view[u8], outcome: view[u8]) -> darray[u8] error[CanonicalError] can[Memory.Allocate, Abort.Panic]:
            text: mutable darray[u8] = "{\"kind\":\"shown\",\"outcome\":"[:].clone()
            _ = |text|
                text.extend(outcome)
                text.extend(",\"test\":"[:])
                text.extend(test)
                text.push(125)
            try readable(text)

        # A hypothesis by the tests that it speaks of and their outcomes by turns.
        def proposed(name: view[u8], pairs: WrittenKeys&) -> darray[u8] error[CanonicalError] can[Memory.Allocate, Abort.Panic]:
            raise CanonicalError.Malformed if pairs.ends.count % 2 != 0
            text: mutable darray[u8] = "{\"kind\":\"proposed\",\"name\":"[:].clone()
            _ = |text|
                text.extend(name)
                text.extend(",\"rule\":["[:])
                for pair in 0..<pairs.ends.count.i64() / 2 |text|:
                    text.extend(",["[:] if pair > 0 else "["[:])
                    text.extend(bytes_of(pairs, 2 * pair))
                    text.push(44)
                    text.extend(bytes_of(pairs, 2 * pair + 1))
                    text.push(93)
                text.extend("]}"[:])
            try readable(text)

        def read(entry: view[u8]) -> HypothesisEntry error[CanonicalError] can[Memory.Allocate, Abort.Panic]:
            document: JsonDocument = try CanonicalJson::read(entry)
            if is_kind(&document, "shown"):
                pair: darray[usize] = [try under(&document, "test"), try under(&document, "outcome")]
                return HypothesisEntry{document: document, name: -1, pairs: pair}
            raise CanonicalError.Malformed if not is_kind(&document, "proposed")
            name: usize = try under(&document, "name")
            raise CanonicalError.Malformed if document.nodes[name].shape != JsonShape.Text
            pairs: darray[usize] = try pairs_of(&document, try under(&document, "rule"))
            HypothesisEntry{document: document, name: name.i64(), pairs: pairs}
