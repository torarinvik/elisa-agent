"""
The C interface of hypotheses as a store keeps them, and of making a test before an answer (THEORY §87.4, §87.6, `hypotheses/`).

An entry is canonical JSON, as are the tests, outcomes and names that the caller gives or gets: status 200 says that something
is not, or that it lies in too much else for a reader. `hypotheses_shown_entry` writes what a test showed, and
`hypotheses_proposed_entry` a hypothesis by its name and its rule: `written` has the tests that it speaks of and their outcomes
by turns, one after another, and `ends` where each ends. The entry has them in this order. `size` gets how many bytes the entry
has, and status 87 says that they do not fit. `hypotheses_entry_read` gives where in such an entry each part starts and ends, two
numbers for each: for a hypothesis its name and then the tests and outcomes of its rule by turns, for what a test showed the
test and the outcome. `parts` gets how many parts there are, an odd number for a hypothesis, and status 87 is as above.

`hypotheses_choose` gives the place of the test that is worth more to make than to answer now, when the answer is right with
the chance `now`, or -1. What a test adds to that chance counts for each of the `opportunities` to come. It asks

    int64_t terms(uintptr_t context, int64_t test, double *cost, double *risk, double *harm)

what the test at a place costs, the chance that it does harm, and the harm, all nought unless it writes them. No test is made
whose risk is above `limit`. An answer below 0 ends the call with status 202, and status 200 says that a cost or a harm is
below nought or not finite or that a risk is no chance.
"""
include "../../hypotheses/entries.elisa.inc"
include "../../hypotheses/testing.elisa.inc"

module HypothesisEntryInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Small: i32 = 87
        const Malformed: i32 = 200
        const Stopped: i32 = 202

        handler static CalledTests(entry: void&, context: uintptr) for TestPricing:
            def terms(place: usize, test: i64) -> TestTerms error[TestingError]:
                cost: mutable f64 = 0.0
                risk: mutable f64 = 0.0
                harm: mutable f64 = 0.0
                raise TestingError.Stopped if (entry.call_as[fn(uintptr, i64, mutable f64&, mutable f64&, mutable f64&) -> i64](context, place.i64(), &cost, &risk, &harm) can[Unsafe.PointerCast]) < 0
                TestTerms{cost: cost, risk: risk, harm: harm}

        def given(bytes: view[u8], entry: mutable view[u8], size: mutable view[i64]) -> i32 can[Abort.Panic]:
            size[0] <- bytes.len.i64()
            return Small if entry.len < bytes.len
            for place, byte in bytes.enumerate() |entry| -> Success:
                entry[place] <- byte

        def follow_on(ends: view[i64], count: usize) -> bool can[Abort.Panic]:
            for end in ends |last: i64 = 0| -> last == count.i64():
                return false if end <= last
                last <- end

        # The places of the parts of an entry in the order in which they are given.
        def parts_of(entry: HypothesisEntry&) -> darray[usize] can[Memory.Allocate, Abort.Panic]:
            for place in entry.pairs |parts: darray[usize] = [entry.name.usize()] if entry.name >= 0 else []| -> parts:
                parts.push(place)

        def described(entry: HypothesisEntry&, spans: mutable view[i64], parts: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            found: darray[usize] = parts_of(entry)
            parts[0] <- found.count.i64()
            return Small if spans.len < 2 * found.count
            for part, place in found.enumerate() |spans| -> Success:
                spans[2 * part] <- entry.document.nodes[place].start.i64()
                spans[2 * part + 1] <- entry.document.nodes[place].end.i64()

        def chosen(book: HypothesisBook&, wanted: i64, tests: view[i64], now: f64, opportunities: f64, limit: f64, terms: void&, context: uintptr) -> i64 error[TestingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            can TestPricing with CalledTests(terms, context):
                return try Testing::chosen_by(book, wanted, tests, now, WeighingRule{opportunities: opportunities, risk_limit: limit})

    public:
        def shown(test: view[u8], outcome: view[u8], entry: mutable view[u8], size: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if size.len != 1
            catch HypothesisEntries::shown(test, outcome):
                bytes: given(bytes[:], entry, size)
                error _: Malformed

        def proposed(name: view[u8], written: view[u8], ends: view[i64], entry: mutable view[u8], size: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if size.len != 1
            return Malformed if not follow_on(ends, written.len)
            pairs: WrittenKeys = WrittenKeys{bytes: written.clone(), ends: ends.clone()}
            catch HypothesisEntries::proposed(name, &pairs):
                bytes: given(bytes[:], entry, size)
                error _: Malformed

        def read(entry: view[u8], spans: mutable view[i64], parts: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if parts.len != 1
            catch HypothesisEntries::read(entry):
                read: described(&read, spans, parts)
                error _: Malformed

        def choose(book: uintptr, wanted: i64, tests: view[i64], now: f64, opportunities: f64, limit: f64, terms: uintptr, context: uintptr, place: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if book == 0 or terms == 0 or place.len != 1
            catch chosen(Handles::at[HypothesisBook](book), wanted, tests, now, opportunities, limit, (terms.cast[void&] can Unsafe.PointerCast), context):
                found:
                    place[0] <- found
                    Success
                error reason: Stopped if reason == TestingError.Stopped else Malformed

export fn elisa_agent_hypotheses_shown_entry(test: view[u8], outcome: view[u8], entry: mutable view[u8], size: mutable view[i64]) -> i32 = HypothesisEntryInterface::shown
export fn elisa_agent_hypotheses_proposed_entry(name: view[u8], written: view[u8], ends: view[i64], entry: mutable view[u8], size: mutable view[i64]) -> i32 = HypothesisEntryInterface::proposed
export fn elisa_agent_hypotheses_entry_read(entry: view[u8], spans: mutable view[i64], parts: mutable view[i64]) -> i32 = HypothesisEntryInterface::read
export fn elisa_agent_hypotheses_choose(book: uintptr, wanted: i64, tests: view[i64], now: f64, opportunities: f64, limit: f64, terms: uintptr, context: uintptr, place: mutable view[i64]) -> i32 = HypothesisEntryInterface::choose
