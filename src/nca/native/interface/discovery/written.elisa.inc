"""
The C interface of the numbers of tests, outcomes and names by what each is written as (THEORY §87.4, `hypotheses/`).

`hypotheses_values_open` gives what keeps the numbers. `hypotheses_value_number` gives that of a value written as canonical
JSON, which is the next one where it was not met: `kind` is 0 for a test, 1 for an outcome and 2 for a name, each of which is
numbered from 0. `1`, `1.0` and `true` are three values. `hypotheses_take` takes an entry into a book: `rule` gets the number of
the hypothesis, that of its name, or -1 for what a test showed. All rules of the book must have come so. Status 200 says that
the bytes are no such value or entry, and 227 that the name has another rule or the test showed another outcome, which is kept.
"""
include "../../hypotheses/written.elisa.inc"

module WrittenInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Malformed: i32 = 200
        const Another: i32 = 227

        def status(reason: WrittenError) -> i32:
            Malformed if reason == WrittenError.Malformed else Another

        def numbered(values: mutable WrittenValues&, kind: WrittenKind, text: view[u8], number: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            catch WrittenHypotheses::number(values, kind, text):
                found:
                    number[0] <- found
                    Success
                error reason: status(reason)

        def taken(values: mutable WrittenValues&, book: mutable HypothesisBook&, entry: view[u8], rule: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            catch WrittenHypotheses::take(values, book, entry):
                found:
                    rule[0] <- found
                    Success
                error reason: status(reason)

    public:
        def open(values: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if values.len != 1
            Handles::settled[WrittenValues](WrittenHypotheses::opened(), values)

        def close(values: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            Handles::closed[WrittenValues](values)

        def number(values: uintptr, kind: i64, text: view[u8], number: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if values == 0 or number.len != 1 or kind < 0 or kind > 2
            numbered(Handles::at[WrittenValues](values), (WrittenKind.Test if kind == 0 else WrittenKind.Outcome if kind == 1 else WrittenKind.Name), text, number)

        def take(book: uintptr, values: uintptr, entry: view[u8], rule: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if book == 0 or values == 0 or rule.len != 1
            taken(Handles::at[WrittenValues](values), Handles::at[HypothesisBook](book), entry, rule)

export fn elisa_agent_hypotheses_values_open(values: mutable view[uintptr]) -> i32 = WrittenInterface::open
export fn elisa_agent_hypotheses_values_close(values: uintptr) -> void = WrittenInterface::close
export fn elisa_agent_hypotheses_value_number(values: uintptr, kind: i64, text: view[u8], number: mutable view[i64]) -> i32 = WrittenInterface::number
export fn elisa_agent_hypotheses_take(book: uintptr, values: uintptr, entry: view[u8], rule: mutable view[i64]) -> i32 = WrittenInterface::take
