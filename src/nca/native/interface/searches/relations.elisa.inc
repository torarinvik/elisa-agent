"""
The C interface of relations between slots (THEORY §60, §62.1, `relations/`).

`lines_continue` says what follows a line of `count` values. The caller has the values, numbered from 0 on in the order in
which it makes them, those of the line first, and `ways` ways of stepping, and answers

    int64_t ask(uintptr_t context, int64_t question, int64_t way, int64_t first, int64_t second, int64_t place)

    0   The step of the way from the value `first` to the value `second`, the step at `place` of its line, counted from 1:
        the number of a value, or -1 where there is none.
    1   The value that the step `second` leads to from the value `first`.
    2   Whether the values `first` and `second` are the same: 1 or 0.

Any other answer below 0 ends the call with status 202. A line of steps may be alike at a stride of up to `strides`.
`found` gets the number of a value, or -1 for an empty line.

`names_join` gives the words of statements that join two names, no more than `most`, and follows no more than `reach` ways
on. Statement s says something of the names `ones[s]` and `twos[s]`. A word's symbols are 2s, or 2s + 1 for a statement that
is passed back, and word w ends at `ends[w]` in `symbols`. `sizes` has how many symbols and words there are; the status is
87 where there is no room for them.

`cuts_open` begins to cut `slots` slots, numbered from 0, into lines of `long`, where `long` - 1 of them stand before one
more. Each `cuts_next` writes a cut, the slots of each line and then those before the last, and gives 1, or 0 when there is
none left. `cut` has room for `slots` numbers.
"""
include "../handles.elisa.inc"
include "../../relations/cutting.elisa.inc"
include "../../relations/continuing.elisa.inc"

module RelationInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Small: i32 = 87
        const Malformed: i32 = 200
        const Stopped: i32 = 202

        handler static CalledLines(entry: void&, context: uintptr) for LineCaller:
            def step(way: i64, first: i64, second: i64, place: i64) -> i64:
                entry.call_as[fn(uintptr, i64, i64, i64, i64, i64) -> i64](context, 0, way, first, second, place) can[Unsafe.PointerCast]

            def lead(way: i64, last: i64, by: i64, place: i64) -> i64:
                entry.call_as[fn(uintptr, i64, i64, i64, i64, i64) -> i64](context, 1, way, last, by, place) can[Unsafe.PointerCast]

            def alike(first: i64, second: i64) -> i64:
                entry.call_as[fn(uintptr, i64, i64, i64, i64, i64) -> i64](context, 2, -1, first, second, 0) can[Unsafe.PointerCast]

        def status(reason: RelationError) -> i32:
            match reason:
                RelationError.Malformed: Malformed
                RelationError.Stopped: Stopped

        def continued(count: i64, ways: i64, strides: i64, ask: void&, context: uintptr) -> i64 error[RelationError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            can LineCaller with CalledLines(ask, context):
                return try Continuing::continued(count, ways, strides)

        def write(numbers: view[i64], output: mutable view[i64]) -> void can[Abort.Panic]:
            for place, number in numbers.enumerate() |output|:
                output[place] <- number

        def write_words(words: NumberRows&, symbols: mutable view[i64], ends: mutable view[i64], sizes: mutable view[i64]) -> i32 can[Abort.Panic]:
            sizes[0] <- words.values.count.i64()
            sizes[1] <- words.ends.count.i64()
            return Small if words.values.count > symbols.len or words.ends.count > ends.len
            write(words.values[:], symbols)
            write(words.ends[:], ends)
            Success

    public:
        def continue_line(count: i64, ways: i64, strides: i64, ask: uintptr, context: uintptr, found: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if ask == 0 or found.len != 1
            catch continued(count, ways, strides, (ask.cast[void&] can Unsafe.PointerCast), context):
                number:
                    found[0] <- number
                    Success
                error reason: status(reason)

        def join(ones: view[i64], twos: view[i64], first: i64, last: i64, most: i64, reach: i64, symbols: mutable view[i64], ends: mutable view[i64], sizes: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if sizes.len != 2
            catch Joining::words(ones, twos, first, last, most, reach):
                words: write_words(&words, symbols, ends, sizes)
                error reason: status(reason)

        def open_cuts(slots: i64, long: i64, cutting: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if cutting.len != 1
            catch Cuts::opened(slots, long):
                opened: Handles::settled[Cutting](move opened, cutting)
                error reason: status(reason)

        def next_cut(cutting: uintptr, cut: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return 0 if cutting == 0 or cut.len.i64() < Handles::at[Cutting](cutting).slots or not Cuts::next(Handles::at[Cutting](cutting))
            for place in 0..<Handles::at[Cutting](cutting).slots |cut| -> 1:
                cut[place] <- Cuts::slot(Handles::at[Cutting](cutting), place)

        def close_cuts(cutting: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            Handles::closed[Cutting](cutting)

export fn elisa_agent_lines_continue(count: i64, ways: i64, strides: i64, ask: uintptr, context: uintptr, found: mutable view[i64]) -> i32 = RelationInterface::continue_line
export fn elisa_agent_names_join(ones: view[i64], twos: view[i64], first: i64, last: i64, most: i64, reach: i64, symbols: mutable view[i64], ends: mutable view[i64], sizes: mutable view[i64]) -> i32 = RelationInterface::join
export fn elisa_agent_cuts_open(slots: i64, long: i64, cutting: mutable view[uintptr]) -> i32 = RelationInterface::open_cuts
export fn elisa_agent_cuts_next(cutting: uintptr, cut: mutable view[i64]) -> i32 = RelationInterface::next_cut
export fn elisa_agent_cuts_close(cutting: uintptr) -> void = RelationInterface::close_cuts
