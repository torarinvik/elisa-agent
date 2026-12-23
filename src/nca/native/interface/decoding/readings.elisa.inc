"""
Reading the classes of positions as a term (THEORY §21-23, §27). `class_arities` gives each class's arity. A position's
scores say how much each class weighs, and need not sum to one.

`reader_read` decides which arities are likeliest together among all that form a term, and then reads the best class of
its arity at each position into `classes`: the highest in `ranks`, or without ranks in `scores`. Where no term has any weight, it reads each position's best class alone and answers 129.
A reader remembers its last scores, so that the next reading of the same length costs the more the more positions changed. `slack`
above 0 lets it follow a band that may leave out that share of the weight. With an `automaton` over the distinct
arities from the least to the largest, it reads among the sequences that one accepts instead.

`correction_account` says how likely it is that decoded `arities` are wrong. `log_rows` holds for each position
the log weight of every arity in `order`, as calibrated by the caller. `risk` receives the chance, and `shares` each position's
part of it, in proportion to how unsure its arity is, rounded so that they sum to no less. It answers 129 where no sequence has any
weight. A correction also remembers its last rows. `risks_add` adds two risks at each place, rounded up.
"""
module ReadingInterface:
    private:
        const Success: i32 = DecodingStatus::Success
        const Shape: i32 = DecodingStatus::Shape

        def reader_at(handle: uintptr) -> mutable KeptReader& can[Unsafe.PointerCast]:
            requires handle != 0
            handle.cast[mutable KeptReader&] can Unsafe.PointerCast

        def correction_at(handle: uintptr) -> mutable KeptCorrection& can[Unsafe.PointerCast]:
            requires handle != 0
            handle.cast[mutable KeptCorrection&] can Unsafe.PointerCast

        def settled_reader(value: KeptReader, handle: mutable view[uintptr]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            handle[0] <-
                address = calloc(1, size_of(KeptReader))
                assert address != 0
                _ =
                    place: mutable KeptReader& = reader_at(address)
                    place[0] <- move value
                address
            Success

        def settled_correction(value: KeptCorrection, handle: mutable view[uintptr]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            handle[0] <-
                address = calloc(1, size_of(KeptCorrection))
                assert address != 0
                _ =
                    place: mutable KeptCorrection& = correction_at(address)
                    place[0] <- move value
                address
            Success

        def dropped_reader(value: KeptReader) -> void can[Memory.Release]:
            destroy value

        def dropped_correction(value: KeptCorrection) -> void can[Memory.Release]:
            destroy value

        def chosen(automaton: uintptr) -> Automaton? can[Unsafe.PointerCast]:
            return null if automaton == 0
            AutomatonInterface::at(automaton)

        def accounted(risk: f64?, number: mutable view[f64]) -> i32 can[Abort.Panic]:
            value: f64 = get risk else return DecodingStatus::Empty
            DecodingStatus::told(value, number)

    public:
        def open(class_arities: view[i64], slack: f64, automaton: uintptr, reader: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if reader.len != 1
            catch KeptReaders::opened(class_arities, slack, chosen(automaton)):
                kept: settled_reader(move kept, reader)
                error reason: DecodingStatus::refused(reason)

        def read(reader: uintptr, scores: view[f64], ranks: view[f64], classes: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if reader == 0
            catch (KeptReaders::read(reader_at(reader), scores, ranks, classes)):
                decoded: Success if decoded else DecodingStatus::Empty
                error reason: DecodingStatus::refused(reason)

        def close(reader: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            return if reader == 0
            region place_scope:
                place: mutable KeptReader& = reader_at(reader)
                dropped_reader(move place[0])
            free(reader.cast[heap void&] can Unsafe.PointerCast)

        def open_correction(order: view[i64], slack: f64, automaton: uintptr, correction: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if correction.len != 1
            catch KeptReaders::correction(order, slack, chosen(automaton)):
                kept: settled_correction(move kept, correction)
                error reason: DecodingStatus::refused(reason)

        def account(correction: uintptr, log_rows: view[f64], arities: view[i64], shares: mutable view[f64], risk: mutable view[f64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if correction == 0 or risk.len != 1
            catch (KeptReaders::account(correction_at(correction), log_rows, arities, shares)):
                value: accounted(value, risk)
                error reason: DecodingStatus::refused(reason)

        def close_correction(correction: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            return if correction == 0
            region place_scope:
                place: mutable KeptCorrection& = correction_at(correction)
                dropped_correction(move place[0])
            free(correction.cast[heap void&] can Unsafe.PointerCast)

        def add(left: view[f64], right: view[f64], sums: mutable view[f64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if left.len != right.len or sums.len != left.len
            combined: darray[f64] = RoundedSums::combine_shares(left, right)
            SequenceRows::copied(combined[:], sums)
            Success

export fn elisa_agent_reader_open(class_arities: view[i64], slack: f64, automaton: uintptr, reader: mutable view[uintptr]) -> i32 = ReadingInterface::open
export fn elisa_agent_reader_read(reader: uintptr, scores: view[f64], ranks: view[f64], classes: mutable view[i64]) -> i32 = ReadingInterface::read
export fn elisa_agent_reader_close(reader: uintptr) -> void = ReadingInterface::close
export fn elisa_agent_correction_open(order: view[i64], slack: f64, automaton: uintptr, correction: mutable view[uintptr]) -> i32 = ReadingInterface::open_correction
export fn elisa_agent_correction_account(correction: uintptr, log_rows: view[f64], arities: view[i64], shares: mutable view[f64], risk: mutable view[f64]) -> i32 = ReadingInterface::account
export fn elisa_agent_correction_close(correction: uintptr) -> void = ReadingInterface::close_correction
export fn elisa_agent_risks_add(left: view[f64], right: view[f64], sums: mutable view[f64]) -> i32 = ReadingInterface::add
