"""
The C interface of learning which of the ways proposed for a case are believed (THEORY §82.9–82.15,
`credit/learning.elisa.inc`, `credit/taking.elisa.inc`).

The caller numbers its places, its ways, their parts and the slots of parts. Place 0 is anywhere and is there from the
start; `credit_places` names further ones, numbered on, each by the places that it lies in, the nearest first.
`credit_way` names the next way by what it is believed at first, or, where the rule is `parted`, by its parts, each named
before with `credit_part`. The rule gives how many cases a wider place or the first guess counts for, how many times
credit is shared anew, what a way is believed less at first for each time fewer that its case bore it out, and for how
many parts of a slot the first guess of one counts. With `trusts`, belief anywhere counts places and not cases, and of
several the likeliest is kept.

A case is a place, the number of its right value and its proposals up to its entry of `ends`: for each a way, the value
that it writes, 0 or more, and how many times the case bore it out. Numbers of values belong to one case; of values
believed alike the largest is written, and -1 is the right value of a case for which nothing should be proposed.
`credit_learn` adds cases. `credit_write` gives the first proposal that writes the value believed most, or -1.

`credit_table` copies what the learner believes by its own cases (1), by what it was given (2) or by both (3), after
`credit_sizes` told how many rows of credit and how many places that is. `credit_take` takes a peer's table in the order
of its places, which are named once each. Its `values`, `proposals` and `ends` are of the cases held, as the learner
would propose for them now. `refused` receives the places left out, and `count` how many these are.

`credit_unmet` tells which inputs to ask of the world, each time the one in which most is read that was never met. It
takes `every` readings, numbered from 0 on: those of each input, each once, up to its entry of `ends`, those that were
`met`, and in `things` what each is a reading of, or nothing. With `things`, an input whose unmet readings are all of one
thing comes before any other. `chosen` receives as many inputs as it has room for, and `count` how many were chosen.
"""
include "../../credit/taking.elisa.inc"
include "../../credit/unmet.elisa.inc"

struct ElisaAgentCreditRule repr(C):
    weight: f64
    rounds: i64
    chance: f64
    hold: f64
    parted: u32

module CreditInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Malformed: i32 = 200

        def learner_at(handle: uintptr) -> mutable CreditLearner& can[Unsafe.PointerCast]:
            requires handle != 0
            handle.cast[mutable CreditLearner&] can Unsafe.PointerCast

        def keep(learner: CreditLearner, handle: mutable view[uintptr]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            handle[0] <-
                address = calloc(1, size_of(CreditLearner))
                assert address != 0
                _ =
                    place: mutable CreditLearner& = learner_at(address)
                    place[0] <- move learner
                address
            Success

        def dropped[T](value: T) -> void can[Memory.Release]:
            destroy value

        def copied[T](values: view[T], output: mutable view[T]) -> i32 can[Abort.Panic]:
            for place, value in values.enumerate() |output| -> Success:
                output[place] <- value

        # The cases that rows of numbers describe.
        def read_cases(cases: mutable CaseTable&, places: view[i64], values: view[i64], proposals: view[i64], ends: view[i64]) -> void error[CreditError] can[Memory.Allocate, Abort.Panic]:
            raise CreditError.Malformed if places.len != values.len or places.len != ends.len or (ends[ends.len - 1] if ends.len > 0 else 0) != proposals.len.i64()
            for case, end in ends.enumerate() |cases|:
                raise CreditError.Malformed if end < (ends[case - 1] if case > 0 else 0) or end > proposals.len.i64() or end % 3 != 0
                Cases::add(cases, places[case], values[case], proposals[(ends[case - 1] if case > 0 else 0):end])

        def learned(learner: mutable CreditLearner&, places: view[i64], values: view[i64], proposals: view[i64], ends: view[i64]) -> void error[CreditError] can[Memory.Allocate, Abort.Panic]:
            cases: mutable CaseTable = Cases::empty()
            _ = |cases|
                try read_cases(&cases, places, values, proposals, ends)
            try CreditLearning::learn(learner, &cases)

        def taken(learner: mutable CreditLearner&, offered: OfferedCredit, values: view[i64], proposals: view[i64], ends: view[i64], refused: mutable view[i64]) -> i64 error[CreditError] can[Memory.Allocate, Abort.Panic]:
            cases: mutable CaseTable = Cases::empty()
            _ = |cases|
                try read_cases(&cases, learner.cases.places[:], values, proposals, ends)
            try Taking::take(learner, offered, &cases, refused)

        def written(learner: CreditLearner&, place: i64, proposals: view[i64]) -> i64 error[CreditError] can[Memory.Allocate, Abort.Panic]:
            raise CreditError.Malformed if proposals.len % 3 != 0
            cases: mutable CaseTable = Cases::empty()
            _ = |cases|
                Cases::add(&cases, place, Cases::Nothing, proposals)
                raise CreditError.Malformed if not Cases::named(&cases, &learner.names)
            CreditLearning::written(learner, place, cases.proposals.values[:])

        def write_unmet(inputs: InputReadings, every: usize, met: view[i64], chosen: mutable view[i64]) -> usize can[Memory.Allocate, Abort.Panic]:
            flags: mutable darray[bool] = [false for _ in 0..<every]
            _ = |flags|
                for reading in met |flags|:
                    flags[reading] <- true
            for input in UnmetReadings::chosen(inputs, flags[:], chosen.len.i64()) |chosen, place: usize = 0| -> place:
                chosen[place] <- input
                place <- place + 1

    public:
        def open(rule: ElisaAgentCreditRule&, trusts: view[f64], handle: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle.len != 1
            catch CreditLearning::opened(CreditRule{weight: rule.weight, rounds: rule.rounds, chance: rule.chance, parted: rule.parted != 0, hold: rule.hold}, trusts):
                learner: keep(move learner, handle)
                error _: Malformed

        def close(handle: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            return if handle == 0
            region place_scope:
                place: mutable CreditLearner& = learner_at(handle)
                dropped(move place[0])
            free(handle.cast[heap void&] can Unsafe.PointerCast)

        def places(handle: uintptr, wider: view[i64], ends: view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle == 0
            catch CreditLearning::add_places(learner_at(handle), wider, ends):
                _: Success
                error _: Malformed

        def part(handle: uintptr, slot: i64, first: f64) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle == 0
            catch CreditLearning::add_part(learner_at(handle), slot, first):
                _: Success
                error _: Malformed

        def way(handle: uintptr, first: f64, parts: view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle == 0
            catch CreditLearning::add_way(learner_at(handle), first, parts):
                _: Success
                error _: Malformed

        def learn(handle: uintptr, places: view[i64], values: view[i64], proposals: view[i64], ends: view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle == 0
            catch learned(learner_at(handle), places, values, proposals, ends):
                _: Success
                error _: Malformed

        def write(handle: uintptr, place: i64, proposals: view[i64], best: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle == 0 or best.len != 1
            catch written(learner_at(handle), place, proposals):
                proposal:
                    best[0] <- proposal
                    Success
                error _: Malformed

        def believed(handle: uintptr, place: i64, way: i64, fewer: i64, belief: mutable view[f64]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle == 0 or belief.len != 1
            return Malformed if not CreditLearning::named(learner_at(handle), place, way)
            belief[0] <- Believing::believed(&learner_at(handle).beliefs, &learner_at(handle).names, &learner_at(handle).rule, place, way, fewer)
            Success

        def sizes(handle: uintptr, which: u32, sizes: mutable view[usize]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle == 0 or sizes.len != 2 or which == 0 or which > 3
            row: usize[2] =
                table: mutable CreditTable = Credits::empty()
                _ = |table|
                    Taking::add_table(&table, learner_at(handle), which & 1 != 0, which & 2 != 0)
                [table.shares.count, table.counts.count]
            copied(row[:], sizes)

        def table(handle: uintptr, which: u32, places: mutable view[i64], ways: mutable view[i64], shares: mutable view[f64], seen: mutable view[i64], counts: mutable view[f64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle == 0 or which == 0 or which > 3
            table: mutable CreditTable = Credits::empty()
            _ = |table|
                Taking::add_table(&table, learner_at(handle), which & 1 != 0, which & 2 != 0)
            return Shape if places.len != table.shares.count or ways.len != places.len or shares.len != places.len or seen.len != table.counts.count or counts.len != seen.len
            copied(table.places[:], places)
            copied(table.ways[:], ways)
            copied(table.shares[:], shares)
            copied(table.seen_places[:], seen)
            copied(table.counts[:], counts)

        def take(handle: uintptr, seen: view[i64], counts: view[f64], places: view[i64], ways: view[i64], shares: view[f64], values: view[i64], proposals: view[i64], ends: view[i64], refused: mutable view[i64], count: mutable view[usize]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle == 0 or refused.len != seen.len or count.len != 1
            catch taken(learner_at(handle), OfferedCredit{places: seen, counts: counts, row_places: places, row_ways: ways, shares: shares}, values, proposals, ends, refused):
                left:
                    count[0] <- left.usize()
                    Success
                error _: Malformed

        def unmet(readings: view[i64], ends: view[i64], things: view[i64], every: usize, met: view[i64], chosen: mutable view[i64], count: mutable view[usize]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if count.len != 1
            inputs: InputReadings = InputReadings{readings: readings, ends: ends, things: things}
            return Malformed if not UnmetReadings::fits(inputs, every) or any reading in met where reading < 0 or reading >= every.i64()
            count[0] <- write_unmet(inputs, every, met, chosen)
            Success

export fn elisa_agent_credit_open(rule: ElisaAgentCreditRule&, trusts: view[f64], learner: mutable view[uintptr]) -> i32 = CreditInterface::open
export fn elisa_agent_credit_close(learner: uintptr) -> void = CreditInterface::close
export fn elisa_agent_credit_places(learner: uintptr, wider: view[i64], ends: view[i64]) -> i32 = CreditInterface::places
export fn elisa_agent_credit_part(learner: uintptr, slot: i64, first: f64) -> i32 = CreditInterface::part
export fn elisa_agent_credit_way(learner: uintptr, first: f64, parts: view[i64]) -> i32 = CreditInterface::way
export fn elisa_agent_credit_learn(learner: uintptr, places: view[i64], values: view[i64], proposals: view[i64], ends: view[i64]) -> i32 = CreditInterface::learn
export fn elisa_agent_credit_write(learner: uintptr, place: i64, proposals: view[i64], best: mutable view[i64]) -> i32 = CreditInterface::write
export fn elisa_agent_credit_believed(learner: uintptr, place: i64, way: i64, fewer: i64, belief: mutable view[f64]) -> i32 = CreditInterface::believed
export fn elisa_agent_credit_sizes(learner: uintptr, which: u32, sizes: mutable view[usize]) -> i32 = CreditInterface::sizes
export fn elisa_agent_credit_table(learner: uintptr, which: u32, places: mutable view[i64], ways: mutable view[i64], shares: mutable view[f64], seen: mutable view[i64], counts: mutable view[f64]) -> i32 = CreditInterface::table
export fn elisa_agent_credit_take(learner: uintptr, seen: view[i64], counts: view[f64], places: view[i64], ways: view[i64], shares: view[f64], values: view[i64], proposals: view[i64], ends: view[i64], refused: mutable view[i64], count: mutable view[usize]) -> i32 = CreditInterface::take
export fn elisa_agent_credit_unmet(readings: view[i64], ends: view[i64], things: view[i64], every: usize, met: view[i64], chosen: mutable view[i64], count: mutable view[usize]) -> i32 = CreditInterface::unmet
