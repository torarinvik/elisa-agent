"""
The C interface of an asker that keeps its own record (THEORY §76.13 to §76.23, `asking/`).

Places, askings and sources have numbers from 0 that the caller gives, and answers their places from 0. Each `open` writes one
handle, which its `close` lets go. `askings` is a record in which chances fall in `bands` equal bands. `askings_note` counts an
asking made at a place that led to a later one, with the chance of the best answer before and after, and `askings_judge` an
answer given there and the share it was paid. `askings_seen` and `askings_visited` tell how often from the band of a chance.

`rules` say what askings are charged and how often they are tried. `charge` is that of every asking, or not a number where each
has its own, and `tries` how often an asking is made in any case where it stands. `askings_rules_set` gives one asking its
charge (`share` 0), its tries (1), how often an inquiry may make it in the mean (2) or its price (3). A price moves by `step`
for each asking over that limit. The worths are due again after `every` askings. A `told` from 0 up takes an asking over a
plainer option only where so many standard errors tell them apart, and one below 0 where it is worth more. `askings_value` makes
`worths` of a record under the rules, `power` being that through which chances are read, or 1. `askings_offer` gives the place
in `open` of the asking worth most, or -1, and `worth_had` gets its worth, what answering is had at and what the rule has there.

An `unsure` is one inquiry; `tossed` says that it is to be named in any case, and `tries` that askings made too seldom are
tried. `unsure_decide` gives the place in `open` of the asking to set beside the answers, or -1. It is to be made where its
`worth` is above all of `shown`, and else the best answer given. `chances` are those of the answers, `readings` the same as
read, `shown` gets what each is had at, and `worth` what is taken. `namer` is the place of the namer in `open` or -1, and
`served` the asking that led here or -1. Once an asking was served and before the next decision, `unsure_arrive` notes where
it led. `unsure_judge` notes what the answer given was paid, and `unsure_end` that the inquiry ended while it waited, which
leads to the place `later` with the share paid. `promise` is an array of five numbers that begins as nought: how many
inquiries were counted, by how much promises stood too high in all, and three of the inquiry in hand.

A `trust` learns how far sources are believed from what the source `namer` names, whose own word is right with the chance
`believed`. Weights start at `start`, are pulled there as by `pull` names, and are fitted again after `every` names.
`unsure_hear` gives the chances of the answers from what `sources` say, `words` having a row of numbers for each; `by_namer`
says that the namer was just served. `trust_weight` is that of one source.

Status 20 says that lengths do not belong together, 45 that a number is out of range or an asking has no charge, and 46 that
the words of sources are not of the same answers or that no weights fit.
"""
include "../../asking/inquiring.elisa.inc"
include "../handles.elisa.inc"

module AskingBookInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20

        def asking(reason: AskingError) -> i32:
            Shape if reason == AskingError.Shape else 45

        def opened_book(bands: i64, book: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            catch AskingBooks::opened(bands):
                opened: Handles::settled[AskingBook](move opened, book)
                error reason: asking(reason)

        def set(rules: mutable AskingLearning&, number: i64, share: i64, value: f64) -> void error[AskingError] can[Memory.Allocate, Abort.Panic]:
            if share == 0:
                try AskingLearnings::set_charge(rules, number, value)
            elif share == 1:
                try AskingLearnings::set_tries(rules, number, (value.i64() if value >= 0.0 and value < 1.0e18 else -1))
            elif share == 2:
                try AskingLearnings::set_limit(rules, number, value)
            else:
                try AskingLearnings::set_price(rules, number, value)

        def valued(rules: mutable AskingLearning&, book: AskingBook&, power: f64, pull: f64, sweeps: i64) -> AskingWorths error[AskingError] can[Memory.Allocate, Abort.Panic]:
            middles: mutable darray[f64] = AskingValues::middles(book.bands)
            if power != 1.0:
                stated: darray[f64] = middles.clone()
                try Sureness::read_all(stated[:], power, middles[:])
            raise AskingError.Setting if sweeps < 1
            try AskingLearnings::value(rules, book, middles[:], pull, sweeps.usize())

        def offered(worths: AskingWorths&, book: AskingBook&, stand: AskingStand, open: view[i64], choice: mutable view[i64], worth_had: mutable view[f64]) -> void error[AskingError] can[Memory.Allocate, Abort.Panic]:
            taken: AskingTaken = try AskingValues::offer(worths, book, stand, open)
            choice[0] <- taken.choice
            worth_had[0] <- taken.worth
            worth_had[1] <- try AskingValues::answer(worths, book, stand)
            worth_had[2] <- try AskingValues::had(worths, book, stand)

        def promised(numbers: view[f64]) -> PromiseBook can[Abort.Panic]:
            PromiseBook{inquiries: numbers[0].i64(), over: numbers[1], promised: numbers[2], held: numbers[3], open: numbers[4] != 0.0}

        def keep_promise(book: PromiseBook&, numbers: mutable view[f64]) -> void can[Abort.Panic]:
            numbers[0] <- book.inquiries.f64()
            numbers[1] <- book.over
            numbers[2] <- book.promised
            numbers[3] <- book.held
            numbers[4] <- 1.0 if book.open else 0.0

    public:
        def open(bands: i64, book: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if book.len != 1
            opened_book(bands, book)

        def close(book: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            Handles::closed[AskingBook](book)

        def note(book: uintptr, place: i64, number: i64, later: i64, before: f64, after: f64) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if book == 0
            catch AskingBooks::note(Handles::at[AskingBook](book), place, number, later, [before][:], [after][:]):
                _: Success
                error reason: asking(reason)

        def judge(book: uintptr, place: i64, chance: f64, paid: f64) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if book == 0
            catch AskingBooks::judge(Handles::at[AskingBook](book), place, chance, paid):
                _: Success
                error reason: asking(reason)

        def seen(book: uintptr, place: i64, number: i64, chance: f64, times: mutable view[f64]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            return Shape if book == 0 or times.len != 1
            catch AskingBooks::times(Handles::at[AskingBook](book), place, number, chance):
                found:
                    times[0] <- found
                    Success
                error reason: asking(reason)

        def visited(book: uintptr, place: i64, chance: f64, times: mutable view[f64]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            return Shape if book == 0 or times.len != 1
            catch AskingBooks::visits(Handles::at[AskingBook](book), place, chance):
                found:
                    times[0] <- found
                    Success
                error reason: asking(reason)

        def rules_open(charge: f64, tries: i64, every: i64, step: f64, told: f64, rules: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if rules.len != 1
            catch AskingLearnings::opened(charge, tries, every, step, told):
                opened: Handles::settled[AskingLearning](move opened, rules)
                error reason: asking(reason)

        def rules_close(rules: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            Handles::closed[AskingLearning](rules)

        def rules_set(rules: uintptr, number: i64, share: i64, value: f64) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if rules == 0 or share < 0 or share > 3
            catch set(Handles::at[AskingLearning](rules), number, share, value):
                _: Success
                error reason: asking(reason)

        # What an asking adds to its charge now, or 0 without rules.
        def price(rules: uintptr, number: i64) -> f64 can[Abort.Panic, Unsafe.PointerCast]:
            return 0.0 if rules == 0
            AskingLearnings::price(Handles::at[AskingLearning](rules), number)

        # An inquiry begins, and prices move by what the last one made.
        def begin(rules: uintptr) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            return Shape if rules == 0
            AskingLearnings::begin(Handles::at[AskingLearning](rules))
            Success

        # 1 where the worths are to be worked out again, else 0.
        def due(rules: uintptr, book: uintptr) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            return 0 if rules == 0 or book == 0
            1 if AskingLearnings::due(Handles::at[AskingLearning](rules), Handles::at[AskingBook](book)) else 0

        def value(rules: uintptr, book: uintptr, power: f64, pull: f64, sweeps: i64, worths: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if rules == 0 or book == 0 or worths.len != 1
            catch valued(Handles::at[AskingLearning](rules), Handles::at[AskingBook](book), power, pull, sweeps):
                found: Handles::settled[AskingWorths](move found, worths)
                error reason: asking(reason)

        def worths_close(worths: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            Handles::closed[AskingWorths](worths)

        def offer(worths: uintptr, book: uintptr, place: i64, chance: f64, stated: f64, open: view[i64], choice: mutable view[i64], worth_had: mutable view[f64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if worths == 0 or book == 0 or choice.len != 1 or worth_had.len != 3
            catch offered(Handles::at[AskingWorths](worths), Handles::at[AskingBook](book), AskingStand{place: place, chance: chance, stated: stated}, open, choice, worth_had):
                _: Success
                error reason: asking(reason)

        def unsure_open(tossed: bool, tries: bool, unsure: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if unsure.len != 1
            Handles::settled[UnsureInquiry](UnsureInquiries::opened(tossed, tries), unsure)

        def unsure_close(unsure: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            Handles::closed[UnsureInquiry](unsure)

        def arrive(unsure: uintptr, rules: uintptr, book: uintptr, place: i64, number: i64, later: i64, chances: view[f64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if unsure == 0 or rules == 0 or book == 0
            catch UnsureInquiries::arrive(Handles::at[UnsureInquiry](unsure), Handles::at[AskingLearning](rules), Handles::at[AskingBook](book), FollowedAsking{place: place, asking: number, later: later}, chances):
                _: Success
                error reason: asking(reason)

        def end(unsure: uintptr, rules: uintptr, book: uintptr, place: i64, number: i64, later: i64, paid: f64) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if unsure == 0 or rules == 0 or book == 0
            catch UnsureInquiries::end(Handles::at[UnsureInquiry](unsure), Handles::at[AskingLearning](rules), Handles::at[AskingBook](book), FollowedAsking{place: place, asking: number, later: later}, paid):
                _: Success
                error reason: asking(reason)

        def unsure_judge(unsure: uintptr, book: uintptr, place: i64, paid: f64) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if unsure == 0 or book == 0
            catch UnsureInquiries::judge(Handles::at[UnsureInquiry](unsure), Handles::at[AskingBook](book), place, paid):
                _: Success
                error reason: asking(reason)

        def decide(unsure: uintptr, rules: uintptr, worths: uintptr, book: uintptr, promise: mutable view[f64], place: i64, open: view[i64], namer: i64, served: i64, chances: view[f64], readings: view[f64], shown: mutable view[f64], choice: mutable view[i64], worth: mutable view[f64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if unsure == 0 or rules == 0 or worths == 0 or book == 0 or promise.len != 5 or choice.len != 1 or worth.len != 1 or namer >= open.len.i64()
            held: mutable PromiseBook = promised(promise)
            here: UnsurePlace = UnsurePlace{place: place, chances: chances, readings: readings, open: open, namer: namer, charge: AskingLearnings::charge(Handles::at[AskingLearning](rules), served) if served >= 0 else 0.0}
            catch UnsureInquiries::decide(Handles::at[UnsureInquiry](unsure), Handles::at[AskingLearning](rules), Handles::at[AskingWorths](worths), Handles::at[AskingBook](book), &held, here, shown):
                taken:
                    keep_promise(&held, promise)
                    choice[0] <- taken.choice
                    worth[0] <- taken.worth
                    Success
                error reason: asking(reason)

export fn elisa_agent_askings_open(bands: i64, book: mutable view[uintptr]) -> i32 = AskingBookInterface::open
export fn elisa_agent_askings_close(book: uintptr) -> void = AskingBookInterface::close
export fn elisa_agent_askings_note(book: uintptr, place: i64, asking: i64, later: i64, before: f64, after: f64) -> i32 = AskingBookInterface::note
export fn elisa_agent_askings_judge(book: uintptr, place: i64, chance: f64, paid: f64) -> i32 = AskingBookInterface::judge
export fn elisa_agent_askings_seen(book: uintptr, place: i64, asking: i64, chance: f64, times: mutable view[f64]) -> i32 = AskingBookInterface::seen
export fn elisa_agent_askings_visited(book: uintptr, place: i64, chance: f64, times: mutable view[f64]) -> i32 = AskingBookInterface::visited
export fn elisa_agent_askings_rules_open(charge: f64, tries: i64, every: i64, step: f64, told: f64, rules: mutable view[uintptr]) -> i32 = AskingBookInterface::rules_open
export fn elisa_agent_askings_rules_close(rules: uintptr) -> void = AskingBookInterface::rules_close
export fn elisa_agent_askings_rules_set(rules: uintptr, asking: i64, share: i64, value: f64) -> i32 = AskingBookInterface::rules_set
export fn elisa_agent_askings_price(rules: uintptr, asking: i64) -> f64 = AskingBookInterface::price
export fn elisa_agent_askings_begin(rules: uintptr) -> i32 = AskingBookInterface::begin
export fn elisa_agent_askings_due(rules: uintptr, book: uintptr) -> i32 = AskingBookInterface::due
export fn elisa_agent_askings_value(rules: uintptr, book: uintptr, power: f64, pull: f64, sweeps: i64, worths: mutable view[uintptr]) -> i32 = AskingBookInterface::value
export fn elisa_agent_askings_worths_close(worths: uintptr) -> void = AskingBookInterface::worths_close
export fn elisa_agent_askings_offer(worths: uintptr, book: uintptr, place: i64, chance: f64, stated: f64, open: view[i64], choice: mutable view[i64], worth_had: mutable view[f64]) -> i32 = AskingBookInterface::offer
export fn elisa_agent_unsure_open(tossed: bool, tries: bool, unsure: mutable view[uintptr]) -> i32 = AskingBookInterface::unsure_open
export fn elisa_agent_unsure_close(unsure: uintptr) -> void = AskingBookInterface::unsure_close
export fn elisa_agent_unsure_arrive(unsure: uintptr, rules: uintptr, book: uintptr, place: i64, asking: i64, later: i64, chances: view[f64]) -> i32 = AskingBookInterface::arrive
export fn elisa_agent_unsure_end(unsure: uintptr, rules: uintptr, book: uintptr, place: i64, asking: i64, later: i64, paid: f64) -> i32 = AskingBookInterface::end
export fn elisa_agent_unsure_judge(unsure: uintptr, book: uintptr, place: i64, paid: f64) -> i32 = AskingBookInterface::unsure_judge
export fn elisa_agent_unsure_decide(unsure: uintptr, rules: uintptr, worths: uintptr, book: uintptr, promise: mutable view[f64], place: i64, open: view[i64], namer: i64, served: i64, chances: view[f64], readings: view[f64], shown: mutable view[f64], choice: mutable view[i64], worth: mutable view[f64]) -> i32 = AskingBookInterface::decide
