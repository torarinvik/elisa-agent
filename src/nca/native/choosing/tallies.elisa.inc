"""
What a chooser and one who practises remember of each expert, action or thing, by its number: how it was paid, when it
was taken, and how its scores move (THEORY §83.6, §87.2, §87.3).
"""
include "estimation/exact_sum.elisa"

extern sqrt(x: f64) -> f64

struct PayRow:
    confirmed: mutable i64
    paid: mutable f64

struct PayBook:
    rows: mutable darray[PayRow]
    # What a step that put something out was paid of late, and over how many of them.
    usual: mutable f64
    judged: mutable i64

struct LookRow:
    times: mutable i64
    last: mutable i64

struct LookBook:
    rows: mutable darray[LookRow]
    step: mutable i64

# The latest 2 x WIDTH scores of each thing, in rings.
struct ScoreBook:
    width: usize
    scores: mutable darray[f64]
    counts: mutable darray[i64]

struct PracticeBook:
    turn: mutable i64
    # The turn each thing was last practised at, or nought.
    last: mutable darray[i64]

module PayBooks:
    private:
        # The judged steps over which what is usual settles.
        const Window: i64 = 100

    public:
        def empty() -> PayBook can[Memory.Allocate]:
            PayBook{rows: [], usual: 0.0, judged: 0}

        # An expert confirmed and was paid a share from nought to one.
        def noted(book: mutable PayBook&, number: i64, paid: f64) -> void can[Memory.Allocate, Abort.Panic]:
            requires number >= 0 and paid >= 0.0 and paid <= 1.0
            while book.rows.count.i64() <= number |book|:
                book.rows.push(PayRow{confirmed: 0, paid: 0.0})
            book.rows[number].confirmed <- book.rows[number].confirmed + 1
            book.rows[number].paid <- book.rows[number].paid + paid

        # How far an expert that confirms is believed: one until it has failed.
        def belief(book: PayBook&, number: i64) -> f64 can[Abort.Panic]:
            return 1.0 if number < 0 or number >= book.rows.count.i64()
            (book.rows[number].paid + 1.0) / (book.rows[number].confirmed.f64() + 1.0)

        # A step that put something out was paid.
        def judged(book: mutable PayBook&, paid: f64) -> void:
            book.judged <- book.judged + 1
            book.usual <- book.usual + (paid - book.usual) / (book.judged if book.judged < Window else Window).f64()

        # What asking an expert out of its turn was worth where its share of the payment is SHARE: the costs it SAVED, or
        # its own COST lost, and what it was paid above what is usual over the opportunities to come.
        def found_worth(book: PayBook&, share: f64, saved: f64, cost: f64, opportunities: f64) -> f64:
            share * saved - (1.0 - share) * cost + opportunities * (share - book.usual if share > book.usual else 0.0)

module LookBooks:
    public:
        def empty() -> LookBook can[Memory.Allocate]:
            LookBook{rows: [], step: 0}

        def noted(book: mutable LookBook&, number: i64) -> void can[Memory.Allocate, Abort.Panic]:
            requires number >= 0
            while book.rows.count.i64() <= number |book|:
                book.rows.push(LookRow{times: 0, last: 0})
            book.step <- book.step + 1
            book.rows[number] <- LookRow{times: book.rows[number].times + 1, last: book.step}

        # One for an action never taken, falling with the root of how often it was.
        def seldom(book: LookBook&, number: i64) -> f64 can[Abort.Panic]:
            times: i64 = book.rows[number].times if number >= 0 and number < book.rows.count.i64() else 0
            1.0 / sqrt(1.0 + times.f64())

        # One for an action never taken, else rising toward one with the takings since it last was.
        def stale(book: LookBook&, number: i64, lasting: f64) -> f64 can[Abort.Panic]:
            return 1.0 if number < 0 or number >= book.rows.count.i64() or book.rows[number].times == 0
            age: f64 = (book.step - book.rows[number].last).f64()
            age / (age + lasting)

module ScoreBooks:
    private:
        # The scores of a thing from the FIRST of those kept on, as many as a window holds.
        def window(book: ScoreBook&, number: usize, first: usize) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            start: usize = 2 * book.width * number
            [book.scores[start + (book.counts[number].usize() + first + place) % (2 * book.width)] for place in 0..<book.width]

    public:
        def empty(width: usize) -> ScoreBook can[Memory.Allocate]:
            requires width > 0
            ScoreBook{width: width, scores: [], counts: []}

        def noted(book: mutable ScoreBook&, number: i64, score: f64) -> void can[Memory.Allocate, Abort.Panic]:
            requires number >= 0
            while book.counts.count.i64() <= number |book|:
                book.counts.push(0)
                for _ in 0..<(2 * book.width) |book|:
                    book.scores.push(0.0)
            book.scores[2 * book.width * number.usize() + book.counts[number].usize() % (2 * book.width)] <- score
            book.counts[number] <- book.counts[number] + 1

        # How fast a thing is moving: the mean of its latest scores less that of as many before, without sign. -1 before
        # it has two windows of scores.
        def progress(book: ScoreBook&, number: i64) -> f64 can[Memory.Allocate, Abort.Panic]:
            return -1.0 if number < 0 or number >= book.counts.count.i64() or book.counts[number] < 2 * book.width.i64()
            apart: f64 = ExactSum::of(window(book, number.usize(), book.width)[:]) - ExactSum::of(window(book, number.usize(), 0)[:])
            (apart if apart >= 0.0 else -apart) / book.width.f64()

module PracticeBooks:
    public:
        def empty() -> PracticeBook can[Memory.Allocate]:
            PracticeBook{turn: 0, last: []}

        # Begin a turn. Gives whether it is one that returns to the thing longest unpractised, as every BACK-th is.
        def begun(book: mutable PracticeBook&, back: i64) -> bool:
            requires back > 0
            book.turn <- book.turn + 1
            book.turn % back == 0

        # The place of the thing longest unpractised, the first of equals.
        def neglected(book: PracticeBook&, numbers: view[i64]) -> usize can[Abort.Panic]:
            requires numbers.len > 0
            for place, number in numbers.enumerate() |best: usize = 0, oldest: i64 = book.turn + 1| -> best:
                last: i64 = book.last[number] if number < book.last.count.i64() else 0
                if last < oldest:
                    best <- place
                    oldest <- last

        # The place of the first thing whose speed is not known, which is below nought, or else of the one that moves
        # fastest for its cost.
        def fastest(speeds: view[f64], costs: view[f64]) -> usize can[Abort.Panic]:
            requires speeds.len > 0 and costs.len == speeds.len
            for place, speed in speeds.enumerate() |best: usize = 0| -> best:
                return place if speed < 0.0
                best <- place if speed / costs[place] > speeds[best] / costs[best] else best

        def practised(book: mutable PracticeBook&, number: i64) -> void can[Memory.Allocate, Abort.Panic]:
            requires number >= 0
            while book.last.count.i64() <= number |book|:
                book.last.push(0)
            book.last[number] <- book.turn
