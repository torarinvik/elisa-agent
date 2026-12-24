"""
What an asker learns from its own askings: how sure to be (THEORY §76.16), how far its record promises too much (§76.19), and
which askings it still tries and at what price (§76.14, §76.18, §76.23).
"""
include "./book.elisa.inc"
include "./sureness.elisa.inc"

# The chance of the answer that was held before each asking and after it.
struct SurenessBook:
    memory: owned region
    before: mutable darray[f64] @memory
    after: mutable darray[f64] @memory
    # The exponent that the power is taken to, and how many standard errors a drift may have.
    shrink: f64
    errors: f64

# What inquiries were promised against what they came to hold.
struct PromiseBook:
    inquiries: mutable i64
    # By how much the promises of these stood too high in all.
    over: mutable f64
    # What the inquiry in hand was promised and what it now holds, where one is open.
    promised: mutable f64
    held: mutable f64
    open: mutable bool

# What one asking is charged and how it is kept to a limit.
struct AskingUse:
    # The share charged, or not a number where the asking has none of its own.
    charge: mutable f64
    # How often it is to be tried where it stands.
    tries: mutable i64
    # How often an inquiry may make it in the mean, or below 0 where that is not limited.
    limit: mutable f64
    price: mutable f64
    # How often the inquiry in hand made it.
    made: mutable i64

struct AskingLearning:
    memory: owned region
    # By the number of the asking. One that has no place here has the charge and the tries that all share.
    uses: mutable darray[AskingUse] @memory
    shared_charge: f64
    shared_tries: i64
    # The worths are worked out again after so many askings, and they were so when so many were noted.
    every: i64
    valued: mutable i64
    # What a price moves by for each asking over the limit.
    step: f64
    # As `AskingWorths.told`.
    told: f64
    # Whether an inquiry was begun.
    open: mutable bool

module SurenessBooks:
    public:
        def opened(shrink: f64, errors: f64) -> SurenessBook error[AskingError] can[Memory.Allocate]:
            raise AskingError.Setting if not (shrink >= 0.0 and shrink <= 1.0) or not (errors >= 0.0)
            region memory(4096)
            SurenessBook{memory: move memory, before: [], after: [], shrink: shrink, errors: errors}

        def note(book: mutable SurenessBook&, before: f64, after: f64) -> void error[AskingError] can[Memory.Allocate]:
            raise AskingError.Setting if not (before >= 0.0 and before <= 1.0 and after >= 0.0 and after <= 1.0)
            book.before.push(before)
            book.after.push(after)

        def drift(book: SurenessBook&, power: f64) -> Drift error[AskingError] can[Abort.Panic]:
            try Sureness::drifted(book.before[:], book.after[:], power)

        # The power nearest one that the askings do not contradict.
        def power(book: SurenessBook&) -> f64 error[AskingError] can[Abort.Panic]:
            try Sureness::fitted_power(book.before[:], book.after[:], book.errors)

        # The power that chances are read through.
        def reading(book: SurenessBook&) -> f64 error[AskingError] can[Abort.Panic]:
            shrunk(book, try power(book))

        def shrunk(book: SurenessBook&, power: f64) -> f64:
            1.0 if book.shrink == 0.0 else power if book.shrink == 1.0 else pow(power, book.shrink)

module Promises:
    public:
        def opened() -> PromiseBook:
            PromiseBook{inquiries: 0, over: 0.0, promised: 0.0, held: 0.0, open: false}

        # An inquiry begins, and the one before it is counted as it last stood.
        def begin(book: mutable PromiseBook&, promised: f64) -> void:
            if book.open:
                book.inquiries <- book.inquiries + 1
                book.over <- book.over + book.promised - book.held
            book.promised <- promised
            book.held <- promised
            book.open <- true

        def hold(book: mutable PromiseBook&, held: f64) -> void:
            book.held <- held if book.open else book.held

        # The inquiry in hand is left out.
        def leave_out(book: mutable PromiseBook&) -> void:
            book.open <- false

        # By how much promises stood too high in the mean.
        def mean_over(book: PromiseBook&) -> f64:
            book.over / book.inquiries.f64() if book.inquiries > 0 else 0.0

# How often an inquiry stood where it stands, and made the asking in question there.
effect AskingCounts:
    def visits() -> f64 error[AskingError]
    def times() -> f64 error[AskingError]

handler static BookCounts(book: AskingBook&, place: i64, chance: f64, asking: i64) for AskingCounts:
    def visits() -> f64 error[AskingError]:
        try AskingBooks::visits(book, place, chance)

    def times() -> f64 error[AskingError]:
        try AskingBooks::times(book, place, asking, chance)

module AskingLearnings:
    private:
        # What an asking has where nothing is said of it.
        def plain(learning: AskingLearning&) -> AskingUse:
            AskingUse{charge: learning.shared_charge, tries: learning.shared_tries, limit: -1.0, price: 0.0, made: 0}

        def use_of(learning: AskingLearning&, asking: i64) -> AskingUse can[Abort.Panic]:
            learning.uses[asking] if asking >= 0 and asking < learning.uses.count.i64() else plain(learning)

        def ample(learning: mutable AskingLearning&, asking: i64) -> void can[Memory.Allocate]:
            for _ in learning.uses.count.i64()..<(asking + 1) |learning|:
                learning.uses.push(plain(learning))

        def charged(charge: f64) -> bool:
            charge == charge

        # The largest whole number whose square is no more.
        def root(value: i64) -> i64:
            near: i64 = sqrt(value.f64()).i64()
            near - 1 if near * near > value else near + 1 if (near + 1) * (near + 1) <= value else near

    public:
        # A charge that is not a number says that each asking needs its own.
        def opened(charge: f64, tries: i64, every: i64, step: f64, told: f64) -> AskingLearning error[AskingError] can[Memory.Allocate]:
            raise AskingError.Setting if charge < 0.0 or charge > 1.0 or tries < 0 or every < 1 or not (step > 0.0) or told != told
            region memory(4096)
            AskingLearning{memory: move memory, uses: [], shared_charge: charge, shared_tries: tries, every: every, valued: 0, step: step, told: told, open: false}

        def set_charge(learning: mutable AskingLearning&, asking: i64, charge: f64) -> void error[AskingError] can[Memory.Allocate, Abort.Panic]:
            raise AskingError.Setting if asking < 0 or not (charge >= 0.0 and charge <= 1.0)
            ample(learning, asking)
            learning.uses[asking].charge <- charge

        def set_tries(learning: mutable AskingLearning&, asking: i64, tries: i64) -> void error[AskingError] can[Memory.Allocate, Abort.Panic]:
            raise AskingError.Setting if asking < 0 or tries < 0
            ample(learning, asking)
            learning.uses[asking].tries <- tries

        def set_limit(learning: mutable AskingLearning&, asking: i64, limit: f64) -> void error[AskingError] can[Memory.Allocate, Abort.Panic]:
            raise AskingError.Setting if asking < 0 or not (limit >= 0.0)
            ample(learning, asking)
            learning.uses[asking].limit <- limit

        def set_price(learning: mutable AskingLearning&, asking: i64, price: f64) -> void error[AskingError] can[Memory.Allocate, Abort.Panic]:
            raise AskingError.Setting if asking < 0 or not (price >= 0.0)
            ample(learning, asking)
            learning.uses[asking].price <- price

        def price(learning: AskingLearning&, asking: i64) -> f64 can[Abort.Panic]:
            use_of(learning, asking).price

        def charge(learning: AskingLearning&, asking: i64) -> f64 can[Abort.Panic]:
            use_of(learning, asking).charge

        # An inquiry begins: the prices move by what the last one made of each limited asking.
        def begin(learning: mutable AskingLearning&) -> void can[Abort.Panic]:
            if learning.open:
                for asking in 0..<learning.uses.count |learning|:
                    _ = |learning|
                        kept: AskingUse = learning.uses[asking]
                        moved: f64 = kept.price + learning.step * (kept.made.f64() - kept.limit)
                        learning.uses[asking].price <- 0.0 if kept.limit < 0.0 or not (moved > 0.0) else moved
                    learning.uses[asking].made <- 0
            learning.open <- true

        # An asking was made and served in the inquiry in hand.
        def make(learning: mutable AskingLearning&, asking: i64) -> void can[Memory.Allocate, Abort.Panic]:
            if asking >= 0:
                ample(learning, asking)
                learning.uses[asking].made <- learning.uses[asking].made + 1

        # Whether the worths are to be worked out again.
        def due(learning: AskingLearning&, book: AskingBook&) -> bool:
            book.noted - learning.valued >= learning.every

        # What the askings of the book are worth now, chances being read through a power.
        def value(learning: mutable AskingLearning&, book: AskingBook&, middles: view[f64], pull: f64, sweeps: usize) -> AskingWorths error[AskingError] can[Memory.Allocate, Abort.Panic]:
            raise AskingError.Charge if any option in 0..<book.options.count where not charged(charge(learning, AskingBooks::asking_of(book, option.i64())))
            learning.valued <- book.noted
            charges: darray[f64] = [charge(learning, AskingBooks::asking_of(book, option.i64())) for option in 0..<book.options.count]
            prices: darray[f64] = [price(learning, AskingBooks::asking_of(book, option.i64())) for option in 0..<book.options.count]
            try AskingValues::valued(book, AskingTerms{charges: charges[:], prices: prices[:], middles: middles, pull: pull, sweeps: sweeps, told: learning.told})

        # Whether an asking is still to be tried where an inquiry stands.
        def untried(learning: AskingLearning&, book: AskingBook&, place: i64, chance: f64, asking: i64) -> bool error[AskingError] can[Abort.Panic]:
            can AskingCounts with BookCounts(book, place, chance, asking):
                return try untried_by(learning, asking)

        # The same by the counts of whoever handles `AskingCounts`.
        def untried_by(learning: AskingLearning&, asking: i64) -> bool error[AskingError] can[AskingCounts, Abort.Panic]:
            tries: i64 =
                own: i64 = use_of(learning, asking).tries
                return false if own <= 0
                visited: i64 = root((try AskingCounts.visits()).i64()) if learning.told >= 0.0 else 0
                visited if visited > own else own
            (try AskingCounts.times()) < tries.f64()
