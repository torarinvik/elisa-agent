"""
Asking while unsure (THEORY §76.13 to §76.21): what an inquiry does each time it comes to a place.

An inquiry has answers, each with a chance, and askings that are still open. `heard` makes the chances from what sources say,
where they say it, and `arrive` notes where an asking that was served led. `decide` then gives
the asking to set beside the answers, which is to be made where it is worth more than the best of them. Before it the caller has the worths of the askings worked out again where that is due, and the chances read. An
asker that does not learn never calls `arrive`, and one without a trust never calls `heard`.
"""
include "./learning.elisa.inc"
include "./believing.elisa.inc"

# What was asked last: how sure the inquiry was of the answer it held, which that was and among how many.
struct AskedLast:
    before: f64
    held: i64
    among: i64

struct UnsureInquiry:
    memory: owned region
    # The share left after the charges of the askings served, or below 0 before the first place.
    left: mutable f64
    asked: mutable AskedLast
    # Whether the coin chose this inquiry to be named.
    tossed: bool
    # Whether askings are tried that were made too seldom.
    tries: bool
    # What the sources said at each place passed: where each begins among the sources and the words, and its count of answers.
    passed: mutable darray[i64] @memory
    starts: mutable darray[i64] @memory
    answers: mutable darray[i64] @memory
    sources: mutable darray[i64] @memory
    words: mutable darray[f64] @memory

# Where the asking that was served was made, which it was, and where it led.
struct FollowedAsking:
    place: i64
    asking: i64
    later: i64

# The chance of the answer held, before an asking and after it.
struct HeldChange:
    before: f64
    after: f64

# An inquiry's place, the chance of each answer as stated and as read, and the askings open there.
struct UnsurePlace:
    place: i64
    chances: view[f64]
    readings: view[f64]
    open: view[i64]
    # The place of the namer among the open askings, or -1.
    namer: i64
    # What the asking that led here and was served is charged, or 0.
    charge: f64

struct UnsureChoice:
    # The place of the asking to set beside the answers among the open ones, or -1.
    choice: i64
    # What it is worth, or without one what the best answer is.
    worth: f64

# What an inquiry goes by where it decides: the worth of the askings, which are to be tried, and what it was promised. `decide`
# goes by a record that was valued, and `decide_by` by whoever handles this. They are asked in the order that they stand in, `untried`
# once for each open asking, `times` for each to be tried and the others at most once at a step.
effect AskerBooks:
    # Whether the asking at a place of the open ones is still to be tried where the inquiry stands, and how often it was made there.
    def untried(stand: AskingStand, open: view[i64], place: usize) -> bool error[AskingError]
    def times(stand: AskingStand, open: view[i64], place: usize) -> f64 error[AskingError]
    # The asking to set beside the answers. One to be tried goes before it, and then the offer has no effect.
    def offer(stand: AskingStand, open: view[i64], tried: bool) -> AskingTaken error[AskingError]
    # What answering here is had at.
    def answer(stand: AskingStand) -> f64 error[AskingError]
    # What is had by the rule at the first place of the inquiry, and that it is promised this.
    def had(stand: AskingStand) -> f64 error[AskingError]
    def promised(share: f64) -> void error[AskingError]
    # The inquiry no longer goes by the rule.
    def left_out() -> void error[AskingError]
    # At a later place, what the asking that was served before is charged. The caller of the decision says `recorded`.
    def charged(recorded: f64) -> f64 error[AskingError]
    # What the inquiry now holds.
    def held(share: f64) -> void error[AskingError]

# Where an inquiry that learns notes what came of its askings.
effect AskerRecords:
    def noted(served: FollowedAsking, before: f64, after: f64) -> void error[AskingError]
    def judged(place: i64, chance: f64, paid: f64) -> void error[AskingError]
    def made(asking: i64) -> void error[AskingError]

# Who says how far sources are trusted. `passed` counts the places where the sources said something, from 0 on.
effect AskerTrust:
    def named(said: SourceWords, passed: usize, answer: i64) -> void error[TrustError]
    def chances(said: SourceWords) -> darray[f64] error[TrustError]

handler static ValuedBooks(learning: AskingLearning&, worths: AskingWorths&, book: AskingBook&, promise: mutable PromiseBook&) for AskerBooks:
    def untried(stand: AskingStand, open: view[i64], place: usize) -> bool error[AskingError]:
        try AskingLearnings::untried(learning, book, stand.place, stand.chance, open[place])

    def times(stand: AskingStand, open: view[i64], place: usize) -> f64 error[AskingError]:
        try AskingBooks::times(book, stand.place, open[place], stand.chance)

    def offer(stand: AskingStand, open: view[i64], tried: bool) -> AskingTaken error[AskingError]:
        return AskingTaken{choice: -1, worth: 0.0} if tried
        try AskingValues::offer(worths, book, stand, open)

    def answer(stand: AskingStand) -> f64 error[AskingError]:
        try AskingValues::answer(worths, book, stand)

    def had(stand: AskingStand) -> f64 error[AskingError]:
        try AskingValues::had(worths, book, stand)

    def promised(share: f64) -> void error[AskingError]:
        Promises::begin(promise, share)

    def left_out() -> void error[AskingError]:
        Promises::leave_out(promise)

    def charged(recorded: f64) -> f64 error[AskingError]:
        recorded

    def held(share: f64) -> void error[AskingError]:
        Promises::hold(promise, share)

handler static BookedRecords(learning: mutable AskingLearning&, book: mutable AskingBook&) for AskerRecords:
    def noted(served: FollowedAsking, before: f64, after: f64) -> void error[AskingError]:
        try AskingBooks::note(book, served.place, served.asking, served.later, [before][:], [after][:])

    def judged(place: i64, chance: f64, paid: f64) -> void error[AskingError]:
        try AskingBooks::judge(book, place, chance, paid)

    def made(asking: i64) -> void error[AskingError]:
        AskingLearnings::make(learning, asking)

handler static BookedTrust(trust: mutable TrustBook&) for AskerTrust:
    def named(said: SourceWords, passed: usize, answer: i64) -> void error[TrustError]:
        try TrustBooks::note(trust, said, answer)

    def chances(said: SourceWords) -> darray[f64] error[TrustError]:
        try TrustBooks::chances(trust, said)

module UnsureInquiries:
    private:
        # The place of the greatest number, the first of equals.
        def greatest(values: view[f64]) -> i64 can[Abort.Panic]:
            (at.i64() if value > values[best] else best for at, value in values.enumerate() with best: i64 = 0)

        # The same where a value that is no number is greater than all.
        def named_answer(values: view[f64]) -> i64 can[Abort.Panic]:
            for at, value in values.enumerate():
                return at.i64() if value != value
            greatest(values)

        def namer_words(said: SourceWords, namer: i64) -> view[f64]? can[Abort.Panic]:
            for at, source in said.sources.enumerate():
                return said.words[at * said.answers:(at + 1) * said.answers] if source == namer
            null

        def said_at[@storage](inquiry: UnsureInquiry& @storage, at: usize) -> SourceWords @storage can[Abort.Panic]:
            SourceWords{sources: inquiry.sources[inquiry.passed[at]:inquiry.passed[at + 1]], words: inquiry.words[inquiry.starts[at]:inquiry.starts[at + 1]], answers: inquiry.answers[at].usize()}

        # Keeps what the namer named for the places passed: for all where the coin chose the inquiry, else for the last.
        def name_passed(inquiry: UnsureInquiry&, named: i64) -> void error[TrustError] can[AskerTrust, Abort.Panic]:
            for at in (0 if inquiry.tossed or inquiry.answers.count == 0 else inquiry.answers.count - 1)..<inquiry.answers.count:
                try AskerTrust.named(said_at(inquiry, at), at, named)

        def keep_said(inquiry: mutable UnsureInquiry&, said: SourceWords) -> void can[Memory.Allocate]:
            inquiry.sources.extend(said.sources)
            inquiry.words.extend(said.words)
            inquiry.passed.push(inquiry.sources.count.i64())
            inquiry.starts.push(inquiry.words.count.i64())
            inquiry.answers.push(said.answers.i64())

        # The open asking to be tried that was made least there, the first of equals, or -1.
        def tried_next(stand: AskingStand, open: view[i64]) -> i64 error[AskingError] can[AskerBooks, Abort.Panic]:
            best, _ =
                for at in 0..<open.len |best: i64 = -1, fewest: f64 = 0.0| -> (best, fewest):
                    if try AskerBooks.untried(stand, open, at):
                        times: f64 = try AskerBooks.times(stand, open, at)
                        best, fewest <- (at.i64(), times) if best < 0 or times < fewest else (best, fewest)
            best

        # The asking to be tried, or else the one worth most, and whether it is tried.
        def chosen(tries: bool, stand: AskingStand, open: view[i64]) -> (offer: AskingTaken, tried: bool) error[AskingError] can[AskerBooks, Memory.Allocate, Abort.Panic]:
            tried: i64 = try tried_next(stand, open) if tries else -1
            offer: AskingTaken = try AskerBooks.offer(stand, open, tried >= 0)
            (AskingTaken{choice: tried, worth: 1.0} if tried >= 0 else offer, tried >= 0)

        # What each answer is had at: its chance as read, or for the best what answering here is had at, which none is above.
        # The greatest of these.
        def show(readings: view[f64], best: i64, held: f64, shown: mutable view[f64]) -> f64 can[Abort.Panic]:
            shown[0:readings.len] <-
                [held if held < chance or at.i64() == best else chance for at, chance in readings.enumerate()]
            shown[greatest(shown)]

        # Holds what the best answer is had at against what the inquiry was promised, and gives it back.
        def promised_from(inquiry: mutable UnsureInquiry&, stand: AskingStand, tried: bool, charge: f64, most: f64) -> f64 error[AskingError] can[AskerBooks, Abort.Panic]:
            inquiry.left <-
                first: bool = inquiry.left < 0.0
                if first:
                    try AskerBooks.promised(try AskerBooks.had(stand))
                if inquiry.tossed or tried:
                    try AskerBooks.left_out()
                1.0 if first else inquiry.left * (1.0 - (try AskerBooks.charged(charge)))
            try AskerBooks.held(most * inquiry.left)
            most

        # An inquiry that the coin chose is named before it is answered.
        def taken(inquiry: mutable UnsureInquiry&, here: UnsurePlace, offer: AskingTaken, most: f64) -> UnsureChoice can[Abort.Panic]:
            inquiry.asked <-
                held: i64 = greatest(here.chances)
                AskedLast{before: here.chances[held], held: held, among: here.chances.len.i64()}
            return UnsureChoice{choice: here.namer, worth: 1.0} if inquiry.tossed and here.namer >= 0 and (offer.choice < 0 or offer.worth <= most)
            UnsureChoice{choice: offer.choice, worth: offer.worth if offer.choice >= 0 else most}

    public:
        def opened(tossed: bool, tries: bool) -> UnsureInquiry can[Memory.Allocate, Abort.Panic]:
            region memory(4096)
            passed: mutable darray[i64] @memory = [0]
            starts: mutable darray[i64] @memory = [0]
            UnsureInquiry{memory: move memory, left: -1.0, asked: AskedLast{before: 0.0, held: 0, among: 0}, tossed: tossed, tries: tries, passed: passed, starts: starts, answers: [], sources: [], words: []}

        # The chances of the answers from what the sources say here. `by_namer` says that the asking just served was the namer's.
        def heard(inquiry: mutable UnsureInquiry&, trust: mutable TrustBook&, said: SourceWords, by_namer: bool) -> darray[f64] error[TrustError] can[Memory.Allocate, Abort.Panic]:
            namer: i64 = trust.rule.namer
            can AskerTrust with BookedTrust(trust):
                return try heard_by(inquiry, said, namer_words(said, namer) if by_namer else null)

        # The same where `AskerTrust` says how far the sources are trusted. `named` is what the namer says that was just served.
        def heard_by(inquiry: mutable UnsureInquiry&, said: SourceWords, named: view[f64]?) -> darray[f64] error[TrustError] can[AskerTrust, Memory.Allocate, Abort.Panic]:
            if named is words:
                try name_passed(inquiry, named_answer(words))
            found: darray[f64] = try AskerTrust.chances(said)
            keep_said(inquiry, said)
            found

        # Notes where the asking that was served led, for an asker that learns.
        def arrive(inquiry: UnsureInquiry&, learning: mutable AskingLearning&, book: mutable AskingBook&, served: FollowedAsking, chances: view[f64]) -> void error[AskingError] can[Memory.Allocate, Abort.Panic]:
            can AskerRecords with BookedRecords(learning, book):
                return try arrive_by(inquiry, served, chances)

        def arrive_by(inquiry: UnsureInquiry&, served: FollowedAsking, chances: view[f64]) -> void error[AskingError] can[AskerRecords, Abort.Panic]:
            raise AskingError.Shape if chances.len == 0
            try AskerRecords.noted(served, inquiry.asked.before, chances[greatest(chances)])
            try AskerRecords.made(served.asking)

        # Keeps how the chance of the answer that was held changed.
        def follow(inquiry: UnsureInquiry&, sure: mutable SurenessBook&, chances: view[f64]) -> void error[AskingError] can[Memory.Allocate, Abort.Panic]:
            if changed(inquiry, chances) is change:
                try SurenessBooks::note(sure, change.before, change.after)

        # The chance of the answer that was held, before the asking and now, where there are as many answers as before and at least
        # two.
        def changed(inquiry: UnsureInquiry&, chances: view[f64]) -> HeldChange? can[Abort.Panic]:
            return null if inquiry.asked.among != chances.len.i64() or chances.len < 2
            HeldChange{before: inquiry.asked.before, after: chances[inquiry.asked.held]}

        # The inquiry ended while an asking was being served, with a share had. `served` leads to the place that stands for this.
        def end(inquiry: UnsureInquiry&, learning: mutable AskingLearning&, book: mutable AskingBook&, served: FollowedAsking, paid: f64) -> void error[AskingError] can[Memory.Allocate, Abort.Panic]:
            can AskerRecords with BookedRecords(learning, book):
                return try end_by(inquiry, served, paid)

        def end_by(inquiry: UnsureInquiry&, served: FollowedAsking, paid: f64) -> void error[AskingError] can[AskerRecords, Abort.Panic]:
            try AskerRecords.noted(served, inquiry.asked.before, paid)
            try AskerRecords.judged(served.later, paid, paid)
            try AskerRecords.made(served.asking)

        # The answer given where the inquiry last stood was paid a share.
        def judge(inquiry: UnsureInquiry&, book: mutable AskingBook&, place: i64, paid: f64) -> void error[AskingError] can[Memory.Allocate, Abort.Panic]:
            try AskingBooks::judge(book, place, best_chance(inquiry), paid)

        # The chance of the best answer where the inquiry last stood.
        def best_chance(inquiry: UnsureInquiry&) -> f64:
            inquiry.asked.before

        # The asking to set beside the answers here, or none. `shown` gets the chance to be given with each answer. The asking is
        # to be made where it is worth more than the greatest of them.
        def decide(inquiry: mutable UnsureInquiry&, learning: AskingLearning&, worths: AskingWorths&, book: AskingBook&, promise: mutable PromiseBook&, here: UnsurePlace, shown: mutable view[f64]) -> UnsureChoice error[AskingError] can[Memory.Allocate, Abort.Panic]:
            can AskerBooks with ValuedBooks(learning, worths, book, promise):
                return try decide_by(inquiry, here, shown)

        # The same by the worths, tries and promises of whoever handles `AskerBooks`.
        def decide_by(inquiry: mutable UnsureInquiry&, here: UnsurePlace, shown: mutable view[f64]) -> UnsureChoice error[AskingError] can[AskerBooks, Memory.Allocate, Abort.Panic]:
            raise AskingError.Shape if here.chances.len == 0 or here.readings.len != here.chances.len or shown.len != here.chances.len
            offer, most = |inquiry, shown|
                best: i64 = greatest(here.chances)
                stand: AskingStand = AskingStand{place: here.place, chance: here.chances[best], stated: here.readings[best]}
                offer, tried = try chosen(inquiry.tries, stand, here.open)
                (offer, try promised_from(inquiry, stand, tried, here.charge, show(here.readings, best, (try AskerBooks.answer(stand)), shown)))
            taken(inquiry, here, offer, most)
