"""
A concept that asks while unsure, step by step (THEORY §76.13 to §76.21), over books that are kept anywhere. The program has the
inquiry and handles `Inquiring`.
"""
include "../public/thinking/inquiries.elisa"
include "./inquiring.elisa.inc"

# An asking that was taken, and the place where it was.
struct AskedAt:
    asking: i64
    place: i64

# One matter to be found out.
struct Inquiry:
    state: mutable UnsureInquiry
    asked: mutable AskedAt?
    # The place where it last stood.
    stood: mutable i64?

# How a record is valued: as `AskingTerms`.
struct AskerValuing:
    pull: f64
    sweeps: usize

# Which of its books an asker uses.
struct AskerHabits:
    # Whether askings are recorded.
    learns: bool
    # Whether they teach how sure to be.
    follows: bool
    trusts: bool
    valuing: AskerValuing

# What a record is worth, and the power that chances are read through beside it, or null for as they are stated.
struct ReadWorths:
    worths: mutable AskingWorths
    power: mutable f64?

module UnsureSteps:
    private:
        # The number that the books have for the place of an inquiry that ended while an asking was being served. The program's
        # places come after it.
        const Over: i64 = 0

        def numbered(place: i64) -> i64 error[ThinkingError]:
            raise ThinkingError.Rule if place < 0
            place + 1

        # Chances read through a power, or as they are.
        def readings_of(chances: view[f64], power: f64?) -> darray[f64] error[AskingError] can[Memory.Allocate, Abort.Panic]:
            read: mutable darray[f64] = [chance for chance in chances]
            if power is exponent:
                try Sureness::read_all(chances, exponent, read[:])
            read

        # The asking that was served, once the inquiry has taken in what it gave.
        def served(inquiry: mutable Inquiry&) -> AskedAt? error[ThinkingError] can[Inquiring]:
            if left(inquiry) is last:
                outcome: AskingOutcome = try Inquiring.take(last.asking)
                return last if outcome == AskingOutcome.Taken
            null

        # The chance of each answer: as the program says it, or from what the sources said.
        def chances_of(inquiry: mutable Inquiry&, habits: AskerHabits, trust: mutable TrustBook&, here: InquiryStanding&, last: AskedAt?) -> darray[f64] error[ThinkingError] can[Memory.Allocate, Abort.Panic]:
            return here.chances.clone() if not habits.trusts or here.said.count == 0
            sources: darray[i64] = [one.source for one in here.said]
            words: darray[f64] = for one in here.said |words: darray[f64] = []| -> words:
                raise ThinkingError.Chances if one.words.count != here.said[0].words.count
                words.extend(one.words[:])
            by_namer: bool = last is one and one.asking == trust.rule.namer
            catch UnsureInquiries::heard(&inquiry.state, trust, SourceWords{sources: sources[:], words: words[:], answers: here.said[0].words.count}, by_namer):
                chances: chances
                error _: raise ThinkingError.Chances

        # Records where an asking that was served led, and what that says of how sure to be.
        def arrive(inquiry: Inquiry&, habits: AskerHabits, uses: mutable AskingLearning&, book: mutable AskingBook&, sure: mutable SurenessBook&, last: AskedAt, place: i64, chances: view[f64]) -> void error[AskingError] can[Memory.Allocate, Abort.Panic]:
            try UnsureInquiries::arrive(&inquiry.state, uses, book, ServedAsking{place: last.place, asking: last.asking, later: place}, chances)
            if habits.follows:
                try UnsureInquiries::follow(&inquiry.state, sure, chances)

        # The place of the namer among the open askings, or -1.
        def namer_at(habits: AskerHabits, trust: TrustBook&, open: view[i64]) -> i64 can[Abort.Panic]:
            return -1 if not habits.trusts
            for at, asking in open.enumerate():
                return at.i64() if asking == trust.rule.namer
            -1

        # Keeps where the inquiry stands and which asking it holds there.
        def stand(inquiry: mutable Inquiry&, place: i64, asking: i64?) -> void:
            inquiry.stood <- place
            if asking is one:
                inquiry.asked <- AskedAt{asking: one, place: place}

        def decided(inquiry: mutable Inquiry&, uses: AskingLearning&, worths: AskingWorths&, book: AskingBook&, promise: mutable PromiseBook&, here: UnsurePlace, answers: view[i64]) -> darray[Supposed] error[AskingError] can[Memory.Allocate, Abort.Panic]:
            shown: mutable darray[f64] = [chance for chance in here.chances]
            taken: UnsureChoice = try UnsureInquiries::decide(&inquiry.state, uses, worths, book, promise, here, shown[:])
            stand(inquiry, here.place, here.open[taken.choice] if taken.choice >= 0 else null)
            answered: darray[Supposed] = [Supposed{hypothesis: Hypothesis.Answer(answers[at]), chance: chance} for at, chance in shown.enumerate()]
            answered.push(Supposed{hypothesis: Hypothesis.Asking(here.open[taken.choice]), chance: taken.worth}) if taken.choice >= 0 else answered

        # What is held at a place, once what led there is recorded.
        def held(inquiry: mutable Inquiry&, habits: AskerHabits, uses: mutable AskingLearning&, book: mutable AskingBook&, read: mutable ReadWorths&, sure: mutable SurenessBook&, promise: mutable PromiseBook&, last: AskedAt?, here: UnsurePlace, answers: view[i64]) -> darray[Supposed] error[AskingError] can[Memory.Allocate, Abort.Panic]:
            if last is one and habits.learns:
                try arrive(inquiry, habits, uses, book, sure, one, here.place, here.chances)
            if habits.learns and AskingLearnings::due(uses, book):
                try rework(uses, book, read, sure, habits)
            charge: f64 = charge_of(uses, last)
            readings: darray[f64] = try readings_of(here.chances, read.power)
            try decided(inquiry, uses, &read.worths, book, promise, UnsurePlace{place: here.place, chances: here.chances, readings: readings[:], open: here.open, namer: here.namer, charge: charge}, answers)

        def charge_of(uses: AskingLearning&, last: AskedAt?) -> f64 can[Abort.Panic]:
            if last is one:
                return AskingLearnings::charge(uses, one.asking)
            0.0

        def supposed_at(inquiry: mutable Inquiry&, last: AskedAt?, here: InquiryStanding&, habits: AskerHabits, uses: mutable AskingLearning&, book: mutable AskingBook&, read: mutable ReadWorths&, sure: mutable SurenessBook&, trust: mutable TrustBook&, promise: mutable PromiseBook&) -> darray[Supposed] error[ThinkingError] can[Memory.Allocate, Abort.Panic]:
            raise ThinkingError.Rule if any asking in here.open where asking < 0
            chances: darray[f64] = try chances_of(inquiry, habits, trust, here, last)
            raise ThinkingError.Chances if chances.count == 0 or here.answers.count != chances.count
            standing: UnsurePlace = UnsurePlace{place: try numbered(here.place), chances: chances[:], readings: chances[:], open: here.open[:], namer: namer_at(habits, trust, here.open[:]), charge: 0.0}
            catch held(inquiry, habits, uses, book, read, sure, promise, last, standing, here.answers[:]):
                supposed: supposed
                error reason: raise refusal(reason)

    public:
        def begun(tossed: bool, tries: bool) -> Inquiry can[Memory.Allocate, Abort.Panic]:
            Inquiry{state: UnsureInquiries::opened(tossed, tries), asked: null, stood: null}

        # What the askings of a record are worth now, the chances being read through a power, or as they are.
        def valued(uses: mutable AskingLearning&, book: AskingBook&, valuing: AskerValuing, power: f64?) -> AskingWorths error[AskingError] can[Memory.Allocate, Abort.Panic]:
            middles: darray[f64] =
                stated: darray[f64] = AskingValues::middles(book.bands)
                try readings_of(stated[:], power)
            try AskingLearnings::value(uses, book, middles[:], valuing.pull, valuing.sweeps)

        # Works out again how sure to be and what the askings are worth.
        def rework(uses: mutable AskingLearning&, book: AskingBook&, read: mutable ReadWorths&, sure: SurenessBook&, habits: AskerHabits) -> void error[AskingError] can[Memory.Allocate, Abort.Panic]:
            read.power <- try SurenessBooks::reading(sure) if habits.follows else null
            read.worths <- try valued(uses, book, habits.valuing, read.power)

        def refusal(reason: AskingError) -> ThinkingError:
            match reason:
                AskingError.Shape: ThinkingError.Chances
                AskingError.Setting: ThinkingError.Risk
                AskingError.Charge: ThinkingError.Cost

        # The asking that was taken last, which is so no longer.
        def left(inquiry: mutable Inquiry&) -> AskedAt?:
            asked: AskedAt? = inquiry.asked
            inquiry.asked <- null
            asked

        def think(inquiry: mutable Inquiry&, habits: AskerHabits, uses: mutable AskingLearning&, book: mutable AskingBook&, read: mutable ReadWorths&, sure: mutable SurenessBook&, trust: mutable TrustBook&, promise: mutable PromiseBook&) -> Opinion error[ThinkingError] can[Inquiring, Memory.Allocate, Abort.Panic]:
            last: AskedAt? = try served(inquiry)
            here: InquiryStanding = try Inquiring.standing()
            Opinion{supposed: try supposed_at(inquiry, last, &here, habits, uses, book, read, sure, trust, promise)}

        def judged(inquiry: Inquiry&, book: mutable AskingBook&, paid: f64) -> void error[AskingError] can[Memory.Allocate, Abort.Panic]:
            if inquiry.stood is place:
                try UnsureInquiries::judge(&inquiry.state, book, place, paid)

        def ended(inquiry: Inquiry&, uses: mutable AskingLearning&, book: mutable AskingBook&, last: AskedAt, paid: f64) -> void error[AskingError] can[Memory.Allocate, Abort.Panic]:
            try UnsureInquiries::end(&inquiry.state, uses, book, ServedAsking{place: last.place, asking: last.asking, later: Over}, paid)
