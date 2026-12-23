"""
A learner of answers by their parts (THEORY §82).

It holds cases at places, fits a rule at each place and one of whole answers, and answers by the parts where together they
ask no more questions than the whole (§82.1). A part made by another learner is taken if it is right on every case held at
its place (NCA.taken_part_right_on_held) and has more behind it than the part used there. A case that contradicts a taken
part later stands over it (NCA.amended_right_on_held): its answer on that case, the part's elsewhere.
"""
include "./kept.elisa.inc"
include "../planner/rows.elisa.inc"

# Cases at places, in the order in which they came.
struct PlacedCases:
    places: mutable darray[i64]
    cases: mutable darray[i64]

# How many cases the rule at each place was made from, -1 where there is none, and how many questions it asks.
struct PlacedRules:
    cases: mutable darray[i64]
    asked: mutable darray[i64]

# The cases that stand over taken parts, and for a place and what was met there the case that stands over it.
struct Amendments:
    rows: mutable PlacedCases
    met: mutable darray[i64]
    entries: mutable NumberMap

struct PartLearner:
    memory: owned region
    # What the caller calls the learner, and how many whole answers it was given.
    name: mutable i64
    answers: mutable i64
    # How many cases are numbered so that equal ones have the same number (`unify`).
    compared: mutable i64
    given: mutable PlacedCases @memory
    sent: mutable PlacedCases @memory
    # The places in the order in which rules are fitted, and those to which cases were sent, in the order of the first.
    order: mutable darray[i64] @memory
    sent_order: mutable darray[i64] @memory
    # The cases held at each place: those given, then those sent.
    held: mutable NumberRows @memory
    own: mutable PlacedRules @memory
    taken: mutable PlacedRules @memory
    taken_order: mutable darray[i64] @memory
    amended: mutable Amendments @memory
    # For each peer how many of the parts it offered were right on all that was held, and how many were not.
    records: mutable darray[i64] @memory
    # Whether the parts ask no more than the whole, and whether a kept rule is one of them.
    plainer: mutable bool
    recalled: mutable bool
    # The cases that a part last looked at was wrong on.
    wrong: mutable darray[i64] @memory

# A part that a peer offers: the learner and the number it is kept under, how many cases are behind it, how many questions
# it asks, and the peer, or -1 where its record is not kept and it is believed wholly.
struct OfferedPart:
    learner: i64
    rule: i64
    cases: i64
    asked: i64
    peer: i64

module PartRules:
    public:
        const Whole: i64 = 0
        const Offered: i64 = 1

        def own(place: i64) -> i64:
            2 + 2 * place

        def taken(place: i64) -> i64:
            3 + 2 * place

module PartLearning:
    private:
        # More than the number of any place or of anything met.
        const Most: i64 = 2147483648

        def add_case(rows: mutable PlacedCases&, place: i64, case: i64) -> void can[Memory.Allocate, Abort.Panic]:
            rows.places.push(place)
            rows.cases.push(case)

        # Lays the cases held at each place side by side.
        def group(learner: mutable PartLearner&) -> void can[Memory.Allocate, Abort.Panic]:
            Rows::clear(&learner.held)
            for _ in learner.order |learner|:
                learner.held.ends.push(0)
            for place in learner.given.places |learner|:
                learner.held.ends[place] <- learner.held.ends[place] + 1
            for place in learner.sent.places |learner|:
                learner.held.ends[place] <- learner.held.ends[place] + 1
            Rows::open(&learner.held, 0)
            for at, place in learner.given.places.enumerate() |learner|:
                Rows::put(&learner.held, place, learner.given.cases[at])
            for at, place in learner.sent.places.enumerate() |learner|:
                Rows::put(&learner.held, place, learner.sent.cases[at])

        # Finds the rule of a place: a kept one that is right there, or one that is fitted.
        def refit_place(learner: mutable PartLearner&, kept: KeptRules&, place: i64) -> void error[PartsError] can[PartsCaller, Memory.Allocate, Abort.Panic]:
            _ = |learner|
                recalled: bool = try KeptParts::tried(kept, learner.name, PartRules::own(place), place, held(learner, place))
                if not recalled:
                    _ = try PartsAnswers::asked(PartsQuestion.Fit, learner.name, PartRules::own(place), place, held(learner, place), 0)
                learner.recalled <- learner.recalled or recalled
            learner.own.asked[place] <- try PartsAnswers::about(PartsQuestion.Asked, learner.name, PartRules::own(place), place, place, 0)
            learner.own.cases[place] <- held(learner, place).len.i64()

        def refit(learner: mutable PartLearner&, kept: KeptRules&) -> void error[PartsError] can[PartsCaller, Memory.Allocate, Abort.Panic]:
            learner.recalled <- false
            learner.plainer <- false
            for place in 0..<learner.own.cases.count |learner|:
                learner.own.cases[place] <- -1
            if learner.answers > 0:
                _ = try PartsAnswers::asked(PartsQuestion.Fit, learner.name, PartRules::Whole, -1, learner.order[0:0], 0)
            for at in 0..<learner.order.count |learner|:
                place: i64 = learner.order[at]
                if is_held(learner, place):
                    try refit_place(learner, kept, place)
            learner.plainer <-
                return if learner.answers == 0 or all count in learner.own.cases where count < 0
                every: i64 =
                    for place, count in learner.own.cases.enumerate() |every: i64 = 0| -> every:
                        every <- every + learner.own.asked[place] if count >= 0 else every
                every <= try PartsAnswers::about(PartsQuestion.Asked, learner.name, PartRules::Whole, -1, 0, 0)

        # Whether cases of a place were given or sent, even none.
        def is_held(learner: PartLearner&, place: i64) -> bool can[Abort.Panic]:
            Rows::size(&learner.held, place) > 0 or any one in learner.sent_order where one == place

        # Whether the part taken at a place is right on a case held there.
        def taken_right(learner: PartLearner&, place: i64, case: i64) -> bool error[PartsError] can[PartsCaller, Abort.Panic]:
            if learner.amended.met.count > 0:
                over: i64 = standing(learner, place, (try PartsAnswers::about(PartsQuestion.Met, learner.name, 0, 0, case, 0)))
                return (try PartsAnswers::about(PartsQuestion.Agree, learner.name, PartRules::taken(place), over, case, 0)) != 0 if over >= 0
            (try PartsAnswers::about(PartsQuestion.Right, learner.name, PartRules::taken(place), learner.name, case, 0)) != 0

        # Puts over each taken part the held cases it is wrong on: its maker's cases are not held here, so it cannot be
        # fitted again.
        def amend(learner: mutable PartLearner&) -> void error[PartsError] can[PartsCaller, Memory.Allocate, Abort.Panic]:
            for taken in 0..<learner.taken_order.count |learner|:
                place: i64 = learner.taken_order[taken]
                learner.wrong.resize(0)
                for at in 0..<held(learner, place).len |learner|:
                    case: i64 = held(learner, place)[at]
                    learner.wrong.push(case) if not try taken_right(learner, place, case)
                for at in 0..<learner.wrong.count |learner|:
                    _ = |learner|
                        met: i64 = try PartsAnswers::about(PartsQuestion.Met, learner.name, 0, 0, learner.wrong[at], 0)
                        raise PartsError.Malformed if met >= Most
                        put_over(&learner.amended, place, met, learner.wrong[at])
                learner.taken.cases[place] <- learner.taken.cases[place] + learner.wrong.count.i64()
                learner.taken.asked[place] <- learner.taken.asked[place] + learner.wrong.count.i64()

        def put_over(amended: mutable Amendments&, place: i64, met: i64, case: i64) -> void can[Memory.Allocate, Abort.Panic]:
            requires place >= 0 and met >= 0
            add_case(&amended.rows, place, case)
            amended.met.push(met)
            NumberMaps::put(&amended.entries, place * Most + met, case)

        # Forgets the cases that stand over the part at a place.
        def restore(amended: mutable Amendments&, place: i64) -> void can[Memory.Allocate, Abort.Panic]:
            return if not any one in amended.rows.places where one == place
            NumberMaps::clear(&amended.entries)
            count: usize =
                for one in 0..<amended.met.count |amended, count: usize = 0| -> count:
                    continue if amended.rows.places[one] == place
                    amended.rows.places[count] <- amended.rows.places[one]
                    amended.rows.cases[count] <- amended.rows.cases[one]
                    amended.met[count] <- amended.met[one]
                    NumberMaps::put(&amended.entries, amended.rows.places[count] * Most + amended.met[count], amended.rows.cases[count])
                    count <- count + 1
            amended.rows.places.resize(count)
            amended.rows.cases.resize(count)
            amended.met.resize(count)

        # Whether a part has more behind it than the one used at its place: it was made from more cases, or from as many and
        # asks fewer questions.
        def is_better(learner: PartLearner&, place: i64, part: OfferedPart) -> bool can[Abort.Panic]:
            used: PlacedRules& = &learner.taken if learner.taken.cases[place] >= 0 else &learner.own
            return true if used.cases[place] < 0
            behind: f64 = part.cases.f64() * believed(learner, part.peer)
            behind > used.cases[place].f64() or (behind == used.cases[place].f64() and part.asked < used.asked[place])

        # What answers a place where this was met, as a row of `used`.
        def answering(learner: PartLearner&, place: i64, met: i64) -> i64[3] can[Abort.Panic]:
            return [place, PartRules::own(place), -1] if learner.taken.cases[place] < 0
            over: i64 = standing(learner, place, met)
            [place, -1 if over >= 0 else PartRules::taken(place), over]

    public:
        def opened(name: i64) -> PartLearner can[Memory.Allocate]:
            region memory(4096)
            PartLearner{memory: move memory, name: name, answers: 0, compared: 0, given: PlacedCases{places: [], cases: []}, sent: PlacedCases{places: [], cases: []}, order: [], sent_order: [], held: Rows::empty(), own: PlacedRules{cases: [], asked: []}, taken: PlacedRules{cases: [], asked: []}, taken_order: [], amended: Amendments{rows: PlacedCases{places: [], cases: []}, met: [], entries: NumberMaps::empty()}, records: [], plainer: false, recalled: false, wrong: []}

        # Names a place, which gets the next number, and puts it before the `at`-th in the order of fitting.
        def add_place(learner: mutable PartLearner&, at: usize) -> i64 error[PartsError] can[Memory.Allocate, Abort.Panic]:
            place: i64 = learner.order.count.i64()
            raise PartsError.Malformed if at > learner.order.count or place >= Most
            learner.order.push(place)
            for back in 0..<learner.order.count - 1 - at |learner|:
                learner.order[learner.order.count - 1 - back] <- learner.order[learner.order.count - 2 - back]
            learner.order[at] <- place
            Rows::add(&learner.held, learner.order[0:0])
            learner.own.cases.push(-1)
            learner.own.asked.push(0)
            learner.taken.cases.push(-1)
            learner.taken.asked.push(0)
            place

        # The cases held at a place.
        def held[@storage](learner: PartLearner& @storage, place: i64) -> view[i64] @storage can[Abort.Panic]:
            requires place >= 0
            Rows::row(&learner.held, place)

        # The case that stands over the part taken at a place where this was met, or -1.
        def standing(learner: PartLearner&, place: i64, met: i64) -> i64 can[Abort.Panic]:
            return -1 if met < 0 or met >= Most
            NumberMaps::found(&learner.amended.entries, place * Most + met, -1)

        # Holds more whole answers, and the cases that they are at their places. `fit` is to follow.
        def hold(learner: mutable PartLearner&, answers: i64, places: view[i64], cases: view[i64]) -> void error[PartsError] can[Memory.Allocate, Abort.Panic]:
            raise PartsError.Malformed if answers < 0 or places.len != cases.len or any place in places where place < 0 or place >= learner.order.count.i64()
            learner.answers <- learner.answers + answers
            learner.given.places.extend(places)
            learner.given.cases.extend(cases)
            group(learner)

        # Finds again what follows from the tables of a learner that was saved: the cases at each place, and the case that
        # stands over a taken part where this was met.
        def regroup(learner: mutable PartLearner&) -> void error[PartsError] can[Memory.Allocate, Abort.Panic]:
            raise PartsError.Malformed if learner.amended.met.count != learner.amended.rows.places.count or any met in learner.amended.met where met < 0 or met >= Most
            raise PartsError.Malformed if any place in learner.amended.rows.places where learner.taken.cases[place] < 0
            for at, met in learner.amended.met.enumerate() |learner|:
                NumberMaps::put(&learner.amended.entries, learner.amended.rows.places[at] * Most + met, learner.amended.rows.cases[at])
            group(learner)

        # Gives equal cases one number: `firsts` has for each case from `compared` on the first that is equal to it.
        def unify(learner: mutable PartLearner&, firsts: view[i64]) -> void error[PartsError] can[Memory.Allocate, Abort.Panic]:
            raise PartsError.Malformed if any case in learner.given.cases where case - learner.compared >= firsts.len.i64()
            if any place in 0..<firsts.len where firsts[place] != learner.compared + place.i64():
                for at, case in learner.given.cases.enumerate() |learner|:
                    learner.given.cases[at] <- firsts[case - learner.compared] if case >= learner.compared else case
                group(learner)
            learner.compared <- learner.compared + firsts.len.i64()

        # Fits a rule at each place and one of whole answers, and amends the parts taken that are wrong on what is held now.
        def fit(learner: mutable PartLearner&, kept: KeptRules&) -> void error[PartsError] can[PartsCaller, Memory.Allocate, Abort.Panic]:
            try refit(learner, kept)
            try amend(learner)

        # Holds cases that a peer sent back for a place, but those it holds there, and fits again.
        def challenge(learner: mutable PartLearner&, kept: KeptRules&, place: i64, cases: view[i64]) -> void error[PartsError] can[PartsCaller, Memory.Allocate, Abort.Panic]:
            raise PartsError.Malformed if place < 0 or place >= learner.order.count.i64()
            learner.sent_order.push(place) if not any one in learner.sent_order where one == place
            for case in cases |learner|:
                add_case(&learner.sent, place, case) if not any one in held(learner, place) where one == case
            group(learner)
            try fit(learner, kept)

        # Finds the cases held at a place that a part is wrong on, `most` of them at most.
        def find_wrong(learner: mutable PartLearner&, place: i64, part: OfferedPart, most: usize) -> void error[PartsError] can[PartsCaller, Memory.Allocate, Abort.Panic]:
            learner.wrong.resize(0)
            for at in 0..<held(learner, place).len |learner|:
                return if learner.wrong.count >= most
                case: i64 = held(learner, place)[at]
                learner.wrong.push(case) if (try PartsAnswers::about(PartsQuestion.Right, part.learner, part.rule, learner.name, case, 0)) == 0

        # Uses a peer's part at a place from now on.
        def take(learner: mutable PartLearner&, place: i64, part: OfferedPart) -> void error[PartsError] can[PartsCaller, Memory.Allocate, Abort.Panic]:
            _ = try PartsAnswers::about(PartsQuestion.Take, learner.name, PartRules::taken(place), part.learner, part.rule, 0)
            restore(&learner.amended, place)
            learner.taken_order.push(place) if learner.taken.cases[place] < 0
            learner.taken.cases[place] <- part.cases
            learner.taken.asked[place] <- part.asked

        # Takes a peer's part if it is right on all that is held at its place and has more behind it than the one used
        # there. `wrong` then has cases it was wrong on, `most` at most. Says whether it was taken.
        def offer(learner: mutable PartLearner&, place: i64, part: OfferedPart, most: usize) -> bool error[PartsError] can[PartsCaller, Memory.Allocate, Abort.Panic]:
            raise PartsError.Malformed if place < 0 or place >= learner.order.count.i64() or part.cases < 0 or part.peer >= Most
            try find_wrong(learner, place, part, most)
            _ = |learner|
                if part.peer >= 0:
                    while learner.records.count.i64() < 2 * part.peer + 2 |learner|:
                        learner.records.push(0)
                    entry: i64 = 2 * part.peer + (1 if learner.wrong.count > 0 else 0)
                    learner.records[entry] <- learner.records[entry] + 1
            return false if learner.wrong.count > 0 or not is_better(learner, place, part)
            try take(learner, place, part)
            true

        def forget_taken(learner: mutable PartLearner&) -> void can[Memory.Allocate, Abort.Panic]:
            for at in 0..<learner.taken_order.count |learner|:
                restore(&learner.amended, learner.taken_order[at])
                learner.taken.cases[learner.taken_order[at]] <- -1
            learner.taken_order.resize(0)

        # How far a peer's parts are believed: the share of those it offered that were right on all that was held, one right
        # and one wrong counted before any is seen.
        def believed(learner: PartLearner&, peer: i64) -> f64 can[Abort.Panic]:
            return 1.0 if peer < 0
            return 0.5 if 2 * peer >= learner.records.count.i64()
            (learner.records[2 * peer] + 1).f64() / (learner.records[2 * peer] + learner.records[2 * peer + 1] + 2).f64()

        # Whether answers are made of their parts: these are the plainer account, or hold more than the learner's own cases.
        def by_parts(learner: PartLearner&) -> bool:
            learner.plainer or learner.recalled or learner.taken_order.count > 0 or learner.sent_order.count > 0

        # What answers each place where this was met, three numbers a place: the place, and then the rule to ask and -1, or
        # -1 and the case whose answer stands there.
        def used(learner: PartLearner&, met: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for at in 0..<learner.order.count + learner.taken_order.count |rows: darray[i64] = []| -> rows:
                place: i64 = learner.order[at] if at < learner.order.count else learner.taken_order[at - learner.order.count]
                continue if (at < learner.order.count) != (learner.own.cases[place] >= 0)
                rows.extend(answering(learner, place, met)[:])
