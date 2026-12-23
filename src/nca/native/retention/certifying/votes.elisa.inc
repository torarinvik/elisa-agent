"""
Asking for routes until a vote over them passes a test on fresh cases (THEORY §31.9, §31.11).

The answer of a vote is what more than half of its routes agree on. Whether that is good enough is tested on the whole vote, so
the routes' errors may depend on one another in any way: the cases alone have to be independent draws from the distribution of
use. A search declares beforehand how many routes the vote of each stage may have, and the stages share the level of the
search. A search either grows a vote by one route after another or asks for a revised one at each stage.

A test that fails gives a counterexample, which may guide later proposals. It never counts as fresh again. A vote without a
majority is an error, whatever the case's answer.
"""
include "./acquisition.elisa.inc"
include "../../evidence/choices.elisa.inc"

effect Voting:
    # Bring the vote, which has `held` routes, to more of them or to others, `most` at the most, and say how many it has then.
    # No more than `held` while it grows, or nought where it is revised, ends the search.
    def propose(held: i64, most: i64) -> i64 error[CertificationError]
    # Draw fresh cases, which get the next numbers, and say how many came. Each test counts them from nought.
    def draw(count: i64) -> i64 error[CertificationError]
    # What each route answers to a case: a number that is alike for equal answers and below the count of routes. It stays at -1
    # where the route has none.
    def answers(case: i64, answers: mutable view[i64]) -> void error[CertificationError]
    # Whether an answer that `answers` numbered last is right for the case.
    def right(case: i64, answer: i64) -> bool error[CertificationError]
    # The first case of the test that the vote gets wrong. The test may go on.
    def failing(case: i64, answer: i64, agreeing: i64) -> void error[CertificationError]
    # The vote was rejected.
    def rejected(test: RejectedVote) -> void error[CertificationError]
    # Let go of the cases of a test.
    def forget() -> void error[CertificationError]

const enum VoteGrowth of i64:
    # One route more at a time, until the vote has as many as its stage declares.
    Growing = 0
    # Any routes, at most as many as the stage declares, each time.
    Revising = 1

# What a closed test may teach: its first `controls` cases were right, and its first `training` were drawn, tried or not.
struct RejectedVote:
    level: f64
    drawn: i64
    controls: i64
    training: i64

struct EnsembleSearch:
    terms: CertificationTerms
    # The routes that the vote of each stage may have, never fewer than before.
    counts: darray[i64]
    # The most cases of each kind that a rejection tells of.
    controls: i64
    training: i64
    decisions: mutable i64
    requests: mutable i64
    labels: mutable i64
    evaluations: mutable i64
    tests: mutable i64

enum SearchedVote:
    # The vote that was proposed last is certified at this level, by a test of so many cases.
    Certified(level: f64, cases: i64)
    Refused(reason: RefusalReason)

module EnsembleSearches:
    public:
        def fits(terms: CertificationTerms, counts: view[i64], controls: i64, training: i64) -> bool can[Abort.Panic]:
            return false if not Certification::fits(terms) or controls < 0 or training < 0
            for count in counts |before: i64 = 0| -> before > 0:
                return false if count < 1 or count < before
                before <- count

        def opened(terms: CertificationTerms, counts: view[i64], controls: i64, training: i64) -> EnsembleSearch error[CertificationError] can[Memory.Allocate, Abort.Panic]:
            raise CertificationError.Setting if not fits(terms, counts, controls, training)
            raise CertificationError.Exhausted if SampleSizes::required_cases(terms.tolerance, terms.confidence) < 0
            EnsembleSearch{terms: terms, counts: counts.clone(), controls: controls, training: training, decisions: 0, requests: 0, labels: 0, evaluations: 0, tests: 0}

        # Search once. What is counted stands also where an error ends the search: its level is spent.
        def searched(search: mutable EnsembleSearch&, growth: VoteGrowth) -> SearchedVote error[CertificationError] can[Voting, AttemptLog, Memory.Allocate, Abort.Panic]:
            level: f64 = |search|
                reserved: Reservation = try AttemptLog.reserve(search.decisions)
                return SearchedVote.Refused(RefusalReason.Spent) if search.terms.known_decisions > 0 and reserved.decision >= search.terms.known_decisions
                search.decisions <- search.decisions + 1
                try Certification::shared(try Certification::level_of(search.terms, reserved.decision), search.counts.count.i64())
            plan: TestPlan = try Certification::planned(search.terms, level)
            return SearchedVote.Refused(RefusalReason.Uncertifiable) if plan.most < 0
            for stage in 0..<search.counts.count |search, routes: i64 = 0| -> SearchedVote.Refused(RefusalReason.Unlearned):
                routes <- try proposed(search, growth, routes, search.counts[stage])
                return SearchedVote.Refused(RefusalReason.Unoffered) if routes == 0
                search.tests <- search.tests + 1
                verdict: TestVerdict = try tested(search, plan, level, routes)
                match verdict:
                    TestVerdict.Admitted: return SearchedVote.Certified(level, plan.cases)
                    TestVerdict.Short: return SearchedVote.Refused(RefusalReason.Short)
                    TestVerdict.Rejected: try Voting.forget()

    private:
        # How many routes the vote of a stage has, or nought where there is none.
        def proposed(search: mutable EnsembleSearch&, growth: VoteGrowth, held: i64, most: i64) -> i64 error[CertificationError] can[Voting]:
            if growth == VoteGrowth.Revising:
                search.requests <- search.requests + 1
                routes: i64 = try Voting.propose(held, most)
                raise CertificationError.Setting if routes < 0 or routes > most
                return routes
            while routes < most |search, routes: i64 = held| -> routes:
                search.requests <- search.requests + 1
                grown: i64 = try Voting.propose(routes, most)
                return 0 if grown <= routes
                raise CertificationError.Setting if grown > most
                routes <- grown

        def tested(search: mutable EnsembleSearch&, plan: TestPlan, level: f64, routes: i64) -> TestVerdict error[CertificationError] can[Voting, Memory.Allocate, Abort.Panic]:
            state: mutable LossTest = LossTests::begun(plan.cases, plan.most, search.terms.batch_limit)
            while LossTests::wanted(&state) > 0 |search, state, failing: i64 = -1| -> TestVerdict.Admitted:
                failing <- |search, state|
                    first: i64 = state.drawn
                    return TestVerdict.Short if not LossTests::came(&state, try drawn(search, LossTests::wanted(&state)))
                    try batch_failing(search, &state, routes, first, failing)
                if state.errors > state.most:
                    try Voting.rejected(RejectedVote{level: level, drawn: state.drawn, controls: min(search.controls, failing), training: min(search.training, state.drawn)})
                    return TestVerdict.Rejected
                LossTests::finished(&state)

        # How many of so many cases came. They count whether they are enough or not.
        def drawn(search: mutable EnsembleSearch&, count: i64) -> i64 error[CertificationError] can[Voting]:
            came: i64 = try Voting.draw(count)
            raise CertificationError.Setting if came < 0
            search.labels <- search.labels + came
            came

        # Tries the cases of a batch until one error is too many, and gives the first case of the test that failed, or -1.
        def batch_failing(search: mutable EnsembleSearch&, state: mutable LossTest&, routes: i64, first: i64, before: i64) -> i64 error[CertificationError] can[Voting, Memory.Allocate, Abort.Panic]:
            for case in first..<state.drawn |search, state, failing: i64 = before| -> failing:
                search.evaluations <- search.evaluations + 1
                right: bool = |failing|
                    vote: (answer: i64, agreeing: i64) = try voted(case, routes)
                    if vote.agreeing > 0 and (try Voting.right(case, vote.answer)):
                        true
                    else:
                        if failing < 0:
                            try Voting.failing(case, vote.answer, vote.agreeing)
                            failing <- case
                        false
                break if not LossTests::noted(state, right)

        # What more than half of the routes answer to a case, or -1, and how many do.
        def voted(case: i64, routes: i64) -> (answer: i64, agreeing: i64) error[CertificationError] can[Voting, Memory.Allocate, Abort.Panic]:
            given: darray[i64] =
                answers: mutable darray[i64] = [-1 for _ in 0..<routes]
                try Voting.answers(case, answers[:])
                [answer for answer in answers if answer >= 0]
            AnswerChoices::majority(given[:], routes)
