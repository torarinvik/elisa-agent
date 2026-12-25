"""
What a concept that wonders does at a step (THEORY §87.6), over hypotheses that may be kept elsewhere: it takes in what came of
the test it asked for, answers what the test in question would show, and asks for another where that is worth more.
"""
include "./testing.elisa.inc"

module WonderingSteps:
    private:
        # Takes in what a test showed. False where it showed another outcome before, which stays.
        def shown(book: mutable HypothesisBook&, test: i64, outcome: i64) -> bool error[ThinkingError] can[Memory.Allocate, Abort.Panic]:
            catch KeptHypotheses::show(book, test, outcome):
                kept: kept == outcome
                error _: raise ThinkingError.Rule

        def refuse(book: mutable HypothesisBook&, state: mutable WonderingState&, test: i64) -> void error[ThinkingError] can[Memory.Allocate, Abort.Panic]:
            catch KeptHypotheses::refuse(book, test):
                _: state.refused.push(test)
                error _: raise ThinkingError.Rule

        # A thing that shows another outcome than before is not what it was, and asking it again tells nothing.
        def take_outcome(book: mutable HypothesisBook&, state: mutable WonderingState&, test: i64, outcome: i64) -> void error[ThinkingError] can[Wonders, Memory.Allocate, Abort.Panic]:
            if KeptHypotheses::shown_outcome(book, test) < 0:
                try Wonders.keep(test, outcome)
            if not (try shown(book, test, outcome)):
                state.changed.push(test)
                try refuse(book, state, test)

        # Takes in what came of the test that was asked for last, if one was.
        def take_answer(book: mutable HypothesisBook&, state: mutable WonderingState&) -> void error[ThinkingError] can[Wonders, Memory.Allocate, Abort.Panic]:
            test: i64 = get state.asked else return
            state.asked <- null
            answer: TestAnswer = try Wonders.answer(test)
            match answer:
                TestAnswer.Unmade: return
                TestAnswer.Nothing: try refuse(book, state, test)
                TestAnswer.Showed(outcome): try take_outcome(book, state, test, outcome)

        def denied(book: HypothesisBook&, rule: ProposedRule&) -> bool error[ThinkingError] can[Abort.Panic]:
            catch KeptHypotheses::denied(book, rule.tests[:], rule.outcomes[:]):
                denied: denied
                error _: raise ThinkingError.Rule

        def take_rule(book: mutable HypothesisBook&, rule: ProposedRule&) -> void error[ThinkingError] can[Memory.Allocate, Abort.Panic]:
            catch KeptHypotheses::propose(book, rule.tests[:], rule.outcomes[:]):
                _: return
                error _: raise ThinkingError.Rule

        # Has rules proposed where none is open.
        def take_proposals(book: mutable HypothesisBook&) -> void error[ThinkingError] can[Wonders, Memory.Allocate, Abort.Panic]:
            return if KeptHypotheses::open_rules(book).count > 0
            for place, rule in (try Wonders.proposals(book.tests[:], book.outcomes[:])).enumerate() |book|:
                continue if (try denied(book, &rule)) or not (try Wonders.accept(place))
                try take_rule(book, &rule)

        # The outcomes that the open rules foretell for a test, each with the share of them that do.
        def foretold(book: HypothesisBook&, test: i64) -> darray[Supposed] can[Memory.Allocate, Abort.Panic]:
            told: darray[i64] = KeptHypotheses::foretell(book, test)
            [Supposed{hypothesis: Hypothesis.Answer(told[2 * place]), chance: share} for place, share in KeptHypotheses::shares(told[:]).enumerate()]

        def refusal(reason: TestingError) -> ThinkingError:
            match reason:
                TestingError.Stopped: ThinkingError.Stopped
                TestingError.Infinite: ThinkingError.AskingCost
                TestingError.Unsound: ThinkingError.AskingCost

        # The test worth more than an answer now, or null.
        def worth_making(book: HypothesisBook&, wanted: i64, now: f64) -> i64? error[ThinkingError] can[Wonders, TestPricing, OfferWeighing, Memory.Allocate, Abort.Panic]:
            tests: darray[i64] = try Wonders.tests()
            catch HypothesisTesting::chosen(book, wanted, tests[:], now):
                place: tests[place] if place >= 0 else null
                error reason: raise refusal(reason)

        # The answers, and beside them the asking for a test where one is worth more than the likeliest.
        def with_asking(book: HypothesisBook&, state: mutable WonderingState&, wanted: i64, answers: mutable darray[Supposed]) -> Opinion error[ThinkingError] can[Wonders, TestPricing, OfferWeighing, Memory.Allocate, Abort.Panic]:
            state.asked <-
                now: f64 = (max(most, answer.chance) for answer in answers with most: f64 = 0.0)
                try worth_making(book, wanted, now)
            if state.asked is test:
                answers <- answers.push(Supposed{hypothesis: Hypothesis.Asking(test), chance: 1.0})
            Opinion{supposed: answers}

    public:
        def begun(rule: WonderingRule) -> WonderingState error[ThinkingError] can[Memory.Allocate]:
            raise ThinkingError.Rule if not (rule.opportunities >= 0.0) or not Thinking::between(rule.risk_limit)
            raise ThinkingError.Cost if not (rule.cost >= 0.0)
            WonderingState{rule: rule, asked: null, changed: [], refused: []}

        # An answer is an outcome and an asking a test.
        def think(book: mutable HypothesisBook&, state: mutable WonderingState&) -> Opinion error[ThinkingError] can[Wonders, TestPricing, OfferWeighing, Memory.Allocate, Abort.Panic]:
            try take_answer(book, state)
            wanted: i64 = get (try Wonders.wanted()) else return Thinking::silent()
            _ =
                outcome: i64 = KeptHypotheses::shown_outcome(book, wanted)
                return Opinion{supposed: [Supposed{hypothesis: Hypothesis.Answer(outcome), chance: 1.0}]} if outcome >= 0
            try take_proposals(book)
            supposed: mutable darray[Supposed] = foretold(book, wanted)
            return Thinking::silent() if supposed.count == 0
            try with_asking(book, state, wanted, supposed)

        # The same with tests weighed by the rule of the concept.
        def think_by_rule(book: mutable HypothesisBook&, state: mutable WonderingState&) -> Opinion error[ThinkingError] can[Wonders, TestPricing, Memory.Allocate, Abort.Panic]:
            can OfferWeighing with WeighedByRule(WeighingRule{opportunities: state.rule.opportunities, risk_limit: state.rule.risk_limit}):
                return try think(book, state)
