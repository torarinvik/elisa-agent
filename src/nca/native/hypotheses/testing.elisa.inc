"""Whether a test is worth making before an answer is given (THEORY §87.6)."""
include "./keeping.elisa.inc"
include "../public/choosing/action_offers.elisa"
include "../public/thinking/wonders.elisa"

module HypothesisTesting:
    private:
        def finite(value: f64) -> bool:
            value - value == 0.0

        # A test as an offer: what an answer now is worth, and what the test adds to later ones.
        def offered(place: usize, test: i64, now: f64, gain: f64) -> ActionOffer error[TestingError] can[TestPricing]:
            terms: TestTerms = try TestPricing.terms(place, test)
            raise TestingError.Infinite if not finite(terms.cost) or not finite(terms.harm)
            raise TestingError.Unsound if terms.cost < 0.0 or terms.harm < 0.0 or not (terms.risk >= 0.0 and terms.risk <= 1.0)
            ActionOffer{usefulness: now, knowledge: gain, cost: terms.cost, risk: terms.risk, harm: terms.harm}

        def worth_of(place: usize, offer: ActionOffer) -> f64? error[TestingError] can[OfferWeighing]:
            catch OfferWeighing.worth(place.i64(), offer):
                worth: worth
                error _: raise TestingError.Stopped

    public:
        # The place of the test that is worth most, or -1 where none is worth more than an answer now, which is right with the
        # chance `now`. Tests that would add nothing are not asked about.
        def chosen(book: HypothesisBook&, wanted: i64, tests: view[i64], now: f64) -> i64 error[TestingError] can[TestPricing, OfferWeighing, Memory.Allocate, Abort.Panic]:
            for place, gain in KeptHypotheses::gains(book, wanted, tests).enumerate() |best: i64 = -1, most: f64 = now| -> best:
                continue if gain < 0.0
                worth: f64 = get (try worth_of(place, (try offered(place, tests[place], now, gain)))) else continue
                best, most <- (place.i64(), worth) if worth > most else (best, most)

        # The same with worths by a rule.
        def chosen_by(book: HypothesisBook&, wanted: i64, tests: view[i64], now: f64, rule: WeighingRule) -> i64 error[TestingError] can[TestPricing, Memory.Allocate, Abort.Panic]:
            can OfferWeighing with WeighedByRule(rule):
                return try chosen(book, wanted, tests, now)
