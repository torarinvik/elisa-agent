"""Whether a test is worth making before an answer is given (THEORY §87.6)."""
include "./keeping.elisa.inc"
include "../choosing/allowances.elisa.inc"
include "../public/thinking/wonders.elisa"

module Testing:
    private:
        def finite(value: f64) -> bool:
            value - value == 0.0

        # A test as an offer: what an answer now is worth, and what the test adds to later ones.
        def offered(place: usize, test: i64, now: f64, gain: f64) -> ActionOffer error[TestingError] can[TestPricing]:
            terms: TestTerms = try TestPricing.terms(place, test)
            raise TestingError.Infinite if not finite(terms.cost) or not finite(terms.harm)
            raise TestingError.Unsound if terms.cost < 0.0 or terms.harm < 0.0 or not (terms.risk >= 0.0 and terms.risk <= 1.0)
            ActionOffer{usefulness: now, knowledge: gain, cost: terms.cost, risk: terms.risk, harm: terms.harm}

    public:
        # The place of the test that is worth most, or -1 where none is worth more than an answer now, which is right with the
        # chance `now`. Tests that would add nothing are not asked about, nor are those above the limit on risk made.
        def chosen(book: HypothesisBook&, wanted: i64, tests: view[i64], now: f64, opportunities: f64, risk_limit: f64) -> i64 error[TestingError] can[TestPricing, Memory.Allocate, Abort.Panic]:
            for place, gain in Hypotheses::gains(book, wanted, tests).enumerate() |best: i64 = -1, most: f64 = now| -> best:
                continue if gain < 0.0
                offer: ActionOffer = try offered(place, tests[place], now, gain)
                worth: f64 = Allowances::worth(offer, opportunities)
                best, most <- (place.i64(), worth) if offer.risk <= risk_limit and worth > most else (best, most)
