"""Whether a test is worth making before an answer is given (THEORY §87.6)."""
include "./keeping.elisa.inc"
include "../choosing/allowances.elisa.inc"

error TestingError:
    # The caller has ended the choice.
    Stopped
    # A price or a harm is not finite.
    Infinite
    # A price or a harm is below nought, or the risk is no chance.
    Unsound

effect TestCaller:
    # What it costs to make the test at a place, the chance that it does harm, and the harm. Below 0 ends the choice.
    def terms(test: i64, cost: mutable f64&, risk: mutable f64&, harm: mutable f64&) -> i64

module Testing:
    private:
        def finite(value: f64) -> bool:
            value - value == 0.0

        # A test as an offer: what an answer now is worth, and what the test adds to later ones.
        def offered(test: i64, now: f64, gain: f64) -> ActionOffer error[TestingError] can[TestCaller]:
            cost: mutable f64 = 0.0
            risk: mutable f64 = 0.0
            harm: mutable f64 = 0.0
            raise TestingError.Stopped if TestCaller.terms(test, &cost, &risk, &harm) < 0
            raise TestingError.Infinite if not finite(cost) or not finite(harm)
            raise TestingError.Unsound if cost < 0.0 or harm < 0.0 or not (risk >= 0.0 and risk <= 1.0)
            ActionOffer{usefulness: now, knowledge: gain, cost: cost, risk: risk, harm: harm}

    public:
        # The place of the test that is worth most, or -1 where none is worth more than an answer now, which is right with the
        # chance `now`. Tests that would add nothing are not asked about, nor are those above the limit on risk made.
        def chosen(book: HypothesisBook&, wanted: i64, tests: view[i64], now: f64, opportunities: f64, risk_limit: f64) -> i64 error[TestingError] can[TestCaller, Memory.Allocate, Abort.Panic]:
            for place, gain in Hypotheses::gains(book, wanted, tests).enumerate() |best: i64 = -1, most: f64 = now| -> best:
                continue if gain < 0.0
                offer: ActionOffer = try offered(place.i64(), now, gain)
                worth: f64 = Allowances::worth(offer, opportunities)
                best, most <- (place.i64(), worth) if offer.risk <= risk_limit and worth > most else (best, most)
