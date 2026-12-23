"""
Taking, at times, an action that is not the one of greatest worth, on an allowance (THEORY §87.2). The allowance grows by
RATE at every choice up to CAP, and what an action gives up is paid from it. Several signals say which estimates are in
doubt, each trusted by what the actions it spoke for were found to pay.
"""

# An action is worth usefulness + opportunities x knowledge - cost - risk x harm, and is not taken above the limit on risk.
struct ActionOffer:
    usefulness: f64
    knowledge: f64
    cost: f64
    risk: f64
    harm: f64

struct AllowanceTerms:
    rate: f64
    cap: f64
    # No signal is trusted less than FLOOR, and trust follows what is paid at PACE.
    floor: f64
    pace: f64

struct AllowanceBook:
    terms: AllowanceTerms
    allowance: mutable f64
    given_up: mutable f64
    trust: mutable darray[f64]

# The action taken, or -1, what it is worth by the estimates, what is given up for it, and each signal's share of what
# spoke for it.
struct ActionChoice:
    place: i64
    worth: f64
    gap: f64
    shares: darray[f64]

module Allowances:
    private:
        def lesser(left: f64, right: f64) -> f64:
            left if left < right else right

        def greater(left: f64, right: f64) -> f64:
            left if left > right else right

        def magnitude(value: f64) -> f64:
            value if value >= 0.0 else -value

        # A sum whose rounding is carried along and added at the end.
        def carried(values: view[f64]) -> f64:
            total, lost =
                for value in values |total: f64 = 0.0, lost: f64 = 0.0| -> (total, lost):
                    following: f64 = total + value
                    lost += (total - following) + value if magnitude(total) >= magnitude(value) else (value - following) + total
                    total <- following
            total + lost if lost != 0.0 and lost - lost == 0.0 else total

        def coverage(book: AllowanceBook&) -> f64:
            lesser(book.allowance + book.terms.rate, book.terms.cap)

        # What each signal says for an action, between nought and one, times how far it is trusted.
        def spoken(book: AllowanceBook&, signals: view[f64]) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            requires signals.len == book.trust.count
            [book.trust[place] * lesser(greater(signal, 0.0), 1.0) for place, signal in signals.enumerate()]

        def signals_of(book: AllowanceBook&, signals: view[f64], place: i64) -> view[f64] can[Abort.Panic]:
            requires place >= 0
            signals[place.usize() * book.trust.count:(place.usize() + 1) * book.trust.count]

        # The permitted action of greatest worth and bonus, and its bonus.
        def best_spoken(book: AllowanceBook&, offers: view[ActionOffer], signals: view[f64], opportunities: f64, risk_limit: f64) -> (place: i64, bonus: f64) can[Memory.Allocate, Abort.Panic]:
            for place, offer in offers.enumerate() |chosen: i64 = -1, best: f64 = 0.0, bonus: f64 = 0.0| -> (chosen, bonus):
                if offer.risk <= risk_limit:
                    said: f64 = carried(spoken(book, signals_of(book, signals, place.i64()))[:])
                    value: f64 = worth(offer, opportunities)
                    if chosen < 0 or value + said > best or (value + said == best and value > worth(offers[chosen], opportunities)):
                        chosen <- place.i64()
                        best <- value + said
                        bonus <- said

    public:
        def empty(terms: AllowanceTerms, start: f64, trust: f64, signals: usize) -> AllowanceBook can[Memory.Allocate]:
            requires terms.rate >= 0.0 and terms.cap >= 0.0 and terms.floor >= 0.0 and terms.pace > 0.0 and terms.pace <= 1.0
            AllowanceBook{terms: terms, allowance: lesser(start, terms.cap), given_up: 0.0, trust: [greater(trust, terms.floor) for _ in 0..<signals]}

        def worth(offer: ActionOffer, opportunities: f64) -> f64:
            offer.usefulness + opportunities * offer.knowledge - offer.cost - offer.risk * offer.harm

        # The permitted action of greatest worth, the first of those that tie, or -1.
        def worthiest(offers: view[ActionOffer], opportunities: f64, risk_limit: f64) -> i64 can[Abort.Panic]:
            for place, offer in offers.enumerate() |best: i64 = -1| -> best:
                best <- place.i64() if offer.risk <= risk_limit and (best < 0 or worth(offer, opportunities) > worth(offers[best], opportunities)) else best

        # The permitted action of greatest worth and bonus, the one of greater worth of those that tie, where the allowance
        # covers what it gives up, and else the one of greatest worth. SIGNALS has a row for each action.
        def proposed(book: AllowanceBook&, offers: view[ActionOffer], signals: view[f64], opportunities: f64, risk_limit: f64) -> ActionChoice can[Memory.Allocate, Abort.Panic]:
            requires signals.len == offers.len * book.trust.count
            chosen, bonus = best_spoken(book, offers, signals, opportunities, risk_limit)
            return ActionChoice{place: -1, worth: 0.0, gap: 0.0, shares: []} if chosen < 0
            shares: darray[f64] = [part / bonus if bonus > 0.0 else 0.0 for part in spoken(book, signals_of(book, signals, chosen))]
            top, taken =
                first: i64 = worthiest(offers, opportunities, risk_limit)
                top: f64 = worth(offers[first], opportunities)
                (top, first if top - worth(offers[chosen], opportunities) > coverage(book) else chosen)
            ActionChoice{place: taken, worth: worth(offers[taken], opportunities), gap: top - worth(offers[taken], opportunities), shares: shares}

        # Whether a proposal still fits when it is to be carried out.
        def covers(book: AllowanceBook&, gap: f64) -> bool:
            gap >= 0.0 and gap <= coverage(book)

        # Let the allowance grow once and pay for a choice.
        def committed(book: mutable AllowanceBook&, gap: f64) -> void:
            requires covers(book, gap)
            book.allowance <- coverage(book) - gap
            book.given_up <- book.given_up + gap

        # An action for which something was given up turned out to be worth PAYMENT: the signals that spoke for it move
        # toward what it paid above its estimate, each by its share.
        def paid(book: mutable AllowanceBook&, gap: f64, estimate: f64, shares: view[f64], payment: f64) -> void can[Abort.Panic]:
            requires shares.len == book.trust.count
            return if gap <= 0.0
            for place, share in shares.enumerate() |book|:
                surplus: f64 = greater(payment - estimate, 0.0)
                book.trust[place] <- greater(book.trust[place] + book.terms.pace * share * (surplus - book.trust[place]), book.terms.floor)
