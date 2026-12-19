# A view grown by the probes that lower what it leaves unexplained (§54): while the probe
# outside the view whose addition leaves the least cost leaves less than the view does, and
# the view is below its limit, the probe is taken up. Ties go to the earliest probe.

module ViewGrowth:
    public:
        # Grows `view`, whose first `length` entries are held, and returns its new length.
        # `limit` is the most probes the view may hold, or negative for none; `offers` is
        # scratch of one entry per probe.
        # How a view grows: sets of at most `largest` probes, `price` a class, at most `limit`
        # probes or negative for none. With `pairs`, where no probe alone lowers the cost, the
        # two probes that together lower it most are taken up (§54.5); with `coarsest`, among
        # probes within 1e-9 of the cheapest offer the one reading the fewest distinct values.
        # With a `shortlist` (negative for none), where sets hold more than two probes and more
        # probes lie outside the view than it lists, only the `shortlist` probes cheapest by
        # sets of at most two are counted exactly, the earliest among equals; the rest offer
        # nothing.
        struct Growth:
            largest: i64
            price: f64
            limit: i64
            pairs: bool
            coarsest: bool
            shortlist: i64

        # The cost the view `held` leaves, each probe's offer written to `offers`, counted as
        # `growth` asks: every probe exactly, or the shortlisted ones only.
        def offered(judged: ProbeCosts::Judgements&, held: view[i64], growth: Growth&, offers: mutable view[f64]) -> f64 can[Memory.Allocate, Abort.Panic]:
            return ProbeCosts::costs(judged, held, growth.largest, growth.price, offers) if growth.shortlist < 0 or growth.largest <= 2 or judged.probes.i64() <= growth.shortlist + held.len.i64()
            _ = ProbeCosts::costs(judged, held, 2, growth.price, offers)
            listed: darray[i64] = [...[probe for probe in held], ...shortlisted(held, offers, growth.shortlist.usize())]
            exact: mutable darray[f64] = [0.0 for _ in listed]
            least: f64 =
                codes: darray[i64] = [judged.codes[row * judged.probes + probe.usize()] for row in 0..<judged.actions.len for probe in listed]
                places: darray[i64] = [place.i64() for place in 0..<held.len]
                ProbeCosts::costs(ProbeCosts::Judgements{codes: codes[:], actions: judged.actions, good: judged.good, probes: listed.count, values: judged.values, kinds: judged.kinds}, places[:], growth.largest, growth.price, exact[:])
            for probe in 0..<offers.len |offers|:
                offers[probe] <- -log(0.0)
            for place, probe in listed.enumerate() |offers|:
                offers[probe.usize()] <- exact[place]
            least

        # `grown` with pairs and the coarsest choice as `growth` asks; returns the new length.
        def grown_by(judged: ProbeCosts::Judgements&, view: mutable view[i64], length: usize, growth: Growth&, offers: mutable view[f64]) -> usize can[Memory.Allocate, Abort.Panic]:
            while true |view, held: mutable usize = length| -> held:
                best: usize =
                    current: f64 = offered(judged, view[0..<held], growth, offers)
                    chosen: usize = cheapest(view[0..<held], offers)
                    if chosen < offers.len and offers[chosen] < current:
                        (coarsest_of(judged, view[0..<held], offers, offers[chosen]) if growth.coarsest else chosen)
                    else:
                        offers.len + (paired(judged, view, held, growth, offers, current) if growth.pairs and held + 2 <= view.len and not (growth.limit >= 0 and held.i64() >= growth.limit) else 0)
                break if growth.limit >= 0 and held.i64() >= growth.limit
                break if best == offers.len
                if best < offers.len:
                    view[held] <- best.i64()
                held <- held + (1 if best < offers.len else 2)

        def grown(judged: ProbeCosts::Judgements&, view: mutable view[i64], length: usize, largest: i64, price: f64, limit: i64, offers: mutable view[f64]) -> usize can[Memory.Allocate, Abort.Panic]:
            while true |view, held: mutable usize = length| -> held:
                break if held >= view.len or (limit >= 0 and held.i64() >= limit)
                # The cheapest probe outside the view, or offers.len unless it lowers the cost.
                best: usize =
                    current: f64 = ProbeCosts::costs(judged, view[0..<held], largest, price, offers)
                    chosen: usize = cheapest(view[0..<held], offers)
                    chosen if chosen < offers.len and offers[chosen] < current else offers.len
                break if best >= offers.len
                held <- held + 1
                view[held - 1] <- best.i64()

        # The view an online learner reaches over the judgements after the first `start`:
        # grown, from the first `length` entries held, over each longer prefix in turn (§54).
        def replayed(judged: ProbeCosts::Judgements&, start: usize, view: mutable view[i64], length: usize, largest: i64, price: f64, limit: i64, offers: mutable view[f64]) -> usize can[Memory.Allocate, Abort.Panic]:
            for seen in (start + 1)..<(judged.actions.len + 1) |view, held: mutable usize = length| -> held:
                break if held >= view.len or (limit >= 0 and held.i64() >= limit)
                prefix: ProbeCosts::Judgements = ProbeCosts::Judgements{codes: judged.codes[0..<seen * judged.probes], actions: judged.actions[0..<seen], good: judged.good[0..<seen], probes: judged.probes, values: judged.values, kinds: judged.kinds}
                held <- grown(prefix, view, held, largest, price, limit, offers)

    # The earliest probe outside the view with the least offer, or offers.len if none is left.
    def cheapest(held: view[i64], offers: view[f64]) -> usize can[Abort.Panic]:
        (probe if not (any taken in held where taken == probe.i64()) and (best >= offers.len or offers[probe] < offers[best]) else best for probe in 0..<offers.len with best: usize = offers.len)

    # Among the probes outside the view whose offer is within 1e-9 of `least`, the earliest of
    # those reading the fewest distinct values over the judgements.
    def coarsest_of(judged: ProbeCosts::Judgements&, held: view[i64], offers: view[f64], least: f64) -> usize can[Memory.Allocate, Abort.Panic]:
        (probe if not (any taken in held where taken == probe.i64()) and offers[probe] <= least + 1e-9 and (best >= offers.len or distinct(judged, probe) < distinct(judged, best)) else best for probe in 0..<offers.len with best: usize = offers.len)

    # How many distinct values `probe` reads over the judgements.
    def distinct(judged: ProbeCosts::Judgements&, probe: usize) -> usize can[Memory.Allocate, Abort.Panic]:
        for row in 0..<judged.actions.len |seen: mutable darray[bool] = [false for _ in 0..<judged.values], count: mutable usize = 0| -> count:
            continue if seen[judged.codes[row * judged.probes + probe].usize()]
            seen[judged.codes[row * judged.probes + probe].usize()] <- true
            count <- count + 1

    # Writes the two probes that together lower the cost below `current` most at `held` and
    # `held + 1` of the view, and gives 1, or 0 when no two do.
    def paired(judged: ProbeCosts::Judgements&, view: mutable view[i64], held: usize, growth: Growth&, offers: mutable view[f64], current: f64) -> usize can[Memory.Allocate, Abort.Panic]:
        first, second =
            for first in 0..<offers.len |view, offers, least: mutable f64 = current, found: mutable usize = offers.len, partner: mutable usize = offers.len| -> (found, partner):
                continue if any taken in view[0..<held] where taken == first.i64()
                view[held] <- first.i64()
                _ = offered(judged, view[0..<held + 1], growth, offers)
                chosen: usize = cheapest(view[0..<held + 1], offers)
                continue if chosen >= offers.len or not (offers[chosen] < least)
                least <- offers[chosen]
                found <- first
                partner <- chosen
        return 0 if first >= offers.len
        view[held] <- first.i64()
        view[held + 1] <- second.i64()
        1

    # The `count` probes outside `held` with the least `rough` offers, the earliest among equals,
    # in that order.
    def shortlisted(held: view[i64], rough: view[f64], count: usize) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
        for _ in 0..<count |listed: mutable darray[i64] = []| -> listed:
            next: usize = (probe if not (any taken in held where taken == probe.i64()) and not (any taken in listed where taken == probe.i64()) and (best >= rough.len or rough[probe] < rough[best]) else best for probe in 0..<rough.len with best: usize = rough.len)
            break if next >= rough.len
            listed.push(next.i64())
