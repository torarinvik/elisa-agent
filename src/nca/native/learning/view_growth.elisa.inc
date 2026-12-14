# A view grown by the probes that lower what it leaves unexplained (§54): while the probe
# outside the view whose addition leaves the least cost leaves less than the view does, and
# the view is below its limit, the probe is taken up. Ties go to the earliest probe.

module ViewGrowth:
    public:
        # Grows `view`, whose first `length` entries are held, and returns its new length.
        # `limit` is the most probes the view may hold, or negative for none; `offers` is
        # scratch of one entry per probe.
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
                prefix: ProbeCosts::Judgements = ProbeCosts::Judgements{codes: judged.codes[0..<seen * judged.probes], actions: judged.actions[0..<seen], good: judged.good[0..<seen], probes: judged.probes, values: judged.values, kinds: judged.kinds}
                held <- grown(prefix, view, held, largest, price, limit, offers)

    # The earliest probe outside the view with the least offer, or offers.len if none is left.
    def cheapest(held: view[i64], offers: view[f64]) -> usize can[Abort.Panic]:
        (probe if not (any taken in held where taken == probe.i64()) and (best >= offers.len or offers[probe] < offers[best]) else best for probe in 0..<offers.len with best: usize = offers.len)
