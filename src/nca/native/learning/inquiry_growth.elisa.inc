"""
Which probes an inquiring learner looks at (THEORY §54): the view takes up the probes that explain
the judgements more cheaply than it does, and gives up those no cheapest set reads.

Counting what every probe would save takes a pass over all judgements for each set of probes
looked at. The gate says when one is needed. No set of probes gets cheaper as judgements are added,
so while a set of the view explains each action within what the cheapest set with a further probe
cost at the last count, no probe can be worth taking up.
"""
include "./inquiry_state.elisa.inc"

module InquiryGrowth:
    private:
        # A price that is a multiple of this is added without rounding.
        const Exact: f64 = 1048576.0

        def full(state: InquiryState&) -> bool:
            state.view.count >= state.settings.probes or (state.settings.limit >= 0 and state.view.count.i64() >= state.settings.limit)

        def summed_exactly(price: f64) -> bool:
            price < Exact and (price * Exact).i64().f64() == price * Exact

        # An action's judgements cost no less than one class, or two where they do not all agree.
        def least_possible(bad: i64, good: i64, price: f64) -> f64:
            fewer: f64 = min(bad, good).f64()
            price if fewer == 0.0 else min(price + fewer, 2.0 * price)

        # Whether a further probe may explain the action more cheaply than the set that did best. Where
        # sums are rounded a count decides between costs that are nearly equal.
        def due(state: InquiryState&, kind: usize) -> bool can[Abort.Panic]:
            cost: f64 = state.gate.misses[kind].f64() + state.settings.price * state.gate.classes[kind].f64()
            bound: f64 = max(state.gate.bounds[kind], least_possible(state.gate.verdicts[2 * kind], state.gate.verdicts[2 * kind + 1], state.settings.price))
            cost > bound if summed_exactly(state.settings.price) else cost > bound - 1e-9 * (1.0 + bound)

        def lengthened(state: mutable InquiryState&, kinds: usize) -> void can[Memory.Allocate, Abort.Panic]:
            for _ in state.gate.bounds.count..<kinds |state|:
                state.gate.bounds.push(0.0)
                state.gate.misses.push(0)
                state.gate.classes.push(0)
                state.gate.verdicts.extend([0, 0])
                for _ in 0..<set_size(state) |state|:
                    state.gate.witnesses.push(-1)

        def set_size(state: InquiryState&) -> usize:
            min(state.settings.probes, state.settings.largest)

        # Count judgement `row` in its action's cheapest set.
        def witnessed(state: mutable InquiryState&, row: usize) -> void can[Memory.Allocate, Abort.Panic]:
            kind: usize = InquiryParts::kinds(state)[row].usize()
            good: bool = state.rows.good[row] != 0
            _ = |state|
                found: RelevanceState::Tally = |state|
                    members: darray[i64] = [probe for probe in state.gate.witnesses[kind * set_size(state):(kind + 1) * set_size(state)] if probe >= 0]
                    reading: darray[i64] = InquiryParts::codes(state)[row * state.settings.probes:(row + 1) * state.settings.probes].clone()
                    RelevanceStore::tallied(InquiryParts::counting(state.settings, state.settings.largest), &state.gate.counted, members[:], reading[:], kind.i64(), good)
                state.gate.classes[kind] <- state.gate.classes[kind] + (1 if found.good + found.bad == 0 else 0)
                state.gate.misses[kind] <- state.gate.misses[kind] + (1 if (found.good < found.bad if good else found.bad < found.good) else 0)
            state.gate.verdicts[2 * kind + (1 if good else 0)] <- state.gate.verdicts[2 * kind + (1 if good else 0)] + 1

        # The probes of the set that explains each action most cheaply, `size` each, -1 past the last.
        def cheapest_sets(state: InquiryState&, table: InquiryTable&, size: usize) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            members, ends = RelevanceState::family(state.view.count, size)
            picked: darray[i64] = ProbeCosts::explaining(InquiryParts::judged(table), state.view[:], members[:], ends[:], state.settings.price)
            for set in picked |witnesses: darray[i64] = []| -> witnesses:
                chosen: view[i64] = members[ends[set.usize()].usize():ends[set.usize() + 1].usize()]
                witnesses.extend([(state.view[chosen[place].usize()] if place < chosen.len else -1) for place in 0..<size])

        # Start the gate from a count that took up nothing further.
        def settled(state: mutable InquiryState&, table: InquiryTable&, bounds: view[f64]) -> void can[Memory.Allocate, Abort.Panic]:
            _ = |state|
                witnesses: darray[i64] = cheapest_sets(state, table, set_size(state))
                InquiryParts::refill(&state.gate.witnesses, witnesses[:])
            InquiryParts::refill(&state.gate.bounds, bounds)
            InquiryParts::cleared(&state.gate.misses, bounds.len)
            InquiryParts::cleared(&state.gate.classes, bounds.len)
            InquiryParts::cleared(&state.gate.verdicts, 2 * bounds.len)
            RelevanceStore::cleared(InquiryParts::counting(state.settings, state.settings.largest), &state.gate.counted)
            for row in 0..<InquiryParts::judgements(state) |state|:
                witnessed(state, row)
            state.gate.holds <- true

        # Count what every probe would save, and take up those that save anything. `bounds` receives what is
        # left to beat.
        def extended(state: mutable InquiryState&, table: InquiryTable&, bounds: mutable view[f64]) -> void can[Memory.Allocate, Abort.Panic]:
            held: usize = state.view.count
            chosen: mutable darray[i64] = [(state.view[place] if place < held else 0) for place in 0..<table.probes]
            length: usize = |chosen, bounds|
                offers: mutable darray[f64] = [0.0 for _ in chosen]
                growth: ViewGrowth::Growth = ViewGrowth::Growth{largest: state.settings.largest.i64(), price: state.settings.price, limit: state.settings.limit, pairs: state.settings.ways.pairs, coarsest: state.settings.ways.coarsest, shortlist: state.settings.shortlist}
                ViewGrowth::grown_by(InquiryParts::judged(table), chosen[:], held, growth, offers[:], bounds)
            state.view.extend(chosen[held:length])

        def counted_growth(state: mutable InquiryState&) -> bool can[Memory.Allocate, Abort.Panic]:
            held: usize = state.view.count
            state.gate.holds <- false
            _ = |state|
                table: InquiryTable = InquiryParts::table(state, InquiryParts::codes(state), InquiryParts::kinds(state))
                bounds: mutable darray[f64] = [0.0 for _ in 0..<table.count]
                extended(state, table, bounds[:])
                settled(state, table, bounds[:]) if not full(state)
            state.view.count > held

    public:
        # Take the last judgement into account, once it is read as it is counted. Whether the view grew.
        def grown(state: mutable InquiryState&) -> bool can[Memory.Allocate, Abort.Panic]:
            return false if state.settings.largest == 0 or full(state)
            if state.gate.holds:
                lengthened(state, state.actions.names.count)
                witnessed(state, InquiryParts::judgements(state) - 1)
                return false if not due(state, InquiryParts::kinds(state)[InquiryParts::judgements(state) - 1].usize())
            counted_growth(state)

        # The judgements are read anew, so what was counted of them no longer holds.
        def reopened(state: mutable InquiryState&) -> void:
            state.gate.holds <- false

        # Keep only the probes of each action's cheapest set of the view (§54.9). Whether any went.
        def shed(state: mutable InquiryState&) -> bool can[Memory.Allocate, Abort.Panic]:
            held: usize = state.view.count
            return false if held == 0
            state.view.resize(0) if state.settings.largest == 0
            return true if state.settings.largest == 0
            kept: darray[i64] =
                chosen: mutable darray[i64] = state.view.clone()
                length: usize = |chosen|
                    table: InquiryTable = InquiryParts::table(state, InquiryParts::codes(state), InquiryParts::kinds(state))
                    ProbeCosts::shed(InquiryParts::judged(table), chosen[:], held, state.settings.largest, state.settings.price)
                chosen[:length].clone()
            InquiryParts::refill(&state.view, kept[:])
            kept.count < held

        # The cost the view leaves, and in `offers` what it would leave with each probe looked at as well.
        def offers(state: InquiryState&, offered: mutable view[f64]) -> f64 can[Memory.Allocate, Abort.Panic]:
            requires offered.len == state.settings.probes
            if state.settings.probes == 0 or InquiryParts::judgements(state) == 0:
                for probe in 0..<offered.len |offered| -> 0.0:
                    offered[probe] <- 0.0
            else:
                table: InquiryTable = InquiryParts::table(state, InquiryParts::codes(state), InquiryParts::kinds(state))
                ProbeCosts::costs(InquiryParts::judged(table), state.view[:], max(state.settings.largest, 1).i64(), state.settings.price, offered)
