# Exploring among experts on an allowance (§87.2, §87.5). A group may explore
# with one of several explorings. Where it does, one expert of a situation may be
# asked first out of its turn, the gap it gives up paid from that exploring's
# allowance, and each signal that spoke for it is trusted by what it was found to
# be worth. Every exploring reads the same signals; one it should not heed starts
# and stays at a trust of nought.
struct Exploration:
    # The rate, cap, floor, pace and opportunities of each exploring.
    parameters: view[f64]
    allowances: mutable view[f64]
    given_up: mutable view[f64]
    # How far each exploring trusts each signal, a row of signals for each exploring.
    trust: mutable view[f64]
    # The exploring of each group, or -1; a group past the end does not explore.
    groups: view[i64]
    # What each signal reads of an expert. A host gives the kinds' numbers, which
    # `checked_exploration` refuses outside the enum.
    kinds: view[Native::SignalKind]
    # How long a look lasts, for a signal of how long ago.
    lasting: view[f64]
    # The given values, a row of signals for each expert.
    given: view[f64]
    # How often each expert was asked, and the asking it was last asked at, or -1.
    taken: mutable view[i64]
    last: mutable view[i64]
    # The askings counted and the accepted outputs judged so far.
    tally: mutable view[i64]
    # What an accepted output has been paid of late.
    usual: mutable view[f64]

extend Native:
    public:
        # What a signal reads of an expert, stored as the number a host gives.
        const enum SignalKind of i64:
            # A value given for the expert.
            Given = 0
            # How seldom the expert was asked.
            Seldom = 1
            # How long ago the expert was last asked.
            Stale = 2

    private:
        const ExploringColumns: usize = 5
        # The judged outputs over which what is usual settles.
        const UsualWindow: i64 = 100

        struct Allowance:
            rate: f64
            cap: f64
            floor: f64
            pace: f64
            opportunities: f64

        def allowance_of(exploration: Exploration, exploring: usize) -> Allowance can[Abort.Panic]:
            row: view[f64] = exploration.parameters[ExploringColumns * exploring:ExploringColumns * (exploring + 1)]
            Allowance{rate: row[0], cap: row[1], floor: row[2], pace: row[3], opportunities: row[4]}

        # The first offer of a branch, waiting for the budget to let it be asked.
        struct Proposal:
            exploring: i64
            worth: f64
            gap: f64
            # The costs ahead of the expert taken, which asking it first saves where it is the one.
            saved: f64
            cost: f64
            # Where the expert taken stood in the order; above nought, it is asked out of its turn.
            place: i64
            # Where its signals' shares of the bonus start among the search's shares.
            shares: i64

        # An expert asked out of its turn on the way to another, and the one before it on that way.
        struct Credit:
            explored: i64
            parent: i64

        # What exploring has learned in the batch, published only when the whole batch succeeds.
        struct Explorer:
            allowances: mutable darray[f64]
            given_up: mutable darray[f64]
            trust: mutable darray[f64]
            taken: mutable darray[i64]
            last: mutable darray[i64]
            step: mutable i64
            judged: mutable i64
            usual: mutable f64

        # An observation's proposals, the experts asked out of their turn, and every expert asked.
        struct Promotions:
            proposals: mutable darray[Proposal]
            shares: mutable darray[f64]
            explored: mutable darray[i64]
            credits: mutable darray[Credit]
            asked: mutable darray[i64]

        def explorer_for(exploration: Exploration) -> Explorer can[Memory.Allocate, Abort.Panic]:
            Explorer{allowances: [value for value in exploration.allowances], given_up: [value for value in exploration.given_up], trust: [value for value in exploration.trust], taken: [count for count in exploration.taken], last: [step for step in exploration.last], step: exploration.tally[0], judged: exploration.tally[1], usual: exploration.usual[0]}

        def exploring_of(exploration: Exploration, group: i64) -> i64 can[Abort.Panic]:
            exploration.groups[group.usize()] if group >= 0 and group.usize() < exploration.groups.len else -1

        # The lesser of two numbers, the first where neither is less, as Python's `min` takes it.
        def lesser(first: f64, second: f64) -> f64:
            second if second < first else first

        def greater(first: f64, second: f64) -> f64:
            second if second > first else first

        # How strongly a signal doubts an expert's estimate, between nought and one.
        def doubt(exploration: Exploration, explorer: Explorer&, signal: usize, expert: usize) -> f64 can[Abort.Panic]:
            value: f64 =
                match exploration.kinds[signal]:
                    SignalKind.Given: exploration.given[expert * exploration.kinds.len + signal]
                    SignalKind.Seldom: 1.0 / sqrt(1.0 + explorer.taken[expert].f64())
                    SignalKind.Stale: stale_doubt(exploration, explorer, signal, expert)
            lesser(greater(value, 0.0), 1.0)

        # How long ago an expert was last asked, as a doubt; one for an expert never asked.
        def stale_doubt(exploration: Exploration, explorer: Explorer&, signal: usize, expert: usize) -> f64 can[Abort.Panic]:
            return 1.0 if explorer.last[expert] < 0
            age: f64 = (explorer.step - explorer.last[expert]).f64()
            age / (age + exploration.lasting[signal])

        # One signal's part of an expert's bonus under an exploring.
        def part(exploration: Exploration, explorer: Explorer&, exploring: i64, signal: usize, expert: usize) -> f64 can[Abort.Panic]:
            explorer.trust[exploring.usize() * exploration.kinds.len + signal] * doubt(exploration, explorer, signal, expert)

        def bonus(exploration: Exploration, explorer: Explorer&, exploring: i64, expert: usize) -> f64 can[Abort.Panic]:
            for signal in 0..<exploration.kinds.len |total: mutable f64 = 0.0| -> total:
                total += part(exploration, explorer, exploring, signal, expert)

        # An exploring's allowance grown once more, as it would be at the next choice.
        def grown(explorer: Explorer&, exploration: Exploration, exploring: i64) -> f64 can[Abort.Panic]:
            terms: Allowance = allowance_of(exploration, exploring.usize())
            lesser(explorer.allowances[exploring] + terms.rate, terms.cap)

        def covers(explorer: Explorer&, exploration: Exploration, proposal: Proposal) -> bool can[Abort.Panic]:
            0.0 <= proposal.gap and proposal.gap <= grown(explorer, exploration, proposal.exploring)

        # Grow the allowance once and pay the gap, when the proposal's expert is asked.
        def commit(explorer: lmut Explorer, exploration: Exploration, proposal: Proposal) -> void can[Abort.Panic]:
            assert covers(explorer, exploration, proposal)
            explorer.allowances[proposal.exploring] <- grown(explorer, exploration, proposal.exploring) - proposal.gap
            explorer.given_up[proposal.exploring] <- explorer.given_up[proposal.exploring] + proposal.gap

        # Whether the expert asked out of turn at `place` is on the way the credit runs.
        def credited(credits: darray[Credit]&, credit: i64, place: i64) -> bool can[Abort.Panic]:
            while node >= 0 and not found |node: mutable i64 = credit, found: mutable bool = false| -> found:
                found <- credits[node].explored == place
                node <- credits[node].parent

        # Each signal's trust moves toward what the proposal was paid above its estimate, by its share
        # of the bonus, where a gap was paid for it.
        def pay(explorer: mutable Explorer, exploration: Exploration, proposal: Proposal, shares: view[f64], payment: f64) -> Explorer can[Abort.Panic]:
            # Shares that are not one for each kind of signal move no trust.
            return explorer if shares.len != exploration.kinds.len
            if proposal.gap > 0.0:
                terms: Allowance = allowance_of(exploration, proposal.exploring.usize())
                surplus: f64 = greater(payment - proposal.worth, 0.0)
                for signal, share in shares.enumerate() |explorer| -> explorer:
                    cell: usize = proposal.exploring.usize() * shares.len + signal
                    explorer.trust[cell] <- greater(explorer.trust[cell] + terms.pace * share * (surplus - explorer.trust[cell]), terms.floor)
            else:
                explorer

        # Lay the batch's exploring state into the host's buffers.
        def publish(explorer: Explorer&, exploration: Exploration) -> void can[Abort.Panic]:
            for row, value in explorer.allowances.enumerate() |exploration|:
                exploration.allowances[row] <- value
                exploration.given_up[row] <- explorer.given_up[row]
            for cell, value in explorer.trust.enumerate() |exploration|:
                exploration.trust[cell] <- value
            for index, count in explorer.taken.enumerate() |exploration|:
                exploration.taken[index] <- count
                exploration.last[index] <- explorer.last[index]
            exploration.tally[0] <- explorer.step
            exploration.tally[1] <- explorer.judged
            exploration.usual[0] <- explorer.usual

        def all_finite(values: view[f64]) -> bool:
            for value in values |fine: mutable bool = true| -> fine:
                fine <- fine and finite(value)

        def finite_at_least(values: view[f64], least: f64) -> bool:
            for value in values |fine: mutable bool = true| -> fine:
                fine <- fine and finite(value) and value >= least

        def explorings_in(exploration: Exploration) -> usize:
            exploration.parameters.len / ExploringColumns

        def check_exploration(exploration: Exploration, experts: usize) -> void error[EpisodeError] can[Abort.Panic]:
            raise EpisodeError.InvalidContract if:
                exploration.parameters.len % ExploringColumns != 0
                exploration.allowances.len != explorings_in(exploration) or exploration.given_up.len != explorings_in(exploration)
                exploration.trust.len != explorings_in(exploration) * exploration.kinds.len or exploration.lasting.len != exploration.kinds.len
                exploration.given.len != exploration.kinds.len * experts or exploration.taken.len != experts or exploration.last.len != experts
                exploration.tally.len != 2 or exploration.usual.len != 1
                not finite_at_least(exploration.parameters, 0.0) or not finite_at_least(exploration.allowances, 0.0) or not finite_at_least(exploration.given_up, 0.0)
                not finite_at_least(exploration.trust, 0.0) or not all_finite(exploration.given)
            for row in 0..<explorings_in(exploration):
                terms: Allowance = allowance_of(exploration, row)
                raise EpisodeError.InvalidContract if not (terms.pace > 0.0 and terms.pace <= 1.0) or exploration.allowances[row] > terms.cap
            for exploring in exploration.groups:
                raise EpisodeError.InvalidContract if exploring < -1 or exploring >= explorings_in(exploration).i64()
            for signal, kind in exploration.kinds.enumerate():
                raise EpisodeError.InvalidContract if:
                    kind.i64() < SignalKind.Given.i64() or kind.i64() > SignalKind.Stale.i64()
                    kind == SignalKind.Stale and not (finite(exploration.lasting[signal]) and exploration.lasting[signal] > 0.0)
            raise EpisodeError.InvalidContract if:
                exploration.tally[0] < 0 or exploration.tally[1] < 0
                not (exploration.usual[0] >= 0.0 and exploration.usual[0] <= 1.0)
            for index, count in exploration.taken.enumerate():
                raise EpisodeError.InvalidContract if count < 0 or exploration.last[index] < -1 or exploration.last[index] > exploration.tally[0]
