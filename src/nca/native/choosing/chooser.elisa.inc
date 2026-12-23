"""
Which experts to ask at one step, and in what order (THEORY §83, §84, §87.5): the likeliest for its cost first, those
that routers lead to among them, and at times one out of its turn, within the allowance. Experts and situations are the
host's numbers. The host asks each expert that is next, says what came of it, and at the end what the step was paid.
"""
include "./keys.elisa.inc"
include "./allowances.elisa.inc"
include "./waiting.elisa.inc"
include "./tallies.elisa.inc"

struct ChooserTerms:
    # How long a look lasts, for the doubt that rises with the time since an expert was last asked.
    lasting: f64
    # The steps to come over which what an expert is found worth counts.
    opportunities: f64
    # Whether an expert may be asked out of its turn.
    explores: bool

# The experts offered in a situation, in the order of asking before one of them is moved forward.
struct ChooserBranch:
    situation: i64
    chance: f64
    limit: usize
    names: darray[i64]
    chances: darray[f64]
    costs: darray[f64]
    # What asking the first out of its turn gives up, by the estimates, and what it saves if it is the one wanted.
    proposal: ActionChoice
    saved: f64
    # The last asked out of its turn on the way here, or -1.
    credit: i64

# An expert that was asked out of its turn.
struct ExploredTurn:
    proposal: ActionChoice
    saved: f64
    cost: f64
    # The one before it on the way here, or -1.
    before: i64

# The expert asked last: -1 before the first.
struct AskedTurn:
    branch: i64
    expert: i64
    chance: f64
    credit: i64

struct StepChooser:
    terms: ChooserTerms
    keys: mutable KeyBook
    allowance: mutable AllowanceBook
    pay: mutable PayBook
    looks: mutable LookBook
    line: mutable WaitingLine
    branches: mutable darray[ChooserBranch]
    explored: mutable darray[ExploredTurn]
    asked: mutable AskedTurn
    # The last expert that held an answer, and those asked out of turn on the way to it.
    held: mutable AskedTurn

module StepChoosers:
    private:
        # The signals of doubt: how seldom, and how long ago, an expert was asked.
        const Signals: usize = 2

        def nobody() -> AskedTurn:
            AskedTurn{branch: -1, expert: -1, chance: 1.0, credit: -1}

        def nothing() -> ActionChoice can[Memory.Allocate]:
            ActionChoice{place: -1, worth: 0.0, gap: 0.0, shares: []}

        # What asking one of these out of its turn would give up, and what it saves.
        def proposal_among(chooser: StepChooser&, names: view[i64], chances: view[f64], costs: view[f64], saved: mutable view[f64]) -> ActionChoice can[Memory.Allocate, Abort.Panic]:
            return nothing() if not chooser.terms.explores or names.len < 2
            offers: darray[ActionOffer] =
                rows: mutable darray[f64] = [0.0 for _ in 0..<(5 * names.len)]
                WaitingLines::out_of_turn(chances, costs, rows[:], saved)
                [ActionOffer{usefulness: rows[5 * place], knowledge: 0.0, cost: 0.0, risk: 0.0, harm: 0.0} for place in 0..<names.len]
            signals: darray[f64] =
                for name in names |signals: darray[f64] = []| -> signals:
                    signals.push(LookBooks::seldom(&chooser.looks, name))
                    signals.push(LookBooks::stale(&chooser.looks, name, chooser.terms.lasting))
            Allowances::proposed(&chooser.allowance, offers[:], signals[:], chooser.terms.opportunities, 1.0)

        # Let a branch's experts wait, LIMIT of them at most, one moved forward if the allowance covers it.
        def entered(chooser: mutable StepChooser&, situation: i64, chance: f64, credit: i64, limit: usize, names: view[i64], chances: view[f64], costs: view[f64]) -> void can[Memory.Allocate, Abort.Panic]:
            saved: mutable darray[f64] = [0.0 for _ in names]
            proposal: ActionChoice = proposal_among(chooser, names, chances, costs, saved[:])
            forward: usize = proposal.place.usize() if proposal.place >= 0 else 0
            _ = |chooser|
                offers: darray[WaitingOffer] =
                    order: darray[usize] = [forward if place == 0 else (place - 1 if place <= forward else place) for place in 0..<(limit if limit < names.len else names.len)]
                    [WaitingOffer{name: names[place], chance: chances[place], cost: costs[place]} for place in order]
                WaitingLines::led(&chooser.line, chance, situation, offers[:], proposal.place >= 0)
            chooser.branches.push(ChooserBranch{situation: situation, chance: chance, limit: limit, names: names.clone(), chances: chances.clone(), costs: costs.clone(), proposal: proposal, saved: saved[forward] if names.len > 0 else 0.0, credit: credit})

        # Note that a proposal is carried out: its gap is paid, and an expert moved forward is remembered.
        def promoted(chooser: mutable StepChooser&, branch: i64) -> void can[Memory.Allocate, Abort.Panic]:
            Allowances::committed(&chooser.allowance, chooser.branches[branch].proposal.gap)
            return if chooser.branches[branch].proposal.place == 0
            chooser.explored.push(ExploredTurn{proposal: chooser.branches[branch].proposal.clone(), saved: chooser.branches[branch].saved, cost: chooser.branches[branch].costs[chooser.branches[branch].proposal.place], before: chooser.branches[branch].credit})

        # Which expert an offer of a branch is.
        def named(branch: ChooserBranch&, place: i64) -> i64 can[Abort.Panic]:
            branch.names[place if branch.proposal.place < 0 or place > branch.proposal.place else (branch.proposal.place if place == 0 else place - 1)]

    public:
        def empty(terms: ChooserTerms, sharpness: f64, allowance: AllowanceTerms, start: f64, trust: f64) -> StepChooser can[Memory.Allocate]:
            StepChooser{terms: terms, keys: KeyBooks::empty(sharpness), allowance: Allowances::empty(allowance, start, trust, Signals), pay: PayBooks::empty(), looks: LookBooks::empty(), line: WaitingLines::empty(), branches: [], explored: [], asked: nobody(), held: nobody()}

        # Begin a step: nothing waits and nothing is held.
        def begun(chooser: mutable StepChooser&) -> void can[Memory.Allocate]:
            WaitingLines::cleared(&chooser.line)
            chooser.branches <- []
            chooser.explored <- []
            chooser.asked <- nobody()
            chooser.held <- nobody()

        # A chance for each expert from its keys, or by the order they come in: a half, a sixth, a twelfth and so on.
        def chances(chooser: StepChooser&, experts: view[i64], description: view[f64]) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            return [1.0 / ((place + 1) * (place + 2)).f64() for place in 0..<experts.len] if description.len == 0
            keyed: darray[i64] = [expert if (any owner in chooser.keys.owners where owner == expert) else -1 for expert in experts]
            KeyBooks::chances(&chooser.keys, keyed[:], description)

        # Let experts wait to be asked about a situation: the first of a step, or those that the expert asked last leads to.
        # At most LIMIT of them are offered. CHANCES is one for each.
        def offered(chooser: mutable StepChooser&, situation: i64, experts: view[i64], chances: view[f64], costs: view[f64], limit: usize) -> void can[Memory.Allocate, Abort.Panic]:
            requires chances.len == experts.len and costs.len == experts.len
            order: darray[i64] = WaitingLines::ranked(chances, costs)
            _ = |chooser|
                names: darray[i64] = [experts[place] for place in order]
                likely: darray[f64] = [chances[place] for place in order]
                prices: darray[f64] = [costs[place] for place in order]
                entered(chooser, situation, chooser.asked.chance, chooser.asked.credit, limit, names[:], likely[:], prices[:])

        # The expert to ask now, which counts as asked, or one of -1 where none waits.
        def following(chooser: mutable StepChooser&) -> AskedTurn can[Memory.Allocate, Abort.Panic]:
            while true |chooser|:
                turn: OfferTurn = WaitingLines::following(&chooser.line)
                return nobody() if turn.branch < 0
                if turn.check and not Allowances::covers(&chooser.allowance, chooser.branches[turn.branch].proposal.gap):
                    # Another branch spent the allowance while this one waited.
                    again(chooser, turn.branch)
                elif not turn.check or WaitingLines::taken(&chooser.line, turn.branch):
                    if turn.check:
                        promoted(chooser, turn.branch)
                    chooser.asked <- AskedTurn{branch: turn.branch, expert: named(&chooser.branches[turn.branch], turn.place), chance: turn.chance, credit: chooser.explored.count.i64() - 1 if turn.check and chooser.branches[turn.branch].proposal.place > 0 else chooser.branches[turn.branch].credit}
                    LookBooks::noted(&chooser.looks, chooser.asked.expert)
                    return chooser.asked
            nobody()

        # The expert asked last holds an answer. Gives how far it is believed.
        def answered(chooser: mutable StepChooser&) -> f64 can[Abort.Panic]:
            chooser.held <- chooser.asked
            PayBooks::belief(&chooser.pay, chooser.held.expert)

        # The step was paid a share from nought to one, for the held expert's answer where OUT. Gives that expert, or -1.
        def judged(chooser: mutable StepChooser&, paid: f64, out: bool) -> i64 can[Memory.Allocate, Abort.Panic]:
            requires paid >= 0.0 and paid <= 1.0
            for place in 0..<chooser.explored.count |chooser|:
                payment: f64 =
                    share: f64 = paid if out and credited(chooser, chooser.held.credit, place.i64()) else 0.0
                    PayBooks::found_worth(&chooser.pay, share, chooser.explored[place].saved, chooser.explored[place].cost, chooser.terms.opportunities)
                proposal: ActionChoice = chooser.explored[place].proposal.clone()
                Allowances::paid(&chooser.allowance, proposal.gap, proposal.worth, proposal.shares[:], payment)
            if out:
                PayBooks::judged(&chooser.pay, paid)
            return -1 if not out or chooser.held.expert < 0
            PayBooks::noted(&chooser.pay, chooser.held.expert, paid)
            chooser.held.expert

    private:
        # Whether an expert asked out of its turn is among those on the way that ends with CREDIT.
        def credited(chooser: StepChooser&, credit: i64, place: i64) -> bool can[Abort.Panic]:
            while way > place |way: i64 = credit| -> way == place:
                way <- chooser.explored[way].before

        # Weigh a branch anew, now that the allowance has changed.
        def again(chooser: mutable StepChooser&, branch: i64) -> void can[Memory.Allocate, Abort.Panic]:
            row: ChooserBranch = chooser.branches[branch].clone()
            entered(chooser, row.situation, row.chance, row.credit, row.limit, row.names[:], row.chances[:], row.costs[:])
