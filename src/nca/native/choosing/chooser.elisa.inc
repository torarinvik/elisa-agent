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

# The signals of doubt: how seldom, and how long ago, an expert was asked.
const DoubtSignals: usize = 2

# What asking the expert at a place before the others gives up, by the estimates, and what it saves if it is the one
# wanted. The place is -1 where none is moved forward.
struct ForwardTurn:
    place: i64
    worth: f64
    gap: f64
    saved: f64
    # Each signal's part in it.
    shares: f64[DoubtSignals]

# The experts offered in a situation: COUNT of the step's offers from FIRST on, in the order of asking before one of them
# is moved forward.
struct ChooserBranch:
    situation: i64
    chance: f64
    limit: usize
    first: usize
    count: usize
    forward: ForwardTurn
    # The last asked out of its turn on the way here, or -1.
    credit: i64

# An expert that was asked out of its turn.
struct ExploredTurn:
    forward: ForwardTurn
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
    # What the step holds so far. The arrays are filled again at the next step, since the chooser's memory gives nothing
    # back while the chooser lasts; what a call makes on the way is in a region of the call.
    offers: mutable darray[WaitingOffer]
    branches: mutable darray[ChooserBranch]
    explored: mutable darray[ExploredTurn]
    asked: mutable AskedTurn
    # The last expert that held an answer, and those asked out of turn on the way to it.
    held: mutable AskedTurn

module StepChoosers:
    private:
        def nobody() -> AskedTurn:
            AskedTurn{branch: -1, expert: -1, chance: 1.0, credit: -1}

        def nothing() -> ActionChoice can[Memory.Allocate]:
            ActionChoice{place: -1, worth: 0.0, gap: 0.0, shares: []}

        # What asking one of these out of its turn would give up, and what each saves.
        def proposal_among(chooser: StepChooser&, offers: view[WaitingOffer], saved: mutable view[f64]) -> ActionChoice can[Memory.Allocate, Abort.Panic]:
            return nothing() if not chooser.terms.explores or offers.len < 2
            actions: darray[ActionOffer] =
                chances: darray[f64] = [offer.chance for offer in offers]
                costs: darray[f64] = [offer.cost for offer in offers]
                rows: mutable darray[f64] = [0.0 for _ in 0..<(5 * offers.len)]
                WaitingLines::out_of_turn(chances[:], costs[:], rows[:], saved)
                [ActionOffer{usefulness: rows[5 * place], knowledge: 0.0, cost: 0.0, risk: 0.0, harm: 0.0} for place in 0..<offers.len]
            signals: darray[f64] =
                for offer in offers |signals: darray[f64] = []| -> signals:
                    signals.push(LookBooks::seldom(&chooser.looks, offer.name))
                    signals.push(LookBooks::stale(&chooser.looks, offer.name, chooser.terms.lasting))
            Allowances::proposed(&chooser.allowance, actions[:], signals[:], chooser.terms.opportunities, 1.0)

        # Which of some experts to move forward.
        def forward_among(chooser: StepChooser&, offers: view[WaitingOffer]) -> ForwardTurn can[Memory.Allocate, Abort.Panic]:
            saved: mutable darray[f64] = [0.0 for _ in offers]
            proposal: ActionChoice = proposal_among(chooser, offers, saved[:])
            shares: f64[DoubtSignals] =
                for place, share in proposal.shares.enumerate() |shares: f64[DoubtSignals] = []| -> shares:
                    shares[place] <- share
            ForwardTurn{place: proposal.place, worth: proposal.worth, gap: proposal.gap, saved: saved[proposal.place] if proposal.place >= 0 else 0.0, shares: shares}

        # Let a branch's experts wait, LIMIT of them at most, one moved forward if the allowance covers it.
        def entered(chooser: mutable StepChooser&, situation: i64, chance: f64, credit: i64, limit: usize, offers: view[WaitingOffer]) -> void can[Memory.Allocate, Memory.Release, Abort.Panic]:
            region scratch(4096):
                forward: ForwardTurn = forward_among(chooser, offers)
                waiting: darray[WaitingOffer] = [offers[place_in_turn(forward.place, place.i64())] for place in 0..<(limit if limit < offers.len else offers.len)]
                _ = WaitingLines::led(&chooser.line, chance, situation, waiting[:], forward.place >= 0)
                held(chooser, ChooserBranch{situation: situation, chance: chance, limit: limit, first: chooser.offers.count, count: offers.len, forward: forward, credit: credit}, offers)

        def held(chooser: mutable StepChooser&, branch: ChooserBranch, offers: view[WaitingOffer]) -> void can[Memory.Allocate]:
            chooser.branches.push(branch)
            for offer in offers |chooser|:
                chooser.offers.push(offer)

        # Which expert of a branch is asked at PLACE, when the one at FORWARD is moved before the others.
        def place_in_turn(forward: i64, place: i64) -> i64:
            place if place > forward else (forward if place == 0 else place - 1)

        # Note that a proposal is carried out: its gap is paid, and an expert moved forward is remembered.
        def promoted(chooser: mutable StepChooser&, branch: ChooserBranch) -> void can[Memory.Allocate, Abort.Panic]:
            Allowances::committed(&chooser.allowance, branch.forward.gap)
            return if branch.forward.place == 0
            chooser.explored.push(ExploredTurn{forward: branch.forward, cost: chooser.offers[branch.first.i64() + branch.forward.place].cost, before: branch.credit})

    public:
        def empty(terms: ChooserTerms, sharpness: f64, allowance: AllowanceTerms, start: f64, trust: f64) -> StepChooser can[Memory.Allocate]:
            StepChooser{terms: terms, keys: KeyBooks::empty(sharpness), allowance: Allowances::empty(allowance, start, trust, DoubtSignals), pay: PayBooks::empty(), looks: LookBooks::empty(), line: WaitingLines::empty(), offers: [], branches: [], explored: [], asked: nobody(), held: nobody()}

        # Begin a step: nothing waits and nothing is held.
        def begun(chooser: mutable StepChooser&) -> void can[Abort.Panic]:
            WaitingLines::cleared(&chooser.line)
            chooser.offers.clear()
            chooser.branches.clear()
            chooser.explored.clear()
            chooser.asked <- nobody()
            chooser.held <- nobody()

        # A chance for each expert from its keys, or by the order they come in: a half, a sixth, a twelfth and so on.
        def chances(chooser: StepChooser&, experts: view[i64], description: view[f64]) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            return [1.0 / ((place + 1) * (place + 2)).f64() for place in 0..<experts.len] if description.len == 0
            keyed: darray[i64] = [expert if (any owner in chooser.keys.owners where owner == expert) else -1 for expert in experts]
            KeyBooks::chances(&chooser.keys, keyed[:], description)

        # Let experts wait to be asked about a situation: the first of a step, or those that the expert asked last leads to.
        # At most LIMIT of them are offered. Their chances come from the description, or without one from their order.
        def offered(chooser: mutable StepChooser&, situation: i64, experts: view[i64], costs: view[f64], description: view[f64], limit: usize) -> void can[Memory.Allocate, Memory.Release, Abort.Panic]:
            requires costs.len == experts.len
            region scratch(4096):
                offers: darray[WaitingOffer] = ranked_offers(chooser, experts, costs, description)
                entered(chooser, situation, chooser.asked.chance, chooser.asked.credit, limit, offers[:])

        # The expert to ask now, which counts as asked, or one of -1 where none waits.
        def following(chooser: mutable StepChooser&) -> AskedTurn can[Memory.Allocate, Memory.Release, Abort.Panic]:
            while true |chooser|:
                turn: OfferTurn = WaitingLines::following(&chooser.line)
                return nobody() if turn.branch < 0
                branch: ChooserBranch = chooser.branches[turn.branch]
                if turn.check and not Allowances::covers(&chooser.allowance, branch.forward.gap):
                    # Another branch spent the allowance while this one waited.
                    again(chooser, branch)
                elif not turn.check or WaitingLines::taken(&chooser.line, turn.branch):
                    if turn.check:
                        promoted(chooser, branch)
                    chooser.asked <-
                        place: i64 = branch.first.i64() + place_in_turn(branch.forward.place, turn.place)
                        AskedTurn{branch: turn.branch, expert: chooser.offers[place].name, chance: turn.chance, credit: chooser.explored.count.i64() - 1 if turn.check and branch.forward.place > 0 else branch.credit}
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
                explored: ExploredTurn = chooser.explored[place]
                payment: f64 =
                    share: f64 = paid if out and credited(chooser, chooser.held.credit, place.i64()) else 0.0
                    PayBooks::found_worth(&chooser.pay, share, explored.forward.saved, explored.cost, chooser.terms.opportunities)
                Allowances::paid(&chooser.allowance, explored.forward.gap, explored.forward.worth, explored.forward.shares[:], payment)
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

        # The experts in the order of asking, equal ones as they came.
        def ranked_offers(chooser: StepChooser&, experts: view[i64], costs: view[f64], description: view[f64]) -> darray[WaitingOffer] can[Memory.Allocate, Abort.Panic]:
            likely: darray[f64] = chances(chooser, experts, description)
            [WaitingOffer{name: experts[place], chance: likely[place], cost: costs[place]} for place in WaitingLines::ranked(likely[:], costs)]

        # Weigh a branch anew, now that the allowance has changed.
        def again(chooser: mutable StepChooser&, branch: ChooserBranch) -> void can[Memory.Allocate, Memory.Release, Abort.Panic]:
            region scratch(4096):
                offers: darray[WaitingOffer] = offers_of(chooser, branch)
                entered(chooser, branch.situation, branch.chance, branch.credit, branch.limit, offers[:])

        def offers_of(chooser: StepChooser&, branch: ChooserBranch) -> darray[WaitingOffer] can[Memory.Allocate, Abort.Panic]:
            chooser.offers[branch.first:branch.first + branch.count].clone()
