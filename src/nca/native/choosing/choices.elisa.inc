"""
One step at which the experts of several choosers are asked (THEORY §83.1, §84.2, §87.5): those of a first chooser, and those
of the choosers that routers among them lead to, the likeliest first for what they cost. The program keeps the choosers. It says
which expert of a chooser to ask out of its turn, and pays for that from an allowance, which several choosers may share.

Experts, situations and choosers are the program's numbers. An expert that is next is only asked once the program says so, since
a budget may end the step before.
"""
include "./waiting.elisa.inc"

error ChoiceError:
    # The program can't go on.
    Stopped

# An expert to ask before the others of its branch: its place among them, or null for none, and the program's number of the
# proposal.
struct EarlierAsking:
    place: i64?
    proposal: i64 = -1

effect EarlierAskings:
    # Which of some experts of a chooser to ask first, by what each is worth when it is asked first. They stand in the order of
    # asking, and there are two at least.
    def among(chooser: i64, offers: view[WaitingOffer], worths: view[f64]) -> EarlierAsking error[ChoiceError]

    # Whether the allowance still covers a proposal, and taking it from there.
    def covers(proposal: i64) -> bool error[ChoiceError]

    def committed(proposal: i64) -> void error[ChoiceError]

    # A proposal was carried out, which would have saved some costs, for an expert of some cost, and earned a share.
    def paid(proposal: i64, share: f64, saved: f64, cost: f64) -> void error[ChoiceError]

# The experts of a chooser in a situation: `count` offers of the step from `first` on, in the order of asking before one of
# them is moved forward.
struct ChoiceBranch:
    chooser: i64
    situation: i64
    chance: f64
    # The most that are asked, and the asking of the router that led here.
    limit: usize
    router: i64?
    first: usize
    count: usize
    promotion: EarlierAsking
    saved: f64

# An expert that is next: its branch and its place among the offers of the step. `promoted` tells whether that is by a proposal.
struct ChoiceTurn:
    branch: i64
    offer: i64
    expert: i64
    chance: f64
    promoted: bool

struct ChoiceAsking:
    turn: ChoiceTurn
    # The asking of the router that led to it, and the last promoted one on the way here with this one.
    router: i64?
    credit: i64?

struct PromotedAsking:
    asking: i64
    proposal: i64
    saved: f64
    cost: f64
    # The one before it on the way.
    before: i64?

struct ChoiceStep:
    # The branches of the line are those of the step from `first` on, since a turn may be taken after its line has gone.
    line: mutable WaitingLine
    first: mutable usize
    offers: mutable darray[WaitingOffer]
    branches: mutable darray[ChoiceBranch]
    askings: mutable darray[ChoiceAsking]
    promoted: mutable darray[PromotedAsking]
    # The asking of the expert whose answer the step holds.
    held: mutable i64?

module ChoiceSteps:
    private:
        # Which expert of a branch is asked at a place, when one is moved before the others.
        def place_in_turn(first: i64?, place: i64) -> i64:
            forward: i64 = get first else return place
            place if place > forward else (forward if place == 0 else place - 1)

        # Adds offers to those of the step in the order of asking.
        def ranked(step: mutable ChoiceStep&, offers: view[WaitingOffer]) -> void can[Memory.Allocate, Memory.Release, Abort.Panic]:
            region scratch(4096):
                order: darray[i64] =
                    chances: darray[f64] = [offer.chance for offer in offers]
                    costs: darray[f64] = [offer.cost for offer in offers]
                    WaitingLines::ranked(chances[:], costs[:])
                added(step, offers, order[:])

        def added(step: mutable ChoiceStep&, offers: view[WaitingOffer], order: view[i64]) -> void can[Memory.Allocate, Abort.Panic]:
            step.offers.extend([offers[place] for place in order])

        # The expert to ask first, and the costs ahead that this saves.
        def promotion(chooser: i64, offers: view[WaitingOffer]) -> (promotion: EarlierAsking, saved: f64) error[ChoiceError] can[EarlierAskings, Memory.Allocate, Memory.Release, Abort.Panic]:
            return (EarlierAsking{place: null}, 0.0) if offers.len < 2
            region scratch(4096):
                saved: mutable darray[f64] = [0.0 for _ in offers]
                promotion: EarlierAsking = |saved|
                    worths: darray[f64] = worth_first(offers, saved[:])
                    try EarlierAskings.among(chooser, offers, worths[:])
                return (promotion, saved[get promotion.place else 0])

        # What each expert is worth asked first, and the costs ahead that this saves.
        def worth_first(offers: view[WaitingOffer], saved: mutable view[f64]) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            rows: mutable darray[f64] = [0.0 for _ in 0..<(5 * offers.len)]
            _ = |rows, saved|
                chances: darray[f64] = [offer.chance for offer in offers]
                costs: darray[f64] = [offer.cost for offer in offers]
                WaitingLines::out_of_turn(chances[:], costs[:], rows[:], saved)
            [rows[5 * place] for place in 0..<offers.len]

        # Lets the experts of a branch wait, whose offers the step has.
        def entered(step: mutable ChoiceStep&, branch: ChoiceBranch) -> void can[Memory.Allocate, Memory.Release, Abort.Panic]:
            region scratch(4096):
                waiting: darray[WaitingOffer] = [step.offers[branch.first.i64() + place_in_turn(branch.promotion.place, place.i64())] for place in 0..<(branch.limit if branch.limit < branch.count else branch.count)]
                _ = WaitingLines::led(&step.line, branch.chance, branch.situation, waiting[:], branch.promotion.place != null)
            opened(step, branch)

        def opened(step: mutable ChoiceStep&, branch: ChoiceBranch) -> void can[Memory.Allocate]:
            step.branches.push(branch)

        # Weighs a branch anew, now that another has spent from the allowance while it waited.
        def again(step: mutable ChoiceStep&, branch: ChoiceBranch) -> void error[ChoiceError] can[EarlierAskings, Memory.Allocate, Memory.Release, Abort.Panic]:
            promotion, saved = try promotion(branch.chooser, step.offers[branch.first:branch.first + branch.count])
            entered(step, ChoiceBranch{chooser: branch.chooser, situation: branch.situation, chance: branch.chance, limit: branch.limit, router: branch.router, first: branch.first, count: branch.count, promotion: promotion, saved: saved})

        # How likely a router is that leads on, 1 for the first of a step.
        def chance_of(askings: view[ChoiceAsking], router: i64?) -> f64 can[Abort.Panic]:
            askings[asking].turn.chance if router is asking else 1.0

        def turn_of(number: i64, branch: ChoiceBranch, offers: view[WaitingOffer], turn: OfferTurn) -> ChoiceTurn can[Abort.Panic]:
            offer: i64 = branch.first.i64() + place_in_turn(branch.promotion.place, turn.place)
            ChoiceTurn{branch: number, offer: offer, expert: offers[offer].name, chance: turn.chance, promoted: turn.check}

        # The last promoted asking on the way to a router and with it.
        def credit_before(askings: view[ChoiceAsking], router: i64?) -> i64? can[Abort.Panic]:
            askings[asking].credit if router is asking else null

        # The last promoted asking on the way to an expert, itself among them where it is asked before others by a proposal.
        def credit_of(step: mutable ChoiceStep&, turn: ChoiceTurn, branch: ChoiceBranch) -> i64? can[Memory.Allocate, Abort.Panic]:
            return credit_before(step.askings[:], branch.router) if not turn.promoted or (get branch.promotion.place else 0) == 0
            step.promoted.push(PromotedAsking{asking: step.askings.count.i64(), proposal: branch.promotion.proposal, saved: branch.saved, cost: step.offers[turn.offer].cost, before: credit_before(step.askings[:], branch.router)})
            step.promoted.count.i64() - 1

        # Whether an asking that was promoted is on the way that ends with `credit`.
        def on_the_way(promoted: view[PromotedAsking], credit: i64?, place: i64) -> bool can[Abort.Panic]:
            while way > place |way: i64 = get credit else -1| -> way == place:
                way <- get promoted[way].before else -1

    public:
        def empty() -> ChoiceStep can[Memory.Allocate]:
            ChoiceStep{line: WaitingLines::empty(), first: 0, offers: [], branches: [], askings: [], promoted: [], held: null}

        # Begins another step. The arrays keep their room.
        def begun(step: mutable ChoiceStep&) -> void can[Abort.Panic]:
            step.offers.clear()
            step.branches.clear()
            step.askings.clear()
            step.promoted.clear()
            step.held <- null
            restarted(step)

        # Goes through the experts again: nothing waits, and none counts as asked in a situation.
        def restarted(step: mutable ChoiceStep&) -> void can[Abort.Panic]:
            WaitingLines::cleared(&step.line)
            step.first <- step.branches.count

        # Lets at most `limit` experts of a chooser wait, given as they come: the first of a step, or those that a router
        # leads to that was asked.
        def led(step: mutable ChoiceStep&, chooser: i64, situation: i64, offers: view[WaitingOffer], limit: usize, router: i64?) -> void error[ChoiceError] can[EarlierAskings, Memory.Allocate, Memory.Release, Abort.Panic]:
            requires (get router else 0) < step.askings.count.i64() or router == null
            first: usize = step.offers.count
            ranked(step, offers)
            promotion, saved = try promotion(chooser, step.offers[first:first + offers.len])
            entered(step, ChoiceBranch{chooser: chooser, situation: situation, chance: chance_of(step.askings[:], router), limit: limit, router: router, first: first, count: offers.len, promotion: promotion, saved: saved})

        # The expert to ask next, or null where none waits.
        def following(step: mutable ChoiceStep&) -> ChoiceTurn? error[ChoiceError] can[EarlierAskings, Memory.Allocate, Memory.Release, Abort.Panic]:
            while true |step|:
                turn: OfferTurn = WaitingLines::following(&step.line)
                return null if turn.branch < 0
                branch: i64 = step.first.i64() + turn.branch
                if turn.check and not try EarlierAskings.covers(step.branches[branch].promotion.proposal):
                    try again(step, step.branches[branch])
                elif not turn.check or WaitingLines::taken(&step.line, turn.branch):
                    return turn_of(branch, step.branches[branch], step.offers[:], turn)
            null

        # Asks the expert that was next, and gives the number of the asking. What a promotion gives up is taken now.
        def asked(step: mutable ChoiceStep&, turn: ChoiceTurn) -> i64 error[ChoiceError] can[EarlierAskings, Memory.Allocate, Abort.Panic]:
            requires turn.branch >= 0 and turn.branch < step.branches.count.i64()
            if turn.promoted:
                try EarlierAskings.committed(step.branches[turn.branch].promotion.proposal)
            _ = |step|
                credit: i64? = credit_of(step, turn, step.branches[turn.branch])
                step.askings.push(ChoiceAsking{turn: turn, router: step.branches[turn.branch].router, credit: credit})
            step.askings.count.i64() - 1

        # Asks the next expert at once, and gives the number of the asking, or null where none waits.
        def asked_next(step: mutable ChoiceStep&) -> i64? error[ChoiceError] can[EarlierAskings, Memory.Allocate, Memory.Release, Abort.Panic]:
            turn: ChoiceTurn = get (try following(step)) else return null
            try asked(step, turn)

        # The step holds the answer of an expert that was asked.
        def answered(step: mutable ChoiceStep&, asking: i64) -> void:
            requires asking >= 0 and asking < step.askings.count.i64()
            step.held <- asking

        # The step was paid a share from 0 to 1. `used` tells whether the answer that it holds was put out.
        def judged(step: ChoiceStep&, paid: f64, used: bool) -> void error[ChoiceError] can[EarlierAskings, Abort.Panic]:
            credit: i64? = step.askings[held].credit if step.held is held else null
            for place, promoted in step.promoted.enumerate():
                try EarlierAskings.paid(promoted.proposal, paid if used and on_the_way(step.promoted[:], credit, place.i64()) else 0.0, promoted.saved, promoted.cost)
