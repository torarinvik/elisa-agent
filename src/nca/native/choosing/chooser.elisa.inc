"""
Which experts to ask at one step, and in what order (THEORY §83, §84, §87.5): the likeliest for its cost first, those
that routers lead to among them, and at times one out of its turn, within the allowance. Experts and situations are the
host's numbers. The host asks each expert that is next, says what came of it, and at the end what the step was paid.
"""
include "./keys.elisa.inc"
include "./allowances.elisa.inc"
include "./choices.elisa.inc"
include "./tallies.elisa.inc"

struct ChooserTerms:
    # How long a look lasts, for the doubt that rises with the time since an expert was last asked.
    lasting: f64
    # The steps to come over which what an expert is found worth counts.
    opportunities: f64
    # Whether an expert may be asked out of its turn.
    explores: bool

# What asking an expert before the others gives up, by the estimates, and each signal's part in it.
struct ForwardTurn:
    worth: f64
    gap: f64
    shares: f64[ChooserPromotions::DoubtSignals]

# What a chooser remembers of experts and of asking out of turn, and the proposals of the step.
struct ChooserBooks:
    terms: ChooserTerms
    allowance: mutable AllowanceBook
    pay: mutable PayBook
    looks: mutable LookBook
    proposals: mutable darray[ForwardTurn]

# The chooser's memory gives nothing back while the chooser lasts, so that the arrays of a step are filled again at the next, and
# what a call makes on the way is in a region of the call.
struct StepChooser:
    keys: mutable KeyBook
    books: mutable ChooserBooks
    step: mutable ChoiceStep

module ChooserPromotions:
    public:
        # The signals of doubt: how seldom, and how long ago, an expert was asked.
        const DoubtSignals: usize = 2

    private:
        # How far each signal doubts what is known of each expert.
        def doubts(books: ChooserBooks&, offers: view[WaitingOffer]) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            for offer in offers |signals: darray[f64] = []| -> signals:
                signals.extend([LookBooks::seldom(&books.looks, offer.name),
                                LookBooks::stale(&books.looks, offer.name, books.terms.lasting)])

        def shares_of(choice: ActionChoice&) -> f64[DoubtSignals] can[Abort.Panic]:
            for place, share in choice.shares.enumerate() |shares: f64[DoubtSignals] = []| -> shares:
                shares[place] <- share

        # Keeps what a proposal gives up, until the step ends.
        def kept(books: mutable ChooserBooks&, choice: ActionChoice&) -> void can[Memory.Allocate, Abort.Panic]:
            return if choice.place < 0
            books.proposals.push(ForwardTurn{worth: choice.worth, gap: choice.gap, shares: shares_of(choice)})

        # The place of the expert to ask first, or -1.
        def forward(books: mutable ChooserBooks&, worths: view[f64], offers: view[WaitingOffer]) -> i64 can[Memory.Allocate, Memory.Release, Abort.Panic]:
            region scratch(4096):
                choice: ActionChoice = |books|
                    actions: darray[ActionOffer] = [ActionOffer{usefulness: worth, knowledge: 0.0, cost: 0.0, risk: 0.0, harm: 0.0} for worth in worths]
                    signals: darray[f64] = doubts(books, offers)
                    Allowances::proposed(&books.allowance, actions[:], signals[:], books.terms.opportunities, 1.0)
                kept(books, &choice)
                return choice.place

    public:
        # Which expert to ask first, by what each is worth so.
        def among(books: mutable ChooserBooks&, worths: view[f64], offers: view[WaitingOffer]) -> Promotion can[Memory.Allocate, Memory.Release, Abort.Panic]:
            place: i64 = forward(books, worths, offers) if books.terms.explores else -1
            Promotion{place: place, proposal: books.proposals.count.i64() - 1} if place >= 0 else Promotion{place: null}

        def paid(books: mutable ChooserBooks&, proposal: i64, share: f64, saved: f64, cost: f64) -> void can[Abort.Panic]:
            payment: f64 = PayBooks::found_worth(&books.pay, share, saved, cost, books.terms.opportunities)
            forward: ForwardTurn = books.proposals[proposal]
            Allowances::paid(&books.allowance, forward.gap, forward.worth, forward.shares[:], payment)

handler static PromotedByBooks(books: mutable ChooserBooks&) for Promotions:
    def among(chooser: i64, offers: view[WaitingOffer], worths: view[f64]) -> Promotion error[ChoiceError]:
        ChooserPromotions::among(books, worths, offers)

    def covers(proposal: i64) -> bool error[ChoiceError]:
        Allowances::covers(&books.allowance, books.proposals[proposal].gap)

    def committed(proposal: i64) -> void error[ChoiceError]:
        Allowances::committed(&books.allowance, books.proposals[proposal].gap)

    def paid(proposal: i64, share: f64, saved: f64, cost: f64) -> void error[ChoiceError]:
        ChooserPromotions::paid(books, proposal, share, saved, cost)

module StepChoosers:
    public:
        def empty(terms: ChooserTerms, sharpness: f64, allowance: AllowanceTerms, start: f64, trust: f64) -> StepChooser can[Memory.Allocate]:
            StepChooser{keys: KeyBooks::empty(sharpness), books: ChooserBooks{terms: terms, allowance: Allowances::empty(allowance, start, trust, ChooserPromotions::DoubtSignals), pay: PayBooks::empty(), looks: LookBooks::empty(), proposals: []}, step: ChoiceSteps::empty()}

        # Begin a step: nothing waits and nothing is held.
        def begun(chooser: mutable StepChooser&) -> void can[Abort.Panic]:
            ChoiceSteps::begun(&chooser.step)
            chooser.books.proposals.clear()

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
                offers: darray[WaitingOffer] =
                    likely: darray[f64] = chances(chooser, experts, description)
                    [WaitingOffer{name: expert, chance: likely[place], cost: costs[place]} for place, expert in experts.enumerate()]
                led(&chooser.books, &chooser.step, situation, offers[:], limit)

        # The expert to ask now, which counts as asked, or null where none waits.
        def following(chooser: mutable StepChooser&) -> ChoiceAsking? can[Memory.Allocate, Memory.Release, Abort.Panic]:
            region scratch(4096):
                asking: i64 = asked_next(&chooser.books, &chooser.step)
                return null if asking < 0
                LookBooks::noted(&chooser.books.looks, chooser.step.askings[asking].turn.expert)
                return chooser.step.askings[asking]

        # The expert asked last holds an answer. Gives how far it is believed, 1 where none was asked.
        def answered(chooser: mutable StepChooser&) -> f64 can[Abort.Panic]:
            return 1.0 if chooser.step.askings.count == 0
            asking: i64 = chooser.step.askings.count.i64() - 1
            ChoiceSteps::answered(&chooser.step, asking)
            PayBooks::belief(&chooser.books.pay, chooser.step.askings[asking].turn.expert)

        # The step was paid a share from nought to one, for the held expert's answer where OUT. Gives that expert, or -1.
        def judged(chooser: mutable StepChooser&, paid: f64, out: bool) -> i64 can[Memory.Allocate, Abort.Panic]:
            requires paid >= 0.0 and paid <= 1.0
            settled(&chooser.books, &chooser.step, paid, out)
            if out:
                PayBooks::judged(&chooser.books.pay, paid)
            asking: i64 = get chooser.step.held else return -1
            return -1 if not out
            PayBooks::noted(&chooser.books.pay, chooser.step.askings[asking].turn.expert, paid)
            chooser.step.askings[asking].turn.expert

    private:
        # The books refuse nothing, so that these never fail.
        def led(books: mutable ChooserBooks&, step: mutable ChoiceStep&, situation: i64, offers: view[WaitingOffer], limit: usize) -> void can[Memory.Allocate, Memory.Release, Abort.Panic]:
            can Promotions with PromotedByBooks(books):
                catch ChoiceSteps::led(step, 0, situation, offers, limit, step.askings.count.i64() - 1 if step.askings.count > 0 else null):
                    _: return
                    error _: return

        def asked_next(books: mutable ChooserBooks&, step: mutable ChoiceStep&) -> i64 can[Memory.Allocate, Memory.Release, Abort.Panic]:
            can Promotions with PromotedByBooks(books):
                catch ChoiceSteps::asked_next(step):
                    asking: return get asking else -1
                    error _: return -1

        def settled(books: mutable ChooserBooks&, step: ChoiceStep&, paid: f64, out: bool) -> void can[Abort.Panic]:
            can Promotions with PromotedByBooks(books):
                catch ChoiceSteps::judged(step, paid, out):
                    _: return
                    error _: return
