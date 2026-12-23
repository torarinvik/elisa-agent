"""
How far parts are believed in a case that shows signs (THEORY §82.16–82.19, §82.21).

A part's share is its credit drawn towards its start. A sign multiplies it by a factor between two: that of a sign that
leans, by how much oftener the sign stands with the part than at all, raised to how much it decides in the slot, and
that of a sign that holds one part of the slot in every case showing it, mixed by the chance that it holds.
"""
include "./ledger.elisa.inc"
include "../credit/sums.elisa.inc"

extern pow(base: f64, exponent: f64) -> f64
extern exp(value: f64) -> f64
extern log(value: f64) -> f64

struct SignRule:
    rounds: i64
    # The most rounds, and how far shares may still move for the sharing to be over.
    most: i64
    settled: f64
    # What a part is left with by a case in which it was proposed and failed.
    unseen: f64
    # The chance before any case that a sign holds a part of a slot, or whether that is the share found to hold one.
    prior: f64
    fitted: bool
    # On how many cases a hold or a further round is judged at most.
    sample: i64

# Numbers of parts said of each case in turn.
struct SaidRows:
    parts: mutable NumberRows
    values: mutable darray[f64]

# What the right ways made likelier: a log for each pair, and which have one, by key in the order in which they got it.
struct SignLogs:
    values: mutable darray[f64]
    held: mutable darray[bool]
    keys: mutable darray[i64]
    first: mutable darray[i64]
    last: mutable darray[i64]
    next: mutable darray[i64]

# What a round of sharing credit leaves behind.
struct SignCredit:
    parts: mutable darray[f64]
    # The parts credited, in order.
    order: mutable darray[i64]
    credited: mutable darray[bool]
    slots: mutable darray[f64]
    # The credit of each pair of a part and a sign.
    pairs: mutable darray[f64]
    logs: mutable SignLogs
    counted: mutable darray[f64]
    contexts: mutable darray[f64]
    pieces: mutable darray[f64]
    every_piece: mutable f64
    prior: mutable f64
    # What each case itself said for its parts, and the shares of parts counted under a context.
    own: mutable SaidRows
    within: mutable SaidRows

# What follows from the credit and the counts.
struct SignFactors:
    shares: mutable darray[f64]
    rooms: mutable darray[f64]
    decided: mutable darray[f64]
    # For each key the greatest log of its parts, and the sum of what these foretold.
    tops: mutable darray[f64]
    wholes: mutable darray[f64]
    # For each pair what it foretold, the factor of a sign that leans, and the whole factor.
    terms: mutable darray[f64]
    leans: mutable darray[f64]
    factors: mutable darray[f64]

struct SignState:
    credit: mutable SignCredit
    factors: mutable SignFactors

module Dense:
    public:
        def at(values: view[f64], place: i64) -> f64 can[Abort.Panic]:
            values[place] if place < values.len.i64() else 0.0

        def fill[T](values: mutable darray[T]&, count: usize, value: T) -> void can[Memory.Allocate, Abort.Panic]:
            values.resize(0)
            grow(values, count, value)

        def grow[T](values: mutable darray[T]&, count: usize, value: T) -> void can[Memory.Allocate]:
            while values.count < count |values|:
                values.push(value)

        # Leaves out what a table holds from a place on.
        def cut[T](values: mutable darray[T]&, count: usize) -> void can[Memory.Allocate, Abort.Panic]:
            values.resize(count) if values.count > count

        # A number kept within what the exponential can take.
        def bounded(value: f64) -> f64:
            -700.0 if value < -700.0 else 700.0 if value > 700.0 else value

module Signing:
    public:
        def no_state(prior: f64) -> SignState can[Memory.Allocate]:
            SignState{credit: SignCredit{parts: [], order: [], credited: [], slots: [], pairs: [], logs: SignLogs{values: [], held: [], keys: [], first: [], last: [], next: []}, counted: [], contexts: [], pieces: [], every_piece: 0.0, prior: prior, own: SaidRows{parts: Rows::empty(), values: []}, within: SaidRows{parts: Rows::empty(), values: []}}, factors: SignFactors{shares: [], rooms: [], decided: [], tops: [], wholes: [], terms: [], leans: [], factors: []}}

        # What a part is believed before any credit: the product of its pieces' shares, or an equal share with the parts of
        # its slot and one not yet seen.
        def start(credit: SignCredit&, ledger: SignLedger&, names: SignNames&, hold: f64, part: i64) -> f64 can[Abort.Panic]:
            return 1.0 / (Ledgers::kinds(ledger, names.slots[part]) + 1).f64() if Rows::size(&names.pieces, part) == 0
            for piece in Rows::row(&names.pieces, part) |belief: f64 = 1.0| -> belief:
                belief <- belief * ((Dense::at(credit.pieces[:], piece) + hold * names.firsts[piece]) / (credit.every_piece + hold))

        # A part's belief by its credit alone.
        def share(credit: SignCredit&, ledger: SignLedger&, names: SignNames&, hold: f64, part: i64) -> f64 can[Abort.Panic]:
            (Dense::at(credit.parts[:], part) + hold * start(credit, ledger, names, hold, part)) / (Dense::at(credit.slots[:], names.slots[part]) + hold)

        # What a slot leaves for a part not yet seen.
        def unmet(credit: SignCredit&, ledger: SignLedger&, hold: f64, slot: i64) -> f64 can[Abort.Panic]:
            hold / ((Ledgers::kinds(ledger, slot) + 1).f64() * (Dense::at(credit.slots[:], slot) + hold))

        # The shares of a slot's parts and of one not yet seen.
        def room(state: SignState&, ledger: SignLedger&, hold: f64, slot: i64) -> f64 can[Abort.Panic]:
            state.factors.rooms[slot] if slot < state.factors.rooms.count.i64() else unmet(&state.credit, ledger, hold, slot)

        # The factor of a sign that only leans, for a part credited `credited` in the cases that show it.
        def leaning(credit: SignCredit&, ledger: SignLedger&, hold: f64, part: i64, sign: i64, decided: f64, credited: f64) -> f64 can[Abort.Panic]:
            return 1.0 if decided <= 0.0
            often: f64 = Ledgers::shown(ledger, sign).f64() / ledger.cases.count.f64()
            pow((credited + hold * often) / ((Dense::at(credit.parts[:], part) + hold) * often), decided)

        # The chance that a sign holds one part of a slot, by the greatest log and the sum of what its parts foretold.
        def holding(prior: f64, top: f64, whole: f64) -> f64:
            1.0 / (1.0 + (1.0 - prior) / prior * exp(Dense::bounded(-top)) / whole)

        # Mixes the two factors of a sign, for a part with a share of its slot of which the sign foretold `mine`.
        def mixed(prior: f64, lean: f64, share: f64, top: f64, whole: f64, mine: f64) -> f64:
            chance: f64 = holding(prior, top, whole)
            room: f64 = share * whole
            (1.0 - chance) * lean + (chance * (mine if mine > 0.0 else 0.0) / room if room > 0.0 else 0.0)

        # The log of how much likelier a pair's part made the answers; a case in which it failed all but ends it.
        def foretold(state: SignState&, ledger: SignLedger&, unseen: f64, pair: i64) -> f64 can[Abort.Panic]:
            Dense::at(state.credit.logs.values[:], pair) + (ledger.pairs.offered[pair] - ledger.pairs.gave[pair]).f64() * log(unseen)

        # What a pair foretold times its part's share, over the greatest of its key.
        def term(state: SignState&, ledger: SignLedger&, names: SignNames&, rule: SignRule&, hold: f64, pair: i64) -> f64 can[Abort.Panic]:
            return state.factors.terms[pair] if state.credit.logs.held[pair]
            return 0.0 if ledger.pairs.offered[pair] == 0
            part: i64 = ledger.pairs.parts[pair]
            share_of(state, ledger, names, hold, part) * exp(Dense::bounded(foretold(state, ledger, rule.unseen, pair) - state.factors.tops[ledger.pairs.keys[pair]]))

        # A part's share of its slot.
        def share_of(state: SignState&, ledger: SignLedger&, names: SignNames&, hold: f64, part: i64) -> f64 can[Abort.Panic]:
            believed_share(state, ledger, names, hold, part) / room(state, ledger, hold, names.slots[part])

        def believed_share(state: SignState&, ledger: SignLedger&, names: SignNames&, hold: f64, part: i64) -> f64 can[Abort.Panic]:
            state.factors.shares[part] if part < state.factors.shares.count.i64() else share(&state.credit, ledger, names, hold, part)

        # A sign's factor for a part, whether or not any case has them together.
        def factor(state: SignState&, ledger: SignLedger&, names: SignNames&, rule: SignRule&, hold: f64, part: i64, sign: i64) -> f64 can[Abort.Panic]:
            _ =
                pair: i64 = Ledgers::pair(ledger, part, sign)
                return state.factors.factors[pair] if pair >= 0
            key: i64 = Ledgers::key(ledger, names.slots[part], sign)
            lean: f64 = leaning(&state.credit, ledger, hold, part, sign, state.factors.decided[key] if key >= 0 else 0.0, 0.0)
            return (1.0 - state.credit.prior) * lean + state.credit.prior if key < 0 or state.credit.logs.first[key] < 0 or Ledgers::shown(ledger, sign) < 1 or state.factors.wholes[key] <= 0.0
            mixed(state.credit.prior, lean, share_of(state, ledger, names, hold, part), state.factors.tops[key], state.factors.wholes[key], 0.0)

        # How much of a context's cases a part was right in, less the share of one case.
        def under_context(state: SignState&, ledger: SignLedger&, names: SignNames&, hold: f64, part: i64, mine: f64) -> f64 can[Abort.Panic]:
            (Dense::at(state.credit.counted[:], part) - mine + hold * start(&state.credit, ledger, names, hold, part)) / (Dense::at(state.credit.contexts[:], names.contexts[part]) - mine + hold)

        # The belief in a part in a case showing some signs.
        def belief(state: SignState&, ledger: SignLedger&, names: SignNames&, rule: SignRule&, hold: f64, part: i64, signs: view[i64]) -> f64 can[Abort.Panic]:
            return under_context(state, ledger, names, hold, part, 0.0) if ledger.contexts and names.contexts[part] >= 0
            for sign in signs |belief: f64 = believed_share(state, ledger, names, hold, part)| -> belief:
                belief <- belief * factor(state, ledger, names, rule, hold, part, sign) if Ledgers::shown(ledger, sign) > 0 else belief

        # The sum of the beliefs in a slot's parts and what is left for one not yet seen.
        def total(state: SignState&, ledger: SignLedger&, names: SignNames&, rule: SignRule&, hold: f64, slot: i64, signs: view[i64]) -> f64 can[Memory.Allocate, Abort.Panic]:
            beliefs: darray[f64] = [belief(state, ledger, names, rule, hold, part, signs) for part in Rows::row(&ledger.kinds.rows, slot)]
            Sums::compensated(beliefs[:]) + unmet(&state.credit, ledger, hold, slot)

module Deriving:
    private:
        # The shares of a slot's parts and of one not yet seen.
        def slot_room(state: SignState&, ledger: SignLedger&, hold: f64, slot: i64) -> f64 can[Memory.Allocate, Abort.Panic]:
            shares: darray[f64] = [state.factors.shares[part] for part in Rows::row(&ledger.kinds.rows, slot)]
            Sums::compensated(shares[:]) + Signing::unmet(&state.credit, ledger, hold, slot)

        # How much each sign settles each slot: one less the spread of the slot's parts over the cases that show it, as a
        # share of the greatest there could be, and less while few such cases were met.
        def decide(state: SignState&, ledger: SignLedger&, hold: f64, key: i64) -> f64 can[Memory.Allocate, Abort.Panic]:
            shares: darray[f64] = [state.credit.pairs[pair] for pair in Rows::row(&ledger.keys.rows, key) if state.credit.pairs[pair] != 0.0]
            settled(shares[:], Ledgers::kinds(ledger, ledger.keys.slots[key]), hold)

        def settled(shares: view[f64], kinds: i64, hold: f64) -> f64 can[Memory.Allocate, Abort.Panic]:
            total: f64 = Sums::compensated(shares)
            return 0.0 if not (total > 0.0) or kinds < 2
            spread: f64 =
                each: darray[f64] = [share / total * log(share / total) if share / total > 0.0 else 0.0 for share in shares]
                -Sums::compensated(each[:]) / log(kinds.f64())
            (1.0 - spread if 1.0 - spread > 0.0 else 0.0) * total / (total + hold)

        # What the parts of a slot foretold of the cases that show a sign, each times its share.
        def hold_key(state: mutable SignState&, ledger: SignLedger&, names: SignNames&, rule: SignRule&, hold: f64, key: i64) -> void can[Memory.Allocate, Abort.Panic]:
            state.factors.tops[key] <-
                while pair >= 0 |pair: i64 = state.credit.logs.first[key], top: f64 = 0.0, some: bool = false| -> top:
                    top <-
                        at: f64 = Signing::foretold(state, ledger, rule.unseen, pair)
                        at if not some or at > top else top
                    some <- true
                    pair <- state.credit.logs.next[pair]
            while pair >= 0 |state, pair: i64 = state.credit.logs.first[key]|:
                state.factors.terms[pair] <-
                    above: f64 = Signing::foretold(state, ledger, rule.unseen, pair) - state.factors.tops[key]
                    Signing::share_of(state, ledger, names, hold, ledger.pairs.parts[pair]) * exp(above if above > -700.0 else -700.0)
                pair <- state.credit.logs.next[pair]
            state.factors.wholes[key] <- whole(state, key)

        # The sum of the terms of a key.
        def whole(state: SignState&, key: i64) -> f64 can[Memory.Allocate, Abort.Panic]:
            terms: darray[f64] =
                while pair >= 0 |terms: darray[f64] = [], pair: i64 = state.credit.logs.first[key]| -> terms:
                    terms.push(state.factors.terms[pair])
                    pair <- state.credit.logs.next[pair]
            Sums::compensated(terms[:])

        def factor(state: SignState&, ledger: SignLedger&, names: SignNames&, rule: SignRule&, hold: f64, pair: i64) -> f64 can[Abort.Panic]:
            part, key = (ledger.pairs.parts[pair], ledger.pairs.keys[pair])
            return (1.0 - state.credit.prior) * state.factors.leans[pair] + state.credit.prior if state.credit.logs.first[key] < 0 or state.factors.wholes[key] <= 0.0
            Signing::mixed(state.credit.prior, state.factors.leans[pair], Signing::share_of(state, ledger, names, hold, part), state.factors.tops[key], state.factors.wholes[key], Signing::term(state, ledger, names, rule, hold, pair))

    public:
        # Makes room for the parts, slots and pairs counted since the credit was shared.
        def widen(credit: mutable SignCredit&, ledger: SignLedger&, names: SignNames&) -> void can[Memory.Allocate, Abort.Panic]:
            Dense::grow(&credit.parts, names.slots.count, 0.0)
            Dense::grow(&credit.credited, names.slots.count, false)
            Dense::grow(&credit.slots, names.slot_count.usize(), 0.0)
            Dense::grow(&credit.pairs, ledger.pairs.parts.count, 0.0)
            Dense::grow(&credit.logs.values, ledger.pairs.parts.count, 0.0)
            Dense::grow(&credit.logs.held, ledger.pairs.parts.count, false)
            Dense::grow(&credit.logs.next, ledger.pairs.parts.count, -1)
            Dense::grow(&credit.logs.first, ledger.keys.slots.count, -1)
            Dense::grow(&credit.logs.last, ledger.keys.slots.count, -1)
            Dense::grow(&credit.counted, names.slots.count, 0.0)
            Dense::grow(&credit.contexts, names.context_count.usize(), 0.0)
            Dense::grow(&credit.pieces, names.firsts.count, 0.0)

        # Finds the shares and what each sign holds.
        def derive_shares(state: mutable SignState&, ledger: SignLedger&, names: SignNames&, rule: SignRule&, hold: f64) -> void can[Memory.Allocate, Abort.Panic]:
            Dense::fill(&state.factors.shares, 0, 0.0)
            for part in 0..<names.slots.count.i64() |state|:
                state.factors.shares.push(Signing::share(&state.credit, ledger, names, hold, part))
            Dense::fill(&state.factors.rooms, 0, 0.0)
            for slot in 0..<ledger.kinds.counts.count.i64() |state|:
                state.factors.rooms.push(slot_room(state, ledger, hold, slot))
            Dense::fill(&state.factors.decided, 0, 0.0)
            for key in 0..<ledger.keys.slots.count.i64() |state|:
                state.factors.decided.push(decide(state, ledger, hold, key))
            Dense::fill(&state.factors.leans, 0, 0.0)
            for pair, part in ledger.pairs.parts.enumerate() |state|:
                state.factors.leans.push(Signing::leaning(&state.credit, ledger, hold, part, ledger.keys.signs[ledger.pairs.keys[pair]], state.factors.decided[ledger.pairs.keys[pair]], state.credit.pairs[pair]))
            Dense::fill(&state.factors.tops, ledger.keys.slots.count, 0.0)
            Dense::fill(&state.factors.wholes, ledger.keys.slots.count, 0.0)
            Dense::fill(&state.factors.terms, ledger.pairs.parts.count, 0.0)
            for place in 0..<state.credit.logs.keys.count |state|:
                hold_key(state, ledger, names, rule, hold, state.credit.logs.keys[place])

        # Finds the factor of each pair, once the chance that a sign holds is known.
        def derive_factors(state: mutable SignState&, ledger: SignLedger&, names: SignNames&, rule: SignRule&, hold: f64) -> void can[Memory.Allocate, Abort.Panic]:
            Dense::fill(&state.factors.factors, 0, 0.0)
            for pair in 0..<ledger.pairs.parts.count.i64() |state|:
                state.factors.factors.push(factor(state, ledger, names, rule, hold, pair))
