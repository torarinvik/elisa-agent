"""
Sharing the credit of cases anew among the ways that gave their answers (THEORY §82.9, §82.19, §82.21, §82.23).

A round reads the credit that the last one left and builds its own. Each case's unit of credit is shared by beliefs in
which signs only lean. What a part made likelier is then judged by beliefs in which signs also hold, without what the
case itself said, so that a hold is judged by beliefs that it has not shaped.
"""
include "./weighing.elisa.inc"

# A learner of some of the cases under one hold. The two states take turns in being the last round's.
struct SignMind:
    hold: mutable f64
    ledger: mutable SignLedger
    even: mutable SignState
    odd: mutable SignState
    turned: mutable bool

# Numbers of one case in a round, by part, by slot, by context, by key or by the place of a way.
struct SignScratch:
    leaning: mutable darray[f64]
    table: mutable darray[f64]
    credit: mutable darray[f64]
    weights: mutable darray[f64]
    # What the right ways were believed over each part, and the parts of which this is known, in order.
    likely: mutable darray[f64]
    known: mutable darray[bool]
    order: mutable darray[i64]
    # The parts counted under a context, in order, and their shares.
    mine: mutable darray[f64]
    counted: mutable darray[bool]
    placed: mutable darray[i64]
    contexts: mutable darray[f64]
    slots: mutable darray[f64]
    # What a case itself said of a part, and how much of each key's sum that is.
    lost: mutable darray[f64]
    said: mutable darray[bool]
    less: mutable darray[f64]

module SaidOf:
    public:
        def first(rows: SaidRows&, case: i64) -> i64 can[Abort.Panic]:
            Rows::start(&rows.parts, case)

        def end(rows: SaidRows&, case: i64) -> i64 can[Abort.Panic]:
            rows.parts.ends[case]

        # Whether anything was said of a case, which is false for one that is new.
        def known(rows: SaidRows&, case: i64) -> bool:
            case < rows.parts.ends.count.i64()

        def clear(rows: mutable SaidRows&) -> void can[Memory.Allocate, Abort.Panic]:
            Rows::clear(&rows.parts)
            rows.values.resize(0)

        def push(rows: mutable SaidRows&, part: i64, value: f64) -> void can[Memory.Allocate]:
            rows.parts.values.push(part)
            rows.values.push(value)

        def finish(rows: mutable SaidRows&) -> void can[Memory.Allocate]:
            rows.parts.ends.push(rows.parts.values.count.i64())

module Rounds:
    private:
        # Notes what a case itself said, to be left out of what its signs hold.
        def leave(scratch: mutable SignScratch&, state: SignState&, ledger: SignLedger&, case: i64, signs: view[i64]) -> void can[Abort.Panic]:
            return if not SaidOf::known(&state.credit.own, case)
            for at in SaidOf::first(&state.credit.own, case)..<SaidOf::end(&state.credit.own, case) |scratch|:
                part: i64 = state.credit.own.parts.values[at]
                scratch.said[part] <- true
                scratch.lost[part] <-
                    was: f64 = -state.credit.own.values[at]
                    1.0 - exp(was if was > -700.0 else -700.0)
                for sign in signs |scratch|:
                    pair: i64 = Ledgers::pair(ledger, part, sign)
                    continue if pair < 0 or not state.credit.logs.held[pair]
                    scratch.less[ledger.pairs.keys[pair]] <- scratch.less[ledger.pairs.keys[pair]] + state.factors.terms[pair] * scratch.lost[part]

        def forget(scratch: mutable SignScratch&, state: SignState&, ledger: SignLedger&, names: SignNames&, case: i64, signs: view[i64]) -> void can[Abort.Panic]:
            return if not SaidOf::known(&state.credit.own, case)
            for at in SaidOf::first(&state.credit.own, case)..<SaidOf::end(&state.credit.own, case) |scratch|:
                part: i64 = state.credit.own.parts.values[at]
                scratch.said[part] <- false
                for sign in signs |scratch|:
                    key: i64 = Ledgers::key(ledger, names.slots[part], sign)
                    continue if key < 0
                    scratch.less[key] <- 0.0

        # A pair's factor without what one case itself said.
        def without(state: SignState&, ledger: SignLedger&, names: SignNames&, rule: SignRule&, hold: f64, scratch: SignScratch&, pair: i64) -> f64 can[Abort.Panic]:
            part, key = (ledger.pairs.parts[pair], ledger.pairs.keys[pair])
            whole: f64 = state.factors.wholes[key] - scratch.less[key]
            return (1.0 - state.credit.prior) * state.factors.leans[pair] + state.credit.prior if Ledgers::shown(ledger, ledger.keys.signs[key]) < 2 or whole <= 0.0 or state.credit.logs.first[key] < 0
            mine: f64 = Signing::term(state, ledger, names, rule, hold, pair)
            Signing::mixed(state.credit.prior, state.factors.leans[pair], Signing::share_of(state, ledger, names, hold, part), state.factors.tops[key], whole, mine - state.factors.terms[pair] * scratch.lost[part] if scratch.said[part] and state.credit.logs.held[pair] else mine)

        # The share that a case has in the count of a part under a context.
        def own_share(state: SignState&, case: i64, part: i64) -> f64 can[Abort.Panic]:
            return 0.0 if not SaidOf::known(&state.credit.within, case)
            for at in SaidOf::first(&state.credit.within, case)..<SaidOf::end(&state.credit.within, case) |found: f64 = 0.0| -> found:
                return state.credit.within.values[at] if state.credit.within.parts.values[at] == part

        # Writes the beliefs in the parts that a case needs, once with signs that lean and once with signs that hold too.
        def believe(scratch: mutable SignScratch&, state: SignState&, ledger: SignLedger&, names: SignNames&, rule: SignRule&, hold: f64, case: i64, parts: view[i64], signs: view[i64]) -> void can[Abort.Panic]:
            for part in parts |scratch|:
                if ledger.contexts and names.contexts[part] >= 0:
                    scratch.table[part] <- Signing::under_context(state, ledger, names, hold, part, own_share(state, case, part))
                    scratch.leaning[part] <- scratch.table[part]
                    continue
                leaning, holding =
                    for sign in signs |leaning: f64 = state.factors.shares[part], holding: f64 = state.factors.shares[part]| -> (leaning, holding):
                        pair: i64 = Ledgers::pair(ledger, part, sign)
                        leaning <- leaning * state.factors.leans[pair]
                        holding <- holding * without(state, ledger, names, rule, hold, scratch, pair)
                scratch.leaning[part] <- leaning
                scratch.table[part] <- holding

        # Adds a right way's credit to its parts, and what it made of each of them likelier.
        def credit_way(next: mutable SignCredit&, scratch: mutable SignScratch&, ledger: SignLedger&, names: SignNames&, cases: SignCases&, way: i64, share: f64, behind: f64, signs: view[i64]) -> void can[Memory.Allocate, Abort.Panic]:
            for part in Rows::row(&cases.ways, way) |next, scratch|:
                next.order.push(part) if not next.credited[part]
                next.credited[part] <- true
                next.parts[part] <- next.parts[part] + share
                next.slots[names.slots[part]] <- next.slots[names.slots[part]] + share
                for sign in signs |next|:
                    pair: i64 = Ledgers::pair(ledger, part, sign)
                    next.pairs[pair] <- next.pairs[pair] + share
                continue if names.leads[part] and not (scratch.table[part] > 0.0)
                scratch.order.push(part) if not scratch.known[part]
                scratch.known[part] <- true
                scratch.likely[part] <- scratch.likely[part] + (behind / scratch.table[part] if names.leads[part] else Weighing::sure(cases, way, part, scratch.table[:]))

        # Shares each right way's credit within the contexts of its parts, and counts it there.
        def count_contexts(next: mutable SignCredit&, scratch: mutable SignScratch&, names: SignNames&, cases: SignCases&, case: i64) -> void can[Memory.Allocate, Abort.Panic]:
            _ = |scratch|
                first: i64 = SignCase::start(cases, case)
                for way in first..<cases.ends[case] |scratch|:
                    continue if not cases.right[way]
                    for part in Rows::row(&cases.ways, way) |scratch|:
                        continue if names.contexts[part] < 0
                        scratch.contexts[names.contexts[part]] <- scratch.contexts[names.contexts[part]] + scratch.credit[way - first]
                for way in first..<cases.ends[case] |scratch|:
                    continue if not cases.right[way]
                    for part in Rows::row(&cases.ways, way) |scratch|:
                        continue if names.contexts[part] < 0 or not (scratch.contexts[names.contexts[part]] > 0.0)
                        scratch.placed.push(part) if not scratch.counted[part]
                        scratch.counted[part] <- true
                        scratch.mine[part] <- scratch.mine[part] + scratch.credit[way - first] / scratch.contexts[names.contexts[part]]
            for part in scratch.placed |next|:
                next.counted[part] <- next.counted[part] + scratch.mine[part]
                next.contexts[names.contexts[part]] <- next.contexts[names.contexts[part]] + scratch.mine[part]
                SaidOf::push(&next.within, part, scratch.mine[part])

        # Adds to a pair's log.
        def add_log(logs: mutable SignLogs&, ledger: SignLedger&, pair: i64, at: f64) -> void can[Memory.Allocate, Abort.Panic]:
            logs.values[pair] <- logs.values[pair] + at
            return if logs.held[pair]
            logs.held[pair] <- true
            link(logs, ledger, pair)

        # Says for each part how much likelier it made the case's answer than its slot's shares did.
        def say(next: mutable SignCredit&, scratch: mutable SignScratch&, state: SignState&, ledger: SignLedger&, names: SignNames&, rule: SignRule&, hold: f64, signs: view[i64]) -> void can[Memory.Allocate, Abort.Panic]:
            for part in scratch.order |scratch|:
                continue if scratch.counted[part]
                scratch.slots[names.slots[part]] <- scratch.slots[names.slots[part]] + Signing::share_of(state, ledger, names, hold, part) * scratch.likely[part]
            for part in scratch.order |next|:
                continue if scratch.counted[part] or not (scratch.slots[names.slots[part]] > 0.0)
                at: f64 =
                    ratio: f64 = scratch.likely[part] / scratch.slots[names.slots[part]]
                    log(ratio if ratio > rule.unseen else rule.unseen)
                SaidOf::push(&next.own, part, at)
                for sign in signs |next|:
                    add_log(&next.logs, ledger, Ledgers::pair(ledger, part, sign), at)

        def clean(scratch: mutable SignScratch&, names: SignNames&, cases: SignCases&, case: i64) -> void can[Memory.Allocate, Abort.Panic]:
            for part in Rows::row(&cases.needed, case) |scratch|:
                scratch.likely[part] <- 0.0
                scratch.known[part] <- false
                scratch.mine[part] <- 0.0
                scratch.counted[part] <- false
                scratch.slots[names.slots[part]] <- 0.0
                if names.contexts[part] >= 0:
                    scratch.contexts[names.contexts[part]] <- 0.0
            scratch.order.resize(0)
            scratch.placed.resize(0)

        # Shares the credit of one case, `place` being its place among those counted.
        def share_case(next: mutable SignCredit&, scratch: mutable SignScratch&, state: SignState&, ledger: SignLedger&, names: SignNames&, cases: SignCases&, rule: SignRule&, hold: f64, place: i64) -> void can[Memory.Allocate, Abort.Panic]:
            case: i64 = ledger.cases[place]
            leave(scratch, state, ledger, place, Rows::row(&cases.signs, case))
            believe(scratch, state, ledger, names, rule, hold, place, Rows::row(&cases.needed, case), Rows::row(&cases.signs, case))
            forget(scratch, state, ledger, names, place, Rows::row(&cases.signs, case))
            Weighing::weigh(cases, case, scratch.leaning[:], true, &scratch.credit)
            Weighing::weigh(cases, case, scratch.table[:], true, &scratch.weights)
            _ = |next, scratch|
                first: i64 = SignCase::start(cases, case)
                whole: f64 = Weighing::on_right(cases, case, scratch.credit[:])
                return if not (whole > 0.0)
                for way in first..<cases.ends[case] |next, scratch|:
                    credit_way(next, scratch, ledger, names, cases, way, scratch.credit[way - first] / whole, scratch.weights[way - first], Rows::row(&cases.signs, case)) if cases.right[way]
            count_contexts(next, scratch, names, cases, case) if ledger.contexts
            say(next, scratch, state, ledger, names, rule, hold, Rows::row(&cases.signs, case))
            clean(scratch, names, cases, case)

        # The most that any part's share of its slot's credit moved.
        def moved(next: SignCredit&, last: SignCredit&, names: SignNames&, hold: f64) -> f64 can[Abort.Panic]:
            for part, given in next.parts.enumerate() |most: f64 = 0.0| -> most:
                most <-
                    by: f64 = (given - last.parts[part] if given >= last.parts[part] else last.parts[part] - given) / (next.slots[names.slots[part]] + hold) if next.credited[part] else last.parts[part] / (last.slots[names.slots[part]] + hold)
                    by if by > most else most

        def emptied(credit: mutable SignCredit&, ledger: SignLedger&, names: SignNames&) -> void can[Memory.Allocate, Abort.Panic]:
            credit.parts.resize(0)
            credit.order.resize(0)
            credit.credited.resize(0)
            credit.slots.resize(0)
            credit.pairs.resize(0)
            credit.logs.values.resize(0)
            credit.logs.held.resize(0)
            credit.logs.keys.resize(0)
            credit.logs.first.resize(0)
            credit.logs.last.resize(0)
            credit.logs.next.resize(0)
            credit.counted.resize(0)
            credit.contexts.resize(0)
            credit.pieces.resize(0)
            credit.every_piece <- 0.0
            SaidOf::clear(&credit.own)
            SaidOf::clear(&credit.within)
            Deriving::widen(credit, ledger, names)

        # Passes the credit of parts on to their pieces.
        def credit_pieces(credit: mutable SignCredit&, names: SignNames&) -> void can[Abort.Panic]:
            for place in 0..<credit.order.count |credit|:
                part: i64 = credit.order[place]
                for piece in Rows::row(&names.pieces, part) |credit|:
                    credit.pieces[piece] <- credit.pieces[piece] + credit.parts[part]
                    credit.every_piece <- credit.every_piece + credit.parts[part]

        # The share of signs found to hold one part of a slot, with one that does and one that does not added.
        def share_holding(state: SignState&, prior: f64) -> f64 can[Memory.Allocate, Abort.Panic]:
            chances: darray[f64] = [Signing::holding(prior, state.factors.tops[key], state.factors.wholes[key]) if state.factors.wholes[key] > 0.0 else prior for key in state.credit.logs.keys]
            (Sums::compensated(chances[:]) + 1.0) / (chances.count.f64() + 2.0)

        # Builds a state from the last.
        def share_all(next: mutable SignState&, scratch: mutable SignScratch&, last: SignState&, ledger: SignLedger&, names: SignNames&, cases: SignCases&, rule: SignRule&, hold: f64) -> f64 can[Memory.Allocate, Abort.Panic]:
            emptied(&next.credit, ledger, names)
            for place in 0..<ledger.cases.count.i64() |next, scratch|:
                share_case(&next.credit, scratch, last, ledger, names, cases, rule, hold, place) if SignCase::reached(cases, ledger.cases[place])
                SaidOf::finish(&next.credit.own)
                SaidOf::finish(&next.credit.within)
            credit_pieces(&next.credit, names)
            Deriving::derive_shares(next, ledger, names, rule, hold)
            next.credit.prior <- share_holding(next, last.credit.prior) if rule.fitted else last.credit.prior
            Deriving::derive_factors(next, ledger, names, rule, hold)
            moved(&next.credit, &last.credit, names, hold)

    public:
        # Puts a pair that got a log after those of its key.
        def link(logs: mutable SignLogs&, ledger: SignLedger&, pair: i64) -> void can[Memory.Allocate, Abort.Panic]:
            key: i64 = ledger.pairs.keys[pair]
            if logs.first[key] < 0:
                logs.first[key] <- pair
                logs.keys.push(key)
            else:
                logs.next[logs.last[key]] <- pair
            logs.last[key] <- pair

        def no_scratch() -> SignScratch can[Memory.Allocate]:
            SignScratch{leaning: [], table: [], credit: [], weights: [], likely: [], known: [], order: [], mine: [], counted: [], placed: [], contexts: [], slots: [], lost: [], said: [], less: []}

        def no_mind(hold: f64, prior: f64, contexts: bool) -> SignMind can[Memory.Allocate]:
            SignMind{hold: hold, ledger: Ledgers::empty(contexts), even: Signing::no_state(prior), odd: Signing::no_state(prior), turned: false}

        # Makes room for what was named or counted, and finds what follows from the last round under the counts now.
        def refresh(mind: mutable SignMind&, scratch: mutable SignScratch&, names: SignNames&, rule: SignRule&) -> void can[Memory.Allocate, Abort.Panic]:
            Dense::grow(&scratch.leaning, names.slots.count, 0.0)
            Dense::grow(&scratch.table, names.slots.count, 0.0)
            Dense::grow(&scratch.likely, names.slots.count, 0.0)
            Dense::grow(&scratch.known, names.slots.count, false)
            Dense::grow(&scratch.mine, names.slots.count, 0.0)
            Dense::grow(&scratch.counted, names.slots.count, false)
            Dense::grow(&scratch.lost, names.slots.count, 0.0)
            Dense::grow(&scratch.said, names.slots.count, false)
            Dense::grow(&scratch.contexts, names.context_count.usize(), 0.0)
            Dense::grow(&scratch.slots, names.slot_count.usize(), 0.0)
            Dense::grow(&scratch.less, mind.ledger.keys.slots.count, 0.0)
            Ledgers::list(&mind.ledger, names)
            if mind.turned:
                rederive(&mind.odd, &mind.ledger, names, rule, mind.hold)
            else:
                rederive(&mind.even, &mind.ledger, names, rule, mind.hold)

        def rederive(state: mutable SignState&, ledger: SignLedger&, names: SignNames&, rule: SignRule&, hold: f64) -> void can[Memory.Allocate, Abort.Panic]:
            Deriving::widen(&state.credit, ledger, names)
            Deriving::derive_shares(state, ledger, names, rule, hold)
            Deriving::derive_factors(state, ledger, names, rule, hold)

        # Shares every case's credit once more, and gives the most that any part's share moved.
        def turn(mind: mutable SignMind&, scratch: mutable SignScratch&, names: SignNames&, cases: SignCases&, rule: SignRule&) -> f64 can[Memory.Allocate, Abort.Panic]:
            mind.turned <- not mind.turned
            if mind.turned:
                share_all(&mind.odd, scratch, &mind.even, &mind.ledger, names, cases, rule, mind.hold)
            else:
                share_all(&mind.even, scratch, &mind.odd, &mind.ledger, names, cases, rule, mind.hold)

        # What the last round kept left behind.
        def state[@storage](mind: SignMind& @storage) -> SignState& @storage:
            if mind.turned:
                &mind.odd
            else:
                &mind.even
