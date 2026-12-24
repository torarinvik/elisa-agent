"""
A learner of which ways of answering go with which signs (THEORY §82.16–82.23).

New cases have their credit shared a set number of times. Where shares still move, further rounds are kept while the
answers held are foretold better for them (§82.23). Of several holds the middle one is kept unless another clearly
foretells cases set aside better (§82.20).
"""
include "./rounds.elisa.inc"

struct SignLearner:
    memory: owned region
    rule: SignRule
    # How many cases a start may count for.
    holds: darray[f64] @memory
    names: mutable SignNames @memory
    cases: mutable SignCases @memory
    mind: mutable SignMind @memory
    scratch: mutable SignScratch @memory
    # How many cases were held when a hold was last chosen.
    chosen: mutable i64

module Settling:
    private:
        # The belief behind the right ways of a case, and behind all of its ways.
        def behind(cases: SignCases&, case: i64, table: view[f64]) -> (right: f64, every: f64) can[Memory.Allocate, Abort.Panic]:
            weights: darray[f64] = Weighing::weights(cases, case, table, false)
            silent: darray[f64] = [Weighing::alone(cases, way, table) for way in SignCase::start(cases, case)..<cases.ends[case] if cases.values[way] == SignCase::Silent]
            (Weighing::on_right(cases, case, weights[:]), Sums::compensated(weights[:]) + Sums::compensated(silent[:]))

        # The log of the share of belief that lies, among all ways proposed in a case, on those that are right.
        def foretold(mind: SignMind&, names: SignNames&, cases: SignCases&, rule: SignRule&, case: i64, table: mutable darray[f64]&) -> f64 can[Memory.Allocate, Abort.Panic]:
            for part in Rows::row(&cases.parts, case) |table|:
                table[part] <- Signing::belief(Rounds::state(mind), &mind.ledger, names, rule, mind.hold, part, Rows::row(&cases.signs, case))
            ratio: f64 =
                right, every = behind(cases, case, table[:])
                right / every if every > 0.0 else 0.0
            log(ratio if ratio > rule.unseen else rule.unseen)

    public:
        # Of a count of cases, every how many are drawn for a sample at most so large, and how many that is.
        def sampled(count: i64, sample: i64) -> (step: i64, drawn: i64):
            requires count > 0 and sample > 0
            step: i64 = count / sample if count / sample > 1 else 1
            (step, (count + step - 1) / step if (count + step - 1) / step < sample else sample)

        # How well the answers of the cases held are foretold, on at most a sample of those that some way reached.
        def fit(mind: SignMind&, names: SignNames&, cases: SignCases&, rule: SignRule&) -> f64 can[Memory.Allocate, Abort.Panic]:
            reached: darray[i64] = [case for case in mind.ledger.cases if SignCase::reached(cases, case)]
            return 0.0 if reached.count == 0
            step, drawn = sampled(reached.count.i64(), rule.sample)
            for place in 0..<drawn |told: f64 = 0.0, table: darray[f64] = [0.0 for _ in names.slots]| -> told / drawn.f64():
                told <- told + foretold(mind, names, cases, rule, reached[place * step], &table)

        # Shares credit anew as often as the rule says and then while that foretells the cases held better, and gives how
        # often it did, the last time perhaps not kept.
        def settle(mind: mutable SignMind&, scratch: mutable SignScratch&, names: SignNames&, cases: SignCases&, rule: SignRule&) -> i64 can[Memory.Allocate, Abort.Panic]:
            first: f64 =
                for _ in 0..<rule.rounds |mind, scratch, moved: f64 = 0.0| -> moved:
                    moved <- Rounds::turn(mind, scratch, names, cases, rule)
            return rule.rounds if not (first > rule.settled) or rule.rounds >= rule.most
            before: f64 = fit(mind, names, cases, rule)
            while done < rule.most and moved > rule.settled |mind, scratch, done: i64 = rule.rounds, moved: f64 = first, best: f64 = before| -> done:
                moved <- Rounds::turn(mind, scratch, names, cases, rule)
                done <- done + 1
                told: f64 = fit(mind, names, cases, rule)
                if told <= best:
                    mind.turned <- not mind.turned
                    return done
                best <- told

module Choosing:
    private:
        # The belief in the parts that a case needs, those of each slot summing to one.
        def normal_table(mind: SignMind&, names: SignNames&, cases: SignCases&, rule: SignRule&, case: i64) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            totals: mutable darray[f64] = [-1.0 for _ in 0..<names.slot_count]
            for part in Rows::row(&cases.needed, case) |totals, table: darray[f64] = [rule.unseen for _ in names.slots]| -> table:
                continue if part >= mind.ledger.kinds.places.count.i64() or mind.ledger.kinds.places[part] < 0
                if totals[names.slots[part]] < 0.0:
                    totals[names.slots[part]] <- Signing::total(Rounds::state(mind), &mind.ledger, names, rule, mind.hold, names.slots[part], Rows::row(&cases.signs, case))
                table[part] <- Signing::belief(Rounds::state(mind), &mind.ledger, names, rule, mind.hold, part, Rows::row(&cases.signs, case)) / totals[names.slots[part]]

        # The log of the belief on the right ways of a case.
        def foretells(mind: SignMind&, names: SignNames&, cases: SignCases&, rule: SignRule&, case: i64) -> f64 can[Memory.Allocate, Abort.Panic]:
            whole: f64 =
                weights: darray[f64] = Weighing::weights(cases, case, normal_table(mind, names, cases, rule, case)[:], true)
                Weighing::on_right(cases, case, weights[:])
            log(whole if whole > rule.unseen else rule.unseen)

        # Teaches a new learner the cases drawn but every fourth, from `fold` on.
        def teach(pupil: mutable SignMind&, names: SignNames&, cases: SignCases&, rule: SignRule&, step: i64, drawn: i64, fold: i64) -> void can[Memory.Allocate, Abort.Panic]:
            for place in 0..<drawn |pupil|:
                Ledgers::add(&pupil.ledger, names, cases, place * step) if place % 4 != fold
            scratch: mutable SignScratch = Rounds::no_scratch()
            _ = |pupil, scratch|
                Rounds::refresh(pupil, &scratch, names, rule)
                for _ in 0..<rule.rounds |pupil, scratch|:
                    moved: f64 = Rounds::turn(pupil, &scratch, names, cases, rule)
                    assert moved >= 0.0

        # Tells how well a learner foretells every fourth of the cases drawn, from `fold` on.
        def judge(pupil: SignMind&, names: SignNames&, cases: SignCases&, rule: SignRule&, step: i64, drawn: i64, fold: i64, scores: mutable darray[f64]&) -> void can[Memory.Allocate, Abort.Panic]:
            for place in 0..<drawn |scores|:
                scores.push(foretells(pupil, names, cases, rule, place * step)) if place % 4 == fold

        # Tells how well each quarter of the cases drawn is foretold by a learner of the others, quarter after quarter.
        def tell(names: SignNames&, cases: SignCases&, rule: SignRule&, hold: f64, step: i64, drawn: i64, scores: mutable darray[f64]&) -> void can[Memory.Allocate, Abort.Panic]:
            for fold in 0..<4 |scores|:
                region pupil_scope:
                    pupil: mutable SignMind = Rounds::no_mind(hold, rule.prior, false)
                    _ = |pupil|
                        teach(&pupil, names, cases, rule, step, drawn, fold)
                    judge(&pupil, names, cases, rule, step, drawn, fold, scores)

        # By how much more than one standard error some scores beat others.
        def ahead(scores: view[f64], kept: view[f64]) -> f64 can[Memory.Allocate, Abort.Panic]:
            return 0.0 if scores.len < 2
            apart: darray[f64] = [score - kept[place] for place, score in scores.enumerate()]
            mean: f64 = Sums::compensated(apart[:]) / apart.count.f64()
            squares: darray[f64] = [pow(one - mean, 2.0) for one in apart]
            mean - pow(Sums::compensated(squares[:]) / (apart.count.f64() - 1.0) / apart.count.f64(), 0.5)

    public:
        # The hold to keep, judged on at most a sample of the cases.
        def choose(names: SignNames&, cases: SignCases&, rule: SignRule&, holds: view[f64]) -> f64 can[Memory.Allocate, Abort.Panic]:
            scores: mutable darray[f64] = []
            _ = |scores|
                step, drawn = Settling::sampled(SignCase::count(cases), rule.sample)
                for hold in holds |scores|:
                    tell(names, cases, rule, hold, step, drawn, &scores)
            each: usize = scores.count / holds.len
            for place, hold in holds.enumerate() |best: f64 = holds[holds.len / 2], most: f64 = 0.0| -> best:
                by: f64 = ahead(scores[place * each:(place + 1) * each], scores[holds.len / 2 * each:(holds.len / 2 + 1) * each])
                if by > most:
                    best <- hold
                    most <- by

module SignLearning:
    public:
        def opened(rule: SignRule, contexts: bool, holds: view[f64]) -> SignLearner error[SignError] can[Memory.Allocate, Abort.Panic]:
            raise SignError.Malformed if holds.len == 0 or any hold in holds where not (hold > 0.0)
            raise SignError.Malformed if rule.rounds < 0 or rule.sample < 1 or not (rule.unseen > 0.0) or not (rule.prior > 0.0) or rule.prior > 1.0
            region memory(4096)
            SignLearner{memory: move memory, rule: rule, holds: holds.clone(), names: SignCase::no_names(), cases: SignCase::empty(), mind: Rounds::no_mind(holds[holds.len / 2], rule.prior, contexts), scratch: Rounds::no_scratch(), chosen: 0}

        # Names a piece of parts by what it is believed at first.
        def add_piece(learner: mutable SignLearner&, first: f64) -> void can[Memory.Allocate]:
            learner.names.firsts.push(first)

        # Names a part by its slot and its context, or -1, each an old one or the next, by whether it leads, and by its
        # pieces.
        def add_part(learner: mutable SignLearner&, slot: i64, context: i64, leads: bool, pieces: view[i64]) -> void error[SignError] can[Memory.Allocate, Abort.Panic]:
            raise SignError.Malformed if slot < 0 or slot > learner.names.slot_count or context < -1 or context > learner.names.context_count
            raise SignError.Malformed if any piece in pieces where piece < 0 or piece >= learner.names.firsts.count.i64()
            learner.names.slot_count <- learner.names.slot_count + 1 if slot == learner.names.slot_count else learner.names.slot_count
            learner.names.context_count <- learner.names.context_count + 1 if context == learner.names.context_count else learner.names.context_count
            learner.names.slots.push(slot)
            learner.names.contexts.push(context)
            learner.names.leads.push(leads)
            Rows::add(&learner.names.pieces, pieces)

        # Forgets the names given after the first of each kind, of which no case was learned.
        def forget(learner: mutable SignLearner&, parts: i64, pieces: i64, slots: i64, contexts: i64) -> void error[SignError] can[Memory.Allocate, Abort.Panic]:
            raise SignError.Malformed if parts < learner.mind.ledger.kinds.places.count.i64() or parts > learner.names.slots.count.i64() or pieces < 0 or pieces > learner.names.firsts.count.i64()
            raise SignError.Malformed if any part in 0..<parts where learner.names.slots[part] >= slots or learner.names.contexts[part] >= contexts
            learner.names.slots.resize(parts.usize())
            learner.names.contexts.resize(parts.usize())
            learner.names.leads.resize(parts.usize())
            learner.names.pieces.values.resize((learner.names.pieces.ends[parts - 1] if parts > 0 else 0).usize())
            learner.names.pieces.ends.resize(parts.usize())
            learner.names.firsts.resize(pieces.usize())
            learner.names.slot_count <- slots
            learner.names.context_count <- contexts
            # The next part to get such a number is another one, with a share of its own.
            Dense::cut(&learner.mind.even.factors.shares, parts.usize())
            Dense::cut(&learner.mind.odd.factors.shares, parts.usize())

        def named(learner: SignLearner&, part: i64) -> bool:
            part >= 0 and part < learner.names.slots.count.i64()

        # Adds a board as a case, whose credit `share` then shares, and tells whether some way reached it.
        def add_board(learner: mutable SignLearner&, boards: SignBoards&, board: i64) -> bool can[Memory.Allocate, Abort.Panic]:
            reached: bool = SignCase::add(&learner.cases, &learner.names, boards, board, false)
            Ledgers::add(&learner.mind.ledger, &learner.names, &learner.cases, SignCase::count(&learner.cases) - 1)
            reached

        # Adds cases, shares all credit anew, and gives how many of the new cases some way reached.
        def learn(learner: mutable SignLearner&, boards: SignBoards&) -> i64 error[SignError] can[Memory.Allocate, Abort.Panic]:
            raise SignError.Malformed if not SignCase::fits(boards, &learner.names)
            reached: i64 =
                for board in 0..<boards.ends.count.i64() |learner, reached: i64 = 0| -> reached:
                    reached <- reached + (1 if add_board(learner, boards, board) else 0)
            _ = |learner|
                rounds: i64 = share(learner)
                assert rounds >= 0
            reached

        # Chooses the hold anew where the cases grew by three tenths, and shares the credit of all cases.
        def share(learner: mutable SignLearner&) -> i64 can[Memory.Allocate, Abort.Panic]:
            _ = |learner|
                count: i64 = SignCase::count(&learner.cases)
                if learner.holds.count > 1 and count >= 8 and count.f64() >= 1.3 * learner.chosen.f64():
                    learner.mind.hold <- Choosing::choose(&learner.names, &learner.cases, &learner.rule, learner.holds[:])
                    learner.chosen <- count
            settle(learner)

        def settle(learner: mutable SignLearner&) -> i64 can[Memory.Allocate, Abort.Panic]:
            Rounds::refresh(&learner.mind, &learner.scratch, &learner.names, &learner.rule)
            Settling::settle(&learner.mind, &learner.scratch, &learner.names, &learner.cases, &learner.rule)

        def belief(learner: SignLearner&, part: i64, signs: view[i64]) -> f64 can[Abort.Panic]:
            Signing::belief(Rounds::state(&learner.mind), &learner.mind.ledger, &learner.names, &learner.rule, learner.mind.hold, part, signs)

        # The belief in each part of a case that is asked about.
        def asked_table(learner: SignLearner&, asked: SignCases&) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            for part in Rows::row(&asked.parts, 0) |table: darray[f64] = [0.0 for _ in learner.names.slots]| -> table:
                table[part] <- belief(learner, part, Rows::row(&asked.signs, 0))

        # The ways of the only board there is, with their experts.
        def gathered(learner: SignLearner&, boards: SignBoards&) -> SignCases error[SignError] can[Memory.Allocate, Abort.Panic]:
            raise SignError.Malformed if boards.ends.count != 1 or not SignCase::fits(boards, &learner.names)
            asked: mutable SignCases = SignCase::empty()
            _ = |asked|
                _: bool = SignCase::add(&asked, &learner.names, boards, 0, true)
            asked

        # The belief in each way of the first board, by its place: with `alone` also in one that gives no value.
        def weights(learner: SignLearner&, boards: SignBoards&, alone: bool) -> darray[f64] error[SignError] can[Memory.Allocate, Abort.Panic]:
            asked: SignCases = try gathered(learner, boards)
            table: darray[f64] = asked_table(learner, &asked)
            weights: darray[f64] = Weighing::weights(&asked, 0, table[:], false)
            [Weighing::alone(&asked, way.i64(), table[:]) if alone and asked.values[way] == SignCase::Silent else weight for way, weight in weights.enumerate()]

        # The first way of the first board that gives the value believed most, or -1 where none is proposed. Of values
        # believed alike the largest is said.
        def say(learner: SignLearner&, boards: SignBoards&) -> i64 error[SignError] can[Memory.Allocate, Abort.Panic]:
            behind: mutable darray[f64] = []
            values: mutable darray[i64] = []
            ways: mutable darray[i64] = []
            _ = |behind, values, ways|
                weights: darray[f64] = try weights(learner, boards, true)
                places: mutable NumberMap = NumberMaps::empty()
                for way, weight in weights.enumerate() |behind, values, ways, places|:
                    value: i64 = boards.values[way] if boards.values[way] != SignCase::Silent else boards.nothing[0]
                    known: i64 = NumberMaps::found(&places, value + 1, -1)
                    if known >= 0:
                        behind[known] <- behind[known] + weight
                    else:
                        NumberMaps::put(&places, value + 1, values.count.i64())
                        values.push(value)
                        behind.push(weight)
                        ways.push(way.i64())
            for place, value in values.enumerate() |best: i64 = -1| -> (ways[best] if best >= 0 else -1):
                best <- place.i64() if best < 0 or behind[place] > behind[best] or behind[place] == behind[best] and value > values[best] else best
